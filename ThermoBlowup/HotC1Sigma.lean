/-
# The hot half-line along curves of parameters, VII: the Riccati correction

Step 6 of the proof of Lemma `hotv3:construction`:

> Put `g_j^r = h_jρ_r - V_j`. Implicit differentiation of `ρ_r² + hρ_r - V = 0` gives
> `(ρ_r)_j = -g_j^r/k_r` ... proves `|σ_j(x)| ≤ C/x`.

Here `σ = ρ - ρ_r` and the derivative candidate is `σ̇ = ρ̇ - ρ̇_r`, `ρ̇_r = (V̇ - ḣρ_r)/k_r`.
Instead of the paper's integration by parts, `σ̇` is shown to solve the linear equation
`σ̇' = (k_r + 2σ)σ̇ + [σ(ḣ + 2ρ̇_r) - ρ̇_r']` (this only uses `k_rρ̇_r = V̇ - ḣρ_r`), and the
kernel inequality gives `|σ̇| ≤ C/x` from `|ρ̇_r| ≤ Ck_r`, `|ρ̇_r'| ≤ Ck_r/x` (`sigma_dot_bound`).
This file first computes the `y`-derivative of the free temperature derivative `Ẇ`
(`hasDerivAt_hotGD_y`, `|∂_yẆ| ≤ (8|a'| + 20|Ṙ|)/x²`).
-/
import ThermoBlowup.HotC1Curve

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

/-! ### The `y`-derivative of `Ẇ` -/

lemma epsD_eq {a₀ R₀ a' R' y : ℝ} (ha : a₀ ≠ 0) (hx : R₀ + y ≠ 0) :
    epsD a₀ R₀ a' R' y = -(a' / (a₀ ^ 2 * (R₀ + y) ^ 2)) - 2 * R' / (a₀ * (R₀ + y) ^ 3) := by
  unfold epsD; field_simp; ring

/-- The `y`-derivative of `∂_tG(a, R + y)` (`hotGD`). -/
noncomputable def hotGDy (a₀ R₀ a' R' y : ℝ) : ℝ :=
  2 * R' / (R₀ + y) ^ 2 +
    hotPsiD (1 / (a₀ * (R₀ + y) ^ 2)) * (-(2 / (a₀ * (R₀ + y) ^ 3))) * epsD a₀ R₀ a' R' y +
    hotPsi (1 / (a₀ * (R₀ + y) ^ 2)) *
      (2 * a' / (a₀ ^ 2 * (R₀ + y) ^ 3) + 6 * R' / (a₀ * (R₀ + y) ^ 4))

lemma hasDerivAt_hotGD_y {a₀ R₀ a' R' y : ℝ} (ha : 0 < a₀) (hx : 0 < R₀ + y) :
    HasDerivAt (fun y => hotGD a₀ R₀ a' R' y) (hotGDy a₀ R₀ a' R' y) y := by
  have hx' : HasDerivAt (fun y => R₀ + y) 1 y := (hasDerivAt_id y).const_add R₀
  have h1 : HasDerivAt (fun y => -2 * ((R₀ + y)⁻¹ * (R' + 0))) (2 * R' / (R₀ + y) ^ 2) y := by
    have := ((hx'.inv hx.ne').mul_const (R' + 0)).const_mul (-2)
    refine this.congr_deriv ?_
    field_simp; ring
  have hε : 0 < 1 / (a₀ * (R₀ + y) ^ 2) := by positivity
  have hsq : HasDerivAt (fun y => (R₀ + y) ^ 2) (↑2 * (R₀ + y) ^ (2 - 1)) y :=
    (hasDerivAt_pow 2 (R₀ + y)).comp_const_add R₀ y
  have hcu : HasDerivAt (fun y => (R₀ + y) ^ 3) (↑3 * (R₀ + y) ^ (3 - 1)) y :=
    (hasDerivAt_pow 3 (R₀ + y)).comp_const_add R₀ y
  have h2 : HasDerivAt (fun y => 1 / (a₀ * (R₀ + y) ^ 2)) (-(2 / (a₀ * (R₀ + y) ^ 3))) y := by
    have := (hasDerivAt_const y (1 : ℝ)).fun_div (hsq.const_mul a₀)
      (mul_pos ha (pow_pos hx 2)).ne'
    refine this.congr_deriv ?_
    field_simp; ring
  have h3 := (hasDerivAt_hotPsi hε).comp y h2
  have h4 : HasDerivAt (fun y => epsD a₀ R₀ a' R' y)
      (2 * a' / (a₀ ^ 2 * (R₀ + y) ^ 3) + 6 * R' / (a₀ * (R₀ + y) ^ 4)) y := by
    have hev : (fun y => -(a' / (a₀ ^ 2 * (R₀ + y) ^ 2)) - 2 * R' / (a₀ * (R₀ + y) ^ 3)) =ᶠ[𝓝 y]
        fun y => epsD a₀ R₀ a' R' y := by
      have : ∀ᶠ z in 𝓝 y, 0 < R₀ + z :=
        (continuous_const.add continuous_id).continuousAt.eventually (lt_mem_nhds hx)
      filter_upwards [this] with z hz
      rw [epsD_eq ha.ne' hz.ne']
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev.symm
    have h5 := ((hasDerivAt_const y a').fun_div (hsq.const_mul (a₀ ^ 2))
      (mul_pos (pow_pos ha 2) (pow_pos hx 2)).ne').neg
    have h6 := (hasDerivAt_const y (2 * R')).fun_div (hcu.const_mul a₀)
      (mul_pos ha (pow_pos hx 3)).ne'
    refine (h5.sub h6).congr_deriv ?_
    field_simp; ring
  have h7 := h1.add (h3.mul h4)
  unfold hotGD
  refine h7.congr_deriv ?_
  unfold hotGDy
  simp only [Function.comp]
  ring

/-- `|∂_yẆ| ≤ (8|a'| + 20|Ṙ|)/x²`. -/
lemma abs_hotGDy_le {a₀ R₀ a' R' y : ℝ} (ha : 1 ≤ a₀) (hR : 1 ≤ R₀) (hy : 0 ≤ y) :
    |hotGDy a₀ R₀ a' R' y| ≤ (8 * |a'| + 20 * |R'|) / (R₀ + y) ^ 2 := by
  have ha0 : 0 < a₀ := by linarith
  have hx1 : 1 ≤ R₀ + y := by linarith
  have hx : 0 < R₀ + y := by linarith
  have hε := eps_mem ha hR hy
  obtain ⟨hD0, hD3⟩ := hotPsiD_bounds hε.1
  have hP := abs_hotPsi_le hε.1
  set x := R₀ + y with hxdef
  have hx2 : 1 ≤ x ^ 2 := by nlinarith
  have hx3 : x ^ 2 ≤ x ^ 3 := by nlinarith
  have hx4 : x ^ 2 ≤ x ^ 4 := by nlinarith
  have ha2 : 1 ≤ a₀ ^ 2 := by nlinarith
  unfold hotGDy
  rw [epsD_eq ha0.ne' hx.ne']
  have t1 : |2 * R' / x ^ 2| = 2 * |R'| / x ^ 2 := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0:ℝ) < x ^ 2)]; norm_num
  have t2 : |hotPsiD (1 / (a₀ * x ^ 2)) * (-(2 / (a₀ * x ^ 3))) *
      (-(a' / (a₀ ^ 2 * x ^ 2)) - 2 * R' / (a₀ * x ^ 3))| ≤ 6 * (|a'| + 2 * |R'|) / x ^ 2 := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hD0, abs_of_pos (by positivity : 0 < 2 / (a₀ * x ^ 3))]
    have h1 : |-(a' / (a₀ ^ 2 * x ^ 2)) - 2 * R' / (a₀ * x ^ 3)| ≤ |a'| + 2 * |R'| := by
      have h2 := abs_sub (-(a' / (a₀ ^ 2 * x ^ 2))) (2 * R' / (a₀ * x ^ 3))
      rw [abs_neg] at h2
      have h3 : |a' / (a₀ ^ 2 * x ^ 2)| ≤ |a'| := by
        rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < a₀ ^ 2 * x ^ 2)]
        exact div_le_self (abs_nonneg _) (by nlinarith)
      have h4 : |2 * R' / (a₀ * x ^ 3)| ≤ 2 * |R'| := by
        rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < a₀ * x ^ 3), abs_mul, abs_two]
        exact div_le_self (by positivity) (by nlinarith)
      linarith
    have h5 : 2 / (a₀ * x ^ 3) ≤ 2 / x ^ 2 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity); nlinarith
    calc hotPsiD (1 / (a₀ * x ^ 2)) * (2 / (a₀ * x ^ 3)) *
          |-(a' / (a₀ ^ 2 * x ^ 2)) - 2 * R' / (a₀ * x ^ 3)| ≤
          3 * (2 / x ^ 2) * (|a'| + 2 * |R'|) :=
        mul_le_mul (mul_le_mul hD3 h5 (by positivity) (by norm_num)) h1 (abs_nonneg _)
          (by positivity)
      _ = 6 * (|a'| + 2 * |R'|) / x ^ 2 := by ring
  have t3 : |hotPsi (1 / (a₀ * x ^ 2)) * (2 * a' / (a₀ ^ 2 * x ^ 3) + 6 * R' / (a₀ * x ^ 4))| ≤
      (2 * |a'| + 6 * |R'|) / x ^ 2 := by
    rw [abs_mul]
    have h1 : |2 * a' / (a₀ ^ 2 * x ^ 3) + 6 * R' / (a₀ * x ^ 4)| ≤ (2 * |a'| + 6 * |R'|) / x ^ 2 := by
      have h2 := abs_add_le (2 * a' / (a₀ ^ 2 * x ^ 3)) (6 * R' / (a₀ * x ^ 4))
      have h3 : |2 * a' / (a₀ ^ 2 * x ^ 3)| ≤ 2 * |a'| / x ^ 2 := by
        rw [abs_div, abs_mul, abs_two, abs_of_pos (by positivity : 0 < a₀ ^ 2 * x ^ 3)]
        apply div_le_div_of_nonneg_left (by positivity) (by positivity); nlinarith
      have h4 : |6 * R' / (a₀ * x ^ 4)| ≤ 6 * |R'| / x ^ 2 := by
        rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 6),
          abs_of_pos (by positivity : 0 < a₀ * x ^ 4)]
        apply div_le_div_of_nonneg_left (by positivity) (by positivity); nlinarith
      have e : (2 * |a'| + 6 * |R'|) / x ^ 2 = 2 * |a'| / x ^ 2 + 6 * |R'| / x ^ 2 := by ring
      linarith
    calc |hotPsi (1 / (a₀ * x ^ 2))| * |2 * a' / (a₀ ^ 2 * x ^ 3) + 6 * R' / (a₀ * x ^ 4)| ≤
          1 * ((2 * |a'| + 6 * |R'|) / x ^ 2) :=
        mul_le_mul hP h1 (abs_nonneg _) (by norm_num)
      _ = (2 * |a'| + 6 * |R'|) / x ^ 2 := one_mul _
  have h := abs_add_le (2 * R' / x ^ 2 + hotPsiD (1 / (a₀ * x ^ 2)) * (-(2 / (a₀ * x ^ 3))) *
      (-(a' / (a₀ ^ 2 * x ^ 2)) - 2 * R' / (a₀ * x ^ 3)))
    (hotPsi (1 / (a₀ * x ^ 2)) * (2 * a' / (a₀ ^ 2 * x ^ 3) + 6 * R' / (a₀ * x ^ 4)))
  have h' := abs_add_le (2 * R' / x ^ 2) (hotPsiD (1 / (a₀ * x ^ 2)) * (-(2 / (a₀ * x ^ 3))) *
      (-(a' / (a₀ ^ 2 * x ^ 2)) - 2 * R' / (a₀ * x ^ 3)))
  have e : (8 * |a'| + 20 * |R'|) / x ^ 2 =
      2 * |R'| / x ^ 2 + 6 * (|a'| + 2 * |R'|) / x ^ 2 + (2 * |a'| + 6 * |R'|) / x ^ 2 := by ring
  rw [e]
  linarith

lemma continuousAt_hotPsiD {ε : ℝ} (hε : 0 < ε) : ContinuousAt hotPsiD ε := by
  have h1 := (hasDerivAt_hotPhiD hε).continuousAt
  have h2 := (hasDerivAt_hotPhi hε).continuousAt
  unfold hotPsiD
  exact ((continuousAt_id.mul h1).sub h2 |>.add continuousAt_const).div
    (continuousAt_id.pow 2) (by positivity)

set_option maxHeartbeats 1000000 in
lemma continuousOn_hotGDy {a₀ R₀ a' R' : ℝ} (ha : 0 < a₀) (hR : 0 < R₀) :
    ContinuousOn (fun y => hotGDy a₀ R₀ a' R' y) (Ici 0) := by
  intro y hy
  have hy0 : (0 : ℝ) ≤ y := hy
  have hx : 0 < R₀ + y := by linarith
  apply ContinuousAt.continuousWithinAt
  have hxc : ContinuousAt (fun y : ℝ => R₀ + y) y := (continuous_const.add continuous_id).continuousAt
  have hx2 : (R₀ + y) ^ 2 ≠ 0 := (pow_pos hx 2).ne'
  have hx3 : (R₀ + y) ^ 3 ≠ 0 := (pow_pos hx 3).ne'
  have hx4 : (R₀ + y) ^ 4 ≠ 0 := (pow_pos hx 4).ne'
  have hε : 0 < 1 / (a₀ * (R₀ + y) ^ 2) := by positivity
  have hεc : ContinuousAt (fun y : ℝ => 1 / (a₀ * (R₀ + y) ^ 2)) y :=
    continuousAt_const.div (continuousAt_const.mul (hxc.pow 2)) (mul_ne_zero ha.ne' hx2)
  have hψ : ContinuousAt (fun y => hotPsi (1 / (a₀ * (R₀ + y) ^ 2))) y :=
    ContinuousAt.comp (g := hotPsi) (f := fun y : ℝ => 1 / (a₀ * (R₀ + y) ^ 2))
      (hasDerivAt_hotPsi hε).continuousAt hεc
  have hψD : ContinuousAt (fun y => hotPsiD (1 / (a₀ * (R₀ + y) ^ 2))) y :=
    ContinuousAt.comp (g := hotPsiD) (f := fun y : ℝ => 1 / (a₀ * (R₀ + y) ^ 2))
      (continuousAt_hotPsiD hε) hεc
  have hepsc : ContinuousAt (fun y => epsD a₀ R₀ a' R' y) y := by
    have hev : (fun y => -(a' / (a₀ ^ 2 * (R₀ + y) ^ 2)) - 2 * R' / (a₀ * (R₀ + y) ^ 3)) =ᶠ[𝓝 y]
        fun y => epsD a₀ R₀ a' R' y := by
      have : ∀ᶠ z in 𝓝 y, 0 < R₀ + z := hxc.eventually (lt_mem_nhds hx)
      filter_upwards [this] with z hz
      rw [epsD_eq ha.ne' hz.ne']
    refine ContinuousAt.congr ?_ hev
    exact (continuousAt_const.div (continuousAt_const.mul (hxc.pow 2))
      (mul_ne_zero (pow_ne_zero 2 ha.ne') hx2)).neg.sub
      (continuousAt_const.div (continuousAt_const.mul (hxc.pow 3)) (mul_ne_zero ha.ne' hx3))
  have hr1 : ContinuousAt (fun y : ℝ => 2 * R' / (R₀ + y) ^ 2) y :=
    continuousAt_const.div (hxc.pow 2) hx2
  have hr2 : ContinuousAt (fun y : ℝ => -(2 / (a₀ * (R₀ + y) ^ 3))) y :=
    (continuousAt_const.div (continuousAt_const.mul (hxc.pow 3)) (mul_ne_zero ha.ne' hx3)).neg
  have hr3 : ContinuousAt (fun y : ℝ => 2 * a' / (a₀ ^ 2 * (R₀ + y) ^ 3) +
      6 * R' / (a₀ * (R₀ + y) ^ 4)) y :=
    (continuousAt_const.div (continuousAt_const.mul (hxc.pow 3))
      (mul_ne_zero (pow_ne_zero 2 ha.ne') hx3)).add
      (continuousAt_const.div (continuousAt_const.mul (hxc.pow 4)) (mul_ne_zero ha.ne' hx4))
  have h := (hr1.add ((hψD.mul hr2).mul hepsc)).add (hψ.mul hr3)
  exact h

/-! ### The derivative of the Riccati correction: scalar estimates -/

/-- Lower bounds for `k_r ≥ ax/(3ν) + P/(8x)`. -/
lemma kr_lower {ν a₀ P x K : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (ha : 1 ≤ a₀) (hP : 400 ≤ P)
    (hx : 1 ≤ x) (hK : a₀ * x / (3 * ν) + P / (8 * x) ≤ K) :
    x / 3 ≤ K ∧ P / (8 * x) ≤ K ∧ P / 12 ≤ K ^ 2 ∧ P ^ 2 / x ^ 2 ≤ 64 * K ^ 2 ∧
      a₀ / ν ≤ 3 * K / x ∧ P / x ^ 2 ≤ 8 * K / x ∧ 1 ≤ 3 * K / x ∧ 24 / x ≤ K := by
  have hν : 0 < ν := by linarith
  have hx0 : 0 < x := by linarith
  have hu0 : 0 ≤ a₀ * x / (3 * ν) := by positivity
  have hv0 : 0 ≤ P / (8 * x) := by positivity
  have hux : x / 3 ≤ a₀ * x / (3 * ν) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
  have h1 : x / 3 ≤ K := by linarith
  have h2 : P / (8 * x) ≤ K := by linarith
  have hK0 : 0 ≤ K := le_trans hu0 (by linarith)
  have h3 : P / 12 ≤ K ^ 2 := by
    have h4 : (a₀ * x / (3 * ν) + P / (8 * x)) ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (by positivity) hK 2
    have h5 : 4 * (a₀ * x / (3 * ν)) * (P / (8 * x)) ≤ (a₀ * x / (3 * ν) + P / (8 * x)) ^ 2 := by
      nlinarith [sq_nonneg (a₀ * x / (3 * ν) - P / (8 * x))]
    have e : 4 * (a₀ * x / (3 * ν)) * (P / (8 * x)) = a₀ * P / (6 * ν) := by field_simp; ring
    have h6 : P / 12 ≤ a₀ * P / (6 * ν) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
    linarith
  have h7 : P ^ 2 / x ^ 2 ≤ 64 * K ^ 2 := by
    have h8 : (P / (8 * x)) ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ hv0 h2 2
    have e : P ^ 2 / x ^ 2 = 64 * (P / (8 * x)) ^ 2 := by field_simp; ring
    linarith
  have h9 : a₀ / ν ≤ 3 * K / x := by
    rw [le_div_iff₀ hx0]
    have e : a₀ / ν * x = 3 * (a₀ * x / (3 * ν)) := by field_simp
    linarith
  have h10 : P / x ^ 2 ≤ 8 * K / x := by
    have e : P / x ^ 2 = 8 * (P / (8 * x)) / x := by field_simp
    rw [e]; exact div_le_div_of_nonneg_right (by linarith) hx0.le
  have h11 : 1 ≤ 3 * K / x := by rw [le_div_iff₀ hx0]; linarith
  have h12 : 24 / x ≤ K := by
    have : 24 / x ≤ P / (8 * x) := by
      rw [div_le_div_iff₀ hx0 (by positivity)]; nlinarith
    linarith
  exact ⟨h1, h2, h3, h7, h9, h10, h11, h12⟩

set_option maxHeartbeats 8000000 in
/-- **The pointwise estimates of Step 6.** With `K = k_r ≥ ax/(3ν) + P/(8x)`, the quantities
`ρ̇_r = g/K`, `g = V̇ - ḣρ_r`, and the forcing `F = σ(ḣ + 2ρ̇_r) - ρ̇_r'` of the equation for
`σ̇` satisfy `|ρ̇_r| ≤ 3D(12P² + 2 + 10P)`, `|F| ≤ 8.44·10⁶D(K + 2σ)/x` and `K + 2σ ≥ 1/6`. -/
lemma sigma_scalar {ν a₀ P x K E Ed S Sd σ ρr aD RD μD CS CSd D : ℝ}
    {Qd sQd ρrd krd hd Vd g rd Vdd gd rdd F : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (ha : 1 ≤ a₀) (hP : 400 ≤ P) (hx : 1 ≤ x)
    (hK : a₀ * x / (3 * ν) + P / (8 * x) ≤ K) (hE0 : 0 ≤ E) (hE2 : E ≤ 6 * P ^ 2 / x ^ 2)
    (hEd : |Ed| ≤ 3 * E / x) (hS : |S| ≤ CS) (hSd : |Sd| ≤ CSd / x ^ 2) (hσ : |σ| ≤ 6 / x)
    (hρr : |ρr| ≤ 4 * P / x + 1 / (2 * x))
    (hD : D = |aD| + a₀ * |RD| + |μD| + CS + CSd) (hCS : 0 ≤ CS) (hCSd : 0 ≤ CSd)
    (eQd : Qd = a₀ ^ 2 * x / (2 * ν ^ 2) + Ed / ν) (esQd : sQd = Qd / K)
    (eρrd : ρrd = -(a₀ / (2 * ν)) * 1 + sQd) (ekrd : krd = 2 * sQd)
    (ehd : hd = (aD * x + a₀ * RD) / ν) (eVd : Vd = (E * S - μD) / ν) (eg : g = Vd - hd * ρr)
    (erd : rd = g / K) (eVdd : Vdd = (Ed * S + E * Sd) / ν)
    (egd : gd = Vdd - (aD * 1 / ν * ρr + hd * ρrd)) (erdd : rdd = (gd * K - g * krd) / K ^ 2)
    (eF : F = σ * (hd + 2 * rd) - rdd) :
    |rd| ≤ 3 * D * (12 * P ^ 2 + 2 + 10 * P) ∧ |F| ≤ 8440000 * D * (K + 2 * σ) / x ∧
      1 / 6 ≤ K + 2 * σ := by
  have hν : 0 < ν := by linarith
  have hx0 : 0 < x := by linarith
  have hP0 : 0 < P := by linarith
  obtain ⟨hK1, hK2, hK3, hK4, hK5, hK6, hK7, hK8⟩ := kr_lower hν1 hν2 ha hP hx hK
  have hK0 : 0 < K := lt_of_lt_of_le (by positivity) hK1
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  have hsum : |aD| + a₀ * |RD| ≤ D := by
    rw [hD]; linarith [abs_nonneg μD]
  have haD : |aD| ≤ D := by linarith [mul_nonneg (by linarith : (0:ℝ) ≤ a₀) (abs_nonneg RD)]
  have hμD : |μD| ≤ D := by
    rw [hD]; linarith [abs_nonneg aD, mul_nonneg (by linarith : (0:ℝ) ≤ a₀) (abs_nonneg RD)]
  have hCSD : CS ≤ D := by
    rw [hD]; linarith [abs_nonneg aD, abs_nonneg μD,
      mul_nonneg (by linarith : (0:ℝ) ≤ a₀) (abs_nonneg RD)]
  have hCSdD : CSd ≤ D := by
    rw [hD]; linarith [abs_nonneg aD, abs_nonneg μD,
      mul_nonneg (by linarith : (0:ℝ) ≤ a₀) (abs_nonneg RD)]
  -- `|ρ_r| ≤ 5P/x`
  have hρr5 : |ρr| ≤ 5 * P / x := by
    have h1 : 1 / (2 * x) ≤ P / x := by
      rw [div_le_div_iff₀ (by positivity) hx0]; nlinarith
    linear_combination hρr + h1
  -- `|Ė| ≤ 18P²/x³`
  have hEd2 : |Ed| ≤ 18 * P ^ 2 / x ^ 3 := by
    refine hEd.trans ?_
    rw [div_le_div_iff₀ hx0 (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hE2 (by positivity : (0 : ℝ) ≤ 3 * x ^ 3)
    have e : 3 * x ^ 3 * (6 * P ^ 2 / x ^ 2) = 18 * P ^ 2 * x := by field_simp; ring
    linear_combination h1 + e
  -- `|sQd| ≤ 2309K/x`
  have hsQd : |sQd| ≤ 2309 * K / x := by
    rw [esQd, eQd, abs_div, abs_of_pos hK0, div_le_iff₀ hK0]
    have h1 := abs_add_le (a₀ ^ 2 * x / (2 * ν ^ 2)) (Ed / ν)
    rw [abs_of_pos (by positivity : (0 : ℝ) < a₀ ^ 2 * x / (2 * ν ^ 2)), abs_div,
      abs_of_pos hν] at h1
    have h2 : a₀ ^ 2 * x / (2 * ν ^ 2) ≤ (3 * K / x) ^ 2 * (x / 2) := by
      have h4 : (a₀ / ν) ^ 2 ≤ (3 * K / x) ^ 2 := pow_le_pow_left₀ (by positivity) hK5 2
      have e1 : a₀ ^ 2 * x / (2 * ν ^ 2) = (a₀ / ν) ^ 2 * (x / 2) := by field_simp
      rw [e1]
      exact mul_le_mul_of_nonneg_right h4 (by positivity)
    have e2 : (3 * K / x) ^ 2 * (x / 2) = 9 / 2 * (K ^ 2 / x) := by field_simp; ring
    have h5 : |Ed| / ν ≤ 36 * P ^ 2 / x ^ 3 := by
      rw [div_le_iff₀ hν]
      have h6 : 18 * P ^ 2 / x ^ 3 * 1 ≤ 18 * P ^ 2 / x ^ 3 * (2 * ν) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have e : 36 * P ^ 2 / x ^ 3 * ν = 18 * P ^ 2 / x ^ 3 * (2 * ν) := by ring
      linear_combination hEd2 + h6 - e
    have h6 : 36 * P ^ 2 / x ^ 3 ≤ 2304 * (K ^ 2 / x) := by
      have e : 36 * P ^ 2 / x ^ 3 = 36 * (P ^ 2 / x ^ 2) / x := by field_simp
      rw [e]
      have h7 : 36 * (P ^ 2 / x ^ 2) ≤ 2304 * K ^ 2 := by linarith
      have h8 := div_le_div_of_nonneg_right h7 hx0.le
      have e2 : 2304 * K ^ 2 / x = 2304 * (K ^ 2 / x) := by ring
      linarith
    have h9 : 0 ≤ K ^ 2 / x := by positivity
    have e3 : 2309 * K / x * K = 2309 * (K ^ 2 / x) := by ring
    linear_combination h1 + h2 + e2 + h5 + h6 + (1 / 2) * h9 - e3
  have hρrd : |ρrd| ≤ 2311 * K / x := by
    rw [eρrd]
    have h1 := abs_add_le (-(a₀ / (2 * ν)) * 1) sQd
    have h2 : |-(a₀ / (2 * ν)) * 1| ≤ 2 * K / x := by
      rw [mul_one, abs_neg, abs_of_pos (by positivity)]
      have e : a₀ / (2 * ν) = a₀ / ν / 2 := by ring
      rw [e]
      have h3 : 0 ≤ K / x := by positivity
      linear_combination (1 / 2) * hK5 + (1 / 2) * h3
    linear_combination h1 + h2 + hsQd
  have hkrd : |krd| ≤ 4618 * K / x := by
    rw [ekrd, abs_mul, abs_two]; linear_combination 2 * hsQd
  -- `|ḣ| ≤ 2Dx`
  have hhd : |hd| ≤ 2 * D * x := by
    rw [ehd, abs_div, abs_of_pos hν, div_le_iff₀ hν]
    have h1 := abs_add_le (aD * x) (a₀ * RD)
    rw [abs_mul, abs_mul, abs_of_pos hx0, abs_of_pos (by linarith : (0 : ℝ) < a₀)] at h1
    have h5 : a₀ * |RD| ≤ a₀ * |RD| * x := le_mul_of_one_le_right (by positivity) hx
    have h6 : (|aD| + a₀ * |RD|) * x ≤ D * x := mul_le_mul_of_nonneg_right hsum hx0.le
    have h7 := mul_le_mul_of_nonneg_left hν1 (by positivity : (0 : ℝ) ≤ 2 * D * x)
    linear_combination h1 + h5 + h6 + h7
  -- `|V̇| ≤ D(12P²/x² + 2)`, `|g| ≤ D(12P²/x² + 2 + 10P)`
  have hVd : |Vd| ≤ D * (12 * P ^ 2 / x ^ 2 + 2) := by
    rw [eVd, abs_div, abs_of_pos hν, div_le_iff₀ hν]
    have h1 := abs_sub (E * S) μD
    have h2 : |E * S| ≤ 6 * P ^ 2 / x ^ 2 * D := by
      rw [abs_mul, abs_of_nonneg hE0]
      exact mul_le_mul hE2 (hS.trans hCSD) (abs_nonneg _) (by positivity)
    have h3 : (6 * P ^ 2 / x ^ 2 * D + D) * 1 ≤ (6 * P ^ 2 / x ^ 2 * D + D) * (2 * ν) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linear_combination h1 + h2 + hμD + h3
  have hg : |g| ≤ D * (12 * P ^ 2 / x ^ 2 + 2 + 10 * P) := by
    rw [eg]
    have h1 := abs_sub Vd (hd * ρr)
    have h2 : |hd * ρr| ≤ 2 * D * x * (5 * P / x) := by
      rw [abs_mul]; exact mul_le_mul hhd hρr5 (abs_nonneg _) (by positivity)
    have e : 2 * D * x * (5 * P / x) = D * (10 * P) := by field_simp; ring
    linear_combination h1 + hVd + h2 + e
  have hgK : |g| ≤ 900 * D * K ^ 2 := by
    have h2 : 12 * (P ^ 2 / x ^ 2) ≤ 768 * K ^ 2 := by linarith
    have h3 : 2 ≤ 12 * K ^ 2 := by linarith
    have h4 : 10 * P ≤ 120 * K ^ 2 := by linarith
    have h5 : 12 * P ^ 2 / x ^ 2 + 2 + 10 * P ≤ 900 * K ^ 2 := by
      have e : 12 * P ^ 2 / x ^ 2 = 12 * (P ^ 2 / x ^ 2) := by ring
      have h6 : 0 ≤ K ^ 2 := sq_nonneg K
      linear_combination e + h2 + h3 + h4 + 0 * h6
    have := mul_le_mul_of_nonneg_left h5 hD0
    linear_combination hg + this
  -- `|ρ̇_r|`
  have hrdK : |rd| ≤ 900 * D * K := by
    rw [erd, abs_div, abs_of_pos hK0, div_le_iff₀ hK0]
    linear_combination hgK
  have hrdB : |rd| ≤ 3 * D * (12 * P ^ 2 + 2 + 10 * P) := by
    rw [erd, abs_div, abs_of_pos hK0, div_le_iff₀ hK0]
    have h1 : 12 * P ^ 2 / x ^ 2 ≤ 12 * P ^ 2 := div_le_self (by positivity) (by nlinarith)
    have h2 : D * (12 * P ^ 2 / x ^ 2 + 2 + 10 * P) ≤ D * (12 * P ^ 2 + 2 + 10 * P) :=
      mul_le_mul_of_nonneg_left (by linarith) hD0
    have h3 : 1 / 3 ≤ K := le_trans (by linarith) hK1
    have h4 : D * (12 * P ^ 2 + 2 + 10 * P) * 1 ≤ D * (12 * P ^ 2 + 2 + 10 * P) * (3 * K) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linear_combination hg + h2 + h4
  -- `|V̇'| ≤ 48P²D/x³`, `|g'| ≤ D(3192K²/x + 4622K)`
  have hVdd : |Vdd| ≤ 48 * P ^ 2 * D / x ^ 3 := by
    rw [eVdd, abs_div, abs_of_pos hν, div_le_iff₀ hν]
    have h1 := abs_add_le (Ed * S) (E * Sd)
    have h2 : |Ed * S| ≤ 18 * P ^ 2 / x ^ 3 * D := by
      rw [abs_mul]; exact mul_le_mul hEd2 (hS.trans hCSD) (abs_nonneg _) (by positivity)
    have h3 : |E * Sd| ≤ 6 * P ^ 2 / x ^ 2 * (D / x ^ 2) := by
      rw [abs_mul, abs_of_nonneg hE0]
      exact mul_le_mul hE2 (hSd.trans (div_le_div_of_nonneg_right hCSdD (by positivity)))
        (abs_nonneg _) (by positivity)
    have h4 : 6 * P ^ 2 * D / x ^ 4 ≤ 6 * P ^ 2 * D / x ^ 3 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ hx (by norm_num : 3 ≤ 4))
    have e1 : 6 * P ^ 2 / x ^ 2 * (D / x ^ 2) = 6 * P ^ 2 * D / x ^ 4 := by ring
    have h5 : 24 * P ^ 2 * D / x ^ 3 * 1 ≤ 24 * P ^ 2 * D / x ^ 3 * (2 * ν) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e2 : 18 * P ^ 2 / x ^ 3 * D = 18 * P ^ 2 * D / x ^ 3 := by ring
    have e3 : 24 * P ^ 2 * D / x ^ 3 = 18 * P ^ 2 * D / x ^ 3 + 6 * P ^ 2 * D / x ^ 3 := by ring
    have e4 : 48 * P ^ 2 * D / x ^ 3 * ν = 24 * P ^ 2 * D / x ^ 3 * (2 * ν) := by ring
    linear_combination h1 + h2 + h3 + e1 + h4 + e2 + h5 - e3 - e4
  have hgd : |gd| ≤ D * (3192 * K ^ 2 / x + 4622 * K) := by
    rw [egd]
    have h1 := abs_sub Vdd (aD * 1 / ν * ρr + hd * ρrd)
    have h2 := abs_add_le (aD * 1 / ν * ρr) (hd * ρrd)
    have h3 : |aD * 1 / ν * ρr| ≤ 2 * D * (5 * P / x) := by
      rw [abs_mul, mul_one, abs_div, abs_of_pos hν]
      have h4 : |aD| / ν ≤ 2 * D := by
        rw [div_le_iff₀ hν]
        have h5 : D * 1 ≤ D * (2 * ν) := mul_le_mul_of_nonneg_left (by linarith) hD0
        linear_combination haD + h5
      exact mul_le_mul h4 hρr5 (abs_nonneg _) (by positivity)
    have h5 : |hd * ρrd| ≤ 2 * D * x * (2311 * K / x) := by
      rw [abs_mul]; exact mul_le_mul hhd hρrd (abs_nonneg _) (by positivity)
    have e1 : 2 * D * x * (2311 * K / x) = D * (4622 * K) := by field_simp; ring
    have h6 : 48 * P ^ 2 * D / x ^ 3 ≤ D * (3072 * K ^ 2 / x) := by
      have e : 48 * P ^ 2 * D / x ^ 3 = D * (48 * (P ^ 2 / x ^ 2) / x) := by field_simp
      rw [e]
      apply mul_le_mul_of_nonneg_left _ hD0
      apply div_le_div_of_nonneg_right _ hx0.le
      linarith
    have h7 : 2 * D * (5 * P / x) ≤ D * (120 * K ^ 2 / x) := by
      have e : 2 * D * (5 * P / x) = D * (10 * P / x) := by ring
      rw [e]
      apply mul_le_mul_of_nonneg_left _ hD0
      apply div_le_div_of_nonneg_right _ hx0.le
      linarith
    have e2 : D * (3192 * K ^ 2 / x + 4622 * K) =
        D * (3072 * K ^ 2 / x) + D * (120 * K ^ 2 / x) + D * (4622 * K) := by ring
    linear_combination h1 + hVdd + h2 + h3 + h5 + e1 + h6 + h7 - e2
  -- `|ρ̇_r'| ≤ 4.2·10⁶DK/x`
  have hrdd : |rdd| ≤ 4200000 * D * K / x := by
    rw [erdd, abs_div, abs_of_pos (by positivity : 0 < K ^ 2), div_le_iff₀ (by positivity)]
    have h1 := abs_sub (gd * K) (g * krd)
    have h2 : |gd * K| ≤ D * (3192 * K ^ 2 / x + 4622 * K) * K := by
      rw [abs_mul, abs_of_pos hK0]; exact mul_le_mul_of_nonneg_right hgd hK0.le
    have h3 : |g * krd| ≤ 900 * D * K ^ 2 * (4618 * K / x) := by
      rw [abs_mul]; exact mul_le_mul hgK hkrd (abs_nonneg _) (by positivity)
    have h4 : D * (4622 * K) * K * 1 ≤ D * (4622 * K) * K * (3 * K / x) :=
      mul_le_mul_of_nonneg_left hK7 (by positivity)
    have h5 : 0 ≤ D * K ^ 3 / x := by positivity
    have e1 : D * (3192 * K ^ 2 / x + 4622 * K) * K =
        3192 * (D * K ^ 3 / x) + D * (4622 * K) * K := by ring
    have e2 : D * (4622 * K) * K * (3 * K / x) = 13866 * (D * K ^ 3 / x) := by ring
    have e3 : 900 * D * K ^ 2 * (4618 * K / x) = 4156200 * (D * K ^ 3 / x) := by ring
    have e4 : 4200000 * D * K / x * K ^ 2 = 4200000 * (D * K ^ 3 / x) := by ring
    linear_combination h1 + h2 + h3 + e1 + h4 + e2 + e3 - e4 + 26742 * h5
  -- the forcing and the kernel
  have hkσ : K / 2 ≤ K + 2 * σ := by
    have h1 := neg_abs_le σ
    have h2 : 12 / x ≤ K / 2 := by
      have e : 12 / x = 24 / x / 2 := by ring
      linarith
    have e : 2 * (6 / x) = 12 / x := by ring
    linear_combination 2 * h1 + 2 * hσ + e + h2
  have hF : |F| ≤ 4220000 * D * K / x := by
    rw [eF]
    have h1 := abs_sub (σ * (hd + 2 * rd)) rdd
    have h2 : |σ * (hd + 2 * rd)| ≤ 6 / x * (2 * D * x + 2 * (900 * D * K)) := by
      rw [abs_mul]
      refine mul_le_mul hσ ?_ (abs_nonneg _) (by positivity)
      have h3 := abs_add_le hd (2 * rd)
      rw [abs_mul, abs_two] at h3
      linear_combination h3 + hhd + 2 * hrdK
    have e : 6 / x * (2 * D * x + 2 * (900 * D * K)) = 12 * D + 10800 * (D * K / x) := by
      field_simp; ring
    have h4 : 12 * D * 1 ≤ 12 * D * (3 * K / x) := mul_le_mul_of_nonneg_left hK7 (by positivity)
    have e2 : 12 * D * (3 * K / x) = 36 * (D * K / x) := by ring
    have h5 : 0 ≤ D * K / x := by positivity
    have e3 : 4200000 * D * K / x = 4200000 * (D * K / x) := by ring
    have e4 : 4220000 * D * K / x = 4220000 * (D * K / x) := by ring
    linear_combination h1 + h2 + e + h4 + e2 + hrdd + e3 - e4 + 9164 * h5
  refine ⟨hrdB, ?_, ?_⟩
  · have h1 : 8440000 * D * (K / 2) / x ≤ 8440000 * D * (K + 2 * σ) / x := by
      apply div_le_div_of_nonneg_right _ hx0.le
      exact mul_le_mul_of_nonneg_left hkσ (by positivity)
    have e : 4220000 * D * K / x = 8440000 * D * (K / 2) / x := by ring
    linear_combination hF + e + h1
  · have : 1 / 3 ≤ K := le_trans (by linarith) hK1
    linarith

set_option maxHeartbeats 32000000 in
/-- **Step 6 of `hotv3:construction` (abstract form).** Let `E > 0` be a potential with
`P²/(50x²) ≤ E ≤ 6P²/x²`, `|E'| ≤ 3E/x`, `Q = a²x²/(4ν²) + (E - μ)/ν`, `ρ_r = -ax/(2ν) + √Q`,
`k_r = 2√Q`, and let `ρ₀` satisfy `|ρ₀ - ρ_r| ≤ 6/x`. If `ρ̇` is a bounded solution of the
linearized Riccati equation `ρ̇' = (2ρ₀ + ax/ν)ρ̇ + ḣρ₀ - V̇` (`ḣ = (ȧx + aṘ)/ν`,
`V̇ = (ES - μ̇)/ν` with `|S| ≤ C_S`, `|S'| ≤ C_S'/x²`), then the derivative of the Riccati
correction `σ̇ = ρ̇ - ρ̇_r`, `ρ̇_r = (V̇ - ḣρ_r)/k_r`, satisfies `|σ̇| ≤ 2·10⁷D/x` with
`D = |ȧ| + a|Ṙ| + |μ̇| + C_S + C_S'`. -/
theorem sigma_dot_bound {ν a₀ R₀ μ₀ P aD RD μD CS CSd Cρd : ℝ} {E Ed S Sd ρ₀ ρD : ℝ → ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (ha : 1 ≤ a₀) (hR : 1 ≤ R₀) (hP : 400 ≤ P)
    (hμ : 0 ≤ μ₀) (hμ8 : 8 * ν * μ₀ ≤ a₀ ^ 2 * R₀ ^ 2) (hμa : 4 * μ₀ ≤ a₀)
    (hCS : 0 ≤ CS) (hCSd : 0 ≤ CSd)
    (hE : ∀ y ≥ (0 : ℝ), HasDerivAt E (Ed y) y) (hEdc : ContinuousOn Ed (Ici 0))
    (hEb : ∀ y ≥ (0 : ℝ), P ^ 2 / (50 * (R₀ + y) ^ 2) ≤ E y ∧ E y ≤ 6 * P ^ 2 / (R₀ + y) ^ 2)
    (hEd : ∀ y ≥ (0 : ℝ), |Ed y| ≤ 3 * E y / (R₀ + y))
    (hS : ∀ y ≥ (0 : ℝ), HasDerivAt S (Sd y) y) (hSdc : ContinuousOn Sd (Ici 0))
    (hSb : ∀ y ≥ (0 : ℝ), |S y| ≤ CS) (hSd : ∀ y ≥ (0 : ℝ), |Sd y| ≤ CSd / (R₀ + y) ^ 2)
    (hρ₀ : ContinuousOn ρ₀ (Ici 0))
    (hσ₀ : ∀ y ≥ (0 : ℝ), |ρ₀ y - (-(a₀ * (R₀ + y)) / (2 * ν) +
      √(a₀ ^ 2 * (R₀ + y) ^ 2 / (4 * ν ^ 2) + (E y - μ₀) / ν))| ≤ 6 / (R₀ + y))
    (hρD : ∀ y ≥ (0 : ℝ), HasDerivAt ρD ((2 * ρ₀ y + a₀ * (R₀ + y) / ν) * ρD y +
      ((aD * (R₀ + y) + a₀ * RD) / ν * ρ₀ y - (E y * S y - μD) / ν)) y)
    (hρDb : ∀ y ≥ (0 : ℝ), |ρD y| ≤ Cρd) :
    ∀ y ≥ (0 : ℝ), |ρD y - ((E y * S y - μD) / ν - (aD * (R₀ + y) + a₀ * RD) / ν *
        (-(a₀ * (R₀ + y)) / (2 * ν) + √(a₀ ^ 2 * (R₀ + y) ^ 2 / (4 * ν ^ 2) + (E y - μ₀) / ν))) /
        (2 * √(a₀ ^ 2 * (R₀ + y) ^ 2 / (4 * ν ^ 2) + (E y - μ₀) / ν))| ≤
      2 * 10 ^ 7 * (|aD| + a₀ * |RD| + |μD| + CS + CSd) / (R₀ + y) := by
  have hν : 0 < ν := by linarith
  have ha0 : 0 < a₀ := by linarith
  have hR0 : 0 < R₀ := by linarith
  have hP0 : 0 < P := by linarith
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = |aD| + a₀ * |RD| + |μD| + CS + CSd := ⟨_, rfl⟩
  rw [← hDdef]
  have hD0 : 0 ≤ D := by rw [hDdef]; positivity
  -- the explicit functions
  set Qf : ℝ → ℝ := fun t => a₀ ^ 2 * (R₀ + t) ^ 2 / (4 * ν ^ 2) + (E t - μ₀) / ν with hQf
  set Qd : ℝ → ℝ := fun t => a₀ ^ 2 * (R₀ + t) / (2 * ν ^ 2) + Ed t / ν with hQd
  set ρr : ℝ → ℝ := fun t => -(a₀ * (R₀ + t)) / (2 * ν) + √(Qf t) with hρr
  set kr : ℝ → ℝ := fun t => 2 * √(Qf t) with hkr
  set hd : ℝ → ℝ := fun t => (aD * (R₀ + t) + a₀ * RD) / ν with hhd
  set Vd : ℝ → ℝ := fun t => (E t * S t - μD) / ν with hVd
  set g : ℝ → ℝ := fun t => Vd t - hd t * ρr t with hg
  set rd : ℝ → ℝ := fun t => g t / kr t with hrd
  set sQd : ℝ → ℝ := fun t => Qd t / (2 * √(Qf t)) with hsQd
  set ρrd : ℝ → ℝ := fun t => -(a₀ / (2 * ν)) * 1 + sQd t with hρrd
  set krd : ℝ → ℝ := fun t => 2 * sQd t with hkrd
  set Vdd : ℝ → ℝ := fun t => (Ed t * S t + E t * Sd t) / ν with hVdd
  set gd : ℝ → ℝ := fun t => Vdd t - (aD * 1 / ν * ρr t + hd t * ρrd t) with hgd
  set rdd : ℝ → ℝ := fun t => (gd t * kr t - g t * krd t) / kr t ^ 2 with hrdd
  set k : ℝ → ℝ := fun t => 2 * ρ₀ t + a₀ * (R₀ + t) / ν with hk
  set F : ℝ → ℝ := fun t => (ρ₀ t - ρr t) * (hd t + 2 * rd t) - rdd t with hF
  -- pointwise facts
  have hroot : ∀ t ≥ (0 : ℝ), a₀ * (R₀ + t) / (6 * ν) + P / (16 * (R₀ + t)) ≤ √(Qf t) ∧
      |ρr t| ≤ 4 * P / (R₀ + t) + 1 / (2 * (R₀ + t)) := by
    intro t ht
    have hx : 0 < R₀ + t := by linarith
    have hμ8' : 8 * ν * μ₀ ≤ a₀ ^ 2 * (R₀ + t) ^ 2 := by
      have : a₀ ^ 2 * R₀ ^ 2 ≤ a₀ ^ 2 * (R₀ + t) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR0.le (by linarith) 2) (sq_nonneg a₀)
      linarith
    obtain ⟨h1, h2⟩ := hEb t ht
    exact rhoR_bounds_abs hν1 hν2 ha0 hx hμ hμ8' hμa hP0.le h1 h2
  have hsQpos : ∀ t ≥ (0 : ℝ), 0 < √(Qf t) := by
    intro t ht
    have hx : 0 < R₀ + t := by linarith
    exact lt_of_lt_of_le (by positivity) (hroot t ht).1
  have hQpos : ∀ t ≥ (0 : ℝ), 0 < Qf t := fun t ht => Real.sqrt_pos.mp (hsQpos t ht)
  have hkr0 : ∀ t ≥ (0 : ℝ), 0 < kr t := fun t ht => by
    show 0 < 2 * √(Qf t); linarith [hsQpos t ht]
  -- derivatives
  have dQ : ∀ t ≥ (0 : ℝ), HasDerivAt Qf (Qd t) t := by
    intro t ht
    have h1 := (((hasDerivAt_pow 2 (R₀ + t)).comp_const_add R₀ t).const_mul (a₀ ^ 2)).div_const
      (4 * ν ^ 2)
    have h2 := ((hE t ht).sub_const μ₀).div_const ν
    refine (h1.fun_add h2).congr_deriv ?_
    show a₀ ^ 2 * (↑2 * (R₀ + t) ^ (2 - 1)) / (4 * ν ^ 2) + Ed t / ν =
      a₀ ^ 2 * (R₀ + t) / (2 * ν ^ 2) + Ed t / ν
    push_cast; field_simp; ring
  have dsQ : ∀ t ≥ (0 : ℝ), HasDerivAt (fun t => √(Qf t)) (sQd t) t := fun t ht =>
    (dQ t ht).sqrt (hQpos t ht).ne'
  have dlin : ∀ t, HasDerivAt (fun t => -(a₀ * (R₀ + t)) / (2 * ν)) (-(a₀ / (2 * ν)) * 1) t := by
    intro t
    have := ((hasDerivAt_id t).const_add R₀).const_mul (-(a₀ / (2 * ν)))
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    show -(a₀ * (R₀ + x)) / (2 * ν) = -(a₀ / (2 * ν)) * (R₀ + x)
    field_simp
  have dρr : ∀ t ≥ (0 : ℝ), HasDerivAt ρr (ρrd t) t := fun t ht => (dlin t).fun_add (dsQ t ht)
  have dkr : ∀ t ≥ (0 : ℝ), HasDerivAt kr (krd t) t := fun t ht => (dsQ t ht).const_mul 2
  have dhd : ∀ t, HasDerivAt hd (aD * 1 / ν) t := fun t =>
    ((((hasDerivAt_id t).const_add R₀).const_mul aD).add_const (a₀ * RD)).div_const ν
  have dVd : ∀ t ≥ (0 : ℝ), HasDerivAt Vd (Vdd t) t := fun t ht =>
    (((hE t ht).fun_mul (hS t ht)).sub_const μD).div_const ν
  have dg : ∀ t ≥ (0 : ℝ), HasDerivAt g (gd t) t := fun t ht =>
    (dVd t ht).fun_sub ((dhd t).fun_mul (dρr t ht))
  have drd : ∀ t ≥ (0 : ℝ), HasDerivAt rd (rdd t) t := fun t ht =>
    (dg t ht).fun_div (dkr t ht) (hkr0 t ht).ne'
  -- the equation for `σ̇ = ρ̇ - ρ̇_r`
  have deq : ∀ t ≥ (0 : ℝ), HasDerivAt (fun t => ρD t - rd t)
      (k t * (ρD t - rd t) + F t) t := by
    intro t ht
    have hk0 := (hkr0 t ht).ne'
    have hgk : rd t * kr t = g t := by
      show g t / kr t * kr t = g t
      field_simp
    have e1 : kr t = 2 * ρr t + a₀ * (R₀ + t) / ν := by
      show 2 * √(Qf t) = 2 * (-(a₀ * (R₀ + t)) / (2 * ν) + √(Qf t)) + a₀ * (R₀ + t) / ν
      field_simp; ring
    have e2 : g t = (E t * S t - μD) / ν - (aD * (R₀ + t) + a₀ * RD) / ν * ρr t := rfl
    refine ((hρD t ht).fun_sub (drd t ht)).congr_deriv ?_
    show (2 * ρ₀ t + a₀ * (R₀ + t) / ν) * ρD t +
        ((aD * (R₀ + t) + a₀ * RD) / ν * ρ₀ t - (E t * S t - μD) / ν) - rdd t =
      (2 * ρ₀ t + a₀ * (R₀ + t) / ν) * (ρD t - rd t) +
        ((ρ₀ t - ρr t) * ((aD * (R₀ + t) + a₀ * RD) / ν + 2 * rd t) - rdd t)
    clear_value F k rdd gd Vdd krd ρrd sQd rd g Vd hd kr ρr Qd Qf
    linear_combination hgk - rd t * e1 + e2
  -- pointwise scalar estimates
  have hpt : ∀ t ≥ (0 : ℝ), |rd t| ≤ 3 * D * (12 * P ^ 2 + 2 + 10 * P) ∧
      |F t| ≤ 8440000 * D * k t / (R₀ + t) ∧ 1 / 6 ≤ k t := by
    intro t ht
    have hx1 : 1 ≤ R₀ + t := by linarith
    obtain ⟨hsq, hρrb⟩ := hroot t ht
    obtain ⟨hE1, hE2⟩ := hEb t ht
    have hE0 : 0 ≤ E t := le_trans (by positivity) hE1
    have hK : a₀ * (R₀ + t) / (3 * ν) + P / (8 * (R₀ + t)) ≤ kr t := by
      show a₀ * (R₀ + t) / (3 * ν) + P / (8 * (R₀ + t)) ≤ 2 * √(Qf t)
      have e1 : a₀ * (R₀ + t) / (3 * ν) = 2 * (a₀ * (R₀ + t) / (6 * ν)) := by field_simp; ring
      have e2 : P / (8 * (R₀ + t)) = 2 * (P / (16 * (R₀ + t))) := by field_simp; ring
      linarith
    have hk_eq : k t = kr t + 2 * (ρ₀ t - ρr t) := by
      show 2 * ρ₀ t + a₀ * (R₀ + t) / ν =
        2 * √(Qf t) + 2 * (ρ₀ t - (-(a₀ * (R₀ + t)) / (2 * ν) + √(Qf t)))
      field_simp; ring
    have h := sigma_scalar (ν := ν) (a₀ := a₀) (P := P) (x := R₀ + t) (K := kr t) (E := E t)
      (Ed := Ed t) (S := S t) (Sd := Sd t) (σ := ρ₀ t - ρr t) (ρr := ρr t) (aD := aD) (RD := RD)
      (μD := μD) (CS := CS) (CSd := CSd) (D := D) (Qd := Qd t) (sQd := sQd t) (ρrd := ρrd t)
      (krd := krd t) (hd := hd t) (Vd := Vd t) (g := g t) (rd := rd t) (Vdd := Vdd t) (gd := gd t)
      (rdd := rdd t) (F := F t) hν1 hν2 ha hP hx1 hK hE0 hE2 (hEd t ht) (hSb t ht) (hSd t ht)
      (hσ₀ t ht) hρrb hDdef hCS hCSd rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rw [← hk_eq] at h
    exact h
  -- continuity of the forcing
  have hcρr : ContinuousOn ρr (Ici 0) := continuousOn_of_hasDerivAt_Ici dρr
  have hcrd : ContinuousOn rd (Ici 0) := continuousOn_of_hasDerivAt_Ici drd
  have hckr : ContinuousOn kr (Ici 0) := continuousOn_of_hasDerivAt_Ici dkr
  have hcg : ContinuousOn g (Ici 0) := continuousOn_of_hasDerivAt_Ici dg
  have hcE : ContinuousOn E (Ici 0) := continuousOn_of_hasDerivAt_Ici hE
  have hcS : ContinuousOn S (Ici 0) := continuousOn_of_hasDerivAt_Ici hS
  have hcsQ : ContinuousOn (fun t => √(Qf t)) (Ici 0) := continuousOn_of_hasDerivAt_Ici dsQ
  have hcsQd : ContinuousOn sQd (Ici 0) := by
    have h1 : ContinuousOn Qd (Ici 0) :=
      (by fun_prop : Continuous fun t : ℝ => a₀ ^ 2 * (R₀ + t) / (2 * ν ^ 2)).continuousOn.add
        (hEdc.div_const ν)
    exact h1.div (continuousOn_const.mul hcsQ) fun t ht => by
      have := hsQpos t ht; positivity
  have hcρrd : ContinuousOn ρrd (Ici 0) := continuousOn_const.add hcsQd
  have hckrd : ContinuousOn krd (Ici 0) := continuousOn_const.mul hcsQd
  have hcVdd : ContinuousOn Vdd (Ici 0) :=
    ((hEdc.mul hcS).add (hcE.mul hSdc)).div_const ν
  have hchd : ContinuousOn hd (Ici 0) :=
    (by fun_prop : Continuous fun t : ℝ => (aD * (R₀ + t) + a₀ * RD) / ν).continuousOn
  have hcgd : ContinuousOn gd (Ici 0) :=
    hcVdd.sub ((continuousOn_const.mul hcρr).add (hchd.mul hcρrd))
  have hcrdd : ContinuousOn rdd (Ici 0) :=
    ((hcgd.mul hckr).sub (hcg.mul hckrd)).div (hckr.pow 2) fun t ht => by
      have := hkr0 t ht; positivity
  have hcF : ContinuousOn F (Ici 0) :=
    ((hρ₀.sub hcρr).mul (hchd.add (continuousOn_const.mul hcrd))).sub hcrdd
  have hck : ContinuousOn k (Ici 0) :=
    (continuousOn_const.mul hρ₀).add
      (by fun_prop : Continuous fun t : ℝ => a₀ * (R₀ + t) / ν).continuousOn
  -- the kernel inequality
  intro y hy
  have hx : 0 < R₀ + y := by linarith
  have hb := bdd_sol_le' (k := k) (F := F) (e := fun t => ρD t - rd t) (y := y) (c := 1 / 6)
    (G := 8440000 * D / (R₀ + y)) (B := Cρd + 3 * D * (12 * P ^ 2 + 2 + 10 * P))
    (hck.mono (Ici_subset_Ici.mpr hy)) (by norm_num) (fun t ht => (hpt t (hy.trans ht)).2.2)
    (hcF.mono (Ici_subset_Ici.mpr hy)) (fun t ht => deq t (hy.trans ht))
    (fun t ht => by
      have h1 := abs_sub (ρD t) (rd t)
      linarith [hρDb t (hy.trans ht), (hpt t (hy.trans ht)).1])
    (fun t ht => by
      have ht0 : 0 ≤ t := hy.trans ht
      obtain ⟨-, h2, h3⟩ := hpt t ht0
      refine h2.trans ?_
      have hk0 : 0 ≤ k t := le_trans (by norm_num) h3
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) hx]
      have := mul_le_mul_of_nonneg_left (by linarith : R₀ + y ≤ R₀ + t)
        (by positivity : (0 : ℝ) ≤ 8440000 * D * k t)
      linarith)
  refine hb.trans ?_
  apply div_le_div_of_nonneg_right _ hx.le
  nlinarith

/-! ### Step 6 in the regime -/

/-- The smallness `Zb_* ≤ 10⁻²⁰` in the regime. -/
lemma HotReg.small_Zb {C₀ c₀ β ν a μ lam s : ℝ} (h : HotReg C₀ c₀ β ν a μ lam s) :
    cutZ β * (Pstar a ^ 2 * hotA β lam s / a) ≤ 1 / 10 ^ 20 := by
  have h' := h
  obtain ⟨hβ, hν, ha, ha3, hP, hμ0, hμC, hlam, hs⟩ := h'
  have hD := hotData_regime hν hβ ha ha3 hP hμ0 hμC hlam hs
  have hc := abs_nonneg c₀
  have hC := abs_nonneg C₀
  obtain ⟨ha5, -, hP2, hR1, hR2⟩ := hot_numeric (by linarith : |c₀| + 50000 ≤ log β) ha
  obtain ⟨hA0, hA1, -⟩ := hotA_bounds (by linarith) hlam hs
  have hsm := hD.hsmall
  have hΘ := hD.hTheta
  have hν0 : 0 < ν := by linarith [hν.1]
  have ha0 : 0 < a := by linarith
  have he : 2 < exp 1 := by linarith [exp_one_gt_d9]
  set L := log β with hL
  have hL0 : 60000 ≤ L := by linarith
  -- `8P²A ≤ aδ`
  have h1 : 8 * (Pstar a ^ 2 * hotA β lam s) ≤ a * hotδ β := by
    have h2 : 1 ≤ 1 / ν := by rw [le_div_iff₀ hν0]; linarith [hν.2]
    have h3 : 0 ≤ Pstar a ^ 2 * hotA β lam s := by positivity
    have h4 : 2 ≤ (1 / ν) * exp 1 * hotTheta ν (hotR c₀ β a) (2 * Pstar a ^ 2) (Pstar a / 5)
        (Pstar a / 20) := by
      have h6 : 2 ≤ (1 / ν) * exp 1 := by nlinarith
      nlinarith
    have e : 2 * (1 / ν) * exp 1 * (2 * Pstar a ^ 2) * hotA β lam s *
        hotTheta ν (hotR c₀ β a) (2 * Pstar a ^ 2) (Pstar a / 5) (Pstar a / 20) =
        4 * ((1 / ν) * exp 1 * hotTheta ν (hotR c₀ β a) (2 * Pstar a ^ 2) (Pstar a / 5)
          (Pstar a / 20)) * (Pstar a ^ 2 * hotA β lam s) := by ring
    nlinarith
  -- `δ_β ≤ 720/(1.7L)⁶`
  have h5 : (17 / 10 * L) ^ 6 / (6 : ℕ).factorial ≤ exp (17 / 10 * L) :=
    Real.pow_div_factorial_le_exp (x := 17 / 10 * L) (by positivity) 6
  have hδ : hotδ β * ((17 / 10 * L) ^ 6 / (6 : ℕ).factorial) ≤ 1 := by
    unfold hotδ
    rw [← hL]
    have h6 : exp (-(17 / 10 * L)) * exp (17 / 10 * L) = 1 := by rw [← exp_add]; simp
    have := mul_le_mul_of_nonneg_left h5 (exp_pos (-(17 / 10 * L))).le
    linarith
  have hfac : ((6 : ℕ).factorial : ℝ) = 720 := by norm_num [Nat.factorial]
  rw [hfac] at hδ
  -- combine: `Zb ≤ 6L·δ/8 ≤ 6L·720/(8(1.7L)⁶)`
  have hb : Pstar a ^ 2 * hotA β lam s / a ≤ hotδ β / 8 := by
    rw [div_le_iff₀ ha0]; linarith
  have hZ : cutZ β = 6 * L := rfl
  rw [hZ]
  have hδ0 : 0 ≤ hotδ β := by unfold hotδ; positivity
  have h7 : 6 * L * (Pstar a ^ 2 * hotA β lam s / a) ≤ 6 * L * (hotδ β / 8) :=
    mul_le_mul_of_nonneg_left hb (by positivity)
  have h8 : 6 * L * (hotδ β / 8) ≤ 1 / 10 ^ 20 := by
    have h9 : (17 / 10 * L) ^ 6 / 720 ≥ 6 * L * 10 ^ 20 / 8 := by
      rw [ge_iff_le, div_le_div_iff₀ (by norm_num) (by norm_num)]
      have hL5 : (60000 : ℝ) ^ 5 ≤ L ^ 5 := pow_le_pow_left₀ (by norm_num) hL0 5
      have e : (17 / 10 * L) ^ 6 * 8 = (17 / 10) ^ 6 * 8 * L * L ^ 5 := by ring
      rw [e]
      have h10 : 6 * L * 10 ^ 20 * 720 ≤ (17 / 10) ^ 6 * 8 * L * (60000 : ℝ) ^ 5 := by
        have : (6 * 10 ^ 20 * 720 : ℝ) ≤ (17 / 10) ^ 6 * 8 * (60000 : ℝ) ^ 5 := by norm_num
        nlinarith
      have h11 : (17 / 10) ^ 6 * 8 * L * (60000 : ℝ) ^ 5 ≤ (17 / 10) ^ 6 * 8 * L * L ^ 5 :=
        mul_le_mul_of_nonneg_left hL5 (by positivity)
      linarith
    have h12 : hotδ β * (6 * L * 10 ^ 20 / 8) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left h9 hδ0
      linarith
    have e2 : 6 * L * (hotδ β / 8) = hotδ β * (6 * L * 10 ^ 20 / 8) / 10 ^ 20 := by
      field_simp
    rw [e2]
    exact div_le_div_of_nonneg_right h12 (by norm_num)
  linarith

/-- **Differentiating `∫₀^y τ`** from the weighted uniform derivative of `τ`. -/
lemma hasDerivAt_integral_of_wUDeriv {τ : ℝ → ℝ → ℝ} {τD : ℝ → ℝ} {R₀ t₀ y : ℝ}
    (hR : 1 ≤ R₀) (hy : 0 ≤ y)
    (hU : UDeriv (Ici (0 : ℝ)) (fun u t => (R₀ + u) ^ 2 * τ t u) (fun u => (R₀ + u) ^ 2 * τD u) t₀)
    (hc : ∀ᶠ t in 𝓝 t₀, ContinuousOn (τ t) (Ici 0)) (hcD : ContinuousOn τD (Ici 0)) :
    HasDerivAt (fun t => ∫ u in (0 : ℝ)..y, τ t u) (∫ u in (0 : ℝ)..y, τD u) t₀ := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc0
  have hc0' := hc.self_of_nhds
  filter_upwards [hU (c / (y + 1)) (by positivity), hc] with t ht hct
  simp only [Real.norm_eq_abs, smul_eq_mul]
  have hint : (∫ u in (0 : ℝ)..y, τ t u) - (∫ u in (0 : ℝ)..y, τ t₀ u) -
      (t - t₀) * (∫ u in (0 : ℝ)..y, τD u) =
      ∫ u in (0 : ℝ)..y, (τ t u - τ t₀ u - (t - t₀) * τD u) := by
    rw [intervalIntegral.integral_sub ((intervalIntegrable_of_Ici hct hy).sub
      (intervalIntegrable_of_Ici hc0' hy)) ((intervalIntegrable_of_Ici hcD hy).const_mul _),
      intervalIntegral.integral_sub (intervalIntegrable_of_Ici hct hy)
        (intervalIntegrable_of_Ici hc0' hy), intervalIntegral.integral_const_mul]
  rw [hint]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := y)
    (C := c / (y + 1) * |t - t₀|)
    (f := fun u => τ t u - τ t₀ u - (t - t₀) * τD u) (fun u hu => by
      rw [Set.uIoc_of_le hy] at hu
      have hu0 : (0 : ℝ) ≤ u := hu.1.le
      have h2 := ht u hu0
      have hx : 1 ≤ (R₀ + u) ^ 2 := by nlinarith
      have e : (R₀ + u) ^ 2 * τ t u - (R₀ + u) ^ 2 * τ t₀ u - (t - t₀) * ((R₀ + u) ^ 2 * τD u) =
          (R₀ + u) ^ 2 * (τ t u - τ t₀ u - (t - t₀) * τD u) := by ring
      rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (R₀ + u) ^ 2)] at h2
      rw [Real.norm_eq_abs]
      have h3 : |τ t u - τ t₀ u - (t - t₀) * τD u| ≤
          (R₀ + u) ^ 2 * |τ t u - τ t₀ u - (t - t₀) * τD u| :=
        le_mul_of_one_le_left (abs_nonneg _) hx
      linarith)
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hy] at h1
  refine h1.trans ?_
  have h4 : c / (y + 1) * |t - t₀| * y ≤ c * |t - t₀| := by
    have e : c / (y + 1) * |t - t₀| * y = c * |t - t₀| * (y / (y + 1)) := by ring
    rw [e]
    exact mul_le_of_le_one_right (by positivity) (by rw [div_le_one (by linarith)]; linarith)
  exact h4

set_option maxHeartbeats 64000000 in
/-- **Step 6 of `hotv3:construction` in the paper's regime** (`hotv3:derivativebounds`, second
part): along every curve `t ↦ (a, μ, λ, s)` differentiable at `t₀` in the regime, the Riccati
correction `σ = -f'/f - ρ_r` of every family of hot solutions is differentiable at `t₀` at every
fixed `y = x - R ≥ 0`, with `|∂σ(x)| ≤ 10⁹H/x`, `H = |a'| + |μ'| + |λ'| + |s'|`. -/
theorem hot_region_sigma {C₀ c₀ β ν : ℝ} {a μ lam s : ℝ → ℝ} {t₀ a' μ' lam' s' : ℝ}
    (ha : HasDerivAt a a' t₀) (hμ : HasDerivAt μ μ' t₀) (hl : HasDerivAt lam lam' t₀)
    (hs : HasDerivAt s s' t₀) {F F' V V' : ℝ → ℝ → ℝ}
    (hreg : ∀ᶠ t in 𝓝 t₀, HotReg C₀ c₀ β ν (a t) (μ t) (lam t) (s t))
    (hsol : ∀ᶠ t in 𝓝 t₀,
      HotRegionSol ν (a t) (μ t) c₀ β (lam t) (s t) (F t) (F' t) (V t) (V' t)) :
    ∀ y ≥ (0 : ℝ), ∃ σD : ℝ,
      HasDerivAt (fun t => hotRhoY (F t) (F' t) (hotR c₀ β (a t)) y -
        rhoR ν (a t) (μ t) (fun x => exp (V t x)) (hotR c₀ β (a t) + y)) σD t₀ ∧
      |σD| ≤ 10 ^ 9 * (|a'| + |μ'| + |lam'| + |s'|) / (hotR c₀ β (a t₀) + y) := by
  obtain ⟨ρD, τD, hUτ, hUρ, hτDb, hρDb, hC, hWDb⟩ := hot_region_C1 ha hμ hl hs hreg hsol
  have hreg0 := hreg.self_of_nhds
  have hS0 := hsol.self_of_nhds
  obtain ⟨hν1, hν2, ha5, hP2, hR1, hR2, hA0, hA1, hμ0, hμa, hμ8, hsm⟩ := hreg0.facts
  have hZb := hreg0.small_Zb
  have hreg0' := hreg0
  obtain ⟨hβ, -, haβ, -, -, -, -, hlam, hsab⟩ := hreg0'
  have hν0 : 0 < ν := by linarith
  have ha0 : 0 < a t₀ := by linarith
  have hlam0 : 0 < lam t₀ := by have := (abs_le.mp hlam).1; linarith
  have hRd := hasDerivAt_hotR_curve (c₀ := c₀) (β := β) ha ha0
  have ha1 : ∀ᶠ t in 𝓝 t₀, 1 ≤ a t := hreg.mono fun t ht => by
    obtain ⟨-, -, h, -⟩ := ht.facts; linarith
  have hR1e : ∀ᶠ t in 𝓝 t₀, 1 ≤ hotR c₀ β (a t) := hreg.mono fun t ht => by
    obtain ⟨-, -, -, -, h, -⟩ := ht.facts; exact h
  have hW := ud_freeW (c₀ := c₀) (β := β) hν0 ha ha1 hl hs hlam0 hR1e
  -- the system at `t₀` and nearby
  have hS0' := hS0
  obtain ⟨hsys0, hfR0, hwR0, -, hσcls0, -, -, hfpos0, -⟩ := hS0'
  obtain ⟨hw0, -, hρ0d, hτ0d⟩ := hot_y_system hν0 ha0 hsys0 hfR0 hwR0 hfpos0
  obtain ⟨-, -, hτb0, hEb0, -⟩ := hot_y_bounds hreg0 hS0
  have hsysE : ∀ᶠ t in 𝓝 t₀, ∀ u ≥ (0 : ℝ), V t (hotR c₀ β (a t) + u) =
      hotWY (a t) (hotR c₀ β (a t)) (hotwp ν (a t) β (lam t) (s t)) u +
        ∫ v in (0 : ℝ)..u, hotTauY (a t) (V' t) (hotR c₀ β (a t)) v := by
    filter_upwards [hreg, hsol] with t hrt hst
    obtain ⟨-, -, h5, -⟩ := hrt.facts
    obtain ⟨hsys, hfR, hwR, -, -, -, -, hfpos, -⟩ := hst
    exact (hot_y_system hν0 (by linarith) hsys hfR hwR hfpos).1
  have hcτ : ∀ᶠ t in 𝓝 t₀, ContinuousOn (hotTauY (a t) (V' t) (hotR c₀ β (a t))) (Ici 0) := by
    filter_upwards [hreg, hsol] with t hrt hst
    obtain ⟨-, -, h5, -⟩ := hrt.facts
    obtain ⟨hsys, hfR, hwR, -, -, -, -, hfpos, -⟩ := hst
    exact continuousOn_of_hasDerivAt_Ici (hot_y_system hν0 (by linarith) hsys hfR hwR hfpos).2.2.2
  have hcτD : ContinuousOn τD (Ici 0) := continuousOn_of_hasDerivAt_Ici hC.hτD
  have hcρ0 : ContinuousOn (hotRhoY (F t₀) (F' t₀) (hotR c₀ β (a t₀))) (Ici 0) :=
    continuousOn_of_hasDerivAt_Ici hρ0d
  have hcτ0 : ContinuousOn (hotTauY (a t₀) (V' t₀) (hotR c₀ β (a t₀))) (Ici 0) :=
    continuousOn_of_hasDerivAt_Ici hτ0d
  -- names
  set a₀ := a t₀ with ha₀def
  set R₀ := hotR c₀ β a₀ with hR₀def
  set P₀ := Pstar a₀ with hP₀def
  set A₀ := hotA β (lam t₀) (s t₀) with hA₀def
  set RD := hotRD c₀ β a₀ a' with hRDdef
  set H := |a'| + |μ'| + |lam'| + |s'| with hHdef
  set b₀ := P₀ ^ 2 * A₀ / a₀ with hb₀def
  set WD : ℝ → ℝ := fun y => hotwpD β a₀ (lam t₀) (s t₀) a' lam' s' +
    (hotGD a₀ R₀ a' RD y - hotGD a₀ R₀ a' RD 0) with hWDdef
  set ρ₀ := hotRhoY (F t₀) (F' t₀) R₀ with hρ₀def
  set τ₀ := hotTauY a₀ (V' t₀) R₀ with hτ₀def
  set W₀ := hotWY a₀ R₀ (hotwp ν a₀ β (lam t₀) (s t₀)) with hW₀def
  have hH0 : 0 ≤ H := by rw [hHdef]; positivity
  have hP0 : 0 < P₀ := by nlinarith
  have hR0 : 0 < R₀ := by linarith
  have hZ : cutZ β = 6 * log β := rfl
  have haa : a₀ * 1 ≤ a₀ * (1000 * a₀) := mul_le_mul_of_nonneg_left (by linarith) ha0.le
  have hP4 : 4 ≤ P₀ := by linarith
  -- `|Ṙ| ≤ H/(...)`, `a₀|Ṙ| ≤ H`, `|Ṙ| ≤ H`
  have hRDb : |RD| ≤ (cutZ β + |c₀|) * |a'| / P₀ := by
    have h := abs_hotRD_le (c₀ := c₀) (β := β) (a' := a') (by linarith) hP4
    rwa [abs_of_nonneg (by rw [hZ]; linarith [abs_nonneg C₀, abs_nonneg c₀] : (0 : ℝ) ≤ cutZ β)] at h
  have hZP : a₀ * (cutZ β + |c₀|) ≤ P₀ := by
    have h5 : cutZ β + |c₀| ≤ 7 * a₀ := by rw [hZ]; linarith [abs_nonneg C₀, abs_nonneg c₀]
    have h6 : a₀ * (cutZ β + |c₀|) ≤ a₀ * (7 * a₀) := mul_le_mul_of_nonneg_left h5 ha0.le
    nlinarith
  have ha'H : |a'| ≤ H := by rw [hHdef]; linarith [abs_nonneg μ', abs_nonneg lam', abs_nonneg s']
  have hμ'H : |μ'| ≤ H := by rw [hHdef]; linarith [abs_nonneg a', abs_nonneg lam', abs_nonneg s']
  have haRD : a₀ * |RD| ≤ H := by
    have h1 : a₀ * |RD| ≤ a₀ * ((cutZ β + |c₀|) * |a'| / P₀) := mul_le_mul_of_nonneg_left hRDb ha0.le
    have h2 : a₀ * ((cutZ β + |c₀|) * |a'| / P₀) ≤ |a'| := by
      rw [mul_div_assoc', div_le_iff₀ hP0]
      have := mul_le_mul_of_nonneg_right hZP (abs_nonneg a')
      linarith
    linarith
  have hRDH : |RD| ≤ H := by
    have : |RD| ≤ a₀ * |RD| := le_mul_of_one_le_left (abs_nonneg _) (by linarith)
    linarith
  -- the bound on `τ̇` and its primitive
  have hZb1 : 10 ^ 10 * cutZ β * b₀ * H ≤ H := by
    have h1 : 10 ^ 10 * (cutZ β * b₀) ≤ 1 := by
      have : (10 : ℝ) ^ 10 * (1 / 10 ^ 20) ≤ 1 := by norm_num
      have h2 := mul_le_mul_of_nonneg_left hZb (by norm_num : (0 : ℝ) ≤ 10 ^ 10)
      linarith
    have e : 10 ^ 10 * cutZ β * b₀ * H = 10 ^ 10 * (cutZ β * b₀) * H := by ring
    rw [e]; exact mul_le_of_le_one_left hH0 h1
  have hτD' : ∀ u ≥ (0 : ℝ), |τD u| ≤ 10 ^ 10 * cutZ β * b₀ * H / (R₀ + u) ^ 2 := by
    intro u hu
    have hx : 0 < R₀ + u := by linarith
    rw [le_div_iff₀ (by positivity), mul_comm]; exact hτDb u hu
  have hZ0 : 0 ≤ cutZ β := by rw [hZ]; linarith [abs_nonneg C₀, abs_nonneg c₀]
  have hb0 : 0 ≤ b₀ := by rw [hb₀def]; positivity
  have hN : 0 ≤ 10 ^ 10 * cutZ β * b₀ * H :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hZ0) hb0) hH0
  have hJb : ∀ u ≥ (0 : ℝ), |∫ v in (0 : ℝ)..u, τD (max v 0)| ≤ 10 ^ 10 * cutZ β * b₀ * H := by
    intro u hu
    refine (abs_integral_le_inv_sq_shift hR0 hu hN (fun v hv => ?_)).trans (div_le_self hN hR1)
    rw [max_eq_left hv.1]; exact hτD' v hv.1
  -- extended functions
  have hm : Continuous fun y : ℝ => max y 0 := continuous_id.max continuous_const
  have hmI : ∀ y : ℝ, max y 0 ∈ Ici (0 : ℝ) := fun y => le_max_right y 0
  have hcτ0' : Continuous fun v => τ₀ (max v 0) := hcτ0.comp_continuous hm hmI
  have hcτD' : Continuous fun v => τD (max v 0) := hcτD.comp_continuous hm hmI
  have hcongr : ∀ (g : ℝ → ℝ) (u : ℝ), 0 ≤ u →
      (∫ v in (0 : ℝ)..u, g (max v 0)) = ∫ v in (0 : ℝ)..u, g v := by
    intro g u hu
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [Set.uIcc_of_le hu] at hv
    simp only [max_eq_left hv.1]
  set E : ℝ → ℝ := fun u => exp (W₀ u + ∫ v in (0 : ℝ)..u, τ₀ (max v 0)) with hEdef
  set Ed : ℝ → ℝ := fun u => E u * (vA a₀ (R₀ + u) + τ₀ (max u 0)) with hEddef
  set S : ℝ → ℝ := fun u => WD u + ∫ v in (0 : ℝ)..u, τD (max v 0) with hSdef
  set Sd : ℝ → ℝ := fun u => hotGDy a₀ R₀ a' RD u + τD (max u 0) with hSddef
  have hE : ∀ u ≥ (0 : ℝ), HasDerivAt E (Ed u) u := by
    intro u hu
    have h1 : HasDerivAt W₀ (vA a₀ (R₀ + u)) u :=
      (hasDerivAt_Wfree (R := R₀) (wp := hotwp ν a₀ β (lam t₀) (s t₀)) ha0 (R₀ + u)).comp_const_add R₀ u
    have h2 := (hcτ0'.integral_hasStrictDerivAt 0 u).hasDerivAt
    exact ((h1.fun_add h2).exp).congr_deriv (by ring)
  have hcE : ContinuousOn E (Ici 0) := continuousOn_of_hasDerivAt_Ici hE
  have hEdc : ContinuousOn Ed (Ici 0) :=
    hcE.mul (((continuous_vA ha0).comp (continuous_const.add continuous_id)).continuousOn.add
      hcτ0'.continuousOn)
  have hEeq : ∀ u ≥ (0 : ℝ), E u = exp (W₀ u + ∫ v in (0 : ℝ)..u, τ₀ v) := by
    intro u hu; show exp (W₀ u + ∫ v in (0 : ℝ)..u, τ₀ (max v 0)) = _; rw [hcongr τ₀ u hu]
  have hEb : ∀ u ≥ (0 : ℝ), P₀ ^ 2 / (50 * (R₀ + u) ^ 2) ≤ E u ∧ E u ≤ 6 * P₀ ^ 2 / (R₀ + u) ^ 2 := by
    intro u hu; rw [hEeq u hu]; exact hEb0 u hu
  have hEd : ∀ u ≥ (0 : ℝ), |Ed u| ≤ 3 * E u / (R₀ + u) := by
    intro u hu
    have hx : 0 < R₀ + u := by linarith
    have hx1 : 1 ≤ R₀ + u := by linarith
    show |E u * (vA a₀ (R₀ + u) + τ₀ (max u 0))| ≤ 3 * E u / (R₀ + u)
    rw [max_eq_left hu, abs_mul, abs_of_pos (exp_pos _)]
    have h1 : |vA a₀ (R₀ + u)| ≤ 2 / (R₀ + u) := by
      rw [abs_le]; constructor
      · exact vA_ge ha0 hx
      · have := vA_nonpos ha0 (R₀ + u); have : 0 ≤ 2 / (R₀ + u) := by positivity
        linarith
    have h2 : |τ₀ u| ≤ 1 / (R₀ + u) := by
      obtain ⟨h3, h4⟩ := hτb0 u hu
      rw [abs_of_nonneg h3]
      refine h4.trans ?_
      have h5 : 11 * b₀ ≤ 1 := by
        have : b₀ ≤ 1 / (8 * 10 ^ 20) := hsm
        have : (11 : ℝ) * (1 / (8 * 10 ^ 20)) ≤ 1 := by norm_num
        nlinarith
      rw [div_le_div_iff₀ (by positivity) hx]
      nlinarith
    have h6 := abs_add_le (vA a₀ (R₀ + u)) (τ₀ u)
    have h7 : |vA a₀ (R₀ + u) + τ₀ u| ≤ 3 / (R₀ + u) := by
      have e : 3 / (R₀ + u) = 2 / (R₀ + u) + 1 / (R₀ + u) := by ring
      linarith
    calc exp (W₀ u + ∫ v in (0 : ℝ)..u, τ₀ (max v 0)) * |vA a₀ (R₀ + u) + τ₀ u| ≤
          exp (W₀ u + ∫ v in (0 : ℝ)..u, τ₀ (max v 0)) * (3 / (R₀ + u)) :=
        mul_le_mul_of_nonneg_left h7 (exp_pos _).le
      _ = 3 * E u / (R₀ + u) := by ring
  have hS : ∀ u ≥ (0 : ℝ), HasDerivAt S (Sd u) u := by
    intro u hu
    have hx : 0 < R₀ + u := by linarith
    have h1 := ((hasDerivAt_hotGD_y (a' := a') (R' := RD) ha0 hx).sub_const
      (hotGD a₀ R₀ a' RD 0)).const_add (hotwpD β a₀ (lam t₀) (s t₀) a' lam' s')
    have h2 := (hcτD'.integral_hasStrictDerivAt 0 u).hasDerivAt
    exact h1.fun_add h2
  have hSdc : ContinuousOn Sd (Ici 0) := (continuousOn_hotGDy ha0 hR0).add hcτD'.continuousOn
  have hSb : ∀ u ≥ (0 : ℝ), |S u| ≤ 5 * H + 10 ^ 10 * cutZ β * b₀ * H := by
    intro u hu
    have h1 := abs_add_le (WD u) (∫ v in (0 : ℝ)..u, τD (max v 0))
    have h2 := hWDb u hu
    have h3 := hJb u hu
    show |WD u + ∫ v in (0 : ℝ)..u, τD (max v 0)| ≤ _
    linarith
  have hSd : ∀ u ≥ (0 : ℝ), |Sd u| ≤ (8 * |a'| + 20 * |RD| + 10 ^ 10 * cutZ β * b₀ * H) /
      (R₀ + u) ^ 2 := by
    intro u hu
    show |hotGDy a₀ R₀ a' RD u + τD (max u 0)| ≤ _
    rw [max_eq_left hu]
    have h1 := abs_add_le (hotGDy a₀ R₀ a' RD u) (τD u)
    have h2 := abs_hotGDy_le (a' := a') (R' := RD) (by linarith : (1 : ℝ) ≤ a₀) hR1 hu
    have h3 := hτD' u hu
    have e : (8 * |a'| + 20 * |RD| + 10 ^ 10 * cutZ β * b₀ * H) / (R₀ + u) ^ 2 =
        (8 * |a'| + 20 * |RD|) / (R₀ + u) ^ 2 + 10 ^ 10 * cutZ β * b₀ * H / (R₀ + u) ^ 2 := by ring
    linarith
  have hσ₀ : ∀ u ≥ (0 : ℝ), |ρ₀ u - (-(a₀ * (R₀ + u)) / (2 * ν) +
      √(a₀ ^ 2 * (R₀ + u) ^ 2 / (4 * ν ^ 2) + (E u - μ t₀) / ν))| ≤ 6 / (R₀ + u) := by
    intro u hu
    have h1 := hσcls0 (R₀ + u) (by linarith)
    unfold rhoR Qf at h1
    beta_reduce at h1
    have h2 : exp (V t₀ (R₀ + u)) = E u := by rw [hEeq u hu, hw0 u hu]
    rw [h2] at h1
    exact h1
  have hρD' : ∀ u ≥ (0 : ℝ), HasDerivAt ρD ((2 * ρ₀ u + a₀ * (R₀ + u) / ν) * ρD u +
      ((a' * (R₀ + u) + a₀ * RD) / ν * ρ₀ u - (E u * S u - μ') / ν)) u := by
    intro u hu
    have h1 := hC.hρD u hu
    have h2 : E u * S u = exp (W₀ u + ∫ v in (0 : ℝ)..u, τ₀ v) *
        (WD u + ∫ v in (0 : ℝ)..u, τD v) := by
      rw [hEeq u hu]
      show exp (W₀ u + ∫ v in (0 : ℝ)..u, τ₀ v) * (WD u + ∫ v in (0 : ℝ)..u, τD (max v 0)) = _
      rw [hcongr τD u hu]
    rw [h2]; exact h1
  have hρDb' : ∀ u ≥ (0 : ℝ), |ρD u| ≤ 1009 * P₀ * cutZ β * H := by
    intro u hu
    have hx1 : 1 ≤ R₀ + u := by linarith
    have h1 := hρDb u hu
    have h2 : |ρD u| ≤ (R₀ + u) * |ρD u| := le_mul_of_one_le_left (abs_nonneg _) hx1
    linarith
  have hσb := sigma_dot_bound (ν := ν) (a₀ := a₀) (R₀ := R₀) (μ₀ := μ t₀) (P := P₀) (aD := a')
    (RD := RD) (μD := μ') (CS := 5 * H + 10 ^ 10 * cutZ β * b₀ * H)
    (CSd := 8 * |a'| + 20 * |RD| + 10 ^ 10 * cutZ β * b₀ * H) (Cρd := 1009 * P₀ * cutZ β * H)
    (E := E) (Ed := Ed) (S := S) (Sd := Sd) (ρ₀ := ρ₀) (ρD := ρD)
    hν1 hν2 (by linarith) hR1 (by nlinarith) hμ0.le (by linarith) hμa
    (by positivity) (by positivity) hE hEdc hEb hEd hS hSdc hSb hSd hcρ0 hσ₀
    hρD' hρDb'
  intro y hy
  have hx : 0 < R₀ + y := by linarith
  -- the derivative of `ρ_t(y)`
  have hρt : HasDerivAt (fun t => hotRhoY (F t) (F' t) (hotR c₀ β (a t)) y) (ρD y) t₀ := by
    have h1 := (hUρ.hasDerivAt (x := y) hy).const_mul (1 / (R₀ + y))
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_) |>.congr_deriv ?_
    · show hotRhoY (F t) (F' t) (hotR c₀ β (a t)) y =
        1 / (R₀ + y) * ((R₀ + y) * hotRhoY (F t) (F' t) (hotR c₀ β (a t)) y)
      field_simp
    · field_simp
  -- the derivative of `ρ_{r,t}(y)`
  have hWy : HasDerivAt (fun t => hotWY (a t) (hotR c₀ β (a t)) (hotwp ν (a t) β (lam t) (s t)) y)
      (WD y) t₀ := hW.hasDerivAt hy
  have hJy := hasDerivAt_integral_of_wUDeriv hR1 hy hUτ hcτ hcτD
  have hEt := (hWy.fun_add hJy).exp
  have hxt : HasDerivAt (fun t => hotR c₀ β (a t) + y) RD t₀ := hRd.add_const y
  have hax : HasDerivAt (fun t => a t * (hotR c₀ β (a t) + y)) (a' * (R₀ + y) + a₀ * RD) t₀ :=
    ha.fun_mul hxt
  have hQt : HasDerivAt (fun t => a t ^ 2 * (hotR c₀ β (a t) + y) ^ 2 / (4 * ν ^ 2) +
      (exp (hotWY (a t) (hotR c₀ β (a t)) (hotwp ν (a t) β (lam t) (s t)) y +
        ∫ v in (0 : ℝ)..y, hotTauY (a t) (V' t) (hotR c₀ β (a t)) v) - μ t) / ν)
      (2 * (a₀ * (R₀ + y)) * (a' * (R₀ + y) + a₀ * RD) / (4 * ν ^ 2) +
        (exp (W₀ y + ∫ v in (0 : ℝ)..y, τ₀ v) * (WD y + ∫ v in (0 : ℝ)..y, τD v) - μ') / ν) t₀ := by
    have h1 := (hax.fun_pow 2).div_const (4 * ν ^ 2)
    have h2 := (hEt.sub hμ).div_const ν
    refine (h1.fun_add h2).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_) |>.congr_deriv ?_
    · show a t ^ 2 * (hotR c₀ β (a t) + y) ^ 2 / (4 * ν ^ 2) +
          (exp (hotWY (a t) (hotR c₀ β (a t)) (hotwp ν (a t) β (lam t) (s t)) y +
            ∫ v in (0 : ℝ)..y, hotTauY (a t) (V' t) (hotR c₀ β (a t)) v) - μ t) / ν =
        (a t * (hotR c₀ β (a t) + y)) ^ 2 / (4 * ν ^ 2) +
          (exp (hotWY (a t) (hotR c₀ β (a t)) (hotwp ν (a t) β (lam t) (s t)) y +
            ∫ v in (0 : ℝ)..y, hotTauY (a t) (V' t) (hotR c₀ β (a t)) v) - μ t) / ν
      ring
    · push_cast; ring
  have hQ0 : 0 < a₀ ^ 2 * (R₀ + y) ^ 2 / (4 * ν ^ 2) +
      (exp (W₀ y + ∫ v in (0 : ℝ)..y, τ₀ v) - μ t₀) / ν := by
    have h1 := (hEb y hy).1
    rw [hEeq y hy] at h1
    have h2 : 0 < P₀ ^ 2 / (50 * (R₀ + y) ^ 2) := by positivity
    have h3 : μ t₀ / ν ≤ a₀ ^ 2 * (R₀ + y) ^ 2 / (4 * ν ^ 2) := by
      rw [div_le_div_iff₀ hν0 (by positivity)]
      have : a₀ ^ 2 * R₀ ^ 2 ≤ a₀ ^ 2 * (R₀ + y) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR0.le (by linarith) 2) (sq_nonneg a₀)
      nlinarith
    have h4 : 0 < exp (W₀ y + ∫ v in (0 : ℝ)..y, τ₀ v) / ν := by positivity
    have e : (exp (W₀ y + ∫ v in (0 : ℝ)..y, τ₀ v) - μ t₀) / ν =
        exp (W₀ y + ∫ v in (0 : ℝ)..y, τ₀ v) / ν - μ t₀ / ν := by ring
    linarith
  have hρrt := ((hax.div_const (2 * ν)).neg).fun_add (hQt.sqrt hQ0.ne')
  have hρrt' : HasDerivAt (fun t => rhoR ν (a t) (μ t) (fun x => exp (V t x)) (hotR c₀ β (a t) + y))
      (((E y * S y - μ') / ν - (a' * (R₀ + y) + a₀ * RD) / ν *
        (-(a₀ * (R₀ + y)) / (2 * ν) + √(a₀ ^ 2 * (R₀ + y) ^ 2 / (4 * ν ^ 2) + (E y - μ t₀) / ν))) /
        (2 * √(a₀ ^ 2 * (R₀ + y) ^ 2 / (4 * ν ^ 2) + (E y - μ t₀) / ν))) t₀ := by
    refine hρrt.congr_of_eventuallyEq ?_ |>.congr_deriv ?_
    · filter_upwards [hsysE] with t ht
      unfold rhoR Qf
      beta_reduce
      rw [ht y hy]
      simp only [Pi.neg_apply]
      ring
    · have hE1 : E y = exp (W₀ y + ∫ v in (0 : ℝ)..y, τ₀ v) := hEeq y hy
      have hS1 : S y = WD y + ∫ v in (0 : ℝ)..y, τD v := by
        show WD y + ∫ v in (0 : ℝ)..y, τD (max v 0) = _; rw [hcongr τD y hy]
      rw [hE1, hS1]
      have hsq : 0 < √(a₀ ^ 2 * (R₀ + y) ^ 2 / (4 * ν ^ 2) +
          (exp (W₀ y + ∫ v in (0 : ℝ)..y, τ₀ v) - μ t₀) / ν) := Real.sqrt_pos.mpr hQ0
      simp only [← ha₀def, ← hR₀def, ← hW₀def, ← hτ₀def]
      generalize hsdef : √(a₀ ^ 2 * (R₀ + y) ^ 2 / (4 * ν ^ 2) +
          (exp (W₀ y + ∫ v in (0 : ℝ)..y, τ₀ v) - μ t₀) / ν) = sq at hsq ⊢
      have hsq' := hsq.ne'
      field_simp
      ring
  refine ⟨_, hρt.sub hρrt', ?_⟩
  refine (hσb y hy).trans ?_
  apply div_le_div_of_nonneg_right _ hx.le
  -- `D ≤ 38H`
  have h1 : 10 ^ 10 * cutZ β * b₀ * H ≤ H := hZb1
  have h2 : 20 * |RD| ≤ 20 * H := by linarith
  nlinarith

end ThermoBlowup
