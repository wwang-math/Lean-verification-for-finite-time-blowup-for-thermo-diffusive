/-
Copyright (c) 2026. All rights reserved.

# Power-series solutions of `d g'' + axg' = c g`

The even (`p = 0`) and odd (`p = 1`) solutions of `d g'' + axg' = c g` are the series
`Σ κₙ x^{2n+p}`, `κ₀ = 1`, `κ_{n+1} = (c - ma)κₙ/(d(m + 1)(m + 2))`, `m = 2n + p` (for `p = 0`,
with `s = ax²/(2d)`, this is the Kummer function `e^{-s}M(1/2 + c/(2a), 1/2, s)`). From
`|κₙ| ≤ Bⁿ/n!`, `B = (|c| + |a|)/d`, the series and its two termwise derivatives converge
locally uniformly; they solve the equation on the line (`serSol_ode`), have the initial values
`(1, 0)` and `(0, 1)`, and are entire functions of `c` for fixed `x`
(`serSol_differentiable`, `serSol1_differentiable`). These give the holomorphic dependence of the
outer solutions on the spectral parameter.
-/
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

open Real Set Filter Topology Metric
open scoped Nat

namespace ThermoBlowup

/-- The coefficients `κₙ` of the series solution `Σ κₙ x^{2n+p}`. -/
noncomputable def serCoef (d a : ℝ) (p : ℕ) (c : ℂ) : ℕ → ℂ
  | 0 => 1
  | n + 1 => (c - ((2 * n + p : ℕ) : ℂ) * a) * serCoef d a p c n /
      ((d : ℂ) * (((2 * n + p + 1) * (2 * n + p + 2) : ℕ) : ℂ))

lemma serCoef_zero (d a : ℝ) (p : ℕ) (c : ℂ) : serCoef d a p c 0 = 1 := rfl

lemma serCoef_succ (d a : ℝ) (p : ℕ) (c : ℂ) (n : ℕ) :
    serCoef d a p c (n + 1) = (c - ((2 * n + p : ℕ) : ℂ) * a) * serCoef d a p c n /
      ((d : ℂ) * (((2 * n + p + 1) * (2 * n + p + 2) : ℕ) : ℂ)) := rfl

/-- The recursion `d(m + 1)(m + 2)κ_{n+1} = (c - ma)κₙ`. -/
lemma serCoef_rec {d : ℝ} (hd : 0 < d) (a : ℝ) (p : ℕ) (c : ℂ) (n : ℕ) :
    (d : ℂ) * (((2 * n + p + 1) * (2 * n + p + 2) : ℕ) : ℂ) * serCoef d a p c (n + 1) =
      (c - ((2 * n + p : ℕ) : ℂ) * a) * serCoef d a p c n := by
  rw [serCoef_succ]
  have h1 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have h2 : (((2 * n + p + 1) * (2 * n + p + 2) : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * n + p + 1) * (2 * n + p + 2) ≠ 0)
  field_simp

lemma serCoef_ratio {d : ℝ} (hd : 0 < d) (a : ℝ) (p : ℕ) (c : ℂ) (n : ℕ) :
    ‖serCoef d a p c (n + 1)‖ ≤ (‖c‖ + |a|) / d / (n + 1) * ‖serCoef d a p c n‖ := by
  rw [serCoef_succ, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hd, Complex.norm_natCast]
  set m : ℕ := 2 * n + p with hmdef
  have hm : ‖c - (m : ℂ) * (a : ℂ)‖ ≤ (‖c‖ + |a|) * ((m : ℝ) + 1) := by
    calc ‖c - (m : ℂ) * (a : ℂ)‖ ≤ ‖c‖ + ‖(m : ℂ) * (a : ℂ)‖ := norm_sub_le _ _
      _ = ‖c‖ + (m : ℝ) * |a| := by
          rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ (‖c‖ + |a|) * ((m : ℝ) + 1) := by
          have := norm_nonneg c
          have := abs_nonneg a
          have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
          nlinarith
  have hmn : (n : ℝ) + 1 ≤ (m : ℝ) + 2 := by
    rw [hmdef]; push_cast; have : (0 : ℝ) ≤ p := Nat.cast_nonneg p; linarith
  have hden : (((m + 1) * (m + 2) : ℕ) : ℝ) = ((m : ℝ) + 1) * ((m : ℝ) + 2) := by
    push_cast; ring
  have hden' : (((2 * n + p + 1) * (2 * n + p + 2) : ℕ) : ℝ) = ((m : ℝ) + 1) * ((m : ℝ) + 2) := by
    rw [← hden]
  rw [hden', div_le_iff₀ (by positivity)]
  have hκ := norm_nonneg (serCoef d a p c n)
  have key : (‖c‖ + |a|) / d / ((n : ℝ) + 1) * ‖serCoef d a p c n‖ *
      (d * (((m : ℝ) + 1) * ((m : ℝ) + 2))) =
      (‖c‖ + |a|) * ((m : ℝ) + 1) * ‖serCoef d a p c n‖ * (((m : ℝ) + 2) / ((n : ℝ) + 1)) := by
    field_simp
  rw [key]
  have h1 : 1 ≤ ((m : ℝ) + 2) / ((n : ℝ) + 1) := by rw [le_div_iff₀ (by positivity)]; linarith
  calc ‖c - (m : ℂ) * (a : ℂ)‖ * ‖serCoef d a p c n‖
      ≤ (‖c‖ + |a|) * ((m : ℝ) + 1) * ‖serCoef d a p c n‖ :=
        mul_le_mul_of_nonneg_right hm hκ
    _ = (‖c‖ + |a|) * ((m : ℝ) + 1) * ‖serCoef d a p c n‖ * 1 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

/-- `|κₙ| ≤ Bⁿ/n!` with `B = (|c| + |a|)/d`. -/
lemma serCoef_norm_le {d : ℝ} (hd : 0 < d) (a : ℝ) (p : ℕ) (c : ℂ) (n : ℕ) :
    ‖serCoef d a p c n‖ ≤ ((‖c‖ + |a|) / d) ^ n / n ! := by
  induction n with
  | zero => simp [serCoef_zero]
  | succ n ih =>
    have hB : 0 ≤ (‖c‖ + |a|) / d := by positivity
    refine (serCoef_ratio hd a p c n).trans ?_
    set B := (‖c‖ + |a|) / d with hBdef
    calc B / ((n : ℝ) + 1) * ‖serCoef d a p c n‖
        ≤ B / ((n : ℝ) + 1) * (B ^ n / n !) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = B ^ (n + 1) / (n + 1)! := by
          rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
          push_cast
          field_simp

lemma serCoef_differentiable (d a : ℝ) (p : ℕ) (n : ℕ) :
    Differentiable ℂ (fun c => serCoef d a p c n) := by
  induction n with
  | zero => exact differentiable_const _
  | succ n ih =>
    have e : (fun c => serCoef d a p c (n + 1)) = fun c =>
        (c - ((2 * n + p : ℕ) : ℂ) * a) * serCoef d a p c n /
          ((d : ℂ) * (((2 * n + p + 1) * (2 * n + p + 2) : ℕ) : ℂ)) := rfl
    rw [e]
    exact ((differentiable_id.sub_const _).mul ih).div_const _

lemma two_mul_add_one_le_three_pow (n : ℕ) : (2 * n + 1 : ℝ) ≤ 3 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    push_cast
    rw [pow_succ]
    have : (1 : ℝ) ≤ 3 ^ n := one_le_pow₀ (by norm_num)
    nlinarith

/-- Entire dependence on `c` of `Σ κₙ(c)wₙ` for `|wₙ| ≤ KLⁿ`. -/
lemma serCoef_tsum_differentiable {d : ℝ} (hd : 0 < d) (a : ℝ) (p : ℕ) (w : ℕ → ℂ) {K L : ℝ}
    (hw : ∀ n, ‖w n‖ ≤ K * L ^ n) :
    Differentiable ℂ (fun c => ∑' n, serCoef d a p c n * w n) := by
  intro c₀
  set C := ‖c₀‖ + 1 with hC
  have hball : DifferentiableOn ℂ (fun c => ∑' n, serCoef d a p c n * w n) (ball 0 C) := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (u := fun n => K * (((C + |a|) / d * L) ^ n / n !)) ?_ ?_ isOpen_ball ?_
    · exact (Real.summable_pow_div_factorial _).mul_left K
    · intro n
      exact ((serCoef_differentiable d a p n).mul_const _).differentiableOn
    · intro n c hc
      have hc' : ‖c‖ < C := by simpa using hc
      have h1 : ‖serCoef d a p c n‖ ≤ ((C + |a|) / d) ^ n / n ! := by
        refine (serCoef_norm_le hd a p c n).trans ?_
        gcongr
      rw [norm_mul]
      calc ‖serCoef d a p c n‖ * ‖w n‖ ≤ ((C + |a|) / d) ^ n / n ! * (K * L ^ n) :=
            mul_le_mul h1 (hw n) (norm_nonneg _) (by positivity)
        _ = K * (((C + |a|) / d * L) ^ n / n !) := by rw [mul_pow]; ring
  exact hball.differentiableAt (isOpen_ball.mem_nhds (by simp [hC]))

/-! ### The series and its derivatives -/

/-- The series solution `Σ κₙ x^{2n+p}`. -/
noncomputable def serSol (d a : ℝ) (p : ℕ) (c : ℂ) (x : ℝ) : ℂ :=
  ∑' n, serCoef d a p c n * (x : ℂ) ^ (2 * n + p)

/-- Its termwise first derivative. -/
noncomputable def serSol1 (d a : ℝ) (p : ℕ) (c : ℂ) (x : ℝ) : ℂ :=
  ∑' n, serCoef d a p c n * (((2 * n + p : ℕ) : ℂ) * (x : ℂ) ^ (2 * n + p - 1))

/-- Its termwise second derivative. -/
noncomputable def serSol2 (d a : ℝ) (p : ℕ) (c : ℂ) (x : ℝ) : ℂ :=
  ∑' n, serCoef d a p c n *
    (((2 * n + p : ℕ) : ℂ) * (((2 * n + p - 1 : ℕ) : ℂ) * (x : ℂ) ^ (2 * n + p - 1 - 1)))

lemma ofReal_pow_hasDerivAt (m : ℕ) (y : ℝ) :
    HasDerivAt (fun x : ℝ => (x : ℂ) ^ m) ((m : ℂ) * (y : ℂ) ^ (m - 1)) y := by
  have h := ((hasDerivAt_id' y).ofReal_comp).pow m
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  simp

/-- The uniform bound on the terms: `|κₙ J xᵏ| ≤ R(9BR²)ⁿ/n!` for `|J| ≤ 9ⁿ`, `k ≤ 2n + 1`,
`|x| ≤ R`, `R ≥ 1`. -/
lemma serTerm_bound {d : ℝ} (hd : 0 < d) (a : ℝ) (p : ℕ) (c : ℂ) {R x : ℝ} (hR : 1 ≤ R)
    (hx : |x| ≤ R) (n k : ℕ) (J : ℂ) (hk : k ≤ 2 * n + 1) (hJ : ‖J‖ ≤ 9 ^ n) :
    ‖serCoef d a p c n * (J * (x : ℂ) ^ k)‖ ≤
      R * (9 * ((‖c‖ + |a|) / d) * R ^ 2) ^ n / n ! := by
  have hκ := serCoef_norm_le hd a p c n
  have hxk : ‖(x : ℂ) ^ k‖ ≤ R ^ (2 * n + 1) := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
    calc |x| ^ k ≤ R ^ k := pow_le_pow_left₀ (abs_nonneg x) hx k
      _ ≤ R ^ (2 * n + 1) := pow_le_pow_right₀ hR hk
  have hB : 0 ≤ (‖c‖ + |a|) / d := by positivity
  rw [norm_mul, norm_mul]
  calc ‖serCoef d a p c n‖ * (‖J‖ * ‖(x : ℂ) ^ k‖)
      ≤ ((‖c‖ + |a|) / d) ^ n / n ! * (9 ^ n * R ^ (2 * n + 1)) :=
        mul_le_mul hκ (mul_le_mul hJ hxk (norm_nonneg _) (by positivity)) (by positivity)
          (by positivity)
    _ = R * (9 * ((‖c‖ + |a|) / d) * R ^ 2) ^ n / n ! := by
        rw [pow_succ, pow_mul, mul_pow, mul_pow]; ring

lemma summable_serBound (d a R : ℝ) (c : ℂ) :
    Summable (fun n : ℕ => R * (9 * ((‖c‖ + |a|) / d) * R ^ 2) ^ n / n !) := by
  have := (Real.summable_pow_div_factorial (9 * ((‖c‖ + |a|) / d) * R ^ 2)).mul_left R
  refine this.congr fun n => ?_
  ring

lemma natCast_le_nine_pow (n p : ℕ) (hp : p ≤ 1) : ‖((2 * n + p : ℕ) : ℂ)‖ ≤ 9 ^ n := by
  rw [Complex.norm_natCast]
  have h1 := two_mul_add_one_le_three_pow n
  have h2 : (3 : ℝ) ^ n ≤ 9 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have : ((2 * n + p : ℕ) : ℝ) ≤ 2 * n + 1 := by push_cast; exact_mod_cast (by omega : 2 * n + p ≤ 2 * n + 1)
  linarith

lemma natCast_mul_le_nine_pow (n p : ℕ) (hp : p ≤ 1) :
    ‖((2 * n + p : ℕ) : ℂ) * ((2 * n + p - 1 : ℕ) : ℂ)‖ ≤ 9 ^ n := by
  rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  have h1 := two_mul_add_one_le_three_pow n
  have hm : ((2 * n + p : ℕ) : ℝ) ≤ 2 * n + 1 := by
    push_cast; exact_mod_cast (by omega : 2 * n + p ≤ 2 * n + 1)
  have hm1 : ((2 * n + p - 1 : ℕ) : ℝ) ≤ 2 * n + 1 := by
    exact_mod_cast (by omega : 2 * n + p - 1 ≤ 2 * n + 1)
  have e : (9 : ℝ) ^ n = 3 ^ n * 3 ^ n := by rw [← mul_pow]; norm_num
  rw [e]
  exact mul_le_mul (hm.trans h1) (hm1.trans h1) (Nat.cast_nonneg _) (by positivity)

lemma serSol_summable {d : ℝ} (hd : 0 < d) (a : ℝ) {p : ℕ} (hp : p ≤ 1) (c : ℂ) (x : ℝ) :
    Summable (fun n => serCoef d a p c n * (x : ℂ) ^ (2 * n + p)) := by
  refine Summable.of_norm_bounded (summable_serBound d a (|x| + 1) c) fun n => ?_
  have := serTerm_bound hd a p c (R := |x| + 1) (x := x) (by linarith [abs_nonneg x])
    (by linarith) n (2 * n + p) 1 (by omega) (by simp [one_le_pow₀])
  simpa using this

lemma serSol1_summable {d : ℝ} (hd : 0 < d) (a : ℝ) {p : ℕ} (hp : p ≤ 1) (c : ℂ) (x : ℝ) :
    Summable (fun n => serCoef d a p c n *
      (((2 * n + p : ℕ) : ℂ) * (x : ℂ) ^ (2 * n + p - 1))) :=
  Summable.of_norm_bounded (summable_serBound d a (|x| + 1) c) fun n =>
    serTerm_bound hd a p c (by linarith [abs_nonneg x]) (by linarith) n _ _ (by omega)
      (natCast_le_nine_pow n p hp)

lemma serSol2_summable {d : ℝ} (hd : 0 < d) (a : ℝ) {p : ℕ} (hp : p ≤ 1) (c : ℂ) (x : ℝ) :
    Summable (fun n => serCoef d a p c n *
      (((2 * n + p : ℕ) : ℂ) * (((2 * n + p - 1 : ℕ) : ℂ) * (x : ℂ) ^ (2 * n + p - 1 - 1)))) := by
  refine Summable.of_norm_bounded (summable_serBound d a (|x| + 1) c) fun n => ?_
  have := serTerm_bound hd a p c (R := |x| + 1) (x := x) (by linarith [abs_nonneg x])
    (by linarith) n (2 * n + p - 1 - 1) _ (by omega) (natCast_mul_le_nine_pow n p hp)
  simpa [mul_assoc] using this

theorem serSol_hasDerivAt {d : ℝ} (hd : 0 < d) (a : ℝ) {p : ℕ} (hp : p ≤ 1) (c : ℂ) (x : ℝ) :
    HasDerivAt (serSol d a p c) (serSol1 d a p c x) x := by
  set R := |x| + 1 with hRdef
  have hR : 1 ≤ R := by linarith [abs_nonneg x]
  unfold serSol serSol1
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun n (y : ℝ) => serCoef d a p c n * (y : ℂ) ^ (2 * n + p))
    (g' := fun n (y : ℝ) => serCoef d a p c n * (((2 * n + p : ℕ) : ℂ) * (y : ℂ) ^ (2 * n + p - 1)))
    (summable_serBound d a R c) isOpen_ball
    (convex_ball (0 : ℝ) R).isPreconnected (fun n y _ => ?_) (fun n y hy => ?_)
    (mem_ball_self (by linarith : (0 : ℝ) < R)) (serSol_summable hd a hp c 0) ?_
  · exact (ofReal_pow_hasDerivAt (2 * n + p) y).const_mul _
  · have hy' : |y| ≤ R := by
      have := mem_ball_zero_iff.mp hy
      rw [Real.norm_eq_abs] at this; linarith
    exact serTerm_bound hd a p c hR hy' n _ _ (by omega) (natCast_le_nine_pow n p hp)
  · rw [mem_ball_zero_iff, Real.norm_eq_abs]; linarith

theorem serSol1_hasDerivAt {d : ℝ} (hd : 0 < d) (a : ℝ) {p : ℕ} (hp : p ≤ 1) (c : ℂ) (x : ℝ) :
    HasDerivAt (serSol1 d a p c) (serSol2 d a p c x) x := by
  set R := |x| + 1 with hRdef
  have hR : 1 ≤ R := by linarith [abs_nonneg x]
  unfold serSol1 serSol2
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun n (y : ℝ) => serCoef d a p c n * (((2 * n + p : ℕ) : ℂ) * (y : ℂ) ^ (2 * n + p - 1)))
    (g' := fun n (y : ℝ) => serCoef d a p c n *
      (((2 * n + p : ℕ) : ℂ) * (((2 * n + p - 1 : ℕ) : ℂ) * (y : ℂ) ^ (2 * n + p - 1 - 1))))
    (summable_serBound d a R c) isOpen_ball
    (convex_ball (0 : ℝ) R).isPreconnected (fun n y _ => ?_) (fun n y hy => ?_)
    (mem_ball_self (by linarith : (0 : ℝ) < R)) (serSol1_summable hd a hp c 0) ?_
  · exact ((ofReal_pow_hasDerivAt (2 * n + p - 1) y).const_mul _).const_mul _
  · have hy' : |y| ≤ R := by
      have := mem_ball_zero_iff.mp hy
      rw [Real.norm_eq_abs] at this; linarith
    have := serTerm_bound hd a p c hR hy' n (2 * n + p - 1 - 1) _ (by omega)
      (natCast_mul_le_nine_pow n p hp)
    simpa [mul_assoc] using this
  · rw [mem_ball_zero_iff, Real.norm_eq_abs]; linarith

lemma natCast_mul_pow_pred (m : ℕ) (z : ℂ) :
    (m : ℂ) * (z * z ^ (m - 1)) = (m : ℂ) * z ^ m := by
  cases m with
  | zero => simp
  | succ k => simp only [Nat.add_sub_cancel]; ring

/-- **The equation**: `d S'' + axS' = cS` on the line. -/
theorem serSol_ode {d : ℝ} (hd : 0 < d) (a : ℝ) {p : ℕ} (hp : p ≤ 1) (c : ℂ) (x : ℝ) :
    (d : ℂ) * serSol2 d a p c x + ((a * x : ℝ) : ℂ) * serSol1 d a p c x =
      c * serSol d a p c x := by
  have S0 := serSol_summable hd a hp c x
  have S1 := serSol1_summable hd a hp c x
  have S2 := serSol2_summable hd a hp c x
  unfold serSol serSol1 serSol2
  rw [S2.tsum_eq_zero_add]
  have h0 : serCoef d a p c 0 * (((2 * 0 + p : ℕ) : ℂ) *
      (((2 * 0 + p - 1 : ℕ) : ℂ) * (x : ℂ) ^ (2 * 0 + p - 1 - 1))) = 0 := by
    interval_cases p <;> simp
  rw [h0, zero_add]
  have S2' := (summable_nat_add_iff 1).mpr S2
  rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
    ← Summable.tsum_add (S2'.mul_left (d : ℂ)) (S1.mul_left (((a * x : ℝ) : ℂ)))]
  congr 1
  funext n
  have hrec := serCoef_rec hd a p c n
  have e1 : 2 * (n + 1) + p = 2 * n + p + 2 := by ring
  have e2 : 2 * n + p + 2 - 1 = 2 * n + p + 1 := by omega
  have e3 : 2 * n + p + 1 - 1 = 2 * n + p := by omega
  simp only [e1, e2, e3]
  have e4 : (((2 * n + p + 1) * (2 * n + p + 2) : ℕ) : ℂ) =
      ((2 * n + p + 2 : ℕ) : ℂ) * ((2 * n + p + 1 : ℕ) : ℂ) := by push_cast; ring
  rw [e4] at hrec
  have e5 := natCast_mul_pow_pred (2 * n + p) (x : ℂ)
  push_cast at hrec e5 ⊢
  linear_combination (x : ℂ) ^ (2 * n + p) * hrec + (a : ℂ) * serCoef d a p c n * e5

/-! ### Initial values -/

lemma serSol_even_zero (d a : ℝ) (c : ℂ) : serSol d a 0 c 0 = 1 := by
  unfold serSol
  rw [tsum_eq_single 0]
  · simp [serCoef_zero]
  · intro n hn
    simp [hn]

lemma serSol1_even_zero (d a : ℝ) (c : ℂ) : serSol1 d a 0 c 0 = 0 := by
  unfold serSol1
  have : (fun n => serCoef d a 0 c n * (((2 * n + 0 : ℕ) : ℂ) *
      ((0 : ℝ) : ℂ) ^ (2 * n + 0 - 1))) = fun _ => 0 := by
    funext n
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    · simp only [Complex.ofReal_zero]
      rw [zero_pow (by omega : 2 * n + 0 - 1 ≠ 0)]
      simp
  rw [this, tsum_zero]

lemma serSol_odd_zero (d a : ℝ) (c : ℂ) : serSol d a 1 c 0 = 0 := by
  unfold serSol
  simp

lemma serSol1_odd_zero (d a : ℝ) (c : ℂ) : serSol1 d a 1 c 0 = 1 := by
  unfold serSol1
  rw [tsum_eq_single 0]
  · simp [serCoef_zero]
  · intro n hn
    simp only [Complex.ofReal_zero]
    rw [zero_pow (by omega : 2 * n + 1 - 1 ≠ 0)]
    simp

/-! ### Holomorphy in the parameter -/

theorem serSol_differentiable {d : ℝ} (hd : 0 < d) (a : ℝ) {p : ℕ} (hp : p ≤ 1) (x : ℝ) :
    Differentiable ℂ (fun c => serSol d a p c x) := by
  set R := |x| + 1
  have hR : 1 ≤ R := by linarith [abs_nonneg x]
  refine serCoef_tsum_differentiable hd a p (fun n => (x : ℂ) ^ (2 * n + p)) (K := R)
    (L := R ^ 2) fun n => ?_
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
  calc |x| ^ (2 * n + p) ≤ R ^ (2 * n + p) := pow_le_pow_left₀ (abs_nonneg x) (by linarith) _
    _ ≤ R ^ (2 * n + 1) := pow_le_pow_right₀ hR (by omega)
    _ = R * (R ^ 2) ^ n := by rw [pow_succ, pow_mul]; ring

theorem serSol1_differentiable {d : ℝ} (hd : 0 < d) (a : ℝ) {p : ℕ} (hp : p ≤ 1) (x : ℝ) :
    Differentiable ℂ (fun c => serSol1 d a p c x) := by
  set R := |x| + 1
  have hR : 1 ≤ R := by linarith [abs_nonneg x]
  refine serCoef_tsum_differentiable hd a p
    (fun n => ((2 * n + p : ℕ) : ℂ) * (x : ℂ) ^ (2 * n + p - 1)) (K := R)
    (L := 9 * R ^ 2) fun n => ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have h1 := natCast_le_nine_pow n p hp
  have h2 : |x| ^ (2 * n + p - 1) ≤ R ^ (2 * n + 1) :=
    (pow_le_pow_left₀ (abs_nonneg x) (by linarith) _).trans (pow_le_pow_right₀ hR (by omega))
  calc ‖((2 * n + p : ℕ) : ℂ)‖ * |x| ^ (2 * n + p - 1) ≤ 9 ^ n * R ^ (2 * n + 1) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = R * (9 * R ^ 2) ^ n := by rw [pow_succ, pow_mul, mul_pow]; ring

end ThermoBlowup
