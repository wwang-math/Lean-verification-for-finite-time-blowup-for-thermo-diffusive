/-
Copyright (c) 2026. All rights reserved.

# The Kummer function at small parameter (`pocketv4:outer`, equations `pocketv4:Msmall`)

The Kummer series `M(b, 1/2, s) = Σ (b)ₙsⁿ/((1/2)ₙn!)` and the function
`G(s) = Σ_{n≥1} sⁿ/(n(1/2)ₙ) = ∂_bM(0, 1/2, s)`, with `F = G'`. The coefficients satisfy
`(b)_{n+1}/((1/2)_{n+1}(n+1)!) = b·Π_{k=1}^n(1 + b/k)/((n + 1)(1/2)_{n+1})`, and
`|Π(1 + b/k) - 1| ≤ |b|Hₙe^{|b|Hₙ}`; a weighted geometric-tail argument then gives
`|M(b, 1/2, s) - 1 - bG(s)| ≤ 7|b|²H_Ne^{|b|H_N}G(s)` and the same for `M_s - bG'`,
`N = ⌈2s⌉ + 2`.

We also record the uniqueness of solutions of `dg'' + axg' = cg` with given data at `0`, and the
identification of the even series solution with the Kummer function:
`g(x; 2ab - a) = e^{-ax²/(2d)}M(b, 1/2, ax²/(2d))`.
-/
import ThermoBlowup.EvenExpansion
import Mathlib.NumberTheory.Harmonic.Bounds

open Real Set Filter Topology Metric MeasureTheory
open scoped Nat

namespace ThermoBlowup

/-! ### Uniqueness for the even ODE -/

/-- **Uniqueness**: two solutions of `dg'' + axg' = cg` on `ℝ` with the same data at `0` agree. -/
theorem ode_unique {d a : ℝ} {c : ℂ} (hd : 0 < d) {g g1 g2 h h1 h2 : ℝ → ℂ}
    (hg : ∀ x, HasDerivAt g (g1 x) x) (hg1 : ∀ x, HasDerivAt g1 (g2 x) x)
    (hh : ∀ x, HasDerivAt h (h1 x) x) (hh1 : ∀ x, HasDerivAt h1 (h2 x) x)
    (hodeg : ∀ x, (d : ℂ) * g2 x + ((a * x : ℝ) : ℂ) * g1 x = c * g x)
    (hodeh : ∀ x, (d : ℂ) * h2 x + ((a * x : ℝ) : ℂ) * h1 x = c * h x)
    (h0 : g 0 = h 0) (h10 : g1 0 = h1 0) : ∀ x, g x = h x := by
  intro x
  set X := |x| + 1 with hXdef
  have hX0 : 0 < X := by positivity
  have hLF := evenField_lipField (a := a) (c := c) (E := fun _ => 0) (M := 0) hd hX0.le
    continuous_const (fun t _ => by simp)
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hsol : ∀ (u u1 u2 : ℝ → ℂ), (∀ x, HasDerivAt u (u1 x) x) →
      (∀ x, HasDerivAt u1 (u2 x) x) →
      (∀ x, (d : ℂ) * u2 x + ((a * x : ℝ) : ℂ) * u1 x = c * u x) →
      ∀ t ∈ Icc (0 - X) (0 + X), HasDerivWithinAt (fun t => (u t, u1 t))
        (evenField d a X c (fun _ => 0) t (u t, u1 t)) (Icc (0 - X) (0 + X)) t := by
    intro u u1 u2 hu hu1 hode t ht
    have ht' : t ∈ Icc (-X) X := by simpa using ht
    have e : evenField d a X c (fun _ => 0) t (u t, u1 t) = (u1 t, u2 t) := by
      simp only [evenField, clampX_of_mem ht']
      refine Prod.ext rfl ?_
      simp only
      have ho := hode t
      field_simp
      push_cast at ho ⊢
      linear_combination -ho
    rw [e]
    exact ((hu t).prodMk (hu1 t)).hasDerivWithinAt
  have hEq := hLF.unique_symm 0 hX0 (hsol g g1 g2 hg hg1 hodeg) (hsol h h1 h2 hh hh1 hodeh)
    (by simp [h0, h10])
  have hx : x ∈ Icc (0 - X) (0 + X) := by
    constructor
    · linarith [neg_abs_le x]
    · linarith [le_abs_self x]
  exact congrArg Prod.fst (hEq hx)

/-! ### Pochhammer symbols and the Kummer coefficients -/

/-- `(1/2)ₙ`. -/
noncomputable def pochHalf : ℕ → ℝ
  | 0 => 1
  | n + 1 => pochHalf n * (n + 1 / 2)

lemma pochHalf_succ (n : ℕ) : pochHalf (n + 1) = pochHalf n * (n + 1 / 2) := rfl

lemma pochHalf_pos (n : ℕ) : 0 < pochHalf n := by
  induction n with
  | zero => simp [pochHalf]
  | succ n ih => rw [pochHalf_succ]; positivity

lemma pochHalf_one : pochHalf 1 = 1 / 2 := by simp [pochHalf]

/-- `(1/2)_{n+1} ≥ n!/2`. -/
lemma pochHalf_ge_factorial (n : ℕ) : (n ! : ℝ) / 2 ≤ pochHalf (n + 1) := by
  induction n with
  | zero => simp [pochHalf]
  | succ n ih =>
    rw [pochHalf_succ, Nat.factorial_succ]
    push_cast
    have h1 : (0 : ℝ) ≤ n ! := by positivity
    have : ((n : ℝ) + 1) * n ! / 2 = (n ! / 2) * (n + 1) := by ring
    rw [this]
    have hn : (n : ℝ) + 1 ≤ (n : ℝ) + 1 + 1 / 2 := by linarith
    exact mul_le_mul ih hn (by positivity) (pochHalf_pos _).le

/-- The Kummer coefficients `(b)ₙ/((1/2)ₙn!)`. -/
noncomputable def kumCoef (b : ℂ) : ℕ → ℂ
  | 0 => 1
  | n + 1 => kumCoef b n * (b + n) / (((n : ℝ) + 1 / 2) * (n + 1) : ℝ)

lemma kumCoef_succ (b : ℂ) (n : ℕ) :
    kumCoef b (n + 1) = kumCoef b n * (b + n) / (((n : ℝ) + 1 / 2) * (n + 1) : ℝ) := rfl

/-- `Π_{k=1}^n(1 + b/k)`. -/
noncomputable def prodB (b : ℂ) : ℕ → ℂ
  | 0 => 1
  | n + 1 => prodB b n * (1 + b / (n + 1))

lemma prodB_succ (b : ℂ) (n : ℕ) : prodB b (n + 1) = prodB b n * (1 + b / (n + 1)) := rfl

/-- The coefficients of `G`: `1/((n + 1)(1/2)_{n+1})`. -/
noncomputable def gCoef (n : ℕ) : ℝ := 1 / ((n + 1) * pochHalf (n + 1))

lemma gCoef_pos (n : ℕ) : 0 < gCoef n := by
  unfold gCoef; have := pochHalf_pos (n + 1); positivity

/-- `κ_{n+1} = b·Πₙ(b)·g_n`. -/
lemma kumCoef_succ_eq (b : ℂ) (n : ℕ) :
    kumCoef b (n + 1) = b * prodB b n * gCoef n := by
  induction n with
  | zero =>
    rw [kumCoef_succ]
    simp only [kumCoef, prodB, gCoef]
    rw [pochHalf_one]
    push_cast
    ring
  | succ n ih =>
    rw [kumCoef_succ, ih, prodB_succ]
    unfold gCoef
    rw [pochHalf_succ (n + 1)]
    have h1 := pochHalf_pos (n + 1)
    push_cast
    have hp : ((pochHalf (n + 1) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
    have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
    have hn2 : ((n : ℂ) + 1 + 1) ≠ 0 := by
      have : ((n : ℂ) + 1 + 1) = ((n + 2 : ℕ) : ℂ) := by push_cast; ring
      rw [this]; exact_mod_cast (by omega : n + 2 ≠ 0)
    have hn3 : ((n : ℂ) + 1 + 1 / 2) ≠ 0 := by
      have : ((n : ℂ) + 1 + 1 / 2) = (((n : ℝ) + 3 / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this]; exact_mod_cast (by positivity : (n : ℝ) + 3 / 2 ≠ 0)
    field_simp
    ring

/-! ### The product estimate -/

/-- The real harmonic numbers `Hₙ = Σ_{k=1}^n 1/k`. -/
noncomputable def harmR (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1)

lemma harmR_succ (n : ℕ) : harmR (n + 1) = harmR n + 1 / ((n : ℝ) + 1) := by
  unfold harmR; rw [Finset.sum_range_succ]

lemma harmR_nonneg (n : ℕ) : 0 ≤ harmR n := by
  unfold harmR; positivity

lemma harmR_mono {m n : ℕ} (h : m ≤ n) : harmR m ≤ harmR n := by
  unfold harmR
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
  intro i _ _; positivity

lemma harmR_le_log (n : ℕ) : harmR n ≤ 1 + Real.log n := by
  have h := harmonic_le_one_add_log n
  have e : harmR n = (harmonic n : ℝ) := by
    unfold harmR harmonic
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    rw [one_div]
  rw [e]; exact h

/-- `|Πₙ(b) - 1| ≤ e^{|b|Hₙ} - 1`. -/
lemma prodB_sub_one_le (b : ℂ) (n : ℕ) :
    ‖prodB b n - 1‖ ≤ Real.exp (‖b‖ * harmR n) - 1 := by
  induction n with
  | zero => simp [prodB, harmR]
  | succ n ih =>
    rw [prodB_succ, harmR_succ]
    have hz : ‖b / ((n : ℂ) + 1)‖ = ‖b‖ * (1 / ((n : ℝ) + 1)) := by
      rw [norm_div]
      have : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
        rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (by positivity)]
      rw [this]; ring
    have e : prodB b n * (1 + b / (n + 1)) - 1 =
        (prodB b n - 1) * (1 + b / (n + 1)) + b / (n + 1) := by ring
    rw [e]
    set r := ‖b‖ * (1 / ((n : ℝ) + 1)) with hr
    have hr0 : 0 ≤ r := by positivity
    have h1 : ‖1 + b / ((n : ℂ) + 1)‖ ≤ 1 + r := by
      calc ‖1 + b / ((n : ℂ) + 1)‖ ≤ ‖(1 : ℂ)‖ + ‖b / ((n : ℂ) + 1)‖ := norm_add_le _ _
        _ = 1 + r := by rw [norm_one, hz]
    have hE : Real.exp (‖b‖ * harmR n) * (1 + r) ≤ Real.exp (‖b‖ * (harmR n + 1 / ((n : ℝ) + 1))) := by
      have e2 : ‖b‖ * (harmR n + 1 / ((n : ℝ) + 1)) = ‖b‖ * harmR n + r := by rw [hr]; ring
      rw [e2, Real.exp_add]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp r]) (Real.exp_pos _).le
    have hE1 : 1 ≤ Real.exp (‖b‖ * harmR n) := Real.one_le_exp (by
      have := harmR_nonneg n; positivity)
    calc ‖(prodB b n - 1) * (1 + b / (n + 1)) + b / (n + 1)‖
        ≤ ‖prodB b n - 1‖ * ‖1 + b / ((n : ℂ) + 1)‖ + ‖b / ((n : ℂ) + 1)‖ := by
          rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ (Real.exp (‖b‖ * harmR n) - 1) * (1 + r) + r := by
          rw [hz]
          exact add_le_add (mul_le_mul ih h1 (norm_nonneg _) (by linarith)) le_rfl
      _ = Real.exp (‖b‖ * harmR n) * (1 + r) - 1 := by ring
      _ ≤ Real.exp (‖b‖ * (harmR n + 1 / ((n : ℝ) + 1))) - 1 := by linarith

/-- `|Πₙ(b) - 1| ≤ |b|·Hₙe^{|b|Hₙ}`. -/
lemma prodB_sub_one_le' (b : ℂ) (n : ℕ) :
    ‖prodB b n - 1‖ ≤ ‖b‖ * (harmR n * Real.exp (‖b‖ * harmR n)) := by
  have h := prodB_sub_one_le b n
  have h2 := exp_sub_one_le_mul_exp (‖b‖ * harmR n)
  linarith [show ‖b‖ * harmR n * Real.exp (‖b‖ * harmR n) =
    ‖b‖ * (harmR n * Real.exp (‖b‖ * harmR n)) by ring]

/-! ### A weighted geometric tail -/

/-- **Weighted geometric tail**: if `t ≥ 0` is summable, `0 ≤ wₙ ≤ w_N` for `n ≤ N`, and
`w_{n+1}t_{n+1} ≤ ρwₙtₙ` for `n ≥ N` with `0 ≤ ρ < 1`, then `Σwₙtₙ ≤ w_N(1 + 1/(1 - ρ))Σtₙ`. -/
lemma weighted_tail_le {t w : ℕ → ℝ} {N : ℕ} {ρ : ℝ} (ht0 : ∀ n, 0 ≤ t n) (hts : Summable t)
    (hw0 : ∀ n, 0 ≤ w n) (hwN : ∀ n, n ≤ N → w n ≤ w N) (hρ0 : 0 ≤ ρ) (hρ : ρ < 1)
    (hratio : ∀ n, N ≤ n → w (n + 1) * t (n + 1) ≤ ρ * (w n * t n)) :
    Summable (fun n => w n * t n) ∧
      ∑' n, w n * t n ≤ w N * (1 + 1 / (1 - ρ)) * ∑' n, t n := by
  have hgeo : ∀ k, w (k + N) * t (k + N) ≤ ρ ^ k * (w N * t N) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h := hratio (k + N) (by omega)
      rw [show k + 1 + N = k + N + 1 by omega]
      calc w (k + N + 1) * t (k + N + 1) ≤ ρ * (w (k + N) * t (k + N)) := h
        _ ≤ ρ * (ρ ^ k * (w N * t N)) := mul_le_mul_of_nonneg_left ih hρ0
        _ = ρ ^ (k + 1) * (w N * t N) := by ring
  have hwt0 : ∀ n, 0 ≤ w n * t n := fun n => mul_nonneg (hw0 n) (ht0 n)
  have hsg : Summable (fun k => ρ ^ k * (w N * t N)) :=
    (summable_geometric_of_lt_one hρ0 hρ).mul_right _
  have hst : Summable (fun k => w (k + N) * t (k + N)) :=
    Summable.of_nonneg_of_le (fun k => hwt0 _) hgeo hsg
  have hsum : Summable (fun n => w n * t n) := (summable_nat_add_iff N).mp hst
  refine ⟨hsum, ?_⟩
  rw [← hsum.sum_add_tsum_nat_add N]
  have h1 : ∑ i ∈ Finset.range N, w i * t i ≤ w N * ∑' n, t n := by
    calc ∑ i ∈ Finset.range N, w i * t i ≤ ∑ i ∈ Finset.range N, w N * t i := by
          apply Finset.sum_le_sum
          intro i hi
          exact mul_le_mul_of_nonneg_right (hwN i (Finset.mem_range.mp hi).le) (ht0 i)
      _ = w N * ∑ i ∈ Finset.range N, t i := by rw [Finset.mul_sum]
      _ ≤ w N * ∑' n, t n := mul_le_mul_of_nonneg_left
          (hts.sum_le_tsum _ (fun i _ => ht0 i)) (hw0 N)
  have h1ρ : 0 < 1 - ρ := by linarith
  have h2 : ∑' k, w (k + N) * t (k + N) ≤ w N * ((∑' n, t n) / (1 - ρ)) := by
    calc ∑' k, w (k + N) * t (k + N) ≤ ∑' k, ρ ^ k * (w N * t N) := hst.tsum_le_tsum hgeo hsg
      _ = w N * (t N / (1 - ρ)) := by
          rw [tsum_mul_right, tsum_geometric_of_lt_one hρ0 hρ]; field_simp
      _ ≤ w N * ((∑' n, t n) / (1 - ρ)) := by
          have hN : t N ≤ ∑' n, t n := hts.le_tsum N (fun j _ => ht0 j)
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hN h1ρ.le) (hw0 N)
  calc ∑ i ∈ Finset.range N, w i * t i + ∑' k, w (k + N) * t (k + N) ≤
      w N * ∑' n, t n + w N * ((∑' n, t n) / (1 - ρ)) := add_le_add h1 h2
    _ = w N * (1 + 1 / (1 - ρ)) * ∑' n, t n := by field_simp

/-! ### The functions `G` and `F = G'` -/

/-- `G(s) = Σ_{n≥1} sⁿ/(n(1/2)ₙ)`. -/
noncomputable def kumG (s : ℝ) : ℝ := ∑' n, gCoef n * s ^ (n + 1)

/-- `F(s) = G'(s) = Σ_{n≥0} sⁿ/(1/2)_{n+1}`. -/
noncomputable def kumF (s : ℝ) : ℝ := ∑' n, s ^ n / pochHalf (n + 1)

/-- `F'(s) = Σ n s^{n-1}/(1/2)_{n+1}`. -/
noncomputable def kumF1 (s : ℝ) : ℝ := ∑' n : ℕ, (n : ℝ) * s ^ (n - 1) / pochHalf (n + 1)

lemma gCoef_mul (n : ℕ) : gCoef n * ((n : ℝ) + 1) = 1 / pochHalf (n + 1) := by
  unfold gCoef; have := pochHalf_pos (n + 1); field_simp

lemma inv_pochHalf_le (n : ℕ) : 1 / pochHalf (n + 1) ≤ 2 / n ! := by
  have h := pochHalf_ge_factorial n
  have hp := pochHalf_pos (n + 1)
  rw [div_le_div_iff₀ hp (by positivity)]
  linarith

lemma gCoef_le (n : ℕ) : gCoef n ≤ 2 / n ! := by
  have h := inv_pochHalf_le n
  have h2 : gCoef n ≤ 1 / pochHalf (n + 1) := by
    rw [← gCoef_mul n]
    have := gCoef_pos n
    nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
  linarith

lemma summable_two_pow_div (R : ℝ) : Summable (fun n : ℕ => 2 * R ^ n / n !) := by
  have := (Real.summable_pow_div_factorial R).mul_left 2
  refine this.congr fun n => ?_
  ring

lemma kumF_term_le {y R : ℝ} (hy : |y| ≤ R) (n : ℕ) :
    |y ^ n / pochHalf (n + 1)| ≤ 2 * R ^ n / n ! := by
  have hp := pochHalf_pos (n + 1)
  rw [abs_div, abs_of_pos hp, abs_pow]
  have h1 : |y| ^ n ≤ R ^ n := pow_le_pow_left₀ (abs_nonneg y) hy n
  calc |y| ^ n / pochHalf (n + 1) = |y| ^ n * (1 / pochHalf (n + 1)) := by ring
    _ ≤ R ^ n * (2 / n !) := mul_le_mul h1 (inv_pochHalf_le n) (by positivity)
        ((pow_nonneg (abs_nonneg y) n).trans h1)
    _ = 2 * R ^ n / n ! := by ring

lemma kumF_summable (s : ℝ) : Summable (fun n : ℕ => s ^ n / pochHalf (n + 1)) :=
  Summable.of_norm_bounded (summable_two_pow_div |s|) fun n => by
    rw [Real.norm_eq_abs]; exact kumF_term_le le_rfl n

lemma kumG_summable (s : ℝ) : Summable (fun n : ℕ => gCoef n * s ^ (n + 1)) := by
  refine Summable.of_norm_bounded ((summable_two_pow_div |s|).mul_left |s|) fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gCoef_pos n), abs_pow, pow_succ]
  have h1 := gCoef_le n
  calc gCoef n * (|s| ^ n * |s|) ≤ 2 / n ! * (|s| ^ n * |s|) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = |s| * (2 * |s| ^ n / n !) := by ring

lemma kumF1_term_le {y R : ℝ} (hR : 0 ≤ R) (hy : |y| ≤ R) (n : ℕ) :
    |(n : ℝ) * y ^ (n - 1) / pochHalf (n + 1)| ≤ 2 * R ^ (n - 1) / (n - 1) ! := by
  have hp := pochHalf_pos (n + 1)
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [abs_div, abs_mul, abs_of_pos hp, abs_pow, Nat.abs_cast]
    have h1 : |y| ^ m ≤ R ^ m := pow_le_pow_left₀ (abs_nonneg y) hy m
    have h2 : ((m + 1 : ℕ) : ℝ) / pochHalf (m + 1 + 1) ≤ 2 / m ! := by
      have hg := pochHalf_ge_factorial (m + 1)
      rw [Nat.factorial_succ] at hg
      push_cast at hg ⊢
      rw [div_le_div_iff₀ hp (by positivity)]
      have : (0 : ℝ) < m ! := by positivity
      nlinarith
    calc ((m + 1 : ℕ) : ℝ) * |y| ^ m / pochHalf (m + 1 + 1) =
        |y| ^ m * (((m + 1 : ℕ) : ℝ) / pochHalf (m + 1 + 1)) := by ring
      _ ≤ R ^ m * (2 / m !) := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 2 * R ^ m / m ! := by ring

lemma summable_shift_two_pow_div (R : ℝ) :
    Summable (fun n : ℕ => 2 * R ^ (n - 1) / (n - 1) !) := by
  rw [← summable_nat_add_iff 1]
  simpa using summable_two_pow_div R

lemma kumF1_summable (s : ℝ) :
    Summable (fun n : ℕ => (n : ℝ) * s ^ (n - 1) / pochHalf (n + 1)) :=
  Summable.of_norm_bounded (summable_shift_two_pow_div |s|) fun n => by
    rw [Real.norm_eq_abs]; exact kumF1_term_le (abs_nonneg s) le_rfl n

theorem kumG_hasDerivAt (s : ℝ) : HasDerivAt kumG (kumF s) s := by
  set R := |s| + 1 with hRdef
  have hR : 0 < R := by positivity
  unfold kumG kumF
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun n (y : ℝ) => gCoef n * y ^ (n + 1))
    (g' := fun n (y : ℝ) => y ^ n / pochHalf (n + 1))
    (summable_two_pow_div R) isOpen_ball
    (convex_ball (0 : ℝ) R).isPreconnected (fun n y _ => ?_) (fun n y hy => ?_)
    (mem_ball_self hR) (kumG_summable 0) ?_
  · have := (hasDerivAt_pow (n + 1) y).const_mul (gCoef n)
    refine this.congr_deriv ?_
    rw [Nat.add_sub_cancel]
    push_cast
    rw [show gCoef n * (((n : ℝ) + 1) * y ^ n) = (gCoef n * ((n : ℝ) + 1)) * y ^ n by ring,
      gCoef_mul]
    ring
  · have hy' : |y| ≤ R := by
      have := mem_ball_zero_iff.mp hy
      rw [Real.norm_eq_abs] at this; linarith
    rw [Real.norm_eq_abs]
    exact kumF_term_le hy' n
  · rw [mem_ball_zero_iff, Real.norm_eq_abs]; linarith

theorem kumF_hasDerivAt (s : ℝ) : HasDerivAt kumF (kumF1 s) s := by
  set R := |s| + 1 with hRdef
  have hR : 0 < R := by positivity
  unfold kumF kumF1
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun n (y : ℝ) => y ^ n / pochHalf (n + 1))
    (g' := fun n (y : ℝ) => (n : ℝ) * y ^ (n - 1) / pochHalf (n + 1))
    (summable_shift_two_pow_div R) isOpen_ball
    (convex_ball (0 : ℝ) R).isPreconnected (fun n y _ => ?_) (fun n y hy => ?_)
    (mem_ball_self hR) (kumF_summable 0) ?_
  · have := (hasDerivAt_pow n y).div_const (pochHalf (n + 1))
    exact this
  · have hy' : |y| ≤ R := by
      have := mem_ball_zero_iff.mp hy
      rw [Real.norm_eq_abs] at this; linarith
    rw [Real.norm_eq_abs]
    exact kumF1_term_le hR.le hy' n
  · rw [mem_ball_zero_iff, Real.norm_eq_abs]; linarith

/-- **The ODE of `F`**: `sF'(s) = (s - 1/2)F(s) + 1`. -/
theorem kumF_ode (s : ℝ) : s * kumF1 s = (s - 1 / 2) * kumF s + 1 := by
  have hF := kumF_summable s
  have hF1 := kumF1_summable s
  unfold kumF kumF1
  -- the left side
  have hL : s * ∑' n : ℕ, (n : ℝ) * s ^ (n - 1) / pochHalf (n + 1) =
      ∑' n : ℕ, ((n : ℝ) + 1) * s ^ (n + 1) / pochHalf (n + 2) := by
    rw [← tsum_mul_left, (hF1.mul_left s).tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, zero_div, mul_zero, zero_add]
    congr 1
    funext n
    rw [Nat.add_sub_cancel]
    push_cast
    ring
  -- the right side
  have hS1 : Summable (fun n : ℕ => s ^ (n + 1) / pochHalf (n + 1)) := by
    refine (hF.mul_left s).congr fun n => ?_
    ring
  have hS2 : Summable (fun n : ℕ => s ^ (n + 1) / pochHalf (n + 1 + 1)) :=
    (summable_nat_add_iff 1).mpr hF
  have hR : (s - 1 / 2) * ∑' n, s ^ n / pochHalf (n + 1) + 1 =
      ∑' n, (s ^ (n + 1) / pochHalf (n + 1) - 1 / 2 * (s ^ (n + 1) / pochHalf (n + 1 + 1))) := by
    rw [hS1.tsum_sub (hS2.mul_left _), tsum_mul_left]
    have e1 : ∑' n, s ^ (n + 1) / pochHalf (n + 1) = s * ∑' n, s ^ n / pochHalf (n + 1) := by
      rw [← tsum_mul_left]; congr 1; funext n; ring
    rw [e1, hF.tsum_eq_zero_add]
    simp only [pow_zero, zero_add, pochHalf_one]
    ring
  rw [hL, hR]
  congr 1
  funext n
  have h1 := pochHalf_pos (n + 1)
  rw [show n + 2 = n + 1 + 1 by ring, pochHalf_succ (n + 1)]
  field_simp
  push_cast
  ring

/-! ### The Kummer function at small parameter -/

/-- `M(b, 1/2, s) = Σ (b)ₙsⁿ/((1/2)ₙn!)`. -/
noncomputable def kumM (b : ℂ) (s : ℝ) : ℂ := ∑' n, kumCoef b n * (s : ℂ) ^ n

/-- `∂ₛM(b, 1/2, s)`. -/
noncomputable def kumM1 (b : ℂ) (s : ℝ) : ℂ :=
  ∑' n : ℕ, kumCoef b (n + 1) * ((n : ℂ) + 1) * (s : ℂ) ^ n

lemma harmR_le_nat (n : ℕ) : harmR n ≤ n := by
  unfold harmR
  calc ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) ≤ ∑ i ∈ Finset.range n, (1 : ℝ) := by
        apply Finset.sum_le_sum; intro i _
        rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) i]
    _ = n := by simp

lemma one_le_harmR {n : ℕ} (hn : 1 ≤ n) : 1 ≤ harmR n := by
  have h := harmR_mono hn
  have h1 : harmR 1 = 1 := by simp [harmR]
  linarith

lemma prodB_norm_le (b : ℂ) (n : ℕ) : ‖prodB b n‖ ≤ Real.exp (‖b‖ * n) := by
  have h := prodB_sub_one_le b n
  have h2 : Real.exp (‖b‖ * harmR n) ≤ Real.exp (‖b‖ * n) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (harmR_le_nat n) (norm_nonneg _))
  calc ‖prodB b n‖ = ‖(prodB b n - 1) + 1‖ := by ring_nf
    _ ≤ ‖prodB b n - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
    _ ≤ Real.exp (‖b‖ * n) := by rw [norm_one]; linarith

lemma kumM_tail_summable (b : ℂ) (s : ℝ) :
    Summable (fun n : ℕ => kumCoef b (n + 1) * (s : ℂ) ^ (n + 1)) := by
  refine Summable.of_norm_bounded
    ((summable_two_pow_div (Real.exp ‖b‖ * |s|)).mul_left (‖b‖ * |s|)) fun n => ?_
  rw [kumCoef_succ_eq]
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (gCoef_pos n)]
  rw [pow_succ]
  have h1 := prodB_norm_le b n
  have h2 := gCoef_le n
  have e : Real.exp (‖b‖ * n) = Real.exp ‖b‖ ^ n := by
    rw [← Real.exp_nat_mul]; ring_nf
  rw [e] at h1
  calc ‖b‖ * ‖prodB b n‖ * gCoef n * (|s| ^ n * |s|) ≤
      ‖b‖ * Real.exp ‖b‖ ^ n * (2 / n !) * (|s| ^ n * |s|) := by
        have := (gCoef_pos n).le
        gcongr
    _ = ‖b‖ * |s| * (2 * (Real.exp ‖b‖ * |s|) ^ n / n !) := by rw [mul_pow]; ring

lemma kumM_summable (b : ℂ) (s : ℝ) : Summable (fun n : ℕ => kumCoef b n * (s : ℂ) ^ n) :=
  (summable_nat_add_iff 1).mp (kumM_tail_summable b s)

lemma kumM1_summable (b : ℂ) (s : ℝ) :
    Summable (fun n : ℕ => kumCoef b (n + 1) * ((n : ℂ) + 1) * (s : ℂ) ^ n) := by
  refine Summable.of_norm_bounded
    ((summable_two_pow_div (Real.exp ‖b‖ * |s|)).mul_left ‖b‖) fun n => ?_
  rw [kumCoef_succ_eq]
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (gCoef_pos n)]
  have hn : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
    rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [hn]
  have h1 := prodB_norm_le b n
  have h2 := inv_pochHalf_le n
  have e : Real.exp (‖b‖ * n) = Real.exp ‖b‖ ^ n := by
    rw [← Real.exp_nat_mul]; ring_nf
  rw [e] at h1
  calc ‖b‖ * ‖prodB b n‖ * gCoef n * ((n : ℝ) + 1) * |s| ^ n =
      ‖b‖ * ‖prodB b n‖ * (gCoef n * ((n : ℝ) + 1)) * |s| ^ n := by ring
    _ ≤ ‖b‖ * Real.exp ‖b‖ ^ n * (2 / n !) * |s| ^ n := by
        rw [gCoef_mul]
        have : 0 ≤ 1 / pochHalf (n + 1) := by have := pochHalf_pos (n + 1); positivity
        gcongr
    _ = ‖b‖ * (2 * (Real.exp ‖b‖ * |s|) ^ n / n !) := by rw [mul_pow]; ring

/-- The weight `H_N e^{|b|H_N}`, `N = ⌈4s⌉ + 1`. -/
noncomputable def kumW (b : ℂ) (s : ℝ) : ℝ :=
  harmR (⌈4 * s⌉₊ + 1) * Real.exp (‖b‖ * harmR (⌈4 * s⌉₊ + 1))

lemma kum_exp_quarter_le : Real.exp (1 / 4) ≤ 4 / 3 := by
  have h := Real.add_one_le_exp (-(1 / 4))
  have h2 : Real.exp (-(1 / 4)) * Real.exp (1 / 4) = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos (1 / 4)]

/-- The weights `wₙ = Hₙe^{|b|Hₙ}` grow at most by `8/3` per step (`n ≥ 1`, `|b| ≤ 1/4`). -/
lemma kum_weight_step {b : ℂ} (hb : ‖b‖ ≤ 1 / 4) {n : ℕ} (hn : 1 ≤ n) :
    harmR (n + 1) * Real.exp (‖b‖ * harmR (n + 1)) ≤
      8 / 3 * (harmR n * Real.exp (‖b‖ * harmR n)) := by
  rw [harmR_succ]
  have h1 := one_le_harmR hn
  have hinv : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hinv0 : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
  have hH : harmR n + 1 / ((n : ℝ) + 1) ≤ 2 * harmR n := by linarith
  have hE : Real.exp (‖b‖ * (harmR n + 1 / ((n : ℝ) + 1))) ≤
      4 / 3 * Real.exp (‖b‖ * harmR n) := by
    rw [mul_add, Real.exp_add, mul_comm]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    calc Real.exp (‖b‖ * (1 / ((n : ℝ) + 1))) ≤ Real.exp (1 / 4) := by
          apply Real.exp_le_exp.mpr
          calc ‖b‖ * (1 / ((n : ℝ) + 1)) ≤ 1 / 4 * 1 :=
                mul_le_mul hb hinv hinv0 (by norm_num)
            _ = 1 / 4 := by ring
      _ ≤ 4 / 3 := kum_exp_quarter_le
  calc (harmR n + 1 / ((n : ℝ) + 1)) * Real.exp (‖b‖ * (harmR n + 1 / ((n : ℝ) + 1))) ≤
      (2 * harmR n) * (4 / 3 * Real.exp (‖b‖ * harmR n)) :=
        mul_le_mul hH hE (Real.exp_pos _).le (by linarith)
    _ = 8 / 3 * (harmR n * Real.exp (‖b‖ * harmR n)) := by ring

lemma gCoef_succ (n : ℕ) :
    gCoef (n + 1) = gCoef n * (((n : ℝ) + 1) / (((n : ℝ) + 2) * ((n : ℝ) + 3 / 2))) := by
  unfold gCoef
  rw [pochHalf_succ (n + 1)]
  have := pochHalf_pos (n + 1)
  push_cast
  field_simp
  ring

lemma kum_index_bound {s : ℝ} {n : ℕ} (hn : ⌈4 * s⌉₊ + 1 ≤ n) : 4 * s ≤ n := by
  have h1 : 4 * s ≤ ⌈4 * s⌉₊ := Nat.le_ceil _
  have h2 : (⌈4 * s⌉₊ : ℝ) + 1 ≤ n := by exact_mod_cast hn
  linarith

lemma kum_weight_mono (b : ℂ) {n N : ℕ} (hn : n ≤ N) :
    harmR n * Real.exp (‖b‖ * harmR n) ≤ harmR N * Real.exp (‖b‖ * harmR N) := by
  have h1 := harmR_mono hn
  have h2 := harmR_nonneg n
  exact mul_le_mul h1 (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)))
    (Real.exp_pos _).le (by linarith)

set_option maxHeartbeats 1000000 in
/-- **Equation `(pocketv4:Msmall)`**: `|M(b, 1/2, s) - 1 - bG(s)| ≤ 4|b|²w(b, s)G(s)` for
`|b| ≤ 1/4`, `s ≥ 0`, with `w(b, s) = H_Ne^{|b|H_N}`, `N = ⌈4s⌉ + 1`. -/
theorem kumM_small {b : ℂ} {s : ℝ} (hb : ‖b‖ ≤ 1 / 4) (hs : 0 ≤ s) :
    ‖kumM b s - 1 - b * kumG s‖ ≤ 4 * ‖b‖ ^ 2 * kumW b s * kumG s := by
  set N := ⌈4 * s⌉₊ + 1 with hN
  set t : ℕ → ℝ := fun n => gCoef n * s ^ (n + 1) with ht
  set w : ℕ → ℝ := fun n => harmR n * Real.exp (‖b‖ * harmR n) with hw
  have ht0 : ∀ n, 0 ≤ t n := fun n => by simp only [ht]; have := gCoef_pos n; positivity
  have hw0 : ∀ n, 0 ≤ w n := fun n => by simp only [hw]; have := harmR_nonneg n; positivity
  have hwN : ∀ n, n ≤ N → w n ≤ w N := fun n hn => kum_weight_mono b hn
  have hratio : ∀ n, N ≤ n → w (n + 1) * t (n + 1) ≤ 2 / 3 * (w n * t n) := by
    intro n hn
    have hn1 : 1 ≤ n := by omega
    have hstep : w (n + 1) ≤ 8 / 3 * w n := kum_weight_step hb hn1
    have hs4 := kum_index_bound hn
    have htstep : t (n + 1) ≤ 1 / 4 * t n := by
      simp only [ht]
      rw [gCoef_succ, show n + 1 + 1 = (n + 1) + 1 by rfl, pow_succ s (n + 1)]
      have hg := gCoef_pos n
      have hq : ((n : ℝ) + 1) / (((n : ℝ) + 2) * ((n : ℝ) + 3 / 2)) * s ≤ 1 / 4 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
      calc gCoef n * (((n : ℝ) + 1) / (((n : ℝ) + 2) * ((n : ℝ) + 3 / 2))) * (s ^ (n + 1) * s) =
          gCoef n * s ^ (n + 1) * (((n : ℝ) + 1) / (((n : ℝ) + 2) * ((n : ℝ) + 3 / 2)) * s) := by
            ring
        _ ≤ gCoef n * s ^ (n + 1) * (1 / 4) := mul_le_mul_of_nonneg_left hq (by positivity)
        _ = 1 / 4 * (gCoef n * s ^ (n + 1)) := by ring
    calc w (n + 1) * t (n + 1) ≤ (8 / 3 * w n) * (1 / 4 * t n) :=
          mul_le_mul hstep htstep (ht0 _) (by have := hw0 n; positivity)
      _ = 2 / 3 * (w n * t n) := by ring
  obtain ⟨hsum, hbound⟩ := weighted_tail_le ht0 (kumG_summable s) hw0 hwN (by norm_num)
    (by norm_num) hratio
  -- the identity `M - 1 - bG = Σ b(Πₙ - 1)tₙ`
  have hA := kumM_tail_summable b s
  have hB : Summable (fun n : ℕ => b * ((t n : ℝ) : ℂ)) :=
    (Complex.summable_ofReal.mpr (kumG_summable s)).mul_left b
  have hid : kumM b s - 1 - b * kumG s = ∑' n, b * (prodB b n - 1) * ((t n : ℝ) : ℂ) := by
    unfold kumM kumG
    rw [(kumM_summable b s).tsum_eq_zero_add, Complex.ofReal_tsum, ← tsum_mul_left]
    rw [show kumCoef b 0 * (s : ℂ) ^ 0 = 1 by simp [kumCoef]]
    rw [show (1 : ℂ) + ∑' n : ℕ, kumCoef b (n + 1) * (s : ℂ) ^ (n + 1) - 1 -
        ∑' n : ℕ, b * ((gCoef n * s ^ (n + 1) : ℝ) : ℂ) =
        ∑' n : ℕ, kumCoef b (n + 1) * (s : ℂ) ^ (n + 1) -
        ∑' n : ℕ, b * ((gCoef n * s ^ (n + 1) : ℝ) : ℂ) by ring]
    rw [← hA.tsum_sub hB]
    congr 1
    funext n
    rw [kumCoef_succ_eq]
    simp only [ht]
    push_cast
    ring
  rw [hid]
  have hDle : ∀ n, ‖b * (prodB b n - 1) * ((t n : ℝ) : ℂ)‖ ≤ ‖b‖ ^ 2 * (w n * t n) := by
    intro n
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ht0 n)]
    have h := prodB_sub_one_le' b n
    calc ‖b‖ * ‖prodB b n - 1‖ * t n ≤ ‖b‖ * (‖b‖ * (harmR n * Real.exp (‖b‖ * harmR n))) * t n := by
          gcongr; exact ht0 n
      _ = ‖b‖ ^ 2 * (w n * t n) := by simp only [hw]; ring
  have hDs : Summable (fun n => ‖b * (prodB b n - 1) * ((t n : ℝ) : ℂ)‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hDle (hsum.mul_left _)
  calc ‖∑' n, b * (prodB b n - 1) * ((t n : ℝ) : ℂ)‖ ≤
      ∑' n, ‖b * (prodB b n - 1) * ((t n : ℝ) : ℂ)‖ := norm_tsum_le_tsum_norm hDs
    _ ≤ ∑' n, ‖b‖ ^ 2 * (w n * t n) := hDs.tsum_le_tsum hDle (hsum.mul_left _)
    _ = ‖b‖ ^ 2 * ∑' n, w n * t n := tsum_mul_left
    _ ≤ ‖b‖ ^ 2 * (w N * (1 + 1 / (1 - 2 / 3)) * ∑' n, t n) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = 4 * ‖b‖ ^ 2 * kumW b s * kumG s := by
        simp only [hw, kumW, kumG, ht, hN]
        norm_num
        ring

set_option maxHeartbeats 1000000 in
/-- **Equation `(pocketv4:Msmallprime)`**: `|M_s(b, 1/2, s) - bG'(s)| ≤ 4|b|²w(b, s)G'(s)`. -/
theorem kumM1_small {b : ℂ} {s : ℝ} (hb : ‖b‖ ≤ 1 / 4) (hs : 0 ≤ s) :
    ‖kumM1 b s - b * kumF s‖ ≤ 4 * ‖b‖ ^ 2 * kumW b s * kumF s := by
  set N := ⌈4 * s⌉₊ + 1 with hN
  set t : ℕ → ℝ := fun n => s ^ n / pochHalf (n + 1) with ht
  set w : ℕ → ℝ := fun n => harmR n * Real.exp (‖b‖ * harmR n) with hw
  have ht0 : ∀ n, 0 ≤ t n := fun n => by simp only [ht]; have := pochHalf_pos (n + 1); positivity
  have hw0 : ∀ n, 0 ≤ w n := fun n => by simp only [hw]; have := harmR_nonneg n; positivity
  have hwN : ∀ n, n ≤ N → w n ≤ w N := fun n hn => kum_weight_mono b hn
  have hratio : ∀ n, N ≤ n → w (n + 1) * t (n + 1) ≤ 2 / 3 * (w n * t n) := by
    intro n hn
    have hn1 : 1 ≤ n := by omega
    have hstep : w (n + 1) ≤ 8 / 3 * w n := kum_weight_step hb hn1
    have hs4 := kum_index_bound hn
    have htstep : t (n + 1) ≤ 1 / 4 * t n := by
      simp only [ht]
      rw [pochHalf_succ (n + 1), pow_succ]
      have hp := pochHalf_pos (n + 1)
      rw [div_le_iff₀ (by positivity)]
      have : s ^ n / pochHalf (n + 1) * (pochHalf (n + 1) * (((n + 1 : ℕ) : ℝ) + 1 / 2)) =
          s ^ n * (((n + 1 : ℕ) : ℝ) + 1 / 2) := by field_simp
      rw [show 1 / 4 * (s ^ n / pochHalf (n + 1)) * (pochHalf (n + 1) * (((n + 1 : ℕ) : ℝ) + 1 / 2))
        = 1 / 4 * (s ^ n / pochHalf (n + 1) * (pochHalf (n + 1) * (((n + 1 : ℕ) : ℝ) + 1 / 2))) by
          ring, this]
      push_cast
      have hsn : 0 ≤ s ^ n := pow_nonneg hs n
      nlinarith
    calc w (n + 1) * t (n + 1) ≤ (8 / 3 * w n) * (1 / 4 * t n) :=
          mul_le_mul hstep htstep (ht0 _) (by have := hw0 n; positivity)
      _ = 2 / 3 * (w n * t n) := by ring
  obtain ⟨hsum, hbound⟩ := weighted_tail_le ht0 (kumF_summable s) hw0 hwN (by norm_num)
    (by norm_num) hratio
  have hA := kumM1_summable b s
  have hB : Summable (fun n : ℕ => b * ((t n : ℝ) : ℂ)) :=
    (Complex.summable_ofReal.mpr (kumF_summable s)).mul_left b
  have hid : kumM1 b s - b * kumF s = ∑' n, b * (prodB b n - 1) * ((t n : ℝ) : ℂ) := by
    unfold kumM1 kumF
    rw [Complex.ofReal_tsum, ← tsum_mul_left, ← hA.tsum_sub hB]
    congr 1
    funext n
    rw [kumCoef_succ_eq]
    simp only [ht]
    have h1 : (gCoef n : ℂ) * ((n : ℂ) + 1) = ((1 / pochHalf (n + 1) : ℝ) : ℂ) := by
      rw [← gCoef_mul n]; push_cast; ring
    have hp := pochHalf_pos (n + 1)
    have e : b * prodB b n * (gCoef n : ℂ) * ((n : ℂ) + 1) * (s : ℂ) ^ n =
        b * prodB b n * ((gCoef n : ℂ) * ((n : ℂ) + 1)) * (s : ℂ) ^ n := by ring
    rw [e, h1]
    push_cast
    ring
  rw [hid]
  have hDle : ∀ n, ‖b * (prodB b n - 1) * ((t n : ℝ) : ℂ)‖ ≤ ‖b‖ ^ 2 * (w n * t n) := by
    intro n
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ht0 n)]
    have h := prodB_sub_one_le' b n
    calc ‖b‖ * ‖prodB b n - 1‖ * t n ≤ ‖b‖ * (‖b‖ * (harmR n * Real.exp (‖b‖ * harmR n))) * t n := by
          gcongr; exact ht0 n
      _ = ‖b‖ ^ 2 * (w n * t n) := by simp only [hw]; ring
  have hDs : Summable (fun n => ‖b * (prodB b n - 1) * ((t n : ℝ) : ℂ)‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hDle (hsum.mul_left _)
  calc ‖∑' n, b * (prodB b n - 1) * ((t n : ℝ) : ℂ)‖ ≤
      ∑' n, ‖b * (prodB b n - 1) * ((t n : ℝ) : ℂ)‖ := norm_tsum_le_tsum_norm hDs
    _ ≤ ∑' n, ‖b‖ ^ 2 * (w n * t n) := hDs.tsum_le_tsum hDle (hsum.mul_left _)
    _ = ‖b‖ ^ 2 * ∑' n, w n * t n := tsum_mul_left
    _ ≤ ‖b‖ ^ 2 * (w N * (1 + 1 / (1 - 2 / 3)) * ∑' n, t n) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = 4 * ‖b‖ ^ 2 * kumW b s * kumF s := by
        simp only [hw, kumW, kumF, ht, hN]
        norm_num
        ring

/-! ### The asymptotics of `G` (`pocketv4:Gexp`, `pocketv4:gexp`) -/

lemma kumF_nonneg_terms {s : ℝ} (hs : 0 ≤ s) (n : ℕ) : 0 ≤ s ^ n / pochHalf (n + 1) := by
  have := pochHalf_pos (n + 1); positivity

lemma pochHalf_four : pochHalf 4 = 105 / 16 := by
  simp [pochHalf]; norm_num

lemma kumF_ge_cube {s : ℝ} (hs : 0 ≤ s) : 16 * s ^ 3 / 105 ≤ kumF s := by
  have h := (kumF_summable s).le_tsum 3 (fun j _ => kumF_nonneg_terms hs j)
  rw [show (3 : ℕ) + 1 = 4 by rfl, pochHalf_four] at h
  unfold kumF
  calc 16 * s ^ 3 / 105 = s ^ 3 / (105 / 16) := by field_simp
    _ ≤ _ := h

lemma kumF_ge_two {s : ℝ} (hs : 0 ≤ s) : 2 ≤ kumF s := by
  have h := (kumF_summable s).le_tsum 0 (fun j _ => kumF_nonneg_terms hs j)
  simp only [pow_zero, zero_add, pochHalf_one] at h
  unfold kumF
  calc (2 : ℝ) = 1 / (1 / 2) := by norm_num
    _ ≤ _ := h

lemma kumF_pos {s : ℝ} (hs : 0 ≤ s) : 0 < kumF s := lt_of_lt_of_le two_pos (kumF_ge_two hs)

lemma kumG_le {s : ℝ} (hs : 0 ≤ s) : kumG s ≤ s * kumF s := by
  unfold kumG kumF
  rw [← tsum_mul_left]
  refine (kumG_summable s).tsum_le_tsum (fun n => ?_) ((kumF_summable s).mul_left s)
  have hp := pochHalf_pos (n + 1)
  unfold gCoef
  rw [pow_succ]
  have : s ^ n * s / ((n + 1) * pochHalf (n + 1)) ≤ s ^ n * s / pochHalf (n + 1) := by
    apply div_le_div_of_nonneg_left (by positivity) hp
    nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
  calc 1 / ((n + 1) * pochHalf (n + 1)) * (s ^ n * s) = s ^ n * s / ((n + 1) * pochHalf (n + 1)) := by
        ring
    _ ≤ s ^ n * s / pochHalf (n + 1) := this
    _ = s * (s ^ n / pochHalf (n + 1)) := by ring

lemma kumG_pos {s : ℝ} (hs : 0 < s) : 0 < kumG s := by
  have h := (kumG_summable s).le_tsum 0 (fun j _ => by
    have := gCoef_pos j; positivity)
  have h0 : gCoef 0 * s ^ (0 + 1) = 2 * s := by
    unfold gCoef; rw [pochHalf_one]; norm_num
  rw [h0] at h
  unfold kumG
  linarith

/-- `F'/F ≥ 1/2` on `[1, ∞)`, so `F(t)/F(s) ≤ e^{-(s - t)/2}` for `1 ≤ t ≤ s`. -/
lemma kumF_ratio {t s : ℝ} (ht : 1 ≤ t) (hts : t ≤ s) :
    kumF t ≤ kumF s * Real.exp (-((s - t) / 2)) := by
  have hDer : ∀ y, HasDerivAt (fun y => kumF y * Real.exp (-(y / 2)))
      (kumF1 y * Real.exp (-(y / 2)) + kumF y * (Real.exp (-(y / 2)) * (-(1 / 2)))) y := by
    intro y
    have := ((hasDerivAt_id y).div_const 2).neg.exp
    have h2 := (kumF_hasDerivAt y).mul this
    refine h2.congr_deriv ?_
    simp
  have hmono : MonotoneOn (fun y => kumF y * Real.exp (-(y / 2))) (Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · exact fun y _ => (hDer y).continuousAt.continuousWithinAt
    · intro y _; exact (hDer y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      have hy1 : 1 < y := hy
      rw [(hDer y).deriv]
      have hode := kumF_ode y
      have hF := kumF_ge_two (by linarith : (0 : ℝ) ≤ y)
      have hF1 : kumF1 y = ((y - 1 / 2) * kumF y + 1) / y := by
        field_simp; linarith
      rw [hF1]
      have hE := Real.exp_pos (-(y / 2))
      have : 0 ≤ ((y - 1 / 2) * kumF y + 1) / y - kumF y / 2 := by
        rw [div_sub_div _ _ (by linarith) (by norm_num), le_div_iff₀ (by positivity)]
        nlinarith
      nlinarith
  have h := hmono ht (le_trans ht hts) hts
  simp only at h
  have e : kumF s * Real.exp (-(s / 2)) * Real.exp (t / 2) = kumF s * Real.exp (-((s - t) / 2)) := by
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have e2 : kumF t * Real.exp (-(t / 2)) * Real.exp (t / 2) = kumF t := by
    rw [mul_assoc, ← Real.exp_add]; simp
  rw [← e, ← e2]
  exact mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

/-- The linear Mills bound: `∫_{s₀}^s e^{-(s - y)/2}y^{-3}dy ≤ 4/s³` for `12 ≤ s₀ ≤ s`. -/
lemma linear_mills {s₀ s : ℝ} (hs₀ : 12 ≤ s₀) (hs : s₀ ≤ s) :
    ∫ y in s₀..s, Real.exp (-((s - y) / 2)) * (1 / y ^ 3) ≤ 4 / s ^ 3 := by
  have hs0 : 0 < s₀ := by linarith
  have hD : ∀ y ∈ uIcc s₀ s, HasDerivAt (fun y => 2 * Real.exp (-((s - y) / 2)) * (1 / y ^ 3))
      (Real.exp (-((s - y) / 2)) * (1 / y ^ 3) * (1 - 6 / y)) y := by
    intro y hy
    rw [uIcc_of_le hs] at hy
    have hy0 : 0 < y := by linarith [hy.1]
    have h1 : HasDerivAt (fun y : ℝ => -((s - y) / 2)) (1 / 2) y := by
      have := ((hasDerivAt_id y).const_sub s).div_const 2 |>.neg
      refine this.congr_deriv ?_; ring
    have h2 : HasDerivAt (fun y : ℝ => 1 / y ^ 3) (-(3 / y ^ 4)) y := by
      have := (hasDerivAt_pow 3 y).inv (by positivity)
      refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => by
        simp [one_div])
      field_simp
      ring
    have := ((h1.exp).const_mul 2).mul h2
    refine this.congr_deriv ?_
    field_simp
    ring
  have hint : IntervalIntegrable (fun y => Real.exp (-((s - y) / 2)) * (1 / y ^ 3) * (1 - 6 / y))
      volume s₀ s := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hs]
    intro y hy
    have hy0 : 0 < y := by linarith [hy.1]
    apply ContinuousAt.continuousWithinAt
    have : y ≠ 0 := hy0.ne'
    fun_prop (disch := positivity)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hD hint
  have hmono : ∫ y in s₀..s, Real.exp (-((s - y) / 2)) * (1 / y ^ 3) ≤
      ∫ y in s₀..s, 2 * (Real.exp (-((s - y) / 2)) * (1 / y ^ 3) * (1 - 6 / y)) := by
    apply intervalIntegral.integral_mono_on hs
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hs]
      intro y hy
      have hy0 : 0 < y := by linarith [hy.1]
      apply ContinuousAt.continuousWithinAt
      have : y ≠ 0 := hy0.ne'
      fun_prop (disch := positivity)
    · exact hint.const_mul 2
    · intro y hy
      have hy0 : 0 < y := by linarith [hy.1]
      have hE : 0 ≤ Real.exp (-((s - y) / 2)) * (1 / y ^ 3) := by positivity
      have h6 : 6 / y ≤ 1 / 2 := by rw [div_le_iff₀ hy0]; linarith [hy.1]
      nlinarith
  rw [intervalIntegral.integral_const_mul, hftc] at hmono
  simp only [sub_self, neg_zero, zero_div, Real.exp_zero, mul_one] at hmono
  have hpos : 0 ≤ 2 * Real.exp (-((s - s₀) / 2)) * (1 / s₀ ^ 3) := by positivity
  have e : 2 * (2 * (1 / s ^ 3)) = 4 / s ^ 3 := by ring
  linarith

set_option maxHeartbeats 1000000 in
/-- **The quotient `q = G/F`**: `|q(s) - (1 + 1/(2s) + 3/(4s²))| ≤ (s₀ + 2)e^{-(s - s₀)/2} + 12/s³`
for `12 ≤ s₀ ≤ s`. With `D = G - q₂F` one has `D' = F·(15/(8y³) - q₂/(yF))` exactly (from
`sF' = (s - 1/2)F + 1`), and `F(y)/F(s) ≤ e^{-(s - y)/2}`. -/
theorem kum_q_bound {s₀ s : ℝ} (hs₀ : 12 ≤ s₀) (hs : s₀ ≤ s) :
    |kumG s / kumF s - (1 + 1 / (2 * s) + 3 / (4 * s ^ 2))| ≤
      (s₀ + 2) * Real.exp (-((s - s₀) / 2)) + 12 / s ^ 3 := by
  have hs0 : 0 < s₀ := by linarith
  have hsp : 0 < s := by linarith
  set q₂ : ℝ → ℝ := fun y => 1 + 1 / (2 * y) + 3 / (4 * y ^ 2) with hq₂
  set r : ℝ → ℝ := fun y => 15 / (8 * y ^ 3) - q₂ y / (y * kumF y) with hr
  set D : ℝ → ℝ := fun y => kumG y - q₂ y * kumF y with hDdef
  have hDd : ∀ y, 1 ≤ y → HasDerivAt D (kumF y * r y) y := by
    intro y hy
    have hy0 : 0 < y := by linarith
    have hF := kumF_pos hy0.le
    have hq : HasDerivAt q₂ (-(1 / (2 * y ^ 2)) - 3 / (2 * y ^ 3)) y := by
      have h1 : HasDerivAt (fun y : ℝ => 1 / (2 * y)) (-(1 / (2 * y ^ 2))) y := by
        have := ((hasDerivAt_id' y).const_mul 2).inv (by positivity)
        refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => by
          simp [one_div])
        field_simp
      have h2 : HasDerivAt (fun y : ℝ => 3 / (4 * y ^ 2)) (-(3 / (2 * y ^ 3))) y := by
        have := (((hasDerivAt_pow 2 y).const_mul 4).inv (by positivity)).const_mul 3
        refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => by
          simp [div_eq_mul_inv])
        field_simp; ring
      have := ((hasDerivAt_const y (1 : ℝ)).add h1).add h2
      refine this.congr_deriv ?_
      ring
    have k := (kumG_hasDerivAt y).sub (hq.mul (kumF_hasDerivAt y))
    refine k.congr_deriv ?_
    have hode := kumF_ode y
    have hF1 : kumF1 y = ((y - 1 / 2) * kumF y + 1) / y := by
      field_simp; linarith
    rw [hF1]
    simp only [hr, hq₂]
    field_simp
    ring
  -- bounds for `r`
  have hrb : ∀ y, 12 ≤ y → |r y| ≤ 3 / y ^ 3 := by
    intro y hy
    have hy0 : 0 < y := by linarith
    have hF := kumF_ge_cube hy0.le
    have hFp := kumF_pos hy0.le
    have hq2 : q₂ y ≤ 2 := by
      simp only [hq₂]
      have h1 : 1 / (2 * y) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have h2 : 3 / (4 * y ^ 2) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith
    have hq20 : 0 ≤ q₂ y := by simp only [hq₂]; positivity
    have h1 : q₂ y / (y * kumF y) ≤ 9 / (8 * y ^ 3) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 16 * y ^ 3 / 105 * y ≤ kumF y * y := mul_le_mul_of_nonneg_right hF hy0.le
      nlinarith
    have h2 : 0 ≤ q₂ y / (y * kumF y) := by positivity
    simp only [hr]
    rw [abs_le]
    constructor
    · have : 0 ≤ 15 / (8 * y ^ 3) := by positivity
      have e : 3 / y ^ 3 = 24 / (8 * y ^ 3) := by field_simp; ring
      have e2 : 9 / (8 * y ^ 3) ≤ 24 / (8 * y ^ 3) :=
        div_le_div_of_nonneg_right (by norm_num) (by positivity)
      linarith
    · have e : 3 / y ^ 3 = 24 / (8 * y ^ 3) := by field_simp; ring
      have e2 : 15 / (8 * y ^ 3) ≤ 24 / (8 * y ^ 3) :=
        div_le_div_of_nonneg_right (by norm_num) (by positivity)
      linarith
  -- FTC
  have hrc : ContinuousOn (fun y => kumF y * r y) (Icc s₀ s) := by
    intro y hy
    have hy0 : 0 < y := by linarith [hy.1]
    have hFc : ContinuousAt kumF y := (kumF_hasDerivAt y).continuousAt
    have hFp := kumF_pos hy0.le
    apply ContinuousAt.continuousWithinAt
    have hyne : y ≠ 0 := hy0.ne'
    have c1 : ContinuousAt (fun y : ℝ => 15 / (8 * y ^ 3)) y := by fun_prop (disch := positivity)
    have c2 : ContinuousAt (fun y : ℝ => 1 + 1 / (2 * y) + 3 / (4 * y ^ 2)) y := by
      fun_prop (disch := positivity)
    have c3 : ContinuousAt (fun y : ℝ => y * kumF y) y := continuousAt_id.mul hFc
    exact hFc.mul (c1.sub (c2.div c3 (mul_ne_zero hyne hFp.ne')))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y hy => hDd y (by rw [uIcc_of_le hs] at hy; linarith [hy.1]))
    ((hrc.mono (by rw [uIcc_of_le hs])).intervalIntegrable)
  have hFs := kumF_pos hsp.le
  have hint : |∫ y in s₀..s, kumF y * r y| ≤ 12 * kumF s / s ^ 3 := by
    have h1 : |∫ y in s₀..s, kumF y * r y| ≤
        ∫ y in s₀..s, kumF s * 3 * (Real.exp (-((s - y) / 2)) * (1 / y ^ 3)) := by
      rw [← Real.norm_eq_abs]
      apply intervalIntegral.norm_integral_le_of_norm_le hs
      · filter_upwards with y hy
        have hy12 : 12 ≤ y := by linarith [hy.1]
        have hy0 : 0 < y := by linarith
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (kumF_pos hy0.le)]
        have hFr := kumF_ratio (by linarith : (1 : ℝ) ≤ y) hy.2
        calc kumF y * |r y| ≤ (kumF s * Real.exp (-((s - y) / 2))) * (3 / y ^ 3) :=
              mul_le_mul hFr (hrb y hy12) (abs_nonneg _) (by positivity)
          _ = kumF s * 3 * (Real.exp (-((s - y) / 2)) * (1 / y ^ 3)) := by ring
      · apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le hs]
        intro y hy
        have hy0 : 0 < y := by linarith [hy.1]
        apply ContinuousAt.continuousWithinAt
        have : y ≠ 0 := hy0.ne'
        fun_prop (disch := positivity)
    rw [intervalIntegral.integral_const_mul] at h1
    have h2 := linear_mills hs₀ hs
    calc _ ≤ _ := h1
      _ ≤ kumF s * 3 * (4 / s ^ 3) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 12 * kumF s / s ^ 3 := by ring
  have hD0 : |D s₀| ≤ kumF s * Real.exp (-((s - s₀) / 2)) * (s₀ + 2) := by
    have hF0 := kumF_pos hs0.le
    have hG0 := kumG_le hs0.le
    have hGp := kumG_pos hs0
    have hq2 : q₂ s₀ ≤ 2 := by
      simp only [hq₂]
      have h1 : 1 / (2 * s₀) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have h2 : 3 / (4 * s₀ ^ 2) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith
    have hq20 : 0 ≤ q₂ s₀ := by simp only [hq₂]; positivity
    have hFr := kumF_ratio (by linarith : (1 : ℝ) ≤ s₀) hs
    simp only [hDdef]
    rw [abs_le]
    constructor
    · nlinarith
    · nlinarith
  -- conclusion
  have hDs : D s = D s₀ + ∫ y in s₀..s, kumF y * r y := by rw [hftc]; ring
  have hq : kumG s / kumF s - (1 + 1 / (2 * s) + 3 / (4 * s ^ 2)) = D s / kumF s := by
    simp only [hDdef, hq₂]
    field_simp
  rw [hq, hDs, abs_div, abs_of_pos hFs, div_le_iff₀ hFs]
  calc |D s₀ + ∫ y in s₀..s, kumF y * r y| ≤ |D s₀| + |∫ y in s₀..s, kumF y * r y| := abs_add_le _ _
    _ ≤ kumF s * Real.exp (-((s - s₀) / 2)) * (s₀ + 2) + 12 * kumF s / s ^ 3 := add_le_add hD0 hint
    _ = ((s₀ + 2) * Real.exp (-((s - s₀) / 2)) + 12 / s ^ 3) * kumF s := by ring

/-- `e^{-(s - 12)/2} ≤ 48e⁶/s³`. -/
lemma exp_half_le_cube {s : ℝ} (hs : 12 ≤ s) :
    Real.exp (-((s - 12) / 2)) ≤ 48 * Real.exp 6 / s ^ 3 := by
  have hs0 : 0 < s := by linarith
  have h3 := Real.pow_div_factorial_le_exp (s / 2) (by positivity) 3
  have e1 : (s / 2) ^ 3 / ((Nat.factorial 3 : ℕ) : ℝ) = s ^ 3 / 48 := by
    norm_num [Nat.factorial]; ring
  rw [e1] at h3
  have e2 : Real.exp (-((s - 12) / 2)) = Real.exp 6 / Real.exp (s / 2) := by
    rw [← Real.exp_sub]; congr 1; ring
  rw [e2, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  have := Real.exp_pos 6
  nlinarith

/-- **Equations `(pocketv4:Gexp)`, `(pocketv4:gexp)`**: with `C_q = 672e⁶ + 12`, for `s ≥ 12`,
`|G/F - 1 - 1/(2s) - 3/(4s²)| ≤ C_q/s³`; for `s³ ≥ 2C_q` also `1/2 ≤ G/F ≤ 2` and
`|2sG'/G - (2s - 1 - 1/s)| ≤ (4 + 4C_q)/s²`. -/
theorem kum_g_expansion {s : ℝ} (hs : 12 ≤ s) :
    |kumG s / kumF s - (1 + 1 / (2 * s) + 3 / (4 * s ^ 2))| ≤ (672 * Real.exp 6 + 12) / s ^ 3 ∧
    (2 * (672 * Real.exp 6 + 12) ≤ s ^ 3 →
      1 / 2 ≤ kumG s / kumF s ∧ kumG s / kumF s ≤ 2 ∧
      |2 * s * kumF s / kumG s - (2 * s - 1 - 1 / s)| ≤ (4 + 4 * (672 * Real.exp 6 + 12)) / s ^ 2) := by
  have hs0 : 0 < s := by linarith
  set Cq := 672 * Real.exp 6 + 12 with hCq
  have hb := kum_q_bound (le_refl 12) hs
  have he := exp_half_le_cube hs
  have hq : |kumG s / kumF s - (1 + 1 / (2 * s) + 3 / (4 * s ^ 2))| ≤ Cq / s ^ 3 := by
    have : (12 + 2) * Real.exp (-((s - 12) / 2)) ≤ 14 * (48 * Real.exp 6 / s ^ 3) := by
      nlinarith [Real.exp_pos (-((s - 12) / 2))]
    have e : 14 * (48 * Real.exp 6 / s ^ 3) + 12 / s ^ 3 = Cq / s ^ 3 := by
      rw [hCq]; field_simp; ring
    linarith
  refine ⟨hq, fun hC => ?_⟩
  have hFp := kumF_pos hs0.le
  have hGp := kumG_pos hs0
  set q := kumG s / kumF s with hqdef
  have hCs : Cq / s ^ 3 ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hq2lo : 1 ≤ 1 + 1 / (2 * s) + 3 / (4 * s ^ 2) := by
    have : 0 ≤ 1 / (2 * s) + 3 / (4 * s ^ 2) := by positivity
    linarith
  have hq2hi : 1 + 1 / (2 * s) + 3 / (4 * s ^ 2) ≤ 3 / 2 := by
    have h1 : 1 / (2 * s) ≤ 1 / 24 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h2 : 3 / (4 * s ^ 2) ≤ 1 / 24 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have hqab := abs_le.mp hq
  have hqlo : 1 / 2 ≤ q := by linarith
  have hqhi : q ≤ 2 := by linarith
  refine ⟨hqlo, hqhi, ?_⟩
  have hgq : 2 * s * kumF s / kumG s = 2 * s / q := by
    rw [hqdef]; field_simp
  rw [hgq]
  have hqp : 0 < q := by linarith
  have e : 2 * s / q - (2 * s - 1 - 1 / s) =
      ((5 / (4 * s ^ 2) + 3 / (4 * s ^ 3)) -
        (2 * s - 1 - 1 / s) * (q - (1 + 1 / (2 * s) + 3 / (4 * s ^ 2)))) / q := by
    field_simp; ring
  rw [e, abs_div, abs_of_pos hqp, div_le_iff₀ hqp]
  have hA : |(2 * s - 1 - 1 / s)| ≤ 2 * s := by
    have : 0 ≤ 1 / s := by positivity
    have : 1 / s ≤ 1 := by rw [div_le_one hs0]; linarith
    rw [abs_le]; constructor <;> linarith
  have hB : |(2 * s - 1 - 1 / s) * (q - (1 + 1 / (2 * s) + 3 / (4 * s ^ 2)))| ≤ 2 * Cq / s ^ 2 := by
    rw [abs_mul]
    calc |(2 * s - 1 - 1 / s)| * |q - (1 + 1 / (2 * s) + 3 / (4 * s ^ 2))| ≤ 2 * s * (Cq / s ^ 3) :=
          mul_le_mul hA hq (abs_nonneg _) (by positivity)
      _ = 2 * Cq / s ^ 2 := by field_simp
  have hC1 : 5 / (4 * s ^ 2) + 3 / (4 * s ^ 3) ≤ 2 / s ^ 2 := by
    have : 3 / (4 * s ^ 3) ≤ 3 / (4 * s ^ 2) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      nlinarith
    have e : 5 / (4 * s ^ 2) + 3 / (4 * s ^ 2) = 2 / s ^ 2 := by field_simp; ring
    linarith
  have hC0 : 0 ≤ 5 / (4 * s ^ 2) + 3 / (4 * s ^ 3) := by positivity
  calc |5 / (4 * s ^ 2) + 3 / (4 * s ^ 3) -
        (2 * s - 1 - 1 / s) * (q - (1 + 1 / (2 * s) + 3 / (4 * s ^ 2)))| ≤
      |5 / (4 * s ^ 2) + 3 / (4 * s ^ 3)| +
        |(2 * s - 1 - 1 / s) * (q - (1 + 1 / (2 * s) + 3 / (4 * s ^ 2)))| := abs_sub _ _
    _ ≤ 2 / s ^ 2 + 2 * Cq / s ^ 2 := by rw [abs_of_nonneg hC0]; exact add_le_add hC1 hB
    _ ≤ (4 + 4 * Cq) / s ^ 2 * q := by
        have e : (4 + 4 * Cq) / s ^ 2 * (1 / 2) = 2 / s ^ 2 + 2 * Cq / s ^ 2 := by
          field_simp; ring
        have hpos : 0 ≤ (4 + 4 * Cq) / s ^ 2 := by positivity
        nlinarith

/-! ### The even series solution is a Kummer function -/

lemma kum_ratio_identity (a d m b : ℂ) (hd : d ≠ 0) (h1 : 2 * m + 1 ≠ 0) (h2 : m + 1 ≠ 0) :
    (2 * a * b - (2 * m) * (-a)) / (d * ((2 * m + 1) * (2 * m + 2))) =
      (b + m) / ((m + 1 / 2) * (m + 1)) * (a / (2 * d)) := by
  have h3 : m + 1 / 2 ≠ 0 := by
    intro h; apply h1; linear_combination 2 * h
  have h4 : 2 * m + 2 ≠ 0 := by
    intro h; apply h2; linear_combination h / 2
  field_simp
  ring

/-- The coefficients of the even solution of `dH'' - axH' = 2abH` are Kummer coefficients:
`κₙ = (b)ₙ/((1/2)ₙn!)·(a/(2d))ⁿ`. -/
lemma serCoef_kummer {d : ℝ} (hd : 0 < d) (a : ℝ) (b : ℂ) (n : ℕ) :
    serCoef d (-a) 0 (2 * a * b) n = kumCoef b n * ((a / (2 * d) : ℝ) : ℂ) ^ n := by
  induction n with
  | zero => simp [serCoef_zero, kumCoef]
  | succ n ih =>
    rw [serCoef_succ, kumCoef_succ, ih]
    have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    have h1 : 2 * (n : ℂ) + 1 ≠ 0 := by
      have e : 2 * (n : ℂ) + 1 = ((2 * n + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [e]; exact_mod_cast (by omega : 2 * n + 1 ≠ 0)
    have h2 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
    have key := kum_ratio_identity (a : ℂ) (d : ℂ) (n : ℂ) b hd' h1 h2
    calc (2 * (a : ℂ) * b - ((2 * n + 0 : ℕ) : ℂ) * ((-a : ℝ) : ℂ)) *
          (kumCoef b n * ((a / (2 * d) : ℝ) : ℂ) ^ n) /
          ((d : ℂ) * (((2 * n + 0 + 1) * (2 * n + 0 + 2) : ℕ) : ℂ)) =
        (2 * (a : ℂ) * b - (2 * (n : ℂ)) * (-(a : ℂ))) /
          ((d : ℂ) * ((2 * (n : ℂ) + 1) * (2 * (n : ℂ) + 2))) *
          (kumCoef b n * ((a : ℂ) / (2 * d)) ^ n) := by push_cast; ring
      _ = (b + n) / (((n : ℂ) + 1 / 2) * ((n : ℂ) + 1)) * ((a : ℂ) / (2 * d)) *
          (kumCoef b n * ((a : ℂ) / (2 * d)) ^ n) := by rw [key]
      _ = kumCoef b n * (b + n) / ((((n : ℝ) + 1 / 2) * (n + 1) : ℝ) : ℂ) *
          ((a / (2 * d) : ℝ) : ℂ) ^ (n + 1) := by push_cast; ring

/-- `H(x) = M(b, 1/2, ax²/(2d))` as a series in `x`. -/
lemma serSol_kummer {d : ℝ} (hd : 0 < d) (a : ℝ) (b : ℂ) (x : ℝ) :
    serSol d (-a) 0 (2 * a * b) x = kumM b (a * x ^ 2 / (2 * d)) := by
  unfold serSol kumM
  congr 1
  funext n
  rw [serCoef_kummer hd]
  push_cast
  simp only [add_zero]
  rw [pow_mul, mul_assoc, ← mul_pow]
  congr 2
  ring

/-- `H'(x) = (ax/d)·M_s(b, 1/2, ax²/(2d))`. -/
lemma serSol1_kummer {d : ℝ} (hd : 0 < d) (a : ℝ) (b : ℂ) (x : ℝ) :
    serSol1 d (-a) 0 (2 * a * b) x = ((a * x / d : ℝ) : ℂ) * kumM1 b (a * x ^ 2 / (2 * d)) := by
  unfold serSol1 kumM1
  rw [(serSol1_summable hd (-a) (le_refl 0 |>.trans zero_le_one) (2 * a * b) x).tsum_eq_zero_add,
    ← tsum_mul_left]
  simp only [mul_zero, add_zero, Nat.cast_zero, zero_mul, mul_zero, zero_add]
  congr 1
  funext n
  rw [serCoef_kummer hd]
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
  push_cast
  rw [show (x : ℂ) ^ (2 * n + 1) = ((x : ℂ) ^ 2) ^ n * x by rw [← pow_mul]; ring,
    show ((a : ℂ) * (x : ℂ) ^ 2 / (2 * d)) ^ n = ((a : ℂ) / (2 * d)) ^ n * ((x : ℂ) ^ 2) ^ n by
      rw [← mul_pow]; congr 1; ring]
  ring

set_option maxHeartbeats 1000000 in
/-- **The Kummer transformation of the even solution**: `g(x; 2ab - a) = e^{-ax²/(2d)}H(x)` with
`H = serSol d (-a) 0 (2ab)`, and `g' = e^{-ax²/(2d)}(H' - (ax/d)H)`. -/
theorem serSol_kummer_transform {d : ℝ} (hd : 0 < d) (a : ℝ) (b : ℂ) (x : ℝ) :
    serSol d a 0 (2 * a * b - a) x =
      Complex.exp ((-(a * x ^ 2 / (2 * d)) : ℝ)) * serSol d (-a) 0 (2 * a * b) x ∧
    serSol1 d a 0 (2 * a * b - a) x =
      Complex.exp ((-(a * x ^ 2 / (2 * d)) : ℝ)) * (serSol1 d (-a) 0 (2 * a * b) x -
        ((a * x / d : ℝ) : ℂ) * serSol d (-a) 0 (2 * a * b) x) := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  set K := serSol d (-a) 0 (2 * a * b) with hK
  set K1 := serSol1 d (-a) 0 (2 * a * b) with hK1
  set K2 := serSol2 d (-a) 0 (2 * a * b) with hK2
  have hKd : ∀ y, HasDerivAt K (K1 y) y := fun y => serSol_hasDerivAt hd (-a) (by norm_num) _ y
  have hK1d : ∀ y, HasDerivAt K1 (K2 y) y := fun y => serSol1_hasDerivAt hd (-a) (by norm_num) _ y
  have hKode : ∀ y, (d : ℂ) * K2 y + ((-a * y : ℝ) : ℂ) * K1 y = (2 * a * b) * K y := fun y =>
    serSol_ode hd (-a) (by norm_num) _ y
  set E : ℝ → ℂ := fun y => Complex.exp ((-(a * y ^ 2 / (2 * d)) : ℝ)) with hE
  have hEd : ∀ y, HasDerivAt E (-((a * y / d : ℝ) : ℂ) * E y) y := by
    intro y
    have hq : HasDerivAt (fun y : ℝ => -(a * y ^ 2 / (2 * d))) (-(a * y / d)) y := by
      have := (((hasDerivAt_pow 2 y).const_mul a).div_const (2 * d)).neg
      refine this.congr_deriv ?_
      field_simp; ring
    have := hq.ofReal_comp.cexp
    refine this.congr_deriv ?_
    simp only [hE]
    push_cast
    ring
  set h : ℝ → ℂ := fun y => E y * K y with hh
  set h1 : ℝ → ℂ := fun y => E y * (K1 y - ((a * y / d : ℝ) : ℂ) * K y) with hh1
  set h2 : ℝ → ℂ := fun y => E y * (K2 y - 2 * ((a * y / d : ℝ) : ℂ) * K1 y +
      (((a * y / d : ℝ) : ℂ) ^ 2 - ((a / d : ℝ) : ℂ)) * K y) with hh2
  have hhd : ∀ y, HasDerivAt h (h1 y) y := by
    intro y
    have := (hEd y).mul (hKd y)
    refine this.congr_deriv ?_
    simp only [hh1]
    ring
  have hlin : ∀ y, HasDerivAt (fun y : ℝ => ((a * y / d : ℝ) : ℂ)) ((a / d : ℝ) : ℂ) y := by
    intro y
    have := (((hasDerivAt_id' y).const_mul a).div_const d).ofReal_comp
    refine this.congr_deriv ?_
    push_cast; ring
  have hh1d : ∀ y, HasDerivAt h1 (h2 y) y := by
    intro y
    have := (hEd y).mul ((hK1d y).sub ((hlin y).mul (hKd y)))
    refine this.congr_deriv ?_
    simp only [hh2, Pi.mul_apply, Pi.sub_apply]
    push_cast
    ring
  set g := serSol d a 0 (2 * a * b - a) with hg
  set g1 := serSol1 d a 0 (2 * a * b - a) with hg1
  set g2 := serSol2 d a 0 (2 * a * b - a) with hg2
  have hgd : ∀ y, HasDerivAt g (g1 y) y := fun y => serSol_hasDerivAt hd a (by norm_num) _ y
  have hg1d : ∀ y, HasDerivAt g1 (g2 y) y := fun y => serSol1_hasDerivAt hd a (by norm_num) _ y
  have hgode : ∀ y, (d : ℂ) * g2 y + ((a * y : ℝ) : ℂ) * g1 y = (2 * a * b - a) * g y := fun y =>
    serSol_ode hd a (by norm_num) _ y
  have hhode : ∀ y, (d : ℂ) * h2 y + ((a * y : ℝ) : ℂ) * h1 y = (2 * a * b - a) * h y := by
    intro y
    have ho := hKode y
    simp only [hh, hh1, hh2]
    push_cast at ho ⊢
    field_simp
    linear_combination (E y * d) * ho
  have hE0 : E 0 = 1 := by simp [hE]
  have heq := ode_unique hd hgd hg1d hhd hh1d hgode hhode
    (by simp only [hh, hE0, one_mul, hg, hK]; rw [serSol_even_zero, serSol_even_zero])
    (by simp only [hh1, hE0, one_mul, hg1, hK1]; rw [serSol1_even_zero, serSol1_even_zero]; simp)
  have hgx : g x = h x := heq x
  refine ⟨hgx, ?_⟩
  -- the derivatives agree
  have hfun : g = h := funext heq
  have h1x : g1 x = h1 x := by
    have k1 := hgd x
    rw [hfun] at k1
    exact k1.unique (hhd x)
  exact h1x

/-- **The endpoint logarithmic derivative**: if `M(b, 1/2, a/(2d)) ≠ 0`, the even solution
`g(x; 2ab - a)` has `g'(1)/g(1) = (a/d)·M_s/M - a/d` at `s = a/(2d)`. -/
theorem even_logDeriv_kummer {d : ℝ} (hd : 0 < d) (a : ℝ) (b : ℂ)
    (hM : kumM b (a / (2 * d)) ≠ 0) :
    serSol d a 0 (2 * a * b - a) 1 ≠ 0 ∧
    serSol1 d a 0 (2 * a * b - a) 1 / serSol d a 0 (2 * a * b - a) 1 =
      ((a / d : ℝ) : ℂ) * kumM1 b (a / (2 * d)) / kumM b (a / (2 * d)) - ((a / d : ℝ) : ℂ) := by
  obtain ⟨h1, h2⟩ := serSol_kummer_transform hd a b 1
  have e1 := serSol_kummer hd a b 1
  have e2 := serSol1_kummer hd a b 1
  simp only [one_pow, mul_one] at e1 e2 h1 h2
  rw [e1] at h1 h2
  rw [e2] at h2
  have hE : Complex.exp ((-(a / (2 * d)) : ℝ)) ≠ 0 := Complex.exp_ne_zero _
  refine ⟨by rw [h1]; exact mul_ne_zero hE hM, ?_⟩
  rw [h1, h2]
  field_simp

end ThermoBlowup
