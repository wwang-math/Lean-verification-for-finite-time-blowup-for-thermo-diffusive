/-
Copyright (c) 2026. All rights reserved.

# Task Q1 (round 9), part 2: L¹/L² common-weight bounds and adjoint-gauge weighted row energy
for the low native Green function (`LowNative`)

* **Q1.3** (port of `SectorGreen9.lean`): `low_L1` and `low_L2` with the same explicit constants
  as `Native.native_L1` and `Native.native_L2`:
  `∫_{-Z}^∞ (1 + x(η)²)|𝔑_z(η, y)| dη ≤ C_tr (360 + 900/γ + 9·10⁶/γ²) Z²`,
  `∫_{-Z}^∞ (1 + x(η)²)|𝔑_z(η, y)|² dη ≤ C_tr² (64800 + 302400/γ + 2·10¹⁰/γ²) Z³`.
* **Q1.4** (stretch): `low_weighted_row_adjoint` and `low_weighted_row_frak`: for `η ∈ [-Z, Z]`,
  `∫_{t ≥ -Z} W₀(t) |G_z(η, t)|² e^{2 b₀ (x(t)² - x(η)²)} dt ≤ 7776 C_tr ℓ(η) ≤ 15552 C_tr Z`,
  proved directly from `low_weighted_energy`, `low_green_symm`, and monotone convergence (`X → ∞`).
-/
import ThermoBlowup.LowAgmon1

open Complex Metric Set MeasureTheory Filter Topology InnerProductSpace
open scoped Real ComplexConjugate ENNReal

namespace ThermoBlowup.LowAgmon

open SectorGreen SectorGreen.LowNative SectorGreen.Robin

/-! ### Pointwise facts on the cut -/

/-- The gauge: `b₀ (x(η)² - x(y)²) ≤ (a/P) (η - y)₊` on the cut below `H`. -/
lemma gauge_le {N : LowNative} {Z : ℝ} (hc : N.Cut Z) {η y : ℝ} (hη : -Z ≤ η) (hηH : η ≤ N.H)
    (hy : -Z ≤ y) (hyH : y ≤ N.H) :
    N.b₀ * (N.xx η ^ 2 - N.xx y ^ 2) ≤ N.a / N.P * max (η - y) 0 := by
  have hx1 := xx_nonneg_of_cut hc hη
  have hx2 := N.xx_le_two hηH
  have hy1 := xx_nonneg_of_cut hc hy
  have hy2 := N.xx_le_two hyH
  have hν := N.ν_pos; have hν1 := N.hν1; have hν2 := N.hν2; have ha := N.a_pos; have hP := N.hP
  have hb0 : 0 ≤ N.b₀ := by unfold LowNative.b₀; apply div_nonneg <;> nlinarith
  have hb1 : N.b₀ ≤ N.a / 4 := by
    unfold LowNative.b₀; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hd : N.xx η - N.xx y = (η - y) / N.P := by unfold LowNative.xx; field_simp; ring
  have e : N.xx η ^ 2 - N.xx y ^ 2 = (N.xx η - N.xx y) * (N.xx η + N.xx y) := by ring
  rcases le_total η y with h | h
  · rw [max_eq_right (by linarith), mul_zero, e]
    have : N.xx η - N.xx y ≤ 0 := by
      rw [hd]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hP.le
    have : (N.xx η - N.xx y) * (N.xx η + N.xx y) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg this (by linarith)
    nlinarith
  · rw [max_eq_left (by linarith), e, hd]
    have h0 : 0 ≤ (η - y) / N.P := div_nonneg (by linarith) hP.le
    have h1 : (η - y) / N.P * (N.xx η + N.xx y) ≤ (η - y) / N.P * 4 :=
      mul_le_mul_of_nonneg_left (by linarith) h0
    have h2 : 0 ≤ (η - y) / N.P * (N.xx η + N.xx y) := mul_nonneg h0 (by linarith)
    calc N.b₀ * ((η - y) / N.P * (N.xx η + N.xx y)) ≤ N.a / 4 * ((η - y) / N.P * 4) :=
          mul_le_mul hb1 h1 h2 (by positivity)
      _ = N.a / N.P * (η - y) := by field_simp

lemma ty_sub_le_of_cut {N : LowNative} {Z : ℝ} (hc : N.Cut Z) {y : ℝ} (hy : -Z ≤ y) :
    ty N y - y ≤ 2 * Z := by
  have := hc.hZh; have := le_abs_self N.h; have := abs_nonneg N.h
  unfold ty
  rcases le_total N.h y with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

lemma P_ge_of_cut {N : LowNative} {Z : ℝ} (hc : N.Cut Z) : 1 ≤ N.P := by
  have := hc.hZP; have := hc.Z_pos; have := abs_nonneg N.c₀; linarith

lemma continuousOn_green (N : LowNative) (Z y : ℝ) :
    ContinuousOn (fun η => N.green Z η y) (Ici (-Z)) :=
  Complex.continuous_conj.comp_continuousOn (continuousOn_rep _)

lemma continuousOn_F (N : LowNative) (Z y : ℝ) :
    ContinuousOn (fun η => (1 + N.xx η ^ 2) * ‖N.frak Z η y‖) (Ici (-Z)) := by
  have hx : Continuous N.xx := continuous_xx N
  have h1 : ContinuousOn (fun η => N.frak Z η y) (Ici (-Z)) := by
    unfold LowNative.frak
    exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul ((hx.pow 2).sub continuous_const)))).continuousOn.mul
      (continuousOn_green N Z y)
  exact ((continuous_const.add (hx.pow 2)).continuousOn).mul h1.norm

lemma continuousOn_F2 (N : LowNative) (Z y : ℝ) :
    ContinuousOn (fun η => (1 + N.xx η ^ 2) * ‖N.frak Z η y‖ ^ 2) (Ici (-Z)) := by
  have hx : Continuous N.xx := continuous_xx N
  have h1 : ContinuousOn (fun η => N.frak Z η y) (Ici (-Z)) := by
    unfold LowNative.frak
    exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul ((hx.pow 2).sub continuous_const)))).continuousOn.mul
      (continuousOn_green N Z y)
  exact ((continuous_const.add (hx.pow 2)).continuousOn).mul (h1.norm.pow 2)

/-! ### Q1.3: The three regions and `low_L1`, `low_L2` -/

/-- **Region I** (`-Z ≤ η ≤ t_y`): `(1 + x²)|𝔑| ≤ 180 C_tr Z`. -/
lemma bound_core {N : LowNative} {Z : ℝ} (hc : N.Cut Z) (haZ : 2 * N.a * Z ≤ N.P) {y η : ℝ}
    (hy : -Z ≤ y) (hyZ : y ≤ Z) (hη : -Z ≤ η) (hηt : η ≤ ty N y) :
    (1 + N.xx η ^ 2) * ‖N.frak Z η y‖ ≤ 180 * N.Ctr * Z := by
  have hty := ty_le_of_cut hc hyZ
  have hηH : η ≤ N.H := hηt.trans hty
  have hyH : y ≤ N.H := hyZ.trans hc.ZH
  have hC := N.Ctr_pos
  have hZ := hc.Z_pos
  have hP := N.hP
  have ha := N.a_pos
  have hx1 := xx_nonneg_of_cut hc hη
  have hx2 := N.xx_le_two hηH
  have h5 : 1 + N.xx η ^ 2 ≤ 5 := by nlinarith
  have hg := gauge_le hc hη hηH hy hyH
  have hg2 : N.a / N.P * max (η - y) 0 ≤ 1 := by
    have h1 : max (η - y) 0 ≤ 2 * Z := max_le (by linarith [ty_sub_le_of_cut hc hy]) (by linarith)
    calc N.a / N.P * max (η - y) 0 ≤ N.a / N.P * (2 * Z) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 1 := by rw [div_mul_eq_mul_div, div_le_one hP]; linarith
  have hexp : Real.exp (N.b₀ * (N.xx η ^ 2 - N.xx y ^ 2)) ≤ 3 := by
    calc _ ≤ Real.exp 1 := Real.exp_le_exp.mpr (hg.trans hg2)
      _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have hG := low_native_core hc hη hηH hy hyH
  have hl1 := hc.ell_le hη
  have hl2 := hc.ell_le hy
  have hsq : √(ell0 N.h η * ell0 N.h y) ≤ 2 * Z := by
    rw [show 2 * Z = √((2 * Z) ^ 2) by rw [Real.sqrt_sq (by linarith)]]
    apply Real.sqrt_le_sqrt
    have := one_le_ell0 N.h η; have := one_le_ell0 N.h y
    rw [sq]; exact mul_le_mul hl1 hl2 (by linarith) (by linarith)
  have hG2 : ‖N.green Z η y‖ ≤ 12 * N.Ctr * Z := by nlinarith
  rw [LowNative.norm_frak]
  have hgn := norm_nonneg (N.green Z η y)
  calc (1 + N.xx η ^ 2) * (Real.exp (N.b₀ * (N.xx η ^ 2 - N.xx y ^ 2)) * ‖N.green Z η y‖)
      ≤ 5 * (3 * (12 * N.Ctr * Z)) := by
        apply mul_le_mul h5 (mul_le_mul hexp hG2 hgn (by norm_num)) (by positivity) (by norm_num)
    _ = 180 * N.Ctr * Z := by ring

/-- **Region II** (`t_y ≤ η ≤ H`): `(1 + x²)|𝔑| ≤ 15 C_tr √(2016 Z) e^{-(3γ/4)(η - t_y)}`. -/
lemma bound_hot {N : LowNative} {Z : ℝ} (hc : N.Cut Z) (haP : 4 * N.a ≤ γ N * N.P)
    (haZ : 2 * N.a * Z ≤ N.P) {y η : ℝ} (hy : -Z ≤ y) (hyZ : y ≤ Z) (hη1 : ty N y ≤ η)
    (hη2 : η ≤ N.H) :
    (1 + N.xx η ^ 2) * ‖N.frak Z η y‖ ≤
      15 * N.Ctr * √(2016 * Z) * Real.exp (-(3 * γ N / 4 * (η - ty N y))) := by
  have hη : -Z ≤ η := (hc.Lh.trans (h_le_ty N y)).trans hη1
  have hyH : y ≤ N.H := hyZ.trans hc.ZH
  have hC := N.Ctr_pos
  have hZ := hc.Z_pos
  have hP := N.hP
  have hγ := γ_pos N
  have ha := N.a_pos
  have hx1 := xx_nonneg_of_cut hc hη
  have hx2 := N.xx_le_two hη2
  have h5 : 1 + N.xx η ^ 2 ≤ 5 := by nlinarith
  have hg := gauge_le hc hη hη2 hy hyH
  have hyt := y_le_ty N y
  have hg2 : N.a / N.P * max (η - y) 0 ≤ γ N / 4 * (η - ty N y) + 1 := by
    rw [max_eq_left (by linarith)]
    have h1 : N.a / N.P ≤ γ N / 4 := by rw [div_le_iff₀ hP]; linarith
    have h2 : N.a / N.P * (ty N y - y) ≤ 1 := by
      have := ty_sub_le_of_cut hc hy
      calc N.a / N.P * (ty N y - y) ≤ N.a / N.P * (2 * Z) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ ≤ 1 := by rw [div_mul_eq_mul_div, div_le_one hP]; linarith
    have h3 : N.a / N.P * (η - ty N y) ≤ γ N / 4 * (η - ty N y) :=
      mul_le_mul_of_nonneg_right h1 (by linarith)
    have e : N.a / N.P * (η - y) = N.a / N.P * (η - ty N y) + N.a / N.P * (ty N y - y) := by ring
    linarith
  have hG := low_hot hc hy hyZ hη1 hη2
  have hl := hc.ell_le hy
  have hs : √(864 * ell0 N.h y) ≤ √(2016 * Z) := Real.sqrt_le_sqrt (by linarith)
  rw [LowNative.norm_frak]
  have hgn := norm_nonneg (N.green Z η y)
  have hE : Real.exp (N.b₀ * (N.xx η ^ 2 - N.xx y ^ 2)) ≤
      3 * Real.exp (γ N / 4 * (η - ty N y)) := by
    calc _ ≤ Real.exp (γ N / 4 * (η - ty N y) + 1) := Real.exp_le_exp.mpr (hg.trans hg2)
      _ = Real.exp 1 * Real.exp (γ N / 4 * (η - ty N y)) := by rw [Real.exp_add]; ring
      _ ≤ 3 * Real.exp (γ N / 4 * (η - ty N y)) := by
          have := Real.exp_one_lt_d9
          exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have hG2 : ‖N.green Z η y‖ ≤ N.Ctr * √(2016 * Z) * Real.exp (-(γ N * (η - ty N y))) :=
    hG.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hC.le)
      (Real.exp_pos _).le)
  calc (1 + N.xx η ^ 2) * (Real.exp (N.b₀ * (N.xx η ^ 2 - N.xx y ^ 2)) * ‖N.green Z η y‖)
      ≤ 5 * (3 * Real.exp (γ N / 4 * (η - ty N y)) *
          (N.Ctr * √(2016 * Z) * Real.exp (-(γ N * (η - ty N y))))) := by
        apply mul_le_mul h5 (mul_le_mul hE hG2 hgn (by positivity)) (by positivity) (by norm_num)
    _ = 15 * N.Ctr * √(2016 * Z) * (Real.exp (γ N / 4 * (η - ty N y)) *
          Real.exp (-(γ N * (η - ty N y)))) := by ring
    _ = 15 * N.Ctr * √(2016 * Z) * Real.exp (-(3 * γ N / 4 * (η - ty N y))) := by
        rw [← Real.exp_add]; ring_nf

/-- Shifted Gaussian tail valid for all `η ≥ H` (including `[H, η_X(2)]` where `x(η) ≤ 2`):
`(1 + x(η)²) e^{-a (max 2 x(η)² - 4) / 16} ≤ 384 e^{-(η - H)/(8P)}`. -/
lemma gauss_tail_low {N : LowNative} {Z : ℝ} (hc : N.Cut Z) {η : ℝ} (hη : N.H ≤ η) :
    (1 + N.xx η ^ 2) * Real.exp (-(N.a * (max 2 (N.xx η) ^ 2 - 4) / 16)) ≤
      384 * Real.exp (-(1 / (8 * N.P) * (η - N.H))) := by
  have hP := N.hP
  have hηL : -Z ≤ η := by have := hc.ZH; have := hc.Z_pos; linarith
  have hx0 : 0 ≤ N.xx η := xx_nonneg_of_cut hc hηL
  have hgap : ηX N 2 - N.H ≤ N.P := by
    unfold ηX LowNative.H
    have := hc.hZP; have := hc.Z_pos; have := le_abs_self N.c₀
    linarith
  rcases le_total (N.xx η) 2 with hx2 | hx2
  · rw [max_eq_left hx2]
    have hη2 : η ≤ ηX N 2 := (xx_le_iff N).mp hx2
    have h1 : 1 + N.xx η ^ 2 ≤ 5 := by nlinarith
    have h2 : 1 / (8 * N.P) * (η - N.H) ≤ 1 / 8 := by
      have : η - N.H ≤ N.P := by linarith
      calc 1 / (8 * N.P) * (η - N.H) ≤ 1 / (8 * N.P) * N.P :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = 1 / 8 := by field_simp
    have h3 : (7 / 8 : ℝ) ≤ Real.exp (-(1 / (8 * N.P) * (η - N.H))) := by
      have := Real.add_one_le_exp (-(1 / (8 * N.P) * (η - N.H)))
      linarith
    simp only [show (2 : ℝ) ^ 2 - 4 = 0 by norm_num, mul_zero, zero_div, neg_zero, Real.exp_zero,
      mul_one]
    linarith
  · rw [max_eq_right hx2]
    set u := N.xx η - 2 with hu
    have hu0 : 0 ≤ u := by linarith
    have h1 : 1 + N.xx η ^ 2 ≤ 128 * Real.exp (u / 8) := by
      have e1 := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ u / 8) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at e1
      norm_num at e1
      have e : 1 + N.xx η ^ 2 = 5 + 4 * u + u ^ 2 := by rw [hu]; ring
      nlinarith
    have h2 : Real.exp (-(N.a * (N.xx η ^ 2 - 4) / 16)) ≤ Real.exp (-(u / 4)) := by
      apply Real.exp_le_exp.mpr
      have ha1 : 1 ≤ N.a := by linarith [N.ha]
      have : u / 4 ≤ (N.xx η ^ 2 - 4) / 16 := by rw [hu]; nlinarith
      have h3 : (N.xx η ^ 2 - 4) / 16 ≤ N.a * (N.xx η ^ 2 - 4) / 16 := by
        have : 0 ≤ N.xx η ^ 2 - 4 := by nlinarith
        rw [mul_div_assoc]; nlinarith
      linarith
    have hu_ge : (η - N.H) / N.P - 1 ≤ u := by
      have eu : u = (η - ηX N 2) / N.P := by
        rw [hu]; unfold LowNative.xx ηX; field_simp [hP.ne']; ring
      rw [eu]
      have : (η - N.H) / N.P - 1 = (η - N.H - N.P) / N.P := by field_simp
      rw [this]
      exact div_le_div_of_nonneg_right (by linarith) hP.le
    have h3 : Real.exp (-(u / 8)) ≤ 3 * Real.exp (-(1 / (8 * N.P) * (η - N.H))) := by
      have hexp : -(u / 8) ≤ 1 + -(1 / (8 * N.P) * (η - N.H)) := by
        have e : (η - N.H) / N.P / 8 = 1 / (8 * N.P) * (η - N.H) := by field_simp
        linarith
      calc Real.exp (-(u / 8)) ≤ Real.exp (1 + -(1 / (8 * N.P) * (η - N.H))) :=
            Real.exp_le_exp.mpr hexp
        _ = Real.exp 1 * Real.exp (-(1 / (8 * N.P) * (η - N.H))) := Real.exp_add _ _
        _ ≤ 3 * Real.exp (-(1 / (8 * N.P) * (η - N.H))) := by
            have := Real.exp_one_lt_d9
            exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    calc (1 + N.xx η ^ 2) * Real.exp (-(N.a * (N.xx η ^ 2 - 4) / 16))
        ≤ 128 * Real.exp (u / 8) * Real.exp (-(u / 4)) :=
          mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
      _ = 128 * Real.exp (-(u / 8)) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ 128 * (3 * Real.exp (-(1 / (8 * N.P) * (η - N.H)))) :=
          mul_le_mul_of_nonneg_left h3 (by norm_num)
      _ = 384 * Real.exp (-(1 / (8 * N.P) * (η - N.H))) := by ring

/-- **Region III** (`η ≥ H`):
`(1 + x²)|𝔑| ≤ 384 √(2016 C_tr Z P) e^{-γP/4} e^{-(η - H)/(8P)}`. -/
lemma bound_far {N : LowNative} {Z : ℝ} (hc : N.Cut Z) (haP : 4 * N.a ≤ γ N * N.P) {y η : ℝ}
    (hy : -Z ≤ y) (hyZ : y ≤ Z) (hη : N.H ≤ η) :
    (1 + N.xx η ^ 2) * ‖N.frak Z η y‖ ≤ 384 * √(2016 * N.Ctr * Z * N.P) *
      Real.exp (-(γ N * N.P / 4)) * Real.exp (-(1 / (8 * N.P) * (η - N.H))) := by
  have hf := low_far_common_clamp hc haP hy hyZ hη
  have hsq : √(1728 * N.Ctr * Z * N.P) ≤ √(2016 * N.Ctr * Z * N.P) := by
    apply Real.sqrt_le_sqrt
    have hpos : 0 ≤ N.Ctr * Z * N.P := by
      have := N.Ctr_pos; have := hc.Z_pos; have := N.hP; positivity
    linarith
  have ht := gauss_tail_low hc hη
  have h1 : 0 ≤ 1 + N.xx η ^ 2 := by positivity
  calc (1 + N.xx η ^ 2) * ‖N.frak Z η y‖
      ≤ (1 + N.xx η ^ 2) * (√(1728 * N.Ctr * Z * N.P) * Real.exp (-(γ N * N.P / 4)) *
          Real.exp (-(N.a * (max 2 (N.xx η) ^ 2 - 4) / 16))) :=
        mul_le_mul_of_nonneg_left hf h1
    _ = √(1728 * N.Ctr * Z * N.P) * Real.exp (-(γ N * N.P / 4)) *
        ((1 + N.xx η ^ 2) * Real.exp (-(N.a * (max 2 (N.xx η) ^ 2 - 4) / 16))) := by ring
    _ ≤ √(2016 * N.Ctr * Z * N.P) * Real.exp (-(γ N * N.P / 4)) *
        (384 * Real.exp (-(1 / (8 * N.P) * (η - N.H)))) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le) ht (by positivity)
          (by positivity)
    _ = _ := by ring

lemma one_le_Ctr_low (N : LowNative) : 1 ≤ N.Ctr := by
  unfold LowNative.Ctr
  have := N.hch
  have : 0 ≤ 4 / N.ch := by positivity
  linarith

/-- **The `L¹` bound for `LowNative`** (port of `Native.native_L1`): uniformly for `y ∈ [-Z, Z]`,
`∫_{-Z}^∞ (1 + x(η)²)|𝔑_z(η, y)| dη ≤ C_tr (360 + 900/γ + 9·10⁶/γ²) Z²`. -/
theorem low_L1 {N : LowNative} {Z : ℝ} (hc : N.Cut Z) (haP : 4 * N.a ≤ γ N * N.P)
    (haZ : 2 * N.a * Z ≤ N.P) {y : ℝ} (hy : -Z ≤ y) (hyZ : y ≤ Z) :
    IntegrableOn (fun η => (1 + N.xx η ^ 2) * ‖N.frak Z η y‖) (Ioi (-Z)) ∧
      ∫ η in Ioi (-Z), (1 + N.xx η ^ 2) * ‖N.frak Z η y‖ ≤
        N.Ctr * (360 + 900 / γ N + 9 * 10 ^ 6 / γ N ^ 2) * Z ^ 2 := by
  have hty := ty_le_of_cut hc hyZ
  have hLt : -Z ≤ ty N y := hc.Lh.trans (h_le_ty N y)
  have hγ := γ_pos N
  have hP := N.hP
  have hP1 := P_ge_of_cut hc
  have hC := N.Ctr_pos
  have hC1 := one_le_Ctr_low N
  have hZ := hc.Z_pos
  have hk₃ : 0 < 1 / (8 * N.P) := by positivity
  obtain ⟨hint, hbound⟩ := three_region (F := fun η => (1 + N.xx η ^ 2) * ‖N.frak Z η y‖)
    (A₁ := 180 * N.Ctr * Z) (A₂ := 15 * N.Ctr * √(2016 * Z))
    (A₃ := 384 * √(2016 * N.Ctr * Z * N.P) * Real.exp (-(γ N * N.P / 4)))
    (k₂ := 3 * γ N / 4) (k₃ := 1 / (8 * N.P)) hLt hty (by positivity) hk₃
    (by positivity) (continuousOn_F N Z y) (fun η => by positivity)
    (fun η hη => bound_core hc haZ hy hyZ hη.1.le hη.2)
    (fun η hη => bound_hot hc haP haZ hy hyZ hη.1.le hη.2)
    (fun η hη => bound_far hc haP hy hyZ (le_of_lt hη))
  refine ⟨hint, hbound.trans ?_⟩
  have hty' : ty N y ≤ Z := by
    have := hc.hZh; have := le_abs_self N.h; unfold ty; exact max_le (by linarith) hyZ
  have c1 : 180 * N.Ctr * Z * (ty N y - -Z) ≤ N.Ctr * 360 * Z ^ 2 := by
    have := mul_le_mul_of_nonneg_left (show ty N y - -Z ≤ 2 * Z by linarith)
      (show 0 ≤ 180 * N.Ctr * Z by positivity)
    nlinarith
  have hs1 : √(2016 * Z) ≤ 45 * Z ^ 2 := by
    have := Native.sqrt_le_sq_mul (c := 1) le_rfl (by linarith : (1 : ℝ) ≤ Z); simpa using this
  have c2 : 15 * N.Ctr * √(2016 * Z) / (3 * γ N / 4) ≤ N.Ctr * (900 / γ N) * Z ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have e : N.Ctr * (900 / γ N) * Z ^ 2 * (3 * γ N / 4) = 675 * N.Ctr * Z ^ 2 := by
      field_simp; ring
    rw [e]; nlinarith
  have hsP : √(2016 * N.Ctr * Z * N.P) = √(2016 * N.Ctr * Z) * √N.P :=
    Real.sqrt_mul (by positivity) _
  have hs2 := Native.sqrt_le_sq_mul hC1 (by linarith : (1 : ℝ) ≤ Z)
  have hsqP : √N.P ≤ N.P := by
    calc √N.P ≤ √(N.P ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = N.P := Real.sqrt_sq hP.le
  have hexp : N.P ^ 2 * Real.exp (-(γ N * N.P / 4)) ≤ 64 / γ N ^ 2 := by
    have := sq_mul_exp_le (k := γ N / 8) (P := N.P) (by positivity) hP.le
    rw [show 2 * (γ N / 8) * N.P = γ N * N.P / 4 by ring] at this
    calc _ ≤ 1 / (γ N / 8) ^ 2 := this
      _ = 64 / γ N ^ 2 := by field_simp; ring
  have c3 : 384 * √(2016 * N.Ctr * Z * N.P) * Real.exp (-(γ N * N.P / 4)) / (1 / (8 * N.P)) ≤
      N.Ctr * (9 * 10 ^ 6 / γ N ^ 2) * Z ^ 2 := by
    rw [div_div_eq_mul_div, div_one, hsP]
    have hE := Real.exp_pos (-(γ N * N.P / 4))
    calc 384 * (√(2016 * N.Ctr * Z) * √N.P) * Real.exp (-(γ N * N.P / 4)) * (8 * N.P)
        ≤ 384 * (45 * N.Ctr * Z ^ 2 * N.P) * Real.exp (-(γ N * N.P / 4)) * (8 * N.P) := by
          gcongr
      _ = 138240 * N.Ctr * Z ^ 2 * (N.P ^ 2 * Real.exp (-(γ N * N.P / 4))) := by ring
      _ ≤ 138240 * N.Ctr * Z ^ 2 * (64 / γ N ^ 2) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ ≤ N.Ctr * (9 * 10 ^ 6 / γ N ^ 2) * Z ^ 2 := by
          rw [show 138240 * N.Ctr * Z ^ 2 * (64 / γ N ^ 2) =
            N.Ctr * (8847360 / γ N ^ 2) * Z ^ 2 by ring]
          gcongr
          norm_num
  have e : N.Ctr * (360 + 900 / γ N + 9 * 10 ^ 6 / γ N ^ 2) * Z ^ 2 =
      N.Ctr * 360 * Z ^ 2 + N.Ctr * (900 / γ N) * Z ^ 2 +
        N.Ctr * (9 * 10 ^ 6 / γ N ^ 2) * Z ^ 2 := by ring
  rw [e]
  linarith

/-- **The `L²` bound for `LowNative`** (port of `Native.native_L2`): uniformly for `y ∈ [-Z, Z]`,
`∫_{-Z}^∞ (1 + x(η)²)|𝔑_z(η, y)|² dη ≤ C_tr² (64800 + 302400/γ + 2·10¹⁰/γ²) Z³`. -/
theorem low_L2 {N : LowNative} {Z : ℝ} (hc : N.Cut Z) (haP : 4 * N.a ≤ γ N * N.P)
    (haZ : 2 * N.a * Z ≤ N.P) {y : ℝ} (hy : -Z ≤ y) (hyZ : y ≤ Z) :
    IntegrableOn (fun η => (1 + N.xx η ^ 2) * ‖N.frak Z η y‖ ^ 2) (Ioi (-Z)) ∧
      ∫ η in Ioi (-Z), (1 + N.xx η ^ 2) * ‖N.frak Z η y‖ ^ 2 ≤
        N.Ctr ^ 2 * (64800 + 302400 / γ N + 2 * 10 ^ 10 / γ N ^ 2) * Z ^ 3 := by
  have hty := ty_le_of_cut hc hyZ
  have hLt : -Z ≤ ty N y := hc.Lh.trans (h_le_ty N y)
  have hγ := γ_pos N
  have hP := N.hP
  have hP1 := P_ge_of_cut hc
  have hC := N.Ctr_pos
  have hC1 := one_le_Ctr_low N
  have hZ := hc.Z_pos
  have hk₃ : 0 < 1 / (4 * N.P) := by positivity
  have hsq : ∀ η, (1 + N.xx η ^ 2) * ‖N.frak Z η y‖ ^ 2 ≤
      ((1 + N.xx η ^ 2) * ‖N.frak Z η y‖) ^ 2 := by
    intro η
    have h1 : 1 ≤ 1 + N.xx η ^ 2 := by nlinarith [sq_nonneg (N.xx η)]
    have h2 := sq_nonneg ‖N.frak Z η y‖
    nlinarith
  have hsq' : ∀ {η A : ℝ}, (1 + N.xx η ^ 2) * ‖N.frak Z η y‖ ≤ A →
      (1 + N.xx η ^ 2) * ‖N.frak Z η y‖ ^ 2 ≤ A ^ 2 := by
    intro η A hA
    have h0 : 0 ≤ (1 + N.xx η ^ 2) * ‖N.frak Z η y‖ := by positivity
    exact (hsq η).trans (pow_le_pow_left₀ h0 hA 2)
  obtain ⟨hint, hbound⟩ := three_region (F := fun η => (1 + N.xx η ^ 2) * ‖N.frak Z η y‖ ^ 2)
    (A₁ := (180 * N.Ctr * Z) ^ 2) (A₂ := (15 * N.Ctr * √(2016 * Z)) ^ 2)
    (A₃ := (384 * √(2016 * N.Ctr * Z * N.P) * Real.exp (-(γ N * N.P / 4))) ^ 2)
    (k₂ := 3 * γ N / 2) (k₃ := 1 / (4 * N.P)) hLt hty (by positivity) hk₃
    (by positivity) (continuousOn_F2 N Z y) (fun η => by positivity)
    (fun η hη => hsq' (bound_core hc haZ hy hyZ hη.1.le hη.2))
    (fun η hη => by
      have h := hsq' (bound_hot hc haP haZ hy hyZ hη.1.le hη.2)
      rw [Native.sq_mul_exp] at h
      convert h using 3; ring)
    (fun η hη => by
      have h := hsq' (bound_far hc haP hy hyZ (le_of_lt hη))
      rw [Native.sq_mul_exp] at h
      convert h using 3; field_simp; ring)
  refine ⟨hint, hbound.trans ?_⟩
  have hty' : ty N y ≤ Z := by
    have := hc.hZh; have := le_abs_self N.h; unfold ty; exact max_le (by linarith) hyZ
  have hZ3 : Z ≤ Z ^ 3 := by
    have h1 : 1 ≤ Z ^ 2 := by nlinarith
    calc Z = Z * 1 := by ring
      _ ≤ Z * Z ^ 2 := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = Z ^ 3 := by ring
  have hC2 : N.Ctr ≤ N.Ctr ^ 2 := by nlinarith
  have c1 : (180 * N.Ctr * Z) ^ 2 * (ty N y - -Z) ≤ N.Ctr ^ 2 * 64800 * Z ^ 3 := by
    have : (180 * N.Ctr * Z) ^ 2 * (ty N y - -Z) ≤ (180 * N.Ctr * Z) ^ 2 * (2 * Z) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  have c2 : (15 * N.Ctr * √(2016 * Z)) ^ 2 / (3 * γ N / 2) ≤
      N.Ctr ^ 2 * (302400 / γ N) * Z ^ 3 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), div_le_iff₀ (by positivity)]
    have e : N.Ctr ^ 2 * (302400 / γ N) * Z ^ 3 * (3 * γ N / 2) =
        453600 * N.Ctr ^ 2 * Z ^ 3 := by
      field_simp; ring
    rw [e]
    have : (15 * N.Ctr) ^ 2 * (2016 * Z) = 453600 * N.Ctr ^ 2 * Z := by ring
    rw [this]; nlinarith
  have hexp : N.P ^ 2 * Real.exp (-(γ N * N.P / 2)) ≤ 16 / γ N ^ 2 := by
    have := sq_mul_exp_le (k := γ N / 4) (P := N.P) (by positivity) hP.le
    rw [show 2 * (γ N / 4) * N.P = γ N * N.P / 2 by ring] at this
    calc _ ≤ 1 / (γ N / 4) ^ 2 := this
      _ = 16 / γ N ^ 2 := by field_simp; ring
  have c3 : (384 * √(2016 * N.Ctr * Z * N.P) * Real.exp (-(γ N * N.P / 4))) ^ 2 /
      (1 / (4 * N.P)) ≤ N.Ctr ^ 2 * (2 * 10 ^ 10 / γ N ^ 2) * Z ^ 3 := by
    rw [Native.sq_mul_exp, mul_pow, Real.sq_sqrt (by positivity), div_div_eq_mul_div, div_one,
      show 2 * -(γ N * N.P / 4) = -(γ N * N.P / 2) by ring]
    calc 384 ^ 2 * (2016 * N.Ctr * Z * N.P) * Real.exp (-(γ N * N.P / 2)) * (4 * N.P)
        = 1189085184 * N.Ctr * Z * (N.P ^ 2 * Real.exp (-(γ N * N.P / 2))) := by ring
      _ ≤ 1189085184 * N.Ctr * Z * (16 / γ N ^ 2) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = N.Ctr * (19025362944 / γ N ^ 2) * Z := by ring
      _ ≤ N.Ctr ^ 2 * (2 * 10 ^ 10 / γ N ^ 2) * Z ^ 3 := by
          have h1 : 19025362944 / γ N ^ 2 ≤ 2 * 10 ^ 10 / γ N ^ 2 := by gcongr; norm_num
          have h2 : 0 ≤ 19025362944 / γ N ^ 2 := by positivity
          exact mul_le_mul (mul_le_mul hC2 h1 h2 (by positivity)) hZ3 (by linarith) (by positivity)
  have e : N.Ctr ^ 2 * (64800 + 302400 / γ N + 2 * 10 ^ 10 / γ N ^ 2) * Z ^ 3 =
      N.Ctr ^ 2 * 64800 * Z ^ 3 + N.Ctr ^ 2 * (302400 / γ N) * Z ^ 3 +
        N.Ctr ^ 2 * (2 * 10 ^ 10 / γ N ^ 2) * Z ^ 3 := by ring
  rw [e]
  linarith

/-! ### Q1.4 (stretch): Weighted row energy with the adjoint gauge -/

/-- On `(-Z, η_X(X)]`, the adjoint gauge exponent `b₀(x(t)² - x(η)²)` is dominated by
`φ_η^X(t) + 1`. -/
lemma adjoint_gauge_le_phi_add_one {N : LowNative} {Z : ℝ} (hc : N.Cut Z)
    (haP : 4 * N.a ≤ γ N * N.P) (haZ : 2 * N.a * Z ≤ N.P) {η X t : ℝ} (hX : 2 ≤ X)
    (hη : -Z ≤ η) (hηZ : η ≤ Z) (ht : -Z ≤ t) (htX : t ≤ ηX N X) :
    N.b₀ * (N.xx t ^ 2 - N.xx η ^ 2) ≤ phi N η X t + 1 := by
  have hty := ty_le_of_cut hc hηZ
  have hηH : η ≤ N.H := hηZ.trans hc.ZH
  have hP := N.hP
  have ha := N.a_pos
  have hγ := γ_pos N
  rcases le_total t (ty N η) with ht1 | ht1
  · -- `-Z ≤ t ≤ t_η`: `φ = 0`, gauge `≤ 1`
    rw [phi_low hX hty ht1, zero_add]
    have hg := gauge_le hc ht (ht1.trans hty) hη hηH
    have hmax : max (t - η) 0 ≤ 2 * Z := max_le (by linarith [ty_sub_le_of_cut hc hη]) (by linarith)
    calc N.b₀ * (N.xx t ^ 2 - N.xx η ^ 2) ≤ N.a / N.P * max (t - η) 0 := hg
      _ ≤ N.a / N.P * (2 * Z) := mul_le_mul_of_nonneg_left hmax (by positivity)
      _ ≤ 1 := by rw [div_mul_eq_mul_div, div_le_one hP]; linarith
  · rcases le_total t N.H with ht2 | ht2
    · -- `t_η ≤ t ≤ H`: `φ = γ(t - t_η)`, gauge `≤ (γ/4)(t - t_η) + 1 ≤ φ + 1`
      rw [paperWeight_eq_hot hX ht1 ht2]
      have hg := gauge_le hc ht ht2 hη hηH
      have hηt := y_le_ty N η
      have h1 : N.a / N.P ≤ γ N / 4 := by rw [div_le_iff₀ hP]; linarith
      have h2 : N.a / N.P * (ty N η - η) ≤ 1 := by
        calc N.a / N.P * (ty N η - η) ≤ N.a / N.P * (2 * Z) :=
              mul_le_mul_of_nonneg_left (ty_sub_le_of_cut hc hη) (by positivity)
          _ ≤ 1 := by rw [div_mul_eq_mul_div, div_le_one hP]; linarith
      have h3 : N.a / N.P * (t - ty N η) ≤ γ N / 4 * (t - ty N η) :=
        mul_le_mul_of_nonneg_right h1 (by linarith)
      have e : N.a / N.P * (t - η) = N.a / N.P * (t - ty N η) + N.a / N.P * (ty N η - η) := by ring
      rw [max_eq_left (by linarith)] at hg
      nlinarith
    · -- `H ≤ t ≤ η_X(X)`: `φ = γ(H - t_η) + γ_ν a (max 2 x(t)² - 4)` beats `b₀(x(t)² - x(η)²)`
      rw [paperWeight_eq_far_clamp hX hty ht2 htX]
      have hx0 : 0 ≤ N.xx t := xx_nonneg_of_cut hc ht
      have hg := gauss_exponent_clamp N (xy := N.xx η) hx0
      have hHt : N.P / 2 ≤ N.H - ty N η := by
        have := hc.hZP; have := hc.hZh; have := le_abs_self N.h
        unfold LowNative.H ty
        have : max N.h η ≤ Z := max_le (by linarith) hηZ
        linarith
      have hmax0 : 0 ≤ N.a * (max 2 (N.xx t) ^ 2 - 4) / 16 := by
        have h2 := le_max_left (2 : ℝ) (N.xx t)
        have : 0 ≤ max 2 (N.xx t) ^ 2 - 4 := by nlinarith
        positivity
      have hγH : N.a ≤ γ N * (N.H - ty N η) := by
        have : γ N * (N.P / 2) ≤ γ N * (N.H - ty N η) := mul_le_mul_of_nonneg_left hHt hγ.le
        linarith
      linarith

/-- On `Ioi (-Z)`, the energy norm `‖fn (wgreen N Z η X hX hty)‖²` equals
`∫ t in Ioi (-Z), W₀(t) e^{2 φ_η^X(t)} |G(t, η)|²`. -/
lemma norm_sq_fn_wgreen_eq {N : LowNative} {Z η X : ℝ} (hX : 2 ≤ X) (hty : ty N η ≤ N.H) :
    ∫ t in Ioi (-Z), N.W₀ t * Real.exp (2 * phi N η X t) * ‖N.green Z t η‖ ^ 2 =
      ‖fn (wgreen N Z η X hX hty)‖ ^ 2 := by
  have hae : (fun t => (N.robin Z).W₀ t * ‖(fn (wgreen N Z η X hX hty) : ℝ → ℂ) t‖ ^ 2)
      =ᵐ[(N.robin Z).μ₁]
      fun t => N.W₀ t * Real.exp (2 * phi N η X t) * ‖N.green Z t η‖ ^ 2 := by
    filter_upwards [fn_ae_rep (wgreen_mem (Z := Z) hX hty), ae_gt_L (S := N.robin Z)] with t h1 h2
    have h2' : -Z < t := h2
    have h1' : (fn (wgreen N Z η X hX hty) : ℝ → ℂ) t = rep (wgreen N Z η X hX hty) t := h1
    rw [h1', rep_wgreen hX hty h2'.le, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), Complex.norm_conj, mul_pow, ← Real.exp_nat_mul]
    show N.W₀ t * (Real.exp (↑(2 : ℕ) * phi N η X t) * ‖N.green Z t η‖ ^ 2) = _
    push_cast; ring
  rw [norm_sq_μ₂]
  exact (integral_congr_ae hae).symm

/-- **Q1.4 (stretch): weighted row energy with the adjoint gauge**, in the `ell0` form:
for `η ∈ [-Z, Z]`,
`∫_{t ≥ -Z} W₀(t) |G_z(η, t)|² e^{2 b₀ (x(t)² - x(η)²)} dt ≤ 7776 C_tr ℓ(η)`. -/
theorem low_weighted_row_adjoint_ell {N : LowNative} {Z : ℝ} (hc : N.Cut Z)
    (haP : 4 * N.a ≤ γ N * N.P) (haZ : 2 * N.a * Z ≤ N.P) {η : ℝ} (hη : -Z ≤ η) (hηZ : η ≤ Z) :
    IntegrableOn (fun t => N.W₀ t * ‖N.green Z η t‖ ^ 2 *
        Real.exp (2 * N.b₀ * (N.xx t ^ 2 - N.xx η ^ 2))) (Ioi (-Z)) ∧
      ∫ t in Ioi (-Z), N.W₀ t * ‖N.green Z η t‖ ^ 2 *
          Real.exp (2 * N.b₀ * (N.xx t ^ 2 - N.xx η ^ 2)) ≤
        7776 * N.Ctr * ell0 N.h η := by
  have hty := ty_le_of_cut hc hηZ
  set f : ℝ → ℝ := fun t => N.W₀ t * ‖N.green Z η t‖ ^ 2 *
      Real.exp (2 * N.b₀ * (N.xx t ^ 2 - N.xx η ^ 2)) with hfdef
  set f' : ℝ → ℝ := fun t => N.W₀ t * ‖N.green Z t η‖ ^ 2 *
      Real.exp (2 * N.b₀ * (N.xx t ^ 2 - N.xx η ^ 2)) with hf'def
  have hf_nonneg : ∀ t, 0 ≤ f t := fun t => by
    have hW0 : 0 ≤ N.W₀ t := (sq_nonneg N.κ).trans (N.κsq_le_W₀ t)
    positivity
  have hfeq : ∀ t ∈ Ioi (-Z), f t = f' t := fun t ht => by
    simp only [hfdef, hf'def]
    rw [N.low_green_symm Z hη (le_of_lt ht)]
  have hf'_meas : AEStronglyMeasurable f' (volume.restrict (Ioi (-Z))) := by
    have hW : AEStronglyMeasurable N.W₀ (volume.restrict (Ioi (-Z))) :=
      N.measurable_W₀.aestronglyMeasurable
    have hG : AEStronglyMeasurable (fun t => ‖N.green Z t η‖ ^ 2) (volume.restrict (Ioi (-Z))) :=
      (((continuousOn_green N Z η).norm.pow 2).mono Ioi_subset_Ici_self).aestronglyMeasurable
        measurableSet_Ioi
    have hE : AEStronglyMeasurable (fun t => Real.exp (2 * N.b₀ * (N.xx t ^ 2 - N.xx η ^ 2)))
        (volume.restrict (Ioi (-Z))) :=
      (Real.continuous_exp.comp (continuous_const.mul
        (((continuous_xx N).pow 2).sub continuous_const))).aestronglyMeasurable
    exact (hW.mul hG).mul hE
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi (-Z))) :=
    hf'_meas.congr ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht => (hfeq t ht).symm))
  -- Exhaust `Ioi (-Z)` by `S n = Ioc (-Z) (ηX N (n + 2))` and apply monotone convergence
  set S : ℕ → Set ℝ := fun n => Ioc (-Z) (ηX N ((n : ℝ) + 2)) with hSdef
  set g : ℕ → ℝ → ℝ≥0∞ := fun n => (S n).indicator (fun t => ENNReal.ofReal (f t)) with hgdef
  have hmono : Monotone g := by
    intro m n hmn t
    by_cases hm : t ∈ S m
    · have hn : t ∈ S n := by
        refine ⟨hm.1, hm.2.trans (ηX_mono N ?_)⟩
        have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
        linarith
      simp only [hgdef, indicator_of_mem hm, indicator_of_mem hn, le_refl]
    · simp only [hgdef, indicator_of_notMem hm, zero_le]
  have hsup : ∀ t ∈ Ioi (-Z), (⨆ n, g n t) = ENNReal.ofReal (f t) := by
    intro t ht
    apply le_antisymm
    · refine iSup_le fun n => ?_
      by_cases hn : t ∈ S n
      · simp only [hgdef, indicator_of_mem hn, le_refl]
      · simp only [hgdef, indicator_of_notMem hn, zero_le]
    · obtain ⟨n, hn⟩ := exists_nat_ge (N.xx t)
      have htS : t ∈ S n := by
        refine ⟨ht, (xx_le_iff N).mp (by linarith)⟩
      calc ENNReal.ofReal (f t) = g n t := by simp only [hgdef, indicator_of_mem htS]
        _ ≤ ⨆ k, g k t := le_iSup (fun k => g k t) n
  have hbound_n : ∀ n : ℕ, ∫⁻ t in Ioi (-Z), g n t ≤
      ENNReal.ofReal (7776 * N.Ctr * ell0 N.h η) := by
    intro n
    set X : ℝ := (n : ℝ) + 2 with hXd
    have hX : 2 ≤ X := by rw [hXd]; linarith [Nat.cast_nonneg (α := ℝ) n]
    set w := wgreen N Z η X hX hty
    set h : ℝ → ℝ := fun t => N.W₀ t * Real.exp (2 * phi N η X t) * ‖N.green Z t η‖ ^ 2 with hhdef
    have hh_nonneg : ∀ t, 0 ≤ h t := fun t => by
      have hW0 : 0 ≤ N.W₀ t := (sq_nonneg N.κ).trans (N.κsq_le_W₀ t)
      positivity
    have hh_int : IntegrableOn h (Ioi (-Z)) := by
      have hsq : Integrable (fun t => ‖(fn w : ℝ → ℂ) t‖ ^ 2) (N.robin Z).μ₂ :=
        (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
      have hμ1 : Integrable (fun t => (N.robin Z).W₀ t * ‖(fn w : ℝ → ℂ) t‖ ^ 2) (N.robin Z).μ₁ := by
        simpa only [smul_eq_mul] using (integrable_μ₂_iff _).mp hsq
      refine hμ1.congr ?_
      filter_upwards [fn_ae_rep (wgreen_mem (Z := Z) hX hty), ae_gt_L (S := N.robin Z)] with t h1 h2
      have h2' : -Z < t := h2
      have h1' : (fn w : ℝ → ℂ) t = rep (wgreen N Z η X hX hty) t := h1
      rw [h1', rep_wgreen hX hty h2'.le, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), Complex.norm_conj, mul_pow, ← Real.exp_nat_mul]
      show N.W₀ t * (Real.exp (↑(2 : ℕ) * phi N η X t) * ‖N.green Z t η‖ ^ 2) = h t
      push_cast; simp only [hhdef]; ring
    have he2 : Real.exp 2 ≤ 9 := by
      have := Real.exp_one_lt_d9
      have := Real.exp_pos 1
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith
    have hpt : ∀ t ∈ Ioi (-Z), g n t ≤ ENNReal.ofReal (9 * h t) := by
      intro t ht
      by_cases htS : t ∈ S n
      · simp only [hgdef]
        rw [indicator_of_mem htS]
        apply ENNReal.ofReal_le_ofReal
        have hgauge := adjoint_gauge_le_phi_add_one hc haP haZ hX hη hηZ htS.1.le htS.2
        have hexp : Real.exp (2 * N.b₀ * (N.xx t ^ 2 - N.xx η ^ 2)) ≤
            9 * Real.exp (2 * phi N η X t) := by
          calc Real.exp (2 * N.b₀ * (N.xx t ^ 2 - N.xx η ^ 2))
              ≤ Real.exp (2 * phi N η X t + 2) := Real.exp_le_exp.mpr (by linarith)
            _ = Real.exp 2 * Real.exp (2 * phi N η X t) := by rw [Real.exp_add]; ring
            _ ≤ 9 * Real.exp (2 * phi N η X t) :=
                mul_le_mul_of_nonneg_right he2 (Real.exp_pos _).le
        have hW0 : 0 ≤ N.W₀ t := (sq_nonneg N.κ).trans (N.κsq_le_W₀ t)
        rw [hfeq t ht]
        simp only [hf'def, hhdef]
        calc N.W₀ t * ‖N.green Z t η‖ ^ 2 * Real.exp (2 * N.b₀ * (N.xx t ^ 2 - N.xx η ^ 2))
            ≤ N.W₀ t * ‖N.green Z t η‖ ^ 2 * (9 * Real.exp (2 * phi N η X t)) :=
              mul_le_mul_of_nonneg_left hexp (by positivity)
          _ = 9 * (N.W₀ t * Real.exp (2 * phi N η X t) * ‖N.green Z t η‖ ^ 2) := by ring
      · simp only [hgdef, indicator_of_notMem htS, zero_le]
    have hE := low_weighted_energy hc hX hη hηZ
    have h9int : IntegrableOn (fun t => 9 * h t) (Ioi (-Z)) := hh_int.const_mul 9
    calc ∫⁻ t in Ioi (-Z), g n t
        ≤ ∫⁻ t in Ioi (-Z), ENNReal.ofReal (9 * h t) :=
          lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hpt))
      _ = ENNReal.ofReal (∫ t in Ioi (-Z), 9 * h t) :=
          (ofReal_integral_eq_lintegral_ofReal h9int (ae_of_all _ fun t => by
            have := hh_nonneg t; positivity)).symm
      _ = ENNReal.ofReal (9 * ‖fn w‖ ^ 2) := by
          rw [integral_const_mul, norm_sq_fn_wgreen_eq hX hty]
      _ ≤ ENNReal.ofReal (7776 * N.Ctr * ell0 N.h η) := by
          apply ENNReal.ofReal_le_ofReal
          have hdw := sq_nonneg ‖dw w‖
          linarith
  have hgn_meas : ∀ n, AEMeasurable (g n) (volume.restrict (Ioi (-Z))) := fun n =>
    (ENNReal.continuous_ofReal.measurable.comp_aemeasurable hf_meas.aemeasurable).indicator
      measurableSet_Ioc
  have hlint : ∫⁻ t in Ioi (-Z), ENNReal.ofReal (f t) ≤
      ENNReal.ofReal (7776 * N.Ctr * ell0 N.h η) := by
    have heq : (fun t => ENNReal.ofReal (f t)) =ᵐ[volume.restrict (Ioi (-Z))] fun t => ⨆ n, g n t :=
      (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht => (hsup t ht).symm)
    rw [lintegral_congr_ae heq, lintegral_iSup' hgn_meas (ae_of_all _ fun _ _ _ hmn => hmono hmn _)]
    exact iSup_le hbound_n
  have hfin : HasFiniteIntegral f (volume.restrict (Ioi (-Z))) := by
    rw [HasFiniteIntegral]
    have hnorm : (fun t => ‖f t‖ₑ) = fun t => ENNReal.ofReal (f t) := by
      funext t
      rw [Real.eNorm_eq_ofReal (hf_nonneg t)]
    rw [hnorm]
    exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top
  have hint : IntegrableOn f (Ioi (-Z)) := ⟨hf_meas, hfin⟩
  refine ⟨hint, ?_⟩
  have hBnonneg : 0 ≤ 7776 * N.Ctr * ell0 N.h η := by
    have := N.Ctr_pos; have := one_le_ell0 N.h η; positivity
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf_nonneg) hf_meas]
  calc (∫⁻ t in Ioi (-Z), ENNReal.ofReal (f t)).toReal
      ≤ (ENNReal.ofReal (7776 * N.Ctr * ell0 N.h η)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint
    _ = 7776 * N.Ctr * ell0 N.h η := ENNReal.toReal_ofReal hBnonneg

/-- **Q1.4 (stretch): weighted row energy with the adjoint gauge**:
for `η ∈ [-Z, Z]`,
`∫_{t ≥ -Z} W₀(t) |G_z(η, t)|² e^{2 b₀ (x(t)² - x(η)²)} dt ≤ 15552 C_tr Z`. -/
theorem low_weighted_row_adjoint {N : LowNative} {Z : ℝ} (hc : N.Cut Z)
    (haP : 4 * N.a ≤ γ N * N.P) (haZ : 2 * N.a * Z ≤ N.P) {η : ℝ} (hη : -Z ≤ η) (hηZ : η ≤ Z) :
    IntegrableOn (fun t => N.W₀ t * ‖N.green Z η t‖ ^ 2 *
        Real.exp (2 * N.b₀ * (N.xx t ^ 2 - N.xx η ^ 2))) (Ioi (-Z)) ∧
      ∫ t in Ioi (-Z), N.W₀ t * ‖N.green Z η t‖ ^ 2 *
          Real.exp (2 * N.b₀ * (N.xx t ^ 2 - N.xx η ^ 2)) ≤
        15552 * N.Ctr * Z := by
  obtain ⟨hint, hbd⟩ := low_weighted_row_adjoint_ell hc haP haZ hη hηZ
  refine ⟨hint, hbd.trans ?_⟩
  have hle := hc.ell_le hη
  have hC := N.Ctr_pos
  nlinarith

/-- **Q1.4 in `frak` form**: for `η ∈ [-Z, Z]`,
`∫_{t ≥ -Z} W₀(t) |𝔑_z(t, η)|² dt ≤ 15552 C_tr Z`. -/
theorem low_weighted_row_frak {N : LowNative} {Z : ℝ} (hc : N.Cut Z)
    (haP : 4 * N.a ≤ γ N * N.P) (haZ : 2 * N.a * Z ≤ N.P) {η : ℝ} (hη : -Z ≤ η) (hηZ : η ≤ Z) :
    IntegrableOn (fun t => N.W₀ t * ‖N.frak Z t η‖ ^ 2) (Ioi (-Z)) ∧
      ∫ t in Ioi (-Z), N.W₀ t * ‖N.frak Z t η‖ ^ 2 ≤ 15552 * N.Ctr * Z := by
  obtain ⟨hint, hbd⟩ := low_weighted_row_adjoint hc haP haZ hη hηZ
  have heq : EqOn (fun t => N.W₀ t * ‖N.green Z η t‖ ^ 2 *
        Real.exp (2 * N.b₀ * (N.xx t ^ 2 - N.xx η ^ 2)))
      (fun t => N.W₀ t * ‖N.frak Z t η‖ ^ 2) (Ioi (-Z)) := by
    intro t ht
    dsimp only
    rw [N.low_green_symm Z hη (le_of_lt ht), LowNative.norm_frak, mul_pow, ← Real.exp_nat_mul]
    rw [show (↑(2 : ℕ) : ℝ) * (N.b₀ * (N.xx t ^ 2 - N.xx η ^ 2)) =
        2 * N.b₀ * (N.xx t ^ 2 - N.xx η ^ 2) by push_cast; ring]
    ring
  refine ⟨hint.congr_fun heq measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi heq]
  exact hbd

end ThermoBlowup.LowAgmon
