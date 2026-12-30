/-
Copyright (c) 2026. All rights reserved.

# Kummer bounds for the free frame kernel (`burnlowv4:framekernel`, `burnlowv4:frame`, `weakdriftv4:density`)

Let `m(y) = e^{-ay²/2}` and `b = z/(2a)`. Solutions of the physical thermal equation
`u'' - ayu' = 2ab u` correspond via `u = e^{ay²/2}g` to solutions of `g'' + ayg' = (2ab - a)g`.

* The even physical solution `evenH a b y = e^{ay²/2} serSol 1 a 0 (2ab - a) y` equals
  `M(b, 1/2, ay²/2)` (`evenH_eq_kumM`), with `evenH a b 0 = 1`, `evenH1 a b 0 = 0`, and
  `evenH a b y * m(y) = serSol 1 a 0 (2ab - a) y`.
* The global recessive physical solution `recY a b y = e^{ay²/2} recG a b y` is constructed
  explicitly in the `(serSol 1 a 0, serSol 1 a 1)` basis with the canonical normalization
  `recY a b 1 = exp(-b * log(a/2))` (`= (a/2)^{-b}` for `a > 0`) and logarithmic derivative
  `recUlow 1 a 1 (2ab - a) + a` at `y = 1`.

Main results:
* **M1** (`m1_logDeriv_asymp`): nonvanishing and log-derivative asymptotics for `H * m` and
  `Y∞` on `[1/2, ∞)` uniformly on `|b| = ρ/2` (`0 < ρ ≤ 1/32`).
* **M2** (`wronskian_const`, `m2_wronskian_bounds`): constancy of `W = m(H Y∞' - H' Y∞)` on `ℝ`
  and `c√a ≤ |W| ≤ C√a` uniformly on `|b| = ρ/2`.
* **M3** (`m3_frameKernel_bounds`): the three-region bound `burnlowv4:framekernel` for the free
  frame kernel `𝓕_z(x, y) = ((1 - ν)z - μ) Γ(x, y) - (1 - ν)a ∂_y[y Γ(x, y)]`.
* **M4** (`m4_kummer_comparison`, `m4_kummer_comparison_diffusivity`, `weakdrift_kummer_majorant`):
  the compact-parameter Kummer comparison `sup_{[0, x_c]} |H(y)/H(x_c)| ≤ C a^3` (also with
  Gaussian decay factor and for general diffusivity `d > 0`) and the `weakdriftv4:majorant` bound.
-/
import ThermoBlowup.KummerSmall

open Real Set Filter Topology Metric
open scoped Nat

namespace ThermoBlowup.KummerFrame

/-! ### Section 1: Core definitions, ODEs, and derivatives -/

/-- The Gaussian weight `m(y) = e^{-ay²/2}`. -/
noncomputable def gaussWeight (a y : ℝ) : ℝ := Real.exp (-(a * y ^ 2 / 2))

lemma gaussWeight_pos (a y : ℝ) : 0 < gaussWeight a y := Real.exp_pos _

lemma gaussWeight_ne_zero (a y : ℝ) : (gaussWeight a y : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (gaussWeight_pos a y).ne'

lemma gaussWeight_mul_exp (a y : ℝ) :
    Real.exp (a * y ^ 2 / 2) * gaussWeight a y = 1 := by
  unfold gaussWeight
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

lemma gaussWeight_mul_exp_complex (a y : ℝ) :
    (Real.exp (a * y ^ 2 / 2) : ℂ) * (gaussWeight a y : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, gaussWeight_mul_exp, Complex.ofReal_one]

lemma hasDerivAt_gaussExp1 (a y : ℝ) :
    HasDerivAt (fun t : ℝ => (Real.exp (a * t ^ 2 / 2) : ℂ))
      ((Real.exp (a * y ^ 2 / 2) * (a * y) : ℝ) : ℂ) y := by
  have h1 : HasDerivAt (fun t : ℝ => a * t ^ 2 / 2) (a * y) y := by
    have := ((hasDerivAt_pow 2 y).const_mul a).div_const 2
    refine this.congr_deriv ?_
    ring
  exact h1.exp.ofReal_comp

lemma hasDerivAt_gaussWeight (a y : ℝ) :
    HasDerivAt (fun t : ℝ => (gaussWeight a t : ℂ))
      ((-(a * y) * gaussWeight a y : ℝ) : ℂ) y := by
  have h1 : HasDerivAt (fun t : ℝ => -(a * t ^ 2 / 2)) (-(a * y)) y := by
    have := (((hasDerivAt_pow 2 y).const_mul a).div_const 2).neg
    refine this.congr_deriv ?_
    ring
  have h2 := h1.exp.ofReal_comp
  refine h2.congr_deriv ?_
  unfold gaussWeight
  push_cast
  ring

/-- The even physical solution `H(y) = e^{ay²/2} serSol 1 a 0 (2ab - a) y = M(b, 1/2, ay²/2)`. -/
noncomputable def evenH (a : ℝ) (b : ℂ) (y : ℝ) : ℂ :=
  (Real.exp (a * y ^ 2 / 2) : ℂ) * serSol 1 a 0 (2 * (a : ℂ) * b - a) y

/-- First derivative of `evenH`. -/
noncomputable def evenH1 (a : ℝ) (b : ℂ) (y : ℝ) : ℂ :=
  (Real.exp (a * y ^ 2 / 2) : ℂ) *
    (serSol1 1 a 0 (2 * (a : ℂ) * b - a) y +
      ((a * y : ℝ) : ℂ) * serSol 1 a 0 (2 * (a : ℂ) * b - a) y)

/-- Second derivative of `evenH`. -/
noncomputable def evenH2 (a : ℝ) (b : ℂ) (y : ℝ) : ℂ :=
  ((a * y : ℝ) : ℂ) * evenH1 a b y + 2 * (a : ℂ) * b * evenH a b y

lemma evenH_mul_gaussWeight (a : ℝ) (b : ℂ) (y : ℝ) :
    evenH a b y * (gaussWeight a y : ℂ) = serSol 1 a 0 (2 * (a : ℂ) * b - a) y := by
  unfold evenH
  rw [mul_right_comm, gaussWeight_mul_exp_complex, one_mul]

lemma evenH_eq_kumM (a : ℝ) (b : ℂ) (y : ℝ) :
    evenH a b y = kumM b (a * y ^ 2 / 2) := by
  have h1 := (serSol_kummer_transform one_pos a b y).1
  have h2 := serSol_kummer one_pos a b y
  simp only [mul_one] at h1 h2
  rw [h2] at h1
  unfold evenH
  rw [h1]
  have he : (Real.exp (a * y ^ 2 / 2) : ℂ) * Complex.exp ((-(a * y ^ 2 / 2) : ℝ)) = 1 := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    simp
  rw [← mul_assoc, he, one_mul]

lemma evenH_zero (a : ℝ) (b : ℂ) : evenH a b 0 = 1 := by
  simp [evenH, serSol_even_zero]

lemma evenH1_zero (a : ℝ) (b : ℂ) : evenH1 a b 0 = 0 := by
  simp [evenH1, serSol1_even_zero]

lemma evenH_hasDerivAt (a : ℝ) (b : ℂ) (y : ℝ) :
    HasDerivAt (evenH a b) (evenH1 a b y) y := by
  have h := (hasDerivAt_gaussExp1 a y).mul
    (serSol_hasDerivAt one_pos a (p := 0) (by norm_num) (2 * (a : ℂ) * b - a) y)
  refine h.congr_deriv ?_
  unfold evenH1
  push_cast
  ring

lemma evenH1_hasDerivAt (a : ℝ) (b : ℂ) (y : ℝ) :
    HasDerivAt (evenH1 a b) (evenH2 a b y) y := by
  have hlin : HasDerivAt (fun t : ℝ => ((a * t : ℝ) : ℂ)) (a : ℂ) y := by
    have : HasDerivAt (fun t : ℝ => a * t) a y := by
      simpa using (hasDerivAt_id y).const_mul a
    exact this.ofReal_comp
  have hM := serSol_hasDerivAt one_pos a (p := 0) (by norm_num) (2 * (a : ℂ) * b - a) y
  have hM1 := serSol1_hasDerivAt one_pos a (p := 0) (by norm_num) (2 * (a : ℂ) * b - a) y
  have h := (hasDerivAt_gaussExp1 a y).mul (hM1.add (hlin.mul hM))
  refine h.congr_deriv ?_
  have hode := serSol_ode one_pos a (p := 0) (by norm_num) (2 * (a : ℂ) * b - a) y
  simp only [Complex.ofReal_one, one_mul] at hode
  have hM2 : serSol2 1 a 0 (2 * (a : ℂ) * b - a) y =
      (2 * (a : ℂ) * b - a) * serSol 1 a 0 (2 * (a : ℂ) * b - a) y -
        ((a * y : ℝ) : ℂ) * serSol1 1 a 0 (2 * (a : ℂ) * b - a) y := by
    linear_combination hode
  unfold evenH2 evenH1 evenH
  simp only [Pi.mul_apply, Pi.add_apply]
  rw [hM2]
  push_cast
  ring

lemma evenH_ode (a : ℝ) (b : ℂ) (y : ℝ) :
    evenH2 a b y - ((a * y : ℝ) : ℂ) * evenH1 a b y = 2 * (a : ℂ) * b * evenH a b y := by
  unfold evenH2; ring

lemma evenHm_hasDerivAt (a : ℝ) (b : ℂ) (y : ℝ) :
    HasDerivAt (fun t => evenH a b t * (gaussWeight a t : ℂ))
      (serSol1 1 a 0 (2 * (a : ℂ) * b - a) y) y := by
  have hfun : (fun t => evenH a b t * (gaussWeight a t : ℂ)) =
      serSol 1 a 0 (2 * (a : ℂ) * b - a) := funext (evenH_mul_gaussWeight a b)
  rw [hfun]
  exact serSol_hasDerivAt one_pos a (p := 0) (by norm_num) _ y

lemma evenH_ne_zero_iff (a : ℝ) (b : ℂ) (y : ℝ) :
    evenH a b y ≠ 0 ↔ serSol 1 a 0 (2 * (a : ℂ) * b - a) y ≠ 0 := by
  unfold evenH
  exact mul_ne_zero_iff_left (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')

/-- Normalization constant `exp(-b * log(a/2))` (`= (a/2)^{-b}` for `a > 0`) for `recY` at `y = 1`. -/
noncomputable def recNorm (a : ℝ) (b : ℂ) : ℂ :=
  Complex.exp (-b * (Real.log (a / 2) : ℂ))

lemma recNorm_ne_zero (a : ℝ) (b : ℂ) : recNorm a b ≠ 0 := Complex.exp_ne_zero _

lemma recNorm_norm {a : ℝ} (ha : 0 < a) (b : ℂ) :
    ‖recNorm a b‖ = (a / 2) ^ (-b.re) := by
  unfold recNorm
  rw [Complex.norm_exp, Real.rpow_def_of_pos (by positivity : 0 < a / 2)]
  congr 1
  simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero]
  ring

/-- Global Gaussian-conjugated recessive solution of `g'' + ayg' = (2ab - a)g`, defined in the
series basis with `recG a b 1 = recNorm a b * exp(-a/2)` and `recG1 a b 1 = recUlow 1 a 1 (2ab - a) * recG a b 1`. -/
noncomputable def recG (a : ℝ) (b : ℂ) (y : ℝ) : ℂ :=
  let lam : ℂ := 2 * (a : ℂ) * b - a
  let U1 : ℂ := recUlow 1 a 1 lam
  recNorm a b *
    ((serSol1 1 a 1 lam 1 - U1 * serSol 1 a 1 lam 1) * serSol 1 a 0 lam y +
      (U1 * serSol 1 a 0 lam 1 - serSol1 1 a 0 lam 1) * serSol 1 a 1 lam y)

/-- First derivative of `recG`. -/
noncomputable def recG1 (a : ℝ) (b : ℂ) (y : ℝ) : ℂ :=
  let lam : ℂ := 2 * (a : ℂ) * b - a
  let U1 : ℂ := recUlow 1 a 1 lam
  recNorm a b *
    ((serSol1 1 a 1 lam 1 - U1 * serSol 1 a 1 lam 1) * serSol1 1 a 0 lam y +
      (U1 * serSol 1 a 0 lam 1 - serSol1 1 a 0 lam 1) * serSol1 1 a 1 lam y)

/-- Second derivative of `recG`. -/
noncomputable def recG2 (a : ℝ) (b : ℂ) (y : ℝ) : ℂ :=
  let lam : ℂ := 2 * (a : ℂ) * b - a
  let U1 : ℂ := recUlow 1 a 1 lam
  recNorm a b *
    ((serSol1 1 a 1 lam 1 - U1 * serSol 1 a 1 lam 1) * serSol2 1 a 0 lam y +
      (U1 * serSol 1 a 0 lam 1 - serSol1 1 a 0 lam 1) * serSol2 1 a 1 lam y)

lemma recG_hasDerivAt (a : ℝ) (b : ℂ) (y : ℝ) : HasDerivAt (recG a b) (recG1 a b y) y := by
  unfold recG recG1
  exact (((serSol_hasDerivAt one_pos a (p := 0) (by norm_num) _ y).const_mul _).add
    ((serSol_hasDerivAt one_pos a (p := 1) (by norm_num) _ y).const_mul _)).const_mul _

lemma recG1_hasDerivAt (a : ℝ) (b : ℂ) (y : ℝ) : HasDerivAt (recG1 a b) (recG2 a b y) y := by
  unfold recG1 recG2
  exact (((serSol1_hasDerivAt one_pos a (p := 0) (by norm_num) _ y).const_mul _).add
    ((serSol1_hasDerivAt one_pos a (p := 1) (by norm_num) _ y).const_mul _)).const_mul _

lemma recG_ode (a : ℝ) (b : ℂ) (y : ℝ) :
    recG2 a b y + ((a * y : ℝ) : ℂ) * recG1 a b y = (2 * (a : ℂ) * b - a) * recG a b y := by
  have e0 := serSol_ode one_pos a (p := 0) (by norm_num) (2 * (a : ℂ) * b - a) y
  have e1 := serSol_ode one_pos a (p := 1) (by norm_num) (2 * (a : ℂ) * b - a) y
  simp only [Complex.ofReal_one, one_mul] at e0 e1
  unfold recG recG1 recG2
  dsimp only
  linear_combination
    recNorm a b * (serSol1 1 a 1 (2 * (a : ℂ) * b - a) 1 -
      recUlow 1 a 1 (2 * (a : ℂ) * b - a) * serSol 1 a 1 (2 * (a : ℂ) * b - a) 1) * e0 +
    recNorm a b * (recUlow 1 a 1 (2 * (a : ℂ) * b - a) * serSol 1 a 0 (2 * (a : ℂ) * b - a) 1 -
      serSol1 1 a 0 (2 * (a : ℂ) * b - a) 1) * e1

lemma recG_at_one (a : ℝ) (b : ℂ) :
    recG a b 1 = recNorm a b * (gaussWeight a 1 : ℂ) := by
  have hw := serSol_wronskian one_pos a (2 * (a : ℂ) * b - a) (by norm_num : (0 : ℝ) ≤ 1)
  simp only [one_pow, mul_one] at hw
  have h1 : serSol 1 a 0 (2 * (a : ℂ) * b - a) 1 * serSol1 1 a 1 (2 * (a : ℂ) * b - a) 1 -
      serSol1 1 a 0 (2 * (a : ℂ) * b - a) 1 * serSol 1 a 1 (2 * (a : ℂ) * b - a) 1 =
      (gaussWeight a 1 : ℂ) := by
    have he : Complex.exp ((a / 2 : ℝ) : ℂ) * (gaussWeight a 1 : ℂ) = 1 := by
      unfold gaussWeight
      rw [← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Real.exp_add]
      have : a / 2 + -(a * 1 ^ 2 / 2) = 0 := by ring
      rw [this, Real.exp_zero, Complex.ofReal_one]
    calc _ = (serSol 1 a 0 (2 * (a : ℂ) * b - a) 1 * serSol1 1 a 1 (2 * (a : ℂ) * b - a) 1 -
            serSol1 1 a 0 (2 * (a : ℂ) * b - a) 1 * serSol 1 a 1 (2 * (a : ℂ) * b - a) 1) *
            (Complex.exp ((a / 2 : ℝ) : ℂ) * (gaussWeight a 1 : ℂ)) := by rw [he, mul_one]
      _ = ((serSol 1 a 0 (2 * (a : ℂ) * b - a) 1 * serSol1 1 a 1 (2 * (a : ℂ) * b - a) 1 -
            serSol1 1 a 0 (2 * (a : ℂ) * b - a) 1 * serSol 1 a 1 (2 * (a : ℂ) * b - a) 1) *
            Complex.exp ((a / 2 : ℝ) : ℂ)) * (gaussWeight a 1 : ℂ) := by ring
      _ = (gaussWeight a 1 : ℂ) := by rw [hw, one_mul]
  unfold recG
  dsimp only
  rw [← h1]
  ring

lemma recG1_at_one (a : ℝ) (b : ℂ) :
    recG1 a b 1 = recUlow 1 a 1 (2 * (a : ℂ) * b - a) * recG a b 1 := by
  unfold recG recG1
  dsimp only
  ring

/-- The global recessive physical solution `Y∞(y) = e^{ay²/2} recG a b y` of `u'' - ayu' = 2ab u`,
normalized by `recY a b 1 = exp(-b * log(a/2))` (`= (a/2)^{-b}` for `a > 0`). -/
noncomputable def recY (a : ℝ) (b : ℂ) (y : ℝ) : ℂ :=
  (Real.exp (a * y ^ 2 / 2) : ℂ) * recG a b y

/-- First derivative of `recY`. -/
noncomputable def recY1 (a : ℝ) (b : ℂ) (y : ℝ) : ℂ :=
  (Real.exp (a * y ^ 2 / 2) : ℂ) * (recG1 a b y + ((a * y : ℝ) : ℂ) * recG a b y)

/-- Second derivative of `recY`. -/
noncomputable def recY2 (a : ℝ) (b : ℂ) (y : ℝ) : ℂ :=
  ((a * y : ℝ) : ℂ) * recY1 a b y + 2 * (a : ℂ) * b * recY a b y

lemma recY_mul_gaussWeight (a : ℝ) (b : ℂ) (y : ℝ) :
    recY a b y * (gaussWeight a y : ℂ) = recG a b y := by
  unfold recY
  rw [mul_right_comm, gaussWeight_mul_exp_complex, one_mul]

lemma recY_at_one (a : ℝ) (b : ℂ) : recY a b 1 = recNorm a b := by
  unfold recY
  rw [recG_at_one, mul_left_comm, gaussWeight_mul_exp_complex, mul_one]

lemma recY_hasDerivAt (a : ℝ) (b : ℂ) (y : ℝ) : HasDerivAt (recY a b) (recY1 a b y) y := by
  have h := (hasDerivAt_gaussExp1 a y).mul (recG_hasDerivAt a b y)
  refine h.congr_deriv ?_
  unfold recY1
  push_cast
  ring

lemma recY1_hasDerivAt (a : ℝ) (b : ℂ) (y : ℝ) : HasDerivAt (recY1 a b) (recY2 a b y) y := by
  have hlin : HasDerivAt (fun t : ℝ => ((a * t : ℝ) : ℂ)) (a : ℂ) y := by
    have : HasDerivAt (fun t : ℝ => a * t) a y := by
      simpa using (hasDerivAt_id y).const_mul a
    exact this.ofReal_comp
  have h := (hasDerivAt_gaussExp1 a y).mul
    ((recG1_hasDerivAt a b y).add (hlin.mul (recG_hasDerivAt a b y)))
  refine h.congr_deriv ?_
  have hode := recG_ode a b y
  have hg2 : recG2 a b y =
      (2 * (a : ℂ) * b - a) * recG a b y - ((a * y : ℝ) : ℂ) * recG1 a b y := by
    linear_combination hode
  unfold recY2 recY1 recY
  simp only [Pi.mul_apply, Pi.add_apply]
  rw [hg2]
  push_cast
  ring

lemma recY_ode (a : ℝ) (b : ℂ) (y : ℝ) :
    recY2 a b y - ((a * y : ℝ) : ℂ) * recY1 a b y = 2 * (a : ℂ) * b * recY a b y := by
  unfold recY2; ring

lemma recY_ne_zero_iff (a : ℝ) (b : ℂ) (y : ℝ) : recY a b y ≠ 0 ↔ recG a b y ≠ 0 := by
  unfold recY
  exact mul_ne_zero_iff_left (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')

lemma recY1_div_recY (a : ℝ) (b : ℂ) {y : ℝ} (h : recG a b y ≠ 0) :
    recY1 a b y / recY a b y = recG1 a b y / recG a b y + ((a * y : ℝ) : ℂ) := by
  unfold recY recY1
  have he : (Real.exp (a * y ^ 2 / 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  field_simp

/-- Identification of `recG` with any recessive solution on `[1/2, ∞)`: they are proportional,
hence `recY` is nonzero and has the exact recessive logarithmic derivative on `[1/2, ∞)`. -/
lemma recY_logDeriv_asymp {a B : ℝ} {b : ℂ} (hB : ‖b‖ ≤ B) (ha8 : 800 ≤ a)
    (haB : 128 * (2 * B + 1) ≤ a) :
    ∀ y, 1 / 2 ≤ y → recY a b y ≠ 0 ∧
      ‖recY1 a b y / recY a b y + 2 * b / (y : ℂ)‖ ≤
        (528 + 4 * (2 * B + 1) ^ 2 + 40 * (2 * B + 1)) / (a * y ^ 3) := by
  have ha0 : 0 < a := by linarith
  have hB0 : 0 ≤ B := (norm_nonneg b).trans hB
  obtain ⟨⟨gm, gm1, gm2, hm, hm1, hode, hnz, hlim, hbd⟩, hexp⟩ := lowv4_Uexp hB ha8 haB
  have hlam : 32 * 1 * ‖2 * (a : ℂ) * b - a‖ ≤ (a * 1) ^ 2 := by
    have h1 : ‖2 * (a : ℂ) * b - a‖ ≤ a * (2 * B + 1) := by
      calc ‖2 * (a : ℂ) * b - a‖ ≤ ‖2 * (a : ℂ) * b‖ + ‖(a : ℂ)‖ := norm_sub_le _ _
        _ = 2 * a * ‖b‖ + a := by
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
            norm_num
        _ ≤ a * (2 * B + 1) := by nlinarith
    have h2 : 32 * (2 * B + 1) ≤ a := by linarith
    nlinarith
  have hU1 : recUlow 1 a 1 (2 * (a : ℂ) * b - a) = gm1 1 / gm 1 :=
    recUlow_eq (d := 1) (X₁ := 1) ha0 one_pos one_pos (by linarith) hlam hm hm1
      (fun x hx => by rw [Complex.ofReal_one, one_mul]; exact hode x (by linarith))
      (fun x _ => hnz x) (fun x hx => hbd x (by linarith))
  -- Wronskian of `recG` and `gm` vanishes at `1`, hence on `[1/2, ∞)`
  have hW1 : recG a b 1 * gm1 1 - recG1 a b 1 * gm 1 = 0 := by
    rw [recG1_at_one, hU1]
    have hg1 := hnz 1
    field_simp
    ring
  have hWzero : ∀ t, 1 / 2 ≤ t → recG a b t * gm1 t - recG1 a b t * gm t = 0 := by
    intro t ht
    have hlo : 1 / 2 ≤ min t 1 := le_min ht (by norm_num)
    have hle : min t 1 ≤ max t 1 := le_trans (min_le_left _ _) (le_max_left _ _)
    have hab := abel_identity (d := 1) (a := a) (c := 2 * (a : ℂ) * b - a)
      (g := recG a b) (g1 := recG1 a b) (g2 := recG2 a b)
      (h := gm) (h1 := gm1) (h2 := gm2) one_pos hle
      (fun s _ => recG_hasDerivAt a b s) (fun s _ => recG1_hasDerivAt a b s)
      (fun s _ => hm s) (fun s _ => hm1 s)
      (fun s _ => by rw [Complex.ofReal_one, one_mul]; exact recG_ode a b s)
      (fun s hs => by rw [Complex.ofReal_one, one_mul]; exact hode s (hlo.trans hs.1))
    have ht_mem : t ∈ Icc (min t 1) (max t 1) := ⟨min_le_left _ _, le_max_left _ _⟩
    have h1_mem : (1 : ℝ) ∈ Icc (min t 1) (max t 1) := ⟨min_le_right _ _, le_max_right _ _⟩
    have h1 := hab t ht_mem
    have h2 := hab 1 h1_mem
    rw [hW1, zero_mul] at h2
    have h3 : (recG a b t * gm1 t - recG1 a b t * gm t) *
        Complex.exp ((a * t ^ 2 / (2 * 1) : ℝ)) = 0 := by rw [h1, ← h2]
    exact (mul_eq_zero.mp h3).resolve_right (Complex.exp_ne_zero _)
  -- Therefore `recG / gm` is constant on `[1/2, ∞)`
  have hprop : ∀ y, 1 / 2 ≤ y → recG a b y = (recG a b 1 / gm 1) * gm y := by
    intro y hy
    have hlo : 1 / 2 ≤ min y 1 := le_min hy (by norm_num)
    have hle : min y 1 ≤ max y 1 := le_trans (min_le_left _ _) (le_max_left _ _)
    have hcont : ContinuousOn (fun s => recG a b s / gm s) (Icc (min y 1) (max y 1)) :=
      fun s _ => ((recG_hasDerivAt a b s).continuousAt.div (hm s).continuousAt
        (hnz s)).continuousWithinAt
    have hder : ∀ s ∈ Ico (min y 1) (max y 1),
        HasDerivWithinAt (fun s => recG a b s / gm s) 0 (Ici s) s := by
      intro s hs
      have k := (recG_hasDerivAt a b s).div (hm s) (hnz s)
      have h0 : (recG1 a b s * gm s - recG a b s * gm1 s) / gm s ^ 2 = 0 := by
        rw [div_eq_zero_iff]; left; linear_combination -(hWzero s (hlo.trans hs.1))
      rw [h0] at k
      exact k.hasDerivWithinAt
    have hy_mem : y ∈ Icc (min y 1) (max y 1) := ⟨min_le_left _ _, le_max_left _ _⟩
    have h1_mem : (1 : ℝ) ∈ Icc (min y 1) (max y 1) := ⟨min_le_right _ _, le_max_right _ _⟩
    have hcy := constant_of_has_deriv_right_zero hcont hder y hy_mem
    have hc1 := constant_of_has_deriv_right_zero hcont hder 1 h1_mem
    have hq : recG a b y / gm y = recG a b 1 / gm 1 := hcy.trans hc1.symm
    exact (div_eq_iff (hnz y)).mp hq
  have hg1nz : recG a b 1 ≠ 0 := by
    rw [recG_at_one]
    exact mul_ne_zero (recNorm_ne_zero a b) (gaussWeight_ne_zero a 1)
  intro y hy
  have hgy : recG a b y ≠ 0 := by
    rw [hprop y hy]
    exact mul_ne_zero (div_ne_zero hg1nz (hnz 1)) (hnz y)
  refine ⟨(recY_ne_zero_iff a b y).mpr hgy, ?_⟩
  have hlog : recG1 a b y / recG a b y = gm1 y / gm y := by
    have hgm := hnz y
    have hW := hWzero y hy
    field_simp
    linear_combination -hW
  rw [recY1_div_recY a b hgy, hlog]
  exact hexp gm gm1 gm2 hm hm1 hode (fun x _ => hnz x) hbd hlim y hy

/-! ### Section 2: Log-derivative error to two-sided magnitude ratio -/

/-- If `f` is nonzero on `[x₁, x₂]` (`0 < x₁ ≤ x₂`) and `|f'/f - α/y| ≤ M/y³` there (`M ≥ 0`),
then `e^{-M/(2x₁²)} (x₂/x₁)^{Re α} ≤ |f(x₂)|/|f(x₁)| ≤ e^{M/(2x₁²)} (x₂/x₁)^{Re α}`. -/
lemma norm_ratio_of_logDeriv_inv_cube {f f' : ℝ → ℂ} {α : ℂ} {x₁ x₂ M : ℝ}
    (hx₁ : 0 < x₁) (hx : x₁ ≤ x₂) (hM : 0 ≤ M)
    (hf : ∀ y ∈ Icc x₁ x₂, HasDerivAt f (f' y) y)
    (hfnz : ∀ y ∈ Icc x₁ x₂, f y ≠ 0)
    (hbound : ∀ y ∈ Icc x₁ x₂, ‖f' y / f y - α / (y : ℂ)‖ ≤ M / y ^ 3) :
    Real.exp (-(M / (2 * x₁ ^ 2))) * (x₂ / x₁) ^ α.re ≤ ‖f x₂‖ / ‖f x₁‖ ∧
    ‖f x₂‖ / ‖f x₁‖ ≤ Real.exp (M / (2 * x₁ ^ 2)) * (x₂ / x₁) ^ α.re := by
  have hx₂ : 0 < x₂ := lt_of_lt_of_le hx₁ hx
  set F : ℝ → ℂ := fun y => f y * Complex.exp (-α * (Real.log y : ℂ)) with hFdef
  set r : ℝ → ℂ := fun y => f' y / f y - α / (y : ℂ) with hrdef
  have hFd : ∀ y ∈ Icc x₁ x₂, HasDerivAt F (r y * F y) y := by
    intro y hy
    have hy0 : 0 < y := lt_of_lt_of_le hx₁ hy.1
    have hlog : HasDerivAt (fun t : ℝ => (Real.log t : ℂ)) ((y⁻¹ : ℝ) : ℂ) y :=
      (Real.hasDerivAt_log hy0.ne').ofReal_comp
    have hexp : HasDerivAt (fun t : ℝ => Complex.exp (-α * (Real.log t : ℂ)))
        (Complex.exp (-α * (Real.log y : ℂ)) * (-α * ((y⁻¹ : ℝ) : ℂ))) y :=
      (hlog.const_mul (-α)).cexp
    have hmul := (hf y hy).mul hexp
    refine hmul.congr_deriv ?_
    have hf0 := hfnz y hy
    have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy0.ne'
    simp only [hFdef, hrdef]
    push_cast
    field_simp
    ring
  have hFnorm : ∀ y, 0 < y → ‖F y‖ = ‖f y‖ * y ^ (-α.re) := by
    intro y hy0
    rw [hFdef, norm_mul, Complex.norm_exp, Real.rpow_def_of_pos hy0]
    congr 2
    simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero]
    ring
  have hinv2 : ∀ y ∈ Icc x₁ x₂,
      HasDerivAt (fun t : ℝ => M / t ^ 2) (-(2 * M / y ^ 3)) y := by
    intro y hy
    have hy0 : 0 < y := lt_of_lt_of_le hx₁ hy.1
    have h1 := ((hasDerivAt_pow 2 y).inv (by positivity)).const_mul M
    refine (h1.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t => by
      simp [div_eq_mul_inv])
    have hy4 : y ^ 4 = y ^ 3 * y := by ring
    push_cast
    field_simp
  -- Upper bound via antitone `‖F y‖^2 * exp(M / y^2)`
  have hanti : AntitoneOn (fun y => ‖F y‖ ^ 2 * Real.exp (M / y ^ 2)) (Icc x₁ x₂) := by
    have hDer : ∀ y ∈ Icc x₁ x₂,
        HasDerivAt (fun y => ‖F y‖ ^ 2 * Real.exp (M / y ^ 2))
          ((2 * (r y).re - 2 * M / y ^ 3) * ‖F y‖ ^ 2 * Real.exp (M / y ^ 2)) y := by
      intro y hy
      have h1 := normSq_hasDerivAt_of_linear (hFd y hy)
      have h2 := (hinv2 y hy).exp
      refine (h1.mul h2).congr_deriv ?_
      ring
    apply antitoneOn_of_deriv_nonpos (convex_Icc x₁ x₂)
    · exact fun y hy => (hDer y hy).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      exact (hDer y (Ioo_subset_Icc_self hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      have hyI := Ioo_subset_Icc_self hy
      rw [(hDer y hyI).deriv]
      have hr : (r y).re ≤ M / y ^ 3 := (Complex.re_le_norm (r y)).trans (hbound y hyI)
      have h1 : 2 * (r y).re - 2 * M / y ^ 3 ≤ 0 := by rw [mul_div_assoc]; linarith
      have h2 : 0 ≤ ‖F y‖ ^ 2 * Real.exp (M / y ^ 2) := by positivity
      nlinarith
  -- Lower bound via monotone `‖F y‖^2 * exp(-(M / y^2))`
  have hmono : MonotoneOn (fun y => ‖F y‖ ^ 2 * Real.exp (-(M / y ^ 2))) (Icc x₁ x₂) := by
    have hDer : ∀ y ∈ Icc x₁ x₂,
        HasDerivAt (fun y => ‖F y‖ ^ 2 * Real.exp (-(M / y ^ 2)))
          ((2 * (r y).re + 2 * M / y ^ 3) * ‖F y‖ ^ 2 * Real.exp (-(M / y ^ 2))) y := by
      intro y hy
      have h1 := normSq_hasDerivAt_of_linear (hFd y hy)
      have h2 := (hinv2 y hy).neg.exp
      refine ((h1.mul h2).congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t => by
        simp)
      simp only [Pi.neg_apply]
      ring
    apply monotoneOn_of_deriv_nonneg (convex_Icc x₁ x₂)
    · exact fun y hy => (hDer y hy).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      exact (hDer y (Ioo_subset_Icc_self hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      have hyI := Ioo_subset_Icc_self hy
      rw [(hDer y hyI).deriv]
      have hr : -(M / y ^ 3) ≤ (r y).re := by
        have := (Complex.abs_re_le_norm (r y)).trans (hbound y hyI)
        linarith [(abs_le.mp this).1]
      have h1 : 0 ≤ 2 * (r y).re + 2 * M / y ^ 3 := by rw [mul_div_assoc]; linarith
      have h2 : 0 ≤ ‖F y‖ ^ 2 * Real.exp (-(M / y ^ 2)) := by positivity
      nlinarith
  have hU_sq : ‖F x₂‖ ^ 2 ≤ (‖F x₁‖ * Real.exp (M / (2 * x₁ ^ 2))) ^ 2 := by
    have h := hanti (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx
    have h1 : 1 ≤ Real.exp (M / x₂ ^ 2) := Real.one_le_exp (by positivity)
    have h2 : ‖F x₂‖ ^ 2 ≤ ‖F x₂‖ ^ 2 * Real.exp (M / x₂ ^ 2) :=
      le_mul_of_one_le_right (sq_nonneg _) h1
    have h3 : (‖F x₁‖ * Real.exp (M / (2 * x₁ ^ 2))) ^ 2 =
        ‖F x₁‖ ^ 2 * Real.exp (M / x₁ ^ 2) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2; push_cast; ring
    linarith
  have hL_sq : (‖F x₁‖ * Real.exp (-(M / (2 * x₁ ^ 2)))) ^ 2 ≤ ‖F x₂‖ ^ 2 := by
    have h := hmono (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx
    have h1 : Real.exp (-(M / x₂ ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have : 0 ≤ M / x₂ ^ 2 := by positivity
      linarith)
    have h2 : ‖F x₂‖ ^ 2 * Real.exp (-(M / x₂ ^ 2)) ≤ ‖F x₂‖ ^ 2 :=
      mul_le_of_le_one_right (sq_nonneg _) h1
    have h3 : (‖F x₁‖ * Real.exp (-(M / (2 * x₁ ^ 2)))) ^ 2 =
        ‖F x₁‖ ^ 2 * Real.exp (-(M / x₁ ^ 2)) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2; push_cast; ring
    linarith
  have hU : ‖F x₂‖ ≤ ‖F x₁‖ * Real.exp (M / (2 * x₁ ^ 2)) :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hU_sq
  have hL : ‖F x₁‖ * Real.exp (-(M / (2 * x₁ ^ 2))) ≤ ‖F x₂‖ :=
    (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hL_sq
  have hf1p : 0 < ‖f x₁‖ := norm_pos_iff.mpr (hfnz x₁ (left_mem_Icc.mpr hx))
  have hF1p : 0 < ‖F x₁‖ := by rw [hFnorm x₁ hx₁]; positivity
  have hFratio : ‖F x₂‖ / ‖F x₁‖ = (‖f x₂‖ / ‖f x₁‖) * (x₂ / x₁) ^ (-α.re) := by
    rw [hFnorm x₂ hx₂, hFnorm x₁ hx₁, Real.div_rpow hx₂.le hx₁.le]
    field_simp
  have hrpow : (x₂ / x₁) ^ (-α.re) * (x₂ / x₁) ^ α.re = 1 := by
    rw [← Real.rpow_add (div_pos hx₂ hx₁), neg_add_cancel, Real.rpow_zero]
  have hL' : Real.exp (-(M / (2 * x₁ ^ 2))) ≤ (‖f x₂‖ / ‖f x₁‖) * (x₂ / x₁) ^ (-α.re) := by
    rw [← hFratio, le_div_iff₀ hF1p]; linarith
  have hU' : (‖f x₂‖ / ‖f x₁‖) * (x₂ / x₁) ^ (-α.re) ≤ Real.exp (M / (2 * x₁ ^ 2)) := by
    rw [← hFratio, div_le_iff₀ hF1p]; linarith
  have hp : 0 < (x₂ / x₁) ^ α.re := Real.rpow_pos_of_pos (div_pos hx₂ hx₁) _
  constructor
  · have := mul_le_mul_of_nonneg_right hL' hp.le
    rwa [mul_assoc, hrpow, mul_one] at this
  · have := mul_le_mul_of_nonneg_right hU' hp.le
    rwa [mul_assoc, hrpow, mul_one] at this

/-! ### Section 3: Milestone M1 — log-derivative asymptotics on `[1/2, ∞)` -/

/-- **M1 (compact-set form)**: for any compact `Kb ⊆ ℂ` with `0 ∉ Kb` and `Re b > -1`,
`H` and `Y∞` are nonzero on `[1/2, ∞)` for `a ≥ a₀`, with
`|∂_y log(H(y)m(y)) - (2b - 1)/y| ≤ C/(ay³)` and `|Y∞'(y)/Y∞(y) + 2b/y| ≤ C/(ay³)`. -/
theorem m1_logDeriv_asymp_compact {Kb : Set ℂ} (hK : IsCompact Kb)
    (hK0 : ∀ b ∈ Kb, b ≠ 0) (hKre : ∀ b ∈ Kb, -1 < b.re) :
    ∃ a₀ C : ℝ, 0 < a₀ ∧ 0 < C ∧ ∀ a, a₀ ≤ a → ∀ b ∈ Kb, ∀ y, 1 / 2 ≤ y →
      evenH a b y ≠ 0 ∧ recY a b y ≠ 0 ∧
      ‖deriv (fun t => evenH a b t * (gaussWeight a t : ℂ)) y /
          (evenH a b y * (gaussWeight a y : ℂ)) - (2 * b - 1) / (y : ℂ)‖ ≤ C / (a * y ^ 3) ∧
      ‖recY1 a b y / recY a b y + 2 * b / (y : ℂ)‖ ≤ C / (a * y ^ 3) := by
  obtain ⟨B₀, hB₀⟩ := hK.exists_bound_of_continuousOn (f := fun b : ℂ => b) continuousOn_id
  set B := max B₀ 0 with hBdef
  have hB0 : 0 ≤ B := le_max_right _ _
  have hB : ∀ b ∈ Kb, ‖b‖ ≤ B := fun b hb => (hB₀ b hb).trans (le_max_left _ _)
  obtain ⟨A₁, C₁₀, hA₁, hV⟩ := lowv4_Vexp (d := 1) one_pos hK hK0 hKre
  set C₁ := max C₁₀ 0 with hC₁def
  have hC₁ : 0 ≤ C₁ := le_max_right _ _
  set CU := 528 + 4 * (2 * B + 1) ^ 2 + 40 * (2 * B + 1) with hCUdef
  set CH := 2 * (1 + B) * (1 + 2 * B) + 4 * C₁ with hCHdef
  set C := max CU CH + 1 with hCdef
  set a₀ := max (max A₁ 1) (max 800 (128 * (2 * B + 1))) with ha₀def
  have ha₀_pos : 0 < a₀ := lt_of_lt_of_le (by norm_num)
    ((le_max_left (800 : ℝ) _).trans (le_max_right _ _))
  have hC_pos : 0 < C := by
    have : 0 ≤ CU := by positivity
    have : CU ≤ max CU CH := le_max_left _ _
    linarith
  refine ⟨a₀, C, ha₀_pos, hC_pos, ?_⟩
  intro a ha b hb y hy
  have haA₁ : A₁ ≤ a := (le_max_left A₁ 1).trans ((le_max_left _ _).trans ha)
  have ha1 : (1 : ℝ) ≤ a := (le_max_right A₁ 1).trans ((le_max_left _ _).trans ha)
  have ha800 : (800 : ℝ) ≤ a := (le_max_left 800 _).trans ((le_max_right _ _).trans ha)
  have haB : 128 * (2 * B + 1) ≤ a := (le_max_right 800 _).trans ((le_max_right _ _).trans ha)
  have ha0 : 0 < a := by linarith
  have hy0 : 0 < y := by linarith
  obtain ⟨hSnz, hSexp⟩ := hV a haA₁ b hb y hy
  obtain ⟨hYnz, hYexp⟩ := recY_logDeriv_asymp (hB b hb) ha800 haB y hy
  refine ⟨(evenH_ne_zero_iff a b y).mpr hSnz, hYnz, ?_, ?_⟩
  · rw [(evenHm_hasDerivAt a b y).deriv, evenH_mul_gaussWeight]
    have hsplit : serSol1 1 a 0 (2 * (a : ℂ) * b - a) y / serSol 1 a 0 (2 * (a : ℂ) * b - a) y -
        (2 * b - 1) / (y : ℂ) =
        (serSol1 1 a 0 (2 * (a : ℂ) * b - a) y / serSol 1 a 0 (2 * (a : ℂ) * b - a) y -
          ((2 * b - 1) / (y : ℂ) -
            2 * ((1 : ℝ) : ℂ) * (1 - b) * (1 - 2 * b) / ((a : ℂ) * (y : ℂ) ^ 3))) -
        2 * ((1 : ℝ) : ℂ) * (1 - b) * (1 - 2 * b) / ((a : ℂ) * (y : ℂ) ^ 3) := by ring
    rw [hsplit]
    have hterm1 : ‖serSol1 1 a 0 (2 * (a : ℂ) * b - a) y / serSol 1 a 0 (2 * (a : ℂ) * b - a) y -
        ((2 * b - 1) / (y : ℂ) -
          2 * ((1 : ℝ) : ℂ) * (1 - b) * (1 - 2 * b) / ((a : ℂ) * (y : ℂ) ^ 3))‖ ≤
        4 * C₁ / (a * y ^ 3) := by
      have h1 : C₁₀ / (a ^ 2 * y ^ 5) ≤ C₁ / (a ^ 2 * y ^ 5) := by
        gcongr; exact le_max_left _ _
      have h2 : C₁ / (a ^ 2 * y ^ 5) ≤ 4 * C₁ / (a * y ^ 3) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h4 : 1 ≤ 4 * (a * y ^ 2) := by nlinarith
        have hfac : C₁ * (a * y ^ 3) * 1 ≤ C₁ * (a * y ^ 3) * (4 * (a * y ^ 2)) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
        linarith [show C₁ * (a * y ^ 3) * (4 * (a * y ^ 2)) =
          4 * C₁ * (a ^ 2 * y ^ 5) by ring]
      exact hSexp.trans (h1.trans h2)
    have hterm2 : ‖2 * ((1 : ℝ) : ℂ) * (1 - b) * (1 - 2 * b) / ((a : ℂ) * (y : ℂ) ^ 3)‖ ≤
        2 * (1 + B) * (1 + 2 * B) / (a * y ^ 3) := by
      simp only [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos ha0, abs_of_pos hy0, Complex.ofReal_one, mul_one]
      have h2n : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [h2n]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hb1 : ‖(1 : ℂ) - b‖ ≤ 1 + B := (norm_sub_le _ _).trans (by rw [norm_one]; linarith [hB b hb])
      have hb2 : ‖(1 : ℂ) - 2 * b‖ ≤ 1 + 2 * B := (norm_sub_le _ _).trans (by
        rw [norm_one, norm_mul]; norm_num; linarith [hB b hb])
      gcongr
    calc _ ≤ ‖serSol1 1 a 0 (2 * (a : ℂ) * b - a) y / serSol 1 a 0 (2 * (a : ℂ) * b - a) y -
            ((2 * b - 1) / (y : ℂ) -
              2 * ((1 : ℝ) : ℂ) * (1 - b) * (1 - 2 * b) / ((a : ℂ) * (y : ℂ) ^ 3))‖ +
          ‖2 * ((1 : ℝ) : ℂ) * (1 - b) * (1 - 2 * b) / ((a : ℂ) * (y : ℂ) ^ 3)‖ := norm_sub_le _ _
      _ ≤ 4 * C₁ / (a * y ^ 3) + 2 * (1 + B) * (1 + 2 * B) / (a * y ^ 3) := add_le_add hterm1 hterm2
      _ = CH / (a * y ^ 3) := by rw [hCHdef]; ring
      _ ≤ C / (a * y ^ 3) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          linarith [le_max_right CU CH]
  · refine hYexp.trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [le_max_left CU CH]

/-- **Milestone M1 — log-derivative asymptotics on `[1/2, ∞)`** uniformly on the circle
`|b| = ρ/2` (`0 < ρ ≤ 1/32`). -/
theorem m1_logDeriv_asymp {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) :
    ∃ a₀ C : ℝ, 0 < a₀ ∧ 0 < C ∧ ∀ a, a₀ ≤ a → ∀ b : ℂ, ‖b‖ = ρ / 2 → ∀ y, 1 / 2 ≤ y →
      evenH a b y ≠ 0 ∧ recY a b y ≠ 0 ∧
      ‖deriv (fun t => evenH a b t * (gaussWeight a t : ℂ)) y /
          (evenH a b y * (gaussWeight a y : ℂ)) - (2 * b - 1) / (y : ℂ)‖ ≤ C / (a * y ^ 3) ∧
      ‖recY1 a b y / recY a b y + 2 * b / (y : ℂ)‖ ≤ C / (a * y ^ 3) := by
  have hK : IsCompact (Metric.sphere (0 : ℂ) (ρ / 2)) := isCompact_sphere 0 (ρ / 2)
  have hK0 : ∀ b ∈ Metric.sphere (0 : ℂ) (ρ / 2), b ≠ 0 := by
    intro b hb h0
    rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hb
    linarith
  have hKre : ∀ b ∈ Metric.sphere (0 : ℂ) (ρ / 2), -1 < b.re := by
    intro b hb
    rw [mem_sphere_zero_iff_norm] at hb
    have h1 := (Complex.abs_re_le_norm b).trans hb.le
    linarith [(abs_le.mp h1).1]
  obtain ⟨a₀, C, ha₀, hC, hmain⟩ := m1_logDeriv_asymp_compact hK hK0 hKre
  exact ⟨a₀, C, ha₀, hC, fun a ha b hb y hy => hmain a ha b (by rwa [mem_sphere_zero_iff_norm]) y hy⟩

/-! ### Section 4: Two-sided magnitude bounds on `[1/2, ∞)` -/

/-- Two-sided magnitude bound for the scaled even solution `serSol d 1 0 β s` for large `s`,
uniformly on a compact set `K ⊆ ℂ` avoiding `-1` with `Re β > -3`. -/
lemma evenG_magnitude_scaled {d : ℝ} {K : Set ℂ} (hd : 0 < d) (hK : IsCompact K)
    (hK1 : ∀ β ∈ K, β ≠ -1) (hK3 : ∀ β ∈ K, -3 < β.re) :
    ∃ Y₀ cG CG : ℝ, 1 ≤ Y₀ ∧ 0 < cG ∧ 0 < CG ∧ ∀ β ∈ K, ∀ s, Y₀ ≤ s →
      serSol d 1 0 β s ≠ 0 ∧
      cG * s ^ β.re ≤ ‖serSol d 1 0 β s‖ ∧
      ‖serSol d 1 0 β s‖ ≤ CG * s ^ β.re := by
  obtain ⟨Y, C₀, hY, hYC⟩ := even_expansion_scaled hd hK hK1 hK3
  obtain ⟨B₀, hB₀⟩ := hK.exists_bound_of_continuousOn (f := fun β : ℂ => β) continuousOn_id
  set B := max B₀ 0 with hBdef
  have hB0 : 0 ≤ B := le_max_right _ _
  have hB : ∀ β ∈ K, ‖β‖ ≤ B := fun β hβ => (hB₀ β hβ).trans (le_max_left _ _)
  set Y₀ := max Y 1 with hY₀def
  have hY₀1 : 1 ≤ Y₀ := le_max_right Y 1
  have hY₀Y : Y ≤ Y₀ := le_max_left Y 1
  have hY₀0 : 0 < Y₀ := by linarith
  set C₁ := max C₀ 0 with hC₁def
  have hC₁ : 0 ≤ C₁ := le_max_right _ _
  set M := d * B * (B + 1) + C₁ with hMdef
  have hM : 0 ≤ M := by positivity
  -- Continuous positive function `ψ(β) = ‖serSol d 1 0 β Y₀‖ * Y₀^(-β.re)` on compact `K`
  set ψ : ℂ → ℝ := fun β => ‖serSol d 1 0 β Y₀‖ * Real.exp (-β.re * Real.log Y₀) with hψdef
  have hψc : ContinuousOn ψ K := by
    have h1 : Continuous fun β => ‖serSol d 1 0 β Y₀‖ :=
      (serSol_differentiable hd 1 (p := 0) (by norm_num) Y₀).continuous.norm
    have h2 : Continuous fun β : ℂ => Real.exp (-β.re * Real.log Y₀) :=
      Real.continuous_exp.comp ((Complex.continuous_re.neg).mul continuous_const)
    exact (h1.mul h2).continuousOn
  have hψpos : ∀ β ∈ K, 0 < ψ β := by
    intro β hβ
    have hnz := (hYC β hβ Y₀ hY₀Y).1
    exact mul_pos (norm_pos_iff.mpr hnz) (Real.exp_pos _)
  obtain ⟨c₀, hc₀, hc₀le⟩ := hK.exists_forall_le' hψc hψpos
  obtain ⟨C_up₀, hC_up₀⟩ := hK.exists_bound_of_continuousOn hψc
  set C_up := max C_up₀ 1 with hCupdef
  have hCup0 : 0 < C_up := lt_of_lt_of_le one_pos (le_max_right _ _)
  set E := Real.exp (M / (2 * Y₀ ^ 2)) with hEdef
  have hEpos : 0 < E := Real.exp_pos _
  refine ⟨Y₀, c₀ * Real.exp (-(M / (2 * Y₀ ^ 2))), C_up * E, hY₀1,
    mul_pos hc₀ (Real.exp_pos _), mul_pos hCup0 hEpos, ?_⟩
  intro β hβ s hs
  have hs0 : 0 < s := lt_of_lt_of_le hY₀0 hs
  have hSnz := (hYC β hβ s (hY₀Y.trans hs)).1
  have hbound : ∀ t ∈ Icc Y₀ s,
      ‖serSol1 d 1 0 β t / serSol d 1 0 β t - β / (t : ℂ)‖ ≤ M / t ^ 3 := by
    intro t ht
    have ht1 : 1 ≤ t := hY₀1.trans ht.1
    have ht0 : 0 < t := by linarith
    have hexp := (hYC β hβ t (hY₀Y.trans ht.1)).2
    have hsplit : serSol1 d 1 0 β t / serSol d 1 0 β t - β / (t : ℂ) =
        (serSol1 d 1 0 β t / serSol d 1 0 β t -
          (β / (t : ℂ) - (d : ℂ) * β * (β - 1) / (t : ℂ) ^ 3)) -
        (d : ℂ) * β * (β - 1) / (t : ℂ) ^ 3 := by ring
    rw [hsplit]
    have h1 : C₀ / t ^ 5 ≤ C₁ / t ^ 3 := by
      calc C₀ / t ^ 5 ≤ C₁ / t ^ 5 := by gcongr; exact le_max_left _ _
        _ ≤ C₁ / t ^ 3 := by
            apply div_le_div_of_nonneg_left hC₁ (by positivity)
            have ht2 : 1 ≤ t ^ 2 := by nlinarith
            have : t ^ 3 * 1 ≤ t ^ 3 * t ^ 2 := mul_le_mul_of_nonneg_left ht2 (by positivity)
            linarith [show t ^ 3 * t ^ 2 = t ^ 5 by ring]
    have h2 : ‖(d : ℂ) * β * (β - 1) / (t : ℂ) ^ 3‖ ≤ d * B * (B + 1) / t ^ 3 := by
      simp only [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hd, abs_of_pos ht0]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hb1 : ‖β - 1‖ ≤ B + 1 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith [hB β hβ])
      have := hB β hβ
      gcongr
    calc _ ≤ ‖serSol1 d 1 0 β t / serSol d 1 0 β t -
            (β / (t : ℂ) - (d : ℂ) * β * (β - 1) / (t : ℂ) ^ 3)‖ +
          ‖(d : ℂ) * β * (β - 1) / (t : ℂ) ^ 3‖ := norm_sub_le _ _
      _ ≤ C₁ / t ^ 3 + d * B * (B + 1) / t ^ 3 := add_le_add (hexp.trans h1) h2
      _ = M / t ^ 3 := by rw [hMdef]; ring
  obtain ⟨hLo, hHi⟩ := norm_ratio_of_logDeriv_inv_cube hY₀0 hs hM
    (fun t _ => serSol_hasDerivAt hd 1 (p := 0) (by norm_num) β t)
    (fun t ht => (hYC β hβ t (hY₀Y.trans ht.1)).1) hbound
  have hG0pos : 0 < ‖serSol d 1 0 β Y₀‖ := norm_pos_iff.mpr (hYC β hβ Y₀ hY₀Y).1
  have hpow : (s / Y₀) ^ β.re = s ^ β.re * Real.exp (-β.re * Real.log Y₀) := by
    rw [Real.div_rpow hs0.le hY₀0.le, div_eq_mul_inv, ← Real.rpow_neg hY₀0.le,
      Real.rpow_def_of_pos hY₀0]
    congr 2; ring
  have hψlo : c₀ ≤ ψ β := hc₀le β hβ
  have hψhi : ψ β ≤ C_up := by
    have h1 := hC_up₀ β hβ
    rw [Real.norm_eq_abs, abs_of_pos (hψpos β hβ)] at h1
    exact h1.trans (le_max_left _ _)
  have hsr : 0 < s ^ β.re := Real.rpow_pos_of_pos hs0 _
  refine ⟨hSnz, ?_, ?_⟩
  · have h1 := (le_div_iff₀ hG0pos).mp hLo
    rw [hpow] at h1
    have h2 : Real.exp (-(M / (2 * Y₀ ^ 2))) * (s ^ β.re * Real.exp (-β.re * Real.log Y₀)) *
        ‖serSol d 1 0 β Y₀‖ = Real.exp (-(M / (2 * Y₀ ^ 2))) * ψ β * s ^ β.re := by
      rw [hψdef]; ring
    rw [h2] at h1
    calc c₀ * Real.exp (-(M / (2 * Y₀ ^ 2))) * s ^ β.re =
        Real.exp (-(M / (2 * Y₀ ^ 2))) * c₀ * s ^ β.re := by ring
      _ ≤ Real.exp (-(M / (2 * Y₀ ^ 2))) * ψ β * s ^ β.re := by
          gcongr
      _ ≤ ‖serSol d 1 0 β s‖ := h1
  · have h1 := (div_le_iff₀ hG0pos).mp hHi
    rw [hpow] at h1
    have h2 : E * (s ^ β.re * Real.exp (-β.re * Real.log Y₀)) * ‖serSol d 1 0 β Y₀‖ =
        E * ψ β * s ^ β.re := by rw [hψdef]; ring
    rw [← hEdef, h2] at h1
    calc ‖serSol d 1 0 β s‖ ≤ E * ψ β * s ^ β.re := h1
      _ ≤ E * C_up * s ^ β.re := by gcongr
      _ = C_up * E * s ^ β.re := by ring

/-- Rescaled two-sided magnitude bound for `serSol d a 0 (2ab - a) y` on `[1/2, ∞)`. -/
lemma evenHm_magnitude_compact {d : ℝ} {Kb : Set ℂ} (hd : 0 < d) (hK : IsCompact Kb)
    (hK0 : ∀ b ∈ Kb, b ≠ 0) (hKre : ∀ b ∈ Kb, -1 < b.re) :
    ∃ a₀ cH CH : ℝ, 0 < a₀ ∧ 0 < cH ∧ 0 < CH ∧ ∀ a, a₀ ≤ a → ∀ b ∈ Kb, ∀ y, 1 / 2 ≤ y →
      serSol d a 0 (2 * (a : ℂ) * b - a) y ≠ 0 ∧
      cH * (Real.sqrt a * y) ^ (2 * b.re - 1) ≤ ‖serSol d a 0 (2 * (a : ℂ) * b - a) y‖ ∧
      ‖serSol d a 0 (2 * (a : ℂ) * b - a) y‖ ≤ CH * (Real.sqrt a * y) ^ (2 * b.re - 1) := by
  set K := (fun b : ℂ => 2 * b - 1) '' Kb with hKdef
  have hKc : IsCompact K := hK.image (by fun_prop)
  have hK1 : ∀ β ∈ K, β ≠ -1 := by
    rintro β ⟨b, hb, rfl⟩ h; apply hK0 b hb; linear_combination h / 2
  have hK3 : ∀ β ∈ K, -3 < β.re := by
    rintro β ⟨b, hb, rfl⟩
    have := hKre b hb
    simp only [Complex.sub_re, Complex.mul_re, Complex.one_re]; norm_num; linarith
  obtain ⟨Y₀, cG, CG, hY₀1, hcG, hCG, hmain⟩ := evenG_magnitude_scaled hd hKc hK1 hK3
  refine ⟨4 * Y₀ ^ 2, cG, CG, by positivity, hcG, hCG, ?_⟩
  intro a ha b hb y hy
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hsY : 2 * Y₀ ≤ Real.sqrt a := by
    have : Real.sqrt (4 * Y₀ ^ 2) = 2 * Y₀ := by
      rw [show (4 : ℝ) * Y₀ ^ 2 = (2 * Y₀) ^ 2 by ring, Real.sqrt_sq (by linarith)]
    rw [← this]
    exact Real.sqrt_le_sqrt ha
  have hsy : Y₀ ≤ Real.sqrt a * y := by nlinarith
  have hlam : 2 * (a : ℂ) * b - a = (a : ℂ) * (2 * b - 1) := by ring
  rw [hlam, serSol_scale d ha0.le]
  have hre : (2 * b - 1).re = 2 * b.re - 1 := by
    simp only [Complex.sub_re, Complex.mul_re, Complex.one_re]; norm_num
  have hres := hmain (2 * b - 1) ⟨b, hb, rfl⟩ (Real.sqrt a * y) hsy
  rwa [hre] at hres

/-- Two-sided magnitude bound for `recY a b y` on `[1/2, ∞)`:
`e⁻¹ (ay²/2)^{-Re b} ≤ ‖recY a b y‖ ≤ e (ay²/2)^{-Re b}`. -/
lemma recY_magnitude {a B : ℝ} {b : ℂ} (hB : ‖b‖ ≤ B) (ha8 : 800 ≤ a)
    (haB : 128 * (2 * B + 1) ≤ a)
    (haC : 2 * (528 + 4 * (2 * B + 1) ^ 2 + 40 * (2 * B + 1)) ≤ a) :
    ∀ y, 1 / 2 ≤ y →
      Real.exp (-1) * (a * y ^ 2 / 2) ^ (-b.re) ≤ ‖recY a b y‖ ∧
      ‖recY a b y‖ ≤ Real.exp 1 * (a * y ^ 2 / 2) ^ (-b.re) := by
  have ha0 : 0 < a := by linarith
  have hB0 : 0 ≤ B := (norm_nonneg b).trans hB
  set CU := 528 + 4 * (2 * B + 1) ^ 2 + 40 * (2 * B + 1) with hCUdef
  have hCU0 : 0 ≤ CU := by positivity
  have hlog := recY_logDeriv_asymp hB ha8 haB
  have hlog' : ∀ t, 1 / 2 ≤ t → ‖recY1 a b t / recY a b t - (-2 * b) / (t : ℂ)‖ ≤ (CU / a) / t ^ 3 := by
    intro t ht
    have h := (hlog t ht).2
    have e1 : recY1 a b t / recY a b t - (-2 * b) / (t : ℂ) =
        recY1 a b t / recY a b t + 2 * b / (t : ℂ) := by ring
    have e2 : (CU / a) / t ^ 3 = CU / (a * t ^ 3) := by ring
    rw [e1, e2]; exact h
  have hY1norm : ‖recY a b 1‖ = (a / 2) ^ (-b.re) := by
    rw [recY_at_one, recNorm_norm ha0]
  have hY1pos : 0 < ‖recY a b 1‖ := by
    rw [hY1norm]; exact Real.rpow_pos_of_pos (by positivity) _
  intro y hy
  have hy0 : 0 < y := by linarith
  have hpow : (a / 2) ^ (-b.re) * y ^ (-2 * b.re) = (a * y ^ 2 / 2) ^ (-b.re) := by
    have h1 : y ^ (-2 * b.re) = (y ^ 2) ^ (-b.re) := by
      rw [show y ^ 2 = y ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hy0.le]
      congr 1; ring
    rw [h1, ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1; ring
  have hYnz : 0 < ‖recY a b y‖ := norm_pos_iff.mpr (hlog y hy).1
  have hre : (-2 * b).re = -2 * b.re := by simp
  rcases le_or_gt 1 y with h1y | hy1
  · obtain ⟨hLo, hHi⟩ := norm_ratio_of_logDeriv_inv_cube one_pos h1y (by positivity)
      (fun t _ => recY_hasDerivAt a b t) (fun t ht => (hlog t (by linarith [ht.1])).1)
      (fun t ht => hlog' t (by linarith [ht.1]))
    rw [hre, div_one] at hLo hHi
    have hM1 : CU / a / (2 * (1 : ℝ) ^ 2) ≤ 1 := by
      rw [show CU / a / (2 * (1 : ℝ) ^ 2) = CU / (2 * a) by ring, div_le_one (by positivity)]
      linarith
    have hElo : Real.exp (-1) ≤ Real.exp (-(CU / a / (2 * (1 : ℝ) ^ 2))) :=
      Real.exp_le_exp.mpr (by linarith)
    have hEhi : Real.exp (CU / a / (2 * (1 : ℝ) ^ 2)) ≤ Real.exp 1 := Real.exp_le_exp.mpr hM1
    have hL' : Real.exp (-1) * y ^ (-2 * b.re) ≤ ‖recY a b y‖ / ‖recY a b 1‖ :=
      le_trans (mul_le_mul_of_nonneg_right hElo (Real.rpow_pos_of_pos hy0 _).le) hLo
    have hH' : ‖recY a b y‖ / ‖recY a b 1‖ ≤ Real.exp 1 * y ^ (-2 * b.re) :=
      le_trans hHi (mul_le_mul_of_nonneg_right hEhi (Real.rpow_pos_of_pos hy0 _).le)
    rw [le_div_iff₀ hY1pos] at hL'
    rw [div_le_iff₀ hY1pos] at hH'
    rw [hY1norm] at hL' hH'
    constructor
    · calc Real.exp (-1) * (a * y ^ 2 / 2) ^ (-b.re) =
          Real.exp (-1) * y ^ (-2 * b.re) * (a / 2) ^ (-b.re) := by rw [← hpow]; ring
        _ ≤ ‖recY a b y‖ := hL'
    · calc ‖recY a b y‖ ≤ Real.exp 1 * y ^ (-2 * b.re) * (a / 2) ^ (-b.re) := hH'
        _ = Real.exp 1 * (a * y ^ 2 / 2) ^ (-b.re) := by rw [← hpow]; ring
  · obtain ⟨hLo, hHi⟩ := norm_ratio_of_logDeriv_inv_cube hy0 hy1.le (by positivity)
      (fun t _ => recY_hasDerivAt a b t) (fun t ht => (hlog t (hy.trans ht.1)).1)
      (fun t ht => hlog' t (hy.trans ht.1))
    rw [hre] at hLo hHi
    have hM1 : CU / a / (2 * y ^ 2) ≤ 1 := by
      have hy2 : 1 / 4 ≤ y ^ 2 := by nlinarith
      rw [div_div, div_le_one (by positivity)]
      nlinarith
    have hElo : Real.exp (-1) ≤ Real.exp (-(CU / a / (2 * y ^ 2))) :=
      Real.exp_le_exp.mpr (by linarith)
    have hEhi : Real.exp (CU / a / (2 * y ^ 2)) ≤ Real.exp 1 := Real.exp_le_exp.mpr hM1
    have h1y_pow : (1 / y) ^ (-2 * b.re) = (y ^ (-2 * b.re))⁻¹ := by
      rw [one_div, Real.inv_rpow hy0.le]
    rw [h1y_pow] at hLo hHi
    have hyp : 0 < y ^ (-2 * b.re) := Real.rpow_pos_of_pos hy0 _
    have hL' : Real.exp (-1) * (y ^ (-2 * b.re))⁻¹ ≤ ‖recY a b 1‖ / ‖recY a b y‖ :=
      le_trans (mul_le_mul_of_nonneg_right hElo (inv_pos.mpr hyp).le) hLo
    have hH' : ‖recY a b 1‖ / ‖recY a b y‖ ≤ Real.exp 1 * (y ^ (-2 * b.re))⁻¹ :=
      le_trans hHi (mul_le_mul_of_nonneg_right hEhi (inv_pos.mpr hyp).le)
    rw [le_div_iff₀ hYnz] at hL'
    rw [div_le_iff₀ hYnz] at hH'
    rw [hY1norm] at hL' hH'
    have hexp_inv : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
    constructor
    · -- from `(a/2)^{-b.re} ≤ e * (y^{-2b.re})⁻¹ * ‖recY y‖`
      have h1 := mul_le_mul_of_nonneg_left hH' (mul_pos (Real.exp_pos (-1)) hyp).le
      have e1 : Real.exp (-1) * y ^ (-2 * b.re) * (a / 2) ^ (-b.re) =
          Real.exp (-1) * (a * y ^ 2 / 2) ^ (-b.re) := by rw [← hpow]; ring
      have e2 : Real.exp (-1) * y ^ (-2 * b.re) * (Real.exp 1 * (y ^ (-2 * b.re))⁻¹ * ‖recY a b y‖) =
          (Real.exp (-1) * Real.exp 1) * (y ^ (-2 * b.re) * (y ^ (-2 * b.re))⁻¹) * ‖recY a b y‖ := by ring
      rw [e1, e2, hexp_inv, mul_inv_cancel₀ hyp.ne', one_mul, one_mul] at h1
      exact h1
    · -- from `e⁻¹ * (y^{-2b.re})⁻¹ * ‖recY y‖ ≤ (a/2)^{-b.re}`
      have h1 := mul_le_mul_of_nonneg_left hL' (mul_pos (Real.exp_pos 1) hyp).le
      have e1 : Real.exp 1 * y ^ (-2 * b.re) * (a / 2) ^ (-b.re) =
          Real.exp 1 * (a * y ^ 2 / 2) ^ (-b.re) := by rw [← hpow]; ring
      have e2 : Real.exp 1 * y ^ (-2 * b.re) * (Real.exp (-1) * (y ^ (-2 * b.re))⁻¹ * ‖recY a b y‖) =
          (Real.exp (-1) * Real.exp 1) * (y ^ (-2 * b.re) * (y ^ (-2 * b.re))⁻¹) * ‖recY a b y‖ := by ring
      rw [e1, e2, hexp_inv, mul_inv_cancel₀ hyp.ne', one_mul, one_mul] at h1
      exact h1

/-! ### Section 5: Milestone M2 — the weighted Wronskian `W = m(H Y∞' - H' Y∞)` -/

/-- The weighted Wronskian `W(y) = m(y) (H(y) Y∞'(y) - H'(y) Y∞(y))`. -/
noncomputable def wronskian (a : ℝ) (b : ℂ) (y : ℝ) : ℂ :=
  (gaussWeight a y : ℂ) * (evenH a b y * recY1 a b y - evenH1 a b y * recY a b y)

/-- **M2 (part 1)**: the weighted Wronskian `W = m(H Y∞' - H' Y∞)` is constant on `ℝ`. -/
theorem wronskian_const (a : ℝ) (b : ℂ) (y : ℝ) :
    wronskian a b y = wronskian a b 1 := by
  have hderiv : ∀ t : ℝ, HasDerivAt (wronskian a b) 0 t := by
    intro t
    have h1 := (evenH_hasDerivAt a b t).mul (recY1_hasDerivAt a b t)
    have h2 := (evenH1_hasDerivAt a b t).mul (recY_hasDerivAt a b t)
    have h := (hasDerivAt_gaussWeight a t).mul (h1.sub h2)
    refine h.congr_deriv ?_
    have hoH := evenH_ode a b t
    have hoY := recY_ode a b t
    have hH2 : evenH2 a b t = ((a * t : ℝ) : ℂ) * evenH1 a b t + 2 * (a : ℂ) * b * evenH a b t := by
      linear_combination hoH
    have hY2 : recY2 a b t = ((a * t : ℝ) : ℂ) * recY1 a b t + 2 * (a : ℂ) * b * recY a b t := by
      linear_combination hoY
    simp only [Pi.sub_apply, Pi.mul_apply]
    rw [hH2, hY2]
    push_cast
    ring
  exact is_const_of_deriv_eq_zero
    (fun t => (hderiv t).differentiableAt) (fun t => (hderiv t).deriv) y 1

/-- Factorization of `W` in terms of `H * m`, `Y∞`, and their logarithmic derivatives. -/
lemma wronskian_factor (a : ℝ) (b : ℂ) {y : ℝ}
    (hH : serSol 1 a 0 (2 * (a : ℂ) * b - a) y ≠ 0) (hY : recY a b y ≠ 0) :
    wronskian a b y = serSol 1 a 0 (2 * (a : ℂ) * b - a) y * recY a b y *
      (recY1 a b y / recY a b y -
        serSol1 1 a 0 (2 * (a : ℂ) * b - a) y / serSol 1 a 0 (2 * (a : ℂ) * b - a) y -
        ((a * y : ℝ) : ℂ)) := by
  unfold wronskian evenH evenH1
  have h1 : (gaussWeight a y : ℂ) * (Real.exp (a * y ^ 2 / 2) : ℂ) = 1 := by
    rw [mul_comm, gaussWeight_mul_exp_complex a y]
  generalize serSol 1 a 0 (2 * (a : ℂ) * b - a) y = S at hH ⊢
  generalize serSol1 1 a 0 (2 * (a : ℂ) * b - a) y = S1
  field_simp
  linear_combination (S * recY1 a b y - (S1 + ((a * y : ℝ) : ℂ) * S) * recY a b y) * h1

/-- **M2 (compact-set form)**: for any compact `Kb ⊆ ℂ` with `0 ∉ Kb` and `Re b > -1`,
there are `a₀, c, C > 0` such that `W` is constant in `y` and `c√a ≤ |W| ≤ C√a` for `a ≥ a₀`,
`b ∈ Kb`, under the normalization `recY a b 1 = exp(-b * log(a/2))`. -/
theorem m2_wronskian_bounds_compact {Kb : Set ℂ} (hK : IsCompact Kb)
    (hK0 : ∀ b ∈ Kb, b ≠ 0) (hKre : ∀ b ∈ Kb, -1 < b.re) :
    ∃ a₀ c C : ℝ, 0 < a₀ ∧ 0 < c ∧ 0 < C ∧ ∀ a, a₀ ≤ a → ∀ b ∈ Kb, ∀ y : ℝ,
      wronskian a b y = wronskian a b 1 ∧
      c * Real.sqrt a ≤ ‖wronskian a b y‖ ∧ ‖wronskian a b y‖ ≤ C * Real.sqrt a := by
  obtain ⟨B₀, hB₀⟩ := hK.exists_bound_of_continuousOn (f := fun b : ℂ => b) continuousOn_id
  set B := max B₀ 0 with hBdef
  have hB0 : 0 ≤ B := le_max_right _ _
  have hB : ∀ b ∈ Kb, ‖b‖ ≤ B := fun b hb => (hB₀ b hb).trans (le_max_left _ _)
  obtain ⟨a₁, CM, ha₁, hCM, hM1⟩ := m1_logDeriv_asymp_compact hK hK0 hKre
  obtain ⟨a₂, cH, CH, ha₂, hcH, hCH, hMag⟩ := evenHm_magnitude_compact one_pos hK hK0 hKre
  set CD := 2 * CM + 1 + 4 * B with hCDdef
  have hCD0 : 0 ≤ CD := by positivity
  set a₀ := max (max a₁ a₂) (max (2 * CD + 1) 1) with ha₀def
  have ha₀_pos : 0 < a₀ := lt_of_lt_of_le one_pos ((le_max_right _ 1).trans (le_max_right _ _))
  -- `2^{b.re} ∈ [2^{-B}, 2^B]`
  have h2lo_pos : 0 < (2 : ℝ) ^ (-B) := Real.rpow_pos_of_pos two_pos _
  have h2hi_pos : 0 < (2 : ℝ) ^ B := Real.rpow_pos_of_pos two_pos _
  refine ⟨a₀, cH * (2 : ℝ) ^ (-B) / 2, 3 / 2 * (CH * (2 : ℝ) ^ B),
    ha₀_pos, by positivity, by positivity, ?_⟩
  intro a ha b hb y
  rw [wronskian_const a b y]
  refine ⟨rfl, ?_⟩
  have ha1 : a₁ ≤ a := (le_max_left a₁ a₂).trans ((le_max_left _ _).trans ha)
  have ha2 : a₂ ≤ a := (le_max_right a₁ a₂).trans ((le_max_left _ _).trans ha)
  have haCD : 2 * CD + 1 ≤ a := (le_max_left _ 1).trans ((le_max_right _ _).trans ha)
  have ha1' : 1 ≤ a := (le_max_right _ 1).trans ((le_max_right _ _).trans ha)
  have ha0 : 0 < a := by linarith
  obtain ⟨-, hYnz, hHlog, hYlog⟩ := hM1 a ha1 b hb 1 (by norm_num)
  obtain ⟨hSnz, hSlo, hShi⟩ := hMag a ha2 b hb 1 (by norm_num)
  rw [(evenHm_hasDerivAt a b 1).deriv, evenH_mul_gaussWeight] at hHlog
  simp only [one_pow, mul_one, Complex.ofReal_one, div_one] at hHlog hYlog hSlo hShi
  rw [wronskian_factor a b hSnz hYnz]
  simp only [mul_one, norm_mul]
  -- Bound the log-derivative difference `D = recY1/recY - serSol1/serSol - a`
  set D : ℂ := recY1 a b 1 / recY a b 1 -
    serSol1 1 a 0 (2 * (a : ℂ) * b - a) 1 / serSol 1 a 0 (2 * (a : ℂ) * b - a) 1 - (a : ℂ)
    with hDdef
  have hDplus : ‖D + (a : ℂ)‖ ≤ CD := by
    have e : D + (a : ℂ) = (recY1 a b 1 / recY a b 1 + 2 * b) -
        (serSol1 1 a 0 (2 * (a : ℂ) * b - a) 1 / serSol 1 a 0 (2 * (a : ℂ) * b - a) 1 - (2 * b - 1)) -
        (4 * b - 1) := by rw [hDdef]; ring
    rw [e]
    have h4b : ‖4 * b - 1‖ ≤ 4 * B + 1 := by
      calc ‖4 * b - 1‖ ≤ ‖4 * b‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ ≤ 4 * B + 1 := by rw [norm_mul, norm_one]; norm_num; linarith [hB b hb]
    have hCMa : CM / a ≤ CM := div_le_self hCM.le ha1'
    calc _ ≤ ‖(recY1 a b 1 / recY a b 1 + 2 * b) -
            (serSol1 1 a 0 (2 * (a : ℂ) * b - a) 1 / serSol 1 a 0 (2 * (a : ℂ) * b - a) 1 -
              (2 * b - 1))‖ + ‖4 * b - 1‖ := norm_sub_le _ _
      _ ≤ (‖recY1 a b 1 / recY a b 1 + 2 * b‖ +
            ‖serSol1 1 a 0 (2 * (a : ℂ) * b - a) 1 / serSol 1 a 0 (2 * (a : ℂ) * b - a) 1 -
              (2 * b - 1)‖) + (4 * B + 1) := by gcongr; exact norm_sub_le _ _
      _ ≤ (CM / a + CM / a) + (4 * B + 1) := by gcongr
      _ ≤ (CM + CM) + (4 * B + 1) := by linarith
      _ = CD := by rw [hCDdef]; ring
  have hDlo : a / 2 ≤ ‖D‖ := by
    have h1 : ‖(a : ℂ)‖ ≤ ‖D + (a : ℂ)‖ + ‖D‖ := by
      calc ‖(a : ℂ)‖ = ‖(D + (a : ℂ)) - D‖ := by ring_nf
        _ ≤ ‖D + (a : ℂ)‖ + ‖D‖ := norm_sub_le _ _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0] at h1
    linarith
  have hDhi : ‖D‖ ≤ 3 / 2 * a := by
    have h1 : ‖D‖ ≤ ‖D + (a : ℂ)‖ + ‖(a : ℂ)‖ := by
      calc ‖D‖ = ‖(D + (a : ℂ)) - (a : ℂ)‖ := by ring_nf
        _ ≤ ‖D + (a : ℂ)‖ + ‖(a : ℂ)‖ := norm_sub_le _ _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0] at h1
    linarith
  -- Combine powers of `a`: `(√a)^{2b.re - 1} * (a/2)^{-b.re} = 2^{b.re} / √a`
  have hY1n : ‖recY a b 1‖ = (a / 2) ^ (-b.re) := by rw [recY_at_one, recNorm_norm ha0]
  have hsq : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
  have hpow_cancel : (Real.sqrt a) ^ (2 * b.re - 1) * (a / 2) ^ (-b.re) =
      (2 : ℝ) ^ b.re / Real.sqrt a := by
    have h1 : (Real.sqrt a) ^ (2 * b.re - 1) = a ^ b.re / Real.sqrt a := by
      rw [Real.rpow_sub hsq, Real.rpow_one, Real.sqrt_eq_rpow, ← Real.rpow_mul ha0.le]
      congr 2; ring
    have h2 : (a / 2) ^ (-b.re) = a ^ (-b.re) * (2 : ℝ) ^ b.re := by
      rw [Real.div_rpow ha0.le two_pos.le, div_eq_mul_inv, ← Real.rpow_neg two_pos.le, neg_neg]
    rw [h1, h2]
    have h3 : a ^ b.re * a ^ (-b.re) = 1 := by
      rw [← Real.rpow_add ha0, add_neg_cancel, Real.rpow_zero]
    calc a ^ b.re / Real.sqrt a * (a ^ (-b.re) * (2 : ℝ) ^ b.re) =
        (a ^ b.re * a ^ (-b.re)) * (2 : ℝ) ^ b.re / Real.sqrt a := by ring
      _ = (2 : ℝ) ^ b.re / Real.sqrt a := by rw [h3, one_mul]
  have hbre : -B ≤ b.re ∧ b.re ≤ B := abs_le.mp ((Complex.abs_re_le_norm b).trans (hB b hb))
  have h2lo : (2 : ℝ) ^ (-B) ≤ (2 : ℝ) ^ b.re :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hbre.1
  have h2hi : (2 : ℝ) ^ b.re ≤ (2 : ℝ) ^ B :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hbre.2
  have ha_sq : a / Real.sqrt a = Real.sqrt a := by
    rw [div_eq_iff hsq.ne', Real.mul_self_sqrt ha0.le]
  rw [hY1n]
  constructor
  · calc cH * (2 : ℝ) ^ (-B) / 2 * Real.sqrt a =
        cH * (2 : ℝ) ^ (-B) / 2 * (a / Real.sqrt a) := by rw [ha_sq]
      _ = cH * ((2 : ℝ) ^ (-B) / Real.sqrt a) * (a / 2) := by ring
      _ ≤ cH * ((2 : ℝ) ^ b.re / Real.sqrt a) * (a / 2) := by gcongr
      _ = cH * (Real.sqrt a) ^ (2 * b.re - 1) * (a / 2) ^ (-b.re) * (a / 2) := by
          rw [← hpow_cancel]; ring
      _ ≤ ‖serSol 1 a 0 (2 * (a : ℂ) * b - a) 1‖ * (a / 2) ^ (-b.re) * ‖D‖ := by
          gcongr
  · calc ‖serSol 1 a 0 (2 * (a : ℂ) * b - a) 1‖ * (a / 2) ^ (-b.re) * ‖D‖ ≤
        CH * (Real.sqrt a) ^ (2 * b.re - 1) * (a / 2) ^ (-b.re) * (3 / 2 * a) := by
          gcongr
      _ = CH * ((2 : ℝ) ^ b.re / Real.sqrt a) * (3 / 2 * a) := by
          rw [← hpow_cancel]; ring
      _ ≤ CH * ((2 : ℝ) ^ B / Real.sqrt a) * (3 / 2 * a) := by gcongr
      _ = 3 / 2 * (CH * (2 : ℝ) ^ B) * (a / Real.sqrt a) := by ring
      _ = 3 / 2 * (CH * (2 : ℝ) ^ B) * Real.sqrt a := by rw [ha_sq]

/-- **Milestone M2 — the weighted Wronskian** on the circle `|b| = ρ/2` (`0 < ρ ≤ 1/32`):
`W = m(H Y∞' - H' Y∞)` is constant in `y`, and `c√a ≤ |W| ≤ C√a` uniformly on `|b| = ρ/2`,
for the normalization `recY a b 1 = exp(-b * log(a/2))` (`= (a/2)^{-b}`). -/
theorem m2_wronskian_bounds {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) :
    ∃ a₀ c C : ℝ, 0 < a₀ ∧ 0 < c ∧ 0 < C ∧ ∀ a, a₀ ≤ a → ∀ b : ℂ, ‖b‖ = ρ / 2 → ∀ y : ℝ,
      wronskian a b y = wronskian a b 1 ∧
      c * Real.sqrt a ≤ ‖wronskian a b y‖ ∧ ‖wronskian a b y‖ ≤ C * Real.sqrt a := by
  have hK : IsCompact (Metric.sphere (0 : ℂ) (ρ / 2)) := isCompact_sphere 0 (ρ / 2)
  have hK0 : ∀ b ∈ Metric.sphere (0 : ℂ) (ρ / 2), b ≠ 0 := by
    intro b hb h0
    rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hb
    linarith
  have hKre : ∀ b ∈ Metric.sphere (0 : ℂ) (ρ / 2), -1 < b.re := by
    intro b hb
    rw [mem_sphere_zero_iff_norm] at hb
    have h1 := (Complex.abs_re_le_norm b).trans hb.le
    linarith [(abs_le.mp h1).1]
  obtain ⟨a₀, c, C, ha₀, hc, hC, hmain⟩ := m2_wronskian_bounds_compact hK hK0 hKre
  exact ⟨a₀, c, C, ha₀, hc, hC, fun a ha b hb y => hmain a ha b (by rwa [mem_sphere_zero_iff_norm]) y⟩

/-! ### Section 6: Polynomial cold Kummer bounds and `weakdriftv4:majorant` -/

lemma real_exp_eq_tsum (s : ℝ) : Real.exp s = ∑' n : ℕ, s ^ n / (n ! : ℝ) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-- `F(s) = G'(s) ≤ 2 e^s` for all `s ≥ 0`. -/
lemma kumF_le_two_exp {s : ℝ} (hs : 0 ≤ s) : kumF s ≤ 2 * Real.exp s := by
  rw [real_exp_eq_tsum, ← tsum_mul_left]
  unfold kumF
  refine (kumF_summable s).tsum_le_tsum (fun n => ?_)
    ((Real.summable_pow_div_factorial s).mul_left 2)
  have h := inv_pochHalf_le n
  calc s ^ n / pochHalf (n + 1) = s ^ n * (1 / pochHalf (n + 1)) := by ring
    _ ≤ s ^ n * (2 / (n ! : ℝ)) := mul_le_mul_of_nonneg_left h (pow_nonneg hs n)
    _ = 2 * (s ^ n / (n ! : ℝ)) := by ring

lemma gCoef_le_two_div_succ_factorial (n : ℕ) : gCoef n ≤ 2 / ((n + 1)! : ℝ) := by
  have hp := pochHalf_pos (n + 1)
  have hg := pochHalf_ge_factorial n
  unfold gCoef
  rw [div_le_div_iff₀ (by positivity) (by positivity), Nat.factorial_succ]
  push_cast
  have : 0 ≤ (n : ℝ) + 1 := by positivity
  nlinarith

/-- `G(s) ≤ 2(e^s - 1) ≤ 2 e^s` for all `s ≥ 0`. -/
lemma kumG_le_two_exp {s : ℝ} (hs : 0 ≤ s) : kumG s ≤ 2 * Real.exp s := by
  have hsum := Real.summable_pow_div_factorial s
  have hshift : Summable (fun n : ℕ => 2 * (s ^ (n + 1) / ((n + 1)! : ℝ))) :=
    ((summable_nat_add_iff 1).mpr hsum).mul_left 2
  have hle : kumG s ≤ ∑' n : ℕ, 2 * (s ^ (n + 1) / ((n + 1)! : ℝ)) := by
    unfold kumG
    refine (kumG_summable s).tsum_le_tsum (fun n => ?_) hshift
    calc gCoef n * s ^ (n + 1) ≤ 2 / ((n + 1)! : ℝ) * s ^ (n + 1) :=
          mul_le_mul_of_nonneg_right (gCoef_le_two_div_succ_factorial n) (pow_nonneg hs _)
      _ = 2 * (s ^ (n + 1) / ((n + 1)! : ℝ)) := by ring
  have hexp : ∑' n : ℕ, s ^ (n + 1) / ((n + 1)! : ℝ) = Real.exp s - 1 := by
    have h := hsum.tsum_eq_zero_add
    rw [← real_exp_eq_tsum] at h
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h
    linarith
  rw [tsum_mul_left, hexp] at hle
  linarith

lemma prodB_norm_le_one_add_pow (b : ℂ) (n : ℕ) : ‖prodB b n‖ ≤ (1 + ‖b‖) ^ n := by
  induction n with
  | zero => simp [prodB]
  | succ n ih =>
    rw [prodB_succ, norm_mul, pow_succ]
    have hstep : ‖(1 : ℂ) + b / ((n : ℂ) + 1)‖ ≤ 1 + ‖b‖ := by
      have hn : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
        rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (by positivity)]
      calc ‖(1 : ℂ) + b / ((n : ℂ) + 1)‖ ≤ ‖(1 : ℂ)‖ + ‖b / ((n : ℂ) + 1)‖ := norm_add_le _ _
        _ = 1 + ‖b‖ / ((n : ℝ) + 1) := by rw [norm_one, norm_div, hn]
        _ ≤ 1 + ‖b‖ := by
            gcongr
            exact div_le_self (norm_nonneg b) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact mul_le_mul ih hstep (norm_nonneg _) (by positivity)

/-- **Lemma `weakdriftv4:density`, equation `(weakdriftv4:majorant)`**: for all `b : ℂ` and `s ≥ 0`,
`|M(b, 1/2, s) - 1| ≤ 2|b| e^{|b|s} e^s`, hence `|M(b, 1/2, s)| ≤ 1 + 2|b| e^{|b|s} e^s`. -/
theorem weakdrift_kummer_majorant (b : ℂ) {s : ℝ} (hs : 0 ≤ s) :
    ‖kumM b s - 1‖ ≤ 2 * ‖b‖ * Real.exp (‖b‖ * s) * Real.exp s ∧
    ‖kumM b s‖ ≤ 1 + 2 * ‖b‖ * Real.exp (‖b‖ * s) * Real.exp s := by
  have h1 : kumM b s - 1 = ∑' n : ℕ, kumCoef b (n + 1) * (s : ℂ) ^ (n + 1) := by
    unfold kumM
    rw [(kumM_summable b s).tsum_eq_zero_add]
    simp only [kumCoef, pow_zero, mul_one, add_sub_cancel_left]
  set r : ℝ := (1 + ‖b‖) * s with hrdef
  have hr0 : 0 ≤ r := by positivity
  have h1b : 0 < 1 + ‖b‖ := by positivity
  have hdom : ∀ n : ℕ, ‖kumCoef b (n + 1) * (s : ℂ) ^ (n + 1)‖ ≤
      (‖b‖ / (1 + ‖b‖)) * (gCoef n * r ^ (n + 1)) := by
    intro n
    rw [kumCoef_succ_eq]
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (gCoef_pos n),
      abs_of_nonneg hs]
    have hp := prodB_norm_le_one_add_pow b n
    have hg := (gCoef_pos n).le
    calc ‖b‖ * ‖prodB b n‖ * gCoef n * s ^ (n + 1) ≤
        ‖b‖ * (1 + ‖b‖) ^ n * gCoef n * s ^ (n + 1) := by gcongr
      _ = (‖b‖ / (1 + ‖b‖)) * (gCoef n * ((1 + ‖b‖) * s) ^ (n + 1)) := by
          rw [mul_pow, pow_succ (1 + ‖b‖) n]
          field_simp
  have hsumG : Summable (fun n : ℕ => (‖b‖ / (1 + ‖b‖)) * (gCoef n * r ^ (n + 1))) :=
    (kumG_summable r).mul_left _
  have hsumN : Summable (fun n : ℕ => ‖kumCoef b (n + 1) * (s : ℂ) ^ (n + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hdom hsumG
  have hsub : ‖kumM b s - 1‖ ≤ 2 * ‖b‖ * Real.exp (‖b‖ * s) * Real.exp s := by
    rw [h1]
    calc ‖∑' n : ℕ, kumCoef b (n + 1) * (s : ℂ) ^ (n + 1)‖ ≤
        ∑' n : ℕ, ‖kumCoef b (n + 1) * (s : ℂ) ^ (n + 1)‖ := norm_tsum_le_tsum_norm hsumN
      _ ≤ ∑' n : ℕ, (‖b‖ / (1 + ‖b‖)) * (gCoef n * r ^ (n + 1)) := hsumN.tsum_le_tsum hdom hsumG
      _ = (‖b‖ / (1 + ‖b‖)) * kumG r := by rw [tsum_mul_left]; rfl
      _ ≤ (‖b‖ / (1 + ‖b‖)) * (2 * Real.exp r) :=
          mul_le_mul_of_nonneg_left (kumG_le_two_exp hr0) (by positivity)
      _ ≤ ‖b‖ * (2 * Real.exp r) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact div_le_self (norm_nonneg b) (by linarith [norm_nonneg b])
      _ = 2 * ‖b‖ * Real.exp (‖b‖ * s) * Real.exp s := by
          rw [hrdef, add_mul, one_mul, Real.exp_add]; ring
  refine ⟨hsub, ?_⟩
  calc ‖kumM b s‖ = ‖(kumM b s - 1) + 1‖ := by ring_nf
    _ ≤ ‖kumM b s - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
    _ ≤ 1 + 2 * ‖b‖ * Real.exp (‖b‖ * s) * Real.exp s := by rw [norm_one]; linarith

/-- Polynomial bound on the weight `kumW b s = H_N e^{|b| H_N}` for `|b| ≤ 1/4`, `s ≥ 0`. -/
lemma kumW_poly_bound {b : ℂ} {s : ℝ} (hb : ‖b‖ ≤ 1 / 4) (hs : 0 ≤ s) :
    kumW b s ≤ Real.exp 1 * (4 * s + 2) ^ 2 := by
  set N : ℕ := ⌈4 * s⌉₊ + 1 with hNdef
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by rw [hNdef]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈4 * s⌉₊]
  have hNpos : 0 < (N : ℝ) := by linarith
  have hNle : (N : ℝ) ≤ 4 * s + 2 := by
    rw [hNdef]; push_cast
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 * s)
    linarith
  have hHnat : harmR N ≤ (N : ℝ) := harmR_le_nat N
  have hHlog : harmR N ≤ 1 + Real.log (N : ℝ) := harmR_le_log N
  have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hbh : ‖b‖ * harmR N ≤ 1 + Real.log (N : ℝ) := by
    calc ‖b‖ * harmR N ≤ 1 * harmR N := mul_le_mul_of_nonneg_right (by linarith) (harmR_nonneg N)
      _ = harmR N := one_mul _
      _ ≤ 1 + Real.log (N : ℝ) := hHlog
  have hE : Real.exp (‖b‖ * harmR N) ≤ Real.exp 1 * (N : ℝ) := by
    calc Real.exp (‖b‖ * harmR N) ≤ Real.exp (1 + Real.log (N : ℝ)) := Real.exp_le_exp.mpr hbh
      _ = Real.exp 1 * Real.exp (Real.log (N : ℝ)) := Real.exp_add _ _
      _ = Real.exp 1 * (N : ℝ) := by rw [Real.exp_log hNpos]
  unfold kumW
  rw [← hNdef]
  calc harmR N * Real.exp (‖b‖ * harmR N) ≤ (N : ℝ) * (Real.exp 1 * (N : ℝ)) :=
        mul_le_mul hHnat hE (Real.exp_pos _).le (by positivity)
    _ = Real.exp 1 * (N : ℝ) ^ 2 := by ring
    _ ≤ Real.exp 1 * (4 * s + 2) ^ 2 := by gcongr

/-- Uniform polynomial bound on `e^{-s} |M(b, 1/2, s)|` for `|b| ≤ 1/4`, `s ≥ 0`. -/
lemma exp_neg_mul_kumM_le {b : ℂ} {s : ℝ} (hb : ‖b‖ ≤ 1 / 4) (hs : 0 ≤ s) :
    Real.exp (-s) * ‖kumM b s‖ ≤ 2 + Real.exp 1 * (4 * s + 2) ^ 2 := by
  have hsmall := kumM_small hb hs
  have hG0 : 0 ≤ kumG s := by
    rcases eq_or_lt_of_le hs with rfl | hsp
    · unfold kumG; simp
    · exact (kumG_pos hsp).le
  have hW0 : 0 ≤ kumW b s := by
    unfold kumW; exact mul_nonneg (harmR_nonneg _) (Real.exp_pos _).le
  have hM : ‖kumM b s‖ ≤ 1 + ‖b‖ * kumG s + 4 * ‖b‖ ^ 2 * kumW b s * kumG s := by
    have h1 : ‖kumM b s‖ ≤ ‖kumM b s - 1 - b * (kumG s : ℂ)‖ + ‖(1 : ℂ) + b * (kumG s : ℂ)‖ := by
      calc ‖kumM b s‖ = ‖(kumM b s - 1 - b * (kumG s : ℂ)) + (1 + b * (kumG s : ℂ))‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    have h2 : ‖(1 : ℂ) + b * (kumG s : ℂ)‖ ≤ 1 + ‖b‖ * kumG s := by
      calc ‖(1 : ℂ) + b * (kumG s : ℂ)‖ ≤ ‖(1 : ℂ)‖ + ‖b * (kumG s : ℂ)‖ := norm_add_le _ _
        _ = 1 + ‖b‖ * kumG s := by
            rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hG0]
    linarith
  have heG : Real.exp (-s) * kumG s ≤ 2 := by
    calc Real.exp (-s) * kumG s ≤ Real.exp (-s) * (2 * Real.exp s) :=
          mul_le_mul_of_nonneg_left (kumG_le_two_exp hs) (Real.exp_pos _).le
      _ = 2 * (Real.exp (-s) * Real.exp s) := by ring
      _ = 2 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have he1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hb2 : 4 * ‖b‖ ^ 2 * 2 ≤ 1 := by nlinarith [norm_nonneg b]
  have h1 : Real.exp (-s) * (‖b‖ * kumG s) ≤ 1 := by
    have : Real.exp (-s) * (‖b‖ * kumG s) = ‖b‖ * (Real.exp (-s) * kumG s) := by ring
    rw [this]; nlinarith [norm_nonneg b]
  have h2 : Real.exp (-s) * (4 * ‖b‖ ^ 2 * kumW b s * kumG s) ≤ kumW b s := by
    have : Real.exp (-s) * (4 * ‖b‖ ^ 2 * kumW b s * kumG s) =
        (4 * ‖b‖ ^ 2 * (Real.exp (-s) * kumG s)) * kumW b s := by ring
    rw [this]
    have hcoef : 4 * ‖b‖ ^ 2 * (Real.exp (-s) * kumG s) ≤ 1 := by
      calc 4 * ‖b‖ ^ 2 * (Real.exp (-s) * kumG s) ≤ 4 * ‖b‖ ^ 2 * 2 :=
            mul_le_mul_of_nonneg_left heG (by positivity)
        _ ≤ 1 := hb2
    calc _ ≤ 1 * kumW b s := mul_le_mul_of_nonneg_right hcoef hW0
      _ = kumW b s := one_mul _
  have h3 := mul_le_mul_of_nonneg_left hM (Real.exp_pos (-s)).le
  have hW := kumW_poly_bound hb hs
  linarith

/-- Uniform polynomial bound on `e^{-s} |M_s(b, 1/2, s)|` for `|b| ≤ 1/4`, `s ≥ 0`. -/
lemma exp_neg_mul_kumM1_le {b : ℂ} {s : ℝ} (hb : ‖b‖ ≤ 1 / 4) (hs : 0 ≤ s) :
    Real.exp (-s) * ‖kumM1 b s‖ ≤ 1 + Real.exp 1 * (4 * s + 2) ^ 2 := by
  have hsmall := kumM1_small hb hs
  have hF0 : 0 ≤ kumF s := (kumF_pos hs).le
  have hW0 : 0 ≤ kumW b s := by
    unfold kumW; exact mul_nonneg (harmR_nonneg _) (Real.exp_pos _).le
  have hM1 : ‖kumM1 b s‖ ≤ ‖b‖ * kumF s + 4 * ‖b‖ ^ 2 * kumW b s * kumF s := by
    have h1 : ‖kumM1 b s‖ ≤ ‖kumM1 b s - b * (kumF s : ℂ)‖ + ‖b * (kumF s : ℂ)‖ := by
      calc ‖kumM1 b s‖ = ‖(kumM1 b s - b * (kumF s : ℂ)) + b * (kumF s : ℂ)‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hF0] at h1
    linarith
  have heF : Real.exp (-s) * kumF s ≤ 2 := by
    calc Real.exp (-s) * kumF s ≤ Real.exp (-s) * (2 * Real.exp s) :=
          mul_le_mul_of_nonneg_left (kumF_le_two_exp hs) (Real.exp_pos _).le
      _ = 2 * (Real.exp (-s) * Real.exp s) := by ring
      _ = 2 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hb2 : 4 * ‖b‖ ^ 2 * 2 ≤ 1 := by nlinarith [norm_nonneg b]
  have h1 : Real.exp (-s) * (‖b‖ * kumF s) ≤ 1 := by
    have : Real.exp (-s) * (‖b‖ * kumF s) = ‖b‖ * (Real.exp (-s) * kumF s) := by ring
    rw [this]; nlinarith [norm_nonneg b]
  have h2 : Real.exp (-s) * (4 * ‖b‖ ^ 2 * kumW b s * kumF s) ≤ kumW b s := by
    have : Real.exp (-s) * (4 * ‖b‖ ^ 2 * kumW b s * kumF s) =
        (4 * ‖b‖ ^ 2 * (Real.exp (-s) * kumF s)) * kumW b s := by ring
    rw [this]
    have hcoef : 4 * ‖b‖ ^ 2 * (Real.exp (-s) * kumF s) ≤ 1 := by
      calc 4 * ‖b‖ ^ 2 * (Real.exp (-s) * kumF s) ≤ 4 * ‖b‖ ^ 2 * 2 :=
            mul_le_mul_of_nonneg_left heF (by positivity)
        _ ≤ 1 := hb2
    calc _ ≤ 1 * kumW b s := mul_le_mul_of_nonneg_right hcoef hW0
      _ = kumW b s := one_mul _
  have h3 := mul_le_mul_of_nonneg_left hM1 (Real.exp_pos (-s)).le
  have hW := kumW_poly_bound hb hs
  linarith

/-- Cold polynomial bound for `serSol d a 0 (2ab - a) y` on `0 ≤ y ≤ 1` (`d > 0`, `a ≥ 1`, `|b| ≤ 1/4`). -/
lemma serSol_cold_poly_bound {d a : ℝ} {b : ℂ} (hd : 0 < d) (ha : 1 ≤ a) (hb : ‖b‖ ≤ 1 / 4)
    {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ‖serSol d a 0 (2 * (a : ℂ) * b - a) y‖ ≤ (2 + Real.exp 1 * (2 / d + 2) ^ 2) * a ^ 2 := by
  set s : ℝ := a * y ^ 2 / (2 * d) with hsdef
  have hs0 : 0 ≤ s := by positivity
  have htr := (serSol_kummer_transform hd a b y).1
  rw [serSol_kummer hd a b y] at htr
  rw [htr, norm_mul, Complex.norm_exp_ofReal]
  have hsle : s ≤ a / (2 * d) := by
    have hy2 : y ^ 2 ≤ 1 := by nlinarith
    rw [hsdef]
    have : a * y ^ 2 ≤ a * 1 := mul_le_mul_of_nonneg_left hy2 (by linarith)
    rw [mul_one] at this
    exact div_le_div_of_nonneg_right this (by positivity)
  have h4s : 4 * s + 2 ≤ (2 / d + 2) * a := by
    have h1 : 4 * s ≤ 2 / d * a := by
      have : 4 * (a / (2 * d)) = 2 / d * a := by field_simp; ring
      linarith
    linarith
  have h2a : 2 ≤ 2 * a ^ 2 := by nlinarith
  calc Real.exp (-s) * ‖kumM b s‖ ≤ 2 + Real.exp 1 * (4 * s + 2) ^ 2 := exp_neg_mul_kumM_le hb hs0
    _ ≤ 2 * a ^ 2 + Real.exp 1 * ((2 / d + 2) * a) ^ 2 := by gcongr
    _ = (2 + Real.exp 1 * (2 / d + 2) ^ 2) * a ^ 2 := by ring

/-- Cold polynomial bound for `serSol1 1 a 0 (2ab - a) y` on `0 ≤ y ≤ 1` (`a ≥ 1`, `|b| ≤ 1/4`). -/
lemma serSol1_cold_poly_bound {a : ℝ} {b : ℂ} (ha : 1 ≤ a) (hb : ‖b‖ ≤ 1 / 4)
    {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ‖serSol1 1 a 0 (2 * (a : ℂ) * b - a) y‖ ≤ (3 + 32 * Real.exp 1) * a ^ 3 := by
  set s : ℝ := a * y ^ 2 / 2 with hsdef
  have hs0 : 0 ≤ s := by positivity
  have htr := (serSol_kummer_transform one_pos a b y).2
  rw [serSol_kummer one_pos a b y, serSol1_kummer one_pos a b y] at htr
  simp only [mul_one, div_one] at htr
  rw [htr, ← mul_sub, norm_mul, norm_mul, Complex.norm_exp_ofReal, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h4s : 4 * s + 2 ≤ 4 * a := by
    have hy2 : y ^ 2 ≤ 1 := by nlinarith
    have : 4 * s = 2 * (a * y ^ 2) := by rw [hsdef]; ring
    nlinarith
  have hsub : Real.exp (-s) * ‖kumM1 b s - kumM b s‖ ≤ (3 + 32 * Real.exp 1) * a ^ 2 := by
    have h1 := exp_neg_mul_kumM1_le hb hs0
    have h2 := exp_neg_mul_kumM_le hb hs0
    have hsq : (4 * s + 2) ^ 2 ≤ 16 * a ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) h4s 2
      linarith [show (4 * a) ^ 2 = 16 * a ^ 2 by ring]
    have h3a : 3 ≤ 3 * a ^ 2 := by nlinarith
    calc Real.exp (-s) * ‖kumM1 b s - kumM b s‖ ≤
        Real.exp (-s) * (‖kumM1 b s‖ + ‖kumM b s‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.exp_pos _).le
      _ = Real.exp (-s) * ‖kumM1 b s‖ + Real.exp (-s) * ‖kumM b s‖ := by ring
      _ ≤ (1 + Real.exp 1 * (4 * s + 2) ^ 2) + (2 + Real.exp 1 * (4 * s + 2) ^ 2) :=
          add_le_add h1 h2
      _ = 3 + 2 * Real.exp 1 * (4 * s + 2) ^ 2 := by ring
      _ ≤ 3 * a ^ 2 + 2 * Real.exp 1 * (16 * a ^ 2) := by
          have := Real.exp_pos 1; nlinarith
      _ = (3 + 32 * Real.exp 1) * a ^ 2 := by ring
  have hay : a * y ≤ a := by nlinarith
  calc Real.exp (-s) * (a * y * ‖kumM1 b s - kumM b s‖) =
      (a * y) * (Real.exp (-s) * ‖kumM1 b s - kumM b s‖) := by ring
    _ ≤ a * ((3 + 32 * Real.exp 1) * a ^ 2) :=
        mul_le_mul hay hsub (by positivity) (by linarith)
    _ = (3 + 32 * Real.exp 1) * a ^ 3 := by ring

/-! ### Section 7: Milestone M3 — the three-region frame kernel bound (`burnlowv4:framekernel`) -/

/-- The physical resolvent kernel `Γ(x, y) = -H(min x y) Y∞(max x y) m(y) / W` against Lebesgue
measure, with `b = z / (2a)`. -/
noncomputable def physGamma (a : ℝ) (z : ℂ) (x y : ℝ) : ℂ :=
  let b : ℂ := z / (2 * (a : ℂ));
  -(evenH a b (min x y) * recY a b (max x y) * (gaussWeight a y : ℂ) / wronskian a b 1)

/-- The free frame kernel `𝓕_z(x, y) = ((1 - ν)z - μ) Γ(x, y) - (1 - ν)a ∂_y[y Γ(x, y)]`,
defined via the derivative in `y` of `y Γ(x, y)`. -/
noncomputable def frameKernel (a ν μ : ℝ) (z : ℂ) (x y : ℝ) : ℂ :=
  ((1 - (ν : ℂ)) * z - (μ : ℂ)) * physGamma a z x y -
    (1 - (ν : ℂ)) * (a : ℂ) * deriv (fun t : ℝ => (t : ℂ) * physGamma a z x t) y

lemma physGamma_of_le (a : ℝ) (z : ℂ) {x y : ℝ} (h : y ≤ x) :
    physGamma a z x y =
      -(recY a (z / (2 * (a : ℂ))) x / wronskian a (z / (2 * (a : ℂ))) 1) *
        serSol 1 a 0 (2 * (a : ℂ) * (z / (2 * (a : ℂ))) - a) y := by
  unfold physGamma
  dsimp only
  rw [min_eq_right h, max_eq_left h]
  have hm := evenH_mul_gaussWeight a (z / (2 * (a : ℂ))) y
  calc -(evenH a (z / (2 * (a : ℂ))) y * recY a (z / (2 * (a : ℂ))) x * (gaussWeight a y : ℂ) /
        wronskian a (z / (2 * (a : ℂ))) 1) =
      -(recY a (z / (2 * (a : ℂ))) x / wronskian a (z / (2 * (a : ℂ))) 1) *
        (evenH a (z / (2 * (a : ℂ))) y * (gaussWeight a y : ℂ)) := by ring
    _ = _ := by rw [hm]

lemma physGamma_of_ge (a : ℝ) (z : ℂ) {x y : ℝ} (h : x ≤ y) :
    physGamma a z x y =
      -(evenH a (z / (2 * (a : ℂ))) x / wronskian a (z / (2 * (a : ℂ))) 1) *
        recG a (z / (2 * (a : ℂ))) y := by
  unfold physGamma
  dsimp only
  rw [min_eq_left h, max_eq_right h]
  have hm := recY_mul_gaussWeight a (z / (2 * (a : ℂ))) y
  calc -(evenH a (z / (2 * (a : ℂ))) x * recY a (z / (2 * (a : ℂ))) y * (gaussWeight a y : ℂ) /
        wronskian a (z / (2 * (a : ℂ))) 1) =
      -(evenH a (z / (2 * (a : ℂ))) x / wronskian a (z / (2 * (a : ℂ))) 1) *
        (recY a (z / (2 * (a : ℂ))) y * (gaussWeight a y : ℂ)) := by ring
    _ = _ := by rw [hm]

lemma physGamma_of_ge_exp (a : ℝ) (z : ℂ) {x y : ℝ} (h : x ≤ y) :
    physGamma a z x y =
      -(serSol 1 a 0 (2 * (a : ℂ) * (z / (2 * (a : ℂ))) - a) x *
          recY a (z / (2 * (a : ℂ))) y / wronskian a (z / (2 * (a : ℂ))) 1) *
        (Real.exp (-(a * (y ^ 2 - x ^ 2) / 2)) : ℂ) := by
  unfold physGamma
  dsimp only
  rw [min_eq_left h, max_eq_right h]
  unfold evenH gaussWeight
  have hexp : (Real.exp (a * x ^ 2 / 2) : ℂ) * (Real.exp (-(a * y ^ 2 / 2)) : ℂ) =
      (Real.exp (-(a * (y ^ 2 - x ^ 2) / 2)) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    congr 2; ring
  calc -((Real.exp (a * x ^ 2 / 2) : ℂ) *
          serSol 1 a 0 (2 * (a : ℂ) * (z / (2 * (a : ℂ))) - a) x *
          recY a (z / (2 * (a : ℂ))) y * (Real.exp (-(a * y ^ 2 / 2)) : ℂ) /
          wronskian a (z / (2 * (a : ℂ))) 1) =
      -(serSol 1 a 0 (2 * (a : ℂ) * (z / (2 * (a : ℂ))) - a) x *
          recY a (z / (2 * (a : ℂ))) y / wronskian a (z / (2 * (a : ℂ))) 1) *
        ((Real.exp (a * x ^ 2 / 2) : ℂ) * (Real.exp (-(a * y ^ 2 / 2)) : ℂ)) := by ring
    _ = _ := by rw [hexp]

lemma hasDerivAt_mul_physGamma_of_lt (a : ℝ) (z : ℂ) {x y : ℝ} (hyx : y < x) :
    HasDerivAt (fun t : ℝ => (t : ℂ) * physGamma a z x t)
      (-(recY a (z / (2 * (a : ℂ))) x / wronskian a (z / (2 * (a : ℂ))) 1) *
        (serSol 1 a 0 (2 * (a : ℂ) * (z / (2 * (a : ℂ))) - a) y +
          (y : ℂ) * serSol1 1 a 0 (2 * (a : ℂ) * (z / (2 * (a : ℂ))) - a) y)) y := by
  set b : ℂ := z / (2 * (a : ℂ))
  have h1 : HasDerivAt (fun t : ℝ => -(recY a b x / wronskian a b 1) *
      ((t : ℂ) * serSol 1 a 0 (2 * (a : ℂ) * b - a) t))
      (-(recY a b x / wronskian a b 1) *
        (serSol 1 a 0 (2 * (a : ℂ) * b - a) y +
          (y : ℂ) * serSol1 1 a 0 (2 * (a : ℂ) * b - a) y)) y := by
    have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 y := (hasDerivAt_id' y).ofReal_comp
    have hS := serSol_hasDerivAt one_pos a (p := 0) (by norm_num) (2 * (a : ℂ) * b - a) y
    refine ((ht.mul hS).const_mul _).congr_deriv ?_
    ring
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Iio.mem_nhds hyx] with t ht
  rw [physGamma_of_le a z ht.le]
  ring

lemma hasDerivAt_mul_physGamma_of_gt (a : ℝ) (z : ℂ) {x y : ℝ} (hxy : x < y) :
    HasDerivAt (fun t : ℝ => (t : ℂ) * physGamma a z x t)
      (-(evenH a (z / (2 * (a : ℂ))) x / wronskian a (z / (2 * (a : ℂ))) 1) *
        (recG a (z / (2 * (a : ℂ))) y +
          (y : ℂ) * recG1 a (z / (2 * (a : ℂ))) y)) y := by
  set b : ℂ := z / (2 * (a : ℂ))
  have h1 : HasDerivAt (fun t : ℝ => -(evenH a b x / wronskian a b 1) *
      ((t : ℂ) * recG a b t))
      (-(evenH a b x / wronskian a b 1) *
        (recG a b y + (y : ℂ) * recG1 a b y)) y := by
    have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 y := (hasDerivAt_id' y).ofReal_comp
    have hR := recG_hasDerivAt a b y
    refine ((ht.mul hR).const_mul _).congr_deriv ?_
    ring
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hxy] with t ht
  rw [physGamma_of_ge a z ht.le]
  ring

/-- At the diagonal `y = x` (`x ≠ 0`, `W ≠ 0`), `t ↦ t Γ(x, t)` has distinct left and right
derivatives (jumping by `x`), so its two-sided `deriv` vanishes and
`𝓕_z(x, x) = ((1 - ν)z - μ) Γ(x, x)`. -/
lemma frameKernel_diag (a ν μ : ℝ) (z : ℂ) {x : ℝ} (hx : x ≠ 0)
    (hW : wronskian a (z / (2 * (a : ℂ))) 1 ≠ 0) :
    frameKernel a ν μ z x x = ((1 - (ν : ℂ)) * z - (μ : ℂ)) * physGamma a z x x := by
  set b : ℂ := z / (2 * (a : ℂ)) with hbdef
  set L : ℂ := -(recY a b x / wronskian a b 1) *
    (serSol 1 a 0 (2 * (a : ℂ) * b - a) x +
      (x : ℂ) * serSol1 1 a 0 (2 * (a : ℂ) * b - a) x) with hLdef
  set R : ℂ := -(evenH a b x / wronskian a b 1) *
    (recG a b x + (x : ℂ) * recG1 a b x) with hRdef
  have hLeft : HasDerivWithinAt (fun t : ℝ => (t : ℂ) * physGamma a z x t) L (Iic x) x := by
    have h1 : HasDerivAt (fun t : ℝ => -(recY a b x / wronskian a b 1) *
        ((t : ℂ) * serSol 1 a 0 (2 * (a : ℂ) * b - a) t)) L x := by
      have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := (hasDerivAt_id' x).ofReal_comp
      have hS := serSol_hasDerivAt one_pos a (p := 0) (by norm_num) (2 * (a : ℂ) * b - a) x
      refine ((ht.mul hS).const_mul _).congr_deriv ?_
      rw [hLdef]; ring
    exact h1.hasDerivWithinAt.congr (fun t ht => by rw [physGamma_of_le a z ht]; ring)
      (by rw [physGamma_of_le a z le_rfl]; ring)
  have hRight : HasDerivWithinAt (fun t : ℝ => (t : ℂ) * physGamma a z x t) R (Ici x) x := by
    have h1 : HasDerivAt (fun t : ℝ => -(evenH a b x / wronskian a b 1) *
        ((t : ℂ) * recG a b t)) R x := by
      have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := (hasDerivAt_id' x).ofReal_comp
      have hR := recG_hasDerivAt a b x
      refine ((ht.mul hR).const_mul _).congr_deriv ?_
      rw [hRdef]; ring
    exact h1.hasDerivWithinAt.congr (fun t ht => by rw [physGamma_of_ge a z ht]; ring)
      (by rw [physGamma_of_ge a z le_rfl]; ring)
  have hW_eq : (Real.exp (a * x ^ 2 / 2) : ℂ) *
      (serSol 1 a 0 (2 * (a : ℂ) * b - a) x * recG1 a b x -
        serSol1 1 a 0 (2 * (a : ℂ) * b - a) x * recG a b x) = wronskian a b 1 := by
    rw [← wronskian_const a b x]
    unfold wronskian evenH evenH1 recY recY1
    have h1 : (gaussWeight a x : ℂ) * (Real.exp (a * x ^ 2 / 2) : ℂ) = 1 := by
      rw [mul_comm, gaussWeight_mul_exp_complex a x]
    linear_combination
      -(Real.exp (a * x ^ 2 / 2) : ℂ) *
        (serSol 1 a 0 (2 * (a : ℂ) * b - a) x * recG1 a b x -
          serSol1 1 a 0 (2 * (a : ℂ) * b - a) x * recG a b x) * h1
  have hjump : L - R = (x : ℂ) := by
    rw [hLdef, hRdef]
    unfold evenH recY
    have e : -((Real.exp (a * x ^ 2 / 2) : ℂ) * recG a b x / wronskian a b 1) *
        (serSol 1 a 0 (2 * (a : ℂ) * b - a) x +
          (x : ℂ) * serSol1 1 a 0 (2 * (a : ℂ) * b - a) x) -
        -((Real.exp (a * x ^ 2 / 2) : ℂ) * serSol 1 a 0 (2 * (a : ℂ) * b - a) x / wronskian a b 1) *
          (recG a b x + (x : ℂ) * recG1 a b x) =
        (x : ℂ) * ((Real.exp (a * x ^ 2 / 2) : ℂ) *
          (serSol 1 a 0 (2 * (a : ℂ) * b - a) x * recG1 a b x -
            serSol1 1 a 0 (2 * (a : ℂ) * b - a) x * recG a b x)) / wronskian a b 1 := by ring
    rw [e, hW_eq, mul_div_cancel_right₀ _ hW]
  have hnotdiff : ¬ DifferentiableAt ℝ (fun t : ℝ => (t : ℂ) * physGamma a z x t) x := by
    intro hdiff
    have hL' : L = deriv (fun t : ℝ => (t : ℂ) * physGamma a z x t) x :=
      (hLeft.derivWithin (uniqueDiffWithinAt_Iic x)).symm.trans
        (hdiff.derivWithin (uniqueDiffWithinAt_Iic x))
    have hR' : R = deriv (fun t : ℝ => (t : ℂ) * physGamma a z x t) x :=
      (hRight.derivWithin (uniqueDiffWithinAt_Ici x)).symm.trans
        (hdiff.derivWithin (uniqueDiffWithinAt_Ici x))
    have hLR : L = R := hL'.trans hR'.symm
    rw [hLR, sub_self] at hjump
    exact Complex.ofReal_ne_zero.mpr hx hjump.symm
  unfold frameKernel
  rw [deriv_zero_of_not_differentiableAt hnotdiff, mul_zero, sub_zero]

lemma frameKernel_of_lt (a ν μ : ℝ) (z : ℂ) {x y : ℝ} (hyx : y < x) :
    frameKernel a ν μ z x y =
      -(recY a (z / (2 * (a : ℂ))) x / wronskian a (z / (2 * (a : ℂ))) 1) *
        ((((1 - (ν : ℂ)) * z - (μ : ℂ) - (1 - (ν : ℂ)) * (a : ℂ)) *
            serSol 1 a 0 (2 * (a : ℂ) * (z / (2 * (a : ℂ))) - a) y) -
          (1 - (ν : ℂ)) * (a : ℂ) * (y : ℂ) *
            serSol1 1 a 0 (2 * (a : ℂ) * (z / (2 * (a : ℂ))) - a) y) := by
  unfold frameKernel
  rw [(hasDerivAt_mul_physGamma_of_lt a z hyx).deriv, physGamma_of_le a z hyx.le]
  ring

lemma frameKernel_of_lt_factored (a ν μ : ℝ) (z : ℂ) {x y : ℝ} (hyx : y < x)
    (hS : serSol 1 a 0 (2 * (a : ℂ) * (z / (2 * (a : ℂ))) - a) y ≠ 0) :
    frameKernel a ν μ z x y = physGamma a z x y *
      (((1 - (ν : ℂ)) * z - (μ : ℂ)) - (1 - (ν : ℂ)) * (a : ℂ) *
        (1 + (y : ℂ) * (serSol1 1 a 0 (2 * (a : ℂ) * (z / (2 * (a : ℂ))) - a) y /
          serSol 1 a 0 (2 * (a : ℂ) * (z / (2 * (a : ℂ))) - a) y))) := by
  rw [frameKernel_of_lt a ν μ z hyx, physGamma_of_le a z hyx.le]
  generalize serSol 1 a 0 (2 * (a : ℂ) * (z / (2 * (a : ℂ))) - a) y = S at hS ⊢
  generalize serSol1 1 a 0 (2 * (a : ℂ) * (z / (2 * (a : ℂ))) - a) y = S1
  field_simp
  ring

lemma frameKernel_of_gt_factored (a ν μ : ℝ) (z : ℂ) {x y : ℝ} (hxy : x < y)
    (hY : recY a (z / (2 * (a : ℂ))) y ≠ 0) :
    frameKernel a ν μ z x y = physGamma a z x y *
      (((1 - (ν : ℂ)) * z - (μ : ℂ)) - (1 - (ν : ℂ)) * (a : ℂ) *
        (1 + (y : ℂ) * (recY1 a (z / (2 * (a : ℂ))) y / recY a (z / (2 * (a : ℂ))) y) -
          ((a * y ^ 2 : ℝ) : ℂ))) := by
  set b : ℂ := z / (2 * (a : ℂ)) with hbdef
  have hGnz : recG a b y ≠ 0 := (recY_ne_zero_iff a b y).mp hY
  have hlog := recY1_div_recY a b hGnz
  have hG1 : recG1 a b y = (recY1 a b y / recY a b y - ((a * y : ℝ) : ℂ)) * recG a b y := by
    field_simp [hGnz] at hlog ⊢
    linear_combination -hlog
  unfold frameKernel
  rw [(hasDerivAt_mul_physGamma_of_gt a z hxy).deriv, physGamma_of_ge a z hxy.le]
  rw [← hbdef, hG1]
  push_cast
  ring

/-- Exact cancellation of powers of `a` in the product `|H m(t₁)| · |Y∞(t₂)| / |W|`. -/
lemma rpow_kernel_cancel {a t₁ t₂ r : ℝ} (ha : 0 < a) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    (Real.sqrt a * t₁) ^ (2 * r - 1) * (a * t₂ ^ 2 / 2) ^ (-r) / Real.sqrt a =
      (2 : ℝ) ^ r * (t₁ / t₂) ^ (2 * r) / (a * t₁) := by
  have hsq : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have h1 : (Real.sqrt a * t₁) ^ (2 * r - 1) =
      (a ^ r / Real.sqrt a) * (t₁ ^ (2 * r) / t₁) := by
    rw [Real.mul_rpow hsq.le ht₁.le, Real.rpow_sub hsq, Real.rpow_sub ht₁,
      Real.rpow_one, Real.rpow_one, Real.sqrt_eq_rpow, ← Real.rpow_mul ha.le]
    congr 3; ring
  have h2 : (a * t₂ ^ 2 / 2) ^ (-r) = a ^ (-r) * (2 : ℝ) ^ r * t₂ ^ (-(2 * r)) := by
    have e : a * t₂ ^ 2 / 2 = (a / 2) * t₂ ^ 2 := by ring
    rw [e, Real.mul_rpow (by positivity) (by positivity), Real.div_rpow ha.le two_pos.le,
      div_eq_mul_inv, ← Real.rpow_neg two_pos.le, neg_neg,
      show t₂ ^ 2 = t₂ ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul ht₂.le]
    congr 2; ring
  have ha_cancel : a ^ r * a ^ (-r) = 1 := by
    rw [← Real.rpow_add ha, add_neg_cancel, Real.rpow_zero]
  have hsq2 : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha.le
  have ht_ratio : t₁ ^ (2 * r) * t₂ ^ (-(2 * r)) = (t₁ / t₂) ^ (2 * r) := by
    rw [Real.rpow_neg ht₂.le, ← div_eq_mul_inv, Real.div_rpow ht₁.le ht₂.le]
  rw [h1, h2]
  calc a ^ r / Real.sqrt a * (t₁ ^ (2 * r) / t₁) * (a ^ (-r) * (2 : ℝ) ^ r * t₂ ^ (-(2 * r))) /
        Real.sqrt a =
      (a ^ r * a ^ (-r)) * (2 : ℝ) ^ r * (t₁ ^ (2 * r) * t₂ ^ (-(2 * r))) /
        ((Real.sqrt a * Real.sqrt a) * t₁) := by ring
    _ = (2 : ℝ) ^ r * (t₁ / t₂) ^ (2 * r) / (a * t₁) := by
        rw [ha_cancel, one_mul, ht_ratio, hsq2]

/-- Region 1 (`0 ≤ y ≤ 1/2`) pointwise bound for `frameKernel`. -/
lemma m3_region1_bound {a ν μ ρ cW x y : ℝ} {z : ℂ}
    (ha_ge1 : 1 ≤ a) (hρ : ρ ≤ 1 / 32) (hcW : 0 < cW)
    (hz : ‖z‖ = ρ * a) (hν : ν ∈ Icc (1 / 2 : ℝ) 1) (hμ : μ ∈ Icc (0 : ℝ) 1)
    (hx : x ∈ Icc (3 / 4 : ℝ) (5 / 4)) (hy0 : 0 ≤ y) (hyhalf : y ≤ 1 / 2)
    (hW_lo : cW * Real.sqrt a ≤ ‖wronskian a (z / (2 * (a : ℂ))) 1‖)
    (hYx_hi : ‖recY a (z / (2 * (a : ℂ))) x‖ ≤
      Real.exp 1 * (a * x ^ 2 / 2) ^ (-(z / (2 * (a : ℂ))).re)) :
    ‖frameKernel a ν μ z x y‖ ≤
      (4 * Real.exp 1 / cW * (7 + 64 * Real.exp 1)) * a ^ 4 := by
  have ha0 : 0 < a := by linarith
  have hyx : y < x := by linarith [hx.1]
  have hy1 : y ≤ 1 := by linarith
  set b : ℂ := z / (2 * (a : ℂ)) with hbdef
  have hbnorm : ‖b‖ = ρ / 2 := by
    rw [hbdef, norm_div, norm_mul, hz, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2]; field_simp
  have hb_quarter : ‖b‖ ≤ 1 / 4 := by linarith
  have hbre_abs : |b.re| ≤ 1 / 64 := by
    have := (Complex.abs_re_le_norm b).trans hbnorm.le
    linarith
  have hbre_lo : -(1 / 64 : ℝ) ≤ b.re := (abs_le.mp hbre_abs).1
  have hbre_hi : b.re ≤ 1 / 64 := (abs_le.mp hbre_abs).2
  have h1ν_norm : ‖(1 : ℂ) - (ν : ℂ)‖ = 1 - ν := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [hν.2])]
  have h1ν_le : 1 - ν ≤ 1 / 2 := by linarith [hν.1]
  have h1ν_nn : 0 ≤ 1 - ν := by linarith [hν.2]
  have hμ_norm : ‖(μ : ℂ)‖ = μ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ.1]
  rw [frameKernel_of_lt a ν μ z hyx, ← hbdef, norm_mul, norm_neg, norm_div]
  have hpow_x : (a * x ^ 2 / 2) ^ (-b.re) ≤ 4 * Real.sqrt a := by
    have hsplit : (a * x ^ 2 / 2) ^ (-b.re) = a ^ (-b.re) * (x ^ 2 / 2) ^ (-b.re) := by
      rw [show a * x ^ 2 / 2 = a * (x ^ 2 / 2) by ring, Real.mul_rpow ha0.le (by positivity)]
    rw [hsplit]
    have ha_pow : a ^ (-b.re) ≤ Real.sqrt a := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le ha_ge1 (by linarith)
    have hx2_lo : (1 / 4 : ℝ) ≤ x ^ 2 / 2 := by nlinarith [hx.1]
    have hx2_hi : x ^ 2 / 2 ≤ 1 := by nlinarith [hx.2]
    have hx_pow : (x ^ 2 / 2) ^ (-b.re) ≤ 4 := by
      rcases le_or_gt 0 (-b.re) with hnn | hneg
      · calc (x ^ 2 / 2) ^ (-b.re) ≤ (1 : ℝ) ^ (-b.re) :=
              Real.rpow_le_rpow (by positivity) hx2_hi hnn
          _ = 1 := Real.one_rpow _
          _ ≤ 4 := by norm_num
      · have hinv : (x ^ 2 / 2)⁻¹ ≤ 4 := by
          rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
        calc (x ^ 2 / 2) ^ (-b.re) = ((x ^ 2 / 2)⁻¹) ^ b.re := by
              rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
          _ ≤ (4 : ℝ) ^ b.re := Real.rpow_le_rpow (by positivity) hinv (by linarith)
          _ ≤ (4 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 4 := Real.rpow_one 4
    have := mul_le_mul ha_pow hx_pow (Real.rpow_pos_of_pos (by positivity) _).le (Real.sqrt_nonneg a)
    linarith
  have hpref : ‖recY a b x‖ / ‖wronskian a b 1‖ ≤ 4 * Real.exp 1 / cW := by
    have hsqp : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
    calc ‖recY a b x‖ / ‖wronskian a b 1‖ ≤
        (Real.exp 1 * (4 * Real.sqrt a)) / (cW * Real.sqrt a) :=
          div_le_div₀ (by positivity)
            (hYx_hi.trans (mul_le_mul_of_nonneg_left hpow_x (Real.exp_pos _).le))
            (by positivity) hW_lo
      _ = 4 * Real.exp 1 / cW := by field_simp
  have hS0 : ‖serSol 1 a 0 (2 * (a : ℂ) * b - a) y‖ ≤ (2 + 16 * Real.exp 1) * a ^ 2 := by
    have h := serSol_cold_poly_bound one_pos ha_ge1 hb_quarter hy0 hy1
    have e : (2 + Real.exp 1 * (2 / (1 : ℝ) + 2) ^ 2) * a ^ 2 = (2 + 16 * Real.exp 1) * a ^ 2 := by
      ring
    rwa [e] at h
  have hS1 : ‖serSol1 1 a 0 (2 * (a : ℂ) * b - a) y‖ ≤ (3 + 32 * Real.exp 1) * a ^ 3 :=
    serSol1_cold_poly_bound ha_ge1 hb_quarter hy0 hy1
  have hlin_coef : ‖(1 - (ν : ℂ)) * z - (μ : ℂ)‖ ≤ 2 * a := by
    calc _ ≤ ‖(1 - (ν : ℂ)) * z‖ + ‖(μ : ℂ)‖ := norm_sub_le _ _
      _ = (1 - ν) * (ρ * a) + μ := by rw [norm_mul, h1ν_norm, hz, hμ_norm]
      _ ≤ 2 * a := by
          have : (1 - ν) * ρ ≤ 1 := by nlinarith
          have : (1 - ν) * (ρ * a) ≤ 1 * a := by
            have := mul_le_mul_of_nonneg_right this ha0.le
            linarith [show (1 - ν) * ρ * a = (1 - ν) * (ρ * a) by ring]
          linarith [hμ.2]
  have hcoef1 : ‖(1 - (ν : ℂ)) * z - (μ : ℂ) - (1 - (ν : ℂ)) * (a : ℂ)‖ ≤ 3 * a := by
    calc _ ≤ ‖(1 - (ν : ℂ)) * z - (μ : ℂ)‖ + ‖(1 - (ν : ℂ)) * (a : ℂ)‖ := norm_sub_le _ _
      _ ≤ 2 * a + (1 - ν) * a := by
          rw [norm_mul, h1ν_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]; linarith
      _ ≤ 3 * a := by nlinarith
  have hcoef2 : ‖(1 - (ν : ℂ)) * (a : ℂ) * (y : ℂ)‖ ≤ a / 4 := by
    rw [norm_mul, norm_mul, h1ν_norm, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos ha0, abs_of_nonneg hy0]
    have h1 : (1 - ν) * y ≤ 1 / 4 := by nlinarith
    have := mul_le_mul_of_nonneg_left h1 ha0.le
    linarith [show a * ((1 - ν) * y) = (1 - ν) * a * y by ring]
  have ha34 : a ^ 3 ≤ a ^ 4 := by
    have := mul_le_mul_of_nonneg_left ha_ge1 (pow_nonneg ha0.le 3)
    linarith [show a ^ 3 * a = a ^ 4 by ring]
  have hterm1 : ‖((1 - (ν : ℂ)) * z - (μ : ℂ) - (1 - (ν : ℂ)) * (a : ℂ)) *
      serSol 1 a 0 (2 * (a : ℂ) * b - a) y‖ ≤ (6 + 48 * Real.exp 1) * a ^ 4 := by
    rw [norm_mul]
    calc _ ≤ (3 * a) * ((2 + 16 * Real.exp 1) * a ^ 2) :=
          mul_le_mul hcoef1 hS0 (norm_nonneg _) (by positivity)
      _ = (6 + 48 * Real.exp 1) * a ^ 3 := by ring
      _ ≤ (6 + 48 * Real.exp 1) * a ^ 4 := by
          exact mul_le_mul_of_nonneg_left ha34 (by positivity)
  have hterm2 : ‖(1 - (ν : ℂ)) * (a : ℂ) * (y : ℂ) *
      serSol1 1 a 0 (2 * (a : ℂ) * b - a) y‖ ≤ (1 + 8 * Real.exp 1) * a ^ 4 := by
    rw [norm_mul]
    calc _ ≤ (a / 4) * ((3 + 32 * Real.exp 1) * a ^ 3) :=
          mul_le_mul hcoef2 hS1 (norm_nonneg _) (by positivity)
      _ = (3 / 4 + 8 * Real.exp 1) * a ^ 4 := by ring
      _ ≤ (1 + 8 * Real.exp 1) * a ^ 4 := by
          exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg ha0.le 4)
  have hbr : ‖((1 - (ν : ℂ)) * z - (μ : ℂ) - (1 - (ν : ℂ)) * (a : ℂ)) *
        serSol 1 a 0 (2 * (a : ℂ) * b - a) y -
      (1 - (ν : ℂ)) * (a : ℂ) * (y : ℂ) * serSol1 1 a 0 (2 * (a : ℂ) * b - a) y‖ ≤
      (7 + 64 * Real.exp 1) * a ^ 4 := by
    calc _ ≤ _ := norm_sub_le _ _
      _ ≤ (6 + 48 * Real.exp 1) * a ^ 4 + (1 + 8 * Real.exp 1) * a ^ 4 :=
          add_le_add hterm1 hterm2
      _ = (7 + 56 * Real.exp 1) * a ^ 4 := by ring
      _ ≤ (7 + 64 * Real.exp 1) * a ^ 4 := by
          exact mul_le_mul_of_nonneg_right (by linarith [Real.exp_pos 1]) (pow_nonneg ha0.le 4)
  calc ‖recY a b x‖ / ‖wronskian a b 1‖ * _ ≤
      (4 * Real.exp 1 / cW) * ((7 + 64 * Real.exp 1) * a ^ 4) :=
        mul_le_mul hpref hbr (norm_nonneg _) (by positivity)
    _ = (4 * Real.exp 1 / cW * (7 + 64 * Real.exp 1)) * a ^ 4 := by ring

/-- Region 2 (`1/2 ≤ y ≤ x`) pointwise bound for `frameKernel`. -/
lemma m3_region2_bound {a ν μ ρ cW CH CM x y : ℝ} {z : ℂ}
    (ha_ge1 : 1 ≤ a) (hρ : ρ ≤ 1 / 32) (hcW : 0 < cW) (hCH : 0 < CH) (hCM : 0 < CM)
    (hz : ‖z‖ = ρ * a) (hν : ν ∈ Icc (1 / 2 : ℝ) 1) (hμ : μ ∈ Icc (0 : ℝ) 1)
    (hx : x ∈ Icc (3 / 4 : ℝ) (5 / 4)) (hyhalf : 1 / 2 ≤ y) (hyx : y ≤ x)
    (hW_lo : cW * Real.sqrt a ≤ ‖wronskian a (z / (2 * (a : ℂ))) 1‖)
    (hYx_hi : ‖recY a (z / (2 * (a : ℂ))) x‖ ≤
      Real.exp 1 * (a * x ^ 2 / 2) ^ (-(z / (2 * (a : ℂ))).re))
    (hSnz : serSol 1 a 0 (2 * (a : ℂ) * (z / (2 * (a : ℂ))) - a) y ≠ 0)
    (hShi : ‖serSol 1 a 0 (2 * (a : ℂ) * (z / (2 * (a : ℂ))) - a) y‖ ≤
      CH * (Real.sqrt a * y) ^ (2 * (z / (2 * (a : ℂ))).re - 1))
    (hHlog : ‖serSol1 1 a 0 (2 * (a : ℂ) * (z / (2 * (a : ℂ))) - a) y /
      serSol 1 a 0 (2 * (a : ℂ) * (z / (2 * (a : ℂ))) - a) y -
      (2 * (z / (2 * (a : ℂ))) - 1) / (y : ℂ)‖ ≤ CM / (a * y ^ 3)) :
    ‖frameKernel a ν μ z x y‖ ≤ (3 + 4 * CM) * (16 * CH * Real.exp 1 / cW) := by
  have ha0 : 0 < a := by linarith
  have hx0 : 0 < x := by linarith [hx.1]
  have hy0 : 0 < y := by linarith
  set b : ℂ := z / (2 * (a : ℂ)) with hbdef
  have hbnorm : ‖b‖ = ρ / 2 := by
    rw [hbdef, norm_div, norm_mul, hz, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2]; field_simp
  have hbre_abs : |b.re| ≤ 1 / 64 := by
    have := (Complex.abs_re_le_norm b).trans hbnorm.le
    linarith
  have hbre_lo : -(1 / 64 : ℝ) ≤ b.re := (abs_le.mp hbre_abs).1
  have hbre_hi : b.re ≤ 1 / 64 := (abs_le.mp hbre_abs).2
  have h2b_le : (2 : ℝ) ^ b.re ≤ 2 := by
    calc (2 : ℝ) ^ b.re ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := Real.rpow_one 2
  have h1ν_norm : ‖(1 : ℂ) - (ν : ℂ)‖ = 1 - ν := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [hν.2])]
  have h1ν_le : 1 - ν ≤ 1 / 2 := by linarith [hν.1]
  have h1ν_nn : 0 ≤ 1 - ν := by linarith [hν.2]
  have hμ_norm : ‖(μ : ℂ)‖ = μ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ.1]
  have hlin_coef : ‖(1 - (ν : ℂ)) * z - (μ : ℂ)‖ ≤ 2 * a := by
    calc _ ≤ ‖(1 - (ν : ℂ)) * z‖ + ‖(μ : ℂ)‖ := norm_sub_le _ _
      _ = (1 - ν) * (ρ * a) + μ := by rw [norm_mul, h1ν_norm, hz, hμ_norm]
      _ ≤ 2 * a := by
          have : (1 - ν) * ρ ≤ 1 := by nlinarith
          have := mul_le_mul_of_nonneg_right this ha0.le
          linarith [hμ.2, show (1 - ν) * ρ * a = (1 - ν) * (ρ * a) by ring]
  have hW_nz : wronskian a b 1 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hW_lo)
  set CΓ : ℝ := 16 * CH * Real.exp 1 / cW with hCΓdef
  have hCΓ0 : 0 < CΓ := by rw [hCΓdef]; positivity
  have hGam : ‖physGamma a z x y‖ ≤ CΓ / a := by
    rw [physGamma_of_le a z hyx, ← hbdef, norm_mul, norm_neg, norm_div]
    have hyx_pow : (y / x) ^ (2 * b.re) ≤ 4 := by
      have hle1 : y / x ≤ 1 := (div_le_one hx0).mpr hyx
      rcases le_or_gt 0 (2 * b.re) with hnn | hneg
      · calc (y / x) ^ (2 * b.re) ≤ (1 : ℝ) ^ (2 * b.re) :=
              Real.rpow_le_rpow (by positivity) hle1 hnn
          _ = 1 := Real.one_rpow _
          _ ≤ 4 := by norm_num
      · have hxy4 : x / y ≤ 4 := by rw [div_le_iff₀ hy0]; linarith [hx.2]
        calc (y / x) ^ (2 * b.re) = (x / y) ^ (-(2 * b.re)) := by
              rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
          _ ≤ (4 : ℝ) ^ (-(2 * b.re)) := Real.rpow_le_rpow (by positivity) hxy4 (by linarith)
          _ ≤ (4 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 4 := Real.rpow_one 4
    have hcancel := rpow_kernel_cancel (r := b.re) ha0 hy0 hx0
    have hnum : ‖recY a b x‖ * ‖serSol 1 a 0 (2 * (a : ℂ) * b - a) y‖ ≤
        (CH * Real.exp 1) * ((Real.sqrt a * y) ^ (2 * b.re - 1) * (a * x ^ 2 / 2) ^ (-b.re)) := by
      calc _ ≤ (Real.exp 1 * (a * x ^ 2 / 2) ^ (-b.re)) *
            (CH * (Real.sqrt a * y) ^ (2 * b.re - 1)) :=
            mul_le_mul hYx_hi hShi (norm_nonneg _) (by positivity)
        _ = _ := by ring
    calc ‖recY a b x‖ / ‖wronskian a b 1‖ * ‖serSol 1 a 0 (2 * (a : ℂ) * b - a) y‖ =
        (‖recY a b x‖ * ‖serSol 1 a 0 (2 * (a : ℂ) * b - a) y‖) / ‖wronskian a b 1‖ := by ring
      _ ≤ ((CH * Real.exp 1) * ((Real.sqrt a * y) ^ (2 * b.re - 1) * (a * x ^ 2 / 2) ^ (-b.re))) /
            (cW * Real.sqrt a) := div_le_div₀ (by positivity) hnum (by positivity) hW_lo
      _ = (CH * Real.exp 1 / cW) *
            ((Real.sqrt a * y) ^ (2 * b.re - 1) * (a * x ^ 2 / 2) ^ (-b.re) / Real.sqrt a) := by
          ring
      _ = (CH * Real.exp 1 / cW) * ((2 : ℝ) ^ b.re * (y / x) ^ (2 * b.re) / (a * y)) := by
          rw [hcancel]
      _ ≤ (CH * Real.exp 1 / cW) * (2 * 4 / (a * (1 / 2))) := by gcongr
      _ = CΓ / a := by rw [hCΓdef]; field_simp; ring
  rcases eq_or_lt_of_le hyx with rfl | hlt
  · rw [frameKernel_diag a ν μ z hx0.ne' (by rwa [← hbdef]), norm_mul]
    calc ‖(1 - (ν : ℂ)) * z - (μ : ℂ)‖ * ‖physGamma a z y y‖ ≤
        (2 * a) * (CΓ / a) := mul_le_mul hlin_coef hGam (norm_nonneg _) (by positivity)
      _ = 2 * CΓ := by field_simp
      _ ≤ (3 + 4 * CM) * CΓ := mul_le_mul_of_nonneg_right (by linarith) hCΓ0.le
  · rw [frameKernel_of_lt_factored a ν μ z hlt (by rwa [← hbdef]), ← hbdef, norm_mul]
    have h1y : ‖(1 : ℂ) + (y : ℂ) * (serSol1 1 a 0 (2 * (a : ℂ) * b - a) y /
        serSol 1 a 0 (2 * (a : ℂ) * b - a) y)‖ ≤ 1 + 4 * CM := by
      have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy0.ne'
      have e : (1 : ℂ) + (y : ℂ) * (serSol1 1 a 0 (2 * (a : ℂ) * b - a) y /
          serSol 1 a 0 (2 * (a : ℂ) * b - a) y) =
          2 * b + (y : ℂ) * (serSol1 1 a 0 (2 * (a : ℂ) * b - a) y /
            serSol 1 a 0 (2 * (a : ℂ) * b - a) y - (2 * b - 1) / (y : ℂ)) := by
        field_simp; ring
      rw [e]
      have h2b : ‖2 * b‖ ≤ 1 := by rw [norm_mul, hbnorm]; norm_num; linarith
      have hy_err : ‖(y : ℂ) * (serSol1 1 a 0 (2 * (a : ℂ) * b - a) y /
          serSol 1 a 0 (2 * (a : ℂ) * b - a) y - (2 * b - 1) / (y : ℂ))‖ ≤ 4 * CM := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy0]
        calc y * ‖serSol1 1 a 0 (2 * (a : ℂ) * b - a) y /
              serSol 1 a 0 (2 * (a : ℂ) * b - a) y - (2 * b - 1) / (y : ℂ)‖ ≤
            y * (CM / (a * y ^ 3)) := mul_le_mul_of_nonneg_left hHlog hy0.le
          _ = CM / (a * y ^ 2) := by field_simp
          _ ≤ 4 * CM := by
              rw [div_le_iff₀ (by positivity)]
              have hy2 : 1 / 4 ≤ y ^ 2 := by nlinarith
              have hay2 : 1 / 4 ≤ a * y ^ 2 := by nlinarith
              nlinarith
      exact (norm_add_le _ _).trans (add_le_add h2b hy_err)
    have hbr : ‖((1 - (ν : ℂ)) * z - (μ : ℂ)) - (1 - (ν : ℂ)) * (a : ℂ) *
        (1 + (y : ℂ) * (serSol1 1 a 0 (2 * (a : ℂ) * b - a) y /
          serSol 1 a 0 (2 * (a : ℂ) * b - a) y))‖ ≤ (3 + 4 * CM) * a := by
      calc _ ≤ ‖(1 - (ν : ℂ)) * z - (μ : ℂ)‖ +
          ‖(1 - (ν : ℂ)) * (a : ℂ) * (1 + (y : ℂ) * (serSol1 1 a 0 (2 * (a : ℂ) * b - a) y /
            serSol 1 a 0 (2 * (a : ℂ) * b - a) y))‖ := norm_sub_le _ _
        _ ≤ 2 * a + (1 - ν) * a * (1 + 4 * CM) := by
            rw [norm_mul, norm_mul, h1ν_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
            gcongr
        _ ≤ 2 * a + 1 * a * (1 + 4 * CM) := by
            have : 0 ≤ a * (1 + 4 * CM) := by positivity
            have : (1 - ν) * (a * (1 + 4 * CM)) ≤ 1 * (a * (1 + 4 * CM)) :=
              mul_le_mul_of_nonneg_right (by linarith) this
            linarith
        _ = (3 + 4 * CM) * a := by ring
    calc ‖physGamma a z x y‖ * _ ≤ (CΓ / a) * ((3 + 4 * CM) * a) :=
          mul_le_mul hGam hbr (norm_nonneg _) (by positivity)
      _ = (3 + 4 * CM) * CΓ := by field_simp

set_option maxHeartbeats 600000 in
/-- Region 3 (`x ≤ y`) pointwise bound for `frameKernel`. -/
lemma m3_region3_bound {a ν μ ρ cW CH CM x y : ℝ} {z : ℂ}
    (ha_ge1 : 1 ≤ a) (hρ : ρ ≤ 1 / 32) (hcW : 0 < cW) (hCH : 0 < CH) (hCM : 0 < CM)
    (hz : ‖z‖ = ρ * a) (hν : ν ∈ Icc (1 / 2 : ℝ) 1) (hμ : μ ∈ Icc (0 : ℝ) 1)
    (hx : x ∈ Icc (3 / 4 : ℝ) (5 / 4)) (hxy : x ≤ y)
    (hW_lo : cW * Real.sqrt a ≤ ‖wronskian a (z / (2 * (a : ℂ))) 1‖)
    (hSxi : ‖serSol 1 a 0 (2 * (a : ℂ) * (z / (2 * (a : ℂ))) - a) x‖ ≤
      CH * (Real.sqrt a * x) ^ (2 * (z / (2 * (a : ℂ))).re - 1))
    (hYnz : recY a (z / (2 * (a : ℂ))) y ≠ 0)
    (hYy_hi : ‖recY a (z / (2 * (a : ℂ))) y‖ ≤
      Real.exp 1 * (a * y ^ 2 / 2) ^ (-(z / (2 * (a : ℂ))).re))
    (hYlog : ‖recY1 a (z / (2 * (a : ℂ))) y / recY a (z / (2 * (a : ℂ))) y +
      2 * (z / (2 * (a : ℂ))) / (y : ℂ)‖ ≤ CM / (a * y ^ 3)) :
    ‖frameKernel a ν μ z x y‖ ≤
      ((8 * CH * Real.exp 1 / cW) * (5 + 4 * CM)) * a * (1 + y) ^ 3 *
        Real.exp (-(a * (y ^ 2 - x ^ 2) / 2)) := by
  have ha0 : 0 < a := by linarith
  have hx0 : 0 < x := by linarith [hx.1]
  have hy_half : (1 / 2 : ℝ) ≤ y := by linarith [hx.1]
  have hy0 : 0 < y := by linarith
  set b : ℂ := z / (2 * (a : ℂ)) with hbdef
  have hbnorm : ‖b‖ = ρ / 2 := by
    rw [hbdef, norm_div, norm_mul, hz, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2]; field_simp
  have hbre_abs : |b.re| ≤ 1 / 64 := by
    have := (Complex.abs_re_le_norm b).trans hbnorm.le
    linarith
  have hbre_lo : -(1 / 64 : ℝ) ≤ b.re := (abs_le.mp hbre_abs).1
  have hbre_hi : b.re ≤ 1 / 64 := (abs_le.mp hbre_abs).2
  have h2b_le : (2 : ℝ) ^ b.re ≤ 2 := by
    calc (2 : ℝ) ^ b.re ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := Real.rpow_one 2
  have h1ν_norm : ‖(1 : ℂ) - (ν : ℂ)‖ = 1 - ν := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [hν.2])]
  have h1ν_le : 1 - ν ≤ 1 / 2 := by linarith [hν.1]
  have h1ν_nn : 0 ≤ 1 - ν := by linarith [hν.2]
  have hμ_norm : ‖(μ : ℂ)‖ = μ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ.1]
  have hlin_coef : ‖(1 - (ν : ℂ)) * z - (μ : ℂ)‖ ≤ 2 * a := by
    calc _ ≤ ‖(1 - (ν : ℂ)) * z‖ + ‖(μ : ℂ)‖ := norm_sub_le _ _
      _ = (1 - ν) * (ρ * a) + μ := by rw [norm_mul, h1ν_norm, hz, hμ_norm]
      _ ≤ 2 * a := by
          have : (1 - ν) * ρ ≤ 1 := by nlinarith
          have := mul_le_mul_of_nonneg_right this ha0.le
          linarith [hμ.2, show (1 - ν) * ρ * a = (1 - ν) * (ρ * a) by ring]
  have hW_nz : wronskian a b 1 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hW_lo)
  have hGam : ‖physGamma a z x y‖ ≤
      (8 * CH * Real.exp 1 / cW) / a * (1 + y) * Real.exp (-(a * (y ^ 2 - x ^ 2) / 2)) := by
    rw [physGamma_of_ge_exp a z hxy, ← hbdef, norm_mul, norm_neg, norm_div, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hxy_pow : (x / y) ^ (2 * b.re) ≤ 2 * (1 + y) := by
      have hle1 : x / y ≤ 1 := (div_le_one hy0).mpr hxy
      rcases le_or_gt 0 (2 * b.re) with hnn | hneg
      · calc (x / y) ^ (2 * b.re) ≤ (1 : ℝ) ^ (2 * b.re) :=
              Real.rpow_le_rpow (by positivity) hle1 hnn
          _ = 1 := Real.one_rpow _
          _ ≤ 2 * (1 + y) := by linarith
      · have hyx2 : y / x ≤ 2 * (1 + y) := by rw [div_le_iff₀ hx0]; nlinarith [hx.1]
        calc (x / y) ^ (2 * b.re) = (y / x) ^ (-(2 * b.re)) := by
              rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
          _ ≤ (2 * (1 + y)) ^ (-(2 * b.re)) :=
              Real.rpow_le_rpow (by positivity) hyx2 (by linarith)
          _ ≤ (2 * (1 + y)) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ = 2 * (1 + y) := Real.rpow_one _
    have hcancel := rpow_kernel_cancel (r := b.re) ha0 hx0 hy0
    have hnum : ‖serSol 1 a 0 (2 * (a : ℂ) * b - a) x‖ * ‖recY a b y‖ ≤
        (CH * Real.exp 1) * ((Real.sqrt a * x) ^ (2 * b.re - 1) * (a * y ^ 2 / 2) ^ (-b.re)) := by
      calc _ ≤ (CH * (Real.sqrt a * x) ^ (2 * b.re - 1)) *
            (Real.exp 1 * (a * y ^ 2 / 2) ^ (-b.re)) :=
            mul_le_mul hSxi hYy_hi (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have hax : a * (1 / 2) ≤ a * x := mul_le_mul_of_nonneg_left (by linarith [hx.1]) ha0.le
    have hfrac : ‖serSol 1 a 0 (2 * (a : ℂ) * b - a) x‖ * ‖recY a b y‖ / ‖wronskian a b 1‖ ≤
        (8 * CH * Real.exp 1 / cW) / a * (1 + y) := by
      calc _ ≤ ((CH * Real.exp 1) *
            ((Real.sqrt a * x) ^ (2 * b.re - 1) * (a * y ^ 2 / 2) ^ (-b.re))) /
            (cW * Real.sqrt a) := div_le_div₀ (by positivity) hnum (by positivity) hW_lo
        _ = (CH * Real.exp 1 / cW) *
            ((Real.sqrt a * x) ^ (2 * b.re - 1) * (a * y ^ 2 / 2) ^ (-b.re) / Real.sqrt a) := by
            ring
        _ = (CH * Real.exp 1 / cW) * ((2 : ℝ) ^ b.re * (x / y) ^ (2 * b.re) / (a * x)) := by
            rw [hcancel]
        _ ≤ (CH * Real.exp 1 / cW) * (2 * (2 * (1 + y)) / (a * (1 / 2))) := by gcongr
        _ = (8 * CH * Real.exp 1 / cW) / a * (1 + y) := by field_simp; ring
    exact mul_le_mul_of_nonneg_right hfrac (Real.exp_pos _).le
  have h1y2 : 1 ≤ (1 + y) ^ 2 := by nlinarith
  have ha_sq : a ≤ a ^ 2 := by nlinarith
  rcases eq_or_lt_of_le hxy with rfl | hgt
  · rw [frameKernel_diag a ν μ z hx0.ne' (by rwa [← hbdef]), norm_mul]
    have hcoef : 2 * a ≤ (5 + 4 * CM) * a ^ 2 * (1 + x) ^ 2 := by
      have h1 : a ≤ a ^ 2 * (1 + x) ^ 2 :=
        ha_sq.trans (le_mul_of_one_le_right (sq_nonneg a) h1y2)
      calc 2 * a ≤ (5 + 4 * CM) * a := mul_le_mul_of_nonneg_right (by linarith) ha0.le
        _ ≤ (5 + 4 * CM) * (a ^ 2 * (1 + x) ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (5 + 4 * CM) * a ^ 2 * (1 + x) ^ 2 := by ring
    calc ‖(1 - (ν : ℂ)) * z - (μ : ℂ)‖ * ‖physGamma a z x x‖ ≤
        ((5 + 4 * CM) * a ^ 2 * (1 + x) ^ 2) *
          ((8 * CH * Real.exp 1 / cW) / a * (1 + x) * Real.exp (-(a * (x ^ 2 - x ^ 2) / 2))) :=
          mul_le_mul (hlin_coef.trans hcoef) hGam (norm_nonneg _) (by positivity)
      _ = ((8 * CH * Real.exp 1 / cW) * (5 + 4 * CM)) * a * (1 + x) ^ 3 *
            Real.exp (-(a * (x ^ 2 - x ^ 2) / 2)) := by field_simp
  · rw [frameKernel_of_gt_factored a ν μ z hgt hYnz, ← hbdef, norm_mul]
    have h1y : ‖(1 : ℂ) + (y : ℂ) * (recY1 a b y / recY a b y)‖ ≤ 2 + 4 * CM := by
      have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy0.ne'
      have e : (1 : ℂ) + (y : ℂ) * (recY1 a b y / recY a b y) =
          (1 - 2 * b) + (y : ℂ) * (recY1 a b y / recY a b y + 2 * b / (y : ℂ)) := by
        field_simp; ring
      rw [e]
      have h12b : ‖(1 : ℂ) - 2 * b‖ ≤ 2 := by
        calc ‖(1 : ℂ) - 2 * b‖ ≤ ‖(1 : ℂ)‖ + ‖2 * b‖ := norm_sub_le _ _
          _ ≤ 2 := by rw [norm_one, norm_mul, hbnorm]; norm_num; linarith
      have hy_err : ‖(y : ℂ) * (recY1 a b y / recY a b y + 2 * b / (y : ℂ))‖ ≤ 4 * CM := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy0]
        calc y * ‖recY1 a b y / recY a b y + 2 * b / (y : ℂ)‖ ≤ y * (CM / (a * y ^ 3)) :=
              mul_le_mul_of_nonneg_left hYlog hy0.le
          _ = CM / (a * y ^ 2) := by field_simp
          _ ≤ 4 * CM := by
              rw [div_le_iff₀ (by positivity)]
              have hy2 : (1 / 4 : ℝ) ≤ y ^ 2 := by
                have := mul_le_mul hy_half hy_half (by norm_num) hy0.le
                linarith [show y * y = y ^ 2 by ring]
              have hay2 : (1 / 4 : ℝ) ≤ a * y ^ 2 := by
                have := mul_le_mul ha_ge1 hy2 (by norm_num) ha0.le
                linarith
              have := mul_le_mul_of_nonneg_left hay2 (by positivity : (0 : ℝ) ≤ 4 * CM)
              linarith
      exact (norm_add_le _ _).trans (add_le_add h12b hy_err)
    have hbr : ‖((1 - (ν : ℂ)) * z - (μ : ℂ)) - (1 - (ν : ℂ)) * (a : ℂ) *
        (1 + (y : ℂ) * (recY1 a b y / recY a b y) - ((a * y ^ 2 : ℝ) : ℂ))‖ ≤
        (5 + 4 * CM) * a ^ 2 * (1 + y) ^ 2 := by
      have hinner : ‖(1 : ℂ) + (y : ℂ) * (recY1 a b y / recY a b y) - ((a * y ^ 2 : ℝ) : ℂ)‖ ≤
          (2 + 4 * CM) + a * y ^ 2 := by
        calc _ ≤ ‖(1 : ℂ) + (y : ℂ) * (recY1 a b y / recY a b y)‖ + ‖((a * y ^ 2 : ℝ) : ℂ)‖ :=
              norm_sub_le _ _
          _ ≤ (2 + 4 * CM) + a * y ^ 2 := by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]; linarith
      have hy2 : y ^ 2 ≤ (1 + y) ^ 2 := pow_le_pow_left₀ hy0.le (by linarith) 2
      have ha1y2 : a ≤ a ^ 2 * (1 + y) ^ 2 :=
        ha_sq.trans (le_mul_of_one_le_right (sq_nonneg a) h1y2)
      calc _ ≤ ‖(1 - (ν : ℂ)) * z - (μ : ℂ)‖ +
          ‖(1 - (ν : ℂ)) * (a : ℂ) *
            (1 + (y : ℂ) * (recY1 a b y / recY a b y) - ((a * y ^ 2 : ℝ) : ℂ))‖ :=
            norm_sub_le _ _
        _ ≤ 2 * a + (1 - ν) * a * ((2 + 4 * CM) + a * y ^ 2) := by
            rw [norm_mul, norm_mul, h1ν_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
            exact add_le_add hlin_coef (mul_le_mul_of_nonneg_left hinner (mul_nonneg h1ν_nn ha0.le))
        _ ≤ 2 * a + 1 * a * ((2 + 4 * CM) + a * y ^ 2) := by
            have : 0 ≤ a * ((2 + 4 * CM) + a * y ^ 2) := by positivity
            have := mul_le_mul_of_nonneg_right (by linarith : 1 - ν ≤ 1) this
            linarith [show (1 - ν) * (a * (2 + 4 * CM + a * y ^ 2)) =
              (1 - ν) * a * (2 + 4 * CM + a * y ^ 2) by ring]
        _ = (4 + 4 * CM) * a + a ^ 2 * y ^ 2 := by ring
        _ ≤ (4 + 4 * CM) * (a ^ 2 * (1 + y) ^ 2) + a ^ 2 * (1 + y) ^ 2 := by
            exact add_le_add (mul_le_mul_of_nonneg_left ha1y2 (by positivity))
              (mul_le_mul_of_nonneg_left hy2 (sq_nonneg a))
        _ = (5 + 4 * CM) * a ^ 2 * (1 + y) ^ 2 := by ring
    calc ‖physGamma a z x y‖ * _ ≤
        ((8 * CH * Real.exp 1 / cW) / a * (1 + y) * Real.exp (-(a * (y ^ 2 - x ^ 2) / 2))) *
          ((5 + 4 * CM) * a ^ 2 * (1 + y) ^ 2) :=
          mul_le_mul hGam hbr (norm_nonneg _) (by positivity)
      _ = ((8 * CH * Real.exp 1 / cW) * (5 + 4 * CM)) * a * (1 + y) ^ 3 *
            Real.exp (-(a * (y ^ 2 - x ^ 2) / 2)) := by field_simp

/-- **Milestone M3 — the three-region frame kernel bound (`burnlowv4:framekernel`)**:
for fixed `0 < ρ ≤ 1/32` there are `a₀, C > 0` such that for `a ≥ a₀`, `|z| = ρa`,
`ν ∈ [1/2, 1]`, `μ ∈ [0, 1]`, `x ∈ [3/4, 5/4]`, and all `y ≥ 0`:
* `|𝓕_z(x, y)| ≤ C a^4` for `0 ≤ y ≤ 1/2`,
* `|𝓕_z(x, y)| ≤ C` for `1/2 ≤ y ≤ x`,
* `|𝓕_z(x, y)| ≤ C a (1 + y)³ e^{-a(y² - x²)/2}` for `y ≥ x`. -/
theorem m3_frameKernel_bounds {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) :
    ∃ a₀ C : ℝ, 0 < a₀ ∧ 0 < C ∧ ∀ a, a₀ ≤ a →
      ∀ z : ℂ, ‖z‖ = ρ * a →
      ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ μ ∈ Icc (0 : ℝ) 1,
      ∀ x ∈ Icc (3 / 4 : ℝ) (5 / 4), ∀ y : ℝ, 0 ≤ y →
        (y ≤ 1 / 2 → ‖frameKernel a ν μ z x y‖ ≤ C * a ^ 4) ∧
        (1 / 2 ≤ y → y ≤ x → ‖frameKernel a ν μ z x y‖ ≤ C) ∧
        (x ≤ y → ‖frameKernel a ν μ z x y‖ ≤
          C * a * (1 + y) ^ 3 * Real.exp (-(a * (y ^ 2 - x ^ 2) / 2))) := by
  have hK : IsCompact (Metric.sphere (0 : ℂ) (ρ / 2)) := isCompact_sphere 0 (ρ / 2)
  have hK0 : ∀ b ∈ Metric.sphere (0 : ℂ) (ρ / 2), b ≠ 0 := by
    intro b hb h0; rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hb; linarith
  have hKre : ∀ b ∈ Metric.sphere (0 : ℂ) (ρ / 2), -1 < b.re := by
    intro b hb; rw [mem_sphere_zero_iff_norm] at hb
    linarith [(abs_le.mp ((Complex.abs_re_le_norm b).trans hb.le)).1]
  obtain ⟨a₁, CM, ha₁, hCM, hM1⟩ := m1_logDeriv_asymp hρ0 hρ
  obtain ⟨a₂, cW, _CW, ha₂, hcW, _, hM2⟩ := m2_wronskian_bounds hρ0 hρ
  obtain ⟨a₃, _cH, CH, ha₃, _, hCH, hMag⟩ := evenHm_magnitude_compact one_pos hK hK0 hKre
  set B : ℝ := ρ / 2
  set CU : ℝ := 528 + 4 * (2 * B + 1) ^ 2 + 40 * (2 * B + 1)
  set a₀ : ℝ := max (max (max a₁ a₂) (max a₃ 1)) (max (max 800 (128 * (2 * B + 1))) (2 * CU))
  have ha₀_pos : 0 < a₀ := lt_of_lt_of_le one_pos
    ((le_max_right a₃ 1).trans ((le_max_right _ _).trans (le_max_left _ _)))
  set C₁ : ℝ := 4 * Real.exp 1 / cW * (7 + 64 * Real.exp 1)
  set C₂ : ℝ := (3 + 4 * CM) * (16 * CH * Real.exp 1 / cW)
  set C₃ : ℝ := (8 * CH * Real.exp 1 / cW) * (5 + 4 * CM)
  set C : ℝ := max C₁ (max C₂ C₃) + 1
  have hC₁C : C₁ ≤ C := by linarith [le_max_left C₁ (max C₂ C₃)]
  have hC₂C : C₂ ≤ C := by linarith [(le_max_left C₂ C₃).trans (le_max_right C₁ _)]
  have hC₃C : C₃ ≤ C := by linarith [(le_max_right C₂ C₃).trans (le_max_right C₁ _)]
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) hC₁C
  refine ⟨a₀, C, ha₀_pos, hC_pos, ?_⟩
  intro a ha z hz ν hν μ hμ x hx y hy0
  have ha1 : a₁ ≤ a := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ha))
  have ha2 : a₂ ≤ a := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ha))
  have ha3 : a₃ ≤ a := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ha))
  have ha_ge1 : (1 : ℝ) ≤ a := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ha))
  have ha800 : (800 : ℝ) ≤ a := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ha))
  have haB : 128 * (2 * B + 1) ≤ a := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ha))
  have haCU : 2 * CU ≤ a := (le_max_right _ _).trans ((le_max_right _ _).trans ha)
  have ha0 : 0 < a := by linarith
  set b : ℂ := z / (2 * (a : ℂ)) with hbdef
  have hbnorm : ‖b‖ = ρ / 2 := by
    rw [hbdef, norm_div, norm_mul, hz, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2]; field_simp
  have hb_sphere : b ∈ Metric.sphere (0 : ℂ) (ρ / 2) := by rwa [mem_sphere_zero_iff_norm]
  have hW_lo : cW * Real.sqrt a ≤ ‖wronskian a b 1‖ := (hM2 a ha2 b hbnorm 1).2.1
  have hx_half : (1 / 2 : ℝ) ≤ x := by linarith [hx.1]
  have hYx_hi : ‖recY a b x‖ ≤ Real.exp 1 * (a * x ^ 2 / 2) ^ (-b.re) :=
    (recY_magnitude (B := B) hbnorm.le ha800 haB haCU x hx_half).2
  refine ⟨?_, ?_, ?_⟩
  · intro hyhalf
    have h1 := m3_region1_bound ha_ge1 hρ hcW hz hν hμ hx hy0 hyhalf hW_lo hYx_hi
    exact h1.trans (mul_le_mul_of_nonneg_right hC₁C (pow_nonneg ha0.le 4))
  · intro hyhalf hyx
    obtain ⟨hSnz, -, hShi⟩ := hMag a ha3 b hb_sphere y hyhalf
    obtain ⟨-, -, hHlog, -⟩ := hM1 a ha1 b hbnorm y hyhalf
    rw [(evenHm_hasDerivAt a b y).deriv, evenH_mul_gaussWeight] at hHlog
    have h2 := m3_region2_bound ha_ge1 hρ hcW hCH hCM hz hν hμ hx hyhalf hyx hW_lo hYx_hi
      hSnz hShi hHlog
    exact h2.trans hC₂C
  · intro hxy
    have hy_half : (1 / 2 : ℝ) ≤ y := by linarith [hx.1]
    obtain ⟨-, -, hSxi⟩ := hMag a ha3 b hb_sphere x hx_half
    obtain ⟨-, hYnz, -, hYlog⟩ := hM1 a ha1 b hbnorm y hy_half
    have hYy_hi : ‖recY a b y‖ ≤ Real.exp 1 * (a * y ^ 2 / 2) ^ (-b.re) :=
      (recY_magnitude (B := B) hbnorm.le ha800 haB haCU y hy_half).2
    have h3 := m3_region3_bound ha_ge1 hρ hcW hCH hCM hz hν hμ hx hxy hW_lo hSxi hYnz hYy_hi hYlog
    refine h3.trans ?_
    gcongr

/-! ### Section 8: Milestone M4 — the Kummer comparison (`burnlowv4:frame`, `burnlowv4:local`) -/

/-- Even physical solution `H_d(y) = e^{ay²/(2d)} serSol d a 0 (2ab - a) y = M(b, 1/2, ay²/(2d))`
for general diffusivity `d > 0`. -/
noncomputable def evenHd (d a : ℝ) (b : ℂ) (y : ℝ) : ℂ :=
  (Real.exp (a * y ^ 2 / (2 * d)) : ℂ) * serSol d a 0 (2 * (a : ℂ) * b - a) y

lemma evenHd_one (a : ℝ) (b : ℂ) (y : ℝ) : evenHd 1 a b y = evenH a b y := by
  unfold evenHd evenH; ring_nf

lemma evenHd_eq_kumM {d : ℝ} (hd : 0 < d) (a : ℝ) (b : ℂ) (y : ℝ) :
    evenHd d a b y = kumM b (a * y ^ 2 / (2 * d)) := by
  have h1 := (serSol_kummer_transform hd a b y).1
  rw [serSol_kummer hd a b y] at h1
  unfold evenHd
  rw [h1]
  have he : (Real.exp (a * y ^ 2 / (2 * d)) : ℂ) * Complex.exp ((-(a * y ^ 2 / (2 * d)) : ℝ)) = 1 := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]; simp
  rw [← mul_assoc, he, one_mul]

/-- **Milestone M4 (general diffusivity `d > 0`)**: for fixed `d > 0` and `0 < ρ ≤ 1/32`, there
are `a₀, C > 0` such that for all `a ≥ a₀`, `|b| = ρ/2`, and `x_c ∈ [1/2, 1]`, `H_d(x_c) ≠ 0`,
`|H_d(y)/H_d(x_c)| ≤ C a^3 e^{-a(x_c² - y²)/(2d)} ≤ C a^3` for all `y ∈ [0, x_c]`, and
`sup_{0 ≤ y ≤ x_c} |H_d(y)/H_d(x_c)| ≤ C a^3`. -/
theorem m4_kummer_comparison_diffusivity {d ρ : ℝ} (hd : 0 < d) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) :
    ∃ a₀ C : ℝ, 0 < a₀ ∧ 0 < C ∧ ∀ a, a₀ ≤ a → ∀ b : ℂ, ‖b‖ = ρ / 2 →
      ∀ xc ∈ Icc (1 / 2 : ℝ) 1,
        evenHd d a b xc ≠ 0 ∧
        (∀ y ∈ Icc (0 : ℝ) xc,
          ‖evenHd d a b y / evenHd d a b xc‖ ≤
            C * a ^ 3 * Real.exp (-(a * (xc ^ 2 - y ^ 2) / (2 * d))) ∧
          ‖evenHd d a b y / evenHd d a b xc‖ ≤ C * a ^ 3) ∧
        sSup ((fun y => ‖evenHd d a b y / evenHd d a b xc‖) '' Icc (0 : ℝ) xc) ≤ C * a ^ 3 := by
  have hK : IsCompact (Metric.sphere (0 : ℂ) (ρ / 2)) := isCompact_sphere 0 (ρ / 2)
  have hK0 : ∀ b ∈ Metric.sphere (0 : ℂ) (ρ / 2), b ≠ 0 := by
    intro b hb h0; rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hb; linarith
  have hKre : ∀ b ∈ Metric.sphere (0 : ℂ) (ρ / 2), -1 < b.re := by
    intro b hb; rw [mem_sphere_zero_iff_norm] at hb
    linarith [(abs_le.mp ((Complex.abs_re_le_norm b).trans hb.le)).1]
  obtain ⟨a₁, cH, CH, ha₁, hcH, -, hMag⟩ := evenHm_magnitude_compact hd hK hK0 hKre
  set a₀ : ℝ := max a₁ 1 with ha₀def
  set C : ℝ := (2 + Real.exp 1 * (2 / d + 2) ^ 2) / cH with hCdef
  refine ⟨a₀, C, lt_of_lt_of_le one_pos (le_max_right _ _), by rw [hCdef]; positivity, ?_⟩
  intro a ha b hb xc hxc
  have ha1 : a₁ ≤ a := (le_max_left a₁ 1).trans ha
  have ha_ge1 : (1 : ℝ) ≤ a := (le_max_right a₁ 1).trans ha
  have ha0 : 0 < a := by linarith
  have hb_sphere : b ∈ Metric.sphere (0 : ℂ) (ρ / 2) := by rwa [mem_sphere_zero_iff_norm]
  have hb_quarter : ‖b‖ ≤ 1 / 4 := by linarith
  have hbre_abs : |b.re| ≤ 1 / 64 := by
    have := (Complex.abs_re_le_norm b).trans hb.le
    linarith
  have hbre_lo : -(1 / 64 : ℝ) ≤ b.re := (abs_le.mp hbre_abs).1
  have hbre_hi : b.re ≤ 1 / 64 := (abs_le.mp hbre_abs).2
  obtain ⟨hSnz, hSlo, -⟩ := hMag a ha1 b hb_sphere xc hxc.1
  have hHnz : evenHd d a b xc ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') hSnz
  -- Lower bound `‖serSol d a 0 (2ab - a) xc‖ ≥ cH / a`
  have hSlo_a : cH / a ≤ ‖serSol d a 0 (2 * (a : ℂ) * b - a) xc‖ := by
    have hsq : 1 ≤ Real.sqrt a := Real.one_le_sqrt.mpr ha_ge1
    have hsq_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
    have hxc0 : 0 < xc := by linarith [hxc.1]
    have hexp_neg : 2 * b.re - 1 ≤ 0 := by linarith
    have hexp_ge : (-2 : ℝ) ≤ 2 * b.re - 1 := by linarith
    have h1 : (Real.sqrt a) ^ (2 * b.re - 1) ≤ (Real.sqrt a * xc) ^ (2 * b.re - 1) := by
      have hle : Real.sqrt a * xc ≤ Real.sqrt a := by nlinarith [hxc.2]
      exact Real.rpow_le_rpow_of_nonpos (mul_pos hsq_pos hxc0) hle hexp_neg
    have h2 : a⁻¹ ≤ (Real.sqrt a) ^ (2 * b.re - 1) := by
      calc a⁻¹ = (Real.sqrt a) ^ (-2 : ℝ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ha0.le, show (1 / 2 : ℝ) * -2 = -1 by norm_num,
              Real.rpow_neg_one]
        _ ≤ (Real.sqrt a) ^ (2 * b.re - 1) := Real.rpow_le_rpow_of_exponent_le hsq hexp_ge
    calc cH / a = cH * a⁻¹ := div_eq_mul_inv _ _
      _ ≤ cH * (Real.sqrt a * xc) ^ (2 * b.re - 1) :=
          mul_le_mul_of_nonneg_left (h2.trans h1) hcH.le
      _ ≤ ‖serSol d a 0 (2 * (a : ℂ) * b - a) xc‖ := hSlo
  have hpoint : ∀ y ∈ Icc (0 : ℝ) xc,
      ‖evenHd d a b y / evenHd d a b xc‖ ≤
        C * a ^ 3 * Real.exp (-(a * (xc ^ 2 - y ^ 2) / (2 * d))) ∧
      ‖evenHd d a b y / evenHd d a b xc‖ ≤ C * a ^ 3 := by
    intro y hy
    have hy1 : y ≤ 1 := hy.2.trans hxc.2
    have hnum := serSol_cold_poly_bound hd ha_ge1 hb_quarter hy.1 hy1
    have hratio : evenHd d a b y / evenHd d a b xc =
        (serSol d a 0 (2 * (a : ℂ) * b - a) y / serSol d a 0 (2 * (a : ℂ) * b - a) xc) *
          (Real.exp (-(a * (xc ^ 2 - y ^ 2) / (2 * d))) : ℂ) := by
      unfold evenHd
      have hexp : (Real.exp (a * y ^ 2 / (2 * d)) : ℂ) / (Real.exp (a * xc ^ 2 / (2 * d)) : ℂ) =
          (Real.exp (-(a * (xc ^ 2 - y ^ 2) / (2 * d))) : ℂ) := by
        rw [← Complex.ofReal_div, ← Real.exp_sub]
        congr 2; ring
      rw [mul_div_mul_comm, hexp, mul_comm]
    have hgauss : ‖evenHd d a b y / evenHd d a b xc‖ ≤
        C * a ^ 3 * Real.exp (-(a * (xc ^ 2 - y ^ 2) / (2 * d))) := by
      rw [hratio, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      have hdiv : ‖serSol d a 0 (2 * (a : ℂ) * b - a) y‖ /
          ‖serSol d a 0 (2 * (a : ℂ) * b - a) xc‖ ≤ C * a ^ 3 := by
        calc ‖serSol d a 0 (2 * (a : ℂ) * b - a) y‖ /
              ‖serSol d a 0 (2 * (a : ℂ) * b - a) xc‖ ≤
            ((2 + Real.exp 1 * (2 / d + 2) ^ 2) * a ^ 2) / (cH / a) :=
              div_le_div₀ (by positivity) hnum (by positivity) hSlo_a
          _ = C * a ^ 3 := by rw [hCdef]; field_simp
      exact mul_le_mul_of_nonneg_right hdiv (Real.exp_pos _).le
    refine ⟨hgauss, ?_⟩
    have hexp1 : Real.exp (-(a * (xc ^ 2 - y ^ 2) / (2 * d))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hsqdiff : 0 ≤ xc ^ 2 - y ^ 2 := by nlinarith [hy.1, hy.2]
      have : 0 ≤ a * (xc ^ 2 - y ^ 2) / (2 * d) := by positivity
      linarith
    calc ‖evenHd d a b y / evenHd d a b xc‖ ≤
        C * a ^ 3 * Real.exp (-(a * (xc ^ 2 - y ^ 2) / (2 * d))) := hgauss
      _ ≤ C * a ^ 3 * 1 := mul_le_mul_of_nonneg_left hexp1 (by rw [hCdef]; positivity)
      _ = C * a ^ 3 := mul_one _
  refine ⟨hHnz, hpoint, ?_⟩
  apply csSup_le
  · exact (nonempty_Icc.mpr (by linarith [hxc.1])).image _
  · rintro _ ⟨y, hy, rfl⟩
    exact (hpoint y hy).2

/-- **Milestone M4 — the Kummer comparison** (`d = 1`, `H = evenH`, used in `burnlowv4:frame`):
for fixed `0 < ρ ≤ 1/32` there are `a₀, C > 0` such that for `a ≥ a₀`, `|b| = ρ/2`,
`x_c ∈ [1/2, 1]`, `H(x_c) ≠ 0`, `|H(y)/H(x_c)| ≤ C a^3 e^{-a(x_c² - y²)/2} ≤ C a^3` for all
`y ∈ [0, x_c]`, and `sup_{0 ≤ y ≤ x_c} |H(y)/H(x_c)| ≤ C a^3`. -/
theorem m4_kummer_comparison {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) :
    ∃ a₀ C : ℝ, 0 < a₀ ∧ 0 < C ∧ ∀ a, a₀ ≤ a → ∀ b : ℂ, ‖b‖ = ρ / 2 →
      ∀ xc ∈ Icc (1 / 2 : ℝ) 1,
        evenH a b xc ≠ 0 ∧
        (∀ y ∈ Icc (0 : ℝ) xc,
          ‖evenH a b y / evenH a b xc‖ ≤
            C * a ^ 3 * Real.exp (-(a * (xc ^ 2 - y ^ 2) / 2)) ∧
          ‖evenH a b y / evenH a b xc‖ ≤ C * a ^ 3) ∧
        sSup ((fun y => ‖evenH a b y / evenH a b xc‖) '' Icc (0 : ℝ) xc) ≤ C * a ^ 3 := by
  obtain ⟨a₀, C, ha₀, hC, hmain⟩ := m4_kummer_comparison_diffusivity one_pos hρ0 hρ
  refine ⟨a₀, C, ha₀, hC, fun a ha b hb xc hxc => ?_⟩
  have h := hmain a ha b hb xc hxc
  simp only [evenHd_one, mul_one] at h
  exact h

end ThermoBlowup.KummerFrame
