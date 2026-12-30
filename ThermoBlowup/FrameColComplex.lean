/-
Copyright (c) 2026. All rights reserved.

# Theorem `uc8:pinned`: complex frame columns

Every real component of a complex column of the realized `𝓛` solves the real column equations
(`CplxCol`); the bounds of `FrameColCold.lean`, `FrameColHot.lean`, `FrameColNorms.lean` therefore pass
to the complex column (twice the constants), and the lower bound near `x_c` follows from the real
functional aligned with `v(x_c)` (`exists_aligned`).

* `cplx_cold`, `cplx_lower`, `cplx_hot`, `cplx_strip`.
-/
import ThermoBlowup.FrameColNorms

open Set Filter Topology MeasureTheory

namespace ThermoBlowup.FrameCol

open ThermoBlowup.FastCol ThermoBlowup.Dyn

/-! ### Complex columns -/

/-- Every real component of the complex column `(u, v)` solves the column equations. -/
def CplxCol (a ν lam μ : ℝ) (E F : ℝ → ℝ) (u u' v v' : ℝ → ℂ) : Prop :=
  ∀ L : ℂ →L[ℝ] ℝ, (∀ (r : ℝ) (z : ℂ), L ((r : ℂ) * z) = r * L z) → (∀ z, |L z| ≤ ‖z‖) →
    ColODE a ν lam μ E F (evenExt fun x => L (u x)) (oddExt fun x => L (u' x))
      (evenExt fun x => L (v x)) (oddExt fun x => L (v' x))

/-- The real functional aligned with `w ≠ 0`: `L w = ‖w‖`, `|L z| ≤ ‖z‖`. -/
lemma exists_aligned {w : ℂ} (hw : w ≠ 0) : ∃ L : ℂ →L[ℝ] ℝ,
    (∀ (r : ℝ) (z : ℂ), L ((r : ℂ) * z) = r * L z) ∧ (∀ z, |L z| ≤ ‖z‖) ∧ L w = ‖w‖ := by
  obtain ⟨e, he⟩ : ∃ e : ℂ, e = (starRingEnd ℂ) w / (‖w‖ : ℂ) := ⟨_, rfl⟩
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  have he1 : ‖e‖ = 1 := by
    rw [he, norm_div, RCLike.norm_conj, Complex.norm_real, norm_norm, div_self hn]
  refine ⟨Complex.reCLM.comp ((ContinuousLinearMap.mul ℝ ℂ) e), fun r z => ?_, fun z => ?_, ?_⟩
  · show (e * ((r : ℂ) * z)).re = r * (e * z).re
    rw [show e * ((r : ℂ) * z) = (r : ℂ) * (e * z) by ring, Complex.re_ofReal_mul]
  · show |(e * z).re| ≤ ‖z‖
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, he1, one_mul]
  · show (e * w).re = ‖w‖
    have h1 : e * w = ((‖w‖ : ℝ) : ℂ) := by
      rw [he, div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      have : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn
      field_simp
    rw [h1, Complex.ofReal_re]

/-- `w‖z‖² ≤ 2T` from bounds of the squares of the two real parts. -/
lemma sq_le_two {z : ℂ} {w T : ℝ} (h1 : w * z.re ^ 2 ≤ T) (h2 : w * z.im ^ 2 ≤ T) :
    w * ‖z‖ ^ 2 ≤ 2 * T := by
  have e : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [e]
  linarith

section

variable {a ν lam μ P θ ε H xc s xZ : ℝ} {E F : ℝ → ℝ} {u u' v v' : ℝ → ℂ}

/-- The two coordinate functionals. -/
lemma CplxCol.re (R : CplxCol a ν lam μ E F u u' v v') :
    ColODE a ν lam μ E F (evenExt fun x => (u x).re) (oddExt fun x => (u' x).re)
      (evenExt fun x => (v x).re) (oddExt fun x => (v' x).re) :=
  R Complex.reCLM (fun r z => Complex.re_ofReal_mul r z) Complex.abs_re_le_norm

lemma CplxCol.im (R : CplxCol a ν lam μ E F u u' v v') :
    ColODE a ν lam μ E F (evenExt fun x => (u x).im) (oddExt fun x => (u' x).im)
      (evenExt fun x => (v x).im) (oddExt fun x => (v' x).im) :=
  R Complex.imCLM (fun r z => Complex.im_ofReal_mul r z) Complex.abs_im_le_norm

/-- **The complex column: the cold side.** -/
theorem cplx_cold (h : FrameHyp a ν lam μ P θ ε H xc s xZ E F)
    (R : CplxCol a ν lam μ E F u u' v v') {B : ℝ} (hu : ‖u xc‖ ≤ B) (hv : ‖v xc‖ ≤ B) :
    ∀ x ∈ Icc 0 xc,
      (‖u x‖ ≤ 4 * B ∧ ‖v x‖ ≤ 4 * B) ∧
      (‖u' x‖ ≤ 18 * a * P * B ∧ ‖v' x‖ ≤ 18 * a * P * B) ∧
      (gaussW a ν x * ‖u' x‖ ≤ 16 * a * (gaussW a ν xc ^ θ * B + ε * P ^ 3 * B) ∧
        gaussW a 1 x * ‖v' x‖ ≤ 16 * a * (gaussW a 1 xc ^ θ * B + ε * P ^ 3 * B)) ∧
      (ouW a x * ‖u x‖ ^ 2 ≤ 4 * (ouW a xc + (ε * P ^ 3) ^ 2) * B ^ 2 ∧
        ouW a x * ‖v x‖ ^ 2 ≤ 4 * (ouW a xc + (ε * P ^ 3) ^ 2) * B ^ 2) ∧
      (ouW a x * ‖u' x‖ ^ 2 ≤ 512 * a ^ 2 * B ^ 2 ∧
        ouW a x * ‖v' x‖ ^ 2 ≤ 512 * a ^ 2 * B ^ 2) := by
  have hxc0 : 0 ≤ xc := by linarith [h.hxc0]
  have b1 : |evenExt (fun x => (u x).re) xc| ≤ B := by
    rw [evenExt_of_nonneg hxc0]; exact (Complex.abs_re_le_norm _).trans hu
  have b2 : |evenExt (fun x => (v x).re) xc| ≤ B := by
    rw [evenExt_of_nonneg hxc0]; exact (Complex.abs_re_le_norm _).trans hv
  have b3 : |evenExt (fun x => (u x).im) xc| ≤ B := by
    rw [evenExt_of_nonneg hxc0]; exact (Complex.abs_im_le_norm _).trans hu
  have b4 : |evenExt (fun x => (v x).im) xc| ≤ B := by
    rw [evenExt_of_nonneg hxc0]; exact (Complex.abs_im_le_norm _).trans hv
  intro x hx
  have r1 := cold_two h R.re b1 b2 x hx
  have i1 := cold_two h R.im b3 b4 x hx
  have r2 := cold_deriv h R.re b1 b2 x hx
  have i2 := cold_deriv h R.im b3 b4 x hx
  have r3 := cold_flux h R.re b1 b2 x hx
  have i3 := cold_flux h R.im b3 b4 x hx
  have r4 := cold_sq h R.re b1 b2 x hx
  have i4 := cold_sq h R.im b3 b4 x hx
  have r5 := cold_deriv_sq h R.re b1 b2 x hx
  have i5 := cold_deriv_sq h R.im b3 b4 x hx
  simp only [evenExt_of_nonneg hx.1, oddExt_of_nonneg hx.1] at r1 i1 r2 i2 r3 i3 r4 i4 r5 i5
  have g1 := gaussW_pos a ν x
  have g2 := gaussW_pos a 1 x
  have hw : ∀ {g T : ℝ} {z : ℂ}, 0 < g → g * |z.re| ≤ T → g * |z.im| ≤ T → g * ‖z‖ ≤ 2 * T := by
    intro g T z hg q1 q2
    have := mul_le_mul_of_nonneg_left (Complex.norm_le_abs_re_add_abs_im z) hg.le
    linarith
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · linarith [norm_le_two r1.1 i1.1]
  · linarith [norm_le_two r1.2 i1.2]
  · linarith [norm_le_two r2.1 i2.1]
  · linarith [norm_le_two r2.2 i2.2]
  · linarith [hw g1 r3.1 i3.1]
  · linarith [hw g2 r3.2 i3.2]
  · linarith [sq_le_two r4.1 i4.1]
  · linarith [sq_le_two r4.2 i4.2]
  · linarith [sq_le_two r5.1 i5.1]
  · linarith [sq_le_two r5.2 i5.2]

/-- **The complex column: the lower bound of the temperature near `x_c`.** -/
theorem cplx_lower (h : FrameHyp a ν lam μ P θ ε H xc s xZ E F)
    (R : CplxCol a ν lam μ E F u u' v v') {B : ℝ} (hu : ‖u xc‖ ≤ B) (hv : ‖v xc‖ ≤ B)
    (hne : v xc ≠ 0) :
    ∀ x ∈ Icc (xc - 1 / a) xc, ‖v xc‖ / 30 - ε * P ^ 3 * B ≤ ‖v x‖ := by
  have hxc0 : 0 ≤ xc := by linarith [h.hxc0]
  obtain ⟨L, hL, hL1, hLw⟩ := exists_aligned hne
  have h1a : 1 / a ≤ 1 / 50000 := one_div_le_one_div_of_le (by norm_num) h.ha
  intro x hx
  have hx0 : 0 ≤ x := by linarith [hx.1, h.hxc0]
  have h1 := cold_lower h (R L hL hL1) (B := B)
    (by rw [evenExt_of_nonneg hxc0]; exact (hL1 _).trans hu)
    (by rw [evenExt_of_nonneg hxc0]; exact (hL1 _).trans hv)
    (by rw [evenExt_of_nonneg hxc0, hLw]; exact norm_pos_iff.mpr hne) x hx
  simp only [evenExt_of_nonneg hx0, evenExt_of_nonneg hxc0, hLw] at h1
  exact h1.trans ((le_abs_self _).trans (hL1 _))

/-- **The complex column: the hot side.** -/
theorem cplx_hot (h : FrameHyp a ν lam μ P θ ε H xc s xZ E F)
    (R : CplxCol a ν lam μ E F u u' v v') {B V : ℝ} (hu : ‖u s‖ ≤ B) (hv : ‖v s‖ ≤ B)
    (hsZ : s ≤ xZ) (hvZ : ‖v xZ‖ ≤ V) (hV : P ^ (-H) / P ^ 6 * B ≤ V) :
    ∀ x, xZ ≤ x →
      ‖u x‖ ≤ 2 * (P ^ (-H) / P ^ 8 * B * (1 + x)) ∧
      x * ‖u' x‖ ≤ 2 * (P ^ (-H) / P ^ 6 * B * (1 + x)) ∧
      ‖v x‖ ≤ 2 * (V * (1 + x)) ∧ x * ‖v' x‖ ≤ 14 * (V * (1 + x)) := by
  have hs0 : 0 ≤ s := by linarith [h.hs]
  have hxZ0 : 0 ≤ xZ := hs0.trans hsZ
  have b1 : |evenExt (fun x => (u x).re) s| ≤ B := by
    rw [evenExt_of_nonneg hs0]; exact (Complex.abs_re_le_norm _).trans hu
  have b2 : |evenExt (fun x => (v x).re) s| ≤ B := by
    rw [evenExt_of_nonneg hs0]; exact (Complex.abs_re_le_norm _).trans hv
  have b3 : |evenExt (fun x => (u x).im) s| ≤ B := by
    rw [evenExt_of_nonneg hs0]; exact (Complex.abs_im_le_norm _).trans hu
  have b4 : |evenExt (fun x => (v x).im) s| ≤ B := by
    rw [evenExt_of_nonneg hs0]; exact (Complex.abs_im_le_norm _).trans hv
  have b5 : |evenExt (fun x => (v x).re) xZ| ≤ V := by
    rw [evenExt_of_nonneg hxZ0]; exact (Complex.abs_re_le_norm _).trans hvZ
  have b6 : |evenExt (fun x => (v x).im) xZ| ≤ V := by
    rw [evenExt_of_nonneg hxZ0]; exact (Complex.abs_im_le_norm _).trans hvZ
  intro x hx
  have hx0 : 0 ≤ x := hxZ0.trans hx
  have r1 := hot_fuel h R.re b1 b2 x hx
  have i1 := hot_fuel h R.im b3 b4 x hx
  have r2 := hot_temp h R.re b1 b2 hsZ b5 hV x hx
  have i2 := hot_temp h R.im b3 b4 hsZ b6 hV x hx
  have r3 := hot_grad h R.re b1 b2 hsZ b5 hV x hx
  have i3 := hot_grad h R.im b3 b4 hsZ b6 hV x hx
  simp only [evenExt_of_nonneg hx0, oddExt_of_nonneg hx0] at r1 i1 r2 i2 r3 i3
  have hw : ∀ {T : ℝ} {z : ℂ}, x * |z.re| ≤ T → x * |z.im| ≤ T → x * ‖z‖ ≤ 2 * T := by
    intro T z q1 q2
    have := mul_le_mul_of_nonneg_left (Complex.norm_le_abs_re_add_abs_im z) hx0
    linarith
  refine ⟨norm_le_two r1 i1, hw r3.1 i3.1, norm_le_two r2 i2, ?_⟩
  linarith [hw r3.2 i3.2]

/-- **The complex column: the gradients on the strip.** -/
theorem cplx_strip (h : FrameHyp a ν lam μ P θ ε H xc s xZ E F)
    (R : CplxCol a ν lam μ E F u u' v v') {B : ℝ}
    (hB : ∀ x ∈ Icc xc xZ, ‖u x‖ ≤ B ∧ ‖v x‖ ≤ B) :
    ∀ x ∈ Icc xc xZ, ‖u' x‖ ≤ 2 * ((27 * a * P + 630 * P ^ 2 * (xZ - xc)) * B) ∧
      ‖v' x‖ ≤ 2 * ((27 * a * P + 630 * P ^ 2 * (xZ - xc)) * B) := by
  have hxc0 : 0 ≤ xc := by linarith [h.hxc0]
  intro x hx
  have hx0 : 0 ≤ x := hxc0.trans hx.1
  have r := strip_grad h R.re (B := B) (fun t ht => by
    have ht0 : 0 ≤ t := hxc0.trans ht.1
    rw [evenExt_of_nonneg ht0, evenExt_of_nonneg ht0]
    exact ⟨(Complex.abs_re_le_norm _).trans (hB t ht).1,
      (Complex.abs_re_le_norm _).trans (hB t ht).2⟩) x hx
  have i := strip_grad h R.im (B := B) (fun t ht => by
    have ht0 : 0 ≤ t := hxc0.trans ht.1
    rw [evenExt_of_nonneg ht0, evenExt_of_nonneg ht0]
    exact ⟨(Complex.abs_im_le_norm _).trans (hB t ht).1,
      (Complex.abs_im_le_norm _).trans (hB t ht).2⟩) x hx
  rw [oddExt_of_nonneg hx0, oddExt_of_nonneg hx0] at r i
  exact ⟨norm_le_two r.1 i.1, norm_le_two r.2 i.2⟩

end

end ThermoBlowup.FrameCol
