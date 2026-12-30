/-
Copyright (c) 2026. All rights reserved.

# The cold continuation of the fuel columns (`centralprojv4:fuelcolumn`)

On the cold interval `[0, X]` (`X = x_c`), where the source vanishes and `0 ≤ E ≤ ε`, the fuel
resolvent solution `y` is compared with the free even solution `H(x) = M(b, 1/2, ax²/(2ν))`,
`b = (z - μ)/(2a)` (`freeH_eq_kumM`), scaled to agree at `X`:

* the forced backward Grönwall bound gives `|y - (y(X)/H(X))H| ≤ (D + 2ε|c|S_H/K)e^{K}` on
  `[0, X]` with the Robin defect `D = |y'(X) - (H'/H)(X)y(X)|` (`cold_difference_bound`), so the
  actual-free error is negligible (equation `centralprojv4:coldcontinue`);
* the Kummer small-parameter estimate gives the cold shape (equation `centralprojv4:coldshape`):
  `|H(x)| ≤ 1 + 2|b|G(s)` and `|H(X)| ≥ B/2`, `B = |b|G(s_X)` (`kumM_upper`, `kumM_lower`), and
  `G(s) ≤ 2se^s`, `G(s_X) ≥ √πe^{s_X}/(2√s_X)` (`kumG_le_two_mul_exp`, `kumG_lower`), so
  `|H(x)/H(X)| ≤ 2/B + (8/√π)s_X^{3/2}e^{s - s_X}` (`cold_ratio_bound`);
* hence the squared Gaussian norm of the cold continuation is at most
  `|y(X)|²(16X/B² + (512/π)s_X³Xe^{-aX²/2} + 2XT²)` (`cold_integral_bound`).
-/
import ThermoBlowup.RedColdGen
import ThermoBlowup.RedFuelSol
import ThermoBlowup.KummerGexp
import ThermoBlowup.KummerFrame

open MeasureTheory Set Filter Topology Real

namespace ThermoBlowup

section Gronwall

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The forced backward propagator bound**: if `‖v'‖ ≤ K‖v‖ + ε` on `(0, X]` (`K > 0`), then
`‖v(x)‖ ≤ (‖v(X)‖ + ε/K)e^{K(X - x)}` on `[0, X]`. -/
theorem gronwall_backward_forced {v v' : ℝ → F} {X K ε : ℝ} (hX : 0 ≤ X) (hK : 0 < K)
    (hε : 0 ≤ ε) (hvc : ContinuousOn v (Icc 0 X))
    (hv : ∀ x ∈ Ioc 0 X, HasDerivAt v (v' x) x) (hb : ∀ x ∈ Ioc 0 X, ‖v' x‖ ≤ K * ‖v x‖ + ε) :
    ∀ x ∈ Icc 0 X, ‖v x‖ ≤ (‖v X‖ + ε / K) * Real.exp (K * (X - x)) := by
  set g : ℝ → F := fun t => v (X - t) with hg
  have hgc : ContinuousOn g (Icc 0 X) := by
    exact hvc.comp (continuous_const.sub continuous_id).continuousOn fun t ht =>
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hgd : ∀ t ∈ Ico 0 X, HasDerivWithinAt g (-v' (X - t)) (Ici t) t := by
    intro t ht
    have hx : X - t ∈ Ioc 0 X := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h1 : HasDerivAt (fun s => X - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub X
    have := (hv (X - t) hx).scomp t h1
    simp only [neg_one_smul] at this
    exact this.hasDerivWithinAt
  have hbd : ∀ t ∈ Ico 0 X, ‖-v' (X - t)‖ ≤ K * ‖g t‖ + ε := by
    intro t ht
    have hx : X - t ∈ Ioc 0 X := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [norm_neg]
    exact hb (X - t) hx
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le hgc hgd (le_refl ‖g 0‖) hbd
  intro x hx
  have ht : X - x ∈ Icc 0 X := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have h := hgr (X - x) ht
  rw [gronwallBound_of_K_ne_0 hK.ne'] at h
  simp only [hg, sub_sub_cancel, sub_zero] at h
  have he : 1 ≤ Real.exp (K * (X - x)) := Real.one_le_exp (by nlinarith [hx.2])
  have hεK : 0 ≤ ε / K := div_nonneg hε hK.le
  calc ‖v x‖ ≤ ‖v X‖ * Real.exp (K * (X - x)) + ε / K * (Real.exp (K * (X - x)) - 1) := h
    _ ≤ ‖v X‖ * Real.exp (K * (X - x)) + ε / K * Real.exp (K * (X - x)) := by
        have := mul_le_mul_of_nonneg_left (show Real.exp (K * (X - x)) - 1 ≤
          Real.exp (K * (X - x)) by linarith) hεK
        linarith
    _ = (‖v X‖ + ε / K) * Real.exp (K * (X - x)) := by ring

end Gronwall

section ColdCompare

variable {ν a X : ℝ}

/-- **The actual-free comparison on the cold interval**: with `c = y(X)/H(X)` and the Robin defect
`D = |y'(X) - cH'(X)|`, `|y - cH| ≤ (D + 2ε|c|S_H/K)e^K` on `[0, X]`, `K = 1 + 2(a + L + ε)`,
when `|H| ≤ S_H` there. -/
theorem cold_difference_bound (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (ha : 0 ≤ a) (hX : 0 ≤ X)
    (hX1 : X ≤ 1) {y y₁ H H₁ : ℝ → ℂ} {E : ℝ → ℝ} {lam : ℂ} {L ε S : ℝ} (hL : ‖lam‖ ≤ L)
    (hy : ∀ x ∈ Ioc 0 X, HasDerivAt y (y₁ x) x)
    (hy₁ : ∀ x ∈ Ioc 0 X,
      HasDerivAt y₁ ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * y₁ x + (lam + E x) * y x)) x)
    (hyc : ContinuousOn y (Icc 0 X)) (hy₁c : ContinuousOn y₁ (Icc 0 X))
    (hE : ∀ x ∈ Icc 0 X, 0 ≤ E x) (hEε : ∀ x ∈ Icc 0 X, E x ≤ ε)
    (hH : ∀ x ∈ Ioc 0 X, HasDerivAt H (H₁ x) x)
    (hH₁ : ∀ x ∈ Ioc 0 X,
      HasDerivAt H₁ ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * H₁ x + (lam + ((0 : ℝ) : ℂ)) * H x)) x)
    (hHc : ContinuousOn H (Icc 0 X)) (hH₁c : ContinuousOn H₁ (Icc 0 X))
    (hS : ∀ x ∈ Icc 0 X, ‖H x‖ ≤ S) (hHX : H X ≠ 0) :
    ∀ x ∈ Icc 0 X, ‖y x - y X / H X * H x‖ ≤
      (‖y₁ X - y X / H X * H₁ X‖ + 2 * ε * ‖y X / H X‖ * S / (1 + 2 * (a + L + ε))) *
        Real.exp (1 + 2 * (a + L + ε)) := by
  have hν : 0 < ν := by linarith
  have hε0 : 0 ≤ ε := (hE 0 ⟨le_rfl, hX⟩).trans (hEε 0 ⟨le_rfl, hX⟩)
  have hL0 : 0 ≤ L := (norm_nonneg _).trans hL
  set K := 1 + 2 * (a + L + ε) with hKd
  have hK : 0 < K := by rw [hKd]; positivity
  set c := y X / H X with hcd
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0 ⟨le_rfl, hX⟩)
  set v : ℝ → ℂ × ℂ := fun x => (y x - c * H x, y₁ x - c * H₁ x) with hv
  set v' : ℝ → ℂ × ℂ := fun x => (y₁ x - c * H₁ x, (ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) *
    (y₁ x - c * H₁ x) + (lam + E x) * (y x - c * H x)) + (ν : ℂ)⁻¹ * ((E x : ℂ) * (c * H x)))
    with hv'
  have hvc : ContinuousOn v (Icc 0 X) :=
    (hyc.sub (continuousOn_const.mul hHc)).prodMk (hy₁c.sub (continuousOn_const.mul hH₁c))
  have hvd : ∀ x ∈ Ioc 0 X, HasDerivAt v (v' x) x := by
    intro x hx
    have h1 := (hy x hx).sub ((hH x hx).const_mul c)
    have h2 := (hy₁ x hx).sub ((hH₁ x hx).const_mul c)
    refine h1.prodMk (h2.congr_deriv ?_)
    push_cast
    ring
  have hb : ∀ x ∈ Ioc 0 X, ‖v' x‖ ≤ K * ‖v x‖ + 2 * ε * ‖c‖ * S := by
    intro x hx
    have hxI : x ∈ Icc 0 X := ⟨hx.1.le, hx.2⟩
    have h1 := cold_system_bound hν1 ha hx.1.le (hx.2.trans hX1) hL (hE x hxI) (hEε x hxI)
      (y x - c * H x) (y₁ x - c * H₁ x)
    have hsplit : v' x = ((y₁ x - c * H₁ x, (ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) *
        (y₁ x - c * H₁ x) + (lam + E x) * (y x - c * H x))) : ℂ × ℂ) +
        ((0 : ℂ), (ν : ℂ)⁻¹ * ((E x : ℂ) * (c * H x))) := by
      simp only [hv', Prod.mk_add_mk, add_zero]
    have h2 : ‖(((0 : ℂ), (ν : ℂ)⁻¹ * ((E x : ℂ) * (c * H x))) : ℂ × ℂ)‖ ≤ 2 * ε * ‖c‖ * S := by
      rw [Prod.norm_def, norm_zero]
      refine max_le (by positivity) ?_
      have hνi : ‖(ν : ℂ)⁻¹‖ ≤ 2 := by
        rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν]
        rw [inv_le_comm₀ hν two_pos]; linarith
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hE x hxI)]
      have hEx := hEε x hxI
      have hHx := hS x hxI
      calc ‖(ν : ℂ)⁻¹‖ * (E x * (‖c‖ * ‖H x‖)) ≤ 2 * (ε * (‖c‖ * S)) :=
            mul_le_mul hνi (mul_le_mul hEx (mul_le_mul_of_nonneg_left hHx (norm_nonneg _))
              (by positivity) hε0) (mul_nonneg (hE x hxI) (by positivity)) (by norm_num)
        _ = 2 * ε * ‖c‖ * S := by ring
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    have hv_eq : v x = (y x - c * H x, y₁ x - c * H₁ x) := rfl
    rw [hv_eq]
    linarith
  have hgr := gronwall_backward_forced hX hK (by positivity) hvc hvd hb
  intro x hx
  have h := hgr x hx
  have hvX : v X = (0, y₁ X - c * H₁ X) := by
    simp only [hv, hcd]
    congr 1
    field_simp
    ring
  have hnvX : ‖v X‖ = ‖y₁ X - c * H₁ X‖ := by
    rw [hvX, Prod.norm_def, norm_zero]
    exact max_eq_right (norm_nonneg _)
  have hfst : ‖y x - c * H x‖ ≤ ‖v x‖ := norm_fst_le (v x)
  have hexp : Real.exp (K * (X - x)) ≤ Real.exp K := by
    apply Real.exp_le_exp.mpr
    have h1 : X - x ≤ 1 := by linarith [hx.1]
    have h2 : 0 ≤ X - x := by linarith [hx.2]
    nlinarith
  have hpos : 0 ≤ ‖v X‖ + 2 * ε * ‖c‖ * S / K := by positivity
  calc ‖y x - c * H x‖ ≤ ‖v x‖ := hfst
    _ ≤ (‖v X‖ + 2 * ε * ‖c‖ * S / K) * Real.exp (K * (X - x)) := h
    _ ≤ (‖v X‖ + 2 * ε * ‖c‖ * S / K) * Real.exp K := mul_le_mul_of_nonneg_left hexp hpos
    _ = _ := by rw [hnvX]

end ColdCompare

section ColdShape

/-- **The free even solution is a Kummer function**: `H(x) = M(λ/(2a), 1/2, ax²/(2d))` for the
free even solution of `dH'' - axH' = λH`. -/
lemma freeH_eq_kumM {d a : ℝ} (hd : 0 < d) (ha : a ≠ 0) (lam : ℂ) (x : ℝ) :
    freeH d a (lam - a) x = kumM (lam / (2 * a)) (a * x ^ 2 / (2 * d)) := by
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have h := (serSol_kummer_transform hd a (lam / (2 * a)) x).1
  have e : 2 * (a : ℂ) * (lam / (2 * a)) - a = lam - a := by field_simp
  rw [e] at h
  unfold freeH
  rw [h, serSol_kummer hd a, ← mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
  push_cast
  simp

lemma kumG_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ kumG s := by
  unfold kumG
  exact tsum_nonneg fun n => mul_nonneg (gCoef_pos n).le (pow_nonneg hs _)

lemma kumG_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : kumG s ≤ kumG t := by
  unfold kumG
  refine (kumG_summable s).tsum_le_tsum (fun n => ?_) (kumG_summable t)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hst _) (gCoef_pos n).le

/-- **Upper cold shape**: `|M(b, 1/2, s)| ≤ 1 + 2|b|G(s)` when `4|b|w(b, s) ≤ 1`. -/
lemma kumM_upper {b : ℂ} {s : ℝ} (hb : ‖b‖ ≤ 1 / 4) (hs : 0 ≤ s) (hw : 4 * ‖b‖ * kumW b s ≤ 1) :
    ‖kumM b s‖ ≤ 1 + 2 * ‖b‖ * kumG s := by
  have h := kumM_small hb hs
  have hG := kumG_nonneg hs
  have h2 : 4 * ‖b‖ ^ 2 * kumW b s * kumG s ≤ ‖b‖ * kumG s := by
    have e : 4 * ‖b‖ ^ 2 * kumW b s * kumG s = ‖b‖ * kumG s * (4 * ‖b‖ * kumW b s) := by ring
    rw [e]; exact mul_le_of_le_one_right (by positivity) hw
  have h3 : ‖1 + b * (kumG s : ℂ)‖ ≤ 1 + ‖b‖ * kumG s := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hG]
  calc ‖kumM b s‖ = ‖(kumM b s - 1 - b * kumG s) + (1 + b * kumG s)‖ := by ring_nf
    _ ≤ ‖kumM b s - 1 - b * kumG s‖ + ‖1 + b * (kumG s : ℂ)‖ := norm_add_le _ _
    _ ≤ ‖b‖ * kumG s + (1 + ‖b‖ * kumG s) := add_le_add (h.trans h2) h3
    _ = 1 + 2 * ‖b‖ * kumG s := by ring

/-- **Lower cold shape**: `|M(b, 1/2, s)| ≥ |b|G(s)/2` when `16|b|w(b, s) ≤ 1` and `|b|G(s) ≥ 4`. -/
lemma kumM_lower {b : ℂ} {s : ℝ} (hb : ‖b‖ ≤ 1 / 4) (hs : 0 ≤ s) (hw : 16 * ‖b‖ * kumW b s ≤ 1)
    (hB : 4 ≤ ‖b‖ * kumG s) :
    ‖b‖ * kumG s / 2 ≤ ‖kumM b s‖ := by
  have h := kumM_small hb hs
  have hG := kumG_nonneg hs
  have h2 : 4 * ‖b‖ ^ 2 * kumW b s * kumG s ≤ ‖b‖ * kumG s / 4 := by
    have e : 4 * ‖b‖ ^ 2 * kumW b s * kumG s = ‖b‖ * kumG s * (16 * ‖b‖ * kumW b s) / 4 := by
      ring
    rw [e]
    have := mul_le_of_le_one_right (show 0 ≤ ‖b‖ * kumG s by positivity) hw
    linarith
  have h3 : ‖b‖ * kumG s - 1 ≤ ‖1 + b * (kumG s : ℂ)‖ := by
    have := norm_sub_norm_le (b * (kumG s : ℂ)) (-1)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hG, norm_neg, norm_one,
      sub_neg_eq_add, add_comm] at this
    exact this
  have h4 : ‖1 + b * (kumG s : ℂ)‖ ≤ ‖kumM b s‖ + ‖kumM b s - 1 - b * kumG s‖ := by
    have := norm_sub_le (kumM b s) (kumM b s - 1 - b * kumG s)
    have e : kumM b s - (kumM b s - 1 - b * kumG s) = 1 + b * (kumG s : ℂ) := by ring
    rw [e] at this
    exact this
  linarith [h.trans h2]

/-- **`G` at the cold cut**: `G(s) ≥ √πe^s/(2√s)` for `s ≥ 12` with `s³ ≥ 2K'`. -/
lemma kumG_lower {s : ℝ} (hs : 12 ≤ s) (hs3 : 2 * (7 * (672 * Real.exp 6 + 12) + 12) ≤ s ^ 3) :
    Real.sqrt π * Real.exp s / (2 * Real.sqrt s) ≤ kumG s := by
  have h := kumG_asymp hs
  have hs0 : 0 < s := by linarith
  have hq : 0 < Real.sqrt π * Real.exp s / Real.sqrt s := by
    have := Real.sqrt_pos.mpr Real.pi_pos
    have := Real.sqrt_pos.mpr hs0
    positivity
  have hK : (7 * (672 * Real.exp 6 + 12) + 12) / s ^ 3 ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hbase : 1 ≤ 1 + 1 / (2 * s) + 3 / (4 * s ^ 2) := by
    have : 0 ≤ 1 / (2 * s) + 3 / (4 * s ^ 2) := by positivity
    linarith
  have h1 : 1 / 2 ≤ kumG s / (Real.sqrt π * Real.exp s / Real.sqrt s) := by
    have := (abs_le.mp h).1
    linarith
  rw [le_div_iff₀ hq] at h1
  have e : Real.sqrt π * Real.exp s / (2 * Real.sqrt s) =
      1 / 2 * (Real.sqrt π * Real.exp s / Real.sqrt s) := by
    field_simp
  rw [e]; exact h1

end ColdShape

section ColdIntegral

variable {ν a X : ℝ}

/-- **The Gaussian factor of the growing part**: `m(x)e^{2(s - s_X)} ≤ e^{-aX²/2}` on `[0, X]`,
`s = ax²/(2ν)`, `ν ≤ 2`. -/
lemma cold_gauss_factor (ha : 0 ≤ a) (hν : 0 < ν) (hν2 : ν ≤ 2) {x : ℝ} (hx0 : 0 ≤ x)
    (hxX : x ≤ X) :
    ouW a x * Real.exp (2 * (a * x ^ 2 / (2 * ν) - a * X ^ 2 / (2 * ν))) ≤
      Real.exp (-(a * X ^ 2 / 2)) := by
  rw [ouW, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hx2 : x ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ hx0 hxX 2
  have hk : 0 ≤ 1 / ν - 1 / 2 := by
    rw [sub_nonneg, div_le_div_iff₀ (by norm_num) hν]; linarith
  have e : -(a * x ^ 2 / 2) + 2 * (a * x ^ 2 / (2 * ν) - a * X ^ 2 / (2 * ν)) =
      a * x ^ 2 * (1 / ν - 1 / 2) - a * X ^ 2 / ν := by field_simp; ring
  have e2 : -(a * X ^ 2 / 2) = a * X ^ 2 * (1 / ν - 1 / 2) - a * X ^ 2 / ν := by field_simp; ring
  rw [e, e2]
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx2 ha) hk
  linarith

/-- **The cold ratio bound**: for the free solution `H(x) = M(b, 1/2, ax²/(2ν))` with the Kummer
smallness at the cut, `|H(x)/H(X)| ≤ 2/B + (16/√π)√s_Xe^{s - s_X}` on `[0, X]`,
`B = |b|G(s_X)`. -/
lemma cold_ratio_bound (ha : 0 < a) (hν : 0 < ν) {b : ℂ} (hb : ‖b‖ ≤ 1 / 4) (hX : 0 ≤ X)
    (hw : 16 * ‖b‖ * kumW b (a * X ^ 2 / (2 * ν)) ≤ 1)
    (hB : 4 ≤ ‖b‖ * kumG (a * X ^ 2 / (2 * ν)))
    (hsX : 12 ≤ a * X ^ 2 / (2 * ν))
    (hs3 : 2 * (7 * (672 * Real.exp 6 + 12) + 12) ≤ (a * X ^ 2 / (2 * ν)) ^ 3)
    {x : ℝ} (hx0 : 0 ≤ x) (hxX : x ≤ X) :
    ‖kumM b (a * x ^ 2 / (2 * ν))‖ / ‖kumM b (a * X ^ 2 / (2 * ν))‖ ≤
      2 / (‖b‖ * kumG (a * X ^ 2 / (2 * ν))) + 16 / Real.sqrt π *
        Real.sqrt (a * X ^ 2 / (2 * ν)) *
          Real.exp (a * x ^ 2 / (2 * ν) - a * X ^ 2 / (2 * ν)) := by
  set s := a * x ^ 2 / (2 * ν) with hsd
  set sX := a * X ^ 2 / (2 * ν) with hsXd
  have hs0 : 0 ≤ s := by positivity
  have hssX : s ≤ sX := by
    rw [hsd, hsXd]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hx0 hxX 2) ha.le) (by positivity)
  have hwX : kumW b s ≤ kumW b sX := by
    unfold kumW
    apply kum_weight_mono
    exact Nat.add_le_add_right (Nat.ceil_mono (show 4 * s ≤ 4 * sX by linarith)) 1
  have hw4 : 4 * ‖b‖ * kumW b s ≤ 1 := by
    have hb0 : 0 ≤ ‖b‖ := norm_nonneg _
    have hW0 : 0 ≤ kumW b sX := by
      unfold kumW; exact mul_nonneg (harmR_nonneg _) (Real.exp_pos _).le
    have h1 := mul_le_mul_of_nonneg_left hwX hb0
    have h2 : 0 ≤ ‖b‖ * kumW b sX := mul_nonneg hb0 hW0
    linarith
  have hup := kumM_upper hb hs0 hw4
  have hlow := kumM_lower hb (by linarith) hw hB
  have hGX := kumG_lower hsX hs3
  have hGs : kumG s ≤ 2 * Real.exp s := KummerFrame.kumG_le_two_exp hs0
  set B := ‖b‖ * kumG sX with hBd
  have hB0 : 0 < B := by linarith
  have hb0 : 0 < ‖b‖ := by
    by_contra h0
    push_neg at h0
    have : ‖b‖ = 0 := le_antisymm h0 (norm_nonneg _)
    rw [hBd, this, zero_mul] at hB; linarith
  have hGXpos : 0 < kumG sX := by
    have := Real.sqrt_pos.mpr Real.pi_pos
    have := Real.sqrt_pos.mpr (show 0 < sX by linarith)
    exact lt_of_lt_of_le (by positivity) hGX
  have hMX : 0 < ‖kumM b sX‖ := lt_of_lt_of_le (by positivity) hlow
  rw [div_le_iff₀ hMX]
  -- `|H(x)| ≤ (2/B + 4G(s)/G(s_X))·B/2 ≤ (...)|H(X)|`
  have hratio : 4 * kumG s / kumG sX ≤ 16 / Real.sqrt π * Real.sqrt sX * Real.exp (s - sX) := by
    have hsq : 0 < Real.sqrt sX := Real.sqrt_pos.mpr (by linarith)
    have hpi : 0 < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
    rw [div_le_iff₀ hGXpos]
    calc 4 * kumG s ≤ 4 * (2 * Real.exp s) := by linarith
      _ = 16 / Real.sqrt π * Real.sqrt sX * Real.exp (s - sX) *
            (Real.sqrt π * Real.exp sX / (2 * Real.sqrt sX)) := by
          rw [Real.exp_sub]; field_simp; ring
      _ ≤ 16 / Real.sqrt π * Real.sqrt sX * Real.exp (s - sX) * kumG sX :=
          mul_le_mul_of_nonneg_left hGX (by positivity)
  have hkey : ‖kumM b s‖ ≤ (2 / B + 4 * kumG s / kumG sX) * (B / 2) := by
    have e : (2 / B + 4 * kumG s / kumG sX) * (B / 2) = 1 + 2 * ‖b‖ * kumG s := by
      rw [hBd]; field_simp; ring
    rw [e]; exact hup
  calc ‖kumM b s‖ ≤ (2 / B + 4 * kumG s / kumG sX) * (B / 2) := hkey
    _ ≤ (2 / B + 16 / Real.sqrt π * Real.sqrt sX * Real.exp (s - sX)) * ‖kumM b sX‖ := by
        apply mul_le_mul (by linarith) hlow (by positivity) (by positivity)

lemma kumW_mono (b : ℂ) {s t : ℝ} (hst : s ≤ t) : kumW b s ≤ kumW b t := by
  unfold kumW
  apply kum_weight_mono
  exact Nat.add_le_add_right (Nat.ceil_mono (show 4 * s ≤ 4 * t by linarith)) 1

lemma kumW_nonneg (b : ℂ) (s : ℝ) : 0 ≤ kumW b s := by
  unfold kumW; exact mul_nonneg (harmR_nonneg _) (Real.exp_pos _).le

set_option maxHeartbeats 1000000 in
/-- **The cold continuation in the Gaussian norm** (equation `centralprojv4:columnpoint`, cold
part): if `y` solves the cold fuel equation on `(0, X]` (`0 ≤ E ≤ ε`), the free solution
`H = M(b, 1/2, ax²/(2ν))`, `b = λ/(2a)`, has the Kummer smallness and `B = |b|G(s_X) ≥ 4` at the cut,
and the Robin defect is `|y'(X) - (H'/H)(X)y(X)| ≤ δ_D|y(X)|`, then
`∫_0^X m|y|² ≤ 3X|y(X)|²(4/B² + (256/π)s_Xe^{-aX²/2} + T²)`, `T = (δ_D + 10ε/K)e^K`,
`K = 1 + 2(a + L + ε)`. -/
theorem cold_integral_bound (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hX : 0 ≤ X)
    (hX1 : X ≤ 1) {y y₁ : ℝ → ℂ} {E : ℝ → ℝ} {lam : ℂ} {L ε δD : ℝ} (hL : ‖lam‖ ≤ L)
    (hy : ∀ x ∈ Ioc 0 X, HasDerivAt y (y₁ x) x)
    (hy₁ : ∀ x ∈ Ioc 0 X,
      HasDerivAt y₁ ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * y₁ x + (lam + E x) * y x)) x)
    (hyc : ContinuousOn y (Icc 0 X)) (hy₁c : ContinuousOn y₁ (Icc 0 X))
    (hE : ∀ x ∈ Icc 0 X, 0 ≤ E x) (hEε : ∀ x ∈ Icc 0 X, E x ≤ ε)
    (hb : ‖lam / (2 * a)‖ ≤ 1 / 4)
    (hw : 16 * ‖lam / (2 * a)‖ * kumW (lam / (2 * a)) (a * X ^ 2 / (2 * ν)) ≤ 1)
    (hB : 4 ≤ ‖lam / (2 * a)‖ * kumG (a * X ^ 2 / (2 * ν)))
    (hsX : 12 ≤ a * X ^ 2 / (2 * ν))
    (hs3 : 2 * (7 * (672 * Real.exp 6 + 12) + 12) ≤ (a * X ^ 2 / (2 * ν)) ^ 3)
    (hδD : 0 ≤ δD)
    (hD : ‖y₁ X - y X / freeH ν a (lam - a) X * freeH1 ν a (lam - a) X‖ ≤ δD * ‖y X‖) :
    ∫ x in (0 : ℝ)..X, ouW a x * ‖y x‖ ^ 2 ≤
      X * (3 * ‖y X‖ ^ 2 * (4 / (‖lam / (2 * a)‖ * kumG (a * X ^ 2 / (2 * ν))) ^ 2 +
        256 / π * (a * X ^ 2 / (2 * ν)) * Real.exp (-(a * X ^ 2 / 2)) +
        ((δD + 10 * ε / (1 + 2 * (a + L + ε))) * Real.exp (1 + 2 * (a + L + ε))) ^ 2)) := by
  have hν : 0 < ν := by linarith
  have ha0 : a ≠ 0 := ha.ne'
  set b := lam / (2 * a) with hbd
  set sX := a * X ^ 2 / (2 * ν) with hsXd
  set B := ‖b‖ * kumG sX with hBd
  set K := 1 + 2 * (a + L + ε) with hKd
  set T := (δD + 10 * ε / K) * Real.exp K with hTd
  have hε0 : 0 ≤ ε := (hE 0 ⟨le_rfl, hX⟩).trans (hEε 0 ⟨le_rfl, hX⟩)
  have hL0 : 0 ≤ L := (norm_nonneg _).trans hL
  have hK : 0 < K := by rw [hKd]; positivity
  have hB0 : 0 < B := by linarith
  have hT0 : 0 ≤ T := by rw [hTd]; positivity
  have hHk : ∀ x, freeH ν a (lam - a) x = kumM b (a * x ^ 2 / (2 * ν)) := fun x =>
    freeH_eq_kumM hν ha0 lam x
  -- the cold shape of `H`
  have hHX : B / 2 ≤ ‖freeH ν a (lam - a) X‖ := by
    rw [hHk]; exact kumM_lower hb (by positivity) hw hB
  have hHXpos : 0 < ‖freeH ν a (lam - a) X‖ := lt_of_lt_of_le (by positivity) hHX
  have hHXne : freeH ν a (lam - a) X ≠ 0 := norm_pos_iff.mp hHXpos
  have hS : ∀ x ∈ Icc 0 X, ‖freeH ν a (lam - a) x‖ ≤ 1 + 2 * B := by
    intro x hx
    have hs0 : 0 ≤ a * x ^ 2 / (2 * ν) := by positivity
    have hssX : a * x ^ 2 / (2 * ν) ≤ sX := by
      rw [hsXd]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hx.1 hx.2 2) ha.le) (by positivity)
    have hw4 : 4 * ‖b‖ * kumW b (a * x ^ 2 / (2 * ν)) ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_left (kumW_mono b hssX) (norm_nonneg b)
      have h2 : 0 ≤ ‖b‖ * kumW b sX := mul_nonneg (norm_nonneg _) (kumW_nonneg _ _)
      linarith
    rw [hHk]
    refine (kumM_upper hb hs0 hw4).trans ?_
    have := mul_le_mul_of_nonneg_left (kumG_mono hs0 hssX) (norm_nonneg b)
    rw [hBd]; linarith
  -- the actual-free difference
  have hdiff := cold_difference_bound hν1 hν2 ha.le hX hX1 hL hy hy₁ hyc hy₁c hE hEε
    (fun x _ => freeH_hasDerivAt hν a (lam - a) x)
    (fun x _ => freeH_cold_form (a := a) hν lam x)
    (continuous_freeH hν a (lam - a)).continuousOn (continuous_freeH1 hν a (lam - a)).continuousOn
    hS hHXne
  have hcS : ‖y X / freeH ν a (lam - a) X‖ * (1 + 2 * B) ≤ 5 * ‖y X‖ := by
    rw [norm_div, div_mul_eq_mul_div, div_le_iff₀ hHXpos]
    have h1 : ‖y X‖ * (1 + 2 * B) ≤ ‖y X‖ * (5 * (B / 2)) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _); linarith
    have h2 : ‖y X‖ * (5 * (B / 2)) ≤ 5 * ‖y X‖ * ‖freeH ν a (lam - a) X‖ := by
      have := mul_le_mul_of_nonneg_left hHX (show 0 ≤ 5 * ‖y X‖ by positivity)
      linarith
    linarith
  have hd : ∀ x ∈ Icc 0 X, ‖y x - y X / freeH ν a (lam - a) X * freeH ν a (lam - a) x‖ ≤
      T * ‖y X‖ := by
    intro x hx
    refine (hdiff x hx).trans ?_
    rw [hTd]
    have h1 : 2 * ε * ‖y X / freeH ν a (lam - a) X‖ * (1 + 2 * B) / K ≤ 10 * ε / K * ‖y X‖ := by
      rw [div_le_iff₀ hK]
      have := mul_le_mul_of_nonneg_left hcS (show 0 ≤ 2 * ε by positivity)
      have e : 10 * ε / K * ‖y X‖ * K = 10 * ε * ‖y X‖ := by field_simp
      rw [e]; nlinarith
    have hexp := (Real.exp_pos K).le
    calc (‖y₁ X - y X / freeH ν a (lam - a) X * freeH1 ν a (lam - a) X‖ +
          2 * ε * ‖y X / freeH ν a (lam - a) X‖ * (1 + 2 * B) / K) * Real.exp K
        ≤ (δD * ‖y X‖ + 10 * ε / K * ‖y X‖) * Real.exp K :=
          mul_le_mul_of_nonneg_right (add_le_add hD h1) hexp
      _ = (δD + 10 * ε / K) * Real.exp K * ‖y X‖ := by ring
  -- the pointwise bound
  set Q := 16 / Real.sqrt π * Real.sqrt sX with hQd
  have hpt : ∀ x ∈ Icc 0 X, ouW a x * ‖y x‖ ^ 2 ≤
      3 * ‖y X‖ ^ 2 * (4 / B ^ 2 + 256 / π * sX * Real.exp (-(a * X ^ 2 / 2)) + T ^ 2) := by
    intro x hx
    have hr := cold_ratio_bound ha hν hb hX hw hB hsX hs3 hx.1 hx.2
    rw [← hHk x, ← hHk X] at hr
    set s := a * x ^ 2 / (2 * ν) with hsd
    set R := Real.exp (s - sX) with hRd
    have hR0 : 0 ≤ R := (Real.exp_pos _).le
    have hcH : ‖y X / freeH ν a (lam - a) X * freeH ν a (lam - a) x‖ ≤
        ‖y X‖ * (2 / B + Q * R) := by
      rw [norm_mul, norm_div, div_mul_eq_mul_div, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (by rw [hQd, hRd]; exact hr) (norm_nonneg _)
    have hyx : ‖y x‖ ≤ ‖y X‖ * (2 / B + Q * R + T) := by
      have := norm_sub_norm_le (y x) (y X / freeH ν a (lam - a) X * freeH ν a (lam - a) x)
      have h2 := hd x hx
      nlinarith
    have hm0 : 0 < ouW a x := ouW_pos a x
    have hm1 : ouW a x ≤ 1 := by
      unfold ouW; apply Real.exp_le_one_iff.mpr
      have : 0 ≤ a * x ^ 2 / 2 := by have := hx.1; positivity
      linarith
    have hgf := cold_gauss_factor ha.le hν (by linarith) hx.1 hx.2
    have hR2 : ouW a x * R ^ 2 ≤ Real.exp (-(a * X ^ 2 / 2)) := by
      have e : R ^ 2 = Real.exp (2 * (s - sX)) := by
        rw [hRd, sq, ← Real.exp_add]; ring_nf
      rw [e]; exact hgf
    have hQ2 : Q ^ 2 = 256 / π * sX := by
      rw [hQd, mul_pow, div_pow, Real.sq_sqrt Real.pi_pos.le,
        Real.sq_sqrt (show (0 : ℝ) ≤ sX by linarith)]
      ring
    have hy0 := norm_nonneg (y x)
    have hsq : ‖y x‖ ^ 2 ≤ ‖y X‖ ^ 2 * (3 * ((2 / B) ^ 2 + (Q * R) ^ 2 + T ^ 2)) := by
      have h1 : ‖y x‖ ^ 2 ≤ (‖y X‖ * (2 / B + Q * R + T)) ^ 2 :=
        pow_le_pow_left₀ hy0 hyx 2
      have h2 : (2 / B + Q * R + T) ^ 2 ≤ 3 * ((2 / B) ^ 2 + (Q * R) ^ 2 + T ^ 2) := by
        nlinarith [sq_nonneg (2 / B - Q * R), sq_nonneg (2 / B - T), sq_nonneg (Q * R - T)]
      calc ‖y x‖ ^ 2 ≤ (‖y X‖ * (2 / B + Q * R + T)) ^ 2 := h1
        _ = ‖y X‖ ^ 2 * (2 / B + Q * R + T) ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
    calc ouW a x * ‖y x‖ ^ 2 ≤ ouW a x * (‖y X‖ ^ 2 * (3 * ((2 / B) ^ 2 + (Q * R) ^ 2 + T ^ 2))) :=
          mul_le_mul_of_nonneg_left hsq hm0.le
      _ = 3 * ‖y X‖ ^ 2 * (4 / B ^ 2 * ouW a x + Q ^ 2 * (ouW a x * R ^ 2) + T ^ 2 * ouW a x) := by
          ring
      _ ≤ 3 * ‖y X‖ ^ 2 * (4 / B ^ 2 * 1 + Q ^ 2 * Real.exp (-(a * X ^ 2 / 2)) + T ^ 2 * 1) := by
          gcongr
      _ = 3 * ‖y X‖ ^ 2 * (4 / B ^ 2 + 256 / π * sX * Real.exp (-(a * X ^ 2 / 2)) + T ^ 2) := by
          rw [hQ2]; ring
  -- integrate
  have hcont : ContinuousOn (fun x => ouW a x * ‖y x‖ ^ 2) (Icc 0 X) :=
    (continuous_ouW a).continuousOn.mul ((continuous_norm.comp_continuousOn hyc).pow 2)
  have hint := intervalIntegral.integral_mono_on (μ := volume) hX
    (hcont.intervalIntegrable_of_Icc hX) intervalIntegrable_const hpt
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
  exact hint

end ColdIntegral

end ThermoBlowup
