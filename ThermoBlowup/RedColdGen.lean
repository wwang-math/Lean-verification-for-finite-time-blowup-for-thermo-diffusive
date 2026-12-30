/-
Copyright (c) 2026. All rights reserved.

# The cold Robin condition for every `z` (the paper's replacement of the even Riccati comparison)

On `[0, X]`, `X ≤ 1`, let `y` solve `νy'' - axy' = (λ + E)y`, `y'(0) = 0`, with `0 ≤ E ≤ ε`, and
let `H` be the free even solution (`E = 0`, `H'(0) = 0`). No sign of `Re λ` is assumed: the
weighted Wronskian `Ω = e^{-ax²/(2ν)}(yH' - y'H)` satisfies `Ω' = -ν⁻¹e^{-ax²/(2ν)}EyH`,
`Ω(0) = 0` (`wronskian_cold`), and the backward propagator bound `‖(y, y')(x)‖ ≤
‖(y, y')(X)‖e^{K(X-x)}`, `K = 1 + 2(a + |λ| + ε)` (`gronwall_backward`), applied to `y` and to
`H`, gives with `c = H'(X)/H(X)` and `A = ν⁻¹εXe^{2K}(1 + |c|)e^{aX²/(2ν)} ≤ 1/2`:
`|y'(X) - cy(X)| ≤ 2A(1 + |c|)|y(X)|` (`cold_robin_gen`). Interior zeros of `y` or `H` are
allowed; only `H(X) ≠ 0` is used. For the fuel solution this is `fuel_cold_robin_gen`; for the
thermal solution (`E = 0`) the Robin condition is exact (`therm_cold_robin_gen`).
-/
import ThermoBlowup.RedFuelSol

open Real Set Filter Topology MeasureTheory
open scoped ComplexConjugate

namespace ThermoBlowup

section Gronwall

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The backward propagator bound**: if `‖v'‖ ≤ K‖v‖` on `(0, X]`, then
`‖v(x)‖ ≤ ‖v(X)‖e^{K(X - x)}` on `[0, X]`. -/
theorem gronwall_backward {v v' : ℝ → F} {X K : ℝ} (hX : 0 ≤ X) (hvc : ContinuousOn v (Icc 0 X))
    (hv : ∀ x ∈ Ioc 0 X, HasDerivAt v (v' x) x) (hK : ∀ x ∈ Ioc 0 X, ‖v' x‖ ≤ K * ‖v x‖) :
    ∀ x ∈ Icc 0 X, ‖v x‖ ≤ ‖v X‖ * Real.exp (K * (X - x)) := by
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
  have hbd : ∀ t ∈ Ico 0 X, ‖-v' (X - t)‖ ≤ K * ‖g t‖ + 0 := by
    intro t ht
    have hx : X - t ∈ Ioc 0 X := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [norm_neg, add_zero]
    exact hK (X - t) hx
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le hgc hgd (le_refl ‖g 0‖) hbd
  intro x hx
  have ht : X - x ∈ Icc 0 X := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have h := hgr (X - x) ht
  rw [gronwallBound_ε0] at h
  simp only [hg, sub_sub_cancel, sub_zero] at h
  calc ‖v x‖ ≤ ‖v X‖ * Real.exp (K * (X - x)) := by
        convert h using 2
  _ = ‖v X‖ * Real.exp (K * (X - x)) := rfl

end Gronwall

section ColdGen

variable {ν a X : ℝ}

/-- The derivative bound of the first-order system `(y, y')' = (y', ν⁻¹(axy' + (λ + E)y))`. -/
lemma cold_system_bound {ν a x L ε : ℝ} (hν1 : 1 / 2 ≤ ν) (ha : 0 ≤ a) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) {lam : ℂ} (hL : ‖lam‖ ≤ L) {e : ℝ} (he0 : 0 ≤ e) (he : e ≤ ε) (p q : ℂ) :
    ‖((q, (ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * q + (lam + e) * p)) : ℂ × ℂ)‖ ≤
      (1 + 2 * (a + L + ε)) * ‖((p, q) : ℂ × ℂ)‖ := by
  have hν : 0 < ν := by linarith
  have hL0 : 0 ≤ L := (norm_nonneg _).trans hL
  have hε0 : 0 ≤ ε := he0.trans he
  have hp : ‖p‖ ≤ ‖((p, q) : ℂ × ℂ)‖ := norm_fst_le ((p, q) : ℂ × ℂ)
  have hq : ‖q‖ ≤ ‖((p, q) : ℂ × ℂ)‖ := norm_snd_le ((p, q) : ℂ × ℂ)
  set N := ‖((p, q) : ℂ × ℂ)‖ with hN
  have hN0 : 0 ≤ N := norm_nonneg _
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · calc ‖q‖ ≤ N := hq
      _ ≤ (1 + 2 * (a + L + ε)) * N := le_mul_of_one_le_left hN0 (by linarith)
  · have hνi : ‖(ν : ℂ)⁻¹‖ ≤ 2 := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν]
      rw [inv_le_comm₀ hν two_pos]; linarith
    have hax : ‖((a * x : ℝ) : ℂ)‖ ≤ a := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      nlinarith
    have hle : ‖lam + (e : ℂ)‖ ≤ L + ε := by
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg he0]
      linarith
    calc ‖(ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * q + (lam + e) * p)‖
        ≤ 2 * (a * N + (L + ε) * N) := by
          rw [norm_mul]
          refine mul_le_mul hνi ?_ (norm_nonneg _) (by norm_num)
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
          exact add_le_add (mul_le_mul hax hq (norm_nonneg _) ha)
            (mul_le_mul hle hp (norm_nonneg _) (by linarith))
      _ = 2 * (a + L + ε) * N := by ring
      _ ≤ (1 + 2 * (a + L + ε)) * N := by nlinarith

/-- **The weighted Wronskian identity** `Ω(X) = -ν⁻¹∫_0^X e^{-ax²/(2ν)}EyH`,
`Ω = e^{-ax²/(2ν)}(yH' - y'H)`, for no sign of `Re λ`. -/
theorem wronskian_cold (hν : 0 < ν) (hX : 0 ≤ X) {y y₁ H H₁ : ℝ → ℂ} {E : ℝ → ℝ} {lam : ℂ}
    (hy : ∀ x ∈ Ioo 0 X, HasDerivAt y (y₁ x) x)
    (hy₁ : ∀ x ∈ Ioo 0 X,
      HasDerivAt y₁ ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * y₁ x + (lam + E x) * y x)) x)
    (hyc : ContinuousOn y (Icc 0 X)) (hy₁c : ContinuousOn y₁ (Icc 0 X))
    (hEc : ContinuousOn E (Icc 0 X)) (hneu : y₁ 0 = 0)
    (hH : ∀ x ∈ Ioo 0 X, HasDerivAt H (H₁ x) x)
    (hH₁ : ∀ x ∈ Ioo 0 X,
      HasDerivAt H₁ ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * H₁ x + (lam + ((0 : ℝ) : ℂ)) * H x)) x)
    (hHc : ContinuousOn H (Icc 0 X)) (hH₁c : ContinuousOn H₁ (Icc 0 X)) (hneuH : H₁ 0 = 0) :
    (Real.exp (-(a * X ^ 2 / (2 * ν))) : ℂ) * (y X * H₁ X - y₁ X * H X) =
      ∫ x in (0 : ℝ)..X, -((ν : ℂ)⁻¹ * (Real.exp (-(a * x ^ 2 / (2 * ν))) : ℂ) *
        ((E x : ℂ) * y x * H x)) := by
  set Ω : ℝ → ℂ := fun x => (Real.exp (-(a * x ^ 2 / (2 * ν))) : ℂ) * (y x * H₁ x - y₁ x * H x)
    with hΩ
  set Ω' : ℝ → ℂ := fun x => -((ν : ℂ)⁻¹ * (Real.exp (-(a * x ^ 2 / (2 * ν))) : ℂ) *
    ((E x : ℂ) * y x * H x)) with hΩ'
  have hΩd : ∀ x ∈ Ioo 0 X, HasDerivAt Ω (Ω' x) x := by
    intro x hx
    have he : HasDerivAt (fun t => (Real.exp (-(a * t ^ 2 / (2 * ν))) : ℂ))
        ((Real.exp (-(a * x ^ 2 / (2 * ν))) * (-(a * x / ν)) : ℝ) : ℂ) x := by
      have h1 : HasDerivAt (fun t : ℝ => -(a * t ^ 2 / (2 * ν))) (-(a * x / ν)) x := by
        have := ((hasDerivAt_pow 2 x).const_mul a).div_const (2 * ν) |>.neg
        convert this using 1
        field_simp
        ring
      exact h1.exp.ofReal_comp
    have := he.mul (((hy x hx).mul (hH₁ x hx)).sub ((hy₁ x hx).mul (hH x hx)))
    refine this.congr_deriv ?_
    have hν' : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν.ne'
    simp only [hΩ', Pi.mul_apply, Pi.sub_apply]
    push_cast
    field_simp
    ring
  have hΩc : ContinuousOn Ω (Icc 0 X) :=
    ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp (by fun_prop))).continuousOn).mul
      ((hyc.mul hH₁c).sub (hy₁c.mul hHc))
  have hΩ'c : ContinuousOn Ω' (Icc 0 X) := by
    refine ContinuousOn.neg ?_
    refine (continuousOn_const.mul
      ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp (by fun_prop))).continuousOn)).mul
      (((Complex.continuous_ofReal.comp_continuousOn hEc).mul hyc).mul hHc)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hX hΩc
    (fun x hx => (hΩd x hx).hasDerivWithinAt) (hΩ'c.intervalIntegrable_of_Icc hX)
  have hΩ0 : Ω 0 = 0 := by simp [hΩ, hneu, hneuH]
  rw [hΩ0, sub_zero] at hFTC
  rw [hFTC]

set_option maxHeartbeats 2000000 in
/-- **The cold Robin condition for every `λ`** (the propagator argument): with
`c = H'(X)/H(X)`, `K = 1 + 2(a + L + ε)` and
`A = ν⁻¹εXe^{2K}(1 + |c|)e^{aX²/(2ν)} ≤ 1/2`, `|y'(X) - cy(X)| ≤ 2A(1 + |c|)|y(X)|`. -/
theorem cold_robin_gen (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (ha : 0 ≤ a) (hX : 0 ≤ X) (hX1 : X ≤ 1)
    {y y₁ H H₁ : ℝ → ℂ} {E : ℝ → ℝ} {lam : ℂ} {L ε : ℝ} (hL : ‖lam‖ ≤ L)
    (hy : ∀ x ∈ Ioc 0 X, HasDerivAt y (y₁ x) x)
    (hy₁ : ∀ x ∈ Ioc 0 X,
      HasDerivAt y₁ ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * y₁ x + (lam + E x) * y x)) x)
    (hyc : ContinuousOn y (Icc 0 X)) (hy₁c : ContinuousOn y₁ (Icc 0 X))
    (hEc : ContinuousOn E (Icc 0 X)) (hE : ∀ x ∈ Icc 0 X, 0 ≤ E x)
    (hEε : ∀ x ∈ Icc 0 X, E x ≤ ε) (hneu : y₁ 0 = 0)
    (hH : ∀ x ∈ Ioc 0 X, HasDerivAt H (H₁ x) x)
    (hH₁ : ∀ x ∈ Ioc 0 X,
      HasDerivAt H₁ ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * H₁ x + (lam + ((0 : ℝ) : ℂ)) * H x)) x)
    (hHc : ContinuousOn H (Icc 0 X)) (hH₁c : ContinuousOn H₁ (Icc 0 X)) (hneuH : H₁ 0 = 0)
    (hHX : H X ≠ 0)
    (hA : ν⁻¹ * ε * X * Real.exp (2 * (1 + 2 * (a + L + ε))) * (1 + ‖H₁ X / H X‖) *
      Real.exp (a * X ^ 2 / (2 * ν)) ≤ 1 / 2) :
    ‖y₁ X - H₁ X / H X * y X‖ ≤
      2 * (ν⁻¹ * ε * X * Real.exp (2 * (1 + 2 * (a + L + ε))) * (1 + ‖H₁ X / H X‖) *
        Real.exp (a * X ^ 2 / (2 * ν))) * (1 + ‖H₁ X / H X‖) * ‖y X‖ := by
  have hν : 0 < ν := by linarith
  have hε0 : 0 ≤ ε := (hE 0 ⟨le_rfl, hX⟩).trans (hEε 0 ⟨le_rfl, hX⟩)
  set K := 1 + 2 * (a + L + ε) with hKdef
  have hL0 : 0 ≤ L := (norm_nonneg _).trans hL
  have hK0 : 0 ≤ K := by rw [hKdef]; positivity
  set c := H₁ X / H X with hcdef
  set A := ν⁻¹ * ε * X * Real.exp (2 * K) * (1 + ‖c‖) * Real.exp (a * X ^ 2 / (2 * ν)) with hAdef
  have hA0 : 0 ≤ A := by rw [hAdef]; positivity
  -- the propagator bounds
  have hyb : ∀ x ∈ Icc 0 X, ‖((y x, y₁ x) : ℂ × ℂ)‖ ≤
      ‖((y X, y₁ X) : ℂ × ℂ)‖ * Real.exp (K * (X - x)) := by
    refine gronwall_backward (v := fun x => ((y x, y₁ x) : ℂ × ℂ))
      (v' := fun x => ((y₁ x, (ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * y₁ x + (lam + E x) * y x)) : ℂ × ℂ))
      hX (hyc.prodMk hy₁c) (fun x hx => (hy x hx).prodMk (hy₁ x hx)) fun x hx => ?_
    exact cold_system_bound hν1 ha hx.1.le (hx.2.trans hX1) hL (hE x ⟨hx.1.le, hx.2⟩)
      (hEε x ⟨hx.1.le, hx.2⟩) _ _
  have hHb : ∀ x ∈ Icc 0 X, ‖((H x, H₁ x) : ℂ × ℂ)‖ ≤
      ‖((H X, H₁ X) : ℂ × ℂ)‖ * Real.exp (K * (X - x)) := by
    refine gronwall_backward (v := fun x => ((H x, H₁ x) : ℂ × ℂ))
      (v' := fun x => ((H₁ x, (ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * H₁ x +
        (lam + ((0 : ℝ) : ℂ)) * H x)) : ℂ × ℂ))
      hX (hHc.prodMk hH₁c) (fun x hx => (hH x hx).prodMk (hH₁ x hx)) fun x hx => ?_
    exact cold_system_bound hν1 ha hx.1.le (hx.2.trans hX1) hL le_rfl hε0 _ _
  -- the Wronskian
  have hW := wronskian_cold (a := a) hν hX (y := y) (y₁ := y₁) (H := H) (H₁ := H₁) (E := E)
    (lam := lam) (fun x hx => hy x (Ioo_subset_Ioc_self hx))
    (fun x hx => hy₁ x (Ioo_subset_Ioc_self hx)) hyc hy₁c hEc hneu
    (fun x hx => hH x (Ioo_subset_Ioc_self hx)) (fun x hx => hH₁ x (Ioo_subset_Ioc_self hx))
    hHc hH₁c hneuH
  set D := ‖y₁ X - c * y X‖ with hDdef
  set Ny := ‖((y X, y₁ X) : ℂ × ℂ)‖ with hNy
  have hNy : Ny ≤ (1 + ‖c‖) * ‖y X‖ + D := by
    rw [hNy, Prod.norm_def]
    refine max_le (by nlinarith [norm_nonneg c, norm_nonneg (y X), norm_nonneg (y₁ X - c * y X)])
      ?_
    calc ‖y₁ X‖ = ‖(y₁ X - c * y X) + c * y X‖ := by ring_nf
      _ ≤ D + ‖c‖ * ‖y X‖ := by rw [hDdef, ← norm_mul]; exact norm_add_le _ _
      _ ≤ (1 + ‖c‖) * ‖y X‖ + D := by nlinarith [norm_nonneg (y X)]
  have hNH : ‖((H X, H₁ X) : ℂ × ℂ)‖ ≤ (1 + ‖c‖) * ‖H X‖ := by
    rw [Prod.norm_def]
    have hH₁X : H₁ X = c * H X := by rw [hcdef]; field_simp
    refine max_le (by nlinarith [norm_nonneg c, norm_nonneg (H X)]) ?_
    rw [hH₁X, norm_mul]; nlinarith [norm_nonneg c, norm_nonneg (H X)]
  -- the Wronskian bound
  have hWb : ‖(Real.exp (-(a * X ^ 2 / (2 * ν))) : ℂ) * (y X * H₁ X - y₁ X * H X)‖ ≤
      ν⁻¹ * ε * X * (Ny * Real.exp K) * ((1 + ‖c‖) * ‖H X‖ * Real.exp K) := by
    rw [hW]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := X)
      (C := ν⁻¹ * ε * ((Ny * Real.exp K) * ((1 + ‖c‖) * ‖H X‖ * Real.exp K)))
      (f := fun x => -((ν : ℂ)⁻¹ * (Real.exp (-(a * x ^ 2 / (2 * ν))) : ℂ) *
        ((E x : ℂ) * y x * H x))) ?_
    · rw [sub_zero, abs_of_nonneg hX] at hb
      calc _ ≤ ν⁻¹ * ε * ((Ny * Real.exp K) * ((1 + ‖c‖) * ‖H X‖ * Real.exp K)) * X := hb
        _ = _ := by ring
    · intro x hx
      rw [uIoc_of_le hX] at hx
      have hxI : x ∈ Icc 0 X := ⟨hx.1.le, hx.2⟩
      have hyx : ‖y x‖ ≤ Ny * Real.exp K := by
        have h1 := hyb x hxI
        have h2 : ‖y x‖ ≤ ‖((y x, y₁ x) : ℂ × ℂ)‖ := norm_fst_le ((y x, y₁ x) : ℂ × ℂ)
        have h3 : Real.exp (K * (X - x)) ≤ Real.exp K := by
          apply Real.exp_le_exp.mpr
          have : X - x ≤ 1 := by linarith [hx.1, hX1]
          have : 0 ≤ X - x := by linarith [hx.2]
          nlinarith
        calc ‖y x‖ ≤ Ny * Real.exp (K * (X - x)) := h2.trans h1
          _ ≤ Ny * Real.exp K := mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
      have hHx : ‖H x‖ ≤ (1 + ‖c‖) * ‖H X‖ * Real.exp K := by
        have h1 := hHb x hxI
        have h2 : ‖H x‖ ≤ ‖((H x, H₁ x) : ℂ × ℂ)‖ := norm_fst_le ((H x, H₁ x) : ℂ × ℂ)
        have h3 : Real.exp (K * (X - x)) ≤ Real.exp K := by
          apply Real.exp_le_exp.mpr
          have : X - x ≤ 1 := by linarith [hx.1, hX1]
          have : 0 ≤ X - x := by linarith [hx.2]
          nlinarith
        calc ‖H x‖ ≤ ‖((H X, H₁ X) : ℂ × ℂ)‖ * Real.exp (K * (X - x)) := h2.trans h1
          _ ≤ ((1 + ‖c‖) * ‖H X‖) * Real.exp K :=
            mul_le_mul hNH h3 (Real.exp_pos _).le (by positivity)
      simp only [norm_neg, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hν, abs_of_pos (Real.exp_pos _), abs_of_nonneg (hE x hxI)]
      have h1 : Real.exp (-(a * x ^ 2 / (2 * ν))) ≤ 1 := by
        apply Real.exp_le_one_iff.mpr
        have : 0 ≤ a * x ^ 2 / (2 * ν) := by positivity
        linarith
      have hEx := hEε x hxI
      have hν0 : 0 ≤ ν⁻¹ := inv_nonneg.mpr hν.le
      have hp : E x * ‖y x‖ * ‖H x‖ ≤ ε * (Ny * Real.exp K) * ((1 + ‖c‖) * ‖H X‖ * Real.exp K) := by
        have := hE x hxI
        gcongr
      calc ν⁻¹ * Real.exp (-(a * x ^ 2 / (2 * ν))) * (E x * ‖y x‖ * ‖H x‖)
          ≤ ν⁻¹ * 1 * (ε * (Ny * Real.exp K) * ((1 + ‖c‖) * ‖H X‖ * Real.exp K)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 hν0) hp
              (mul_nonneg (mul_nonneg (hE x hxI) (norm_nonneg _)) (norm_nonneg _)) (by positivity)
        _ = _ := by ring
  -- `D` from the Wronskian
  have hHpos : 0 < ‖H X‖ := norm_pos_iff.mpr hHX
  have hDeq : y₁ X - c * y X = -(y X * H₁ X - y₁ X * H X) / H X := by
    rw [hcdef]; field_simp; ring
  have hD : D ≤ A * Ny := by
    rw [hDdef, hDeq, norm_div, norm_neg, div_le_iff₀ hHpos]
    have hm : ‖(Real.exp (-(a * X ^ 2 / (2 * ν))) : ℂ) * (y X * H₁ X - y₁ X * H X)‖ =
        Real.exp (-(a * X ^ 2 / (2 * ν))) * ‖y X * H₁ X - y₁ X * H X‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [hm] at hWb
    have hexp : Real.exp (a * X ^ 2 / (2 * ν)) * Real.exp (-(a * X ^ 2 / (2 * ν))) = 1 := by
      rw [← Real.exp_add]; simp
    have h2K : Real.exp (2 * K) = Real.exp K * Real.exp K := by
      rw [← Real.exp_add]; ring_nf
    calc ‖y X * H₁ X - y₁ X * H X‖
        = Real.exp (a * X ^ 2 / (2 * ν)) * (Real.exp (-(a * X ^ 2 / (2 * ν))) *
            ‖y X * H₁ X - y₁ X * H X‖) := by rw [← mul_assoc, hexp, one_mul]
      _ ≤ Real.exp (a * X ^ 2 / (2 * ν)) * (ν⁻¹ * ε * X * (Ny * Real.exp K) *
            ((1 + ‖c‖) * ‖H X‖ * Real.exp K)) :=
          mul_le_mul_of_nonneg_left hWb (Real.exp_pos _).le
      _ = A * Ny * ‖H X‖ := by rw [hAdef, h2K]; ring
  -- absorption
  have hD2 : D ≤ A * ((1 + ‖c‖) * ‖y X‖ + D) :=
    hD.trans (mul_le_mul_of_nonneg_left hNy hA0)
  have hA2 : A ≤ 1 / 2 := hA
  have hD0 : 0 ≤ D := norm_nonneg _
  have hyX := norm_nonneg (y X)
  have hc0 := norm_nonneg c
  calc D ≤ 2 * A * (1 + ‖c‖) * ‖y X‖ := by nlinarith
    _ = _ := by rw [hAdef]

end ColdGen

section ResolventSolutions

variable {a ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

set_option maxHeartbeats 2000000 in
/-- **The cold Robin condition for the fuel resolvent solution, for every `z`**: if the source
vanishes on `[0, x_c]`, `x_c ≤ 1`, `0 ≤ E ≤ ε` there, `|z - μ| ≤ L` and the free solution does not
vanish at `x_c`, then with `c = H_ν'(x_c)/H_ν(x_c)`, `|u'(x_c) - cu(x_c)| ≤ 2A(1 + |c|)|u(x_c)|`
as soon as `A ≤ 1/2`. -/
theorem fuel_cold_robin_gen (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) {Vm : Mult} {μ : ℝ}
    {E : ℝ → ℝ} (hVm : ∀ x, Vm.f x = μ - E x) (hVc : Continuous Vm.f) (hEc : Continuous E)
    (u : ouDomain ha) {z : ℂ} {G : 𝓗} {g : ℝ → ℂ}
    (hu : z • (u : 𝓗) - commonLin ha hν1 hν2 Vm u = G)
    (hg : ContinuousOn g (Ici 0)) (hGg : (G : ℝ → ℂ) =ᵐ[ouMeasure a] g)
    {xc ε L : ℝ} (hxc : 0 ≤ xc) (hxc1 : xc ≤ 1) (hg0 : ∀ x ∈ Icc 0 xc, g x = 0)
    (hE0 : ∀ x ∈ Icc 0 xc, 0 ≤ E x) (hEε : ∀ x ∈ Icc 0 xc, E x ≤ ε) (hL : ‖z - μ‖ ≤ L)
    (hH : freeH ν a (z - μ - a) xc ≠ 0)
    (hA : ν⁻¹ * ε * xc * Real.exp (2 * (1 + 2 * (a + L + ε))) *
      (1 + ‖freeH1 ν a (z - μ - a) xc / freeH ν a (z - μ - a) xc‖) *
      Real.exp (a * xc ^ 2 / (2 * ν)) ≤ 1 / 2) :
    ‖ouRepD ha u xc - freeH1 ν a (z - μ - a) xc / freeH ν a (z - μ - a) xc *
        ouRep ha (u : 𝓗) xc‖ ≤
      2 * (ν⁻¹ * ε * xc * Real.exp (2 * (1 + 2 * (a + L + ε))) *
        (1 + ‖freeH1 ν a (z - μ - a) xc / freeH ν a (z - μ - a) xc‖) *
        Real.exp (a * xc ^ 2 / (2 * ν))) *
        (1 + ‖freeH1 ν a (z - μ - a) xc / freeH ν a (z - μ - a) xc‖) *
        ‖ouRep ha (u : 𝓗) xc‖ := by
  have hν : 0 < ν := by linarith
  have hdom := ouRep_domain ha u
  have hform := mem_formDomain_of_ouDomain ha u
  have hrep := ouRep_spec ha hform
  refine cold_robin_gen (y := ouRep ha (u : 𝓗)) (y₁ := ouRepD ha u) (E := E) (lam := z - μ)
    hν1 hν2 ha.le hxc hxc1 hL (fun x hx => hdom.2.2.1 x hx.1) ?_
    (hrep.1.mono Icc_subset_Ici_self) (hdom.1.mono Icc_subset_Ici_self) hEc.continuousOn hE0 hEε
    hdom.2.1 (fun x _ => freeH_hasDerivAt hν a _ x) (fun x _ => freeH_cold_form hν (z - μ) x)
    (continuous_freeH hν a _).continuousOn (continuous_freeH1 hν a _).continuousOn
    (freeH1_zero _ _ _) hH hA
  intro x hx
  have h := fuel_sol_classical ha hν1 hν2 hVm hVc u hu hg hGg hx.1
  rw [hg0 x ⟨hx.1.le, hx.2⟩, sub_zero] at h
  refine h.congr_deriv ?_
  ring

/-- **The cold Robin condition for the thermal resolvent solution, for every `w`** (exact): if the
source vanishes on `[0, x_c]`, `x_c ≤ 1`, and the free solution does not vanish at `x_c`, then
`u'(x_c) = (H₁'/H₁)(x_c)u(x_c)`. -/
theorem therm_cold_robin_gen (ha : 0 < a) (u : ouDomain ha) {w : ℂ} {F : 𝓗} {f : ℝ → ℂ}
    (hu : w • (u : 𝓗) - ouGenLin ha u = F) (hf : ContinuousOn f (Ici 0))
    (hFf : (F : ℝ → ℂ) =ᵐ[ouMeasure a] f) {xc : ℝ} (hxc : 0 ≤ xc) (hxc1 : xc ≤ 1)
    (hf0 : ∀ x ∈ Icc 0 xc, f x = 0) (hH : freeH 1 a (w - a) xc ≠ 0) :
    ouRepD ha u xc = freeH1 1 a (w - a) xc / freeH 1 a (w - a) xc * ouRep ha (u : 𝓗) xc := by
  have hdom := ouRep_domain ha u
  have hform := mem_formDomain_of_ouDomain ha u
  have hrep := ouRep_spec ha hform
  have h := cold_robin_gen (y := ouRep ha (u : 𝓗)) (y₁ := ouRepD ha u) (E := fun _ => (0 : ℝ))
    (lam := w) (L := ‖w‖) (ε := 0) (ν := 1) (by norm_num) le_rfl ha.le hxc hxc1 le_rfl
    (fun x hx => hdom.2.2.1 x hx.1) ?_ (hrep.1.mono Icc_subset_Ici_self)
    (hdom.1.mono Icc_subset_Ici_self) continuousOn_const (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    hdom.2.1 (fun x _ => freeH_hasDerivAt one_pos a _ x) (fun x _ => freeH_cold_form one_pos w x)
    (continuous_freeH one_pos a _).continuousOn (continuous_freeH1 one_pos a _).continuousOn
    (freeH1_zero _ _ _) hH (by simp)
  · simp only [mul_zero, zero_mul] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
  · intro x hx
    have h := therm_sol_classical ha u hu hf hFf hx.1
    rw [hf0 x ⟨hx.1.le, hx.2⟩, sub_zero] at h
    refine h.congr_deriv ?_
    push_cast
    ring

end ResolventSolutions

end ThermoBlowup
