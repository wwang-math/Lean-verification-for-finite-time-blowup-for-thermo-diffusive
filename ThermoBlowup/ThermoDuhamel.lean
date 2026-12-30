/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# Duhamel formulas, free-evolution bounds and uniqueness for the thermo-diffusive system

Consequences of `duhamel_representation` for a classical solution `(F, T)` of
`F_τ = νF_XX - F g(T)`, `T_τ = T_XX + F g(T)`:

* `IsClassicalSolution.temperature_duhamel_from`, `IsClassicalSolution.fuel_duhamel_from`: the
  representations from any initial time `a`,
  `T(τ) = G(τ - a) * T(a) + ∫_a^τ G(τ - s) * (F g(T))(s) ds`,
  `F(τ) = G(ν(τ - a)) * F(a) - ∫_a^τ G(ν(τ - s)) * (F g(T))(s) ds`;
* `IsClassicalSolution.fuel_le_free_heat`: `0 ≤ F(τ) ≤ G(ντ) * F₀`, the bound used in
  `evo:terminal` ("`F(τ)` lies between zero and the free heat evolution of `F₀`");
* `IsClassicalSolution.temp_ge_free_heat`: `T(τ) ≥ G(τ) * T₀`;
* `IsClassicalSolution.unique`: two classical solutions with the same data agree on their
  common interval (for a `C¹` rate `g`).
-/
import ThermoBlowup.Duhamel
import ThermoBlowup.MaxPrinciple

open Real Set MeasureTheory Filter Topology

namespace ThermoBlowup

section

variable {ν : ℝ} {g : ℝ → ℝ} {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ}

/-- A continuous `g` is bounded on `[-M, M]`. -/
lemma exists_bound_on_Icc {g : ℝ → ℝ} (hg : Continuous g) (M : ℝ) :
    ∃ G, 0 ≤ G ∧ ∀ y, |y| ≤ M → |g y| ≤ G := by
  obtain ⟨G, hG⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn
    hg.continuousOn
  refine ⟨max G 0, le_max_right _ _, fun y hy => ?_⟩
  have := hG y (abs_le.mp hy)
  rw [Real.norm_eq_abs] at this
  exact le_trans this (le_max_left _ _)

/-- The derivative of a time-shifted function. -/
lemma dTime_shift (u : ℝ → ℝ → ℝ) (a s y : ℝ) :
    dTime (fun r y => u (a + r) y) s y = dTime u (a + s) y := by
  unfold dTime
  exact deriv_comp_const_add (f := fun r => u r y) a s

/-- **The Duhamel hypotheses for the shifted temperature.** On `[a, t]` with `0 ≤ a < t < τmax`,
`s ↦ T(a + s)` is a bounded classical solution of the heat equation with source
`(F g(T))(a + s)`. -/
theorem IsClassicalSolution.duhamelHyp_T (hsol : IsClassicalSolution ν g F₀ T₀ τmax F T)
    (hg : Continuous g) {a t : ℝ} (ha : 0 ≤ a) (hat : a < t) (htm : t < τmax) :
    ∃ M Mf, DuhamelHyp 1 (t - a) M Mf (fun s y => T (a + s) y)
      (fun s y => F (a + s) y * g (T (a + s) y)) := by
  obtain ⟨M, hM⟩ := hsol.bounded t ⟨le_trans ha hat.le, htm⟩
  obtain ⟨G, hG0, hG⟩ := exists_bound_on_Icc hg M
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0 ⟨le_rfl, le_trans ha hat.le⟩ 0).1
  have hIcc : ∀ s ∈ Icc 0 (t - a), a + s ∈ Icc 0 t := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hIoo : ∀ s ∈ Ioo 0 (t - a), a + s ∈ Ioo 0 τmax := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hmap : Continuous fun p : ℝ × ℝ => (a + p.1, p.2) := by fun_prop
  refine ⟨M, M * G, ?_⟩
  refine
    { pos_d := one_pos
      cont := ?_
      bdd := fun s hs y => (hM (a + s) (hIcc s hs) y).2
      diffTime := fun s hs y => ?_
      contTime := ?_
      space := fun s hs => hsol.contDiffSpace_T (a + s) (hIoo s hs)
      fcont := ?_
      fbdd := fun s hs y => ?_
      pde := fun s hs y => ?_ }
  · refine hsol.cont_T.comp hmap.continuousOn fun p hp => ⟨?_, mem_univ _⟩
    have := hIcc p.1 hp.1
    exact ⟨this.1, lt_of_le_of_lt this.2 htm⟩
  · have h := (hsol.diffTime_T (a + s) (hIoo s hs) y).hasDerivAt.comp s
      ((hasDerivAt_id' s).const_add a)
    exact (h.congr_deriv (by ring)).differentiableAt
  · have e : Function.uncurry (dTime fun r y => T (a + r) y) =
        Function.uncurry (dTime T) ∘ fun p : ℝ × ℝ => (a + p.1, p.2) := by
      funext p
      simp only [Function.uncurry_apply_pair, Function.comp_apply]
      exact dTime_shift T a p.1 p.2
    rw [e]
    exact hsol.contDeriv_T.1.comp hmap.continuousOn fun p hp =>
      ⟨hIoo p.1 hp.1, mem_univ _⟩
  · have h1 : ContinuousOn (fun p : ℝ × ℝ => F (a + p.1) p.2) (Ioo 0 (t - a) ×ˢ univ) :=
      hsol.cont_F.comp hmap.continuousOn fun p hp =>
        ⟨Ioo_subset_Ico_self (hIoo p.1 hp.1), mem_univ _⟩
    have h2 : ContinuousOn (fun p : ℝ × ℝ => T (a + p.1) p.2) (Ioo 0 (t - a) ×ˢ univ) :=
      hsol.cont_T.comp hmap.continuousOn fun p hp =>
        ⟨Ioo_subset_Ico_self (hIoo p.1 hp.1), mem_univ _⟩
    exact h1.mul (hg.comp_continuousOn h2)
  · have hb := hM (a + s) (hIcc s (Ioo_subset_Icc_self hs)) y
    rw [abs_mul]
    exact mul_le_mul hb.1 (hG _ hb.2) (abs_nonneg _) hM0
  · have h := hsol.pde_T (a + s) (hIoo s hs) y
    rw [dTime_shift, h, one_mul]
    rfl

/-- **The Duhamel hypotheses for the shifted fuel** (with diffusivity `ν > 0` and source
`-(F g(T))`). -/
theorem IsClassicalSolution.duhamelHyp_F (hsol : IsClassicalSolution ν g F₀ T₀ τmax F T)
    (hν : 0 < ν) (hg : Continuous g) {a t : ℝ} (ha : 0 ≤ a) (hat : a < t) (htm : t < τmax) :
    ∃ M Mf, DuhamelHyp ν (t - a) M Mf (fun s y => F (a + s) y)
      (fun s y => -(F (a + s) y * g (T (a + s) y))) := by
  obtain ⟨M, hM⟩ := hsol.bounded t ⟨le_trans ha hat.le, htm⟩
  obtain ⟨G, hG0, hG⟩ := exists_bound_on_Icc hg M
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0 ⟨le_rfl, le_trans ha hat.le⟩ 0).1
  have hIcc : ∀ s ∈ Icc 0 (t - a), a + s ∈ Icc 0 t := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hIoo : ∀ s ∈ Ioo 0 (t - a), a + s ∈ Ioo 0 τmax := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hmap : Continuous fun p : ℝ × ℝ => (a + p.1, p.2) := by fun_prop
  refine ⟨M, M * G, ?_⟩
  refine
    { pos_d := hν
      cont := ?_
      bdd := fun s hs y => (hM (a + s) (hIcc s hs) y).1
      diffTime := fun s hs y => ?_
      contTime := ?_
      space := fun s hs => hsol.contDiffSpace_F (a + s) (hIoo s hs)
      fcont := ?_
      fbdd := fun s hs y => ?_
      pde := fun s hs y => ?_ }
  · refine hsol.cont_F.comp hmap.continuousOn fun p hp => ⟨?_, mem_univ _⟩
    have := hIcc p.1 hp.1
    exact ⟨this.1, lt_of_le_of_lt this.2 htm⟩
  · have h := (hsol.diffTime_F (a + s) (hIoo s hs) y).hasDerivAt.comp s
      ((hasDerivAt_id' s).const_add a)
    exact (h.congr_deriv (by ring)).differentiableAt
  · have e : Function.uncurry (dTime fun r y => F (a + r) y) =
        Function.uncurry (dTime F) ∘ fun p : ℝ × ℝ => (a + p.1, p.2) := by
      funext p
      simp only [Function.uncurry_apply_pair, Function.comp_apply]
      exact dTime_shift F a p.1 p.2
    rw [e]
    exact hsol.contDeriv_F.1.comp hmap.continuousOn fun p hp =>
      ⟨hIoo p.1 hp.1, mem_univ _⟩
  · have h1 : ContinuousOn (fun p : ℝ × ℝ => F (a + p.1) p.2) (Ioo 0 (t - a) ×ˢ univ) :=
      hsol.cont_F.comp hmap.continuousOn fun p hp =>
        ⟨Ioo_subset_Ico_self (hIoo p.1 hp.1), mem_univ _⟩
    have h2 : ContinuousOn (fun p : ℝ × ℝ => T (a + p.1) p.2) (Ioo 0 (t - a) ×ˢ univ) :=
      hsol.cont_T.comp hmap.continuousOn fun p hp =>
        ⟨Ioo_subset_Ico_self (hIoo p.1 hp.1), mem_univ _⟩
    exact (h1.mul (hg.comp_continuousOn h2)).neg
  · have hb := hM (a + s) (hIcc s (Ioo_subset_Icc_self hs)) y
    rw [abs_neg, abs_mul]
    exact mul_le_mul hb.1 (hG _ hb.2) (abs_nonneg _) hM0
  · have h := hsol.pde_F (a + s) (hIoo s hs) y
    rw [dTime_shift, h]
    unfold dSpace2
    ring

/-- **The Duhamel formula for the temperature from time `a`.** -/
theorem IsClassicalSolution.temperature_duhamel_from
    (hsol : IsClassicalSolution ν g F₀ T₀ τmax F T) (hg : Continuous g) {a t : ℝ} (ha : 0 ≤ a)
    (hat : a < t) (htm : t < τmax) (X : ℝ) :
    T t X = (∫ Y, heatKernel (t - a) (X - Y) * T a Y) +
      ∫ s in a..t, ∫ Y, heatKernel (t - s) (X - Y) * (F s Y * g (T s Y)) := by
  obtain ⟨M, Mf, H⟩ := hsol.duhamelHyp_T hg ha hat htm
  have h := duhamel_representation H (t := t - a) (by linarith) le_rfl X
  simp only [add_sub_cancel, add_zero, one_mul] at h
  have e := intervalIntegral.integral_comp_add_left
    (fun s => ∫ Y, heatKernel (t - s) (X - Y) * (F s Y * g (T s Y))) a (a := 0) (b := t - a)
  simp only [add_zero, add_sub_cancel] at e
  have hI : (∫ s in (0 : ℝ)..(t - a), ∫ y, heatKernel (t - a - s) (X - y) *
      (F (a + s) y * g (T (a + s) y))) =
      ∫ s in a..t, ∫ Y, heatKernel (t - s) (X - Y) * (F s Y * g (T s Y)) := by
    rw [← e]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [show t - a - s = t - (a + s) by ring]
  rw [h, hI]

/-- **The Duhamel formula for the fuel from time `a`.** -/
theorem IsClassicalSolution.fuel_duhamel_from (hsol : IsClassicalSolution ν g F₀ T₀ τmax F T)
    (hν : 0 < ν) (hg : Continuous g) {a t : ℝ} (ha : 0 ≤ a) (hat : a < t) (htm : t < τmax)
    (X : ℝ) :
    F t X = (∫ Y, heatKernel (ν * (t - a)) (X - Y) * F a Y) -
      ∫ s in a..t, ∫ Y, heatKernel (ν * (t - s)) (X - Y) * (F s Y * g (T s Y)) := by
  obtain ⟨M, Mf, H⟩ := hsol.duhamelHyp_F hν hg ha hat htm
  have h := duhamel_representation H (t := t - a) (by linarith) le_rfl X
  simp only [add_sub_cancel, add_zero] at h
  have e := intervalIntegral.integral_comp_add_left
    (fun s => ∫ Y, heatKernel (ν * (t - s)) (X - Y) * (F s Y * g (T s Y))) a (a := 0)
    (b := t - a)
  simp only [add_zero, add_sub_cancel] at e
  have hI : (∫ s in (0 : ℝ)..(t - a), ∫ y, heatKernel (ν * (t - a - s)) (X - y) *
      -(F (a + s) y * g (T (a + s) y))) =
      -∫ s in a..t, ∫ Y, heatKernel (ν * (t - s)) (X - Y) * (F s Y * g (T s Y)) := by
    rw [← e, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun Y => ?_)
    simp only
    rw [show t - a - s = t - (a + s) by ring]
    ring
  rw [h, hI, ← sub_eq_add_neg]

/-- **The Duhamel formula for the temperature** from the initial datum. -/
theorem IsClassicalSolution.temperature_duhamel (hsol : IsClassicalSolution ν g F₀ T₀ τmax F T)
    (hg : Continuous g) {t : ℝ} (ht : 0 < t) (htm : t < τmax) (X : ℝ) :
    T t X = (∫ Y, heatKernel t (X - Y) * T₀ Y) +
      ∫ s in (0 : ℝ)..t, ∫ Y, heatKernel (t - s) (X - Y) * (F s Y * g (T s Y)) := by
  rw [hsol.temperature_duhamel_from hg le_rfl ht htm X, sub_zero]
  simp only [hsol.initial_T]

/-- **The Duhamel formula for the fuel** from the initial datum. -/
theorem IsClassicalSolution.fuel_duhamel (hsol : IsClassicalSolution ν g F₀ T₀ τmax F T)
    (hν : 0 < ν) (hg : Continuous g) {t : ℝ} (ht : 0 < t) (htm : t < τmax) (X : ℝ) :
    F t X = (∫ Y, heatKernel (ν * t) (X - Y) * F₀ Y) -
      ∫ s in (0 : ℝ)..t, ∫ Y, heatKernel (ν * (t - s)) (X - Y) * (F s Y * g (T s Y)) := by
  rw [hsol.fuel_duhamel_from hν hg le_rfl ht htm X, sub_zero]
  simp only [hsol.initial_F]

/-- **The fuel lies between zero and its free heat evolution** (`evo:terminal`):
`0 ≤ F(τ, X) ≤ ∫G(ντ, X - Y) F₀(Y) dY` when `F₀ ≥ 0` and `g ≥ 0`. -/
theorem IsClassicalSolution.fuel_le_free_heat (hsol : IsClassicalSolution ν g F₀ T₀ τmax F T)
    (hν : 0 < ν) (hg : Continuous g) (hg0 : ∀ y, 0 ≤ g y) (hF₀ : ∀ x, 0 ≤ F₀ x) {t : ℝ}
    (ht : 0 < t) (htm : t < τmax) (X : ℝ) :
    0 ≤ F t X ∧ F t X ≤ ∫ Y, heatKernel (ν * t) (X - Y) * F₀ Y := by
  have hF := hsol.fuel_nonneg hν.le hg0 hF₀
  refine ⟨hF t ⟨ht.le, htm⟩ X, ?_⟩
  rw [hsol.fuel_duhamel hν hg ht htm X]
  have h : 0 ≤ ∫ s in (0 : ℝ)..t, ∫ Y, heatKernel (ν * (t - s)) (X - Y) * (F s Y * g (T s Y)) := by
    refine intervalIntegral.integral_nonneg ht.le fun s hs => ?_
    refine integral_nonneg fun Y => ?_
    exact mul_nonneg (heatKernel_nonneg _ _)
      (mul_nonneg (hF s ⟨hs.1, lt_of_le_of_lt hs.2 htm⟩ Y) (hg0 _))
  linarith

/-- **The temperature lies above its free heat evolution**: `T(τ, X) ≥ ∫G(τ, X - Y) T₀(Y) dY`
when `F₀ ≥ 0` and `g ≥ 0`. -/
theorem IsClassicalSolution.temp_ge_free_heat (hsol : IsClassicalSolution ν g F₀ T₀ τmax F T)
    (hν : 0 ≤ ν) (hg : Continuous g) (hg0 : ∀ y, 0 ≤ g y) (hF₀ : ∀ x, 0 ≤ F₀ x) {t : ℝ}
    (ht : 0 < t) (htm : t < τmax) (X : ℝ) :
    (∫ Y, heatKernel t (X - Y) * T₀ Y) ≤ T t X := by
  have hF := hsol.fuel_nonneg hν hg0 hF₀
  rw [hsol.temperature_duhamel hg ht htm X]
  have h : 0 ≤ ∫ s in (0 : ℝ)..t, ∫ Y, heatKernel (t - s) (X - Y) * (F s Y * g (T s Y)) := by
    refine intervalIntegral.integral_nonneg ht.le fun s hs => ?_
    refine integral_nonneg fun Y => ?_
    exact mul_nonneg (heatKernel_nonneg _ _)
      (mul_nonneg (hF s ⟨hs.1, lt_of_le_of_lt hs.2 htm⟩ Y) (hg0 _))
  linarith

end

/-! ### Uniqueness -/

/-- **Differences of bounded classical solutions.** -/
theorem DuhamelHyp.sub {d t₁ M₁ M₂ Mf₁ Mf₂ : ℝ} {u₁ u₂ f₁ f₂ : ℝ → ℝ → ℝ}
    (H₁ : DuhamelHyp d t₁ M₁ Mf₁ u₁ f₁) (H₂ : DuhamelHyp d t₁ M₂ Mf₂ u₂ f₂) :
    DuhamelHyp d t₁ (M₁ + M₂) (Mf₁ + Mf₂) (fun s y => u₁ s y - u₂ s y)
      (fun s y => f₁ s y - f₂ s y) := by
  have hdt : ∀ s ∈ Ioo 0 t₁, ∀ y, dTime (fun s y => u₁ s y - u₂ s y) s y =
      dTime u₁ s y - dTime u₂ s y := fun s hs y =>
    deriv_sub (H₁.diffTime s hs y) (H₂.diffTime s hs y)
  refine
    { pos_d := H₁.pos_d
      cont := H₁.cont.sub H₂.cont
      bdd := fun s hs y => ?_
      diffTime := fun s hs y => (H₁.diffTime s hs y).sub (H₂.diffTime s hs y)
      contTime := ?_
      space := fun s hs => (H₁.space s hs).sub (H₂.space s hs)
      fcont := H₁.fcont.sub H₂.fcont
      fbdd := fun s hs y => ?_
      pde := fun s hs y => ?_ }
  · have h1 := H₁.bdd s hs y
    have h2 := H₂.bdd s hs y
    calc |u₁ s y - u₂ s y| ≤ |u₁ s y| + |u₂ s y| := abs_sub _ _
      _ ≤ M₁ + M₂ := add_le_add h1 h2
  · refine (H₁.contTime.sub H₂.contTime).congr fun p hp => ?_
    exact hdt p.1 hp.1 p.2
  · have h1 := H₁.fbdd s hs y
    have h2 := H₂.fbdd s hs y
    calc |f₁ s y - f₂ s y| ≤ |f₁ s y| + |f₂ s y| := abs_sub _ _
      _ ≤ Mf₁ + Mf₂ := add_le_add h1 h2
  · rw [hdt s hs y, H₁.pde s hs y, H₂.pde s hs y]
    have hc1 := H₁.space s hs
    have hc2 := H₂.space s hs
    have hd1 : deriv (fun z => u₁ s z - u₂ s z) = fun z => deriv (u₁ s) z - deriv (u₂ s) z := by
      funext z
      exact deriv_sub ((hc1.differentiable two_ne_zero) z) ((hc2.differentiable two_ne_zero) z)
    have hd2 : dSpace2 (fun s y => u₁ s y - u₂ s y) s y = dSpace2 u₁ s y - dSpace2 u₂ s y := by
      unfold dSpace2
      show deriv (deriv (fun z => u₁ s z - u₂ s z)) y = _
      rw [hd1]
      exact deriv_sub (hc1.differentiable_deriv_two y) (hc2.differentiable_deriv_two y)
    rw [hd2]
    ring

/-- A `C¹` function is Lipschitz on `[-M, M]`. -/
lemma lipschitz_on_Icc_of_contDiff {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (M : ℝ) :
    ∃ Lg, 0 ≤ Lg ∧ ∀ y₁ y₂, |y₁| ≤ M → |y₂| ≤ M → |g y₁ - g y₂| ≤ Lg * |y₁ - y₂| := by
  obtain ⟨Lg, hLg0, hLg⟩ := exists_bound_on_Icc (hg.continuous_deriv le_rfl) M
  refine ⟨Lg, hLg0, fun y₁ y₂ h1 h2 => ?_⟩
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (f' := deriv g)
    (s := Icc (-M) M) (fun y _ => ((hg.differentiable one_ne_zero) y).hasDerivAt.hasDerivWithinAt)
    (fun y hy => by rw [Real.norm_eq_abs]; exact hLg y (abs_le.mpr hy)) (convex_Icc _ _)
    (abs_le.mp h2) (abs_le.mp h1)
  simpa [Real.norm_eq_abs] using h

/-- The Duhamel bound for a difference with vanishing data at time `0`:
if `u(0, ·) = 0` and `|f| ≤ K` on `(0, t₁)`, then `|u(t, x)| ≤ K t`. -/
theorem DuhamelHyp.bound_of_zero_data {d t₁ M Mf K : ℝ} {u f : ℝ → ℝ → ℝ}
    (H : DuhamelHyp d t₁ M Mf u f) (h0 : ∀ y, u 0 y = 0)
    (hK : ∀ s ∈ Ioo 0 t₁, ∀ y, |f s y| ≤ K) {t : ℝ} (ht0 : 0 < t) (ht : t ≤ t₁) (x : ℝ) :
    |u t x| ≤ K * t := by
  rw [duhamel_representation H ht0 ht x]
  simp only [h0, mul_zero, integral_zero, zero_add]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := K)
    (f := fun s => ∫ y, heatKernel (d * (t - s)) (x - y) * f s y) (fun s hs => by
      rw [uIoc_of_le ht0.le] at hs
      rw [Real.norm_eq_abs]
      rcases hs.2.lt_or_eq with h | h
      · have hs1 : s ∈ Ioo 0 t₁ := ⟨hs.1, lt_of_lt_of_le h ht⟩
        exact abs_heatConv_le (mul_pos H.pos_d (by linarith))
          (DuhamelHyp.slice H.fcont hs1).aestronglyMeasurable (hK s hs1) x
      · have hK0 : 0 ≤ K := le_trans (abs_nonneg _)
          (hK (t / 2) ⟨by linarith, by linarith⟩ 0)
        simp only [h, sub_self, mul_zero, heatKernel_zero_time, zero_mul, integral_zero,
          abs_zero]
        exact hK0)
  rw [sub_zero, abs_of_pos ht0, Real.norm_eq_abs] at hb
  exact hb

section Uniqueness

variable {ν : ℝ} {g : ℝ → ℝ} {F₀ T₀ : ℝ → ℝ} {τ₁ τ₂ : ℝ} {F₁ T₁ F₂ T₂ : ℝ → ℝ → ℝ}

/-- **One uniqueness step.** If two classical solutions agree on `[0, a]`, they agree on
`[0, min (a + h) τ']`, where `h = 1/(4L)` and `L` bounds the Lipschitz constant of the reaction
on `[0, τ']`. -/
theorem unique_step (h₁ : IsClassicalSolution ν g F₀ T₀ τ₁ F₁ T₁)
    (h₂ : IsClassicalSolution ν g F₀ T₀ τ₂ F₂ T₂) (hν : 0 < ν) (hgc : Continuous g)
    {τ' L : ℝ} (hτ'1 : τ' < τ₁) (hτ'2 : τ' < τ₂) (hL : 0 < L)
    (hreact : ∀ s ∈ Icc 0 τ', ∀ Y, |F₁ s Y * g (T₁ s Y) - F₂ s Y * g (T₂ s Y)| ≤
      L * (|F₁ s Y - F₂ s Y| + |T₁ s Y - T₂ s Y|))
    (hM : ∃ M, ∀ s ∈ Icc 0 τ', ∀ X, |F₁ s X| ≤ M ∧ |T₁ s X| ≤ M ∧ |F₂ s X| ≤ M ∧ |T₂ s X| ≤ M)
    {a : ℝ} (ha0 : 0 ≤ a) (haτ : a ≤ τ')
    (hagree : ∀ s ∈ Icc 0 a, ∀ X, F₁ s X = F₂ s X ∧ T₁ s X = T₂ s X) :
    ∀ s ∈ Icc 0 (min (a + 1 / (4 * L)) τ'), ∀ X, F₁ s X = F₂ s X ∧ T₁ s X = T₂ s X := by
  obtain ⟨M, hM⟩ := hM
  set h := 1 / (4 * L) with hh
  have hh0 : 0 < h := by positivity
  set b := min (a + h) τ' with hb
  have hab : a ≤ b := le_min (by linarith) haτ
  have hbτ : b ≤ τ' := min_le_right _ _
  have hba : b - a ≤ h := by have := min_le_left (a + h) τ'; linarith
  -- the supremum of the differences on `[a, b]`
  set S : Set ℝ := {v | ∃ s ∈ Icc a b, ∃ X, v = |F₁ s X - F₂ s X| + |T₁ s X - T₂ s X|} with hS
  have hSbdd : BddAbove S := by
    refine ⟨4 * M, fun v hv => ?_⟩
    obtain ⟨s, hs, X, rfl⟩ := hv
    have hs' : s ∈ Icc 0 τ' := ⟨le_trans ha0 hs.1, le_trans hs.2 hbτ⟩
    obtain ⟨m1, m2, m3, m4⟩ := hM s hs' X
    have := abs_sub (F₁ s X) (F₂ s X)
    have := abs_sub (T₁ s X) (T₂ s X)
    linarith
  have hSne : S.Nonempty := ⟨_, a, ⟨le_rfl, hab⟩, 0, rfl⟩
  set m := sSup S with hm
  have hle : ∀ s ∈ Icc a b, ∀ X, |F₁ s X - F₂ s X| + |T₁ s X - T₂ s X| ≤ m :=
    fun s hs X => le_csSup hSbdd ⟨s, hs, X, rfl⟩
  have hm0 : 0 ≤ m := le_trans (by positivity) (hle a ⟨le_rfl, hab⟩ 0)
  -- the Duhamel bounds on `(a, b]`
  have hbound : ∀ t ∈ Ioc a b, ∀ X, |T₁ t X - T₂ t X| ≤ L * m * (t - a) ∧
      |F₁ t X - F₂ t X| ≤ L * m * (t - a) := by
    intro t ht X
    have ht1 : t < τ₁ := lt_of_le_of_lt (le_trans ht.2 hbτ) hτ'1
    have ht2 : t < τ₂ := lt_of_le_of_lt (le_trans ht.2 hbτ) hτ'2
    have hshift : ∀ s ∈ Ioo 0 (t - a), ∀ Y, L * (|F₁ (a + s) Y - F₂ (a + s) Y| +
        |T₁ (a + s) Y - T₂ (a + s) Y|) ≤ L * m := by
      intro s hs Y
      exact mul_le_mul_of_nonneg_left
        (hle (a + s) ⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩ Y) hL.le
    have hreact' : ∀ s ∈ Ioo 0 (t - a), ∀ Y,
        |F₁ (a + s) Y * g (T₁ (a + s) Y) - F₂ (a + s) Y * g (T₂ (a + s) Y)| ≤ L * m := by
      intro s hs Y
      exact le_trans (hreact (a + s) ⟨by linarith [hs.1], by linarith [hs.2, ht.2, hbτ]⟩ Y)
        (hshift s hs Y)
    constructor
    · obtain ⟨Ma, Mfa, Ha⟩ := h₁.duhamelHyp_T hgc ha0 ht.1 ht1
      obtain ⟨Mb, Mfb, Hb⟩ := h₂.duhamelHyp_T hgc ha0 ht.1 ht2
      have Hd := Ha.sub Hb
      have hz : ∀ y, T₁ (a + 0) y - T₂ (a + 0) y = 0 := fun y => by
        rw [add_zero, (hagree a ⟨ha0, le_rfl⟩ y).2, sub_self]
      have hres := Hd.bound_of_zero_data (K := L * m) hz (fun s hs Y => hreact' s hs Y)
        (by linarith [ht.1] : 0 < t - a) le_rfl X
      simp only [add_sub_cancel] at hres
      exact hres
    · obtain ⟨Ma, Mfa, Ha⟩ := h₁.duhamelHyp_F hν hgc ha0 ht.1 ht1
      obtain ⟨Mb, Mfb, Hb⟩ := h₂.duhamelHyp_F hν hgc ha0 ht.1 ht2
      have Hd := Ha.sub Hb
      have hz : ∀ y, F₁ (a + 0) y - F₂ (a + 0) y = 0 := fun y => by
        rw [add_zero, (hagree a ⟨ha0, le_rfl⟩ y).1, sub_self]
      have hres := Hd.bound_of_zero_data (K := L * m) hz (fun s hs Y => by
          have := hreact' s hs Y
          rw [show -(F₁ (a + s) Y * g (T₁ (a + s) Y)) - -(F₂ (a + s) Y * g (T₂ (a + s) Y)) =
            -(F₁ (a + s) Y * g (T₁ (a + s) Y) - F₂ (a + s) Y * g (T₂ (a + s) Y)) by ring,
            abs_neg]
          exact this)
        (by linarith [ht.1] : 0 < t - a) le_rfl X
      simp only [add_sub_cancel] at hres
      exact hres
  -- hence `m ≤ m/2`
  have hmhalf : m ≤ m / 2 := by
    refine csSup_le hSne fun v hv => ?_
    obtain ⟨s, hs, X, rfl⟩ := hv
    rcases hs.1.lt_or_eq with hlt | heq
    · obtain ⟨b1, b2⟩ := hbound s ⟨hlt, hs.2⟩ X
      have h3 : L * m * (s - a) ≤ L * m * h :=
        mul_le_mul_of_nonneg_left (by linarith [hs.2]) (by positivity)
      have h4 : L * m * h = m / 4 := by rw [hh]; field_simp
      linarith
    · rw [← heq, (hagree a ⟨ha0, le_rfl⟩ X).1, (hagree a ⟨ha0, le_rfl⟩ X).2]
      simp only [sub_self, abs_zero, add_zero]
      linarith
  have hmz : m ≤ 0 := by linarith
  intro s hs X
  by_cases hsa : s ≤ a
  · exact hagree s ⟨hs.1, hsa⟩ X
  · have hsab : s ∈ Icc a b := ⟨le_of_not_ge hsa, hs.2⟩
    have := hle s hsab X
    have h1 : |F₁ s X - F₂ s X| = 0 := by
      have := abs_nonneg (T₁ s X - T₂ s X); have := abs_nonneg (F₁ s X - F₂ s X); linarith
    have h2 : |T₁ s X - T₂ s X| = 0 := by
      have := abs_nonneg (T₁ s X - T₂ s X); have := abs_nonneg (F₁ s X - F₂ s X); linarith
    rw [abs_eq_zero, sub_eq_zero] at h1 h2
    exact ⟨h1, h2⟩

/-- **Uniqueness of classical solutions.** Two classical solutions of the thermo-diffusive
system with the same data and a `C¹` rate `g` agree on their common interval of existence. -/
theorem IsClassicalSolution.unique (h₁ : IsClassicalSolution ν g F₀ T₀ τ₁ F₁ T₁)
    (h₂ : IsClassicalSolution ν g F₀ T₀ τ₂ F₂ T₂) (hν : 0 < ν) (hg : ContDiff ℝ 1 g)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < τ₁) (hτ2 : τ < τ₂) (X : ℝ) :
    F₁ τ X = F₂ τ X ∧ T₁ τ X = T₂ τ X := by
  have hgc : Continuous g := hg.continuous
  set τ' := τ
  obtain ⟨Ma, hMa⟩ := h₁.bounded τ' ⟨hτ0, hτ1⟩
  obtain ⟨Mb, hMb⟩ := h₂.bounded τ' ⟨hτ0, hτ2⟩
  set M := max Ma Mb with hMdef
  have hM : ∀ s ∈ Icc 0 τ', ∀ X, |F₁ s X| ≤ M ∧ |T₁ s X| ≤ M ∧ |F₂ s X| ≤ M ∧ |T₂ s X| ≤ M :=
    fun s hs X => ⟨le_trans (hMa s hs X).1 (le_max_left _ _),
      le_trans (hMa s hs X).2 (le_max_left _ _), le_trans (hMb s hs X).1 (le_max_right _ _),
      le_trans (hMb s hs X).2 (le_max_right _ _)⟩
  obtain ⟨Gm, hGm0, hGm⟩ := exists_bound_on_Icc hgc M
  obtain ⟨Lg, hLg0, hLg⟩ := lipschitz_on_Icc_of_contDiff hg M
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0 ⟨le_rfl, hτ0⟩ 0).1
  set L := Gm + M * Lg + 1 with hLdef
  have hL : 0 < L := by positivity
  have hreact : ∀ s ∈ Icc 0 τ', ∀ Y, |F₁ s Y * g (T₁ s Y) - F₂ s Y * g (T₂ s Y)| ≤
      L * (|F₁ s Y - F₂ s Y| + |T₁ s Y - T₂ s Y|) := by
    intro s hs Y
    obtain ⟨m1, m2, m3, m4⟩ := hM s hs Y
    have e : F₁ s Y * g (T₁ s Y) - F₂ s Y * g (T₂ s Y) =
        (F₁ s Y - F₂ s Y) * g (T₁ s Y) + F₂ s Y * (g (T₁ s Y) - g (T₂ s Y)) := by ring
    rw [e]
    have h1 : |(F₁ s Y - F₂ s Y) * g (T₁ s Y)| ≤ |F₁ s Y - F₂ s Y| * Gm := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hGm _ m2) (abs_nonneg _)
    have h2 : |F₂ s Y * (g (T₁ s Y) - g (T₂ s Y))| ≤ M * (Lg * |T₁ s Y - T₂ s Y|) := by
      rw [abs_mul]
      exact mul_le_mul m3 (hLg _ _ m2 m4) (abs_nonneg _) hM0
    have h3 := abs_add_le ((F₁ s Y - F₂ s Y) * g (T₁ s Y)) (F₂ s Y * (g (T₁ s Y) - g (T₂ s Y)))
    have h4 : 0 ≤ |F₁ s Y - F₂ s Y| := abs_nonneg _
    have h5 : 0 ≤ |T₁ s Y - T₂ s Y| := abs_nonneg _
    have h6 : 0 ≤ M * Lg := mul_nonneg hM0 hLg0
    nlinarith
  -- iterate the step
  set h := 1 / (4 * L) with hh
  have hh0 : 0 < h := by positivity
  have hiter : ∀ k : ℕ, ∀ s ∈ Icc 0 (min (k * h) τ'), ∀ X,
      F₁ s X = F₂ s X ∧ T₁ s X = T₂ s X := by
    intro k
    induction k with
    | zero =>
      intro s hs X
      have hs0 : s = 0 := by
        have := hs.2
        simp only [Nat.cast_zero, zero_mul] at this
        exact le_antisymm (le_trans this (min_le_left _ _)) hs.1
      rw [hs0, h₁.initial_F, h₂.initial_F, h₁.initial_T, h₂.initial_T]
      exact ⟨rfl, rfl⟩
    | succ k ih =>
      have ha0 : 0 ≤ min (k * h) τ' := le_min (by positivity) hτ0
      have hstep := unique_step h₁ h₂ hν hgc hτ1 hτ2 hL hreact ⟨M, hM⟩ ha0 (min_le_right _ _) ih
      intro s hs X
      refine hstep s ⟨hs.1, le_trans hs.2 ?_⟩ X
      rw [← hh]
      apply le_min _ (min_le_right _ _)
      rcases le_total (k * h) τ' with hk | hk
      · rw [min_eq_left hk]
        refine le_trans (min_le_left _ _) (le_of_eq ?_)
        push_cast
        ring
      · rw [min_eq_right hk]
        exact le_trans (min_le_right _ _) (by linarith)
  obtain ⟨k, hk⟩ := exists_nat_gt (τ' / h)
  have hkh : τ' ≤ k * h := by
    rw [div_lt_iff₀ hh0] at hk
    linarith
  exact hiter k τ' ⟨hτ0, le_min hkh le_rfl⟩ X

end Uniqueness

end ThermoBlowup
