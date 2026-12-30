/-
Copyright (c) 2026. All rights reserved.

# The localized fuel columns: the Gaussian norm and the first Hermite moment

For a solution `u` of the fuel equation with a source supported in the strip `[x_c, x_Z]`
(Lemma `centralprojv4:fuelcolumn`):

* `cold_shape`: on the cold interval the free solution `H = M(b, 1/2, ax²/(2ν))` has
  `|H(x_c)| ≥ B/2`, `|H - 1| ≤ 2|b|G(s)`, and `|u - (u(x_c)/H(x_c))H| ≤ T|u(x_c)|` (equation
  `centralprojv4:coldcontinue`, with the actual-free error `T`);
* `column_integral_bound`: if `e^{-ax²/4}|u| ≤ Q` on the strip, then
  `∫_0^∞ m|u|² ≤ Q²·colFac` (cold continuation, strip and hot continuation, equation
  `centralprojv4:columnpoint`);
* `column_moment_bound`: `|∫_0^∞ m(ax² - 1)u| ≤ Q·momFac`; the constant part of the cold
  continuation is cancelled by the exact Gaussian identity `∫_0^{x_c}(ax² - 1)m = -x_cm(x_c)`
  (equation `centralprojv4:constantmoment`).
-/
import ThermoBlowup.CPCold
import ThermoBlowup.CPHot

open MeasureTheory Set Filter Topology Real

namespace ThermoBlowup

section ColumnCore

variable {ν a : ℝ}

/-- The cold actual-free error `T = (δ_D + 10ε/K)e^K`, `K = 1 + 2(a + L + ε)`. -/
noncomputable def coldT (a L ε δD : ℝ) : ℝ :=
  (δD + 10 * ε / (1 + 2 * (a + L + ε))) * Real.exp (1 + 2 * (a + L + ε))

lemma coldT_nonneg {a L ε δD : ℝ} (ha : 0 ≤ a) (hL : 0 ≤ L) (hε : 0 ≤ ε) (hδD : 0 ≤ δD) :
    0 ≤ coldT a L ε δD := by
  unfold coldT; positivity

/-- The column factor `3(4/B² + (256/π)s_cm_c + T²)/m_c + (x_Z - x_c) + 2/(ax_Z)`. -/
noncomputable def colFac (a ν xc xZ : ℝ) (lam : ℂ) (T : ℝ) : ℝ :=
  3 * (4 / (‖lam / (2 * a)‖ * kumG (a * xc ^ 2 / (2 * ν))) ^ 2 +
    256 / π * (a * xc ^ 2 / (2 * ν)) * ouW a xc + T ^ 2) / ouW a xc + (xZ - xc) + 2 / (a * xZ)

/-- The moment factor. -/
noncomputable def momFac (a ν xc xZ T : ℝ) : ℝ :=
  Real.exp (-(a * xc ^ 2) / 4) * (1 / 2 + 16 * (a + 1) * Real.sqrt (a * xc ^ 2 / (2 * ν)) /
    Real.sqrt π + (a * xZ ^ 2 + 1) * (xZ - xc) + 8 * (a * xZ ^ 2 + 17) / (a * xZ)) +
    (a + 1) * T / Real.exp (-(a * xc ^ 2) / 4)

lemma sqrt_ouW (a x : ℝ) : Real.exp (-(a * x ^ 2) / 4) ^ 2 = ouW a x := by
  unfold ouW; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

set_option maxHeartbeats 1000000 in
/-- **The cold shape** (equations `centralprojv4:coldcontinue`, `centralprojv4:coldshape`): with the
Kummer smallness at the cut and `B = |b|G(s_X) ≥ 4`, `|H(X)| ≥ B/2`, `|H - 1| ≤ 2|b|G(s)` on
`[0, X]`, and the actual solution is `(y(X)/H(X))H` up to `T|y(X)|`. -/
theorem cold_shape (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) {X : ℝ} (hX : 0 ≤ X)
    (hX1 : X ≤ 1) {y y₁ : ℝ → ℂ} {E : ℝ → ℝ} {lam : ℂ} {L ε δD : ℝ} (hL : ‖lam‖ ≤ L)
    (hy : ∀ x ∈ Ioc 0 X, HasDerivAt y (y₁ x) x)
    (hy₁ : ∀ x ∈ Ioc 0 X,
      HasDerivAt y₁ ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * y₁ x + (lam + E x) * y x)) x)
    (hyc : ContinuousOn y (Icc 0 X)) (hy₁c : ContinuousOn y₁ (Icc 0 X))
    (hE : ∀ x ∈ Icc 0 X, 0 ≤ E x) (hEε : ∀ x ∈ Icc 0 X, E x ≤ ε)
    (hb : ‖lam / (2 * a)‖ ≤ 1 / 4)
    (hw : 16 * ‖lam / (2 * a)‖ * kumW (lam / (2 * a)) (a * X ^ 2 / (2 * ν)) ≤ 1)
    (hB : 4 ≤ ‖lam / (2 * a)‖ * kumG (a * X ^ 2 / (2 * ν)))
    (hδD : 0 ≤ δD)
    (hD : ‖y₁ X - y X / freeH ν a (lam - a) X * freeH1 ν a (lam - a) X‖ ≤ δD * ‖y X‖) :
    ‖lam / (2 * a)‖ * kumG (a * X ^ 2 / (2 * ν)) / 2 ≤ ‖freeH ν a (lam - a) X‖ ∧
    (∀ x ∈ Icc 0 X, ‖freeH ν a (lam - a) x - 1‖ ≤
      2 * ‖lam / (2 * a)‖ * kumG (a * x ^ 2 / (2 * ν))) ∧
    ∀ x ∈ Icc 0 X, ‖y x - y X / freeH ν a (lam - a) X * freeH ν a (lam - a) x‖ ≤
      coldT a L ε δD * ‖y X‖ := by
  have hν : 0 < ν := by linarith
  have ha0 : a ≠ 0 := ha.ne'
  set b := lam / (2 * a) with hbd
  set sX := a * X ^ 2 / (2 * ν) with hsXd
  set B := ‖b‖ * kumG sX with hBd
  set K := 1 + 2 * (a + L + ε) with hKd
  have hε0 : 0 ≤ ε := (hE 0 ⟨le_rfl, hX⟩).trans (hEε 0 ⟨le_rfl, hX⟩)
  have hL0 : 0 ≤ L := (norm_nonneg _).trans hL
  have hK : 0 < K := by rw [hKd]; positivity
  have hHk : ∀ x, freeH ν a (lam - a) x = kumM b (a * x ^ 2 / (2 * ν)) := fun x =>
    freeH_eq_kumM hν ha0 lam x
  have hHX : B / 2 ≤ ‖freeH ν a (lam - a) X‖ := by
    rw [hHk]; exact kumM_lower hb (by positivity) hw hB
  have hHXpos : 0 < ‖freeH ν a (lam - a) X‖ := lt_of_lt_of_le (by positivity) hHX
  have hHXne : freeH ν a (lam - a) X ≠ 0 := norm_pos_iff.mp hHXpos
  have hw4 : ∀ x ∈ Icc 0 X, 4 * ‖b‖ * kumW b (a * x ^ 2 / (2 * ν)) ≤ 1 := by
    intro x hx
    have hssX : a * x ^ 2 / (2 * ν) ≤ sX := by
      rw [hsXd]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hx.1 hx.2 2) ha.le) (by positivity)
    have h1 := mul_le_mul_of_nonneg_left (kumW_mono b hssX) (norm_nonneg b)
    have h2 : 0 ≤ ‖b‖ * kumW b sX := mul_nonneg (norm_nonneg _) (kumW_nonneg _ _)
    linarith
  have hS : ∀ x ∈ Icc 0 X, ‖freeH ν a (lam - a) x‖ ≤ 1 + 2 * B := by
    intro x hx
    have hs0 : 0 ≤ a * x ^ 2 / (2 * ν) := by have := hx.1; positivity
    have hssX : a * x ^ 2 / (2 * ν) ≤ sX := by
      rw [hsXd]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hx.1 hx.2 2) ha.le) (by positivity)
    rw [hHk]
    refine (kumM_upper hb hs0 (hw4 x hx)).trans ?_
    have := mul_le_mul_of_nonneg_left (kumG_mono hs0 hssX) (norm_nonneg b)
    rw [hBd]; linarith
  have hsub1 : ∀ x ∈ Icc 0 X, ‖freeH ν a (lam - a) x - 1‖ ≤
      2 * ‖b‖ * kumG (a * x ^ 2 / (2 * ν)) := by
    intro x hx
    have hs0 : 0 ≤ a * x ^ 2 / (2 * ν) := by have := hx.1; positivity
    have h := kumM_small hb hs0
    have hG := kumG_nonneg hs0
    have hW := hw4 x hx
    rw [hHk]
    have e : kumM b (a * x ^ 2 / (2 * ν)) - 1 = (kumM b (a * x ^ 2 / (2 * ν)) - 1 -
        b * (kumG (a * x ^ 2 / (2 * ν)) : ℂ)) + b * (kumG (a * x ^ 2 / (2 * ν)) : ℂ) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hG]
    have h2 : 4 * ‖b‖ ^ 2 * kumW b (a * x ^ 2 / (2 * ν)) * kumG (a * x ^ 2 / (2 * ν)) ≤
        ‖b‖ * kumG (a * x ^ 2 / (2 * ν)) := by
      have e2 : 4 * ‖b‖ ^ 2 * kumW b (a * x ^ 2 / (2 * ν)) * kumG (a * x ^ 2 / (2 * ν)) =
          ‖b‖ * kumG (a * x ^ 2 / (2 * ν)) * (4 * ‖b‖ * kumW b (a * x ^ 2 / (2 * ν))) := by ring
      rw [e2]; exact mul_le_of_le_one_right (by positivity) hW
    linarith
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
  refine ⟨hHX, hsub1, fun x hx => ?_⟩
  refine (hdiff x hx).trans ?_
  unfold coldT
  rw [← hKd]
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

set_option maxHeartbeats 2000000 in
/-- **The localized column in the Gaussian norm** (equation `centralprojv4:columnpoint`): a solution
of the fuel equation without source on `(0, x_c] ∪ [x_Z, ∞)`, with the cold Kummer shape at the cut,
the Robin defect `δ_D`, the hot weight `θ`, and `e^{-ax²/4}|u| ≤ Q` on the strip `[x_c, x_Z]`, has
`∫_0^∞ m|u|² ≤ Q²·colFac`. -/
theorem column_integral_bound (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    {xc xZ : ℝ} (hxc0 : 0 ≤ xc) (hxc1 : xc ≤ 1) (hxcZ : xc ≤ xZ) (hxZ : 0 < xZ)
    {ur ud : ℝ → ℂ} {E : ℝ → ℝ} {lam : ℂ} {L ε δD KE θ Q : ℝ} (hL : ‖lam‖ ≤ L)
    (hd : ∀ x, 0 < x → HasDerivAt ur (ud x) x)
    (hcold : ∀ x ∈ Ioc 0 xc,
      HasDerivAt ud ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * ud x + (lam + E x) * ur x)) x)
    (hhot : ∀ x ∈ Ici xZ,
      HasDerivAt ud ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * ud x + (lam + E x) * ur x)) x)
    (hurc : ContinuousOn ur (Ici 0)) (hudc : ContinuousOn ud (Ici 0))
    (hEc : Continuous E) (hE0 : ∀ x, 0 ≤ E x) (hEε : ∀ x ∈ Icc 0 xc, E x ≤ ε)
    (hEK : ∀ x, E x ≤ KE)
    (hb : ‖lam / (2 * a)‖ ≤ 1 / 4)
    (hw : 16 * ‖lam / (2 * a)‖ * kumW (lam / (2 * a)) (a * xc ^ 2 / (2 * ν)) ≤ 1)
    (hB : 4 ≤ ‖lam / (2 * a)‖ * kumG (a * xc ^ 2 / (2 * ν)))
    (hsX : 12 ≤ a * xc ^ 2 / (2 * ν))
    (hs3 : 2 * (7 * (672 * Real.exp 6 + 12) + 12) ≤ (a * xc ^ 2 / (2 * ν)) ^ 3)
    (hδD : 0 ≤ δD)
    (hD : ‖ud xc - ur xc / freeH ν a (lam - a) xc * freeH1 ν a (lam - a) xc‖ ≤ δD * ‖ur xc‖)
    (hθ0 : 0 ≤ θ) (hθa : 8 * θ ≤ a)
    (hre : ∀ x ∈ Ici xZ, 0 ≤ lam.re + ((2 * a * θ - 4 * ν * θ ^ 2) * x ^ 2 - 2 * ν * θ))
    (hint : IntegrableOn (fun x => ouW a x * ‖ur x‖ ^ 2) (Ioi 0))
    (hu12 : IntegrableOn (fun x => ouW a x * ‖ud x‖ ^ 2) (Ioi xZ))
    (hxu2 : IntegrableOn (fun x => ouW a x * ‖(x : ℂ) * ur x‖ ^ 2) (Ioi xZ))
    (hQ : ∀ x ∈ Icc xc xZ, Real.exp (-(a * x ^ 2) / 4) * ‖ur x‖ ≤ Q) :
    ∫ x in Ioi 0, ouW a x * ‖ur x‖ ^ 2 ≤ Q ^ 2 * colFac a ν xc xZ lam (coldT a L ε δD) := by
  have hν : 0 < ν := by linarith
  have hQ0 : 0 ≤ Q :=
    (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)).trans (hQ xc ⟨le_rfl, hxcZ⟩)
  have hptQ : ∀ x ∈ Icc xc xZ, ouW a x * ‖ur x‖ ^ 2 ≤ Q ^ 2 := by
    intro x hx
    have h1 := hQ x hx
    have h0 : 0 ≤ Real.exp (-(a * x ^ 2) / 4) * ‖ur x‖ := by positivity
    calc ouW a x * ‖ur x‖ ^ 2 = (Real.exp (-(a * x ^ 2) / 4) * ‖ur x‖) ^ 2 := by
          rw [mul_pow, sqrt_ouW]
      _ ≤ Q ^ 2 := pow_le_pow_left₀ h0 h1 2
  set f : ℝ → ℝ := fun x => ouW a x * ‖ur x‖ ^ 2 with hfd
  have hint2 : IntegrableOn f (Ioi xc) := hint.mono_set (Ioi_subset_Ioi hxc0)
  have hint1 : IntegrableOn f (Ioc 0 xc) := hint.mono_set Ioc_subset_Ioi_self
  have hint3 : IntegrableOn f (Ioc xc xZ) := hint2.mono_set Ioc_subset_Ioi_self
  have hint4 : IntegrableOn f (Ioi xZ) := hint2.mono_set (Ioi_subset_Ioi hxcZ)
  have hs1 : ∫ x in Ioi 0, f x = (∫ x in Ioc 0 xc, f x) + ∫ x in Ioi xc, f x := by
    rw [← Ioc_union_Ioi_eq_Ioi hxc0, setIntegral_union (Ioc_disjoint_Ioi le_rfl)
      measurableSet_Ioi hint1 hint2]
  have hs2 : ∫ x in Ioi xc, f x = (∫ x in Ioc xc xZ, f x) + ∫ x in Ioi xZ, f x := by
    rw [← Ioc_union_Ioi_eq_Ioi hxcZ, setIntegral_union (Ioc_disjoint_Ioi le_rfl)
      measurableSet_Ioi hint3 hint4]
  -- the cold part
  set B := ‖lam / (2 * a)‖ * kumG (a * xc ^ 2 / (2 * ν)) with hBd
  set T := coldT a L ε δD with hTd
  have hB0 : 0 < B := by linarith
  have hcoldI : ∫ x in Ioc 0 xc, f x ≤ 3 * ‖ur xc‖ ^ 2 *
      (4 / B ^ 2 + 256 / π * (a * xc ^ 2 / (2 * ν)) * ouW a xc + T ^ 2) := by
    rw [← intervalIntegral.integral_of_le hxc0]
    have h := cold_integral_bound ha hν1 hν2.le hxc0 hxc1 hL (fun x hx => hd x hx.1) hcold
      (hurc.mono Icc_subset_Ici_self) (hudc.mono Icc_subset_Ici_self) (fun x _ => hE0 x) hEε hb hw
      hB hsX hs3 hδD hD
    refine h.trans ?_
    have h0 : 0 ≤ 3 * ‖ur xc‖ ^ 2 *
        (4 / B ^ 2 + 256 / π * (a * xc ^ 2 / (2 * ν)) * Real.exp (-(a * xc ^ 2 / 2)) + T ^ 2) := by
      have := Real.pi_pos
      positivity
    have e : Real.exp (-(a * xc ^ 2 / 2)) = ouW a xc := rfl
    rw [← e]
    calc xc * (3 * ‖ur xc‖ ^ 2 *
          (4 / B ^ 2 + 256 / π * (a * xc ^ 2 / (2 * ν)) * Real.exp (-(a * xc ^ 2 / 2)) +
            ((δD + 10 * ε / (1 + 2 * (a + L + ε))) * Real.exp (1 + 2 * (a + L + ε))) ^ 2))
        = xc * (3 * ‖ur xc‖ ^ 2 *
          (4 / B ^ 2 + 256 / π * (a * xc ^ 2 / (2 * ν)) * Real.exp (-(a * xc ^ 2 / 2)) + T ^ 2)) :=
          by rw [hTd]; rfl
      _ ≤ 1 * (3 * ‖ur xc‖ ^ 2 *
          (4 / B ^ 2 + 256 / π * (a * xc ^ 2 / (2 * ν)) * Real.exp (-(a * xc ^ 2 / 2)) + T ^ 2)) :=
          mul_le_mul_of_nonneg_right hxc1 h0
      _ = _ := one_mul _
  have hmc : 0 < ouW a xc := ouW_pos a xc
  have hurc2 : ‖ur xc‖ ^ 2 ≤ Q ^ 2 / ouW a xc := by
    rw [le_div_iff₀ hmc, mul_comm]; exact hptQ xc ⟨le_rfl, hxcZ⟩
  have hcold' : ∫ x in Ioc 0 xc, f x ≤ Q ^ 2 *
      (3 * (4 / B ^ 2 + 256 / π * (a * xc ^ 2 / (2 * ν)) * ouW a xc + T ^ 2) / ouW a xc) := by
    refine hcoldI.trans ?_
    have hX0 : 0 ≤ 4 / B ^ 2 + 256 / π * (a * xc ^ 2 / (2 * ν)) * ouW a xc + T ^ 2 := by
      have := Real.pi_pos; have := hmc; positivity
    calc 3 * ‖ur xc‖ ^ 2 * (4 / B ^ 2 + 256 / π * (a * xc ^ 2 / (2 * ν)) * ouW a xc + T ^ 2)
        ≤ 3 * (Q ^ 2 / ouW a xc) *
            (4 / B ^ 2 + 256 / π * (a * xc ^ 2 / (2 * ν)) * ouW a xc + T ^ 2) := by gcongr
      _ = _ := by field_simp
  -- the strip
  have hstripI : ∫ x in Ioc xc xZ, f x ≤ Q ^ 2 * (xZ - xc) := by
    rw [← intervalIntegral.integral_of_le hxcZ]
    have hcont : ContinuousOn f (Icc xc xZ) :=
      (continuous_ouW a).continuousOn.mul ((continuous_norm.comp_continuousOn
        (hurc.mono (fun x (hx : x ∈ Icc xc xZ) => mem_Ici.mpr (le_trans hxc0 hx.1)))).pow 2)
    have h := intervalIntegral.integral_mono_on (μ := volume) hxcZ
      (hcont.intervalIntegrable_of_Icc hxcZ) intervalIntegrable_const hptQ
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    linarith
  -- the hot part
  have hhotI := hot_integral_bound ha hν1 hν2 hxZ hθ0 hθa
    (fun x hx => hd x (lt_of_lt_of_le hxZ hx)) hhot hEc.continuousOn (fun x _ => hE0 x)
    (fun x _ => hEK x) hre hint4 hu12 hxu2
  have hZQ : (Real.exp (-(a * xZ ^ 2) / 4) * ‖ur xZ‖) ^ 2 ≤ Q ^ 2 :=
    pow_le_pow_left₀ (by positivity) (hQ xZ ⟨hxcZ, le_rfl⟩) 2
  have hhot' : ∫ x in Ioi xZ, f x ≤ Q ^ 2 * (2 / (a * xZ)) :=
    hhotI.trans (mul_le_mul_of_nonneg_right hZQ (by positivity))
  rw [hs1, hs2]
  unfold colFac
  have e : Q ^ 2 * (3 * (4 / B ^ 2 + 256 / π * (a * xc ^ 2 / (2 * ν)) * ouW a xc + T ^ 2) /
      ouW a xc + (xZ - xc) + 2 / (a * xZ)) = Q ^ 2 *
        (3 * (4 / B ^ 2 + 256 / π * (a * xc ^ 2 / (2 * ν)) * ouW a xc + T ^ 2) / ouW a xc) +
      Q ^ 2 * (xZ - xc) + Q ^ 2 * (2 / (a * xZ)) := by ring
  rw [e]
  linarith


/-- `m(x)(ax² + 1)² ≤ 64e^{-ax²/4}`. -/
lemma ouW_mul_sq_le (ha : 0 ≤ a) (x : ℝ) :
    ouW a x * (a * x ^ 2 + 1) ^ 2 ≤ 64 * Real.exp (-(a / 4) * x ^ 2) := by
  set y := a * x ^ 2 with hyd
  have hy : 0 ≤ y := by positivity
  have h1 : y + 1 ≤ 8 * Real.exp (y / 8) := by
    have := Real.add_one_le_exp (y / 8); linarith
  have h2 : (y + 1) ^ 2 ≤ 64 * Real.exp (y / 4) := by
    have h3 : (y + 1) ^ 2 ≤ (8 * Real.exp (y / 8)) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
    have e : (8 * Real.exp (y / 8)) ^ 2 = 64 * Real.exp (y / 4) := by
      rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; norm_num; ring_nf
    linarith
  have e1 : ouW a x = Real.exp (-(y / 2)) := by unfold ouW; rw [hyd]
  have e2 : -(a / 4) * x ^ 2 = y / 4 - y / 2 := by rw [hyd]; ring
  rw [e1, e2, Real.exp_sub]
  have hp := Real.exp_pos (y / 2)
  rw [Real.exp_neg, ← div_eq_inv_mul]
  rw [div_le_iff₀ hp]
  have : 64 * (Real.exp (y / 4) / Real.exp (y / 2)) * Real.exp (y / 2) = 64 * Real.exp (y / 4) := by
    field_simp
  rw [this]
  exact h2

/-- `(ax² + 1)e^{-y/8} ≤ (ax_Z² + 17)e^{-y/16}` with `y = a(x² - x_Z²) ≥ 0`. -/
lemma hot_moment_weight {xZ x : ℝ} (ha : 0 ≤ a) (hx : xZ ≤ x) (hxZ : 0 ≤ xZ) :
    (a * x ^ 2 + 1) * Real.exp (-(a / 8) * (x ^ 2 - xZ ^ 2)) ≤
      (a * xZ ^ 2 + 17) * Real.exp (-(a / 16) * (x ^ 2 - xZ ^ 2)) := by
  set y := a * (x ^ 2 - xZ ^ 2) with hyd
  have hx2 : xZ ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hxZ hx 2
  have hy : 0 ≤ y := mul_nonneg ha (by linarith)
  have e1 : -(a / 8) * (x ^ 2 - xZ ^ 2) = -(y / 16) + -(y / 16) := by rw [hyd]; ring
  have e2 : -(a / 16) * (x ^ 2 - xZ ^ 2) = -(y / 16) := by rw [hyd]; ring
  have e3 : a * x ^ 2 + 1 = (a * xZ ^ 2 + 1) + y := by rw [hyd]; ring
  rw [e1, e2, e3, Real.exp_add]
  set q := Real.exp (-(y / 16)) with hqd
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hyq : y * q ≤ 16 := by
    have h := Real.add_one_le_exp (y / 16)
    have h2 : Real.exp (y / 16) * q = 1 := by rw [hqd, ← Real.exp_add]; simp
    nlinarith
  have hZ0 : 0 ≤ a * xZ ^ 2 + 1 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hq1 (mul_nonneg hZ0 hq0.le)]

/-- The exact Gaussian identity `∫_0^X (ax² - 1)m = -Xm(X)` (equation
`centralprojv4:constantmoment`). -/
lemma integral_constant_moment (a X : ℝ) :
    ∫ x in (0 : ℝ)..X, ouW a x * (a * x ^ 2 - 1) = -(X * ouW a X) := by
  have hd : ∀ x ∈ uIcc (0 : ℝ) X, HasDerivAt (fun x => -(x * ouW a x))
      (ouW a x * (a * x ^ 2 - 1)) x := by
    intro x _
    have h1 : HasDerivAt (fun x => -(a * x ^ 2 / 2)) (-(a * x)) x := by
      have := ((hasDerivAt_pow 2 x).const_mul a).div_const 2
      convert this.neg using 1; push_cast; ring
    have h2 : HasDerivAt (ouW a) (ouW a x * (-(a * x))) x := by
      unfold ouW; exact h1.exp
    have h3 := ((hasDerivAt_id' x).mul h2).neg
    convert h3 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · show -(X * ouW a X) - -(0 * ouW a 0) = -(X * ouW a X)
    ring
  · exact ((continuous_ouW a).mul (by fun_prop)).intervalIntegrable _ _

set_option maxHeartbeats 4000000 in
/-- **The first Hermite moment of the localized column** (Lemma `centralprojv4:fuelcolumn`, second
estimate): under the hypotheses of `column_integral_bound`,
`|∫_0^∞ m(ax² - 1)u| ≤ Q·momFac`; the constant part of the cold continuation cancels through
`∫_0^{x_c}(ax² - 1)m = -x_cm(x_c)`. -/
theorem column_moment_bound (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    {xc xZ : ℝ} (hxc0 : 0 ≤ xc) (hxc1 : xc ≤ 1) (hxcZ : xc ≤ xZ) (hxZ : 0 < xZ)
    {ur ud : ℝ → ℂ} {E : ℝ → ℝ} {lam : ℂ} {L ε δD KE θ Q : ℝ} (hL : ‖lam‖ ≤ L)
    (hd : ∀ x, 0 < x → HasDerivAt ur (ud x) x)
    (hcold : ∀ x ∈ Ioc 0 xc,
      HasDerivAt ud ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * ud x + (lam + E x) * ur x)) x)
    (hhot : ∀ x ∈ Ici xZ,
      HasDerivAt ud ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * ud x + (lam + E x) * ur x)) x)
    (hurc : ContinuousOn ur (Ici 0)) (hudc : ContinuousOn ud (Ici 0))
    (hEc : Continuous E) (hE0 : ∀ x, 0 ≤ E x) (hEε : ∀ x ∈ Icc 0 xc, E x ≤ ε)
    (hEK : ∀ x, E x ≤ KE)
    (hb : ‖lam / (2 * a)‖ ≤ 1 / 4)
    (hw : 16 * ‖lam / (2 * a)‖ * kumW (lam / (2 * a)) (a * xc ^ 2 / (2 * ν)) ≤ 1)
    (hB : 4 ≤ ‖lam / (2 * a)‖ * kumG (a * xc ^ 2 / (2 * ν)))
    (hsX : 12 ≤ a * xc ^ 2 / (2 * ν))
    (hs3 : 2 * (7 * (672 * Real.exp 6 + 12) + 12) ≤ (a * xc ^ 2 / (2 * ν)) ^ 3)
    (hδD : 0 ≤ δD)
    (hD : ‖ud xc - ur xc / freeH ν a (lam - a) xc * freeH1 ν a (lam - a) xc‖ ≤ δD * ‖ur xc‖)
    (hθ0 : 0 ≤ θ) (hθa : 8 * θ ≤ a)
    (hre : ∀ x ∈ Ici xZ, 0 ≤ lam.re + ((2 * a * θ - 4 * ν * θ ^ 2) * x ^ 2 - 2 * ν * θ))
    (hint : IntegrableOn (fun x => ouW a x * ‖ur x‖ ^ 2) (Ioi 0))
    (hu12 : IntegrableOn (fun x => ouW a x * ‖ud x‖ ^ 2) (Ioi xZ))
    (hxu2 : IntegrableOn (fun x => ouW a x * ‖(x : ℂ) * ur x‖ ^ 2) (Ioi xZ))
    (hQ : ∀ x ∈ Icc xc xZ, Real.exp (-(a * x ^ 2) / 4) * ‖ur x‖ ≤ Q) :
    ‖∫ x in Ioi 0, (ouW a x : ℂ) * (((a * x ^ 2 - 1 : ℝ) : ℂ) * ur x)‖ ≤
      Q * momFac a ν xc xZ (coldT a L ε δD) := by
  have hν : 0 < ν := by linarith
  have ha0 : a ≠ 0 := ha.ne'
  have hQ0 : 0 ≤ Q :=
    (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)).trans (hQ xc ⟨le_rfl, hxcZ⟩)
  set g : ℝ → ℂ := fun x => (ouW a x : ℂ) * (((a * x ^ 2 - 1 : ℝ) : ℂ) * ur x) with hgd
  set sm := Real.exp (-(a * xc ^ 2) / 4) with hsmd
  have hsm0 : 0 < sm := Real.exp_pos _
  have hsm2 : sm ^ 2 = ouW a xc := sqrt_ouW a xc
  -- the norm of the integrand
  have hgn : ∀ x, ‖g x‖ = (Real.exp (-(a * x ^ 2) / 4) * |a * x ^ 2 - 1|) *
      (Real.exp (-(a * x ^ 2) / 4) * ‖ur x‖) := by
    intro x
    rw [hgd, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (ouW_pos a x), ← sqrt_ouW]
    ring
  -- integrability
  have hgc' : ContinuousOn g (Ici 0) :=
    (Complex.continuous_ofReal.comp (continuous_ouW a)).continuousOn.mul
      ((Complex.continuous_ofReal.comp (by fun_prop : Continuous fun x : ℝ =>
        a * x ^ 2 - 1)).continuousOn.mul hurc)
  have hgc : ContinuousOn g (Ioi 0) := hgc'.mono Ioi_subset_Ici_self
  have hgint : IntegrableOn g (Ioi 0) := by
    have hdom : IntegrableOn (fun x => (64 * Real.exp (-(a / 4) * x ^ 2) +
        ouW a x * ‖ur x‖ ^ 2) / 2) (Ioi 0) :=
      (((integrable_exp_neg_mul_sq (by positivity : 0 < a / 4)).integrableOn.const_mul 64).add
        hint).div_const 2
    refine Integrable.mono' hdom (hgc.aestronglyMeasurable measurableSet_Ioi)
      (Eventually.of_forall fun x => ?_)
    rw [hgn]
    set p := Real.exp (-(a * x ^ 2) / 4) * |a * x ^ 2 - 1| with hpd
    set q := Real.exp (-(a * x ^ 2) / 4) * ‖ur x‖ with hqd
    have hp2 : p ^ 2 ≤ 64 * Real.exp (-(a / 4) * x ^ 2) := by
      have h1 : p ^ 2 = ouW a x * (a * x ^ 2 - 1) ^ 2 := by
        rw [hpd, mul_pow, sqrt_ouW, sq_abs]
      have h2 : (a * x ^ 2 - 1) ^ 2 ≤ (a * x ^ 2 + 1) ^ 2 := by
        have : 0 ≤ a * x ^ 2 := by positivity
        nlinarith
      rw [h1]
      exact (mul_le_mul_of_nonneg_left h2 (ouW_pos a x).le).trans (ouW_mul_sq_le ha.le x)
    have hq2 : q ^ 2 = ouW a x * ‖ur x‖ ^ 2 := by rw [hqd, mul_pow, sqrt_ouW]
    nlinarith [sq_nonneg (p - q)]
  have hint1 : IntegrableOn g (Ioc 0 xc) := hgint.mono_set Ioc_subset_Ioi_self
  have hint2 : IntegrableOn g (Ioi xc) := hgint.mono_set (Ioi_subset_Ioi hxc0)
  have hs1 : ∫ x in Ioi 0, g x = (∫ x in Ioc 0 xc, g x) + ∫ x in Ioi xc, g x := by
    rw [← Ioc_union_Ioi_eq_Ioi hxc0, setIntegral_union (Ioc_disjoint_Ioi le_rfl)
      measurableSet_Ioi hint1 hint2]
  -- the cold continuation
  obtain ⟨hHX, hH1, hcs⟩ := cold_shape ha hν1 hν2.le hxc0 hxc1 hL (fun x hx => hd x hx.1) hcold
    (hurc.mono Icc_subset_Ici_self) (hudc.mono Icc_subset_Ici_self) (fun x _ => hE0 x) hEε hb hw
    hB hδD hD
  set b := lam / (2 * a) with hbd
  set sc := a * xc ^ 2 / (2 * ν) with hscd
  set B := ‖b‖ * kumG sc with hBd
  set T := coldT a L ε δD with hTd
  set H := freeH ν a (lam - a) with hHd
  have hB0 : 0 < B := by linarith
  have hb0 : 0 < ‖b‖ := by
    rcases (norm_nonneg b).lt_or_eq with h | h
    · exact h
    · rw [hBd, ← h, zero_mul] at hB0; exact absurd hB0 (lt_irrefl 0)
  have hHXpos : 0 < ‖H xc‖ := lt_of_lt_of_le (by positivity) hHX
  set c := ur xc / H xc with hcd
  have hcn : ‖c‖ ≤ 2 / B * ‖ur xc‖ := by
    rw [hcd, norm_div, div_le_iff₀ hHXpos]
    have := mul_le_mul_of_nonneg_left hHX (show 0 ≤ 2 / B * ‖ur xc‖ by positivity)
    have e : 2 / B * ‖ur xc‖ * (B / 2) = ‖ur xc‖ := by field_simp
    linarith
  have hL0 : 0 ≤ L := (norm_nonneg _).trans hL
  have hε0 : 0 ≤ ε := (hE0 0).trans (hEε 0 ⟨le_rfl, hxc0⟩)
  have hT0 : 0 ≤ T := coldT_nonneg ha.le hL0 hε0 hδD
  -- the growth factor `e^{s}m ≤ e^{s_c}m_c`
  have hgrow : ∀ x ∈ Icc 0 xc, kumG (a * x ^ 2 / (2 * ν)) * ouW a x ≤
      2 * Real.exp sc * ouW a xc := by
    intro x hx
    have hs0 : 0 ≤ a * x ^ 2 / (2 * ν) := by have := hx.1; positivity
    have h1 := KummerFrame.kumG_le_two_exp hs0
    have h2 : Real.exp (a * x ^ 2 / (2 * ν)) * ouW a x ≤ Real.exp sc * ouW a xc := by
      unfold ouW
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hx2 : x ^ 2 ≤ xc ^ 2 := pow_le_pow_left₀ hx.1 hx.2 2
      have hk : 0 ≤ a * (1 / ν - 1) / 2 := by
        have : 1 ≤ 1 / ν := by rw [le_div_iff₀ hν]; linarith
        have : 0 ≤ 1 / ν - 1 := by linarith
        positivity
      have e1 : a * x ^ 2 / (2 * ν) + -(a * x ^ 2 / 2) = a * (1 / ν - 1) / 2 * x ^ 2 := by
        field_simp; ring
      have e2 : sc + -(a * xc ^ 2 / 2) = a * (1 / ν - 1) / 2 * xc ^ 2 := by
        rw [hscd]; field_simp; ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_left hx2 hk
    calc kumG (a * x ^ 2 / (2 * ν)) * ouW a x ≤ 2 * Real.exp (a * x ^ 2 / (2 * ν)) * ouW a x :=
          mul_le_mul_of_nonneg_right h1 (ouW_pos a x).le
      _ = 2 * (Real.exp (a * x ^ 2 / (2 * ν)) * ouW a x) := by ring
      _ ≤ 2 * (Real.exp sc * ouW a xc) := by linarith
      _ = 2 * Real.exp sc * ouW a xc := by ring
  -- the cold integral
  set Cc := (a + 1) * (4 * ‖c‖ * ‖b‖ * Real.exp sc * ouW a xc + T * ‖ur xc‖) with hCcd
  have hcoldpt : ∀ x ∈ Icc 0 xc, ‖g x - c * ((ouW a x * (a * x ^ 2 - 1) : ℝ) : ℂ)‖ ≤ Cc := by
    intro x hx
    have hx1 : x ≤ 1 := hx.2.trans hxc1
    have e : g x - c * ((ouW a x * (a * x ^ 2 - 1) : ℝ) : ℂ) =
        ((ouW a x * (a * x ^ 2 - 1) : ℝ) : ℂ) * (c * (H x - 1) + (ur x - c * H x)) := by
      rw [hgd]; push_cast; ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (ouW_pos a x)]
    have hk : |a * x ^ 2 - 1| ≤ a + 1 := by
      have h0 : 0 ≤ a * x ^ 2 := by positivity
      have h1 : a * x ^ 2 ≤ a := by
        have : x ^ 2 ≤ 1 := by nlinarith [hx.1]
        nlinarith
      rw [abs_le]; constructor <;> linarith
    have hm1 : ouW a x ≤ 1 := by
      unfold ouW; apply Real.exp_le_one_iff.mpr
      have : 0 ≤ a * x ^ 2 / 2 := by positivity
      linarith
    have hA : ouW a x * ‖c * (H x - 1)‖ ≤ 4 * ‖c‖ * ‖b‖ * Real.exp sc * ouW a xc := by
      rw [norm_mul]
      have h1 := hH1 x hx
      have h2 := hgrow x hx
      calc ouW a x * (‖c‖ * ‖H x - 1‖) ≤ ouW a x * (‖c‖ * (2 * ‖b‖ *
            kumG (a * x ^ 2 / (2 * ν)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
              (ouW_pos a x).le
        _ = 2 * ‖c‖ * ‖b‖ * (kumG (a * x ^ 2 / (2 * ν)) * ouW a x) := by ring
        _ ≤ 2 * ‖c‖ * ‖b‖ * (2 * Real.exp sc * ouW a xc) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 4 * ‖c‖ * ‖b‖ * Real.exp sc * ouW a xc := by ring
    have hBn : ouW a x * ‖ur x - c * H x‖ ≤ T * ‖ur xc‖ := by
      have h1 := hcs x hx
      calc ouW a x * ‖ur x - c * H x‖ ≤ 1 * ‖ur x - c * H x‖ :=
            mul_le_mul_of_nonneg_right hm1 (norm_nonneg _)
        _ ≤ T * ‖ur xc‖ := by rw [one_mul]; exact h1
    calc ouW a x * |a * x ^ 2 - 1| * ‖c * (H x - 1) + (ur x - c * H x)‖
        ≤ |a * x ^ 2 - 1| * (ouW a x * ‖c * (H x - 1)‖ + ouW a x * ‖ur x - c * H x‖) := by
          have := norm_add_le (c * (H x - 1)) (ur x - c * H x)
          have h0 := (ouW_pos a x).le
          have h1 := abs_nonneg (a * x ^ 2 - 1)
          calc ouW a x * |a * x ^ 2 - 1| * ‖c * (H x - 1) + (ur x - c * H x)‖
              ≤ ouW a x * |a * x ^ 2 - 1| * (‖c * (H x - 1)‖ + ‖ur x - c * H x‖) :=
                mul_le_mul_of_nonneg_left this (mul_nonneg h0 h1)
            _ = _ := by ring
      _ ≤ (a + 1) * (4 * ‖c‖ * ‖b‖ * Real.exp sc * ouW a xc + T * ‖ur xc‖) := by
          apply mul_le_mul hk (add_le_add hA hBn)
            (add_nonneg (mul_nonneg (ouW_pos a x).le (norm_nonneg _))
              (mul_nonneg (ouW_pos a x).le (norm_nonneg _))) (by linarith)
  have hk_int : ∫ x in (0 : ℝ)..xc, c * ((ouW a x * (a * x ^ 2 - 1) : ℝ) : ℂ) =
      c * ((-(xc * ouW a xc) : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_constant_moment]
  have hgcI : ContinuousOn g (Icc 0 xc) :=
    (Complex.continuous_ofReal.comp (continuous_ouW a)).continuousOn.mul
      ((Complex.continuous_ofReal.comp (by fun_prop : Continuous fun x : ℝ =>
        a * x ^ 2 - 1)).continuousOn.mul (hurc.mono Icc_subset_Ici_self))
  have hcoldI : ‖∫ x in Ioc 0 xc, g x‖ ≤ ‖c‖ * (xc * ouW a xc) + Cc := by
    rw [← intervalIntegral.integral_of_le hxc0]
    have hsplit : ∫ x in (0 : ℝ)..xc, g x = (∫ x in (0 : ℝ)..xc,
        (g x - c * ((ouW a x * (a * x ^ 2 - 1) : ℝ) : ℂ))) +
        ∫ x in (0 : ℝ)..xc, c * ((ouW a x * (a * x ^ 2 - 1) : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_add]
      · congr 1; funext x; ring
      · exact (hgcI.sub (continuousOn_const.mul (Complex.continuous_ofReal.comp
          ((continuous_ouW a).mul (by fun_prop))).continuousOn)).intervalIntegrable_of_Icc hxc0
      · exact (continuousOn_const.mul (Complex.continuous_ofReal.comp
          ((continuous_ouW a).mul (by fun_prop))).continuousOn).intervalIntegrable_of_Icc hxc0
    rw [hsplit, hk_int]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖∫ x in (0 : ℝ)..xc, (g x - c * ((ouW a x * (a * x ^ 2 - 1) : ℝ) : ℂ))‖ ≤
        Cc * |xc - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro x hx
      rw [uIoc_of_le hxc0] at hx
      exact hcoldpt x ⟨hx.1.le, hx.2⟩
    have hCc0 : 0 ≤ Cc := le_trans (norm_nonneg _) (hcoldpt 0 ⟨le_rfl, hxc0⟩)
    have h2 : Cc * |xc - 0| ≤ Cc := by
      rw [sub_zero, abs_of_nonneg hxc0]
      exact mul_le_of_le_one_right hCc0 hxc1
    have h3 : ‖c * ((-(xc * ouW a xc) : ℝ) : ℂ)‖ = ‖c‖ * (xc * ouW a xc) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (mul_nonneg hxc0 (ouW_pos a xc).le)]
    rw [h3]; linarith
  -- the cold bound in terms of `Q`
  have hurQ : sm * ‖ur xc‖ ≤ Q := hQ xc ⟨le_rfl, hxcZ⟩
  have hGl := kumG_lower hsX hs3
  have hpi : 0 < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
  have hsc0 : 0 < Real.sqrt sc := Real.sqrt_pos.mpr (by linarith)
  have hbe : ‖b‖ * Real.exp sc ≤ 2 * Real.sqrt sc / Real.sqrt π * B := by
    rw [hBd]
    have h := mul_le_mul_of_nonneg_left hGl hb0.le
    have e : ‖b‖ * (Real.sqrt π * Real.exp sc / (2 * Real.sqrt sc)) * (2 * Real.sqrt sc /
        Real.sqrt π) = ‖b‖ * Real.exp sc := by field_simp
    calc ‖b‖ * Real.exp sc = ‖b‖ * (Real.sqrt π * Real.exp sc / (2 * Real.sqrt sc)) *
          (2 * Real.sqrt sc / Real.sqrt π) := e.symm
      _ ≤ ‖b‖ * kumG sc * (2 * Real.sqrt sc / Real.sqrt π) :=
          mul_le_mul_of_nonneg_right h (by positivity)
      _ = 2 * Real.sqrt sc / Real.sqrt π * (‖b‖ * kumG sc) := by ring
  have hcoldQ : ‖∫ x in Ioc 0 xc, g x‖ ≤ Q * (sm * (1 / 2 + 16 * (a + 1) * Real.sqrt sc /
      Real.sqrt π) + (a + 1) * T / sm) := by
    refine hcoldI.trans ?_
    have hu0 := norm_nonneg (ur xc)
    have hm0 := (ouW_pos a xc).le
    -- `|c|x_cm_c ≤ |u_c|m_c/2`
    have t1 : ‖c‖ * (xc * ouW a xc) ≤ ‖ur xc‖ * ouW a xc / 2 := by
      have h1 : ‖c‖ ≤ ‖ur xc‖ / 2 := by
        refine hcn.trans ?_
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hB0 (by norm_num)]
        nlinarith
      calc ‖c‖ * (xc * ouW a xc) ≤ ‖ur xc‖ / 2 * (1 * ouW a xc) :=
            mul_le_mul h1 (mul_le_mul_of_nonneg_right hxc1 hm0) (by positivity) (by positivity)
        _ = ‖ur xc‖ * ouW a xc / 2 := by ring
    -- `4(a+1)|c||b|e^{s_c}m_c ≤ 16(a+1)√s_c/√π·|u_c|m_c`
    have t2 : (a + 1) * (4 * ‖c‖ * ‖b‖ * Real.exp sc * ouW a xc) ≤
        16 * (a + 1) * Real.sqrt sc / Real.sqrt π * (‖ur xc‖ * ouW a xc) := by
      have h1 : ‖c‖ * (‖b‖ * Real.exp sc) ≤ 2 / B * ‖ur xc‖ * (2 * Real.sqrt sc /
          Real.sqrt π * B) := mul_le_mul hcn hbe (by positivity) (by positivity)
      have e : 2 / B * ‖ur xc‖ * (2 * Real.sqrt sc / Real.sqrt π * B) =
          4 * Real.sqrt sc / Real.sqrt π * ‖ur xc‖ := by field_simp; ring
      rw [e] at h1
      have ha1 : 0 ≤ a + 1 := by linarith
      calc (a + 1) * (4 * ‖c‖ * ‖b‖ * Real.exp sc * ouW a xc)
          = 4 * (a + 1) * ouW a xc * (‖c‖ * (‖b‖ * Real.exp sc)) := by ring
        _ ≤ 4 * (a + 1) * ouW a xc * (4 * Real.sqrt sc / Real.sqrt π * ‖ur xc‖) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 16 * (a + 1) * Real.sqrt sc / Real.sqrt π * (‖ur xc‖ * ouW a xc) := by ring
    have hum : ‖ur xc‖ * ouW a xc ≤ Q * sm := by
      rw [← hsm2]
      have := mul_le_mul_of_nonneg_right hurQ hsm0.le
      nlinarith
    have huT : ‖ur xc‖ ≤ Q / sm := by rw [le_div_iff₀ hsm0]; linarith
    rw [hCcd]
    have hX : ‖c‖ * (xc * ouW a xc) + (a + 1) * (4 * ‖c‖ * ‖b‖ * Real.exp sc * ouW a xc +
        T * ‖ur xc‖) ≤ (‖ur xc‖ * ouW a xc) * (1 / 2 + 16 * (a + 1) * Real.sqrt sc /
          Real.sqrt π) + (a + 1) * T * ‖ur xc‖ := by nlinarith
    refine hX.trans ?_
    have hk0 : 0 ≤ 1 / 2 + 16 * (a + 1) * Real.sqrt sc / Real.sqrt π := by
      have : 0 ≤ a + 1 := by linarith
      positivity
    have hT1 : 0 ≤ (a + 1) * T := mul_nonneg (by linarith) hT0
    calc (‖ur xc‖ * ouW a xc) * (1 / 2 + 16 * (a + 1) * Real.sqrt sc / Real.sqrt π) +
          (a + 1) * T * ‖ur xc‖
        ≤ (Q * sm) * (1 / 2 + 16 * (a + 1) * Real.sqrt sc / Real.sqrt π) +
          (a + 1) * T * (Q / sm) := add_le_add (mul_le_mul_of_nonneg_right hum hk0)
            (mul_le_mul_of_nonneg_left huT hT1)
      _ = Q * (sm * (1 / 2 + 16 * (a + 1) * Real.sqrt sc / Real.sqrt π) +
          (a + 1) * T / sm) := by field_simp
  -- the outer part: the strip and the hot continuation
  have hsub : Ioi xZ ⊆ Ici xZ := Ioi_subset_Ici_self
  have hmono := hot_pointwise_bound ha hν1 hν2 hxZ hθ0 hθa
    (fun x hx => hd x (lt_of_lt_of_le hxZ hx)) hhot hEc.continuousOn (fun x _ => hE0 x)
    (fun x _ => hEK x) hre (hint.mono_set (Ioi_subset_Ioi hxZ.le)) hu12 hxu2
  have hgn2 : IntegrableOn (fun x => ‖g x‖) (Ioi xc) := hint2.norm
  have hgn3 : IntegrableOn (fun x => ‖g x‖) (Ioc xc xZ) := hgn2.mono_set Ioc_subset_Ioi_self
  have hgn4 : IntegrableOn (fun x => ‖g x‖) (Ioi xZ) := hgn2.mono_set (Ioi_subset_Ioi hxcZ)
  have hlead : ∀ x, xc ≤ x → Real.exp (-(a * x ^ 2) / 4) * |a * x ^ 2 - 1| ≤
      (a * x ^ 2 + 1) * sm := by
    intro x hx
    have hx2 : xc ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hxc0 hx 2
    have h1 : Real.exp (-(a * x ^ 2) / 4) ≤ sm := by
      rw [hsmd]; apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left hx2 ha.le
      linarith
    have h2 : |a * x ^ 2 - 1| ≤ a * x ^ 2 + 1 := by
      have : 0 ≤ a * x ^ 2 := by positivity
      rw [abs_le]; constructor <;> linarith
    calc Real.exp (-(a * x ^ 2) / 4) * |a * x ^ 2 - 1| ≤ sm * (a * x ^ 2 + 1) :=
          mul_le_mul h1 h2 (abs_nonneg _) hsm0.le
      _ = (a * x ^ 2 + 1) * sm := by ring
  have hstrip : ∫ x in Ioc xc xZ, ‖g x‖ ≤ (a * xZ ^ 2 + 1) * sm * Q * (xZ - xc) := by
    rw [← intervalIntegral.integral_of_le hxcZ]
    have hpt : ∀ x ∈ Icc xc xZ, ‖g x‖ ≤ (a * xZ ^ 2 + 1) * sm * Q := by
      intro x hx
      rw [hgn]
      have h1 := hlead x hx.1
      have h2 : (a * x ^ 2 + 1) * sm ≤ (a * xZ ^ 2 + 1) * sm := by
        have hx2 : x ^ 2 ≤ xZ ^ 2 := pow_le_pow_left₀ (hxc0.trans hx.1) hx.2 2
        have := mul_le_mul_of_nonneg_left hx2 ha.le
        nlinarith
      have h3 := hQ x hx
      have h0 : 0 ≤ Real.exp (-(a * x ^ 2) / 4) * |a * x ^ 2 - 1| := by positivity
      calc Real.exp (-(a * x ^ 2) / 4) * |a * x ^ 2 - 1| * (Real.exp (-(a * x ^ 2) / 4) * ‖ur x‖)
          ≤ ((a * xZ ^ 2 + 1) * sm) * Q := mul_le_mul (h1.trans h2) h3 (by positivity)
            (by positivity)
        _ = (a * xZ ^ 2 + 1) * sm * Q := by ring
    have hcont : ContinuousOn (fun x => ‖g x‖) (Icc xc xZ) :=
      continuous_norm.comp_continuousOn (hgc'.mono fun x (hx : x ∈ Icc xc xZ) =>
        mem_Ici.mpr (hxc0.trans hx.1))
    have h := intervalIntegral.integral_mono_on (μ := volume) hxcZ
      (hcont.intervalIntegrable_of_Icc hxcZ) intervalIntegrable_const hpt
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    linarith
  have hhotb : ∫ x in Ioi xZ, ‖g x‖ ≤ sm * Q * (a * xZ ^ 2 + 17) * (8 / (a * xZ)) := by
    set w : ℝ → ℝ := fun x => sm * Q * (a * xZ ^ 2 + 17) * Real.exp (a / 16 * xZ ^ 2) *
      Real.exp (-(a / 16) * x ^ 2) with hwd
    have hwint : IntegrableOn w (Ioi xZ) :=
      ((integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < a / 16)).const_mul _).integrableOn
    have hpt : ∀ x ∈ Ioi xZ, ‖g x‖ ≤ w x := by
      intro x hx
      have hxZx : xZ ≤ x := (mem_Ioi.mp hx).le
      rw [hgn]
      have h1 := hlead x (hxcZ.trans hxZx)
      have hZQ := hQ xZ ⟨hxcZ, le_rfl⟩
      have h2 : Real.exp (-(a * x ^ 2) / 4) * ‖ur x‖ ≤
          Real.exp (-(a / 8) * (x ^ 2 - xZ ^ 2)) * Q := by
        have hm := hmono x (hsub hx)
        have e : Real.exp (-(a * x ^ 2) / 4) * Real.exp (θ * (x ^ 2 - xZ ^ 2)) =
            Real.exp (-(a / 4 - θ) * (x ^ 2 - xZ ^ 2)) * Real.exp (-(a * xZ ^ 2) / 4) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        have hx2 : xZ ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hxZ.le hxZx 2
        have h3 : Real.exp (-(a / 4 - θ) * (x ^ 2 - xZ ^ 2)) ≤
            Real.exp (-(a / 8) * (x ^ 2 - xZ ^ 2)) := by
          apply Real.exp_le_exp.mpr
          have : θ * (x ^ 2 - xZ ^ 2) ≤ a / 8 * (x ^ 2 - xZ ^ 2) :=
            mul_le_mul_of_nonneg_right (by linarith) (by linarith)
          nlinarith
        calc Real.exp (-(a * x ^ 2) / 4) * ‖ur x‖
            ≤ Real.exp (-(a * x ^ 2) / 4) * (Real.exp (θ * (x ^ 2 - xZ ^ 2)) * ‖ur xZ‖) :=
              mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le
          _ = Real.exp (-(a / 4 - θ) * (x ^ 2 - xZ ^ 2)) *
              (Real.exp (-(a * xZ ^ 2) / 4) * ‖ur xZ‖) := by
              rw [← mul_assoc, e, mul_assoc]
          _ ≤ Real.exp (-(a / 8) * (x ^ 2 - xZ ^ 2)) * Q :=
              mul_le_mul h3 hZQ (by positivity) (Real.exp_pos _).le
      have h3 := hot_moment_weight ha.le hxZx hxZ.le
      have h0 : 0 ≤ Real.exp (-(a * x ^ 2) / 4) * |a * x ^ 2 - 1| := by positivity
      calc Real.exp (-(a * x ^ 2) / 4) * |a * x ^ 2 - 1| *
            (Real.exp (-(a * x ^ 2) / 4) * ‖ur x‖)
          ≤ ((a * x ^ 2 + 1) * sm) * (Real.exp (-(a / 8) * (x ^ 2 - xZ ^ 2)) * Q) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = sm * Q * ((a * x ^ 2 + 1) * Real.exp (-(a / 8) * (x ^ 2 - xZ ^ 2))) := by ring
        _ ≤ sm * Q * ((a * xZ ^ 2 + 17) * Real.exp (-(a / 16) * (x ^ 2 - xZ ^ 2))) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = w x := by
            rw [hwd]
            simp only
            rw [show -(a / 16) * (x ^ 2 - xZ ^ 2) = a / 16 * xZ ^ 2 + -(a / 16) * x ^ 2 by ring,
              Real.exp_add]
            ring
    have hle : ∫ x in Ioi xZ, ‖g x‖ ≤ ∫ x in Ioi xZ, w x :=
      setIntegral_mono_on hgn4 hwint measurableSet_Ioi hpt
    refine hle.trans ?_
    rw [hwd]
    simp only
    rw [integral_const_mul]
    have hm := mills_tail (by positivity : (0 : ℝ) < a / 16) hxZ
    have hee : Real.exp (a / 16 * xZ ^ 2) * Real.exp (-(a / 16) * xZ ^ 2) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    calc sm * Q * (a * xZ ^ 2 + 17) * Real.exp (a / 16 * xZ ^ 2) *
          ∫ x in Ioi xZ, Real.exp (-(a / 16) * x ^ 2)
        ≤ sm * Q * (a * xZ ^ 2 + 17) * Real.exp (a / 16 * xZ ^ 2) *
          (Real.exp (-(a / 16) * xZ ^ 2) / (2 * (a / 16) * xZ)) :=
          mul_le_mul_of_nonneg_left hm (by positivity)
      _ = sm * Q * (a * xZ ^ 2 + 17) * (Real.exp (a / 16 * xZ ^ 2) *
          Real.exp (-(a / 16) * xZ ^ 2)) / (2 * (a / 16) * xZ) := by ring
      _ = sm * Q * (a * xZ ^ 2 + 17) * (8 / (a * xZ)) := by
          rw [hee]; field_simp; ring
  have houter : ‖∫ x in Ioi xc, g x‖ ≤
      sm * Q * ((a * xZ ^ 2 + 1) * (xZ - xc) + 8 * (a * xZ ^ 2 + 17) / (a * xZ)) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have hs2 : ∫ x in Ioi xc, ‖g x‖ = (∫ x in Ioc xc xZ, ‖g x‖) + ∫ x in Ioi xZ, ‖g x‖ := by
      rw [← Ioc_union_Ioi_eq_Ioi hxcZ, setIntegral_union (Ioc_disjoint_Ioi le_rfl)
        measurableSet_Ioi hgn3 hgn4]
    rw [hs2]
    have e : sm * Q * ((a * xZ ^ 2 + 1) * (xZ - xc) + 8 * (a * xZ ^ 2 + 17) / (a * xZ)) =
        (a * xZ ^ 2 + 1) * sm * Q * (xZ - xc) + sm * Q * (a * xZ ^ 2 + 17) * (8 / (a * xZ)) := by
      ring
    rw [e]; exact add_le_add hstrip hhotb
  rw [hs1]
  refine (norm_add_le _ _).trans ?_
  show _ ≤ Q * (sm * (1 / 2 + 16 * (a + 1) * Real.sqrt sc / Real.sqrt π +
    (a * xZ ^ 2 + 1) * (xZ - xc) + 8 * (a * xZ ^ 2 + 17) / (a * xZ)) + (a + 1) * T / sm)
  have e : Q * (sm * (1 / 2 + 16 * (a + 1) * Real.sqrt sc / Real.sqrt π +
      (a * xZ ^ 2 + 1) * (xZ - xc) + 8 * (a * xZ ^ 2 + 17) / (a * xZ)) + (a + 1) * T / sm) =
      Q * (sm * (1 / 2 + 16 * (a + 1) * Real.sqrt sc / Real.sqrt π) + (a + 1) * T / sm) +
      sm * Q * ((a * xZ ^ 2 + 1) * (xZ - xc) + 8 * (a * xZ ^ 2 + 17) / (a * xZ)) := by ring
  rw [e]
  exact add_le_add hcoldQ houter

end ColumnCore

end ThermoBlowup
