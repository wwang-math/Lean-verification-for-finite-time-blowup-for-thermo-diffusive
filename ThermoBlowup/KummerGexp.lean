/-
Copyright (c) 2026. All rights reserved.

# The absolute asymptotics of `G` (`pocketv4:Gexp`)

`G'(s) = F(s)` solves `sF' = (s - 1/2)F + 1`, so `H(s) = F(s)e^{-s}√s` has `H' = e^{-s}s^{-1/2}`
and `H(0) = 0`; hence `H(s) = γ(1/2, s)`, `H(∞) = Γ(1/2) = √π` and
`0 ≤ √π - H(s) ≤ e^{-s}s^{-1/2}`, i.e. `|G'(s) - √πe^ss^{-1/2}| ≤ 1/s` (`kumF_asymp`).
With the ratio expansion `G/G' = 1 + 1/(2s) + 3/(4s²) + O(s⁻³)` (`kum_g_expansion`) this gives
`G(s) = √πe^ss^{-1/2}(1 + 1/(2s) + 3/(4s²) + O(s⁻³))` (`kumG_asymp`, equation `pocketv4:Gexp`)
and `ℰ_a = G(a/2) = (√(2πa)e^{a/2}/a)(1 + O(a⁻¹))` (`kumG_half_asymp`).
-/
import ThermoBlowup.PocketReal
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

/-- `H(s) = G'(s)e^{-s}√s`. -/
noncomputable def kumH (s : ℝ) : ℝ := kumF s * Real.exp (-s) * Real.sqrt s

lemma rpow_neg_half_eq {x : ℝ} (hx : 0 < x) : x ^ ((1 : ℝ) / 2 - 1) = 1 / Real.sqrt x := by
  rw [show (1 : ℝ) / 2 - 1 = -(1 / 2) by norm_num, Real.rpow_neg hx.le, Real.sqrt_eq_rpow]
  exact (one_div _).symm

lemma kumH_hasDerivAt {s : ℝ} (hs : 0 < s) :
    HasDerivAt kumH (Real.exp (-s) * s ^ ((1 : ℝ) / 2 - 1)) s := by
  have h1 := kumF_hasDerivAt s
  have h2 : HasDerivAt (fun s => Real.exp (-s)) (Real.exp (-s) * (-1)) s :=
    (hasDerivAt_neg s).exp
  have h3 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt s)) s := Real.hasDerivAt_sqrt hs.ne'
  have h : HasDerivAt kumH ((kumF1 s * Real.exp (-s) + kumF s * (Real.exp (-s) * (-1))) *
      Real.sqrt s + kumF s * Real.exp (-s) * (1 / (2 * Real.sqrt s))) s := (h1.mul h2).mul h3
  have hode := kumF_ode s
  have hq : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hq_eq : Real.sqrt s = s / Real.sqrt s := by
    rw [eq_div_iff hq.ne', Real.mul_self_sqrt hs.le]
  convert h using 1
  rw [rpow_neg_half_eq hs]
  calc Real.exp (-s) * (1 / Real.sqrt s) = Real.exp (-s) * (1 / Real.sqrt s) * 1 := by ring
    _ = Real.exp (-s) * (1 / Real.sqrt s) *
        (s * kumF1 s - s * kumF s + kumF s / 2) := by rw [hode]; ring
    _ = (kumF1 s * Real.exp (-s) - kumF s * Real.exp (-s)) * (s / Real.sqrt s) +
        kumF s * Real.exp (-s) * (1 / (2 * Real.sqrt s)) := by ring
    _ = _ := by rw [← hq_eq]; ring

lemma kumH_zero : kumH 0 = 0 := by simp [kumH]

lemma kumH_continuous : Continuous kumH := by
  have hF : Continuous kumF := continuous_iff_continuousAt.mpr fun s =>
    (kumF_hasDerivAt s).continuousAt
  unfold kumH
  exact (hF.mul (Real.continuous_exp.comp continuous_neg)).mul Real.continuous_sqrt

lemma gamma_half_integrable :
    IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ ((1 : ℝ) / 2 - 1)) (Ioi 0) :=
  Real.GammaIntegral_convergent (by norm_num)

/-- `H(s) → Γ(1/2) = √π`. -/
lemma kumH_tendsto : Tendsto kumH atTop (𝓝 (Real.sqrt π)) := by
  have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt kumH
      (Real.exp (-x) * x ^ ((1 : ℝ) / 2 - 1)) x := fun x hx => kumH_hasDerivAt hx
  have hlim := tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi hderiv gamma_half_integrable
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto kumH_continuous.continuousWithinAt hderiv
    gamma_half_integrable hlim
  rw [kumH_zero, sub_zero, ← Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 1 / 2),
    Real.Gamma_one_half_eq] at hint
  rw [hint]; exact hlim

/-- `0 ≤ √π - H(s) ≤ e^{-s}/√s`. -/
lemma kumH_tail {s : ℝ} (hs : 0 < s) :
    0 ≤ Real.sqrt π - kumH s ∧ Real.sqrt π - kumH s ≤ Real.exp (-s) / Real.sqrt s := by
  have hderiv : ∀ x ∈ Ioi s, HasDerivAt kumH (Real.exp (-x) * x ^ ((1 : ℝ) / 2 - 1)) x :=
    fun x hx => kumH_hasDerivAt (lt_trans hs hx)
  have hint' : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ ((1 : ℝ) / 2 - 1)) (Ioi s) :=
    gamma_half_integrable.mono_set (Ioi_subset_Ioi hs.le)
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto kumH_continuous.continuousWithinAt hderiv
    hint' kumH_tendsto
  rw [← hint]
  have hq : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  constructor
  · refine setIntegral_nonneg measurableSet_Ioi fun x hx => ?_
    have hx0 : 0 < x := lt_trans hs hx
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hx0.le _)
  · have hg : IntegrableOn (fun x : ℝ => 1 / Real.sqrt s * Real.exp (-x)) (Ioi s) :=
      (integrableOn_exp_neg_Ioi s).const_mul _
    calc ∫ x in Ioi s, Real.exp (-x) * x ^ ((1 : ℝ) / 2 - 1) ≤
        ∫ x in Ioi s, 1 / Real.sqrt s * Real.exp (-x) := by
          refine setIntegral_mono_on hint' hg measurableSet_Ioi fun x hx => ?_
          have hx0 : 0 < x := lt_trans hs hx
          rw [rpow_neg_half_eq hx0, mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          exact one_div_le_one_div_of_le hq (Real.sqrt_le_sqrt (le_of_lt hx))
      _ = 1 / Real.sqrt s * Real.exp (-s) := by rw [integral_const_mul, integral_exp_neg_Ioi]
      _ = Real.exp (-s) / Real.sqrt s := by ring

/-- **`G'(s) = √πe^ss^{-1/2}(1 - θ)`, `0 ≤ θ ≤ e^{-s}/√(πs)`**: `|G'(s) - √πe^s/√s| ≤ 1/s`. -/
theorem kumF_asymp {s : ℝ} (hs : 0 < s) :
    kumF s ≤ Real.sqrt π * Real.exp s / Real.sqrt s ∧
      Real.sqrt π * Real.exp s / Real.sqrt s - kumF s ≤ 1 / s := by
  obtain ⟨h0, h1⟩ := kumH_tail hs
  have hq : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hF : kumF s = kumH s * Real.exp s / Real.sqrt s := by
    have he : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add]; simp
    have k : kumH s * Real.exp s / Real.sqrt s =
        kumF s * (Real.exp (-s) * Real.exp s) * (Real.sqrt s / Real.sqrt s) := by
      unfold kumH; ring
    rw [k, he, div_self hq.ne']; ring
  have he : 0 < Real.exp s := Real.exp_pos s
  have hdiff : Real.sqrt π * Real.exp s / Real.sqrt s - kumF s =
      (Real.sqrt π - kumH s) * (Real.exp s / Real.sqrt s) := by rw [hF]; ring
  constructor
  · have : 0 ≤ (Real.sqrt π - kumH s) * (Real.exp s / Real.sqrt s) := by positivity
    linarith
  · rw [hdiff]
    calc (Real.sqrt π - kumH s) * (Real.exp s / Real.sqrt s) ≤
        Real.exp (-s) / Real.sqrt s * (Real.exp s / Real.sqrt s) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (Real.exp (-s) * Real.exp s) / (Real.sqrt s * Real.sqrt s) := by ring
      _ = 1 / s := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, Real.mul_self_sqrt hs.le]

lemma exp_neg_le_six_div_cube {s : ℝ} (hs : 0 < s) : Real.exp (-s) ≤ 6 / s ^ 3 := by
  have h := Real.pow_div_factorial_le_exp s hs.le 3
  have h6 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [h6] at h
  have he : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add]; simp
  rw [le_div_iff₀ (by positivity)]
  have hp : 0 < Real.exp (-s) := Real.exp_pos _
  nlinarith

/-- **Equation `(pocketv4:Gexp)`**: for `s ≥ 12`,
`|G(s)/(√πe^ss^{-1/2}) - (1 + 1/(2s) + 3/(4s²))| ≤ (7K + 12)/s³`, `K = 672e⁶ + 12`. -/
theorem kumG_asymp {s : ℝ} (hs : 12 ≤ s) :
    |kumG s / (Real.sqrt π * Real.exp s / Real.sqrt s) - (1 + 1 / (2 * s) + 3 / (4 * s ^ 2))| ≤
      (7 * (672 * Real.exp 6 + 12) + 12) / s ^ 3 := by
  have hs0 : 0 < s := by linarith
  set K := 672 * Real.exp 6 + 12 with hK
  have hK0 : 0 < K := by rw [hK]; positivity
  set T := 1 + 1 / (2 * s) + 3 / (4 * s ^ 2) with hT
  set φ := Real.sqrt π * Real.exp s / Real.sqrt s with hφ
  have hφ0 : 0 < φ := by rw [hφ]; have := Real.sqrt_pos.mpr Real.pi_pos; positivity
  have hF0 : 0 < kumF s := kumF_pos hs0.le
  obtain ⟨hFφ, hφF⟩ := kumF_asymp hs0
  obtain ⟨hgK, -⟩ := kum_g_expansion hs
  -- `F/φ = 1 - δ`, `0 ≤ δ ≤ e^{-s}`
  set δ := 1 - kumF s / φ with hδ
  have hδ0 : 0 ≤ δ := by
    rw [hδ, sub_nonneg, div_le_one hφ0]; exact hFφ
  have hδ1 : δ ≤ Real.exp (-s) := by
    rw [hδ, one_sub_div hφ0.ne', div_le_iff₀ hφ0]
    have hsq : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs0
    have hpi : 1 ≤ Real.sqrt π := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])
    have hsqs : Real.sqrt s ≤ s := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    calc φ - kumF s ≤ 1 / s := hφF
      _ ≤ Real.exp (-s) * φ := by
          rw [hφ, div_le_iff₀ hs0]
          have e1 : Real.exp (-s) * (Real.sqrt π * Real.exp s / Real.sqrt s) * s =
              Real.sqrt π * (s / Real.sqrt s) * (Real.exp (-s) * Real.exp s) := by ring
          rw [e1, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
          have : 1 ≤ s / Real.sqrt s := by rw [le_div_iff₀ hsq]; linarith
          nlinarith
  have hGφ : kumG s / φ = kumG s / kumF s * (1 - δ) := by
    rw [hδ]; field_simp; ring
  have hGF : kumG s / kumF s ≤ T + K / s ^ 3 := by
    have := (abs_le.mp hgK).2; linarith
  have hT2 : T ≤ 2 := by
    rw [hT]
    have h1 : 1 / (2 * s) ≤ 1 / 24 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h2 : 3 / (4 * s ^ 2) ≤ 3 / 576 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have hKs : K / s ^ 3 ≤ K := div_le_self hK0.le (by nlinarith)
  have hGF0 : 0 ≤ kumG s / kumF s := div_nonneg (kumG_pos hs0).le hF0.le
  have he6 := exp_neg_le_six_div_cube hs0
  rw [hGφ]
  have e : kumG s / kumF s * (1 - δ) - T = (kumG s / kumF s - T) - kumG s / kumF s * δ := by ring
  rw [e]
  calc |(kumG s / kumF s - T) - kumG s / kumF s * δ| ≤
      |kumG s / kumF s - T| + |kumG s / kumF s * δ| := abs_sub _ _
    _ ≤ K / s ^ 3 + (2 + K) * (6 / s ^ 3) := by
        refine add_le_add hgK ?_
        rw [abs_of_nonneg (mul_nonneg hGF0 hδ0)]
        exact mul_le_mul (by linarith) (hδ1.trans he6) hδ0 (by positivity)
    _ = (7 * K + 12) / s ^ 3 := by ring

/-- **`ℰ_a = (√(2πa)e^{a/2}/a)(1 + O(a⁻¹))`**: with `P₀ = √(2πa)e^{a/2}` (the leading term of `P`
in `(pocketv4:parameters)`), `|ℰ_a·a/P₀ - 1| ≤ C/a` for `a ≥ 24`. -/
theorem kumG_half_asymp {a : ℝ} (ha : 24 ≤ a) :
    |kumG (a / 2) * a / (Real.sqrt (2 * π * a) * Real.exp (a / 2)) - 1| ≤
      (2 + (7 * (672 * Real.exp 6 + 12) + 12) / 64) / a := by
  have ha0 : 0 < a := by linarith
  have h := kumG_asymp (show (12 : ℝ) ≤ a / 2 by linarith)
  set K := 672 * Real.exp 6 + 12 with hK
  have hK0 : 0 < K := by rw [hK]; positivity
  have hq : 0 < Real.sqrt (a / 2) := Real.sqrt_pos.mpr (by positivity)
  have k1 : Real.sqrt (2 * π * a) = Real.sqrt π * Real.sqrt (2 * a) := by
    rw [show 2 * π * a = π * (2 * a) by ring, Real.sqrt_mul Real.pi_pos.le]
  have k2 : Real.sqrt (2 * a) * Real.sqrt (a / 2) = a := by
    rw [← Real.sqrt_mul (by positivity), show 2 * a * (a / 2) = a ^ 2 by ring,
      Real.sqrt_sq ha0.le]
  have hφ : Real.sqrt π * Real.exp (a / 2) / Real.sqrt (a / 2) =
      Real.sqrt (2 * π * a) * Real.exp (a / 2) / a := by
    rw [k1, div_eq_div_iff hq.ne' ha0.ne']
    calc Real.sqrt π * Real.exp (a / 2) * a =
        Real.sqrt π * Real.exp (a / 2) * (Real.sqrt (2 * a) * Real.sqrt (a / 2)) := by rw [k2]
      _ = Real.sqrt π * Real.sqrt (2 * a) * Real.exp (a / 2) * Real.sqrt (a / 2) := by ring
  have hP0 : 0 < Real.sqrt (2 * π * a) * Real.exp (a / 2) := by
    have := Real.sqrt_pos.mpr (show 0 < 2 * π * a by positivity); positivity
  have heq : kumG (a / 2) * a / (Real.sqrt (2 * π * a) * Real.exp (a / 2)) =
      kumG (a / 2) / (Real.sqrt π * Real.exp (a / 2) / Real.sqrt (a / 2)) := by
    rw [hφ]; field_simp
  rw [heq]
  have hT : 1 + 1 / (2 * (a / 2)) + 3 / (4 * (a / 2) ^ 2) - 1 = 1 / a + 3 / a ^ 2 := by
    field_simp; ring
  have h3 : 3 / a ^ 2 ≤ 1 / (8 * a) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have h4 : (7 * K + 12) / (a / 2) ^ 3 ≤ (7 * K + 12) / 64 / a := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 < 7 * K + 12 := by positivity
    have ha2 : 576 ≤ a ^ 2 := by nlinarith
    have hcube : 64 * a ≤ (a / 2) ^ 3 := by nlinarith [mul_le_mul_of_nonneg_left ha2 ha0.le]
    nlinarith [mul_le_mul_of_nonneg_left hcube this.le]
  calc |kumG (a / 2) / (Real.sqrt π * Real.exp (a / 2) / Real.sqrt (a / 2)) - 1| ≤
      |kumG (a / 2) / (Real.sqrt π * Real.exp (a / 2) / Real.sqrt (a / 2)) -
          (1 + 1 / (2 * (a / 2)) + 3 / (4 * (a / 2) ^ 2))| +
        |1 + 1 / (2 * (a / 2)) + 3 / (4 * (a / 2) ^ 2) - 1| := abs_sub_le _ _ _
    _ ≤ (7 * K + 12) / (a / 2) ^ 3 + (1 / a + 3 / a ^ 2) := by
        rw [hT, abs_of_nonneg (show (0 : ℝ) ≤ 1 / a + 3 / a ^ 2 by positivity)]
        exact add_le_add h le_rfl
    _ ≤ (7 * K + 12) / 64 / a + (1 / a + 1 / (8 * a)) := by linarith
    _ ≤ (2 + (7 * K + 12) / 64) / a := by
        have k : 1 / (8 * a) ≤ 1 / a := by
          rw [div_le_div_iff₀ (by positivity) ha0]; linarith
        have e : (2 + (7 * K + 12) / 64) / a = 1 / a + 1 / a + (7 * K + 12) / 64 / a := by ring
        rw [e]; linarith

end ThermoBlowup
