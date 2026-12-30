/-
Copyright (c) 2026. All rights reserved.

# The compact-parameter cold Kummer ratio (Lemma `fixedlowv4:localized`, Step 2)

For `b` in a fixed compact annulus `ρ₁ ≤ |b| ≤ ρ₂ ≤ 1/4` (so that `b = (z - μ)/(2a)` for `z` on the
fixed circle `|z| = ρa`), the even free fuel solution `H = M(b, 1/2, ax²/(2d))` obeys the
Gaussian-decaying ratio bound `|H(y)/H(x_c)| ≤ Ca³e^{-a(x_c² - y²)/(2d)}` on `[0, x_c]`,
`x_c ∈ [1/2, 1]` (`kummer_ratio_annulus`, the annulus version of the Milestone M4 comparison),
and in the notation of the fuel resolvent, `|H_ν(x)| ≤ Ca³e^{-a(X² - x²)/(2ν)}|H_ν(X)|`
(`freeH_ratio_annulus`). This is the paper's equation `fixedlowv4:coldratio` for the free solution.
-/
import ThermoBlowup.CPCold

open Real Set Filter Topology Metric

namespace ThermoBlowup.KummerFrame

set_option maxHeartbeats 4000000 in
/-- **The compact-parameter Kummer comparison on an annulus** (the free part of equation
`fixedlowv4:coldratio`): for fixed `d > 0` and `0 < ρ₁`, `ρ₂ ≤ 1/4`, there are `a₀, C > 0` such
that for `a ≥ a₀`, `ρ₁ ≤ |b| ≤ ρ₂`, `x_c ∈ [1/2, 1]`: `H_d(x_c) ≠ 0` and
`|H_d(y)/H_d(x_c)| ≤ Ca³e^{-a(x_c² - y²)/(2d)}` on `[0, x_c]`. -/
theorem kummer_ratio_annulus {d ρ₁ ρ₂ : ℝ} (hd : 0 < d) (hρ₁ : 0 < ρ₁) (hρ₂ : ρ₂ ≤ 1 / 4) :
    ∃ a₀ C : ℝ, 0 < a₀ ∧ 0 < C ∧ ∀ a, a₀ ≤ a → ∀ b : ℂ, ρ₁ ≤ ‖b‖ → ‖b‖ ≤ ρ₂ →
      ∀ xc ∈ Icc (1 / 2 : ℝ) 1,
        evenHd d a b xc ≠ 0 ∧
        (∀ y ∈ Icc (0 : ℝ) xc,
          ‖evenHd d a b y / evenHd d a b xc‖ ≤
            C * a ^ 3 * Real.exp (-(a * (xc ^ 2 - y ^ 2) / (2 * d)))) := by
  set Kb : Set ℂ := {b : ℂ | ρ₁ ≤ ‖b‖ ∧ ‖b‖ ≤ ρ₂} with hKbdef
  have hK : IsCompact Kb := by
    refine (isCompact_closedBall (0 : ℂ) ρ₂).of_isClosed_subset ?_ ?_
    · exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    · intro b hb; rw [mem_closedBall_zero_iff]; exact hb.2
  have hK0 : ∀ b ∈ Kb, b ≠ 0 := by
    intro b hb h0; have := hb.1; rw [h0, norm_zero] at this; linarith
  have hKre : ∀ b ∈ Kb, -1 < b.re := by
    intro b hb
    linarith [(abs_le.mp ((Complex.abs_re_le_norm b).trans hb.2)).1]
  obtain ⟨a₁, cH, CH, ha₁, hcH, -, hMag⟩ := evenHm_magnitude_compact hd hK hK0 hKre
  set a₀ : ℝ := max a₁ 1 with ha₀def
  set C : ℝ := (2 + Real.exp 1 * (2 / d + 2) ^ 2) / cH with hCdef
  refine ⟨a₀, C, lt_of_lt_of_le one_pos (le_max_right _ _), by rw [hCdef]; positivity, ?_⟩
  intro a ha b hb1 hb2 xc hxc
  have ha1 : a₁ ≤ a := (le_max_left a₁ 1).trans ha
  have ha_ge1 : (1 : ℝ) ≤ a := (le_max_right a₁ 1).trans ha
  have ha0 : 0 < a := by linarith
  have hb_sphere : b ∈ Kb := ⟨hb1, hb2⟩
  have hb_quarter : ‖b‖ ≤ 1 / 4 := by linarith
  have hbre_abs : |b.re| ≤ 1 / 4 := by
    have := (Complex.abs_re_le_norm b).trans hb2
    linarith
  have hbre_lo : -(1 / 4 : ℝ) ≤ b.re := (abs_le.mp hbre_abs).1
  have hbre_hi : b.re ≤ 1 / 4 := (abs_le.mp hbre_abs).2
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
  exact ⟨hHnz, fun y hy => (hpoint y hy).1⟩

end ThermoBlowup.KummerFrame

namespace ThermoBlowup

open KummerFrame

lemma freeH_eq_evenHd {d a : ℝ} (ha : a ≠ 0) (lam : ℂ) (x : ℝ) :
    freeH d a (lam - a) x = evenHd d a (lam / (2 * a)) x := by
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  unfold freeH evenHd
  congr 2
  field_simp

/-- **The cold ratio of the free fuel solution on the fixed low circle** (equation
`fixedlowv4:coldratio`, free part): for `ρ₁ ≤ |λ/(2a)| ≤ ρ₂ ≤ 1/4` and `X ∈ [1/2, 1]`,
`H_ν(X) ≠ 0` and `|H_ν(x)| ≤ Ca³e^{-a(X² - x²)/(2ν)}|H_ν(X)|` on `[0, X]`. -/
theorem freeH_ratio_annulus {ν ρ₁ ρ₂ : ℝ} (hν : 0 < ν) (hρ₁ : 0 < ρ₁) (hρ₂ : ρ₂ ≤ 1 / 4) :
    ∃ a₀ C : ℝ, 0 < a₀ ∧ 0 < C ∧ ∀ a, a₀ ≤ a → ∀ lam : ℂ, ρ₁ ≤ ‖lam / (2 * a)‖ →
      ‖lam / (2 * a)‖ ≤ ρ₂ → ∀ X ∈ Icc (1 / 2 : ℝ) 1, freeH ν a (lam - a) X ≠ 0 ∧
        ∀ x ∈ Icc (0 : ℝ) X, ‖freeH ν a (lam - a) x‖ ≤
          C * a ^ 3 * Real.exp (-(a * (X ^ 2 - x ^ 2) / (2 * ν))) * ‖freeH ν a (lam - a) X‖ := by
  obtain ⟨a₀, C, ha₀, hC, h⟩ := kummer_ratio_annulus hν hρ₁ hρ₂
  refine ⟨a₀, C, ha₀, hC, fun a ha lam hl1 hl2 X hX => ?_⟩
  have ha0 : a ≠ 0 := (lt_of_lt_of_le ha₀ ha).ne'
  obtain ⟨hnz, hr⟩ := h a ha (lam / (2 * a)) hl1 hl2 X hX
  rw [freeH_eq_evenHd ha0]
  refine ⟨hnz, fun x hx => ?_⟩
  rw [freeH_eq_evenHd ha0]
  have h1 := hr x hx
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hnz)] at h1
  exact h1

end ThermoBlowup
