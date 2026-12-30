/-
Copyright (c) 2026. All rights reserved.

# The ratio of the free cold continuation on the low annulus (Lemma `fixedlowv4:localized`,
equation `fixedlowv4:coldratio`, free part)

For `b` in the low annulus `Ω(ρ, B)` and `0 ≤ μ ≤ 1`, the parameter `b_μ = b - μ/(2a)` ranges over
a fixed compact set avoiding `0` with `Re b_μ ≥ -1/16`. The free even solution
`H = e^{ax²/(2ν)}g`, `g = e^{-ax²/(2ν)}M(b_μ, 1/2, ax²/(2ν))`, has `|g| ≤ C₁a^{D₁}` on `[0, 2]`
(`lowv4_even_bound`) and `|g(X)|⁻¹ ≤ C₂a^{D₂}` on `[1/2, 2]` (`lowv4_even_values`), so
`|H(x)| ≤ C_ra^De^{-a(X² - x²)/(2ν)}|H(X)|` on `[0, X]`, `X ∈ [1/2, 1]`, without any assumption on
interior zeros (`fl_free_ratio`).
-/
import ThermoBlowup.LowOuterValues
import ThermoBlowup.RedFamilyFrame

open Real Set Filter Topology Metric

namespace ThermoBlowup

section FLRatio

/-- The compact parameter set of the shifted low annulus. -/
def ratioSet (ρ B : ℝ) : Set ℂ := {b : ℂ | -(1 / 16) ≤ b.re ∧ ρ / 8 ≤ ‖b‖ ∧ ‖b‖ ≤ B + 1}

lemma isCompact_ratioSet (ρ B : ℝ) : IsCompact (ratioSet ρ B) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · show IsClosed ({b : ℂ | -(1 / 16) ≤ b.re} ∩ ({b : ℂ | ρ / 8 ≤ ‖b‖} ∩ {b : ℂ | ‖b‖ ≤ B + 1}))
    exact (isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
  · exact (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := B + 1)).subset fun b hb => by
      rw [mem_closedBall, dist_zero_right]; exact hb.2.2

set_option maxHeartbeats 4000000 in
/-- **The free cold ratio on the low annulus**: there are `A₀`, `C_r`, `D` such that for `a ≥ A₀`,
`0 ≤ μ ≤ 1`, `b ∈ Ω(ρ, B)`, `X ∈ [1/2, 1]` and `x ∈ [0, X]`,
`|H(x)| ≤ C_ra^De^{-a(X² - x²)/(2ν)}|H(X)|` for the free even fuel solution
`H = freeH ν a (2ab - μ - a)`. -/
theorem fl_free_ratio {ν ρ B : ℝ} (hν : 0 < ν) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ A₀ Cr D : ℝ, 0 < A₀ ∧ 0 < Cr ∧ 0 ≤ D ∧ ∀ a, A₀ ≤ a → ∀ μ ∈ Icc (0 : ℝ) 1,
      ∀ b ∈ lowAnnulus ρ B, ∀ X ∈ Icc (1 / 2 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) X,
        ‖freeH ν a (2 * a * b - μ - a) x‖ ≤
          Cr * a ^ D * Real.exp (-(a * (X ^ 2 - x ^ 2) / (2 * ν))) *
            ‖freeH ν a (2 * a * b - μ - a) X‖ := by
  have hK := isCompact_ratioSet ρ B
  have hK0 : ∀ b ∈ ratioSet ρ B, b ≠ 0 := fun b hb h0 => by
    have := hb.2.1; rw [h0, norm_zero] at this; linarith
  have hKre : ∀ b ∈ ratioSet ρ B, -1 < b.re := fun b hb => by have := hb.1; linarith
  obtain ⟨A₁, C₁, D₁, hA₁, hC₁, hD₁, hbd⟩ := lowv4_even_bound hν hK hK0 hKre
  obtain ⟨A₂, C₂, D₂, hA₂, hC₂, hD₂, hval⟩ := lowv4_even_values hν hK hK0 hKre
  refine ⟨max (max A₁ A₂) (16 / ρ + 16), C₁ * C₂, D₁ + D₂, by positivity, by positivity,
    by linarith, fun a ha μ hμ b hb X hX x hx => ?_⟩
  simp only [max_le_iff] at ha
  obtain ⟨⟨haA₁, haA₂⟩, haρ⟩ := ha
  have ha0 : 0 < a := by have : 0 < 16 / ρ + 16 := by positivity
                         linarith
  -- the shifted parameter
  set s : ℝ := μ / (2 * a) with hsd
  have hs0 : 0 ≤ s := by rw [hsd]; have := hμ.1; positivity
  have hsρ : s ≤ ρ / 32 := by
    rw [hsd, div_le_iff₀ (by positivity)]
    have h1 : 16 / ρ * ρ = 16 := by field_simp
    have h2 : 16 / ρ ≤ a := by linarith
    have h3 : 16 ≤ a * ρ := by
      calc (16 : ℝ) = 16 / ρ * ρ := h1.symm
        _ ≤ a * ρ := mul_le_mul_of_nonneg_right h2 hρ0.le
    nlinarith [hμ.2]
  set b' : ℂ := b - (s : ℂ) with hb'd
  have hb'K : b' ∈ ratioSet ρ B := by
    obtain ⟨hre, hρb, hBb⟩ := hb
    refine ⟨?_, ?_, ?_⟩
    · rw [hb'd, Complex.sub_re, Complex.ofReal_re]; linarith
    · have := norm_sub_norm_le b (s : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0] at this
      linarith
    · have := norm_sub_le b (s : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0] at this
      linarith
  have hw : 2 * (a : ℂ) * b - μ - a = 2 * a * b' - a := by
    rw [hb'd, hsd]
    have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0.ne'
    push_cast
    field_simp
  rw [hw]
  -- the two bounds
  have hx2 : x ∈ Icc (0 : ℝ) 2 := ⟨hx.1, by linarith [hx.2, hX.2]⟩
  have hX2 : X ∈ Icc (1 / 2 : ℝ) 2 := ⟨hX.1, by linarith [hX.2]⟩
  have h1 := hbd a haA₁ b' hb'K x hx2
  obtain ⟨hXne, -, h2⟩ := hval a haA₂ b' hb'K X hX2
  set g := serSol ν a 0 (2 * a * b' - a) with hgd
  have hgX : 0 < ‖g X‖ := norm_pos_iff.mpr hXne
  have hratio : ‖g x‖ ≤ C₁ * C₂ * a ^ (D₁ + D₂) * ‖g X‖ := by
    have e : a ^ (D₁ + D₂) = a ^ D₁ * a ^ D₂ := Real.rpow_add ha0 D₁ D₂
    have h3 : 1 ≤ C₂ * a ^ D₂ * ‖g X‖ := by
      rw [inv_le_iff_one_le_mul₀ hgX] at h2
      linarith [mul_comm ‖g X‖ (C₂ * a ^ D₂)]
    calc ‖g x‖ ≤ C₁ * a ^ D₁ := h1
      _ = C₁ * a ^ D₁ * 1 := (mul_one _).symm
      _ ≤ C₁ * a ^ D₁ * (C₂ * a ^ D₂ * ‖g X‖) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = C₁ * C₂ * a ^ (D₁ + D₂) * ‖g X‖ := by rw [e]; ring
  -- restore the Gaussian factor
  unfold freeH
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
  have e : Real.exp (a * x ^ 2 / (2 * ν)) =
      Real.exp (-(a * (X ^ 2 - x ^ 2) / (2 * ν))) * Real.exp (a * X ^ 2 / (2 * ν)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e]
  have hE := Real.exp_pos (-(a * (X ^ 2 - x ^ 2) / (2 * ν)))
  have hE2 := Real.exp_pos (a * X ^ 2 / (2 * ν))
  calc Real.exp (-(a * (X ^ 2 - x ^ 2) / (2 * ν))) * Real.exp (a * X ^ 2 / (2 * ν)) * ‖g x‖
      ≤ Real.exp (-(a * (X ^ 2 - x ^ 2) / (2 * ν))) * Real.exp (a * X ^ 2 / (2 * ν)) *
          (C₁ * C₂ * a ^ (D₁ + D₂) * ‖g X‖) :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = C₁ * C₂ * a ^ (D₁ + D₂) * Real.exp (-(a * (X ^ 2 - x ^ 2) / (2 * ν))) *
          (Real.exp (a * X ^ 2 / (2 * ν)) * ‖g X‖) := by ring

end FLRatio

end ThermoBlowup
