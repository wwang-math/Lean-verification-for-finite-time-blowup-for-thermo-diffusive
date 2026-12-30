/-
Copyright (c) 2026. All rights reserved.

# The undifferentiated hot forcing bound (`hottempgradv5:forcing`)

The raw temperature equation `v_s - v_xx + a_effxv_x = H`, `H = εv + LE₀G(v)𝓕 + g`,
`g = -r - eẇ₀ + εy_h + cF_{a,v}`, has `|H| ≤ N a δ(1 + x)^{1/2}` on `b_h ≤ x ≤ 4Ξ`
(`(hottempgradv5:Hbound)`). The two-sided bounds on `g` are Lemma `hottempv5:forcing`
(`hot_forcing_sign`); the value bounds `-C₋δ(x/b_h)^{1/2} ≤ v ≤ 2δ` are Theorem `hottempv5:theorem`;
the reaction bound `0 ≤ LE₀G(v)𝓕 ≤ Caδ²P^{-J}(b_h/x)^{1/2}` follows from the fuel input and
`G(v) ≤ G(2δ) ≤ C`. With `1 + log x ≤ 3√(1 + x)`, `ε ≤ aδ`, `|c| ≤ Nδ`, `P^{-A} ≤ aδ`, `δ ≤ 1`,
these give the stated bound (`hot_H_bound`, `hot_forcing_H_bound`).
-/
import ThermoBlowup.HotForcing
import ThermoBlowup.HotGradients

open Real Set

namespace ThermoBlowup

/-- **The pointwise assembly of `(hottempgradv5:Hbound)`.** -/
theorem hot_H_bound {H v R g δ a ε c x C₁ Cv CR Nc Q : ℝ} (hx : 1 ≤ x) (ha : 1 ≤ a)
    (hCv : 0 ≤ Cv) (hNc0 : 0 ≤ Nc)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hε : 0 ≤ ε) (hεa : ε ≤ a * δ) (hc : |c| ≤ Nc * δ)
    (hC₁ : 0 ≤ C₁) (hQ : 0 ≤ Q) (hQa : Q ≤ a * δ)
    (hH : H = ε * v + R + g)
    (hv : |v| ≤ Cv * δ * √(1 + x)) (hR0 : 0 ≤ R) (hR : R ≤ CR * a * δ)
    (hgu : g ≤ ε * (C₁ - 2 * Real.log x) + |c| * (C₁ / (a * x ^ 2) + Q))
    (hgl : -Q - ε * (C₁ + 2 * Real.log x) - |c| * (C₁ / (a * x ^ 2) + Q) ≤ g) :
    |H| ≤ (Cv + CR + 1 + 6 * (C₁ + 1) + Nc * (C₁ + 1)) * a * δ * √(1 + x) := by
  have hs1 : 1 ≤ √(1 + x) := (Real.le_sqrt zero_le_one (by linarith)).mpr (by linarith)
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlogb := log_growth_bound hx
  have hNc : 0 ≤ Nc * δ := le_trans (abs_nonneg _) hc
  have hax2 : C₁ / (a * x ^ 2) ≤ C₁ := by
    rw [div_le_iff₀ (by positivity)]
    have : 1 ≤ a * x ^ 2 := by nlinarith
    nlinarith
  -- `|g| ≤ Q + ε(C₁ + 2 log x) + |c|(C₁/(ax²) + Q)`
  have hg : |g| ≤ Q + ε * (C₁ + 2 * Real.log x) + |c| * (C₁ / (a * x ^ 2) + Q) := by
    rw [abs_le]; constructor
    · linarith
    · have : ε * (C₁ - 2 * Real.log x) ≤ ε * (C₁ + 2 * Real.log x) :=
        mul_le_mul_of_nonneg_left (by linarith) hε
      have : 0 ≤ |c| * (C₁ / (a * x ^ 2) + Q) := by positivity
      linarith
  -- each piece against `aδ√(1 + x)`
  have ha0 : 0 ≤ a := by linarith
  have hS : 0 ≤ a * δ * √(1 + x) := by positivity
  have p1 : |ε * v| ≤ Cv * a * δ * √(1 + x) := by
    rw [abs_mul, abs_of_nonneg hε]
    have hCv : 0 ≤ Cv * δ * √(1 + x) := le_trans (abs_nonneg _) hv
    calc ε * |v| ≤ (a * δ) * (Cv * δ * √(1 + x)) := mul_le_mul hεa hv (abs_nonneg _) (by positivity)
      _ = Cv * a * δ * √(1 + x) * δ := by ring
      _ ≤ Cv * a * δ * √(1 + x) * 1 := by
          apply mul_le_mul_of_nonneg_left hδ1
          positivity
      _ = Cv * a * δ * √(1 + x) := by ring
  have p2 : R ≤ CR * a * δ * √(1 + x) := by
    have hCR : 0 ≤ CR * a * δ := le_trans hR0 hR
    calc R ≤ CR * a * δ := hR
      _ = CR * a * δ * 1 := by ring
      _ ≤ CR * a * δ * √(1 + x) := mul_le_mul_of_nonneg_left hs1 hCR
  have p3 : Q ≤ 1 * a * δ * √(1 + x) := by
    calc Q ≤ a * δ := hQa
      _ = a * δ * 1 := by ring
      _ ≤ a * δ * √(1 + x) := mul_le_mul_of_nonneg_left hs1 (by positivity)
      _ = 1 * a * δ * √(1 + x) := by ring
  have p4 : ε * (C₁ + 2 * Real.log x) ≤ 6 * (C₁ + 1) * a * δ * √(1 + x) := by
    have h1 : C₁ + 2 * Real.log x ≤ 6 * (C₁ + 1) * √(1 + x) := by
      have : Real.log x ≤ 3 * √(1 + x) := by linarith
      nlinarith
    calc ε * (C₁ + 2 * Real.log x) ≤ (a * δ) * (6 * (C₁ + 1) * √(1 + x)) :=
          mul_le_mul hεa h1 (by positivity) (by positivity)
      _ = 6 * (C₁ + 1) * a * δ * √(1 + x) := by ring
  have p5 : |c| * (C₁ / (a * x ^ 2) + Q) ≤ Nc * (C₁ + 1) * a * δ * √(1 + x) := by
    have hQ1 : Q ≤ a := by nlinarith
    have h1 : C₁ / (a * x ^ 2) + Q ≤ (C₁ + 1) * a := by nlinarith
    calc |c| * (C₁ / (a * x ^ 2) + Q) ≤ (Nc * δ) * ((C₁ + 1) * a) :=
          mul_le_mul hc h1 (by positivity) hNc
      _ = Nc * (C₁ + 1) * a * δ * 1 := by ring
      _ ≤ Nc * (C₁ + 1) * a * δ * √(1 + x) := by
          apply mul_le_mul_of_nonneg_left hs1
          positivity
  rw [hH]
  calc |ε * v + R + g| ≤ |ε * v| + |R| + |g| := by
        have := abs_add_le (ε * v + R) g
        have := abs_add_le (ε * v) R
        linarith
    _ ≤ Cv * a * δ * √(1 + x) + CR * a * δ * √(1 + x) +
        (1 * a * δ * √(1 + x) + 6 * (C₁ + 1) * a * δ * √(1 + x) +
          Nc * (C₁ + 1) * a * δ * √(1 + x)) := by
        rw [abs_of_nonneg hR0]
        linarith
    _ = (Cv + CR + 1 + 6 * (C₁ + 1) + Nc * (C₁ + 1)) * a * δ * √(1 + x) := by ring

/-- **Lemma `hottempgradv5:forcing`**: with Lemma `hottempv5:forcing` (`hot_forcing_sign`) for `g`,
the value bound `|v| ≤ C_vδ(1 + x)^{1/2}` and the reaction bound `0 ≤ R ≤ C_Raδ`, the forcing
`H = εv + R + g` satisfies `|H| ≤ Kaδ(1 + x)^{1/2}` on `x ≥ b_h`. -/
theorem hot_forcing_H_bound {C₀ ε e c a P A bh δ Cv CR Nc : ℝ}
    {yh w0dot r Fav v R H : ℝ → ℝ} (hbh : 1 ≤ bh) (ha : 1 ≤ a) (he0 : 0 ≤ e) (heε : e ≤ ε)
    (hεa : ε ≤ a * δ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hc : |c| ≤ Nc * δ) (hCv : 0 ≤ Cv)
    (hNc : 0 ≤ Nc) (hPA0 : 0 ≤ P ^ (-A)) (hPA : P ^ (-A) ≤ a * δ)
    (hyh : ∀ x, bh ≤ x → |yh x + 2 * log x| ≤ C₀) (hw : ∀ x, bh ≤ x → |w0dot x| ≤ C₀)
    (hr : ∀ x, bh ≤ x → 0 ≤ r x ∧ r x ≤ P ^ (-A) * x ^ (-(7 / 4 : ℝ)))
    (hF : ∀ x, bh ≤ x → |Fav x| ≤ C₀ / (a * x ^ 2) + P ^ (-A) * x ^ (-(7 / 4 : ℝ)))
    (hH : ∀ x, bh ≤ x → H x = ε * v x + R x + (-r x - e * w0dot x + ε * yh x + c * Fav x))
    (hv : ∀ x, bh ≤ x → |v x| ≤ Cv * δ * √(1 + x))
    (hR : ∀ x, bh ≤ x → 0 ≤ R x ∧ R x ≤ CR * a * δ) :
    ∃ K, ∀ x, bh ≤ x → |H x| ≤ K * a * δ * √(1 + x) := by
  have ha0 : 0 < a := by linarith
  obtain ⟨C₁, hg, -⟩ := hot_forcing_sign (c := c) (by linarith : (0 : ℝ) < bh) ha0 he0 heε hyh hw hr hF
  set C₁' := max C₁ 0 with hC₁'
  have hC₁le : C₁ ≤ C₁' := le_max_left _ _
  have hC₁0 : 0 ≤ C₁' := le_max_right _ _
  refine ⟨Cv + CR + 1 + 6 * (C₁' + 1) + Nc * (C₁' + 1), fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans hbh hx
  have hx0 : 0 < x := by linarith
  obtain ⟨hgu, hgl⟩ := hg x hx
  have hQ0 : 0 ≤ P ^ (-A) * x ^ (-(7 / 4 : ℝ)) := mul_nonneg hPA0 (Real.rpow_nonneg hx0.le _)
  have hxr : x ^ (-(7 / 4 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num)
  have hQa : P ^ (-A) * x ^ (-(7 / 4 : ℝ)) ≤ a * δ :=
    le_trans (mul_le_of_le_one_right hPA0 hxr) hPA
  have hax : 0 < a * x ^ 2 := by positivity
  have hdiv : C₁ / (a * x ^ 2) ≤ C₁' / (a * x ^ 2) := div_le_div_of_nonneg_right hC₁le hax.le
  have hε0 : 0 ≤ ε := le_trans he0 heε
  have hgu' : -r x - e * w0dot x + ε * yh x + c * Fav x ≤
      ε * (C₁' - 2 * Real.log x) + |c| * (C₁' / (a * x ^ 2) + P ^ (-A) * x ^ (-(7 / 4 : ℝ))) := by
    have h1 : ε * (C₁ - 2 * Real.log x) ≤ ε * (C₁' - 2 * Real.log x) :=
      mul_le_mul_of_nonneg_left (by linarith) hε0
    have h2 : |c| * (C₁ / (a * x ^ 2) + P ^ (-A) * x ^ (-(7 / 4 : ℝ))) ≤
        |c| * (C₁' / (a * x ^ 2) + P ^ (-A) * x ^ (-(7 / 4 : ℝ))) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    linarith
  have hgl' : -(P ^ (-A) * x ^ (-(7 / 4 : ℝ))) - ε * (C₁' + 2 * Real.log x) -
      |c| * (C₁' / (a * x ^ 2) + P ^ (-A) * x ^ (-(7 / 4 : ℝ))) ≤
      -r x - e * w0dot x + ε * yh x + c * Fav x := by
    have h1 : ε * (C₁ + 2 * Real.log x) ≤ ε * (C₁' + 2 * Real.log x) :=
      mul_le_mul_of_nonneg_left (by linarith) hε0
    have h2 : |c| * (C₁ / (a * x ^ 2) + P ^ (-A) * x ^ (-(7 / 4 : ℝ))) ≤
        |c| * (C₁' / (a * x ^ 2) + P ^ (-A) * x ^ (-(7 / 4 : ℝ))) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    linarith
  exact hot_H_bound hx1 ha hCv hNc hδ hδ1 hε0 hεa hc hC₁0 hQ0 hQa (hH x hx) (hv x hx)
    (hR x hx).1 (hR x hx).2 hgu' hgl'

end ThermoBlowup
