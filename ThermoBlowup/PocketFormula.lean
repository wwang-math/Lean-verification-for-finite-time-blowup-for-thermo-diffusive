/-
Copyright (c) 2026. All rights reserved.

# The representation `(pocketv4:outerformula)` of the pocket outer coefficient

For `1/2 ≤ ν < 1`, large `a`, `2 ≤ |b|ℰ_a ≤ 2a²/(1 - ν)` (`ℰ_a = G(a/2)`) and `0 ≤ μ ≤ 2|b|`:
`c_out(2ab) = (1 + c_*(1 + bℰ_a)(1 + ε₁))/(bℰ_a(1 + ε₂))`, `c_* = 2(1 - ν)/a²`,
`|ε₁| ≤ C/a`, `|ε₂| ≤ Ca³log a/ℰ_a` (`pocket_outer_formula`).

The proof combines the Kummer representation of the even solutions (`even_logDeriv_kummer`),
the small-parameter expansions (`kumM_small`, `kumM1_small`), the growth of `G`
(`kumG_growth`), the shift estimate `pocket_d_bound`, the thermal branch
`pocket_thermal_branch` and the algebraic core `pocket_core`.
-/
import ThermoBlowup.PocketOuter

open Real Set Filter Topology Metric MeasureTheory

namespace ThermoBlowup

/-- The remainder `ε₁(b)` of `(pocketv4:outerformula)`. -/
noncomputable def pocketEps1 (a ν μ : ℝ) (b : ℂ) : ℂ :=
  pkEps1 a ν (kumG (a / 2)) (kumF (a / 2)) b ((a : ℂ) * kumM1 b (a / 2) / kumM b (a / 2))
    (((a / ν : ℝ) : ℂ) * kumM1 (b - μ / (2 * a)) (a / (2 * ν)) / kumM (b - μ / (2 * a)) (a / (2 * ν)))

/-- The remainder `ε₂(b)` of `(pocketv4:outerformula)`. -/
noncomputable def pocketEps2 (a : ℝ) (b : ℂ) : ℂ :=
  pkEps2 a (kumG (a / 2)) (kumF (a / 2)) b ((a : ℂ) * kumM1 b (a / 2) / kumM b (a / 2))
    (recU1 a (2 * a * b - a) + a)

lemma log_bound_three {a : ℝ} (ha : 3 ≤ a) : 1 + Real.log (2 * a + 2) ≤ 4 * Real.log a := by
  have ha0 : 0 < a := by linarith
  have h1 : Real.log (2 * a + 2) ≤ Real.log (3 * a) :=
    Real.log_le_log (by positivity) (by linarith)
  have h2 : Real.log (3 * a) = Real.log 3 + Real.log a := Real.log_mul (by norm_num) ha0.ne'
  have h3 : Real.log 3 ≤ Real.log a := Real.log_le_log (by norm_num) ha
  have h4 : 1 / 2 ≤ Real.log 3 := by
    have h5 : Real.exp (1 / 2) ≤ 3 := by
      have := Real.exp_one_lt_d9
      have h6 : Real.exp (1 / 2) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
      linarith
    rw [Real.le_log_iff_exp_le (by norm_num)]; exact h5
  linarith

lemma log_le_lin {x : ℝ} (hx : 0 < x) : Real.log x ≤ x - 1 := by
  have := Real.add_one_le_exp (Real.log x)
  rw [Real.exp_log hx] at this; linarith

lemma pow_le_mul_exp_of {x κ δ : ℝ} {k : ℕ} (h : x ^ k * Real.exp (-(κ * x)) ≤ δ) :
    x ^ k ≤ δ * Real.exp (κ * x) := by
  have he : Real.exp (-(κ * x)) * Real.exp (κ * x) = 1 := by rw [← Real.exp_add]; simp
  calc x ^ k = x ^ k * Real.exp (-(κ * x)) * Real.exp (κ * x) := by rw [mul_assoc, he, mul_one]
    _ ≤ δ * Real.exp (κ * x) := mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

/-- The size of `b` on the annulus: from `ℰ ≥ K₀y`, `8064a⁶ ≤ (1 - ν)²K₀y` and
`|b|ℰ(1 - ν) ≤ 2a²`, `4032|b|a⁴ ≤ 1 - ν`. -/
lemma pocket_b_tiny {a ν K₀ E y nb : ℝ} (hν : 0 < 1 - ν) (hK₀ : 0 < K₀) (hy : 0 < y)
    (hE : K₀ * y ≤ E) (h6 : 8064 * a ^ 6 ≤ (1 - ν) ^ 2 * K₀ * y) (hnb : 0 ≤ nb)
    (hbE : nb * E * (1 - ν) ≤ 2 * a ^ 2) : nb * (4032 * a ^ 4) ≤ 1 - ν := by
  have h1 : nb * (K₀ * y) * (1 - ν) ≤ 2 * a ^ 2 := by
    calc nb * (K₀ * y) * (1 - ν) ≤ nb * E * (1 - ν) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE hnb) hν.le
      _ ≤ 2 * a ^ 2 := hbE
  have hP : 0 < K₀ * y * (1 - ν) := by positivity
  have h2 : nb * (4032 * a ^ 4) * (K₀ * y * (1 - ν)) ≤ (1 - ν) * (K₀ * y * (1 - ν)) := by
    calc nb * (4032 * a ^ 4) * (K₀ * y * (1 - ν)) =
        4032 * a ^ 4 * (nb * (K₀ * y) * (1 - ν)) := by ring
      _ ≤ 4032 * a ^ 4 * (2 * a ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 8064 * a ^ 6 := by ring
      _ ≤ (1 - ν) ^ 2 * K₀ * y := h6
      _ = (1 - ν) * (K₀ * y * (1 - ν)) := by ring
  exact le_of_mul_le_mul_right h2 hP

/-- The scalar estimates behind `|ε₁| ≤ C/a`. -/
lemma pocket_eps1_scalar {a ν nb g₁ gν η₁ ην w z : ℝ} (ha : 1 ≤ a) (hν : 0 < 1 - ν)
    (hnb0 : 0 ≤ nb) (hnb : nb * (4032 * a ^ 4) ≤ 1 - ν) (hg₁ : a / 2 ≤ g₁) (hgν : gν ≤ 4 * a)
    (hη₁ : η₁ ≤ 12 * nb * (7 * a)) (hην0 : 0 ≤ ην) (hην : ην ≤ 18 * nb * (7 * a))
    (hw0 : 0 ≤ w) (hz0 : 0 < z) (hwz : w * z ≤ 3) (hz : 24 * a ^ 3 ≤ (1 - ν) * z) :
    gν / (g₁ * (2 * (1 - ν) / a ^ 2)) * (4 * ην + w) ≤ 1 / a ∧
    8 * η₁ / (2 * (1 - ν) / a ^ 2) ≤ 1 / a := by
  have ha0 : 0 < a := by linarith
  have hc : 0 < 2 * (1 - ν) / a ^ 2 := by positivity
  have hratio : gν / (g₁ * (2 * (1 - ν) / a ^ 2)) ≤ 4 * a ^ 2 / (1 - ν) := by
    have k : (1 - ν) / a ≤ g₁ * (2 * (1 - ν) / a ^ 2) := by
      calc (1 - ν) / a = a / 2 * (2 * (1 - ν) / a ^ 2) := by field_simp
        _ ≤ g₁ * (2 * (1 - ν) / a ^ 2) := mul_le_mul_of_nonneg_right hg₁ hc.le
    have hk0 : 0 < (1 - ν) / a := by positivity
    rw [div_le_div_iff₀ (lt_of_lt_of_le hk0 k) hν]
    calc gν * (1 - ν) ≤ 4 * a * (1 - ν) := mul_le_mul_of_nonneg_right hgν hν.le
      _ = 4 * a ^ 2 * ((1 - ν) / a) := by field_simp
      _ ≤ 4 * a ^ 2 * (g₁ * (2 * (1 - ν) / a ^ 2)) := mul_le_mul_of_nonneg_left k (by positivity)
  have hA : 4 * a ^ 2 / (1 - ν) * (4 * ην) ≤ 1 / (2 * a) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hν (by positivity)]
    calc 4 * a ^ 2 * (4 * ην) * (2 * a) ≤ 4 * a ^ 2 * (4 * (18 * nb * (7 * a))) * (2 * a) := by
          gcongr
      _ = nb * (4032 * a ^ 4) := by ring
      _ ≤ 1 - ν := hnb
      _ = 1 * (1 - ν) := by ring
  have hB : 4 * a ^ 2 / (1 - ν) * w ≤ 1 / (2 * a) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hν (by positivity)]
    have h1 : 4 * a ^ 2 * w * (2 * a) * z ≤ 1 * (1 - ν) * z := by
      calc 4 * a ^ 2 * w * (2 * a) * z = 8 * a ^ 3 * (w * z) := by ring
        _ ≤ 8 * a ^ 3 * 3 := mul_le_mul_of_nonneg_left hwz (by positivity)
        _ = 24 * a ^ 3 := by ring
        _ ≤ (1 - ν) * z := hz
        _ = 1 * (1 - ν) * z := by ring
    exact le_of_mul_le_mul_right h1 hz0
  have hpos : 0 ≤ 4 * ην + w := by linarith
  constructor
  · calc gν / (g₁ * (2 * (1 - ν) / a ^ 2)) * (4 * ην + w) ≤
        4 * a ^ 2 / (1 - ν) * (4 * ην + w) := mul_le_mul_of_nonneg_right hratio hpos
      _ = 4 * a ^ 2 / (1 - ν) * (4 * ην) + 4 * a ^ 2 / (1 - ν) * w := by ring
      _ ≤ 1 / (2 * a) + 1 / (2 * a) := add_le_add hA hB
      _ = 1 / a := by ring
  · rw [div_le_div_iff₀ hc ha0, one_mul, le_div_iff₀ (by positivity)]
    calc 8 * η₁ * a * a ^ 2 ≤ 8 * (12 * nb * (7 * a)) * a * a ^ 2 := by gcongr
      _ = nb * (4032 * a ^ 4) / 6 := by ring
      _ ≤ (1 - ν) / 6 := by gcongr
      _ ≤ 2 * (1 - ν) := by linarith

/-- The scalar estimate behind `|ε₂| ≤ Ca³log a/ℰ_a`. -/
lemma pocket_eps2_scalar {a ν E nb g₁ η₁ L : ℝ} (ha : 3 ≤ a) (hν : 0 < 1 - ν) (hE : 0 < E)
    (hnb0 : 0 ≤ nb) (hnbE : nb * E * (1 - ν) ≤ 2 * a ^ 2) (hg₁ : a / 2 ≤ g₁)
    (hη₁ : η₁ ≤ 4 * nb * (3 * L)) (hL : L ≤ 4 * Real.log a) :
    4 * η₁ + 6 * nb / g₁ ≤ 408 / (1 - ν) * a ^ 3 * Real.log a / E := by
  have ha0 : 0 < a := by linarith
  have hlog : 1 ≤ Real.log a := by
    rw [Real.le_log_iff_exp_le ha0]
    have := Real.exp_one_lt_d9
    linarith
  have hl0 : 0 ≤ Real.log a := by linarith
  have hg₁0 : 0 < g₁ := lt_of_lt_of_le (by positivity) hg₁
  have h1 : 6 * nb / g₁ ≤ 12 * nb * Real.log a := by
    rw [div_le_iff₀ hg₁0]
    have k1 : nb * 1 ≤ nb * Real.log a := mul_le_mul_of_nonneg_left hlog hnb0
    have k3 : nb * Real.log a * 1 ≤ nb * Real.log a * g₁ :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hnb0 hl0)
    linarith
  have h2 : 4 * η₁ ≤ 192 * nb * Real.log a := by
    have : 4 * nb * (3 * L) ≤ 4 * nb * (3 * (4 * Real.log a)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hnb : nb ≤ 2 * a ^ 2 / ((1 - ν) * E) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have ha23 : a ^ 2 ≤ a ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  calc 4 * η₁ + 6 * nb / g₁ ≤ 204 * nb * Real.log a := by linarith
    _ ≤ 204 * (2 * a ^ 2 / ((1 - ν) * E)) * Real.log a :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnb (by norm_num)) hl0
    _ = 408 / (1 - ν) * a ^ 2 * Real.log a / E := by rw [← div_div]; ring
    _ ≤ 408 / (1 - ν) * a ^ 3 * Real.log a / E :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ha23 (by positivity)) hl0) hE.le

set_option maxHeartbeats 1600000 in
/-- **The representation at a fixed large `a`** (the quantitative core of
`pocket_outer_formula`). -/
lemma pocket_outer_at {ν a : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (ha1600 : 1600 ≤ a)
    (haS : 2 * kumS ≤ a)
    (h6 : 8064 * a ^ 6 ≤ (1 - ν) ^ 2 * (kumG kumS * Real.exp (-(kumS / 2))) * Real.exp (1 / 4 * a))
    (h3 : 24 * a ^ 3 ≤ (1 - ν) * Real.exp ((1 / ν - 1) / 4 * a))
    (b : ℂ) (μ : ℝ) (hbE1 : 2 ≤ ‖b‖ * kumG (a / 2))
    (hbE2 : ‖b‖ * kumG (a / 2) ≤ 2 * a ^ 2 / (1 - ν)) (hμ0 : 0 ≤ μ) (hμ2 : μ ≤ 2 * ‖b‖) :
    (serSol 1 a 0 (2 * a * b - a) 1 ≠ 0 ∧ serSol ν a 0 (2 * a * b - a - μ) 1 ≠ 0 ∧
        2 * a * b - a ∈ lowDisc 1 a 1 ∧
        serSol1 1 a 0 (2 * a * b - a) 1 / serSol 1 a 0 (2 * a * b - a) 1 -
          recU1 a (2 * a * b - a) ≠ 0 ∧ 1 + b * kumG (a / 2) ≠ 0) ∧
      ‖pocketEps1 a ν μ b‖ ≤ (16 * (4 + 4 * (672 * Real.exp 6 + 12)) + 6) / ((1 - ν) * a) + 2 / a ∧
      ‖pocketEps2 a b‖ ≤ 408 / (1 - ν) * a ^ 3 * Real.log a / kumG (a / 2) ∧
      cOut a ν μ (2 * a * b) =
        (1 + ((2 * (1 - ν) / a ^ 2 : ℝ) : ℂ) * (1 + b * kumG (a / 2)) * (1 + pocketEps1 a ν μ b)) /
          (b * kumG (a / 2) * (1 + pocketEps2 a b)) := by
  have hν0 : 0 < ν := by linarith
  have hνne : ν ≠ 0 := hν0.ne'
  have h1ν : 0 < 1 - ν := by linarith
  have hS := kumS_ge
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hK₀ : 0 < kumG kumS * Real.exp (-(kumS / 2)) :=
    mul_pos (kumG_pos (by linarith)) (Real.exp_pos _)
  have hs₁S : kumS ≤ a / 2 := by linarith
  have hs₁ν : a / 2 ≤ a / (2 * ν) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith only [ha0, h1ν]
  have hs₁p : 0 < a / 2 := by positivity
  have hsνp : 0 < a / (2 * ν) := by positivity
  have hsνa : a / (2 * ν) ≤ a := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [ha0, hν1]
  -- growth of `G`
  have hElow : kumG kumS * Real.exp (-(kumS / 2)) * Real.exp (1 / 4 * a) ≤ kumG (a / 2) := by
    have h := kumG_growth (le_refl kumS) hs₁S
    calc kumG kumS * Real.exp (-(kumS / 2)) * Real.exp (1 / 4 * a) =
        kumG kumS * Real.exp ((a / 2 - kumS) / 2) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ kumG (a / 2) := h
  have hEνlow : kumG (a / 2) * Real.exp ((1 / ν - 1) / 4 * a) ≤ kumG (a / (2 * ν)) := by
    have h := kumG_growth hs₁S hs₁ν
    have e : (1 / ν - 1) / 4 * a = (a / (2 * ν) - a / 2) / 2 := by field_simp; ring
    rw [e]; exact h
  -- abbreviations
  set E := kumG (a / 2) with hE
  set F₁ := kumF (a / 2) with hF₁
  set Eν := kumG (a / (2 * ν)) with hEν
  set Fν := kumF (a / (2 * ν)) with hFν
  set K₀ := kumG kumS * Real.exp (-(kumS / 2)) with hK₀def
  set y := Real.exp (1 / 4 * a) with hy
  set z := Real.exp ((1 / ν - 1) / 4 * a) with hzdef
  clear_value E F₁ Eν Fν K₀ y z
  have hEp : 0 < E := by rw [hE]; exact kumG_pos hs₁p
  have hF₁p : 0 < F₁ := by rw [hF₁]; exact kumF_pos hs₁p.le
  have hEνp : 0 < Eν := by rw [hEν]; exact kumG_pos hsνp
  have hFνp : 0 < Fν := by rw [hFν]; exact kumF_pos hsνp.le
  have hy0 : 0 < y := by rw [hy]; exact Real.exp_pos _
  have hz0 : 0 < z := by rw [hzdef]; exact Real.exp_pos _
  -- the size of `b`
  have hnb0 : 0 ≤ ‖b‖ := norm_nonneg b
  have hbE2' : ‖b‖ * E * (1 - ν) ≤ 2 * a ^ 2 := by
    have := hbE2; rwa [le_div_iff₀ h1ν] at this
  have htiny : ‖b‖ * (4032 * a ^ 4) ≤ 1 - ν :=
    pocket_b_tiny h1ν hK₀ hy0 hElow h6 hnb0 hbE2'
  have ha4 : a ≤ a ^ 4 := by
    calc a = a ^ 1 := (pow_one a).symm
      _ ≤ a ^ 4 := pow_le_pow_right₀ ha1 (by norm_num)
  have hb7a : ‖b‖ * (7 * a) ≤ 1 / 200 := by
    have : ‖b‖ * a ≤ ‖b‖ * a ^ 4 := mul_le_mul_of_nonneg_left ha4 hnb0
    linarith
  have hb14 : ‖b‖ ≤ 1 / 1400 := by
    have : ‖b‖ * 1 ≤ ‖b‖ * a := mul_le_mul_of_nonneg_left ha1 hnb0
    linarith
  -- the shifted parameter
  obtain ⟨bμ, hbμ⟩ : ∃ c : ℂ, c = b - μ / (2 * a) := ⟨_, rfl⟩
  have hshift : ‖(μ : ℂ) / (2 * a)‖ ≤ ‖b‖ / a := by
    rw [show ((μ : ℂ) / (2 * a)) = ((μ / (2 * a) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) ha0]
    have := mul_le_mul_of_nonneg_right hμ2 ha0.le
    linarith
  have hba : ‖b‖ / a ≤ ‖b‖ / 2 := div_le_div_of_nonneg_left hnb0 (by norm_num) (by linarith)
  have hbμhi : ‖bμ‖ ≤ 3 / 2 * ‖b‖ := by
    have k : ‖bμ‖ ≤ ‖b‖ + ‖(μ : ℂ) / (2 * a)‖ := by rw [hbμ]; exact norm_sub_le _ _
    linarith
  have hbμlo : ‖b‖ / 2 ≤ ‖bμ‖ := by
    have h := norm_sub_norm_le b ((μ : ℂ) / (2 * a))
    rw [← hbμ] at h
    linarith
  -- logarithmic sizes and the weights
  have hL₁ : 1 + Real.log (4 * (a / 2) + 2) ≤ 7 * a := by
    have := log_le_lin (show 0 < 4 * (a / 2) + 2 by positivity); linarith
  have hLν : 1 + Real.log (4 * (a / (2 * ν)) + 2) ≤ 7 * a := by
    have := log_le_lin (show 0 < 4 * (a / (2 * ν)) + 2 by positivity); linarith
  have hLν0 : 0 ≤ 1 + Real.log (4 * (a / (2 * ν)) + 2) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 4 * (a / (2 * ν)) + 2 by linarith); linarith
  have hcond₁ : ‖b‖ * (1 + Real.log (4 * (a / 2) + 2)) ≤ 1 := by
    calc ‖b‖ * (1 + Real.log (4 * (a / 2) + 2)) ≤ ‖b‖ * (7 * a) :=
          mul_le_mul_of_nonneg_left hL₁ hnb0
      _ ≤ 1 := by linarith
  have hcondν : ‖bμ‖ * (1 + Real.log (4 * (a / (2 * ν)) + 2)) ≤ 1 := by
    calc ‖bμ‖ * (1 + Real.log (4 * (a / (2 * ν)) + 2)) ≤ (3 / 2 * ‖b‖) * (7 * a) :=
          mul_le_mul hbμhi hLν hLν0 (by positivity)
      _ ≤ 1 := by linarith
  have hW₁ := kumW_le hs₁p.le hcond₁
  have hWν := kumW_le hsνp.le hcondν
  have hW₁0 : 0 ≤ kumW b (a / 2) := by
    unfold kumW; have := harmR_nonneg (⌈4 * (a / 2)⌉₊ + 1); positivity
  have hWν0 : 0 ≤ kumW bμ (a / (2 * ν)) := by
    unfold kumW; have := harmR_nonneg (⌈4 * (a / (2 * ν))⌉₊ + 1); positivity
  obtain ⟨η₁, hη₁⟩ : ∃ η : ℝ, η = 4 * ‖b‖ * kumW b (a / 2) := ⟨_, rfl⟩
  obtain ⟨ην, hην⟩ : ∃ η : ℝ, η = 4 * ‖bμ‖ * kumW bμ (a / (2 * ν)) := ⟨_, rfl⟩
  have hη₁b : η₁ ≤ 12 * ‖b‖ * (7 * a) := by
    rw [hη₁]
    calc 4 * ‖b‖ * kumW b (a / 2) ≤ 4 * ‖b‖ * (3 * (7 * a)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 12 * ‖b‖ * (7 * a) := by ring
  have hηνb : ην ≤ 18 * ‖b‖ * (7 * a) := by
    rw [hην]
    calc 4 * ‖bμ‖ * kumW bμ (a / (2 * ν)) ≤ 4 * (3 / 2 * ‖b‖) * (3 * (7 * a)) :=
          mul_le_mul (by linarith) (by linarith) hWν0 (by positivity)
      _ = 18 * ‖b‖ * (7 * a) := by ring
  have hη₁0 : 0 ≤ η₁ := by rw [hη₁]; positivity
  have hην0 : 0 ≤ ην := by rw [hην]; positivity
  have hη₁8 : η₁ ≤ 1 / 8 := by linarith
  have hην8 : ην ≤ 1 / 8 := by linarith
  -- the small-parameter expansions
  have hb4 : ‖b‖ ≤ 1 / 4 := by linarith
  have hbμ4 : ‖bμ‖ ≤ 1 / 4 := by linarith
  have h1 : ‖kumM b (a / 2) - (1 + b * E)‖ ≤ η₁ * ‖b * (E : ℂ)‖ := by
    have k := kumM_small hb4 hs₁p.le
    rw [← hE] at k
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hEp, hη₁]
    calc ‖kumM b (a / 2) - (1 + b * E)‖ = ‖kumM b (a / 2) - 1 - b * E‖ := by congr 1; ring
      _ ≤ 4 * ‖b‖ ^ 2 * kumW b (a / 2) * E := k
      _ = 4 * ‖b‖ * kumW b (a / 2) * (‖b‖ * E) := by ring
  have h1' : ‖kumM1 b (a / 2) - b * F₁‖ ≤ η₁ * ‖b * (F₁ : ℂ)‖ := by
    have k := kumM1_small hb4 hs₁p.le
    rw [← hF₁] at k
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hF₁p, hη₁]
    calc ‖kumM1 b (a / 2) - b * F₁‖ ≤ 4 * ‖b‖ ^ 2 * kumW b (a / 2) * F₁ := k
      _ = 4 * ‖b‖ * kumW b (a / 2) * (‖b‖ * F₁) := by ring
  have h2 : ‖kumM bμ (a / (2 * ν)) - (1 + bμ * Eν)‖ ≤ ην * ‖bμ * (Eν : ℂ)‖ := by
    have k := kumM_small hbμ4 hsνp.le
    rw [← hEν] at k
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hEνp, hην]
    calc ‖kumM bμ (a / (2 * ν)) - (1 + bμ * Eν)‖ = ‖kumM bμ (a / (2 * ν)) - 1 - bμ * Eν‖ := by
          congr 1; ring
      _ ≤ 4 * ‖bμ‖ ^ 2 * kumW bμ (a / (2 * ν)) * Eν := k
      _ = 4 * ‖bμ‖ * kumW bμ (a / (2 * ν)) * (‖bμ‖ * Eν) := by ring
  have h2' : ‖kumM1 bμ (a / (2 * ν)) - bμ * Fν‖ ≤ ην * ‖bμ * (Fν : ℂ)‖ := by
    have k := kumM1_small hbμ4 hsνp.le
    rw [← hFν] at k
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hFνp, hην]
    calc ‖kumM1 bμ (a / (2 * ν)) - bμ * Fν‖ ≤ 4 * ‖bμ‖ ^ 2 * kumW bμ (a / (2 * ν)) * Fν := k
      _ = 4 * ‖bμ‖ * kumW bμ (a / (2 * ν)) * (‖bμ‖ * Fν) := by ring
  -- `|bE| ≥ 2`, `|b_μE_ν| ≥ 2`
  have hβ : 2 ≤ ‖b * (E : ℂ)‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hEp]; exact hbE1
  have ha3 : 1 ≤ a ^ 3 := one_le_pow₀ ha1
  have hz48 : 48 ≤ z := by
    have : (1 - ν) * z ≤ 1 / 2 * z := mul_le_mul_of_nonneg_right (by linarith) hz0.le
    linarith
  have hEν4 : 4 * E ≤ Eν := by
    have : E * 48 ≤ E * z := mul_le_mul_of_nonneg_left hz48 hEp.le
    linarith
  have hβν' : 2 ≤ ‖bμ‖ * Eν := by
    have k1 : ‖b‖ / 2 * Eν ≤ ‖bμ‖ * Eν := mul_le_mul_of_nonneg_right hbμlo hEνp.le
    have k2 : ‖b‖ / 2 * (4 * E) ≤ ‖b‖ / 2 * Eν := mul_le_mul_of_nonneg_left hEν4 (by positivity)
    linarith
  have hβν : 2 ≤ ‖bμ * (Eν : ℂ)‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hEνp]; exact hβν'
  -- the thermal value
  have hth := pocket_thermal_branch ha1600 (show ‖b‖ < 1 / 2 by linarith)
  rw [← recU1_eq_recUlow] at hth
  have hT : ‖recU1 a (2 * a * b - a) + a‖ ≤ 3 * ‖b‖ := by
    have h1248 : 1248 * ‖b‖ / a ≤ ‖b‖ := by
      rw [div_le_iff₀ ha0]
      have := mul_le_mul_of_nonneg_left (show (1248 : ℝ) ≤ a by linarith) hnb0
      linarith
    have k : ‖recU1 a (2 * a * b - a) + a‖ ≤ ‖recU1 a (2 * a * b - a) + a + 2 * b‖ + ‖2 * b‖ := by
      calc ‖recU1 a (2 * a * b - a) + a‖ = ‖(recU1 a (2 * a * b - a) + a + 2 * b) - 2 * b‖ := by
            congr 1; ring
        _ ≤ _ := norm_sub_le _ _
    have k2 : ‖(2 : ℂ) * b‖ = 2 * ‖b‖ := by rw [norm_mul]; norm_num
    linarith
  -- `g₁ ≥ a/2`, `g_ν ≤ 4a` and the `d`-bound
  obtain ⟨hdb, hg₁lo, hgνhi⟩ := pocket_d_bound hν1 hν2 haS
  rw [← hE, ← hF₁, ← hEν, ← hFν] at hdb
  rw [← hE, ← hF₁] at hg₁lo
  rw [← hEν, ← hFν] at hgνhi
  have hg₁p : 0 < a * F₁ / E := by positivity
  have hsmall : 4 * η₁ + 6 * ‖b‖ / (a * F₁ / E) ≤ 1 / 2 := by
    have k : 6 * ‖b‖ / (a * F₁ / E) ≤ 12 * ‖b‖ := by
      rw [div_le_iff₀ hg₁p]
      have k1 : ‖b‖ * (a / 2) ≤ ‖b‖ * (a * F₁ / E) := mul_le_mul_of_nonneg_left hg₁lo hnb0
      have k2 : ‖b‖ * 1 ≤ ‖b‖ * (a / 2) := mul_le_mul_of_nonneg_left (by linarith) hnb0
      linarith
    linarith
  -- the core estimate
  obtain ⟨hM₁0, hMν0, hX₁T, h1β0, hε₂b, hε₁b, hident⟩ :=
    pocket_core (T := recU1 a (2 * a * b - a) + a) ha0 hν0 hν2 hEp hF₁p hEνp hFνp hη₁0 hη₁8
      hην0 hην8 hβ hβν h1 h1' h2 h2' hT hsmall
  -- the endpoint logarithmic derivatives
  have hs₁' : a / (2 * 1) = a / 2 := by ring
  obtain ⟨hG10, hV1⟩ := even_logDeriv_kummer one_pos a b (by rw [hs₁']; exact hM₁0)
  obtain ⟨hGν0, hVν⟩ := even_logDeriv_kummer hν0 a bμ hMν0
  rw [hs₁'] at hV1
  have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
  have hzz : 2 * (a : ℂ) * bμ - a = 2 * a * b - a - μ := by
    have k : 2 * (a : ℂ) * (μ / (2 * a)) = μ := by field_simp
    rw [hbμ, mul_sub, k]; ring
  rw [hzz] at hGν0 hVν
  have hcout : cOut a ν μ (2 * a * b) =
      (((a / ν : ℝ) : ℂ) * kumM1 bμ (a / (2 * ν)) / kumM bμ (a / (2 * ν)) -
          (a : ℂ) * kumM1 b (a / 2) / kumM b (a / 2) - ((a * (1 / ν - 1) : ℝ) : ℂ)) /
        ((a : ℂ) * kumM1 b (a / 2) / kumM b (a / 2) - (recU1 a (2 * a * b - a) + a)) := by
    unfold cOut
    rw [hVν, hV1]
    push_cast
    congr 1 <;> ring
  -- the disc and the denominator
  have hdisc : 2 * (a : ℂ) * b - a ∈ lowDisc 1 a 1 := by
    show 32 * 1 * ‖2 * (a : ℂ) * b - a‖ < (a * 1) ^ 2
    have k : ‖2 * (a : ℂ) * b - a‖ ≤ a * (2 * ‖b‖ + 1) := by
      calc ‖2 * (a : ℂ) * b - a‖ ≤ ‖2 * (a : ℂ) * b‖ + ‖(a : ℂ)‖ := norm_sub_le _ _
        _ = 2 * a * ‖b‖ + a := by
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]; norm_num
        _ = a * (2 * ‖b‖ + 1) := by ring
    have k2 : a * (2 * ‖b‖ + 1) ≤ a * 2 := mul_le_mul_of_nonneg_left (by linarith) ha0.le
    have k3 : a * 64 < a * a := mul_lt_mul_of_pos_left (by linarith) ha0
    nlinarith only [k, k2, k3]
  have hden : serSol1 1 a 0 (2 * a * b - a) 1 / serSol 1 a 0 (2 * a * b - a) 1 -
      recU1 a (2 * a * b - a) ≠ 0 := by
    rw [hV1]
    intro h
    apply hX₁T
    push_cast at h ⊢
    simp only [div_one] at h
    linear_combination h
  have hpe1 : pocketEps1 a ν μ b = pkEps1 a ν E F₁ b ((a : ℂ) * kumM1 b (a / 2) / kumM b (a / 2))
      (((a / ν : ℝ) : ℂ) * kumM1 bμ (a / (2 * ν)) / kumM bμ (a / (2 * ν))) := by
    unfold pocketEps1; rw [← hE, ← hF₁, ← hbμ]
  have hpe2 : pocketEps2 a b = pkEps2 a E F₁ b ((a : ℂ) * kumM1 b (a / 2) / kumM b (a / 2))
      (recU1 a (2 * a * b - a) + a) := by
    unfold pocketEps2; rw [← hE, ← hF₁]
  refine ⟨⟨hG10, hGν0, hdisc, hden, h1β0⟩, ?_, ?_, ?_⟩
  · -- `|ε₁| ≤ C/a`
    rw [hpe1]
    have hw : 3 / ‖bμ * (Eν : ℂ)‖ * z ≤ 3 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hEνp, div_mul_eq_mul_div,
        div_le_iff₀ (by linarith)]
      have k1 : ‖b‖ / 2 * Eν ≤ ‖bμ‖ * Eν := mul_le_mul_of_nonneg_right hbμlo hEνp.le
      have k2 : ‖b‖ / 2 * (E * z) ≤ ‖b‖ / 2 * Eν := mul_le_mul_of_nonneg_left hEνlow (by positivity)
      have k3 : 1 * z ≤ (‖b‖ / 2 * E) * z := mul_le_mul_of_nonneg_right (by linarith) hz0.le
      linarith
    obtain ⟨k1, k2⟩ := pocket_eps1_scalar (w := 3 / ‖bμ * (Eν : ℂ)‖) ha1 h1ν hnb0 htiny hg₁lo
      hgνhi hη₁b hην0 hηνb (by positivity) hz0 hw h3
    refine le_trans hε₁b (le_trans (add_le_add (add_le_add hdb k1) k2) (le_of_eq ?_))
    ring
  · -- `|ε₂| ≤ Ca³log a/E`
    rw [hpe2]
    have hlog : 1 + Real.log (4 * (a / 2) + 2) ≤ 4 * Real.log a := by
      have := log_bound_three (show 3 ≤ a by linarith)
      have e : 4 * (a / 2) + 2 = 2 * a + 2 := by ring
      rw [e]; exact this
    have hη₁L : η₁ ≤ 4 * ‖b‖ * (3 * (1 + Real.log (4 * (a / 2) + 2))) := by
      rw [hη₁]; exact mul_le_mul_of_nonneg_left hW₁ (by positivity)
    exact le_trans hε₂b (pocket_eps2_scalar (by linarith) h1ν hEp hnb0 hbE2' hg₁lo hη₁L hlog)
  · -- the representation
    rw [hcout, hpe1, hpe2]
    exact hident

/-- **Lemma `pocketv4:outer`, equation `(pocketv4:outerformula)`.** For `1/2 ≤ ν < 1` there are
`A, C` such that for `a ≥ A`, `2 ≤ |b|ℰ_a ≤ 2a²/(1 - ν)` (`ℰ_a = G(a/2)`; this contains the annulus
`N₀ ≤ |b|ℰ_a ≤ a²/(1 - ν)` for `N₀ ≥ 2`) and `0 ≤ μ ≤ 2|b|`: the endpoint denominators do not
vanish, and `c_out(2ab) = (1 + c_*(1 + bℰ_a)(1 + ε₁))/(bℰ_a(1 + ε₂))` with `|ε₁| ≤ C/a`,
`|ε₂| ≤ Ca³log a/ℰ_a`. -/
theorem pocket_outer_formula {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) :
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ a, A ≤ a → ∀ (b : ℂ) (μ : ℝ),
      2 ≤ ‖b‖ * kumG (a / 2) → ‖b‖ * kumG (a / 2) ≤ 2 * a ^ 2 / (1 - ν) → 0 ≤ μ →
      μ ≤ 2 * ‖b‖ →
      (serSol 1 a 0 (2 * a * b - a) 1 ≠ 0 ∧ serSol ν a 0 (2 * a * b - a - μ) 1 ≠ 0 ∧
        2 * a * b - a ∈ lowDisc 1 a 1 ∧
        serSol1 1 a 0 (2 * a * b - a) 1 / serSol 1 a 0 (2 * a * b - a) 1 -
          recU1 a (2 * a * b - a) ≠ 0 ∧ 1 + b * kumG (a / 2) ≠ 0) ∧
      ‖pocketEps1 a ν μ b‖ ≤ C / a ∧
      ‖pocketEps2 a b‖ ≤ C * a ^ 3 * Real.log a / kumG (a / 2) ∧
      cOut a ν μ (2 * a * b) =
        (1 + ((2 * (1 - ν) / a ^ 2 : ℝ) : ℂ) * (1 + b * kumG (a / 2)) * (1 + pocketEps1 a ν μ b)) /
          (b * kumG (a / 2) * (1 + pocketEps2 a b)) := by
  have hν0 : 0 < ν := by linarith
  have h1ν : 0 < 1 - ν := by linarith
  have hS := kumS_ge
  have hK₀ : 0 < kumG kumS * Real.exp (-(kumS / 2)) :=
    mul_pos (kumG_pos (by linarith)) (Real.exp_pos _)
  have hκ0 : 0 < (1 / ν - 1) / 4 := by
    have : 1 < 1 / ν := by rw [lt_div_iff₀ hν0]; linarith
    linarith
  obtain ⟨A₁, hA₁⟩ := eventually_atTop.mp (eventually_pow_mul_exp_le 6
    (by norm_num : (0 : ℝ) < 1 / 4)
    (by positivity : (0 : ℝ) < (1 - ν) ^ 2 * (kumG kumS * Real.exp (-(kumS / 2))) / 8064))
  obtain ⟨A₂, hA₂⟩ := eventually_atTop.mp
    (eventually_pow_mul_exp_le 3 hκ0 (by positivity : (0 : ℝ) < (1 - ν) / 24))
  refine ⟨max (max A₁ A₂) (max 1600 (2 * kumS)),
    max ((16 * (4 + 4 * (672 * Real.exp 6 + 12)) + 6) / (1 - ν) + 2) (408 / (1 - ν)),
    lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) (le_max_right _ _)),
    lt_max_of_lt_right (by positivity), ?_⟩
  intro a ha b μ hbE1 hbE2 hμ0 hμ2
  have haA₁ : A₁ ≤ a := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ha
  have haA₂ : A₂ ≤ a := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ha
  have ha1600 : 1600 ≤ a := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ha
  have haS : 2 * kumS ≤ a := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ha
  have h6 := pow_le_mul_exp_of (hA₁ a haA₁)
  have h3 := pow_le_mul_exp_of (hA₂ a haA₂)
  have h6' : 8064 * a ^ 6 ≤
      (1 - ν) ^ 2 * (kumG kumS * Real.exp (-(kumS / 2))) * Real.exp (1 / 4 * a) := by linarith
  have h3' : 24 * a ^ 3 ≤ (1 - ν) * Real.exp ((1 / ν - 1) / 4 * a) := by linarith
  obtain ⟨hnz, hε₁, hε₂, hrep⟩ :=
    pocket_outer_at hν1 hν2 ha1600 haS h6' h3' b μ hbE1 hbE2 hμ0 hμ2
  have ha0 : 0 < a := by linarith
  refine ⟨hnz, ?_, ?_, hrep⟩
  · calc ‖pocketEps1 a ν μ b‖ ≤
        (16 * (4 + 4 * (672 * Real.exp 6 + 12)) + 6) / ((1 - ν) * a) + 2 / a := hε₁
      _ = ((16 * (4 + 4 * (672 * Real.exp 6 + 12)) + 6) / (1 - ν) + 2) / a := by
          rw [← div_div]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_left _ _) ha0.le
  · have hE0 : 0 < kumG (a / 2) := kumG_pos (by positivity)
    have hl0 : 0 ≤ Real.log a := Real.log_nonneg (by linarith)
    calc ‖pocketEps2 a b‖ ≤ 408 / (1 - ν) * a ^ 3 * Real.log a / kumG (a / 2) := hε₂
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hl0) hE0.le

end ThermoBlowup
