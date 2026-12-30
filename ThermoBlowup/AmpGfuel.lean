/-
Copyright (c) 2026. All rights reserved.

Lemma `ampoverlapv4:lemma`, equation `ampoverlapv4:Gfuel` for the constructed family: with
`U₀ = f/(βν)`, `G_u/f₀ - U₀ = β∂_βU₀ - c·xU₀'` (`c = β∂_βa/(2a) ∈ [0, 1]`) and
`X = L²((0, ∞), e^{-ax²/2}dx)`: `‖G_u/f₀ - U₀‖_X² ≤ K a²³/P`.

* Cold interval `[0, x_c]`: `∂_βf(x) = ν + ∫_0^x∂_βf'` (`fuel_value_param`) and
  `m_ν|β∂_βf'| ≤ C₈aμQ` (`profile_H8_Dfdot`) give `|β∂_βf - βν| ≤ xC₈aμQe^{ax²/(2ν)}`; with the
  bounds of `gauss_close_family` for `f - βν` and `f'`, `|G| ≤ 2xe^{ax²/(2ν)}D`,
  `De^{a/(2ν)} ≤ B_ka¹⁰`.
* Outer region: `|β∂_βf| ≤ 10⁴(1 + Ẑ + η₊)f ≤ 54·10⁴af` up to `X_h = a_R + 40 log P/P`
  (`param_fuel_sharp`), `|f - β∂_βf| ≤ 2·10⁵(1 + x)²` beyond (`hot_fdot_family`), the
  envelope `U₀ ≤ (1 + x)^{1/4}` and `|xf'| ≤ 30P(1 + x)`; so `|G| ≤ 2·10⁶a(1 + x)²`.
-/
import ThermoBlowup.GaussCloseFamily
import ThermoBlowup.FuelValueDeriv
import ThermoBlowup.HotProfileFamily

open Real Set Filter Topology MeasureTheory Metric

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

/-- `Ẑ = 6 log β ≤ 4a` from `|a - 2 log β| ≤ log log β + 7`. -/
lemma cutZ_le_four_a {β a : ℝ} (hlog : 10 ^ 6 ≤ log β)
    (haβ : |a - 2 * log β| ≤ log (log β) + 7) (ha : 50000 ≤ a) : cutZ β ≤ 4 * a := by
  have hlb : 0 < log β := by linarith
  have h1 : log (log β) ≤ log β / 4 + 2 := by
    have e : log (log β) = log 4 + log (log β / 4) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; ring
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < log β / 4 by positivity)
    have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
    linarith
  have h2 := (abs_le.mp haβ).1
  unfold cutZ
  linarith

/-- The pointwise cold bound: `|e^{-as²/(2ν)}v| ≤ B` gives `|v| ≤ Be^{ax²/(2ν)}` for `s ≤ x`. -/
lemma cold_dot_bound {a ν s x C μ Q v : ℝ} (hν : 0 < ν) (ha : 0 ≤ a) (hs0 : 0 ≤ s)
    (hsx : s ≤ x) (hC : 0 ≤ C) (hμ : 0 ≤ μ) (hQ : 0 ≤ Q)
    (h : exp (-(a * s ^ 2) / (2 * ν)) * |v| ≤ C * a * μ * Q) :
    |v| ≤ C * a * μ * Q * exp (a / ν * x ^ 2 / 2) := by
  have he : exp (-(a * s ^ 2) / (2 * ν)) * exp (a / ν * s ^ 2 / 2) = 1 := by
    rw [← Real.exp_add]
    have : -(a * s ^ 2) / (2 * ν) + a / ν * s ^ 2 / 2 = 0 := by ring
    rw [this, Real.exp_zero]
  have hsx2 : exp (a / ν * s ^ 2 / 2) ≤ exp (a / ν * x ^ 2 / 2) := by
    apply exp_le_exp.mpr
    have h1 : s ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hs0 hsx 2
    have h2 : 0 ≤ a / ν := div_nonneg ha hν.le
    have := mul_le_mul_of_nonneg_left h1 h2
    linarith
  have h1 : |v| = exp (a / ν * s ^ 2 / 2) * (exp (-(a * s ^ 2) / (2 * ν)) * |v|) := by
    rw [← mul_assoc, mul_comm (exp (a / ν * s ^ 2 / 2)), he, one_mul]
  rw [h1]
  calc exp (a / ν * s ^ 2 / 2) * (exp (-(a * s ^ 2) / (2 * ν)) * |v|)
      ≤ exp (a / ν * s ^ 2 / 2) * (C * a * μ * Q) := mul_le_mul_of_nonneg_left h (exp_pos _).le
    _ ≤ exp (a / ν * x ^ 2 / 2) * (C * a * μ * Q) :=
        mul_le_mul_of_nonneg_right hsx2 (by positivity)
    _ = C * a * μ * Q * exp (a / ν * x ^ 2 / 2) := by ring

/-- The pointwise Gfuel integrand on the cold interval. -/
lemma gfuel_cold_abs {x e β ν d f f' c A E : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (he : 0 ≤ e)
    (hβ : 0 < β) (hν : 1 / 2 ≤ ν) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hE : 0 ≤ E)
    (hd : |d - β * ν| ≤ x * (A * e)) (hf : |f - β * ν| ≤ e * (E * β * x) * x)
    (hf' : |f'| ≤ e * (E * β * x)) :
    |(d - f) / (β * ν) - c * (x * f') / (β * ν)| ≤ 2 * x * e * (2 * E + A / (β * ν) / 2) := by
  have hν0 : 0 < ν := by linarith
  have hβν : 0 < β * ν := mul_pos hβ hν0
  have e1 : (d - f) / (β * ν) - c * (x * f') / (β * ν) =
      ((d - β * ν) - (f - β * ν) - c * (x * f')) / (β * ν) := by ring
  have e2 : 2 * x * e * (2 * E + A / (β * ν) / 2) =
      (4 * x * e * E * (β * ν) + x * (A * e)) / (β * ν) := by
    field_simp
    ring
  rw [e1, e2, abs_div, abs_of_pos hβν]
  apply div_le_div_of_nonneg_right _ hβν.le
  have t1 : |c * (x * f')| ≤ x * |f'| := by
    rw [abs_mul, abs_mul, abs_of_nonneg hc0, abs_of_nonneg hx0]
    have := mul_le_mul_of_nonneg_right hc1 (mul_nonneg hx0 (abs_nonneg f'))
    linarith
  have t2 : x * |f'| ≤ e * (E * β * x) := by
    have := mul_le_mul hx1 hf' (abs_nonneg f') zero_le_one
    linarith
  have h0 : 0 ≤ e * (E * β * x) := by positivity
  have t3 : e * (E * β * x) * x ≤ e * (E * β * x) := by
    have := mul_le_mul_of_nonneg_left hx1 h0
    linarith
  have t4 : e * (E * β * x) ≤ 2 * x * e * E * (β * ν) := by
    have h0' : 0 ≤ x * e * E * β := by positivity
    have e3 : e * (E * β * x) = x * e * E * β * 1 := by ring
    have h2 : x * e * E * β * 1 ≤ x * e * E * β * (2 * ν) :=
      mul_le_mul_of_nonneg_left (by linarith) h0'
    have e4 : x * e * E * β * (2 * ν) = 2 * x * e * E * (β * ν) := by ring
    linarith
  have tri := abs_sub (d - β * ν - (f - β * ν)) (c * (x * f'))
  have tri2 := abs_sub (d - β * ν) (f - β * ν)
  linarith

/-- The cold coefficient: `De^{a/(2ν)} ≤ (2K_μ + 864·10⁹C₈)a¹⁰`. -/
lemma gfuel_D_bound {E μ e a C₈ Q s Kμ : ℝ} (hE : 0 ≤ E) (hμ : 0 ≤ μ) (he : 0 ≤ e)
    (ha : 1 ≤ a) (hC : 0 ≤ C₈) (hQ : 0 ≤ Q) (hs : 0 < s)
    (h1 : E * e ≤ Kμ * a ^ 6) (h2 : μ * e ≤ 10 ^ 5 * a ^ 6 * 14400)
    (h3 : Q / s ≤ 1200 * a ^ 3) :
    (2 * E + C₈ * a * μ * Q / s / 2) * e ≤ (2 * Kμ + 864 * 10 ^ 9 * C₈) * a ^ 10 := by
  have ha0 : 0 ≤ a := by linarith
  have hq0 : 0 ≤ Q / s := div_nonneg hQ hs.le
  have e1 : (2 * E + C₈ * a * μ * Q / s / 2) * e =
      2 * (E * e) + C₈ * a / 2 * (Q / s) * (μ * e) := by ring
  rw [e1]
  have k1 : C₈ * a / 2 * (Q / s) * (μ * e) ≤
      C₈ * a / 2 * (1200 * a ^ 3) * (10 ^ 5 * a ^ 6 * 14400) :=
    mul_le_mul (mul_le_mul_of_nonneg_left h3 (by positivity)) h2 (by positivity) (by positivity)
  have k2 : C₈ * a / 2 * (1200 * a ^ 3) * (10 ^ 5 * a ^ 6 * 14400) =
      864 * 10 ^ 9 * C₈ * a ^ 10 := by ring
  have h6 : a ^ 6 ≤ a ^ 10 := pow_le_pow_right₀ ha (by norm_num)
  have hKμ : 0 ≤ Kμ := by
    by_contra h
    push_neg at h
    have h7 : Kμ * a ^ 6 < 0 := mul_neg_of_neg_of_pos h (by positivity)
    have h8 : 0 ≤ E * e := mul_nonneg hE he
    linarith
  have k3 : Kμ * a ^ 6 ≤ Kμ * a ^ 10 := mul_le_mul_of_nonneg_left h6 hKμ
  have k4 : (2 * Kμ + 864 * 10 ^ 9 * C₈) * a ^ 10 =
      2 * (Kμ * a ^ 10) + 864 * 10 ^ 9 * C₈ * a ^ 10 := by ring
  linarith

/-- `Q/(βν) ≤ 1200a³` from `Q ≤ 120a²P` and `P ≤ (a + 4)β`. -/
lemma gfuel_Q_bound {Q P a β ν : ℝ} (ha : 1 ≤ a) (hβ : 0 < β) (hν : 1 / 2 ≤ ν)
    (hQP : Q ≤ 120 * a ^ 2 * P) (hPβ : P ≤ (a + 4) * β) : Q / (β * ν) ≤ 1200 * a ^ 3 := by
  have hν0 : 0 < ν := by linarith
  have ha0 : 0 ≤ a := by linarith
  rw [div_le_iff₀ (mul_pos hβ hν0)]
  have h1 : 120 * a ^ 2 * P ≤ 120 * a ^ 2 * ((a + 4) * β) :=
    mul_le_mul_of_nonneg_left hPβ (by positivity)
  have h2 : 120 * a ^ 2 * ((a + 4) * β) ≤ 120 * a ^ 2 * (5 * a * β) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith [mul_nonneg hβ.le (sub_nonneg.mpr ha)]
  have h3 : 120 * a ^ 2 * (5 * a * β) ≤ 1200 * a ^ 3 * (β * ν) := by
    have : 0 ≤ a ^ 3 * β := by positivity
    nlinarith [mul_nonneg this (by linarith : (0 : ℝ) ≤ 2 * ν - 1)]
  linarith

/-- The pointwise Gfuel integrand beyond the cold interval. -/
lemma gfuel_outer_abs {x β ν a P d f f' c : ℝ} (hx : 0 ≤ x) (hβ : 0 < β) (hν : 1 / 2 ≤ ν)
    (ha : 1 ≤ a) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hd : |d - f| ≤ 10 ^ 6 * a * (1 + x) ^ 2 * (β * ν))
    (hxf : |x * f'| ≤ 30 * P * (1 + x)) (hPβ : P ≤ (a + 4) * β) :
    |(d - f) / (β * ν) - c * (x * f') / (β * ν)| ≤ 2 * 10 ^ 6 * a * (1 + x) ^ 2 := by
  have hν0 : 0 < ν := by linarith
  have hβν : 0 < β * ν := mul_pos hβ hν0
  have ha0 : 0 ≤ a := by linarith
  have e1 : (d - f) / (β * ν) - c * (x * f') / (β * ν) = ((d - f) - c * (x * f')) / (β * ν) := by
    ring
  rw [e1, abs_div, abs_of_pos hβν, div_le_iff₀ hβν]
  have t1 : |c * (x * f')| ≤ 30 * P * (1 + x) := by
    rw [abs_mul, abs_of_nonneg hc0]
    have := mul_le_mul_of_nonneg_right hc1 (abs_nonneg (x * f'))
    linarith
  have t2 : 30 * P * (1 + x) ≤ 10 ^ 6 * a * (1 + x) ^ 2 * (β * ν) := by
    have hP' : 30 * P ≤ 150 * a * β := by
      nlinarith [mul_nonneg hβ.le (sub_nonneg.mpr ha)]
    have h2 : 150 * a * β ≤ 300 * a * (β * ν) := by
      nlinarith [mul_nonneg (mul_nonneg ha0 hβ.le) (by linarith : (0 : ℝ) ≤ 2 * ν - 1)]
    have h3 : (1 + x) ≤ (1 + x) ^ 2 := by nlinarith
    have h4 : 0 ≤ a * (β * ν) := by positivity
    have h5 : 30 * P * (1 + x) ≤ 300 * a * (β * ν) * (1 + x) := by
      have := mul_le_mul_of_nonneg_right (hP'.trans h2) (by linarith : (0 : ℝ) ≤ 1 + x)
      linarith
    have h6 : 300 * a * (β * ν) * (1 + x) ≤ 10 ^ 6 * a * (1 + x) ^ 2 * (β * ν) := by
      have h7 := mul_le_mul_of_nonneg_left h3 h4
      have h8 : 0 ≤ a * (β * ν) * (1 + x) ^ 2 := by positivity
      linarith
    linarith
  have tri := abs_sub (d - f) (c * (x * f'))
  linarith

/-- The pointwise parameter derivative up to the hot cut (`param_fuel_sharp`). -/
lemma gfuel_mid_abs {x β ν a d f κ : ℝ} (hx : 0 ≤ x) (hβν : 0 < β * ν) (ha : 1 ≤ a)
    (hf0 : 0 < f) (hf : f ≤ β * ν * (1 + x)) (hκ : κ ≤ 54 * a)
    (hd : |d| ≤ 10000 * κ * f) : |d - f| ≤ 10 ^ 6 * a * (1 + x) ^ 2 * (β * ν) := by
  have ha0 : 0 ≤ a := by linarith
  have h1 : |d| ≤ 540000 * a * f := by
    have := mul_le_mul_of_nonneg_right hκ hf0.le
    linarith
  have h2 : |d - f| ≤ (540000 * a + 1) * f := by
    have := abs_sub d f
    rw [abs_of_pos hf0] at this
    linarith
  have h3 : (540000 * a + 1) * f ≤ (540000 * a + 1) * (β * ν * (1 + x)) :=
    mul_le_mul_of_nonneg_left hf (by positivity)
  have h4 : (540000 * a + 1) * (β * ν * (1 + x)) ≤ 10 ^ 6 * a * (1 + x) ^ 2 * (β * ν) := by
    have hx1 : 1 + x ≤ (1 + x) ^ 2 := by nlinarith
    have hb : 0 ≤ β * ν * (1 + x) := by positivity
    have h5 : (540000 * a + 1) * (β * ν * (1 + x)) ≤ 10 ^ 6 * a * (β * ν * (1 + x)) :=
      mul_le_mul_of_nonneg_right (by linarith) hb
    have h6 : β * ν * (1 + x) ≤ β * ν * (1 + x) ^ 2 := mul_le_mul_of_nonneg_left hx1 hβν.le
    have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℝ) ≤ 10 ^ 6 * a)
    have e : 10 ^ 6 * a * (β * ν * (1 + x) ^ 2) = 10 ^ 6 * a * (1 + x) ^ 2 * (β * ν) := by ring
    linarith
  linarith

/-- The pointwise parameter derivative beyond the hot cut (`hot_fdot_family`). -/
lemma gfuel_hot_abs {x β ν a d f : ℝ} (hβν : 1 ≤ β * ν) (ha : 1 ≤ a)
    (hd : |f - d| ≤ 200000 * (1 + x) ^ 2) : |d - f| ≤ 10 ^ 6 * a * (1 + x) ^ 2 * (β * ν) := by
  rw [abs_sub_comm]
  have h0 : 0 ≤ (1 + x) ^ 2 := sq_nonneg _
  have h1 : 1 ≤ a * (β * ν) := by nlinarith
  have h2 : (1 + x) ^ 2 ≤ a * (β * ν) * (1 + x) ^ 2 := le_mul_of_one_le_left h0 h1
  have e : 10 ^ 6 * a * (1 + x) ^ 2 * (β * ν) = 10 ^ 6 * (a * (β * ν) * (1 + x) ^ 2) := by ring
  rw [e]
  linarith

set_option maxHeartbeats 80000000 in
/-- **Equation `ampoverlapv4:Gfuel` for the constructed family**: for every `c ∈ [0, 1]`,
`∫_0^∞ ((β∂_βf - f)/(βν) - c·xf'/(βν))²e^{-ax²/2} ≤ K a²³/P_*`. -/
theorem gfuel_family (hF : ColdFamily K K') :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ β₁ > 0, ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ c ∈ Icc (0 : ℝ) 1,
      IntegrableOn (fun x => ((β * deriv (fun b => asmF K K' b ν (mZero K K' b ν) x) β -
          asmF K K' β ν (mZero K K' β ν) x) / (β * ν) -
          c * (x * asmF' K K' β ν (mZero K K' β ν) x) / (β * ν)) ^ 2 *
        gw (mZero K K' β ν).2.2.2.1 x) (Ioi 0) ∧
      ∫ x in Ioi 0, ((β * deriv (fun b => asmF K K' b ν (mZero K K' b ν) x) β -
          asmF K K' β ν (mZero K K' β ν) x) / (β * ν) -
          c * (x * asmF' K K' β ν (mZero K K' β ν) x) / (β * ν)) ^ 2 *
        gw (mZero K K' β ν).2.2.2.1 x ≤
        C * (mZero K K' β ν).2.2.2.1 ^ 23 / Pstar (mZero K K' β ν).2.2.2.1 := by
  have hMi := integrableOn_poly4_gw
  set M4 := ∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x with hM4
  have hM40 : 0 ≤ M4 := setIntegral_nonneg measurableSet_Ioi fun x hx =>
    mul_nonneg (pow_nonneg (by linarith [mem_Ioi.mp hx]) 4) (gw_pos 1 x).le
  obtain ⟨C₂, hC₂, β₂, hH⟩ := profile_hyp_H hF (M := 10) (by norm_num)
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hA⟩ := asm_facts hF
  obtain ⟨βp, hβp, hP⟩ := fam_point hF
  obtain ⟨C₁, -, βa, hFa⟩ := Fa_family hF
  obtain ⟨βe, hβe, henv⟩ := core_envelope_family hF
  obtain ⟨C₈, hC₈, β₈, h8⟩ := profile_H8_Dfdot hF (M := 10) (by norm_num)
  obtain ⟨βv, -, hval⟩ := fuel_value_param hF
  obtain ⟨βs, hsharp⟩ := param_fuel_sharp hF
  obtain ⟨βh, hhot⟩ := hot_fdot_family hF (B := 2) (by norm_num)
  obtain ⟨βhp, hhotp⟩ := hot_profile_family hF (B := 2) (by norm_num)
  set Kμ := 10 ^ 5 * 14400 + 14400 * C₂ with hKμ
  set Bk := 2 * Kμ + 864 * 10 ^ 9 * C₈ with hBk
  set Ktot := 4 * 57600 * Bk ^ 2 + 4 * 10 ^ 12 * 9 * 57600 * M4 with hKtot
  have hKtot0 : 0 ≤ Ktot := by positivity
  refine ⟨Ktot, hKtot0, max (max (max (max β₂ βZ) (max βA βp)) (max βa (βe + 1)))
    (max (max β₈ βv) (max βs (max βh βhp))),
    lt_of_lt_of_le (by linarith : (0 : ℝ) < βe + 1) (le_trans (le_trans (le_max_right _ _)
      (le_max_right _ _)) (le_max_left _ _)), fun β hβ ν hν c hc => ?_⟩
  have hm0 := le_max_left (max (max (max β₂ βZ) (max βA βp)) (max βa (βe + 1)))
    (max (max β₈ βv) (max βs (max βh βhp)))
  have hm3 := le_max_right (max (max (max β₂ βZ) (max βA βp)) (max βa (βe + 1)))
    (max (max β₈ βv) (max βs (max βh βhp)))
  have hb8 : β₈ ≤ β := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm3) hβ
  have hbv : βv ≤ β := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm3) hβ
  have hbs : βs ≤ β := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm3) hβ
  have hbh : βh ≤ β := le_trans (le_trans (le_trans (le_trans (le_max_left _ _)
    (le_max_right _ _)) (le_max_right _ _)) hm3) hβ
  have hbhp : βhp ≤ β := le_trans (le_trans (le_trans (le_trans (le_max_right _ _)
    (le_max_right _ _)) (le_max_right _ _)) hm3) hβ
  replace hβ : max (max (max β₂ βZ) (max βA βp)) (max βa (βe + 1)) ≤ β := hm0.trans hβ
  have hm1 := le_max_left (max (max β₂ βZ) (max βA βp)) (max βa (βe + 1))
  have hm2 := le_max_right (max (max β₂ βZ) (max βA βp)) (max βa (βe + 1))
  have hb2 : β₂ ≤ β := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm1) hβ
  have hbZ : βZ ≤ β := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm1) hβ
  have hbA : βA ≤ β := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm1) hβ
  have hbp : βp ≤ β := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm1) hβ
  have hba : βa ≤ β := le_trans (le_trans (le_max_left _ _) hm2) hβ
  have hbe1 : βe + 1 ≤ β := le_trans (le_trans (le_max_right _ _) hm2) hβ
  have hbe : βe ≤ β := by linarith
  obtain ⟨hy, hy0⟩ := hZ β hbZ ν hν
  have F := hA β hbA ν hν _ hy hy0
  obtain ⟨ξm, hξm, hmax, ⟨h1a, h1b, h1c, h1d, h1e, h1f, h1g, h1h, h1i⟩, -, -, hH4⟩ :=
    hH β hb2 ν hν _ hy hy0
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hrf⟩ := hP β hbp ν hν
  obtain ⟨hpt, -, -⟩ := hFa β hba ν hν
  obtain ⟨hfc, henvx⟩ := henv β hbe ν hν
  obtain ⟨ξ₈, hξ₈, hm₈, -, h8b⟩ := h8 β hb8 ν hν
  have hval' := hval β hbv ν hν
  have hsharp' := hsharp β hbs ν hν
  have hhot' := hhot β hbh ν hν
  obtain ⟨hμa, -⟩ := hhotp β hbhp ν hν
  have hrf' : ∀ x, 0 ≤ x → gw ((mZero K K' β ν).2.2.2.1 / ν) x *
      asmF' K K' β ν (mZero K K' β ν) x =
      ∫ t in (0 : ℝ)..x, gw ((mZero K K' β ν).2.2.2.1 / ν) t *
        (1 / ν * exp (asmW K K' β ν (mZero K K' β ν) t) * asmF K K' β ν (mZero K K' β ν) t -
          mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 *
            asmF K K' β ν (mZero K K' β ν) t / ν) := hrf
  set y := mZero K K' β ν with hydef
  set a := y.2.2.2.1 with hadef
  set P := Pstar a with hPdef
  set Q := asmP K K' β ν y ξm with hQdef
  set μ := mMu K ν a y.2.2.1 with hμdef
  set xc := 1 + (-(10 * log Q) - innerC0) / Q with hxcdef
  -- scales
  have hβ0 : 0 < β := F.hβ
  have ha5 : (50000 : ℝ) ≤ a := F.ha
  have ha0 : 0 ≤ a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hν0 : 0 < ν := by linarith [hν.1]
  obtain ⟨hPs1, hPs2⟩ := Pstar_scale ha1
  have hP0 : 0 < P := F.Pb_pos
  have hP1 : 1 ≤ P := by linarith [F.hPb]
  have hQ0 : 0 < Q := lt_of_lt_of_le (exp_pos _) h1a
  have hZ6 : 6 * 10 ^ 6 ≤ cutZ β := F.Z_ge
  have haZ : a ≤ cutZ β / 2 := F.a_le_half_Z
  have hC0 := innerC0_bounds
  have hbig : 2 * 10 ^ 28 * cutZ β ^ 7 ≤ β := F.hbig
  have hZ1 : 1 ≤ cutZ β := by linarith
  have hZ7 : 0 ≤ cutZ β ^ 7 := by positivity
  have hZ67 : cutZ β ^ 6 ≤ cutZ β ^ 7 := pow_le_pow_right₀ hZ1 (by norm_num)
  have hQβ : β / 2 ≤ Q := by
    have : β * (1 / 2) ≤ β * ν := mul_le_mul_of_nonneg_left hν.1 hβ0.le
    linarith
  have ha6 : a ^ 6 ≤ cutZ β ^ 6 := pow_le_pow_left₀ ha0 (by linarith) 6
  have ha6Q : a ^ 6 ≤ Q := by linarith
  have ha4 : a ≤ a ^ 4 := by
    calc a = a ^ 1 := (pow_one a).symm
      _ ≤ a ^ 4 := pow_le_pow_right₀ ha1 (by norm_num)
  have ha2Q : 11 * a ^ 2 ≤ Q := by
    have e : a ^ 6 = a ^ 4 * a ^ 2 := by ring
    have : 11 * a ^ 2 ≤ a ^ 4 * a ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg a)
    linarith
  have hQ1 : 1 ≤ Q := by nlinarith
  have hlogQ : log Q ≤ a := by
    have := Real.log_le_log hQ0 h1b
    rwa [Real.log_exp] at this
  have hlogQ3 : a / 3 ≤ log Q := by
    have := Real.log_le_log (exp_pos _) h1a
    rwa [Real.log_exp] at this
  -- the end `x_c` of the cold interval
  have h1xc : 1 - xc = (10 * log Q + innerC0) / Q := by rw [hxcdef]; ring
  have haxc : a * (1 - xc) ≤ 1 := by
    rw [h1xc, ← mul_div_assoc, div_le_one hQ0]
    have e1 : a * (10 * log Q + innerC0) ≤ a * (10 * a + 1) := by
      apply mul_le_mul_of_nonneg_left _ ha0; linarith [hC0.2]
    nlinarith
  have hxc1 : xc ≤ 1 := by
    have : 0 ≤ (10 * log Q + innerC0) / Q := div_nonneg (by linarith [hC0.1]) hQ0.le
    linarith
  have hxc0 : 1 / 2 ≤ xc := by nlinarith
  have hmxc : gw a xc ≤ 3 * exp (-(a / 2)) := gw_near_one ha0 haxc
  -- the scales `e^{-a/2} ≤ 57600a³/P`, `P ≤ (a + 4)β`
  have hea : exp (a / 2) ≤ 120 * Q := by
    have e : Q * exp (-(a / 2)) * exp (a / 2) = Q := by
      rw [mul_assoc, ← Real.exp_add]; simp
    have := mul_le_mul_of_nonneg_right h1e (exp_pos (a / 2)).le
    rw [e] at this; linarith
  have hsa : √a ≤ a := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hPQ : P ≤ 480 * a * Q := by
    calc P ≤ 4 * √a * exp (a / 2) := hPs2
      _ ≤ 4 * a * (120 * Q) := by
          apply mul_le_mul (by linarith) hea (exp_pos _).le (by positivity)
      _ = 480 * a * Q := by ring
  have hean : exp (-(a / 2)) ≤ 57600 * a ^ 3 / P := by
    have h1 : exp (-(a / 2)) ≤ 120 * a ^ 2 / Q := by
      rw [le_div_iff₀ hQ0]; linarith
    have h2 : 120 * a ^ 2 / Q ≤ 57600 * a ^ 3 / P := by
      rw [div_le_div_iff₀ hQ0 hP0]
      have := mul_le_mul_of_nonneg_left hPQ (by positivity : (0 : ℝ) ≤ 120 * a ^ 2)
      nlinarith
    linarith
  have hPβ : P ≤ (a + 4) * β := by
    have := F.hPβ
    have h := (abs_le.mp this).2
    linarith
  -- the cold source
  set E₀ := C₂ * Q ^ 2 * exp (-(10 * log Q)) with hE₀
  have hE00 : 0 ≤ E₀ := by positivity
  have hμ0 : 0 ≤ μ := le_trans (div_nonneg (Real.rpow_pos_of_pos hQ0 _).le (by norm_num)) h1c
  have hμe := mu_exp_le hQ0 hν h1e h1d
  have hE0e : E₀ * exp (a / (2 * ν)) ≤ 14400 * C₂ := by
    have h1 : exp (a / (2 * ν)) ≤ exp a := by
      apply exp_le_exp.mpr
      rw [div_le_iff₀ (by linarith)]; nlinarith [hν.1]
    have h2 : exp a ≤ 14400 * Q ^ 2 := by
      have e : exp a = exp (a / 2) ^ 2 := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
      rw [e]
      have := pow_le_pow_left₀ (exp_pos _).le hea 2
      nlinarith
    have h3 : Q ^ 4 * exp (-(10 * log Q)) ≤ 1 := by
      have e4 : Q ^ 4 = exp (4 * log Q) := by
        rw [show (4 : ℝ) * log Q = log (Q ^ 4) by rw [Real.log_pow]; norm_num,
          Real.exp_log (by positivity)]
      rw [e4, ← Real.exp_add, Real.exp_le_one_iff]
      have : 0 ≤ log Q := by linarith
      linarith
    calc E₀ * exp (a / (2 * ν)) ≤ E₀ * (14400 * Q ^ 2) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) hE00
      _ = 14400 * C₂ * (Q ^ 4 * exp (-(10 * log Q))) := by rw [hE₀]; ring
      _ ≤ 14400 * C₂ * 1 := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 14400 * C₂ := mul_one _
  have ha6 : 1 ≤ a ^ 6 := one_le_pow₀ ha1
  have hDB : (E₀ + μ) * exp (a / (2 * ν)) ≤ Kμ * a ^ 6 := by
    have h1 : (E₀ + μ) * exp (a / (2 * ν)) = E₀ * exp (a / (2 * ν)) + μ * exp (a / (2 * ν)) := by
      ring
    have h2 : 14400 * C₂ ≤ 14400 * C₂ * a ^ 6 := le_mul_of_one_le_right (by positivity) ha6
    rw [h1, hKμ]; nlinarith
  have hsrc : ∀ t ∈ Icc 0 xc, |1 / ν * exp (asmW K K' β ν y t) * asmF K K' β ν y t -
      μ * asmF K K' β ν y t / ν| ≤ (E₀ + μ) * β := by
    intro t ht
    obtain ⟨hft0, hft⟩ := h1i t ht
    rw [h1g] at hft
    have hE := hH4 t ht
    have hEp := exp_pos (asmW K K' β ν y t)
    have hfν : asmF K K' β ν y t / ν ≤ β := by rw [div_le_iff₀ hν0]; linarith
    have hfν0 : 0 ≤ asmF K K' β ν y t / ν := by positivity
    have e : 1 / ν * exp (asmW K K' β ν y t) * asmF K K' β ν y t - μ * asmF K K' β ν y t / ν =
        (exp (asmW K K' β ν y t) - μ) * (asmF K K' β ν y t / ν) := by ring
    rw [e, abs_mul, abs_of_nonneg hfν0]
    have h1 : |exp (asmW K K' β ν y t) - μ| ≤ E₀ + μ := by
      rw [abs_le]; constructor <;> linarith
    exact mul_le_mul h1 hfν (by positivity) (by positivity)
  have hb : 0 < a / ν := by positivity
  -- `|f'(t)| ≤ e^{at²/(2ν)}(E₀ + μ)βt` on the cold interval
  have hf'b : ∀ t ∈ Icc 0 xc, |asmF' K K' β ν y t| ≤
      exp (a / ν * t ^ 2 / 2) * ((E₀ + μ) * β * t) := by
    intro t ht
    have hrep := hrf' t ht.1
    have hf' : asmF' K K' β ν y t = exp (a / ν * t ^ 2 / 2) *
        ∫ s in (0 : ℝ)..t, gw (a / ν) s * (1 / ν * exp (asmW K K' β ν y s) * asmF K K' β ν y s -
          μ * asmF K K' β ν y s / ν) := by
      rw [← hrep, ← mul_assoc, mul_comm (exp _) (gw _ _), gw_mul_exp, one_mul]
    have hI : |∫ s in (0 : ℝ)..t, gw (a / ν) s * (1 / ν * exp (asmW K K' β ν y s) *
        asmF K K' β ν y s - μ * asmF K K' β ν y s / ν)| ≤ (E₀ + μ) * β * t := by
      have h1 : ∀ s ∈ uIoc 0 t, ‖gw (a / ν) s * (1 / ν * exp (asmW K K' β ν y s) *
          asmF K K' β ν y s - μ * asmF K K' β ν y s / ν)‖ ≤ (E₀ + μ) * β := by
        intro s hs
        rw [uIoc_of_le ht.1] at hs
        have hsI : s ∈ Icc 0 xc := ⟨hs.1.le, hs.2.trans ht.2⟩
        have hg0 := gw_pos (a / ν) s
        have hg1 : gw (a / ν) s ≤ 1 := by
          unfold gw; rw [Real.exp_le_one_iff]
          have : 0 ≤ a / ν * s ^ 2 := by positivity
          linarith
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hg0]
        calc _ ≤ 1 * ((E₀ + μ) * β) := mul_le_mul hg1 (hsrc s hsI) (abs_nonneg _) zero_le_one
          _ = (E₀ + μ) * β := one_mul _
      have h2 := intervalIntegral.norm_integral_le_of_norm_le_const h1
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at h2
      exact h2
    rw [hf', abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_left hI (exp_pos _).le
  -- `|f(x) - βν| ≤ e^{ax²/(2ν)}(E₀ + μ)βx²` on the cold interval
  have hfb : ∀ x ∈ Icc 0 xc, |asmF K K' β ν y x - β * ν| ≤
      exp (a / ν * x ^ 2 / 2) * ((E₀ + μ) * β * x) * x := by
    intro x hx
    have hd : ∀ t ∈ uIcc 0 x, HasDerivAt (asmF K K' β ν y) (asmF' K K' β ν y t) t := by
      intro t ht; rw [uIcc_of_le hx.1] at ht; exact (F.ode t ht.1).1
    have hc : ContinuousOn (asmF' K K' β ν y) (uIcc 0 x) := by
      rw [uIcc_of_le hx.1]; exact fun t ht => (F.ode t ht.1).2.1.continuousAt.continuousWithinAt
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
    have hbound : ∀ t ∈ uIoc 0 x, ‖asmF' K K' β ν y t‖ ≤
        exp (a / ν * x ^ 2 / 2) * ((E₀ + μ) * β * x) := by
      intro t ht; rw [uIoc_of_le hx.1] at ht
      rw [Real.norm_eq_abs]
      refine (hf'b t ⟨ht.1.le, ht.2.trans hx.2⟩).trans ?_
      have h1 : exp (a / ν * t ^ 2 / 2) ≤ exp (a / ν * x ^ 2 / 2) := by
        apply exp_le_exp.mpr
        have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2 2) hb.le
        linarith
      exact mul_le_mul h1 (mul_le_mul_of_nonneg_left ht.2 (by positivity))
        (by have := ht.1.le; positivity) (exp_pos _).le
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [hFTC, Real.norm_eq_abs, sub_zero, abs_of_nonneg hx.1, h1g] at h2
    exact h2
  have hβν : 0 < β * ν := by positivity
  have hgt : ∀ x ∈ Ioi xc, gw a x ≤ 9 * (57600 * a ^ 3 / P) * gw 1 x := by
    intro x hx
    have h1 := gw_edge_tail_le ha1 (by linarith) hxc1 (le_of_lt hx)
    have h2 : gw a xc ≤ 3 * (57600 * a ^ 3 / P) := hmxc.trans (by linarith)
    have h3 := mul_le_mul_of_nonneg_right h2 (gw_pos 1 x).le
    linarith
  -- the cold parameter derivative
  have eQ8 : asmP K K' β ν y ξ₈ = Q := asmP_congr hξ₈ hξm hm₈ hmax
  rw [eQ8] at h8b
  have hcoldD : ∀ x ∈ Icc 0 xc, |β * deriv (fun b => asmF K K' b ν (mZero K K' b ν) x) β -
      β * ν| ≤ x * (C₈ * a * μ * Q * exp (a / ν * x ^ 2 / 2)) := by
    intro x hx
    have hv := hval' x hx.1
    rw [hv.deriv]
    have hb' : ∀ s ∈ uIoc 0 x, ‖β * deriv (fun b => asmF' K K' b ν (mZero K K' b ν) s) β‖ ≤
        C₈ * a * μ * Q * exp (a / ν * x ^ 2 / 2) := by
      intro s hs
      rw [uIoc_of_le hx.1] at hs
      have hsI : s ∈ Icc 0 xc := ⟨hs.1.le, hs.2.trans hx.2⟩
      obtain ⟨fpd, hfpd, -, hfb2, -⟩ := h8b s hsI
      rw [hfpd.deriv, Real.norm_eq_abs]
      exact cold_dot_bound (a := a) (μ := μ) hν0 ha0 hs.1.le hs.2 hC₈ hμ0 hQ0.le hfb2
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const hb'
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hx.1] at h2
    have e : β * (ν + ∫ s in (0 : ℝ)..x, deriv (fun b => asmF' K K' b ν (mZero K K' b ν) s) β) -
        β * ν = ∫ s in (0 : ℝ)..x, β * deriv (fun b => asmF' K K' b ν (mZero K K' b ν) s) β := by
      rw [intervalIntegral.integral_const_mul]; ring
    rw [e]
    calc _ ≤ C₈ * a * μ * Q * exp (a / ν * x ^ 2 / 2) * x := h2
      _ = x * (C₈ * a * μ * Q * exp (a / ν * x ^ 2 / 2)) := by ring
  -- the scales of the cold source
  have hPs1' : exp (a / 2) ≤ P := by
    have h := hPs1
    rw [one_mul] at h
    exact h
  have hQP : Q ≤ 120 * a ^ 2 * P := by
    have e : Q * exp (-(a / 2)) * exp (a / 2) = Q := by
      rw [mul_assoc, ← Real.exp_add]; simp
    have h1 := mul_le_mul_of_nonneg_right h1f (exp_pos (a / 2)).le
    rw [e] at h1
    have h2 : 120 * a ^ 2 * exp (a / 2) ≤ 120 * a ^ 2 * P :=
      mul_le_mul_of_nonneg_left hPs1' (by positivity)
    linarith
  have hQβ' : Q / (β * ν) ≤ 1200 * a ^ 3 := gfuel_Q_bound ha1 hβ0 hν.1 hQP hPβ
  have hDB' : (2 * (E₀ + μ) + C₈ * a * μ * Q / (β * ν) / 2) * exp (a / (2 * ν)) ≤
      Bk * a ^ 10 :=
    gfuel_D_bound (add_nonneg hE00 hμ0) hμ0 (exp_pos _).le ha1 hC₈ hQ0.le hβν hDB hμe hQβ'
  have hD0 : 0 ≤ 2 * (E₀ + μ) + C₈ * a * μ * Q / (β * ν) / 2 := by positivity
  -- the integrand
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, ∀ x, G x =
      (β * deriv (fun b => asmF K K' b ν (mZero K K' b ν) x) β - asmF K K' β ν y x) / (β * ν) -
        c * (x * asmF' K K' β ν y x) / (β * ν) := ⟨_, fun x => rfl⟩
  have hc0 : 0 ≤ c := hc.1
  have hc1 : c ≤ 1 := hc.2
  set Bc := 4 * (Bk * a ^ 10) ^ 2 * (57600 * a ^ 3 / P) with hBc
  set T := 4 * 10 ^ 12 * 9 * 57600 * a ^ 5 / P with hT
  have hBc0 : 0 ≤ Bc := by positivity
  have hT0 : 0 ≤ T := by positivity
  have hcold : ∀ x ∈ Ioc 0 xc, G x ^ 2 * gw a x ≤ Bc := by
    intro x hx
    have hxI : x ∈ Icc 0 xc := ⟨hx.1.le, hx.2⟩
    have hx0 : 0 ≤ x := hx.1.le
    have hx1 : x ≤ 1 := hx.2.trans hxc1
    have hu : |G x| ≤ 2 * x * exp (a / ν * x ^ 2 / 2) *
        (2 * (E₀ + μ) + C₈ * a * μ * Q / (β * ν) / 2) := by
      rw [hG]
      exact gfuel_cold_abs hx0 hx1 (exp_pos _).le hβ0 hν.1 hc0 hc1 (add_nonneg hE00 hμ0)
        (hcoldD x hxI) (hfb x hxI) (hf'b x hxI)
    exact cold_sq_bound ha1 hν hx0 hx1 hD0 hu hDB' hean hP0
  -- beyond the cold interval
  have hZa : cutZ β ≤ 4 * a := cutZ_le_four_a F.hlog F.haβ F.ha
  have hlogP : log P ≤ a := (Pstar_large (by linarith : (400 : ℝ) ≤ a)).2.1
  have hβ2 : (2 : ℝ) ≤ β := by
    have h := Real.add_one_le_exp (log β)
    rw [Real.exp_log hβ0] at h
    linarith [F.hlog]
  have hβν1 : 1 ≤ β * ν := by
    have := mul_le_mul hβ2 hν.1 (by norm_num) hβ0.le
    linarith
  have hgtail : ∀ x ∈ Ioi xc, G x ^ 2 * gw a x ≤ T * ((1 + x) ^ 4 * gw 1 x) := by
    intro x hx
    have hx12 : 1 / 2 ≤ x := le_trans hxc0 (le_of_lt hx)
    have hx0 : 0 < x := by linarith
    obtain ⟨-, hU1⟩ := henvx x hx0.le
    have hq : (1 + x) ^ (1 / 4 : ℝ) ≤ 1 + x := by
      have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ 1 + x)
        (by norm_num : (1 / 4 : ℝ) ≤ 1)
      rwa [Real.rpow_one] at this
    have hfpos : 0 < asmF K K' β ν y x := F.fpos x hx0.le
    have hfle : asmF K K' β ν y x ≤ β * ν * (1 + x) := by
      have h := hU1.trans hq
      rw [div_le_iff₀ hβν] at h
      linarith
    have hdot : |β * deriv (fun b => asmF K K' b ν (mZero K K' b ν) x) β -
        asmF K K' β ν y x| ≤ 10 ^ 6 * a * (1 + x) ^ 2 * (β * ν) := by
      by_cases hX : x ≤ aR β y + 20 * 2 * log P / P
      · obtain ⟨fd, hfd, hfdb⟩ := hsharp' x hx0.le
        rw [hfd.deriv]
        have hZh : cutZ (β * exp (1 / 24)) = cutZ β + 1 / 4 := by
          unfold cutZ
          rw [Real.log_mul hβ0.ne' (exp_pos _).ne', Real.log_exp]
          ring
        have hη : innerC0 + P * (x - 1) ≤ cutZ β + 40 * log P := by
          have h1 := mul_le_mul_of_nonneg_left hX hP0.le
          have h2 := div_mul_cancel₀ (20 * 2 * log P) hP0.ne'
          have hR : innerC0 + P * (aR β y - 1) = cutZ β := F.hηR
          linarith
        have hmx : max 0 (innerC0 + P * (x - 1)) ≤ cutZ β + 40 * a :=
          max_le (by linarith) (by linarith)
        have hκ : 1 + cutZ (β * exp (1 / 24)) + max 0 (innerC0 + P * (x - 1)) ≤ 54 * a := by
          rw [hZh]; linarith
        exact gfuel_mid_abs hx0.le hβν ha1 hfpos hfle hκ hfdb
      · obtain ⟨fd, hfd, -, hfdb⟩ := hhot' x (not_le.mp hX).le
        rw [hfd.deriv]
        have hpow : (1 + x) ^ (1 + μ / a) ≤ (1 + x) ^ (2 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le (by linarith)
          linarith
        have hP1' : P ^ (1 - (2 : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hP1 (by norm_num)
        have h1 : |asmF K K' β ν y x - β * fd| ≤ 200000 * 1 * (1 + x) ^ (2 : ℝ) :=
          hfdb.trans (mul_le_mul (mul_le_mul_of_nonneg_left hP1' (by norm_num)) hpow
            (by positivity) (by norm_num))
        rw [Real.rpow_two, mul_one] at h1
        exact gfuel_hot_abs hβν1 ha1 h1
    have hGb : |G x| ≤ 2 * 10 ^ 6 * a * (1 + x) ^ 2 := by
      rw [hG]
      exact gfuel_outer_abs hx0.le hβ0 hν.1 ha1 hc0 hc1 hdot (hpt x hx0.le).1 hPβ
    have hG2 : G x ^ 2 ≤ 4 * 10 ^ 12 * a ^ 2 * (1 + x) ^ 4 := by
      have h1 : G x ^ 2 ≤ (2 * 10 ^ 6 * a * (1 + x) ^ 2) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hGb 2
      have e : (2 * 10 ^ 6 * a * (1 + x) ^ 2) ^ 2 = 4 * 10 ^ 12 * a ^ 2 * (1 + x) ^ 4 := by ring
      linarith
    have hg := hgt x hx
    have e : 4 * 10 ^ 12 * a ^ 2 * (9 * (57600 * a ^ 3 / P)) = T := by rw [hT]; ring
    calc G x ^ 2 * gw a x
        ≤ 4 * 10 ^ 12 * a ^ 2 * (1 + x) ^ 4 * (9 * (57600 * a ^ 3 / P) * gw 1 x) :=
          mul_le_mul hG2 hg (gw_pos a x).le (by positivity)
      _ = (4 * 10 ^ 12 * a ^ 2 * (9 * (57600 * a ^ 3 / P))) * ((1 + x) ^ 4 * gw 1 x) := by ring
      _ = T * ((1 + x) ^ 4 * gw 1 x) := by rw [e]
  -- measurability
  have hcf : ContinuousOn (asmF K K' β ν y) (Ioi 0) := fun x hx =>
    (F.ode x (le_of_lt hx)).1.continuousAt.continuousWithinAt
  have hcf' : ContinuousOn (asmF' K K' β ν y) (Ioi 0) := fun x hx =>
    (F.ode x (le_of_lt hx)).2.1.continuousAt.continuousWithinAt
  have hDm : AEStronglyMeasurable
      (fun t => deriv (fun b => asmF K K' b ν (mZero K K' b ν) t) β) (volume.restrict (Ioi 0)) :=
    aesm_param_deriv (H := fun b t => asmF K K' b ν (mZero K K' b ν) t)
      (H' := fun b' t => deriv (fun b => asmF K K' b ν (mZero K K' b ν) t) b')
      measurableSet_Ioi one_pos
      (fun t ht => (hval' t (le_of_lt ht)).differentiableAt.hasDerivAt)
      (fun b hb => by
        have hb' : βe ≤ b := by
          have h := mem_ball.mp hb
          rw [Real.dist_eq] at h
          linarith [(abs_lt.mp h).1]
        exact ((henv b hb' ν hν).1).mono Ioi_subset_Ici_self)
  have hGm : AEStronglyMeasurable G (volume.restrict (Ioi 0)) := by
    have e : G = fun x => (β * deriv (fun b => asmF K K' b ν (mZero K K' b ν) x) β -
        asmF K K' β ν y x) / (β * ν) - c * (x * asmF' K K' β ν y x) / (β * ν) := funext hG
    rw [e]
    simp only [div_eq_mul_inv]
    exact (((hDm.const_mul β).sub (hcf.aestronglyMeasurable measurableSet_Ioi)).mul_const
      (β * ν)⁻¹).sub (((aestronglyMeasurable_id.mul
        (hcf'.aestronglyMeasurable measurableSet_Ioi)).const_mul c).mul_const (β * ν)⁻¹)
  have hm : AEStronglyMeasurable (fun x => G x ^ 2 * gw a x) (volume.restrict (Ioi 0)) :=
    (hGm.pow 2).mul (continuous_gw a).aestronglyMeasurable
  obtain ⟨hI, hJ⟩ := split_integrable hm (fun x _ => by have := gw_pos a x; positivity)
    (by linarith) hxc1 hBc0 hT0 hcold hgtail
  -- the final arithmetic
  have hfin : Bc + T * M4 ≤ Ktot * a ^ 23 / P := by
    have h5 : a ^ 5 ≤ a ^ 23 := pow_le_pow_right₀ ha1 (by norm_num)
    have e1 : Bc + T * M4 =
        (4 * 57600 * Bk ^ 2 * a ^ 23 + 4 * 10 ^ 12 * 9 * 57600 * M4 * a ^ 5) / P := by
      rw [hBc, hT]; ring
    have e2 : Ktot * a ^ 23 / P =
        (4 * 57600 * Bk ^ 2 * a ^ 23 + 4 * 10 ^ 12 * 9 * 57600 * M4 * a ^ 23) / P := by
      rw [hKtot]; ring
    rw [e1, e2]
    apply (div_le_div_iff_of_pos_right hP0).mpr
    have h2 := mul_le_mul_of_nonneg_left h5
      (by positivity : (0 : ℝ) ≤ 4 * 10 ^ 12 * 9 * 57600 * M4)
    linarith
  have hfun : (fun x => G x ^ 2 * gw a x) = fun x =>
      ((β * deriv (fun b => asmF K K' b ν (mZero K K' b ν) x) β - asmF K K' β ν y x) / (β * ν) -
        c * (x * asmF' K K' β ν y x) / (β * ν)) ^ 2 * gw a x := by
    funext x; rw [hG]
  rw [hfun] at hI hJ
  exact ⟨hI, hJ.trans hfin⟩

end ThermoBlowup
