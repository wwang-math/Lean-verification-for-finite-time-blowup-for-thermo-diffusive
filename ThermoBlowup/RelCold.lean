/-
# Lemma `extcutv4:relative`, III: the interface `ℓ` and the extended cold interval

The middle bounds pass to the cold interface `x = ℓ` (`ζ = -Z`) by continuity (`mid_rel_closed`).

On the extended cold interval `-B log P_b ≤ ζ ≤ -Z` (`0 ≤ x ≤ ℓ`) the fuel and temperature
equations `νf'' = axf' - (μ - e^w)f`, `w'' = axw' - Le^wf + 2a` are integrated against the
factors `e^{a(x² - t²)/(2ν)}` and `e^{a(x² - t²)/2}`.  With the a priori bounds `0 < f ≤ 2β`,
`e^w ≤ 1`, `μ ≤ a/4` of the cold region and `|f'(ℓ)|, |w'(ℓ)| ≤ 2P_b`:

* `|f'(x) - f'(ℓ)| ≤ 5aP_b(ℓ - x)`, `|w'(x) - w'(ℓ)| ≤ 5aP_b(ℓ - x)`,
* `|f(x) - f(ℓ) + f'(ℓ)(ℓ - x)| ≤ 5aP_b(ℓ - x)²`.

With `d = -Z - ζ = P_b(ℓ - x)`, `κ = 2e^{-Z/4}` (`1 - |ϑ'| ≤ κ` on `(-∞, -Z]`) and
`e₁ = 10²⁹εZ` the four relative bounds follow (`cold_rel`):
`|w - w_* + ϑ(ζ)| ≤ e₁ + (e₁ + κ)d + 5ad²/P_b`, `|f/ϑ(ζ) - 1| ≤ 3e₁ + 4κ + 10ad/P_b`,
`|f'/(P_bϑ'(ζ)) - 1| ≤ 2(e₁ + κ + 5ad/P_b)` and `|w'/P_b - |ϑ'(ζ)|| ≤ e₁ + κ + 5ad/P_b`.
-/
import ThermoBlowup.RelMiddle

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ} {β ν : ℝ} {y : V5}

namespace AsmFacts

set_option maxHeartbeats 4000000 in
/-- **The middle bounds on the closed interval** `ℓ ≤ x ≤ R`. -/
theorem mid_rel_closed (F : AsmFacts K K' β ν y) (G : RelFacts K K' β ν y) {ξ : ℝ}
    (h1 : aEll β y ≤ ξ) (h2 : ξ ≤ aR β y) :
    |asmW K K' β ν y ξ - log (ν * Pstar y.2.2.2.1 ^ 2 / 2) +
        innerTheta (innerC0 + Pstar y.2.2.2.1 * (ξ - 1))| ≤
      10 ^ 29 * asmEps K K' β ν * cutZ β ∧
    |asmF K K' β ν y ξ / innerTheta (innerC0 + Pstar y.2.2.2.1 * (ξ - 1)) - 1| ≤
      10 ^ 29 * asmEps K K' β ν * cutZ β ∧
    |asmF' K K' β ν y ξ / (Pstar y.2.2.2.1 * -thw (innerC0 + Pstar y.2.2.2.1 * (ξ - 1))) - 1| ≤
      10 ^ 29 * asmEps K K' β ν * cutZ β ∧
    |asmW' K K' β ν y ξ / Pstar y.2.2.2.1 - thw (innerC0 + Pstar y.2.2.2.1 * (ξ - 1))| ≤
      10 ^ 29 * asmEps K K' β ν * cutZ β := by
  rcases h1.lt_or_eq with h1 | h1
  · exact F.mid_rel G h1 h2
  subst h1
  have hℓR : aEll β y < aR β y := by linarith [F.hℓ1, F.hR1]
  obtain ⟨hf, hf', hw, hw'⟩ := F.ode (aEll β y) (by linarith [F.hℓ0])
  have hPb := F.Pb_pos
  have hζc : Continuous fun ξ : ℝ => innerC0 + Pstar y.2.2.2.1 * (ξ - 1) := by fun_prop
  have hθc : ContinuousAt (fun ξ => innerTheta (innerC0 + Pstar y.2.2.2.1 * (ξ - 1)))
      (aEll β y) := (continuous_innerTheta'.comp hζc).continuousAt
  have hwc : ContinuousAt (fun ξ => thw (innerC0 + Pstar y.2.2.2.1 * (ξ - 1))) (aEll β y) :=
    (continuous_thw'.comp hζc).continuousAt
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact le_of_right_limit (g := fun ξ => |asmW K K' β ν y ξ -
      log (ν * Pstar y.2.2.2.1 ^ 2 / 2) + innerTheta (innerC0 + Pstar y.2.2.2.1 * (ξ - 1))|) hℓR
      (((hw.continuousAt.sub continuousAt_const).add hθc).abs)
      (fun ξ h h' => (F.mid_rel G h h').1)
  · exact le_of_right_limit (g := fun ξ => |asmF K K' β ν y ξ /
      innerTheta (innerC0 + Pstar y.2.2.2.1 * (ξ - 1)) - 1|) hℓR
      (((hf.continuousAt.div hθc (innerTheta_pos _).ne').sub continuousAt_const).abs)
      (fun ξ h h' => (F.mid_rel G h h').2.1)
  · have hne : Pstar y.2.2.2.1 * -thw (innerC0 + Pstar y.2.2.2.1 * (aEll β y - 1)) ≠ 0 := by
      have := thw_pos (innerC0 + Pstar y.2.2.2.1 * (aEll β y - 1)); nlinarith
    exact le_of_right_limit (g := fun ξ => |asmF' K K' β ν y ξ /
      (Pstar y.2.2.2.1 * -thw (innerC0 + Pstar y.2.2.2.1 * (ξ - 1))) - 1|) hℓR
      (((hf'.continuousAt.div (continuousAt_const.mul hwc.neg) hne).sub
        continuousAt_const).abs)
      (fun ξ h h' => (F.mid_rel G h h').2.2.1)
  · exact le_of_right_limit (g := fun ξ => |asmW' K K' β ν y ξ / Pstar y.2.2.2.1 -
      thw (innerC0 + Pstar y.2.2.2.1 * (ξ - 1))|) hℓR
      (((hw'.continuousAt.div_const _).sub hwc).abs)
      (fun ξ h h' => (F.mid_rel G h h').2.2.2)

/-- The a priori temperature bound `e^w ≤ 1` on the cold region `[0, ℓ]`. -/
lemma cold_exp_le_one (F : AsmFacts K K' β ν y) {τ : ℝ} (hτ : τ ∈ Icc 0 (aEll β y)) :
    exp (asmW K K' β ν y τ) ≤ 1 := by
  obtain ⟨-, hw, -, -, hwθ⟩ := F.cold τ hτ
  set q := coldQ ν y.2.2.2.1 (cutZ β * y.2.2.2.2) with hq
  have hq1 : q ≤ 10 ^ 4 / β ^ 6 := F.hq
  have hν0 : 0 < ν := by linarith [F.hν.1]
  have hq0 : 0 ≤ q := by rw [hq]; unfold coldQ; positivity
  have hb := F.hβ
  have hν1 : ν ≤ 1 := F.hν.2
  have hPb := F.Pb_pos
  have hb7 : (10 : ℝ) ^ 7 ≤ β := by
    have h7 : (1 : ℝ) ≤ cutZ β ^ 7 := one_le_pow₀ (by linarith [F.Z_ge])
    linarith [F.hbig]
  have hβq : 800 * β * q ≤ 1 := by
    have h1 : β * q ≤ β * (10 ^ 4 / β ^ 6) := mul_le_mul_of_nonneg_left hq1 hb.le
    have h2 : β * (10 ^ 4 / β ^ 6) ≤ 1 / 800 := by
      rw [show β * (10 ^ 4 / β ^ 6) = 10 ^ 4 / β ^ 5 by field_simp,
        div_le_div_iff₀ (by positivity) (by norm_num)]
      have := pow_le_pow_left₀ (by norm_num) hb7 5
      norm_num at this ⊢; linarith
    linarith
  have heθ : exp (cutZ β * y.2.2.2.2) = ν * Pstar y.2.2.2.1 ^ 2 * q := by
    rw [hq]; unfold coldQ; field_simp
  have he : exp (1 : ℝ) ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have h1 : exp (asmW K K' β ν y τ) ≤ ν * Pstar y.2.2.2.1 ^ 2 * q * exp 1 := by
    rw [← heθ, ← exp_add, hw]; exact exp_le_exp.mpr (by linarith)
  -- `P_b ≤ β²`
  have hPβ2 : Pstar y.2.2.2.1 ≤ β ^ 2 := by
    have hZ7 : cutZ β ≤ cutZ β ^ 7 := by
      calc cutZ β = cutZ β ^ 1 := (pow_one _).symm
        _ ≤ cutZ β ^ 7 := pow_le_pow_right₀ (by linarith [F.Z_ge]) (by norm_num)
    have hbig := F.hbig
    have haZ := F.a_le_half_Z
    have hPβ := (abs_le.mp F.hPβ).2
    have h3 : y.2.2.2.1 + 4 ≤ β := by linarith [F.Z_ge]
    have h4 : β * (y.2.2.2.1 + 4) ≤ β * β := mul_le_mul_of_nonneg_left h3 hb.le
    nlinarith
  have hP4 : Pstar y.2.2.2.1 ^ 2 ≤ β ^ 4 := by
    have := pow_le_pow_left₀ hPb.le hPβ2 2; rw [← pow_mul] at this; exact this
  have h2 : ν * Pstar y.2.2.2.1 ^ 2 * q * exp 1 ≤ 3 * (β ^ 4 * q) := by
    have a1 : ν * Pstar y.2.2.2.1 ^ 2 ≤ 1 * β ^ 4 :=
      mul_le_mul hν1 hP4 (sq_nonneg _) zero_le_one
    have a2 := mul_le_mul a1 he (exp_pos _).le (by positivity)
    have a3 := mul_le_mul_of_nonneg_right a2 hq0
    nlinarith
  have h3 : β ^ 4 * q ≤ 1 / 3 := by
    have a1 : β ^ 4 * q ≤ β ^ 4 * (10 ^ 4 / β ^ 6) := mul_le_mul_of_nonneg_left hq1 (by positivity)
    have a2 : β ^ 4 * (10 ^ 4 / β ^ 6) = 10 ^ 4 / β ^ 2 := by field_simp
    have a3 : 10 ^ 4 / β ^ 2 ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have := pow_le_pow_left₀ (by norm_num) hb7 2
      norm_num at this ⊢; linarith
    linarith
  linarith

/-- The derivative of the integrating factor `e^{c(τ² - s²)}`. -/
lemma hasDerivAt_gaussFactor (c τ s : ℝ) :
    HasDerivAt (fun s => exp (c * (τ ^ 2 - s ^ 2))) (exp (c * (τ ^ 2 - s ^ 2)) * (-(2 * c * s)))
      s :=
  (((hasDerivAt_pow 2 s).const_sub (τ ^ 2)).const_mul c).exp |>.congr_deriv (by push_cast; ring)

/-- `0 ≤ 1 - e^{c(τ² - s²)} ≤ 2c(s - τ)` for `0 ≤ τ ≤ s ≤ 1`, `c ≥ 0`. -/
lemma gaussFactor_bounds {c τ s : ℝ} (hc : 0 ≤ c) (hτ : 0 ≤ τ) (hτs : τ ≤ s) (hs : s ≤ 1) :
    exp (c * (τ ^ 2 - s ^ 2)) ≤ 1 ∧ 1 - exp (c * (τ ^ 2 - s ^ 2)) ≤ 2 * c * (s - τ) := by
  have h1 : c * (τ ^ 2 - s ^ 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc (by nlinarith)
  refine ⟨exp_le_one_iff.mpr h1, ?_⟩
  have h2 := Real.add_one_le_exp (c * (τ ^ 2 - s ^ 2))
  have h3 : -(c * (τ ^ 2 - s ^ 2)) ≤ 2 * c * (s - τ) := by
    have : s ^ 2 - τ ^ 2 ≤ 2 * (s - τ) := by nlinarith
    have := mul_le_mul_of_nonneg_left this hc
    linarith
  linarith

set_option maxHeartbeats 16000000 in
/-- **`extcutv4:relative` on the extended cold interval** `0 ≤ x ≤ ℓ`, with
`d = P_b(ℓ - x) = -Z - ζ`, `e₁ = 10²⁹εZ` and `κ = 2e^{-Z/4}`. -/
theorem cold_rel (F : AsmFacts K K' β ν y) (G : RelFacts K K' β ν y) {ξ : ℝ}
    (hξ0 : 0 ≤ ξ) (hξℓ : ξ ≤ aEll β y) :
    |asmW K K' β ν y ξ - log (ν * Pstar y.2.2.2.1 ^ 2 / 2) +
        innerTheta (innerC0 + Pstar y.2.2.2.1 * (ξ - 1))| ≤
      10 ^ 29 * asmEps K K' β ν * cutZ β +
        (10 ^ 29 * asmEps K K' β ν * cutZ β + 2 * exp (-(cutZ β / 4))) *
          (Pstar y.2.2.2.1 * (aEll β y - ξ)) +
        5 * y.2.2.2.1 * (Pstar y.2.2.2.1 * (aEll β y - ξ)) ^ 2 / Pstar y.2.2.2.1 ∧
    |asmF K K' β ν y ξ / innerTheta (innerC0 + Pstar y.2.2.2.1 * (ξ - 1)) - 1| ≤
      3 * (10 ^ 29 * asmEps K K' β ν * cutZ β) + 4 * (2 * exp (-(cutZ β / 4))) +
        10 * y.2.2.2.1 * (Pstar y.2.2.2.1 * (aEll β y - ξ)) / Pstar y.2.2.2.1 ∧
    |asmF' K K' β ν y ξ / (Pstar y.2.2.2.1 * -thw (innerC0 + Pstar y.2.2.2.1 * (ξ - 1))) - 1| ≤
      2 * (10 ^ 29 * asmEps K K' β ν * cutZ β + 2 * exp (-(cutZ β / 4)) +
        5 * y.2.2.2.1 * (Pstar y.2.2.2.1 * (aEll β y - ξ)) / Pstar y.2.2.2.1) ∧
    |asmW' K K' β ν y ξ / Pstar y.2.2.2.1 - thw (innerC0 + Pstar y.2.2.2.1 * (ξ - 1))| ≤
      10 ^ 29 * asmEps K K' β ν * cutZ β + 2 * exp (-(cutZ β / 4)) +
        5 * y.2.2.2.1 * (Pstar y.2.2.2.1 * (aEll β y - ξ)) / Pstar y.2.2.2.1 := by
  have hPb := F.Pb_pos
  have hb := F.hβ
  have hν0 : 0 < ν := by linarith [F.hν.1]
  have hν1 := F.hν
  have ha := F.ha
  have hβPb := F.beta_le_Pb
  have hℓ0 := F.hℓ0
  have hℓ1 := F.hℓ1
  have hZ := F.Z_ge
  have hPZ := F.hPZ
  have haZ := F.a_le_half_Z
  obtain ⟨hμ0, hμa⟩ := F.hμ
  obtain ⟨M1, M2, M3, M4⟩ := F.mid_rel_closed G le_rfl (by linarith [F.hR1])
  rw [F.hηℓ] at M1 M2 M3 M4
  obtain ⟨hεZ, -⟩ := F.eps_tiny
  have hε0 := F.hε0
  set a := y.2.2.2.1 with hadef
  set Pb := Pstar a with hPbdef
  set ℓ := aEll β y with hℓdef
  set μ := mMu K ν a y.2.2.1 with hμdef
  set Z := cutZ β with hZdef
  set e₁ := 10 ^ 29 * asmEps K K' β ν * Z with he₁
  set κ := 2 * exp (-(Z / 4)) with hκ
  have he₁0 : 0 ≤ e₁ := by rw [he₁]; positivity
  have he₁1 : e₁ ≤ 1 / 10 ^ 10 := by rw [he₁]; nlinarith
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  have hκ1 : κ ≤ 1 / 4 := by
    rw [hκ]
    have h1 : exp (-(Z / 4)) * exp (Z / 4) = 1 := by rw [← exp_add]; simp
    have h2 := Real.add_one_le_exp (Z / 4)
    have h3 : exp (-(Z / 4)) ≤ 1 / 8 := by
      rw [le_div_iff₀ (by norm_num)]; nlinarith [exp_pos (-(Z / 4))]
    linarith
  have hthw : ∀ t ≤ -Z, 1 - κ ≤ thw t ∧ thw t ≤ 1 := by
    intro t ht
    have := cold_thw_near_one (by linarith) ht
    exact ⟨by linarith [this.2], thw_le_one t⟩
  -- a priori bounds on `[0, ℓ]`
  have hfb : ∀ τ ∈ Icc 0 ℓ, 0 < asmF K K' β ν y τ ∧ asmF K K' β ν y τ ≤ 2 * β := by
    intro τ hτ
    obtain ⟨hf, -, hU0, hU2, -⟩ := F.cold τ hτ
    rw [hf]
    refine ⟨by positivity, ?_⟩
    have : β * ν * (cPiece K K' β ν y).1 τ ≤ β * 1 * 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hν1.2 hb.le) hU2 hU0.le (by positivity)
    linarith
  have hEb : ∀ τ ∈ Icc 0 ℓ, exp (asmW K K' β ν y τ) ≤ 1 := fun τ hτ => F.cold_exp_le_one hτ
  -- the slopes at `ℓ`
  have hthwZ := hthw (-Z) le_rfl
  have hthwZ0 : 0 < thw (-Z) := thw_pos _
  have hF'ℓ : |asmF' K K' β ν y ℓ| ≤ 2 * Pb := by
    set r := asmF' K K' β ν y ℓ / (Pb * -thw (-Z)) with hr
    have e : asmF' K K' β ν y ℓ = r * (Pb * -thw (-Z)) := by
      rw [hr]; field_simp
    have hr1 : |r| ≤ 2 := by
      have := abs_sub_abs_le_abs_sub r 1; rw [abs_one] at this; linarith
    rw [e, abs_mul, abs_mul, abs_neg, abs_of_pos hPb, abs_of_pos hthwZ0]
    have := mul_le_mul hr1 (mul_le_mul_of_nonneg_left hthwZ.2 hPb.le) (by positivity)
      (by norm_num)
    linarith
  have hW'ℓ : |asmW' K K' β ν y ℓ| ≤ 2 * Pb := by
    have h1 : |asmW' K K' β ν y ℓ / Pb| ≤ 2 := by
      have := abs_sub_abs_le_abs_sub (asmW' K K' β ν y ℓ / Pb) (thw (-Z))
      rw [abs_of_pos hthwZ0] at this; linarith
    rw [abs_div, abs_of_pos hPb, div_le_iff₀ hPb] at h1
    linarith
  have hℓmem : ℓ ∈ Icc 0 ℓ := ⟨by linarith, le_rfl⟩
  -- (C1) the fuel slope
  have hC1 : ∀ τ ∈ Icc 0 ℓ, |asmF' K K' β ν y τ - asmF' K K' β ν y ℓ| ≤ 5 * a * Pb * (ℓ - τ) := by
    intro τ hτ
    have hΦ : ∀ s ∈ Icc τ ℓ, HasDerivAt (fun s => asmF' K K' β ν y s *
        exp (a / (2 * ν) * (τ ^ 2 - s ^ 2)))
        (-((μ - exp (asmW K K' β ν y s)) * asmF K K' β ν y s / ν) *
          exp (a / (2 * ν) * (τ ^ 2 - s ^ 2))) s := by
      intro s hs
      have hode := (F.ode s (by linarith [hs.1, hτ.1])).2.1
      have hE := hasDerivAt_gaussFactor (a / (2 * ν)) τ s
      refine (hode.mul hE).congr_deriv ?_
      field_simp; try ring
    have hΦb : ∀ s ∈ Icc τ ℓ, |-((μ - exp (asmW K K' β ν y s)) * asmF K K' β ν y s / ν) *
        exp (a / (2 * ν) * (τ ^ 2 - s ^ 2))| ≤ 2 * a * β := by
      intro s hs
      have hsm : s ∈ Icc 0 ℓ := ⟨by linarith [hs.1, hτ.1], hs.2⟩
      obtain ⟨hf0, hf2⟩ := hfb s hsm
      have hE1 := (gaussFactor_bounds (c := a / (2 * ν)) (by positivity) hτ.1 hs.1
        (by linarith [hs.2])).1
      have hX : |μ - exp (asmW K K' β ν y s)| ≤ a / 4 + 1 := by
        have := hEb s hsm
        rw [abs_le]; constructor <;> nlinarith [exp_pos (asmW K K' β ν y s)]
      rw [abs_mul, abs_neg, abs_div, abs_mul, abs_of_pos (exp_pos _), abs_of_pos hν0,
        abs_of_pos hf0]
      have h1 := mul_le_mul (mul_le_mul hX hf2 hf0.le (by positivity)) hE1 (exp_pos _).le
        (by positivity)
      rw [show |μ - exp (asmW K K' β ν y s)| * asmF K K' β ν y s / ν *
          exp (a / (2 * ν) * (τ ^ 2 - s ^ 2)) =
          |μ - exp (asmW K K' β ν y s)| * asmF K K' β ν y s *
            exp (a / (2 * ν) * (τ ^ 2 - s ^ 2)) / ν by ring, div_le_iff₀ hν0]
      have k1 : 0 ≤ (ν - 1 / 2) * (a * β) := mul_nonneg (by linarith [hν1.1]) (by positivity)
      have k2 : 0 ≤ (a - 4) * β := mul_nonneg (by linarith) hb.le
      nlinarith
    have h := abs_sub_le_of_hasDerivAt hτ.2 hΦ hΦb
    simp only [sub_self, mul_zero, exp_zero, mul_one] at h
    obtain ⟨hE1, hE2⟩ := gaussFactor_bounds (c := a / (2 * ν)) (by positivity) hτ.1 hτ.2
      (by linarith)
    have h3 : |asmF' K K' β ν y ℓ| * (1 - exp (a / (2 * ν) * (τ ^ 2 - ℓ ^ 2))) ≤
        2 * Pb * (2 * (a / (2 * ν)) * (ℓ - τ)) :=
      mul_le_mul hF'ℓ hE2 (by linarith) (by positivity)
    have h4 : 2 * (a / (2 * ν)) * (ℓ - τ) ≤ 2 * a * (ℓ - τ) := by
      rw [show 2 * (a / (2 * ν)) * (ℓ - τ) = a * (ℓ - τ) / ν by ring, div_le_iff₀ hν0]
      have : 0 ≤ a * (ℓ - τ) := mul_nonneg (by linarith) (by linarith [hτ.2])
      nlinarith [hν1.1]
    have e : asmF' K K' β ν y τ - asmF' K K' β ν y ℓ =
        -(asmF' K K' β ν y ℓ * exp (a / (2 * ν) * (τ ^ 2 - ℓ ^ 2)) - asmF' K K' β ν y τ) -
          asmF' K K' β ν y ℓ * (1 - exp (a / (2 * ν) * (τ ^ 2 - ℓ ^ 2))) := by ring
    rw [e]
    have h5 := abs_sub (-(asmF' K K' β ν y ℓ * exp (a / (2 * ν) * (τ ^ 2 - ℓ ^ 2)) -
      asmF' K K' β ν y τ)) (asmF' K K' β ν y ℓ * (1 - exp (a / (2 * ν) * (τ ^ 2 - ℓ ^ 2))))
    rw [abs_neg, abs_mul (asmF' K K' β ν y ℓ), abs_of_nonneg (by linarith : (0 : ℝ) ≤
      1 - exp (a / (2 * ν) * (τ ^ 2 - ℓ ^ 2)))] at h5
    have h6 : 2 * a * β * (ℓ - τ) ≤ a * Pb * (ℓ - τ) := by
      have : 0 ≤ a * (ℓ - τ) := mul_nonneg (by linarith) (by linarith [hτ.2])
      nlinarith
    have h7 : 2 * Pb * (2 * a * (ℓ - τ)) = 4 * a * Pb * (ℓ - τ) := by ring
    have h8 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 2 * Pb)
    nlinarith
  -- (C2) the temperature slope
  have hC2 : ∀ τ ∈ Icc 0 ℓ, |asmW' K K' β ν y τ - asmW' K K' β ν y ℓ| ≤ 5 * a * Pb * (ℓ - τ) := by
    intro τ hτ
    have hΦ : ∀ s ∈ Icc τ ℓ, HasDerivAt (fun s => asmW' K K' β ν y s *
        exp (a / 2 * (τ ^ 2 - s ^ 2)))
        ((-(1 / ν * exp (asmW K K' β ν y s) * asmF K K' β ν y s) + 2 * a) *
          exp (a / 2 * (τ ^ 2 - s ^ 2))) s := by
      intro s hs
      have hode := (F.ode s (by linarith [hs.1, hτ.1])).2.2.2
      have hE := hasDerivAt_gaussFactor (a / 2) τ s
      refine (hode.mul hE).congr_deriv ?_
      ring
    have hΦb : ∀ s ∈ Icc τ ℓ, |(-(1 / ν * exp (asmW K K' β ν y s) * asmF K K' β ν y s) + 2 * a) *
        exp (a / 2 * (τ ^ 2 - s ^ 2))| ≤ 3 * Pb := by
      intro s hs
      have hsm : s ∈ Icc 0 ℓ := ⟨by linarith [hs.1, hτ.1], hs.2⟩
      obtain ⟨hf0, hf2⟩ := hfb s hsm
      have hE1 := (gaussFactor_bounds (c := a / 2) (by positivity) hτ.1 hs.1
        (by linarith [hs.2])).1
      have hEw := hEb s hsm
      have h1 : 0 ≤ 1 / ν * exp (asmW K K' β ν y s) * asmF K K' β ν y s := by positivity
      have h2 : 1 / ν * exp (asmW K K' β ν y s) * asmF K K' β ν y s ≤ 2 * 1 * (2 * β) := by
        have : 1 / ν ≤ 2 := by rw [div_le_iff₀ hν0]; linarith [hν1.1]
        exact mul_le_mul (mul_le_mul this hEw (exp_pos _).le (by norm_num)) hf2 hf0.le
          (by norm_num)
      have h3 : |-(1 / ν * exp (asmW K K' β ν y s) * asmF K K' β ν y s) + 2 * a| ≤ 3 * Pb := by
        rw [abs_le]; constructor <;> nlinarith
      rw [abs_mul, abs_of_pos (exp_pos _)]
      calc |-(1 / ν * exp (asmW K K' β ν y s) * asmF K K' β ν y s) + 2 * a| *
          exp (a / 2 * (τ ^ 2 - s ^ 2)) ≤ 3 * Pb * 1 :=
            mul_le_mul h3 hE1 (exp_pos _).le (by positivity)
        _ = 3 * Pb := by ring
    have h := abs_sub_le_of_hasDerivAt hτ.2 hΦ hΦb
    simp only [sub_self, mul_zero, exp_zero, mul_one] at h
    obtain ⟨hE1, hE2⟩ := gaussFactor_bounds (c := a / 2) (by positivity) hτ.1 hτ.2
      (by linarith)
    have h3 : |asmW' K K' β ν y ℓ| * (1 - exp (a / 2 * (τ ^ 2 - ℓ ^ 2))) ≤
        2 * Pb * (2 * (a / 2) * (ℓ - τ)) :=
      mul_le_mul hW'ℓ hE2 (by linarith) (by positivity)
    have e : asmW' K K' β ν y τ - asmW' K K' β ν y ℓ =
        -(asmW' K K' β ν y ℓ * exp (a / 2 * (τ ^ 2 - ℓ ^ 2)) - asmW' K K' β ν y τ) -
          asmW' K K' β ν y ℓ * (1 - exp (a / 2 * (τ ^ 2 - ℓ ^ 2))) := by ring
    rw [e]
    have h5 := abs_sub (-(asmW' K K' β ν y ℓ * exp (a / 2 * (τ ^ 2 - ℓ ^ 2)) -
      asmW' K K' β ν y τ)) (asmW' K K' β ν y ℓ * (1 - exp (a / 2 * (τ ^ 2 - ℓ ^ 2))))
    rw [abs_neg, abs_mul (asmW' K K' β ν y ℓ), abs_of_nonneg (by linarith : (0 : ℝ) ≤
      1 - exp (a / 2 * (τ ^ 2 - ℓ ^ 2)))] at h5
    have h6 : 3 * Pb * (ℓ - τ) ≤ 3 * a * Pb * (ℓ - τ) := by
      have : 0 ≤ Pb * (ℓ - τ) := mul_nonneg hPb.le (by linarith [hτ.2])
      nlinarith
    have h7 : 2 * Pb * (2 * (a / 2) * (ℓ - τ)) = 2 * a * Pb * (ℓ - τ) := by ring
    nlinarith
  -- (C3) the fuel value
  have hC3 : |asmF K K' β ν y ξ - asmF K K' β ν y ℓ + asmF' K K' β ν y ℓ * (ℓ - ξ)| ≤
      5 * a * Pb * (ℓ - ξ) ^ 2 := by
    have hφ : ∀ s ∈ Icc ξ ℓ, HasDerivAt (fun s => asmF K K' β ν y s - asmF' K K' β ν y ℓ * s)
        (asmF' K K' β ν y s - asmF' K K' β ν y ℓ) s := by
      intro s hs
      have hode := (F.ode s (by linarith [hs.1])).1
      exact (hode.sub ((hasDerivAt_id' s).const_mul (asmF' K K' β ν y ℓ))).congr_deriv (by ring)
    have hφb : ∀ s ∈ Icc ξ ℓ, |asmF' K K' β ν y s - asmF' K K' β ν y ℓ| ≤
        5 * a * Pb * (ℓ - ξ) := by
      intro s hs
      have := hC1 s ⟨by linarith [hs.1], hs.2⟩
      have h2 : 5 * a * Pb * (ℓ - s) ≤ 5 * a * Pb * (ℓ - ξ) :=
        mul_le_mul_of_nonneg_left (by linarith [hs.1]) (by positivity)
      linarith
    have h := abs_sub_le_of_hasDerivAt hξℓ hφ hφb
    have e : asmF K K' β ν y ξ - asmF K K' β ν y ℓ + asmF' K K' β ν y ℓ * (ℓ - ξ) =
        -(asmF K K' β ν y ℓ - asmF' K K' β ν y ℓ * ℓ -
          (asmF K K' β ν y ξ - asmF' K K' β ν y ℓ * ξ)) := by ring
    rw [e, abs_neg]
    calc _ ≤ 5 * a * Pb * (ℓ - ξ) * (ℓ - ξ) := h
      _ = 5 * a * Pb * (ℓ - ξ) ^ 2 := by ring
  -- the geometry `ζ(ξ) = -Z - d`
  set d := Pb * (ℓ - ξ) with hd
  have hd0 : 0 ≤ d := mul_nonneg hPb.le (by linarith)
  have hζ : innerC0 + Pb * (ξ - 1) = -Z - d := by
    have := F.hηℓ; rw [hd]; linarith
  rw [hζ]
  have hζZ : -Z - d ≤ -Z := by linarith
  have hthwξ := hthw (-Z - d) hζZ
  have hthwξ0 : 0 < thw (-Z - d) := thw_pos _
  -- (E4) the temperature slope
  have hE4 : |asmW' K K' β ν y ξ / Pb - thw (-Z - d)| ≤ e₁ + κ + 5 * a * d / Pb := by
    have h1 := hC2 ξ ⟨hξ0, hξℓ⟩
    have h2 : |asmW' K K' β ν y ξ / Pb - asmW' K K' β ν y ℓ / Pb| ≤ 5 * a * d / Pb := by
      rw [← sub_div, abs_div, abs_of_pos hPb, hd]
      exact div_le_div_of_nonneg_right (by linarith) hPb.le
    have h3 : |thw (-Z) - thw (-Z - d)| ≤ κ := by
      rw [abs_le]; constructor <;> linarith [hthwZ.1, hthwZ.2, hthwξ.1, hthwξ.2]
    have e : asmW' K K' β ν y ξ / Pb - thw (-Z - d) =
        (asmW' K K' β ν y ξ / Pb - asmW' K K' β ν y ℓ / Pb) +
          (asmW' K K' β ν y ℓ / Pb - thw (-Z)) + (thw (-Z) - thw (-Z - d)) := by ring
    rw [e]
    have := abs_add_le (asmW' K K' β ν y ξ / Pb - asmW' K K' β ν y ℓ / Pb +
      (asmW' K K' β ν y ℓ / Pb - thw (-Z))) (thw (-Z) - thw (-Z - d))
    have := abs_add_le (asmW' K K' β ν y ξ / Pb - asmW' K K' β ν y ℓ / Pb)
      (asmW' K K' β ν y ℓ / Pb - thw (-Z))
    linarith
  -- (E3) the fuel slope
  have hE3 : |asmF' K K' β ν y ξ / (Pb * -thw (-Z - d)) - 1| ≤ 2 * (e₁ + κ + 5 * a * d / Pb) := by
    set rℓ := asmF' K K' β ν y ℓ / (Pb * -thw (-Z)) with hrℓ
    have hN1 : |-asmF' K K' β ν y ℓ / Pb - thw (-Z)| ≤ e₁ := by
      have e : -asmF' K K' β ν y ℓ / Pb - thw (-Z) = thw (-Z) * (rℓ - 1) := by
        rw [hrℓ]; field_simp; try ring
      rw [e, abs_mul, abs_of_pos hthwZ0]
      have := mul_le_mul hthwZ.2 M3 (abs_nonneg _) zero_le_one
      linarith
    have h1 := hC1 ξ ⟨hξ0, hξℓ⟩
    have h2 : |(asmF' K K' β ν y ℓ - asmF' K K' β ν y ξ) / Pb| ≤ 5 * a * d / Pb := by
      rw [abs_div, abs_of_pos hPb, abs_sub_comm, hd]
      exact div_le_div_of_nonneg_right (by linarith) hPb.le
    have h3 : |thw (-Z) - thw (-Z - d)| ≤ κ := by
      rw [abs_le]; constructor <;> linarith [hthwZ.1, hthwZ.2, hthwξ.1, hthwξ.2]
    have e : asmF' K K' β ν y ξ / (Pb * -thw (-Z - d)) - 1 =
        ((-asmF' K K' β ν y ℓ / Pb - thw (-Z)) + (thw (-Z) - thw (-Z - d)) +
          (asmF' K K' β ν y ℓ - asmF' K K' β ν y ξ) / Pb) / thw (-Z - d) := by
      field_simp; try ring
    rw [e, abs_div, abs_of_pos hthwξ0, div_le_iff₀ hthwξ0]
    have h4 := abs_add_le ((-asmF' K K' β ν y ℓ / Pb - thw (-Z)) + (thw (-Z) - thw (-Z - d)))
      ((asmF' K K' β ν y ℓ - asmF' K K' β ν y ξ) / Pb)
    have h5 := abs_add_le (-asmF' K K' β ν y ℓ / Pb - thw (-Z)) (thw (-Z) - thw (-Z - d))
    have h6 : 0 ≤ e₁ + κ + 5 * a * d / Pb := by positivity
    nlinarith [hthwξ.1]
  -- (E2) the fuel value
  have hθZ0 := innerTheta_pos (-Z)
  have hθξ0 := innerTheta_pos (-Z - d)
  have hθmono : innerTheta (-Z) ≤ innerTheta (-Z - d) := innerTheta_strictAnti.antitone hζZ
  have hθlin : |innerTheta (-Z - d) - innerTheta (-Z) - d| ≤ κ * d := by
    have hφ : ∀ t ∈ Icc (-Z - d) (-Z), HasDerivAt (fun t => innerTheta t + t) (-thw t + 1) t :=
      fun t _ => (hasDerivAt_innerTheta' t).add (hasDerivAt_id t)
    have hφb : ∀ t ∈ Icc (-Z - d) (-Z), |-thw t + 1| ≤ κ := by
      intro t ht
      have := hthw t ht.2
      rw [abs_le]; constructor <;> linarith [this.1, this.2]
    have h := abs_sub_le_of_hasDerivAt hζZ hφ hφb
    have e : innerTheta (-Z - d) - innerTheta (-Z) - d =
        -(innerTheta (-Z) + -Z - (innerTheta (-Z - d) + (-Z - d))) := by ring
    rw [e, abs_neg]
    calc _ ≤ κ * (-Z - (-Z - d)) := h
      _ = κ * d := by ring
  have hθd : d / 2 ≤ innerTheta (-Z - d) := by
    have := (abs_le.mp hθlin).1
    have : κ * d ≤ d / 4 := by nlinarith
    linarith
  have hE2 : |asmF K K' β ν y ξ / innerTheta (-Z - d) - 1| ≤
      3 * e₁ + 4 * κ + 10 * a * d / Pb := by
    set r₂ := asmF K K' β ν y ℓ / innerTheta (-Z) with hr₂
    have hA1 : |asmF K K' β ν y ℓ - innerTheta (-Z)| ≤ e₁ * innerTheta (-Z) := by
      have e : asmF K K' β ν y ℓ - innerTheta (-Z) = innerTheta (-Z) * (r₂ - 1) := by
        rw [hr₂]; field_simp
      rw [e, abs_mul, abs_of_pos hθZ0]; nlinarith
    have hA2 : |-asmF' K K' β ν y ℓ / Pb - 1| ≤ e₁ + κ := by
      set rℓ := asmF' K K' β ν y ℓ / (Pb * -thw (-Z)) with hrℓ
      have e : -asmF' K K' β ν y ℓ / Pb - 1 = thw (-Z) * (rℓ - 1) + (thw (-Z) - 1) := by
        rw [hrℓ]; field_simp; try ring
      rw [e]
      have h1 : |thw (-Z) * (rℓ - 1)| ≤ e₁ := by
        rw [abs_mul, abs_of_pos hthwZ0]
        have := mul_le_mul hthwZ.2 M3 (abs_nonneg _) zero_le_one
        linarith
      have h2 : |thw (-Z) - 1| ≤ κ := by
        rw [abs_le]; constructor <;> linarith [hthwZ.1, hthwZ.2]
      have := abs_add_le (thw (-Z) * (rℓ - 1)) (thw (-Z) - 1)
      linarith
    have hA3 : |asmF K K' β ν y ξ - asmF K K' β ν y ℓ + asmF' K K' β ν y ℓ * (ℓ - ξ)| ≤
        5 * a * d ^ 2 / Pb := by
      have e : 5 * a * Pb * (ℓ - ξ) ^ 2 = 5 * a * d ^ 2 / Pb := by rw [hd]; field_simp
      rw [← e]; exact hC3
    have e : asmF K K' β ν y ξ - innerTheta (-Z - d) =
        (asmF K K' β ν y ℓ - innerTheta (-Z)) + (-asmF' K K' β ν y ℓ / Pb - 1) * d -
          (innerTheta (-Z - d) - innerTheta (-Z) - d) +
          (asmF K K' β ν y ξ - asmF K K' β ν y ℓ + asmF' K K' β ν y ℓ * (ℓ - ξ)) := by
      rw [hd]; field_simp; try ring
    have hnum : |asmF K K' β ν y ξ - innerTheta (-Z - d)| ≤
        e₁ * innerTheta (-Z) + (e₁ + κ) * d + κ * d + 5 * a * d ^ 2 / Pb := by
      rw [e]
      have h1 := abs_add_le ((asmF K K' β ν y ℓ - innerTheta (-Z)) +
        (-asmF' K K' β ν y ℓ / Pb - 1) * d - (innerTheta (-Z - d) - innerTheta (-Z) - d))
        (asmF K K' β ν y ξ - asmF K K' β ν y ℓ + asmF' K K' β ν y ℓ * (ℓ - ξ))
      have h2 := abs_sub ((asmF K K' β ν y ℓ - innerTheta (-Z)) +
        (-asmF' K K' β ν y ℓ / Pb - 1) * d) (innerTheta (-Z - d) - innerTheta (-Z) - d)
      have h3 := abs_add_le (asmF K K' β ν y ℓ - innerTheta (-Z))
        ((-asmF' K K' β ν y ℓ / Pb - 1) * d)
      have h4 : |(-asmF' K K' β ν y ℓ / Pb - 1) * d| ≤ (e₁ + κ) * d := by
        rw [abs_mul, abs_of_nonneg hd0]; exact mul_le_mul_of_nonneg_right hA2 hd0
      linarith
    have e2 : asmF K K' β ν y ξ / innerTheta (-Z - d) - 1 =
        (asmF K K' β ν y ξ - innerTheta (-Z - d)) / innerTheta (-Z - d) := by
      field_simp
    rw [e2, abs_div, abs_of_pos hθξ0, div_le_iff₀ hθξ0]
    have h5 : e₁ * innerTheta (-Z) ≤ e₁ * innerTheta (-Z - d) :=
      mul_le_mul_of_nonneg_left hθmono he₁0
    have h6 : (e₁ + κ) * d + κ * d ≤ (2 * e₁ + 4 * κ) * innerTheta (-Z - d) := by nlinarith
    have h7 : 5 * a * d ^ 2 / Pb ≤ 10 * a * d / Pb * innerTheta (-Z - d) := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hPb]
      have : 0 ≤ a * d := mul_nonneg (by linarith) hd0
      nlinarith
    nlinarith
  -- (E1) the temperature value
  have hE1 : |asmW K K' β ν y ξ - log (ν * Pb ^ 2 / 2) + innerTheta (-Z - d)| ≤
      e₁ + (e₁ + κ) * d + 5 * a * d ^ 2 / Pb := by
    have hψ : ∀ s ∈ Icc ξ ℓ, HasDerivAt (fun s => asmW K K' β ν y s - log (ν * Pb ^ 2 / 2) +
        innerTheta (innerC0 + Pb * (s - 1)))
        (asmW' K K' β ν y s - Pb * thw (innerC0 + Pb * (s - 1))) s := by
      intro s hs
      have hode := (F.ode s (by linarith [hs.1])).2.2.1
      have haff : HasDerivAt (fun s => innerC0 + Pb * (s - 1)) Pb s := by
        simpa using ((hasDerivAt_id s).sub_const 1).const_mul Pb |>.const_add innerC0
      have hθ := (hasDerivAt_innerTheta' (innerC0 + Pb * (s - 1))).comp s haff
      refine ((hode.sub_const _).add hθ).congr_deriv ?_
      ring
    have hψb : ∀ s ∈ Icc ξ ℓ, |asmW' K K' β ν y s - Pb * thw (innerC0 + Pb * (s - 1))| ≤
        Pb * (e₁ + κ) + 5 * a * d := by
      intro s hs
      have hsm : s ∈ Icc 0 ℓ := ⟨by linarith [hs.1], hs.2⟩
      have h1 := hC2 s hsm
      have hζs : innerC0 + Pb * (s - 1) ≤ -Z := by
        have := F.hηℓ
        have := mul_le_mul_of_nonneg_left (sub_le_sub_right hs.2 1) hPb.le; linarith
      have h2 := hthw _ hζs
      have h3 : |asmW' K K' β ν y ℓ - Pb * thw (-Z)| ≤ Pb * e₁ := by
        have e : asmW' K K' β ν y ℓ - Pb * thw (-Z) = Pb * (asmW' K K' β ν y ℓ / Pb - thw (-Z)) := by
          field_simp
        rw [e, abs_mul, abs_of_pos hPb]; exact mul_le_mul_of_nonneg_left M4 hPb.le
      have h4 : |Pb * thw (-Z) - Pb * thw (innerC0 + Pb * (s - 1))| ≤ Pb * κ := by
        rw [← mul_sub, abs_mul, abs_of_pos hPb]
        apply mul_le_mul_of_nonneg_left _ hPb.le
        rw [abs_le]; constructor <;> linarith [hthwZ.1, hthwZ.2, h2.1, h2.2]
      have h5 : 5 * a * Pb * (ℓ - s) ≤ 5 * a * d := by
        rw [hd]
        have : ℓ - s ≤ ℓ - ξ := by linarith [hs.1]
        have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 5 * a * Pb)
        linarith
      have e : asmW' K K' β ν y s - Pb * thw (innerC0 + Pb * (s - 1)) =
          (asmW' K K' β ν y s - asmW' K K' β ν y ℓ) + (asmW' K K' β ν y ℓ - Pb * thw (-Z)) +
            (Pb * thw (-Z) - Pb * thw (innerC0 + Pb * (s - 1))) := by ring
      rw [e]
      have := abs_add_le ((asmW' K K' β ν y s - asmW' K K' β ν y ℓ) +
        (asmW' K K' β ν y ℓ - Pb * thw (-Z))) (Pb * thw (-Z) - Pb * thw (innerC0 + Pb * (s - 1)))
      have := abs_add_le (asmW' K K' β ν y s - asmW' K K' β ν y ℓ)
        (asmW' K K' β ν y ℓ - Pb * thw (-Z))
      nlinarith
    have h := abs_sub_le_of_hasDerivAt hξℓ hψ hψb
    have hηℓ' : innerC0 + Pb * (ℓ - 1) = -Z := F.hηℓ
    simp only [hηℓ', hζ] at h
    have e : (Pb * (e₁ + κ) + 5 * a * d) * (ℓ - ξ) = (e₁ + κ) * d + 5 * a * d ^ 2 / Pb := by
      rw [hd]; field_simp; try ring
    rw [e] at h
    have := abs_sub_abs_le_abs_sub
      (asmW K K' β ν y ξ - log (ν * Pb ^ 2 / 2) + innerTheta (-Z - d))
      (asmW K K' β ν y ℓ - log (ν * Pb ^ 2 / 2) + innerTheta (-Z))
    rw [abs_sub_comm] at h
    linarith
  refine ⟨hE1, hE2, hE3, hE4⟩

end AsmFacts

end ThermoBlowup
