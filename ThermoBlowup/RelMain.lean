/-
# Lemma `extcutv4:relative`, V: the explicit-scale estimate on `|ζ| ≤ B log P_b`

Combining the middle, cold and hot regional estimates: for `B ≥ 1`, `0 ≤ x ≤ 2` and
`|ζ| ≤ B log P_b`, with `L = 1 + B log P_b` and `Ω = 10²⁹εZ + 4a/P_b + 4e^{-Z/4}`, if
`1000L²Ω ≤ 1` then (`rel_explicit`)

`|w - w_* + ϑ(ζ)|`, `|f/ϑ(ζ) - 1|`, `|f'/(P_bϑ'(ζ)) - 1|`, `|w'/P_b - |ϑ'(ζ)|| ≤ 1000L²Ω`.
-/
import ThermoBlowup.RelHot

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ} {β ν : ℝ} {y : V5}

namespace AsmFacts

set_option maxHeartbeats 16000000 in
/-- **`extcutv4:relative` at the explicit scale**, on `|ζ| ≤ B log P_b`. -/
theorem rel_explicit (F : AsmFacts K K' β ν y) (G : RelFacts K K' β ν y) {B ξ : ℝ}
    (hB : 1 ≤ B) (hξ0 : 0 ≤ ξ) (hξ2 : ξ ≤ 2)
    (hζ : |innerC0 + Pstar y.2.2.2.1 * (ξ - 1)| ≤ B * log (Pstar y.2.2.2.1))
    (hsm : 1000 * (1 + B * log (Pstar y.2.2.2.1)) ^ 2 *
      (10 ^ 29 * asmEps K K' β ν * cutZ β + 4 * (y.2.2.2.1 / Pstar y.2.2.2.1) +
        4 * exp (-(cutZ β / 4))) ≤ 1) :
    |asmW K K' β ν y ξ - log (ν * Pstar y.2.2.2.1 ^ 2 / 2) +
        innerTheta (innerC0 + Pstar y.2.2.2.1 * (ξ - 1))| ≤
      1000 * (1 + B * log (Pstar y.2.2.2.1)) ^ 2 *
        (10 ^ 29 * asmEps K K' β ν * cutZ β + 4 * (y.2.2.2.1 / Pstar y.2.2.2.1) +
          4 * exp (-(cutZ β / 4))) ∧
    |asmF K K' β ν y ξ / innerTheta (innerC0 + Pstar y.2.2.2.1 * (ξ - 1)) - 1| ≤
      1000 * (1 + B * log (Pstar y.2.2.2.1)) ^ 2 *
        (10 ^ 29 * asmEps K K' β ν * cutZ β + 4 * (y.2.2.2.1 / Pstar y.2.2.2.1) +
          4 * exp (-(cutZ β / 4))) ∧
    |asmF' K K' β ν y ξ / (Pstar y.2.2.2.1 * -thw (innerC0 + Pstar y.2.2.2.1 * (ξ - 1))) - 1| ≤
      1000 * (1 + B * log (Pstar y.2.2.2.1)) ^ 2 *
        (10 ^ 29 * asmEps K K' β ν * cutZ β + 4 * (y.2.2.2.1 / Pstar y.2.2.2.1) +
          4 * exp (-(cutZ β / 4))) ∧
    |asmW' K K' β ν y ξ / Pstar y.2.2.2.1 - thw (innerC0 + Pstar y.2.2.2.1 * (ξ - 1))| ≤
      1000 * (1 + B * log (Pstar y.2.2.2.1)) ^ 2 *
        (10 ^ 29 * asmEps K K' β ν * cutZ β + 4 * (y.2.2.2.1 / Pstar y.2.2.2.1) +
          4 * exp (-(cutZ β / 4))) := by
  have hPb := F.Pb_pos
  have ha := F.ha
  have hZ := F.Z_ge
  have hε0 := F.hε0
  have hlogPb : 0 ≤ log (Pstar y.2.2.2.1) := log_nonneg (by linarith [F.hPb])
  have hζ' := abs_le.mp hζ
  set a := y.2.2.2.1 with hadef
  set Pb := Pstar a with hPbdef
  set Z := cutZ β with hZdef
  set e₁ := 10 ^ 29 * asmEps K K' β ν * Z with he₁
  set L := 1 + B * log Pb with hL
  set Ω := e₁ + 4 * (a / Pb) + 4 * exp (-(Z / 4)) with hΩ
  have he₁0 : 0 ≤ e₁ := by rw [he₁]; positivity
  have haP : 0 ≤ a / Pb := by positivity
  have hex0 : 0 < exp (-(Z / 4)) := exp_pos _
  have hL1 : 1 ≤ L := by rw [hL]; nlinarith
  have hL2 : L ≤ L ^ 2 := by nlinarith
  have hΩ0 : 0 ≤ Ω := by rw [hΩ]; positivity
  have hΩL : Ω ≤ L ^ 2 * Ω := le_mul_of_one_le_left hΩ0 (by nlinarith)
  have hLΩ : L * Ω ≤ L ^ 2 * Ω := mul_le_mul_of_nonneg_right hL2 hΩ0
  have hBL : B * log Pb ≤ L := by rw [hL]; linarith
  rcases le_or_gt ξ (aEll β y) with hℓ | hℓ
  · -- the cold region
    obtain ⟨E1, E2, E3, E4⟩ := F.cold_rel G hξ0 hℓ
    set d := Pb * (aEll β y - ξ) with hd
    have hd0 : 0 ≤ d := mul_nonneg hPb.le (by linarith)
    have hdL : d ≤ L := by
      have := F.hηℓ
      have e : d = -Z - (innerC0 + Pb * (ξ - 1)) := by rw [hd]; linarith
      rw [e]; linarith
    have hd2 : d ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hd0 hdL 2
    have hκ : 2 * exp (-(Z / 4)) ≤ Ω := by rw [hΩ]; linarith
    have hadP : a * d / Pb ≤ (a / Pb) * L := by
      rw [show a * d / Pb = (a / Pb) * d by ring]; exact mul_le_mul_of_nonneg_left hdL haP
    have had2P : a * d ^ 2 / Pb ≤ (a / Pb) * L ^ 2 := by
      rw [show a * d ^ 2 / Pb = (a / Pb) * d ^ 2 by ring]; exact mul_le_mul_of_nonneg_left hd2 haP
    have hed : (e₁ + 2 * exp (-(Z / 4))) * d ≤ (Ω + Ω) * L :=
      mul_le_mul (by linarith) hdL hd0 (by linarith)
    have haPL : (a / Pb) * L ≤ Ω / 4 * L ^ 2 := by
      have : a / Pb ≤ Ω / 4 := by rw [hΩ]; linarith
      exact mul_le_mul this hL2 (by linarith) (by linarith)
    have haPL2 : (a / Pb) * L ^ 2 ≤ Ω / 4 * L ^ 2 := by
      have : a / Pb ≤ Ω / 4 := by rw [hΩ]; linarith
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have e5 : 5 * a * d ^ 2 / Pb = 5 * (a * d ^ 2 / Pb) := by ring
    have e10 : 10 * a * d / Pb = 10 * (a * d / Pb) := by ring
    have e5' : 5 * a * d / Pb = 5 * (a * d / Pb) := by ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [e5] at E1; nlinarith
    · rw [e10] at E2; nlinarith
    · rw [e5'] at E3; nlinarith
    · rw [e5'] at E4; nlinarith
  rcases le_or_gt ξ (aR β y) with hR | hR
  · -- the middle region
    obtain ⟨E1, E2, E3, E4⟩ := F.mid_rel G hℓ hR
    have h1 : e₁ ≤ L ^ 2 * Ω := by rw [hΩ] at hΩL ⊢; linarith
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
  · -- the hot region
    have hdL : Pb * (ξ - aR β y) ≤ L := by
      have := F.hηR
      have e : Pb * (ξ - aR β y) = (innerC0 + Pb * (ξ - 1)) - Z := by linarith
      rw [e]; linarith
    have hθZ : innerTheta Z ≤ 2 * exp (-(Z / 4)) := by
      have h1 := innerTheta_le_two_exp (t := Z) (by linarith)
      have h2 : exp (-(Z / √2)) ≤ exp (-(Z / 4)) := by
        apply exp_le_exp.mpr
        have hs : √2 ≤ 4 := by
          rw [show (4 : ℝ) = √16 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          exact Real.sqrt_le_sqrt (by norm_num)
        have : Z / 4 ≤ Z / √2 := div_le_div_of_nonneg_left (by linarith) (by positivity) hs
        linarith
      linarith
    have h3P : 3 / Pb ≤ 3 * (a / Pb) := by
      rw [show 3 * (a / Pb) = 3 * a / Pb by ring]
      exact div_le_div_of_nonneg_right (by linarith) hPb.le
    have hΩh : e₁ + 3 / Pb + innerTheta Z + a / Pb ≤ Ω := by rw [hΩ]; linarith
    have hsm' : 1000 * L ^ 2 * (e₁ + 3 / Pb + innerTheta Z + a / Pb) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hΩh (by positivity : (0 : ℝ) ≤ 1000 * L ^ 2)
      linarith
    obtain ⟨E1, E2, E3, E4⟩ := F.hot_rel G hR.le hξ2 hL1 hdL hsm'
    have h1 : 1000 * L ^ 2 * (e₁ + 3 / Pb + innerTheta Z + a / Pb) ≤ 1000 * L ^ 2 * Ω :=
      mul_le_mul_of_nonneg_left hΩh (by positivity)
    exact ⟨E1.trans h1, E2.trans h1, E3.trans h1, E4.trans h1⟩

set_option maxHeartbeats 16000000 in
/-- **`extcutv4:relative` at the maximum-defined scale `P`**: with `x = 1 + (η - c₀)/P`,
`ζ = c₀ + P_b(x - 1)`, `|P/P_b - 1| ≤ 10²⁸ε`, `δ = 1000L²Ω` as in `rel_explicit` and
`σ = 10²⁹ε(|η| + 2)` (which bounds the coordinate displacement `|ζ - η|` and the scale factors),
all five relative quantities are at most `50(δ + σ)`. -/
theorem rel_P (F : AsmFacts K K' β ν y) (G : RelFacts K K' β ν y) {B P η : ℝ}
    (hB : 1 ≤ B) (hP : 0 < P) (hρ : |P / Pstar y.2.2.2.1 - 1| ≤ 10 ^ 28 * asmEps K K' β ν)
    (hx0 : 0 ≤ 1 + (η - innerC0) / P) (hx2 : 1 + (η - innerC0) / P ≤ 2)
    (hζ : |innerC0 + Pstar y.2.2.2.1 * (1 + (η - innerC0) / P - 1)| ≤
      B * log (Pstar y.2.2.2.1))
    (hsm : 100 * (1000 * (1 + B * log (Pstar y.2.2.2.1)) ^ 2 *
      (10 ^ 29 * asmEps K K' β ν * cutZ β + 4 * (y.2.2.2.1 / Pstar y.2.2.2.1) +
        4 * exp (-(cutZ β / 4)))) ≤ 1)
    (hσ : 10 ^ 29 * asmEps K K' β ν * (|η| + 2) ≤ 1 / 100) :
    |momQ K K' β ν y P η / innerQ η - 1| ≤
      50 * (1000 * (1 + B * log (Pstar y.2.2.2.1)) ^ 2 *
        (10 ^ 29 * asmEps K K' β ν * cutZ β + 4 * (y.2.2.2.1 / Pstar y.2.2.2.1) +
          4 * exp (-(cutZ β / 4))) + 10 ^ 29 * asmEps K K' β ν * (|η| + 2)) ∧
    |momF K K' β ν y P η / innerTheta η - 1| ≤
      50 * (1000 * (1 + B * log (Pstar y.2.2.2.1)) ^ 2 *
        (10 ^ 29 * asmEps K K' β ν * cutZ β + 4 * (y.2.2.2.1 / Pstar y.2.2.2.1) +
          4 * exp (-(cutZ β / 4))) + 10 ^ 29 * asmEps K K' β ν * (|η| + 2)) ∧
    |asmF' K K' β ν y (1 + (η - innerC0) / P) / P / -thw η - 1| ≤
      50 * (1000 * (1 + B * log (Pstar y.2.2.2.1)) ^ 2 *
        (10 ^ 29 * asmEps K K' β ν * cutZ β + 4 * (y.2.2.2.1 / Pstar y.2.2.2.1) +
          4 * exp (-(cutZ β / 4))) + 10 ^ 29 * asmEps K K' β ν * (|η| + 2)) ∧
    |asmW' K K' β ν y (1 + (η - innerC0) / P) / P - thw η| ≤
      50 * (1000 * (1 + B * log (Pstar y.2.2.2.1)) ^ 2 *
        (10 ^ 29 * asmEps K K' β ν * cutZ β + 4 * (y.2.2.2.1 / Pstar y.2.2.2.1) +
          4 * exp (-(cutZ β / 4))) + 10 ^ 29 * asmEps K K' β ν * (|η| + 2)) ∧
    |asmF' K K' β ν y (1 + (η - innerC0) / P) /
        (P * asmF K K' β ν y (1 + (η - innerC0) / P)) + thw η / innerTheta η| ≤
      50 * (1000 * (1 + B * log (Pstar y.2.2.2.1)) ^ 2 *
        (10 ^ 29 * asmEps K K' β ν * cutZ β + 4 * (y.2.2.2.1 / Pstar y.2.2.2.1) +
          4 * exp (-(cutZ β / 4))) + 10 ^ 29 * asmEps K K' β ν * (|η| + 2)) := by
  have ha0 : 0 < y.2.2.2.1 := by linarith [F.ha]
  have hsm0 : 0 ≤ 1000 * (1 + B * log (Pstar y.2.2.2.1)) ^ 2 *
      (10 ^ 29 * asmEps K K' β ν * cutZ β + 4 * (y.2.2.2.1 / Pstar y.2.2.2.1) +
        4 * exp (-(cutZ β / 4))) := by
    have := F.hε0; have := F.Pb_pos; have := F.Z_ge; positivity
  obtain ⟨R1, R2, R3, R4⟩ := F.rel_explicit G hB hx0 hx2 hζ (by linarith)
  have hPb := F.Pb_pos
  have hν0 : 0 < ν := by linarith [F.hν.1]
  have hε0 := F.hε0
  have ht := F.t_small
  have hcc := innerC0_bounds
  set x := 1 + (η - innerC0) / P with hxdef
  set Pb := Pstar y.2.2.2.1 with hPbdef
  set ε := asmEps K K' β ν with hεdef
  set ζ := innerC0 + Pb * (x - 1) with hζdef
  set δ := 1000 * (1 + B * log Pb) ^ 2 *
    (10 ^ 29 * ε * cutZ β + 4 * (y.2.2.2.1 / Pb) + 4 * exp (-(cutZ β / 4))) with hδ
  set σ := 10 ^ 29 * ε * (|η| + 2) with hσdef
  have hδ0 : 0 ≤ δ := hsm0
  have hδ1 : δ ≤ 1 / 100 := by linarith
  have hσ0 : 0 ≤ σ := by rw [hσdef]; positivity
  have hfx := F.fpos x hx0
  -- the scale ratio
  set ρ₀ := 10 ^ 28 * ε with hρ₀
  have hρ₀0 : 0 ≤ ρ₀ := by rw [hρ₀]; positivity
  have hP2 : Pb / P ≤ 2 := by
    have h1 := (abs_le.mp hρ).1
    have h2 : 1 / 2 ≤ P / Pb := by linarith
    rw [div_le_iff₀ hP]
    rw [le_div_iff₀ hPb] at h2
    linarith
  have hp : |Pb / P - 1| ≤ 2 * ρ₀ := by
    have e : Pb / P - 1 = -((P / Pb - 1) * (Pb / P)) := by field_simp; ring
    rw [e, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Pb / P)]
    have := mul_le_mul hρ hP2 (by positivity) hρ₀0
    linarith
  have h8ρ : 8 * ρ₀ ≤ σ := by
    rw [hρ₀, hσdef]
    have : (2 : ℝ) ≤ |η| + 2 := by linarith [abs_nonneg η]
    nlinarith
  -- the coordinate displacement
  have hζη : |ζ - η| ≤ σ / 5 := by
    have e : ζ - η = (Pb / P - 1) * (η - innerC0) := by
      rw [hζdef, hxdef]; field_simp; ring
    rw [e, abs_mul]
    have h1 : |η - innerC0| ≤ |η| + 2 := by
      have := abs_sub η innerC0
      have : |innerC0| ≤ 2 := abs_le.mpr ⟨by linarith [hcc.1], by linarith [hcc.2]⟩
      linarith
    have := mul_le_mul hp h1 (abs_nonneg _) (by positivity)
    rw [hσdef]; rw [hρ₀] at this; nlinarith
  have hσ5 : σ / 5 ≤ 1 / 100 := by linarith
  have hζη1 : |ζ - η| ≤ 1 / 100 := by linarith
  -- (Q)
  have hQ : |momQ K K' β ν y P η / innerQ η - 1| ≤ 3 * (δ + 2 * σ) := by
    have e : momQ K K' β ν y P η / innerQ η =
        exp (asmW K K' β ν y x - log (ν * P ^ 2 / 2) + innerTheta η) := by
      unfold momQ innerQ
      rw [← hxdef, exp_add, exp_sub, exp_log (by positivity), exp_neg]
      field_simp
    have hlog : log (ν * Pb ^ 2 / 2) - log (ν * P ^ 2 / 2) = 2 * log (Pb / P) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      rw [show ν * Pb ^ 2 / 2 / (ν * P ^ 2 / 2) = (Pb / P) ^ 2 by field_simp, Real.log_pow]
      push_cast; ring
    have hlogp : |log (Pb / P)| ≤ 4 * ρ₀ := by
      have := abs_log_le_two_mul (x := Pb / P) (by linarith); linarith
    set m := asmW K K' β ν y x - log (ν * P ^ 2 / 2) + innerTheta η with hm
    have em : m = (asmW K K' β ν y x - log (ν * Pb ^ 2 / 2) + innerTheta ζ) +
        2 * log (Pb / P) + (innerTheta η - innerTheta ζ) := by
      rw [hm]; linarith [hlog]
    have hm1 : |m| ≤ δ + 8 * ρ₀ + σ / 5 := by
      rw [em]
      have h1 := innerTheta_lip η ζ
      rw [abs_sub_comm η ζ] at h1
      have h2 := abs_add_le (asmW K K' β ν y x - log (ν * Pb ^ 2 / 2) + innerTheta ζ +
        2 * log (Pb / P)) (innerTheta η - innerTheta ζ)
      have h3 := abs_add_le (asmW K K' β ν y x - log (ν * Pb ^ 2 / 2) + innerTheta ζ)
        (2 * log (Pb / P))
      have h4 : |2 * log (Pb / P)| = 2 * |log (Pb / P)| := by rw [abs_mul]; norm_num
      linarith
    rw [e]
    exact (abs_exp_sub_one_le_three (by linarith)).trans (by linarith)
  -- (F)
  have hθζ := innerTheta_pos ζ
  have hθη := innerTheta_pos η
  have hsh := (theta_shift_bounds η (ζ - η) (by linarith)).2
  rw [show η + (ζ - η) = ζ by ring] at hsh
  set tθ := log (innerTheta ζ) - log (innerTheta η) with htθ
  have htθ1 : |tθ| ≤ σ / 5 := hsh.trans hζη
  have hetθ : exp tθ ≤ 2 := by
    have := Real.abs_exp_sub_one_le (x := tθ) (by linarith)
    have := le_abs_self (exp tθ - 1)
    linarith
  have hF2 : |momF K K' β ν y P η / innerTheta η - 1| ≤ 2 * δ + 3 * σ := by
    set r₂ := asmF K K' β ν y x / innerTheta ζ with hr₂
    have e : momF K K' β ν y P η / innerTheta η = r₂ * exp tθ := by
      unfold momF; rw [← hxdef, hr₂, htθ, exp_sub, exp_log hθζ, exp_log hθη]; field_simp
    rw [e]
    have e2 : r₂ * exp tθ - 1 = (r₂ - 1) * exp tθ + (exp tθ - 1) := by ring
    rw [e2]
    have h1 : |(r₂ - 1) * exp tθ| ≤ δ * 2 := by
      rw [abs_mul, abs_of_pos (exp_pos _)]; exact mul_le_mul R2 hetθ (exp_pos _).le hδ0
    have h2 : |exp tθ - 1| ≤ 3 * (σ / 5) := (abs_exp_sub_one_le_three (by linarith)).trans
      (by linarith)
    have := abs_add_le ((r₂ - 1) * exp tθ) (exp tθ - 1)
    linarith
  -- the slope factors
  have hthwη := thw_pos η
  have hthwζ := thw_pos ζ
  have hs1 := thw_shift_le (x := ζ) (y := η) (δ := σ / 5) hζη
  have hs2 := thw_shift_le (x := η) (y := ζ) (δ := σ / 5) (by rw [abs_sub_comm]; exact hζη)
  set s := thw ζ / thw η with hs
  have hes : exp (σ / 5) ≤ 1 + 2 * (σ / 5) := by
    have := Real.abs_exp_sub_one_le (x := σ / 5) (by rw [abs_of_nonneg (by positivity)]; linarith)
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ σ / 5)] at this
    linarith [le_abs_self (exp (σ / 5) - 1)]
  have hs1' : |s - 1| ≤ 2 * (σ / 5) := by
    have hup : s ≤ exp (σ / 5) := by rw [hs, div_le_iff₀ hthwη]; exact hs1
    have hlo : 1 / exp (σ / 5) ≤ s := by
      rw [hs, div_le_div_iff₀ (exp_pos _) hthwη]; linarith
    have h3 : 1 - σ / 5 ≤ 1 / exp (σ / 5) := by
      rw [one_div, ← exp_neg]
      have := Real.add_one_le_exp (-(σ / 5))
      linarith
    rw [abs_le]; constructor <;> linarith
  have hs2' : s ≤ 2 := by linarith [(abs_le.mp hs1').2]
  have hs0 : 0 < s := div_pos hthwζ hthwη
  -- (F')
  have hF3 : |asmF' K K' β ν y x / P / -thw η - 1| ≤ 2 * δ + 3 * σ := by
    set r₃ := asmF' K K' β ν y x / (Pb * -thw ζ) with hr₃
    have e : asmF' K K' β ν y x / P / -thw η = Pb / P * r₃ * s := by
      rw [hr₃, hs]; field_simp
    rw [e]
    have e2 : Pb / P * r₃ * s - 1 = (Pb / P - 1) * r₃ * s + (r₃ - 1) * s + (s - 1) := by ring
    rw [e2]
    have hr₃2 : |r₃| ≤ 2 := by
      have := abs_sub_abs_le_abs_sub r₃ 1; rw [abs_one] at this; linarith
    have h1 : |(Pb / P - 1) * r₃ * s| ≤ 2 * ρ₀ * 2 * 2 := by
      rw [abs_mul, abs_mul, abs_of_pos hs0]
      exact mul_le_mul (mul_le_mul hp hr₃2 (abs_nonneg _) (by positivity)) hs2' hs0.le
        (by positivity)
    have h2 : |(r₃ - 1) * s| ≤ δ * 2 := by
      rw [abs_mul, abs_of_pos hs0]; exact mul_le_mul R3 hs2' hs0.le hδ0
    have h3 := abs_add_le ((Pb / P - 1) * r₃ * s + (r₃ - 1) * s) (s - 1)
    have h4 := abs_add_le ((Pb / P - 1) * r₃ * s) ((r₃ - 1) * s)
    linarith
  -- (W')
  have hW : |asmW' K K' β ν y x / P - thw η| ≤ 2 * δ + σ := by
    have e : asmW' K K' β ν y x / P - thw η =
        Pb / P * (asmW' K K' β ν y x / Pb - thw ζ) + Pb / P * (thw ζ - thw η) +
          (Pb / P - 1) * thw η := by
      field_simp; ring
    rw [e]
    have h1 : |Pb / P * (asmW' K K' β ν y x / Pb - thw ζ)| ≤ 2 * δ := by
      rw [abs_mul, abs_of_pos (by positivity)]
      have := mul_le_mul hP2 R4 (abs_nonneg _) (by norm_num); linarith
    have h2 : |Pb / P * (thw ζ - thw η)| ≤ 2 * (σ / 5) := by
      rw [abs_mul, abs_of_pos (by positivity)]
      exact mul_le_mul hP2 ((thw_lip ζ η).trans hζη) (abs_nonneg _) (by norm_num)
    have h3 : |(Pb / P - 1) * thw η| ≤ 2 * ρ₀ := by
      rw [abs_mul, abs_of_pos hthwη]
      exact (mul_le_mul hp (thw_le_one η) hthwη.le (by positivity)).trans (by linarith)
    have h4 := abs_add_le (Pb / P * (asmW' K K' β ν y x / Pb - thw ζ) +
      Pb / P * (thw ζ - thw η)) ((Pb / P - 1) * thw η)
    have h5 := abs_add_le (Pb / P * (asmW' K K' β ν y x / Pb - thw ζ))
      (Pb / P * (thw ζ - thw η))
    linarith
  -- the fuel logarithmic derivative
  have hL : |asmF' K K' β ν y x / (P * asmF K K' β ν y x) + thw η / innerTheta η| ≤
      2 * ((2 * δ + 3 * σ) + (2 * δ + 3 * σ)) := by
    set R₂ := asmF K K' β ν y x / innerTheta η with hR₂
    set R₃ := asmF' K K' β ν y x / P / -thw η with hR₃
    have hF2' : |R₂ - 1| ≤ 2 * δ + 3 * σ := by rw [hR₂]; exact hF2
    have hR₂0 : 0 < R₂ := div_pos hfx hθη
    have e : asmF' K K' β ν y x / (P * asmF K K' β ν y x) + thw η / innerTheta η =
        thw η / innerTheta η * ((R₂ - R₃) / R₂) := by
      rw [hR₂, hR₃]; field_simp; ring
    rw [e, abs_mul, abs_of_pos (div_pos hthwη hθη)]
    have hw1 : thw η / innerTheta η ≤ 1 := by
      rw [div_le_one hθη]; exact thw_le_theta η
    have hR₂h : 1 / 2 ≤ R₂ := by linarith [(abs_le.mp hF2').1]
    have h1 : |(R₂ - R₃) / R₂| ≤ 2 * ((2 * δ + 3 * σ) + (2 * δ + 3 * σ)) := by
      rw [abs_div, abs_of_pos hR₂0, div_le_iff₀ hR₂0]
      have h2 : |R₂ - R₃| ≤ (2 * δ + 3 * σ) + (2 * δ + 3 * σ) := by
        have e2 : R₂ - R₃ = (R₂ - 1) - (R₃ - 1) := by ring
        rw [e2]; have := abs_sub (R₂ - 1) (R₃ - 1); linarith
      nlinarith
    calc thw η / innerTheta η * |(R₂ - R₃) / R₂| ≤ 1 * |(R₂ - R₃) / R₂| :=
          mul_le_mul_of_nonneg_right hw1 (abs_nonneg _)
      _ ≤ _ := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

end AsmFacts

end ThermoBlowup
