/-
# Lemma `extcutv4:relative`: the statement

For each fixed `K > 0` there is `C` such that, for all sufficiently large `β`, uniformly in
`ν ∈ [1/2, 1]`, at the matching zero, on `|η| ≤ K log P`:

`|q_β/q - 1| + |f_β/ϑ - 1| + |f_β'/ϑ' - 1| ≤ Ca⁶/P` and
`|∂_η log(q_β/q)| + |∂_η log(f_β/ϑ)| ≤ Ca⁶/P`,

i.e. the polynomial `N_K(a) = Ca⁶` (`ext_relative`).  Here `f_β' = f'(x)/P` and
`∂_η log q_β = w'(x)/P` (`hasDerivAt_momF`, `hasDerivAt_log_momQ`), `ϑ' = -|ϑ'|`,
`∂_η log q = |ϑ'|`.

The proof applies `rel_P` with `B = 2K + 5`: the strip `|η| ≤ K log P` lies in
`|ζ| ≤ B log P_b` and in `0 ≤ x ≤ 2`, and with `ε ≤ 72(log β)²/β`, `Z = 6 log β`,
`log β ≤ a ≤ 3 log β`, `2β ≤ P_b`, `β ≤ P ≤ β²` and `P ≤ 4βa` all errors are at most
`10³⁸(1 + 2B)²a⁶/P` once `10³⁷(1 + 2B)²(log β)⁵ ≤ β`.
-/
import ThermoBlowup.RelMain

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ} {β ν : ℝ} {y : V5}

namespace AsmFacts

/-- `f_β' = f'(x)/P`. -/
lemma hasDerivAt_momF (F : AsmFacts K K' β ν y) {P η : ℝ} (hP : 0 < P)
    (hx : 0 ≤ 1 + (η - innerC0) / P) :
    HasDerivAt (momF K K' β ν y P) (asmF' K K' β ν y (1 + (η - innerC0) / P) / P) η := by
  have hf := (F.ode _ hx).1
  have haff : HasDerivAt (fun η => 1 + (η - innerC0) / P) (1 / P) η := by
    simpa using ((hasDerivAt_id η).sub_const innerC0).div_const P |>.const_add 1
  have h := hf.comp η haff
  have e : momF K K' β ν y P = asmF K K' β ν y ∘ fun η => 1 + (η - innerC0) / P := by
    funext t; rfl
  rw [e]
  exact h.congr_deriv (by ring)

/-- `∂_η log q_β = w'(x)/P`. -/
lemma hasDerivAt_log_momQ (F : AsmFacts K K' β ν y) {P η : ℝ} (hP : 0 < P)
    (hx : 0 ≤ 1 + (η - innerC0) / P) :
    HasDerivAt (fun η => log (momQ K K' β ν y P η))
      (asmW' K K' β ν y (1 + (η - innerC0) / P) / P) η := by
  have hν0 : 0 < ν := by linarith [F.hν.1]
  have hw := (F.ode _ hx).2.2.1
  have haff : HasDerivAt (fun η => 1 + (η - innerC0) / P) (1 / P) η := by
    simpa using ((hasDerivAt_id η).sub_const innerC0).div_const P |>.const_add 1
  have h := (hw.comp η haff).sub_const (log (ν * P ^ 2))
  have e : (fun η => log (momQ K K' β ν y P η)) =
      fun η => (asmW K K' β ν y ∘ fun η => 1 + (η - innerC0) / P) η - log (ν * P ^ 2) := by
    funext t
    unfold momQ
    rw [Real.log_div (exp_pos _).ne' (by positivity), Real.log_exp]
    rfl
  rw [e]
  exact h.congr_deriv (by ring)

end AsmFacts

set_option maxHeartbeats 16000000 in
/-- **Lemma `extcutv4:relative`** (equations `extcutv4:ratios` and
`extcutv4:logderivatives`) for the constructed family, with `N_K(a) = Ca⁶`. -/
theorem ext_relative (hF : ColdFamily K K') {Kc : ℝ} (hK : 0 < Kc) :
    ∃ C : ℝ, 0 < C ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      ∀ y ∈ (matchData K K' β ν).box, (matchData K K' β ν).Gt y = 0 →
      ∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξm) ∧
        ∀ η, |η| ≤ Kc * log (asmP K K' β ν y ξm) →
          |momQ K K' β ν y (asmP K K' β ν y ξm) η / innerQ η - 1| +
              |momF K K' β ν y (asmP K K' β ν y ξm) η / innerTheta η - 1| +
              |asmF' K K' β ν y (1 + (η - innerC0) / asmP K K' β ν y ξm) /
                asmP K K' β ν y ξm / -thw η - 1| ≤
            C * y.2.2.2.1 ^ 6 / asmP K K' β ν y ξm ∧
          |asmW' K K' β ν y (1 + (η - innerC0) / asmP K K' β ν y ξm) /
                asmP K K' β ν y ξm - thw η| +
              |asmF' K K' β ν y (1 + (η - innerC0) / asmP K K' β ν y ξm) /
                  (asmP K K' β ν y ξm *
                    asmF K K' β ν y (1 + (η - innerC0) / asmP K K' β ν y ξm)) +
                thw η / innerTheta η| ≤
            C * y.2.2.2.1 ^ 6 / asmP K K' β ν y ξm := by
  set B := 2 * Kc + 5 with hBdef
  have hB1 : 1 ≤ B := by rw [hBdef]; linarith
  set c₁ := 10 ^ 37 * (1 + 2 * B) ^ 2 with hc₁
  have hc₁0 : 0 < c₁ := by rw [hc₁]; positivity
  refine ⟨10 ^ 40 * (1 + 2 * B) ^ 2, by positivity, ?_⟩
  obtain ⟨β₁, hRF⟩ := rel_facts hF
  obtain ⟨β₂, hS⟩ := asm_scale hF
  have hev : ∀ᶠ β in atTop, c₁ * log β ^ 5 ≤ β ∧ Kc + 2 ≤ log β := by
    have h := (Real.isLittleO_pow_log_id_atTop (n := 5)).bound (by positivity : (0 : ℝ) < 1 / c₁)
    have h2 : ∀ᶠ β in atTop, Kc + 2 ≤ log β :=
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop (Kc + 2))
    filter_upwards [h, h2, eventually_gt_atTop (1 : ℝ)] with β hβ hβ2 hβ1
    refine ⟨?_, hβ2⟩
    have hl : 0 ≤ log β := log_nonneg hβ1.le
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hl 5), id,
      abs_of_pos (by linarith)] at hβ
    have := mul_le_mul_of_nonneg_left hβ hc₁0.le
    have e : c₁ * (1 / c₁ * β) = β := by field_simp
    linarith
  obtain ⟨β₃, hβ₃⟩ := eventually_atTop.mp hev
  refine ⟨max (max β₁ β₂) β₃, fun β hβ ν hν y hy hG => ?_⟩
  have hβ1' : β₁ ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hβ2' : β₂ ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hβ3' : β₃ ≤ β := le_trans (le_max_right _ _) hβ
  obtain ⟨F, G⟩ := hRF β hβ1' ν hν y hy hG
  obtain ⟨-, ξm, hξm, hmax, hP, hρ⟩ := hS β hβ2' ν hν y hy hG
  obtain ⟨hcond, hlogK⟩ := hβ₃ β hβ3'
  refine ⟨ξm, hξm, hmax, fun η hη => ?_⟩
  set P := asmP K K' β ν y ξm with hPdef
  clear_value P
  -- the scales
  have hPb := F.Pb_pos
  have hb := F.hβ
  have hε0 := F.hε0
  have hlogβ := F.hlog
  have ht := F.t_small
  have hcc := innerC0_bounds
  have hρ' := abs_le.mp hρ
  have hPP1 : (1 - 1 / 10 ^ 5) * Pstar y.2.2.2.1 ≤ P := by
    have : 1 - 1 / 10 ^ 5 ≤ P / Pstar y.2.2.2.1 := by linarith
    rwa [le_div_iff₀ hPb] at this
  have hPP2 : P ≤ (1 + 1 / 10 ^ 5) * Pstar y.2.2.2.1 := by
    have : P / Pstar y.2.2.2.1 ≤ 1 + 1 / 10 ^ 5 := by linarith
    rwa [div_le_iff₀ hPb] at this
  obtain ⟨hβP, hPβ2⟩ := F.P_bounds hPP1 hPP2
  have hβPb := F.beta_le_Pb
  have hlogP2 : log P ≤ 2 * log β := by
    have := log_le_log hP hPβ2
    rw [Real.log_pow] at this; push_cast at this; linarith
  have hlb1' : 1 ≤ log β := by linarith
  have hβbig : 10 * log β + 10 ≤ β := by
    have h5 : log β ≤ log β ^ 5 := by
      calc log β = log β ^ 1 := (pow_one _).symm
        _ ≤ log β ^ 5 := pow_le_pow_right₀ hlb1' (by norm_num)
    have hc : (20 : ℝ) ≤ c₁ := by rw [hc₁]; nlinarith [sq_nonneg (1 + 2 * B)]
    nlinarith
  have hPbβ2 : Pstar y.2.2.2.1 ≤ β ^ 2 := by
    have hPβ' := (abs_le.mp F.hPβ).2
    have haZ' := F.a_le_half_Z
    have hZ6' : cutZ β = 6 * log β := rfl
    have h3 : y.2.2.2.1 + 4 ≤ β := by rw [hZ6'] at haZ'; linarith
    have h4 : β * (y.2.2.2.1 + 4) ≤ β * β := mul_le_mul_of_nonneg_left h3 hb.le
    nlinarith
  have hlogPb2 : log (Pstar y.2.2.2.1) ≤ 2 * log β := by
    have := log_le_log hPb hPbβ2
    rw [Real.log_pow] at this; push_cast at this; linarith
  have hlogPb1 : log β ≤ log (Pstar y.2.2.2.1) := log_le_log hb (by linarith)
  have hlogP1 : log (Pstar y.2.2.2.1) ≤ log P + 1 := by
    have h1 : Pstar y.2.2.2.1 ≤ 2 * P := by linarith
    have h2 := log_le_log hPb h1
    rw [Real.log_mul (by norm_num) hP.ne'] at h2
    have := Real.log_two_lt_d9; linarith
  have hlogP0 : log β ≤ log P := log_le_log hb hβP
  have hlogP3 : log P ≤ log (Pstar y.2.2.2.1) + 1 := by
    have h1 : P ≤ 2 * Pstar y.2.2.2.1 := by linarith
    have h2 := log_le_log hP h1
    rw [Real.log_mul (by norm_num) hPb.ne'] at h2
    have := Real.log_two_lt_d9; linarith
  have haZ := F.a_le_half_Z
  have hZ6 : cutZ β = 6 * log β := rfl
  have ha1 : log β ≤ y.2.2.2.1 := by
    have h1 := (abs_le.mp F.haβ).1
    have h2 := F.loglog_le
    linarith
  have ha3 : y.2.2.2.1 ≤ 3 * log β := by rw [hZ6] at haZ; linarith
  have hεβ : asmEps K K' β ν ≤ 72 * log β ^ 2 / β := by
    have := F.hεβ; rw [hZ6] at this
    calc asmEps K K' β ν ≤ 2 * (6 * log β) ^ 2 / β := this
      _ = 72 * log β ^ 2 / β := by ring
  have hlb1 : 1 ≤ log β := by linarith
  -- the strip
  have hηK : |η| ≤ 2 * Kc * log β := by
    have := mul_le_mul_of_nonneg_left hlogP2 hK.le; linarith
  have hKlog : 4 * Kc * log β + 8 ≤ β := by
    have h1 : 4 * Kc * log β + 8 ≤ c₁ * log β ^ 5 := by
      have h5 : log β ≤ log β ^ 5 := by
        calc log β = log β ^ 1 := (pow_one _).symm
          _ ≤ log β ^ 5 := pow_le_pow_right₀ hlb1 (by norm_num)
      have hc : 4 * Kc + 8 ≤ c₁ := by
        rw [hc₁, hBdef]; nlinarith [sq_nonneg (1 + 2 * (2 * Kc + 5))]
      nlinarith
    linarith
  have hηc : |η - innerC0| ≤ P / 2 := by
    have := abs_sub η innerC0
    have : |innerC0| ≤ 2 := abs_le.mpr ⟨by linarith [hcc.1], by linarith [hcc.2]⟩
    linarith
  have hx' := abs_le.mp hηc
  have hx0 : 0 ≤ 1 + (η - innerC0) / P := by
    have : -(1 / 2) ≤ (η - innerC0) / P := by rw [le_div_iff₀ hP]; linarith
    linarith
  have hx2 : 1 + (η - innerC0) / P ≤ 2 := by
    have : (η - innerC0) / P ≤ 1 / 2 := by rw [div_le_iff₀ hP]; linarith
    linarith
  have hζ : |innerC0 + Pstar y.2.2.2.1 * (1 + (η - innerC0) / P - 1)| ≤
      B * log (Pstar y.2.2.2.1) := by
    have e : innerC0 + Pstar y.2.2.2.1 * (1 + (η - innerC0) / P - 1) =
        innerC0 + Pstar y.2.2.2.1 / P * (η - innerC0) := by field_simp; ring
    rw [e]
    have hPbP : Pstar y.2.2.2.1 / P ≤ 2 := by rw [div_le_iff₀ hP]; linarith
    have h1 : |Pstar y.2.2.2.1 / P * (η - innerC0)| ≤ 2 * (|η| + 2) := by
      rw [abs_mul, abs_of_pos (by positivity)]
      have : |η - innerC0| ≤ |η| + 2 := by
        have := abs_sub η innerC0
        have : |innerC0| ≤ 2 := abs_le.mpr ⟨by linarith [hcc.1], by linarith [hcc.2]⟩
        linarith
      exact mul_le_mul hPbP this (abs_nonneg _) (by norm_num)
    have h2 := abs_add_le innerC0 (Pstar y.2.2.2.1 / P * (η - innerC0))
    have h3 : |innerC0| ≤ 2 := abs_le.mpr ⟨by linarith [hcc.1], by linarith [hcc.2]⟩
    have h4 : |η| ≤ Kc * log (Pstar y.2.2.2.1) + Kc := by
      have := mul_le_mul_of_nonneg_left hlogP3 hK.le
      linarith
    have h5 : 2 * Kc + 6 ≤ 5 * log (Pstar y.2.2.2.1) := by linarith
    rw [hBdef]
    nlinarith
  -- the error budget
  set a := y.2.2.2.1 with hadef
  set Pb := Pstar a with hPbdef
  set L := 1 + B * log Pb with hL
  set Ωm := 10 ^ 29 * asmEps K K' β ν * cutZ β + 4 * (a / Pb) + 4 * exp (-(cutZ β / 4))
    with hΩm
  have hΩmb : Ωm ≤ 10 ^ 32 * log β ^ 3 / β := by
    have h1 : 10 ^ 29 * asmEps K K' β ν * cutZ β ≤ 10 ^ 29 * (72 * log β ^ 2 / β) * (6 * log β) := by
      rw [hZ6]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hεβ (by norm_num)) (by linarith)
    have h2 : a / Pb ≤ 2 * log β / β := by
      rw [div_le_div_iff₀ hPb hb]; nlinarith
    have h3 : exp (-(cutZ β / 4)) ≤ 1 / β := by
      rw [hZ6, show 1 / β = exp (-log β) by rw [exp_neg, exp_log hb, one_div]]
      exact exp_le_exp.mpr (by linarith)
    have e1 : 10 ^ 29 * (72 * log β ^ 2 / β) * (6 * log β) = 432 * 10 ^ 29 * log β ^ 3 / β := by
      ring
    have h4 : 2 * log β / β ≤ 2 * log β ^ 3 / β := by
      apply div_le_div_of_nonneg_right _ hb.le
      have : log β ≤ log β ^ 3 := by
        calc log β = log β ^ 1 := (pow_one _).symm
          _ ≤ log β ^ 3 := pow_le_pow_right₀ hlb1 (by norm_num)
      linarith
    have h5 : 1 / β ≤ log β ^ 3 / β := by
      apply div_le_div_of_nonneg_right _ hb.le
      exact one_le_pow₀ hlb1
    have e2 : 432 * 10 ^ 29 * log β ^ 3 / β + 4 * (2 * log β ^ 3 / β) + 4 * (log β ^ 3 / β) =
        (432 * 10 ^ 29 + 12) * log β ^ 3 / β := by ring
    have h6 : (432 * 10 ^ 29 + 12) * log β ^ 3 / β ≤ 10 ^ 32 * log β ^ 3 / β :=
      div_le_div_of_nonneg_right (by nlinarith [pow_pos (by linarith : (0 : ℝ) < log β) 3])
        hb.le
    rw [hΩm]; linarith
  have hΩm0 : 0 ≤ Ωm := by
    have hZ0 : 0 < cutZ β := by linarith [F.Z_ge]
    have ha0' : 0 < a := by linarith [F.ha]
    rw [hΩm]; positivity
  have hL0 : 0 ≤ L := by rw [hL]; have := log_nonneg (by linarith [F.hPb] : (1 : ℝ) ≤ Pb); positivity
  have hLb : L ≤ (1 + 2 * B) * log β := by
    rw [hL]; nlinarith
  have hL2 : L ^ 2 ≤ (1 + 2 * B) ^ 2 * log β ^ 2 := by
    have := pow_le_pow_left₀ hL0 hLb 2; rw [mul_pow] at this; exact this
  have hδ : 1000 * L ^ 2 * Ωm ≤ 10 ^ 35 * (1 + 2 * B) ^ 2 * log β ^ 5 / β := by
    have := mul_le_mul hL2 hΩmb hΩm0 (by positivity)
    have e : (1 + 2 * B) ^ 2 * log β ^ 2 * (10 ^ 32 * log β ^ 3 / β) =
        10 ^ 32 * (1 + 2 * B) ^ 2 * log β ^ 5 / β := by ring
    have e2 : 1000 * (10 ^ 32 * (1 + 2 * B) ^ 2 * log β ^ 5 / β) =
        10 ^ 35 * (1 + 2 * B) ^ 2 * log β ^ 5 / β := by ring
    nlinarith
  have hsmall : 10 ^ 35 * (1 + 2 * B) ^ 2 * log β ^ 5 / β ≤ 1 / 100 := by
    rw [div_le_div_iff₀ hb (by norm_num)]
    rw [hc₁] at hcond; nlinarith
  have hsm : 100 * (1000 * L ^ 2 * Ωm) ≤ 1 := by linarith
  have hσ' : 10 ^ 29 * asmEps K K' β ν * (|η| + 2) ≤ 10 ^ 34 * (1 + 2 * B) ^ 2 * log β ^ 5 / β := by
    have h1 : |η| + 2 ≤ (2 * Kc + 2) * log β := by nlinarith
    have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hεβ (by norm_num : (0 : ℝ) ≤ 10 ^ 29)) h1
      (by positivity) (by positivity)
    have e : 10 ^ 29 * (72 * log β ^ 2 / β) * ((2 * Kc + 2) * log β) =
        72 * 10 ^ 29 * (2 * Kc + 2) * log β ^ 3 / β := by ring
    have h3 : 72 * 10 ^ 29 * (2 * Kc + 2) * log β ^ 3 / β ≤
        10 ^ 34 * (1 + 2 * B) ^ 2 * log β ^ 5 / β := by
      apply div_le_div_of_nonneg_right _ hb.le
      have h4 : log β ^ 3 ≤ log β ^ 5 := pow_le_pow_right₀ hlb1 (by norm_num)
      have h5 : 72 * 10 ^ 29 * (2 * Kc + 2) ≤ 10 ^ 34 * (1 + 2 * B) ^ 2 := by
        rw [hBdef]; nlinarith
      have h6 : 0 ≤ log β ^ 3 := by positivity
      nlinarith
    linarith
  have hσ : 10 ^ 29 * asmEps K K' β ν * (|η| + 2) ≤ 1 / 100 := by
    have : 10 ^ 34 * (1 + 2 * B) ^ 2 * log β ^ 5 / β ≤
        10 ^ 35 * (1 + 2 * B) ^ 2 * log β ^ 5 / β :=
      div_le_div_of_nonneg_right (by nlinarith [pow_pos (by linarith : (0 : ℝ) < log β) 5])
        hb.le
    linarith
  obtain ⟨Q1, Q2, Q3, Q4, Q5⟩ := F.rel_P G hB1 hP hρ hx0 hx2 hζ hsm hσ
  change _ ≤ 50 * (1000 * L ^ 2 * Ωm + 10 ^ 29 * asmEps K K' β ν * (|η| + 2)) at Q1 Q2 Q3 Q4 Q5
  -- the final conversion to `Ca⁶/P`
  have hD : 1000 * L ^ 2 * Ωm + 10 ^ 29 * asmEps K K' β ν * (|η| + 2) ≤
      2 * 10 ^ 35 * (1 + 2 * B) ^ 2 * log β ^ 5 / β := by
    have : 10 ^ 34 * (1 + 2 * B) ^ 2 * log β ^ 5 / β ≤
        10 ^ 35 * (1 + 2 * B) ^ 2 * log β ^ 5 / β :=
      div_le_div_of_nonneg_right (by nlinarith [pow_pos (by linarith : (0 : ℝ) < log β) 5])
        hb.le
    have e : 2 * 10 ^ 35 * (1 + 2 * B) ^ 2 * log β ^ 5 / β =
        10 ^ 35 * (1 + 2 * B) ^ 2 * log β ^ 5 / β + 10 ^ 35 * (1 + 2 * B) ^ 2 * log β ^ 5 / β := by
      ring
    linarith
  have ha0 : 0 < a := by linarith
  have hPa : P ≤ 4 * β * a := by
    have h1 := (abs_le.mp F.hPβ).2
    have h2 : (4 : ℝ) ≤ a := by linarith [F.ha]
    have h3 : 4 * β ≤ β * a := by nlinarith
    linarith
  have hfin : 2 * 10 ^ 35 * (1 + 2 * B) ^ 2 * log β ^ 5 / β ≤
      10 ^ 37 * (1 + 2 * B) ^ 2 * a ^ 6 / P := by
    rw [div_le_div_iff₀ hb hP]
    have h1 : log β ^ 5 ≤ a ^ 5 := pow_le_pow_left₀ (by linarith) ha1 5
    have h2 : 0 ≤ (1 + 2 * B) ^ 2 := sq_nonneg _
    have h3 : 2 * 10 ^ 35 * (1 + 2 * B) ^ 2 * log β ^ 5 * P ≤
        2 * 10 ^ 35 * (1 + 2 * B) ^ 2 * a ^ 5 * (4 * β * a) := by
      apply mul_le_mul _ hPa hP.le (by positivity)
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have e : 2 * 10 ^ 35 * (1 + 2 * B) ^ 2 * a ^ 5 * (4 * β * a) =
        8 * 10 ^ 35 * (1 + 2 * B) ^ 2 * a ^ 6 * β := by ring
    have h4 : 8 * 10 ^ 35 * (1 + 2 * B) ^ 2 * a ^ 6 * β ≤ 10 ^ 37 * (1 + 2 * B) ^ 2 * a ^ 6 * β := by
      have : 0 ≤ (1 + 2 * B) ^ 2 * a ^ 6 * β := by positivity
      nlinarith
    linarith
  have hC : 150 * (10 ^ 37 * (1 + 2 * B) ^ 2 * a ^ 6 / P) ≤ 10 ^ 40 * (1 + 2 * B) ^ 2 * a ^ 6 / P := by
    rw [show 150 * (10 ^ 37 * (1 + 2 * B) ^ 2 * a ^ 6 / P) = 150 * 10 ^ 37 * (1 + 2 * B) ^ 2 * a ^ 6 / P by
      ring]
    apply div_le_div_of_nonneg_right _ hP.le
    have : 0 ≤ (1 + 2 * B) ^ 2 * a ^ 6 := by positivity
    nlinarith
  have hT0 : 0 ≤ 10 ^ 37 * (1 + 2 * B) ^ 2 * a ^ 6 / P := by positivity
  constructor <;> linarith

end ThermoBlowup
