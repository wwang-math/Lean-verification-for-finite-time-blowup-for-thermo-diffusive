/-
Copyright (c) 2026. All rights reserved.

# Lemma `highv4:coefficients` for the constructed family

At the matching zero of the constructed family, for all large `β`, uniformly in `ν ∈ [1/2, 1]`
(`P = P_*(a)`, `E = e^w`, `m = e^{-ax²/2}`, `H = L²((0, ∞), m dx)`, `X = H²`):

* `‖E‖_∞ + ‖Ef‖_∞ + μ ≤ CP²` and `‖C_r‖_{H → X} ≤ CP` for the source `C_rh = (-1, ν⁻¹)√E h`;
* for a fixed continuous `ω` vanishing for `|η| ≥ 1` with `d₀ = ∫ωϑ' ≠ 0`, the raw pin functional
  `ℓ_raw U = d₀⁻¹∫_0^∞ω(c₀ + P(x - 1))U_v(x)dx` (`pinRaw`) has `ℓ_raw F_a → 1`
  (`F_a = (-xf', -xw' - 2)`), so `ℓ = ℓ_raw/ℓ_raw F_a` is well defined with `ℓF_a = 1`, and
  `|ℓU| ≤ CP⁻¹ sup_{I_M}|U_v|`, `I_M = {|c₀ + P(x - 1)| ≤ M log P}`, which contains the pin;
* `‖F_a‖_Y ≤ CP`: `sup_{I_M}|F_a| ≤ CP` and `a^{-1/4}‖√E xf'‖_H ≤ CP`.

The weighted component uses the pointwise bound `E(xf')² ≤ 25P²Ef + 2·10⁸P⁴/β⁶` (cold `E ≤
3·10⁴P²/β⁶`; middle first integral `(f'/P)² ≈ e^{w - L + f}F(f) ≤ 3f`; hot `|xf'| ≤ 5Pf`, `f ≤ A`
on `(R, 2]`, `E ≤ 6P²/x²`, `f ≤ Ax/2` beyond) and the exact reaction mass
`∫_0^∞mEf = 2aν∫_0^∞m = ν√(2πa)`.  The pin normalisation is the change of variables
`η = c₀ + P(x - 1)` together with the pin slopes `|w'/P + ϑ'(η)| ≤ 2·10³⁴εZ`, `εZ ≤ 2Z³/β`.
-/
import ThermoBlowup.CPFrameFamily
import ThermoBlowup.HighCoeffFamily
import ThermoBlowup.FaFamily
import ThermoBlowup.RelFacts
import ThermoBlowup.CPProfileStated
import ThermoBlowup.MomentsTail

open MeasureTheory Set Filter Topology Real

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

/-- `F(t) = 1 - (1 + t)e^{-t} ≤ t` for `t ≥ 0`. -/
lemma innerF_le_self {t : ℝ} (ht : 0 ≤ t) : innerF t ≤ t := by
  unfold innerF
  have h1 := Real.add_one_le_exp (-t)
  have h2 : exp (-t) ≤ (1 + t) * exp (-t) := le_mul_of_one_le_left (exp_pos _).le (by linarith)
  linarith

namespace AsmFacts

variable {β ν : ℝ} {y : V5}

set_option maxHeartbeats 2000000 in
/-- **The pointwise bound behind `a^{-1/4}‖√E xf'‖ ≤ CP`**: `E(xf')² ≤ 25P_*²Ef + 2·10⁸P_*⁴/β⁶`
on `(0, ∞)`: on the cold region from `E ≤ 3·10⁴P_*²/β⁶` and `|xf'| ≤ 60P_*`; on the middle region
from the first integral `(f'/P)² ≈ e^{w - L + f}F(f)`, `w - L + f ≤ 1/2` and `F(f) ≤ f`; on the hot
region from `|xf'| ≤ 5P_*f`, with `f ≤ A ≤ 1` on `(R, 2]` and `E ≤ 6P_*²/x²`, `f ≤ Ax/2` beyond. -/
lemma Fa_weight_pointwise (F : AsmFacts K K' β ν y) (G : RelFacts K K' β ν y)
    (hxf : ∀ x, 0 ≤ x → |x * asmF' K K' β ν y x| ≤ 30 * Pstar y.2.2.2.1 * (1 + x)) {x : ℝ}
    (hx : 0 < x) :
    exp (asmW K K' β ν y x) * (x * asmF' K K' β ν y x) ^ 2 ≤
      25 * Pstar y.2.2.2.1 ^ 2 * (exp (asmW K K' β ν y x) * asmF K K' β ν y x) +
        2 * 10 ^ 8 * Pstar y.2.2.2.1 ^ 4 / β ^ 6 := by
  set P := Pstar y.2.2.2.1 with hPdef
  have hP0 : 0 < P := F.Pb_pos
  have hβ0 : 0 < β := F.hβ
  have hν0 : 0 < ν := by linarith [F.hν.1]
  have hν1 : ν ≤ 1 := F.hν.2
  have hE0 := exp_pos (asmW K K' β ν y x)
  have hf0 : 0 < asmF K K' β ν y x := F.fpos x hx.le
  have hEf0 : 0 ≤ exp (asmW K K' β ν y x) * asmF K K' β ν y x := by positivity
  have hPEf : 0 ≤ P ^ 2 * (exp (asmW K K' β ν y x) * asmF K K' β ν y x) := by positivity
  have hC0 : 0 ≤ 2 * 10 ^ 8 * P ^ 4 / β ^ 6 := by positivity
  have hβ1 : (10 : ℝ) ^ 6 ≤ β := by
    have := Real.add_one_le_exp (log β)
    rw [Real.exp_log hβ0] at this
    linarith [F.hlog]
  have hβ6 : 0 < β ^ 6 := by positivity
  rcases le_or_gt x (aEll β y) with hxl | hxl
  · -- the cold region
    obtain ⟨-, hw, -, -, hwθ⟩ := F.cold x ⟨hx.le, hxl⟩
    have hq := F.hq
    set θ := cutZ β * y.2.2.2.2 with hθ
    have hq0 : 0 ≤ coldQ ν y.2.2.2.1 θ := by unfold coldQ; positivity
    have h8 : 800 * β * coldQ ν y.2.2.2.1 θ ≤ 1 := by
      have h1 : 800 * β * coldQ ν y.2.2.2.1 θ ≤ 800 * β * (10 ^ 4 / β ^ 6) :=
        mul_le_mul_of_nonneg_left hq (by positivity)
      have h3 : 800 * β * (10 ^ 4 / β ^ 6) ≤ 1 := by
        rw [mul_div_assoc', div_le_one hβ6]
        have hb5 : (10 : ℝ) ^ 30 ≤ β ^ 5 := by
          calc (10 : ℝ) ^ 30 = ((10 : ℝ) ^ 6) ^ 5 := by norm_num
            _ ≤ β ^ 5 := pow_le_pow_left₀ (by norm_num) hβ1 5
        have h6 : β * 10 ^ 30 ≤ β ^ 6 := by
          calc β * 10 ^ 30 ≤ β * β ^ 5 := mul_le_mul_of_nonneg_left hb5 hβ0.le
            _ = β ^ 6 := by ring
        linarith
      linarith
    have hE : exp (asmW K K' β ν y x) ≤ 3 * 10 ^ 4 * P ^ 2 / β ^ 6 := by
      rw [hw]
      have h1 : (cPiece K K' β ν y).2.2.1 x ≤ θ + 1 := by linarith
      have h2 : exp ((cPiece K K' β ν y).2.2.1 x) ≤ exp θ * exp 1 := by
        rw [← exp_add]; exact exp_le_exp.mpr h1
      have h3 : exp θ = ν * P ^ 2 * coldQ ν y.2.2.2.1 θ := by
        unfold coldQ; rw [← hPdef]; field_simp
      have h4 : exp θ ≤ P ^ 2 * (10 ^ 4 / β ^ 6) := by
        rw [h3]
        have : ν * P ^ 2 ≤ P ^ 2 := by nlinarith
        calc ν * P ^ 2 * coldQ ν y.2.2.2.1 θ ≤ P ^ 2 * coldQ ν y.2.2.2.1 θ :=
              mul_le_mul_of_nonneg_right this hq0
          _ ≤ P ^ 2 * (10 ^ 4 / β ^ 6) := mul_le_mul_of_nonneg_left hq (by positivity)
      have he1 : exp (1 : ℝ) ≤ 3 := by have := Real.exp_one_lt_d9; linarith
      calc exp ((cPiece K K' β ν y).2.2.1 x) ≤ exp θ * exp 1 := h2
        _ ≤ (P ^ 2 * (10 ^ 4 / β ^ 6)) * 3 :=
            mul_le_mul h4 he1 (exp_pos _).le (by positivity)
        _ = 3 * 10 ^ 4 * P ^ 2 / β ^ 6 := by ring
    have hx1 : x ≤ 1 := hxl.trans F.hℓ1.le
    have hd := hxf x hx.le
    have hd2 : (x * asmF' K K' β ν y x) ^ 2 ≤ (60 * P) ^ 2 := by
      have : |x * asmF' K K' β ν y x| ≤ 60 * P := by nlinarith
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
    have h := mul_le_mul hE hd2 (sq_nonneg _) (by positivity)
    have e : 3 * 10 ^ 4 * P ^ 2 / β ^ 6 * (60 * P) ^ 2 = 108 * 10 ^ 6 * P ^ 4 / β ^ 6 := by ring
    have hle : 108 * 10 ^ 6 * P ^ 4 / β ^ 6 ≤ 2 * 10 ^ 8 * P ^ 4 / β ^ 6 :=
      div_le_div_of_nonneg_right (by nlinarith [pow_pos hP0 4]) hβ6.le
    nlinarith
  rcases le_or_gt x (aR β y) with hxR | hxR
  · -- the middle region
    obtain ⟨Δ, -, -, hd⟩ := F.mid x hxl hxR
    have hEn := G.midEn x hxl hxR
    obtain ⟨hεZ, hε1⟩ := F.eps_tiny
    have hzE := F.hzEps
    have hε0 := F.hε0
    have hl := F.hlam1
    have hzE0 : 0 ≤ zEps y.2.2.2.1 P (cutZ β) := by
      unfold zEps; have : (0 : ℝ) ≤ y.2.2.2.1 := by linarith [F.ha]
      positivity
    have hlogl : log y.1 ≤ y.1 - 1 := Real.log_le_sub_one_of_pos (by linarith [hl.1])
    set L := log (ν * P ^ 2 / 2) with hL
    set f := asmF K K' β ν y x with hfdef
    have hxw : asmW K K' β ν y x - L + f ≤ 1 / 2 := by
      have h := (abs_le.mp hd).2
      linarith [hl.2]
    have hexp : exp (asmW K K' β ν y x - L + f) ≤ 2 :=
      (exp_le_exp.mpr hxw).trans exp_half_lt_two.le
    have hF0 : 0 ≤ innerF f := by
      unfold innerF
      have h1' := add_one_le_exp f
      have h2' : exp f * exp (-f) = 1 := by rw [← exp_add]; simp
      have h3' := exp_pos (-f)
      nlinarith
    have hFf : innerF f ≤ f := innerF_le_self hf0.le
    set X := exp (asmW K K' β ν y x - L + f) * innerF f with hX
    have hX0 : 0 ≤ X := mul_nonneg (exp_pos _).le hF0
    have hX2 : X ≤ 2 * f := by
      have := mul_le_mul hexp hFf hF0 (by norm_num)
      linarith
    have hc : 25 * (3 * 10 ^ 9 + 4) * zEps y.2.2.2.1 P (cutZ β) ≤ 1 / 2 := by
      linarith
    have hsq : (asmF' K K' β ν y x / P) ^ 2 ≤ 3 * f := by
      have h := (abs_le.mp hEn).2
      have h3 : 25 * (3 * 10 ^ 9 + 4) * zEps y.2.2.2.1 P (cutZ β) * X ≤ 1 / 2 * X :=
        mul_le_mul_of_nonneg_right hc hX0
      linarith
    have hfp : asmF' K K' β ν y x ^ 2 ≤ P ^ 2 * (3 * f) := by
      have e : asmF' K K' β ν y x ^ 2 = P ^ 2 * (asmF' K K' β ν y x / P) ^ 2 := by
        field_simp
      rw [e]; exact mul_le_mul_of_nonneg_left hsq (sq_nonneg P)
    have hx2 : x ^ 2 ≤ 4 := by nlinarith [F.hR2]
    have h1 : x ^ 2 * asmF' K K' β ν y x ^ 2 ≤ 4 * (P ^ 2 * (3 * f)) :=
      mul_le_mul hx2 hfp (sq_nonneg _) (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left h1 hE0.le
    have e1 : exp (asmW K K' β ν y x) * (x * asmF' K K' β ν y x) ^ 2 =
        exp (asmW K K' β ν y x) * (x ^ 2 * asmF' K K' β ν y x ^ 2) := by ring
    have e2 : exp (asmW K K' β ν y x) * (4 * (P ^ 2 * (3 * f))) =
        12 * (P ^ 2 * (exp (asmW K K' β ν y x) * f)) := by ring
    linarith
  · -- the hot region
    obtain ⟨hd, -⟩ := F.hot_deriv G hxR
    have hd2 : (x * asmF' K K' β ν y x) ^ 2 ≤ (5 * P * asmF K K' β ν y x) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd 2
    obtain ⟨hA0, hA⟩ := F.hA
    have hA1 : hotA β y.1 y.2.1 ≤ 1 := by
      refine hA.trans ?_
      rw [div_le_one (by positivity)]
      have : (10 : ℝ) ^ 6 ≤ β ^ 3 := by
        calc (10 : ℝ) ^ 6 ≤ β := hβ1
          _ = β ^ 1 := (pow_one β).symm
          _ ≤ β ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    rcases le_or_gt x 2 with hx2 | hx2
    · have hf1 : asmF K K' β ν y x ≤ 1 := by
        have h := F.hotf12 x ⟨hxR, hx2⟩
        have he : exp (-(P * (x - aR β y) / 20)) ≤ 1 := by
          rw [exp_le_one_iff]
          have : 0 ≤ P * (x - aR β y) := mul_nonneg hP0.le (by linarith)
          linarith
        have := mul_le_mul hA1 he (exp_pos _).le (by norm_num)
        linarith
      have hff : asmF K K' β ν y x ^ 2 ≤ asmF K K' β ν y x := by nlinarith
      have h1 : (x * asmF' K K' β ν y x) ^ 2 ≤ 25 * P ^ 2 * asmF K K' β ν y x := by
        have e : (5 * P * asmF K K' β ν y x) ^ 2 = 25 * P ^ 2 * asmF K K' β ν y x ^ 2 := by ring
        have : 25 * P ^ 2 * asmF K K' β ν y x ^ 2 ≤ 25 * P ^ 2 * asmF K K' β ν y x :=
          mul_le_mul_of_nonneg_left hff (by positivity)
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hE0.le
      have e2 : exp (asmW K K' β ν y x) * (25 * P ^ 2 * asmF K K' β ν y x) =
          25 * P ^ 2 * (exp (asmW K K' β ν y x) * asmF K K' β ν y x) := by ring
      linarith
    · have hx0 : 0 < x := by linarith
      have hE := (F.hotE x hxR.le).2
      have hf := F.hotf2 x hx2.le
      obtain ⟨hμ0, hμa⟩ := F.hμ
      have ha0 : 0 < y.2.2.2.1 := by linarith [F.ha]
      have hexp1 : (x / 2) ^ (mMu K ν y.2.2.2.1 y.2.2.1 / y.2.2.2.1) ≤ x / 2 := by
        have h1 : 1 ≤ x / 2 := by linarith
        have h2 : mMu K ν y.2.2.2.1 y.2.2.1 / y.2.2.2.1 ≤ 1 := by
          rw [div_le_one ha0]; linarith
        calc (x / 2) ^ (mMu K ν y.2.2.2.1 y.2.2.1 / y.2.2.2.1) ≤ (x / 2) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le h1 h2
          _ = x / 2 := Real.rpow_one _
      have he : exp (-(P / 25)) ≤ 1 := by
        rw [exp_le_one_iff]; have := hP0.le; linarith
      have hfx : asmF K K' β ν y x ≤ hotA β y.1 y.2.1 * x / 2 := by
        have h1 : hotA β y.1 y.2.1 * exp (-(P / 25)) ≤ hotA β y.1 y.2.1 :=
          mul_le_of_le_one_right hA0.le he
        have h2 : hotA β y.1 y.2.1 * exp (-(P / 25)) *
            (x / 2) ^ (mMu K ν y.2.2.2.1 y.2.2.1 / y.2.2.2.1) ≤ hotA β y.1 y.2.1 * (x / 2) :=
          mul_le_mul h1 hexp1 (Real.rpow_nonneg (by linarith) _) hA0.le
        have e : hotA β y.1 y.2.1 * (x / 2) = hotA β y.1 y.2.1 * x / 2 := by ring
        linarith
      have hf2 : asmF K K' β ν y x ^ 2 ≤ (hotA β y.1 y.2.1 * x / 2) ^ 2 :=
        pow_le_pow_left₀ hf0.le hfx 2
      have h1 : (x * asmF' K K' β ν y x) ^ 2 ≤ 25 * P ^ 2 * (hotA β y.1 y.2.1 * x / 2) ^ 2 := by
        have e : (5 * P * asmF K K' β ν y x) ^ 2 = 25 * P ^ 2 * asmF K K' β ν y x ^ 2 := by ring
        have : 25 * P ^ 2 * asmF K K' β ν y x ^ 2 ≤ 25 * P ^ 2 * (hotA β y.1 y.2.1 * x / 2) ^ 2 :=
          mul_le_mul_of_nonneg_left hf2 (by positivity)
        linarith
      have h2 := mul_le_mul hE h1 (sq_nonneg _) (by positivity)
      have e2 : 6 * P ^ 2 / x ^ 2 * (25 * P ^ 2 * (hotA β y.1 y.2.1 * x / 2) ^ 2) =
          75 / 2 * P ^ 4 * hotA β y.1 y.2.1 ^ 2 := by
        field_simp; ring
      have hA2 : hotA β y.1 y.2.1 ^ 2 ≤ (6 / β ^ 3) ^ 2 := pow_le_pow_left₀ hA0.le hA 2
      have e3 : (6 / β ^ 3) ^ 2 = 36 / β ^ 6 := by field_simp; ring
      have h3 : 75 / 2 * P ^ 4 * hotA β y.1 y.2.1 ^ 2 ≤ 75 / 2 * P ^ 4 * (36 / β ^ 6) :=
        mul_le_mul_of_nonneg_left (hA2.trans e3.le) (by positivity)
      have e4 : 75 / 2 * P ^ 4 * (36 / β ^ 6) = 1350 * P ^ 4 / β ^ 6 := by ring
      have h4 : 1350 * P ^ 4 / β ^ 6 ≤ 2 * 10 ^ 8 * P ^ 4 / β ^ 6 :=
        div_le_div_of_nonneg_right (by nlinarith [pow_pos hP0 4]) hβ6.le
      linarith

end AsmFacts


/-- The change of variables `η = c + P(x - 1)` on the line: `∫ g(c + P(x - 1))dx = P⁻¹∫g`. -/
lemma integral_comp_pin (g : ℝ → ℝ) (c : ℝ) {P : ℝ} (hP : 0 < P) :
    ∫ x, g (c + P * (x - 1)) = P⁻¹ * ∫ η, g η := by
  have e : (fun x => g (c + P * (x - 1))) = fun x => (fun t => g (t + (c - P))) (P * x) := by
    funext x; congr 1; ring
  rw [e, Measure.integral_comp_mul_left (fun t => g (t + (c - P))) P,
    integral_add_right_eq_self (fun t => g t) (c - P), abs_of_pos (inv_pos.mpr hP), smul_eq_mul]

/-- A function `ω(c + P(x - 1))V(x)` with `ω` continuous and vanishing for `|η| ≥ 1`, and `V`
continuous on the closed pin `|c + P(x - 1)| ≤ 1`, is continuous on the line. -/
lemma pin_prod_continuous {ω V : ℝ → ℝ} {c P : ℝ} (hω : Continuous ω)
    (hωs : ∀ η, 1 ≤ |η| → ω η = 0) (hV : ∀ x, |c + P * (x - 1)| ≤ 1 → ContinuousAt V x) :
    Continuous (fun x => ω (c + P * (x - 1)) * V x) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : |c + P * (x - 1)| ≤ 1
  · exact ((hω.comp (by continuity)).continuousAt).mul (hV x hx)
  · push_neg at hx
    have hopen : IsOpen {t : ℝ | 1 < |c + P * (t - 1)|} :=
      isOpen_lt continuous_const (by continuity)
    have h0 : (fun t => ω (c + P * (t - 1)) * V t) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hopen.mem_nhds hx] with t ht
      rw [hωs _ (le_of_lt ht), zero_mul]
    exact continuousAt_const.congr h0.symm

/-- `ω(c + P(x - 1))V(x)` vanishes off the compact pin. -/
lemma pin_prod_hasCompactSupport {ω V : ℝ → ℝ} {c P : ℝ} (hP : 0 < P)
    (hωs : ∀ η, 1 ≤ |η| → ω η = 0) :
    HasCompactSupport (fun x => ω (c + P * (x - 1)) * V x) := by
  apply HasCompactSupport.intro (isCompact_Icc (a := 1 - (1 + c) / P) (b := 1 + (1 - c) / P))
  intro x hx
  simp only [mem_Icc, not_and_or, not_le] at hx
  have : 1 ≤ |c + P * (x - 1)| := by
    rcases hx with h | h
    · have h' : (1 + c) / P < 1 - x := by linarith
      rw [div_lt_iff₀ hP] at h'
      exact le_abs.mpr (Or.inr (by nlinarith))
    · have h' : (1 - c) / P < x - 1 := by linarith
      rw [div_lt_iff₀ hP] at h'
      exact le_abs.mpr (Or.inl (by nlinarith))
  simp only [hωs _ this, zero_mul]

lemma pin_prod_integrable {ω V : ℝ → ℝ} {c P : ℝ} (hP : 0 < P) (hω : Continuous ω)
    (hωs : ∀ η, 1 ≤ |η| → ω η = 0) (hV : ∀ x, |c + P * (x - 1)| ≤ 1 → ContinuousAt V x) :
    Integrable (fun x => ω (c + P * (x - 1)) * V x) :=
  (pin_prod_continuous hω hωs hV).integrable_of_hasCompactSupport
    (pin_prod_hasCompactSupport hP hωs)

/-- On the pin side: if the pin `|c + P(x - 1)| ≤ 1` lies in `(0, ∞)`, then the integral over
`(0, ∞)` of `ω(c + P(x - 1))V(x)` is the integral over the line. -/
lemma pin_setIntegral_eq {ω V : ℝ → ℝ} {c P : ℝ} (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hpos : ∀ x, |c + P * (x - 1)| ≤ 1 → 0 < x) :
    ∫ x in Ioi 0, ω (c + P * (x - 1)) * V x = ∫ x, ω (c + P * (x - 1)) * V x := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have h1 : ¬ |c + P * (x - 1)| ≤ 1 := fun h => hx (hpos x h)
  push_neg at h1
  rw [hωs _ h1.le, zero_mul]

/-- `ϑ' = -√F(ϑ)`. -/
lemma deriv_innerTheta_eq : deriv innerTheta = fundY1 := by
  funext η; exact (hasDerivAt_innerTheta η).deriv

/-- **The pin functional on `F_a`, abstractly**: if `|V(x) - Pϑ'(c + P(x - 1))| ≤ D` on the pin,
then `|∫_0^∞ω(c + P(x - 1))V - ∫ωϑ'| ≤ D‖ω‖₁/P`. -/
lemma pin_raw_close {ω V : ℝ → ℝ} {c P D : ℝ} (hP : 0 < P) (hω : Continuous ω)
    (hωs : ∀ η, 1 ≤ |η| → ω η = 0) (hpos : ∀ x, |c + P * (x - 1)| ≤ 1 → 0 < x)
    (hV : ∀ x, |c + P * (x - 1)| ≤ 1 → ContinuousAt V x)
    (hD : ∀ x, |c + P * (x - 1)| ≤ 1 → |V x - P * deriv innerTheta (c + P * (x - 1))| ≤ D) :
    |(∫ x in Ioi 0, ω (c + P * (x - 1)) * V x) - ∫ η, ω η * deriv innerTheta η| ≤
      D * (∫ η, |ω η|) / P := by
  rw [deriv_innerTheta_eq] at hD ⊢
  rw [pin_setIntegral_eq hωs hpos]
  have hD0 : 0 ≤ D := by
    have h := hD (1 - c / P) (by
      have e : c + P * (1 - c / P - 1) = 0 := by field_simp; ring
      rw [e, abs_zero]; norm_num)
    exact (abs_nonneg _).trans h
  -- `∫ωϑ' = P∫ω(η(x))ϑ'(η(x))dx`
  have hcv := integral_comp_pin (fun η => ω η * fundY1 η) c hP
  have hd0 : ∫ η, ω η * fundY1 η = P * ∫ x, ω (c + P * (x - 1)) * fundY1 (c + P * (x - 1)) := by
    rw [hcv, ← mul_assoc, mul_inv_cancel₀ hP.ne', one_mul]
  have hi1 : Integrable (fun x => ω (c + P * (x - 1)) * V x) := pin_prod_integrable hP hω hωs hV
  have hi2 : Integrable (fun x => ω (c + P * (x - 1)) * fundY1 (c + P * (x - 1))) :=
    pin_prod_integrable hP hω hωs (fun x _ => (continuous_fundY1.comp (show Continuous (fun x : ℝ => c + P * (x - 1)) by fun_prop)).continuousAt)
  rw [hd0, ← integral_const_mul, ← integral_sub hi1 (hi2.const_mul P)]
  have hg : Integrable (fun x => |ω (c + P * (x - 1))| * D) :=
    pin_prod_integrable (ω := fun t => |ω t|) (V := fun _ => D) hP (continuous_abs.comp hω)
      (by intro η h; simp [hωs η h]) (fun _ _ => continuousAt_const)
  have hpt : ∀ x, ‖ω (c + P * (x - 1)) * V x - P * (ω (c + P * (x - 1)) * fundY1 (c + P * (x - 1)))‖
      ≤ |ω (c + P * (x - 1))| * D := by
    intro x
    rw [Real.norm_eq_abs]
    have e : ω (c + P * (x - 1)) * V x - P * (ω (c + P * (x - 1)) * fundY1 (c + P * (x - 1))) =
        ω (c + P * (x - 1)) * (V x - P * fundY1 (c + P * (x - 1))) := by ring
    rw [e, abs_mul]
    by_cases hx : |c + P * (x - 1)| ≤ 1
    · exact mul_le_mul_of_nonneg_left (hD x hx) (abs_nonneg _)
    · push_neg at hx; rw [hωs _ hx.le]; simp
  have h := norm_integral_le_of_norm_le hg (Eventually.of_forall hpt)
  rw [Real.norm_eq_abs] at h
  refine h.trans (le_of_eq ?_)
  rw [integral_mul_const]
  have h2 := integral_comp_pin (fun t => |ω t|) c hP
  rw [h2]; ring

/-- **The pin functional, the bound**: if `|V| ≤ S` on the pin, then
`|∫_0^∞ω(c + P(x - 1))V| ≤ S‖ω‖₁/P`. -/
lemma pin_raw_bound {ω V : ℝ → ℝ} {c P S : ℝ} (hP : 0 < P) (hω : Continuous ω)
    (hωs : ∀ η, 1 ≤ |η| → ω η = 0) (hpos : ∀ x, |c + P * (x - 1)| ≤ 1 → 0 < x)
    (hS : ∀ x, |c + P * (x - 1)| ≤ 1 → |V x| ≤ S) :
    |∫ x in Ioi 0, ω (c + P * (x - 1)) * V x| ≤ S * (∫ η, |ω η|) / P := by
  have hg : Integrable (fun x => |ω (c + P * (x - 1))| * S) :=
    pin_prod_integrable (ω := fun t => |ω t|) (V := fun _ => S) hP (continuous_abs.comp hω)
      (by intro η h; simp [hωs η h]) (fun _ _ => continuousAt_const)
  have hpt : ∀ x, ‖ω (c + P * (x - 1)) * V x‖ ≤ |ω (c + P * (x - 1))| * S := by
    intro x; rw [Real.norm_eq_abs, abs_mul]
    by_cases hx : |c + P * (x - 1)| ≤ 1
    · exact mul_le_mul_of_nonneg_left (hS x hx) (abs_nonneg _)
    · push_neg at hx; rw [hωs _ hx.le]; simp
  rw [pin_setIntegral_eq hωs hpos]
  have h := norm_integral_le_of_norm_le hg (Eventually.of_forall hpt)
  rw [Real.norm_eq_abs] at h
  refine h.trans (le_of_eq ?_)
  rw [integral_mul_const]
  have h2 := integral_comp_pin (fun t => |ω t|) c hP
  rw [h2]; ring


/-- The raw pin functional `ℓ_raw U = d₀⁻¹∫_0^∞ω(c₀ + P(x - 1))U_v(x)dx`, `d₀ = ∫ωϑ'`, of
Lemma `highv4:coefficients` (`U_v = V`). -/
noncomputable def pinRaw (ω : ℝ → ℝ) (P : ℝ) (V : ℝ → ℝ) : ℝ :=
  (∫ η, ω η * deriv innerTheta η)⁻¹ * ∫ x in Ioi 0, ω (innerC0 + P * (x - 1)) * V x

/-- `a^{-1/4}√J ≤ 9P` from `J ≤ 76P²√a`. -/
lemma rpow_quarter_bound {a J P : ℝ} (ha : 0 < a) (hP : 0 ≤ P) (hJ : J ≤ 76 * P ^ 2 * √a) :
    a ^ (-(1 / 4 : ℝ)) * √J ≤ 9 * P := by
  have h1 : √J ≤ √(76 * P ^ 2 * √a) := Real.sqrt_le_sqrt hJ
  have h4 : √(√a) = a ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul ha.le]; norm_num
  have h2 : √(76 * P ^ 2 * √a) = √76 * P * a ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq hP, h4]
  have h5 : a ^ (-(1 / 4 : ℝ)) * a ^ ((1 : ℝ) / 4) = 1 := by
    rw [← Real.rpow_add ha]; norm_num
  have h6 : √76 ≤ 9 := by
    rw [show (9 : ℝ) = √81 by rw [show (81 : ℝ) = 9 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have h7 : 0 ≤ a ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg ha.le _
  calc a ^ (-(1 / 4 : ℝ)) * √J ≤ a ^ (-(1 / 4 : ℝ)) * (√76 * P * a ^ ((1 : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_left (h1.trans h2.le) h7
    _ = √76 * P * (a ^ (-(1 / 4 : ℝ)) * a ^ ((1 : ℝ) / 4)) := by ring
    _ = √76 * P := by rw [h5, mul_one]
    _ ≤ 9 * P := mul_le_mul_of_nonneg_right h6 hP

/-- `2a∫_0^∞e^{-ax²/2} = √(2πa) ≤ 3√a`. -/
lemma two_a_mass_le {a : ℝ} (ha : 0 < a) : 2 * a * √(π / (2 * a)) ≤ 3 * √a := by
  have h0 : 0 ≤ 2 * a * √(π / (2 * a)) := by positivity
  have h1 : 0 ≤ 3 * √a := by positivity
  have hsq : (2 * a * √(π / (2 * a))) ^ 2 = 2 * π * a := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp
  have h2 : (3 * √a) ^ 2 = 9 * a := by rw [mul_pow, Real.sq_sqrt ha.le]; norm_num
  have : (2 * a * √(π / (2 * a))) ^ 2 ≤ (3 * √a) ^ 2 := by
    rw [hsq, h2]; nlinarith [Real.pi_lt_four]
  exact (pow_le_pow_iff_left₀ h0 h1 two_ne_zero).mp this

/-- `M log P ≤ P/2` once `P ≥ 16M²`. -/
lemma log_mul_le_half {M P : ℝ} (hM : 0 < M) (hP : 16 * M ^ 2 ≤ P) : M * log P ≤ P / 2 := by
  have hP0 : 0 < P := by nlinarith
  have hs : log P ≤ 2 * √P := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hP0)
    rw [Real.log_sqrt hP0.le] at h1
    linarith
  have h4 : 4 * M ≤ √P := (Real.le_sqrt (by positivity) hP0.le).mpr (by nlinarith)
  have hsP := Real.mul_self_sqrt hP0.le
  have hs0 := Real.sqrt_nonneg P
  nlinarith

/-- The `ε`-arithmetic of the pin normalisation. -/
lemma pin_eps_arith {K₁ T u c β ε : ℝ} (hK : 0 ≤ K₁) (hT : 0 < T) (hc : 0 ≤ c) (hβ : 0 < β)
    (hε : 0 < ε) (hu : u ≤ ε / (2 * T * (K₁ + 1))) (hβc : 2 * (K₁ + 1) * c / ε ≤ β) :
    K₁ * (T * u + c / β) ≤ ε := by
  have hK1 : 0 < K₁ + 1 := by linarith
  have h1 : T * u ≤ ε / (2 * (K₁ + 1)) := by
    calc T * u ≤ T * (ε / (2 * T * (K₁ + 1))) := mul_le_mul_of_nonneg_left hu hT.le
      _ = ε / (2 * (K₁ + 1)) := by field_simp
  have h2 : c / β ≤ ε / (2 * (K₁ + 1)) := by
    rw [div_le_div_iff₀ hβ (by positivity)]
    have := (div_le_iff₀ hε).mp hβc
    nlinarith
  have h3 : K₁ * (ε / (2 * (K₁ + 1))) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  calc K₁ * (T * u + c / β) ≤ K₁ * (ε / (2 * (K₁ + 1)) + ε / (2 * (K₁ + 1))) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) hK
    _ = 2 * (K₁ * (ε / (2 * (K₁ + 1)))) := by ring
    _ ≤ ε := by linarith

/-- **The source bound `‖C_r‖_{H → X} ≤ CP`**, abstractly: `C_rh = (-1, ν⁻¹)√E h` with
`E ≤ 73P²` and `ν ≥ 1/2` has `‖C_rh‖²_X ≤ 365P²‖h‖²_H`. -/
lemma source_row_bound {ν a P : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) {E : ℝ → ℝ}
    (hEc : ContinuousOn E (Ioi 0)) (hE0 : ∀ x, 0 < E x) (hEb : ∀ x ∈ Ioi (0 : ℝ), E x ≤ 73 * P ^ 2)
    (h : ℝ → ℝ) (hh : IntegrableOn (fun x => h x ^ 2 * gw a x) (Ioi 0)) :
    IntegrableOn (fun x => ((-√(E x) * h x) ^ 2 + (ν⁻¹ * √(E x) * h x) ^ 2) * gw a x) (Ioi 0) ∧
    ∫ x in Ioi 0, ((-√(E x) * h x) ^ 2 + (ν⁻¹ * √(E x) * h x) ^ 2) * gw a x ≤
      365 * P ^ 2 * ∫ x in Ioi 0, h x ^ 2 * gw a x := by
  have hν0 : 0 < ν := by linarith [hν.1]
  have hνi : ν⁻¹ ≤ 2 := (inv_le_comm₀ hν0 (by norm_num)).mpr (by linarith [hν.1])
  have hν2 : ν⁻¹ ^ 2 ≤ 4 := by
    have := pow_le_pow_left₀ (inv_nonneg.mpr hν0.le) hνi 2
    linarith
  have e : ∀ x, ((-√(E x) * h x) ^ 2 + (ν⁻¹ * √(E x) * h x) ^ 2) * gw a x =
      ((1 + ν⁻¹ ^ 2) * E x) * (h x ^ 2 * gw a x) := by
    intro x
    have hs : √(E x) ^ 2 = E x := Real.sq_sqrt (hE0 x).le
    calc ((-√(E x) * h x) ^ 2 + (ν⁻¹ * √(E x) * h x) ^ 2) * gw a x =
          (1 + ν⁻¹ ^ 2) * √(E x) ^ 2 * (h x ^ 2 * gw a x) := by ring
      _ = _ := by rw [hs]
  simp_rw [e]
  have hpt : ∀ x ∈ Ioi (0 : ℝ), (1 + ν⁻¹ ^ 2) * E x * (h x ^ 2 * gw a x) ≤
      365 * P ^ 2 * (h x ^ 2 * gw a x) := by
    intro x hx
    have h1 : (1 + ν⁻¹ ^ 2) * E x ≤ 365 * P ^ 2 := by
      have := hEb x hx
      have := (hE0 x).le
      nlinarith
    exact mul_le_mul_of_nonneg_right h1 (mul_nonneg (sq_nonneg _) (gw_pos a x).le)
  have hmeas : AEStronglyMeasurable (fun x => (1 + ν⁻¹ ^ 2) * E x) (volume.restrict (Ioi 0)) :=
    (continuousOn_const.mul hEc).aestronglyMeasurable measurableSet_Ioi
  have hint : IntegrableOn (fun x => (1 + ν⁻¹ ^ 2) * E x * (h x ^ 2 * gw a x)) (Ioi 0) := by
    refine Integrable.mono' (hh.const_mul (365 * P ^ 2)) (hmeas.mul hh.aestronglyMeasurable) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (hE0 x).le)
      (mul_nonneg (sq_nonneg _) (gw_pos a x).le))]
    exact hpt x hx
  refine ⟨hint, ?_⟩
  calc ∫ x in Ioi 0, (1 + ν⁻¹ ^ 2) * E x * (h x ^ 2 * gw a x)
      ≤ ∫ x in Ioi 0, 365 * P ^ 2 * (h x ^ 2 * gw a x) :=
        setIntegral_mono_on hint (hh.const_mul _) measurableSet_Ioi hpt
    _ = 365 * P ^ 2 * ∫ x in Ioi 0, h x ^ 2 * gw a x := integral_const_mul _ _

/-- **The pin normalisation, abstractly**: if on the pin `|c₀ + P(x - 1)| ≤ 1` the points are in
`(0, 2]`, `w'` is continuous and `|w'/P + ϑ'(η)| ≤ δ`, then
`|ℓ_raw F_a - 1| ≤ |d₀|⁻¹‖ω‖₁(2δ + (3 + |c₀|)/P)` for `(F_a)_v = -xw' - 2`. -/
lemma pin_normalisation {ω w' : ℝ → ℝ} {P δ : ℝ} (hP : 0 < P) (hω : Continuous ω)
    (hωs : ∀ η, 1 ≤ |η| → ω η = 0) (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0)
    (hpos : ∀ x, |innerC0 + P * (x - 1)| ≤ 1 → 0 < x ∧ x ≤ 2)
    (hcont : ∀ x, |innerC0 + P * (x - 1)| ≤ 1 → ContinuousAt w' x)
    (hslope : ∀ x, |innerC0 + P * (x - 1)| ≤ 1 →
      |w' x / P + -√(innerF (innerTheta (innerC0 + P * (x - 1))))| ≤ δ) :
    |pinRaw ω P (fun x => -(x * w' x) - 2) - 1| ≤
      |∫ η, ω η * deriv innerTheta η|⁻¹ * (∫ η, |ω η|) * (2 * δ + (3 + |innerC0|) / P) := by
  set d₀ := ∫ η, ω η * deriv innerTheta η with hd₀def
  have hD : ∀ x, |innerC0 + P * (x - 1)| ≤ 1 →
      |(fun x => -(x * w' x) - 2) x - P * deriv innerTheta (innerC0 + P * (x - 1))| ≤
        2 * (P * δ) + (3 + |innerC0|) := by
    intro x hη
    obtain ⟨hx0, hx2⟩ := hpos x hη
    simp only
    rw [deriv_innerTheta_eq]
    set t := fundY1 (innerC0 + P * (x - 1)) with ht
    have ht1 : |t| ≤ 1 := abs_fundY1_le_one _
    have hsl := hslope x hη
    have h1 : |w' x + P * t| ≤ P * δ := by
      have e : w' x + P * t = P * (w' x / P + t) := by field_simp
      rw [e, abs_mul, abs_of_pos hP]
      exact mul_le_mul_of_nonneg_left hsl hP.le
    have h2 : |P * (x - 1)| ≤ 1 + |innerC0| := by
      have e : P * (x - 1) = (innerC0 + P * (x - 1)) - innerC0 := by ring
      rw [e]; exact (abs_sub _ _).trans (by linarith)
    have e : -(x * w' x) - 2 - P * t = -(x * (w' x + P * t)) + P * (x - 1) * t - 2 := by ring
    rw [e]
    have h3 : |-(x * (w' x + P * t))| ≤ 2 * (P * δ) := by
      rw [abs_neg, abs_mul, abs_of_pos hx0]
      exact mul_le_mul hx2 h1 (abs_nonneg _) (by norm_num)
    have h4 : |P * (x - 1) * t| ≤ 1 + |innerC0| := by
      rw [abs_mul]
      calc |P * (x - 1)| * |t| ≤ (1 + |innerC0|) * 1 :=
            mul_le_mul h2 ht1 (abs_nonneg _) (by positivity)
        _ = 1 + |innerC0| := mul_one _
    calc |-(x * (w' x + P * t)) + P * (x - 1) * t - 2|
        ≤ |-(x * (w' x + P * t)) + P * (x - 1) * t| + |(2 : ℝ)| := abs_sub _ _
      _ ≤ |-(x * (w' x + P * t))| + |P * (x - 1) * t| + |(2 : ℝ)| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ ≤ 2 * (P * δ) + (1 + |innerC0|) + 2 := by
          rw [abs_two]; linarith
      _ = 2 * (P * δ) + (3 + |innerC0|) := by ring
  have hc := pin_raw_close (V := fun x => -(x * w' x) - 2) hP hω hωs (fun x h => (hpos x h).1)
    (fun x h => ((continuousAt_id.mul (hcont x h)).neg.sub continuousAt_const)) hD
  unfold pinRaw
  rw [← hd₀def]
  have e : d₀⁻¹ * (∫ x in Ioi 0, ω (innerC0 + P * (x - 1)) * (-(x * w' x) - 2)) - 1 =
      d₀⁻¹ * ((∫ x in Ioi 0, ω (innerC0 + P * (x - 1)) * (-(x * w' x) - 2)) - d₀) := by
    field_simp
  rw [e, abs_mul, abs_inv]
  have hW : 0 ≤ ∫ η, |ω η| := integral_nonneg fun η => abs_nonneg _
  calc |d₀|⁻¹ * |(∫ x in Ioi 0, ω (innerC0 + P * (x - 1)) * (-(x * w' x) - 2)) - d₀|
      ≤ |d₀|⁻¹ * ((2 * (P * δ) + (3 + |innerC0|)) * (∫ η, |ω η|) / P) :=
        mul_le_mul_of_nonneg_left hc (by positivity)
    _ = |d₀|⁻¹ * (∫ η, |ω η|) * (2 * δ + (3 + |innerC0|) / P) := by field_simp

/-- **The pin bound `|ℓ_raw U| ≤ |d₀|⁻¹‖ω‖₁ S/P`**. -/
lemma pinRaw_bound {ω V : ℝ → ℝ} {P S : ℝ} (hP : 0 < P) (hω : Continuous ω)
    (hωs : ∀ η, 1 ≤ |η| → ω η = 0) (hpos : ∀ x, |innerC0 + P * (x - 1)| ≤ 1 → 0 < x)
    (hS : ∀ x, |innerC0 + P * (x - 1)| ≤ 1 → |V x| ≤ S) :
    |pinRaw ω P V| ≤ |∫ η, ω η * deriv innerTheta η|⁻¹ * S * (∫ η, |ω η|) / P := by
  unfold pinRaw
  rw [abs_mul, abs_inv]
  have h := pin_raw_bound hP hω hωs hpos hS
  calc |∫ η, ω η * deriv innerTheta η|⁻¹ * |∫ x in Ioi 0, ω (innerC0 + P * (x - 1)) * V x|
      ≤ |∫ η, ω η * deriv innerTheta η|⁻¹ * (S * (∫ η, |ω η|) / P) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring


namespace AsmFacts

variable {β ν : ℝ} {y : V5}

/-- The cold tail is negligible: `2·10⁸P_*⁴/β⁶ ≤ P_*²`. -/
lemma cold_tail_le (F : AsmFacts K K' β ν y) :
    2 * 10 ^ 8 * Pstar y.2.2.2.1 ^ 4 / β ^ 6 ≤ Pstar y.2.2.2.1 ^ 2 := by
  set P := Pstar y.2.2.2.1 with hPdef
  have hP0 : 0 < P := F.Pb_pos
  have hβ0 := F.hβ
  have hZ := F.Z_ge
  have haZ := F.a_le_half_Z
  have hPβ := (abs_le.mp F.hPβ).2
  have hbig := F.hbig
  have hβa : β * y.2.2.2.1 ≤ β * (cutZ β / 2) := mul_le_mul_of_nonneg_left haZ hβ0.le
  have hβZ : β * 8 ≤ β * cutZ β := mul_le_mul_of_nonneg_left (by linarith) hβ0.le
  have hPZ : P ≤ β * cutZ β := by linarith
  have hZ1 : 1 ≤ cutZ β := by linarith
  have hZ27 : cutZ β ^ 2 ≤ cutZ β ^ 7 := pow_le_pow_right₀ hZ1 (by norm_num)
  have hP2 : P ^ 2 ≤ β ^ 2 * cutZ β ^ 2 := by
    calc P ^ 2 ≤ (β * cutZ β) ^ 2 := pow_le_pow_left₀ hP0.le hPZ 2
      _ = β ^ 2 * cutZ β ^ 2 := by ring
  have h1 : 2 * 10 ^ 28 * P ^ 2 ≤ β ^ 3 := by
    have h7 : β ^ 2 * cutZ β ^ 2 ≤ β ^ 2 * cutZ β ^ 7 := mul_le_mul_of_nonneg_left hZ27 (sq_nonneg β)
    have h8 : β ^ 2 * (2 * 10 ^ 28 * cutZ β ^ 7) ≤ β ^ 2 * β :=
      mul_le_mul_of_nonneg_left hbig (sq_nonneg β)
    have e1 : β ^ 2 * (2 * 10 ^ 28 * cutZ β ^ 7) = 2 * 10 ^ 28 * (β ^ 2 * cutZ β ^ 7) := by ring
    have e2 : β ^ 2 * β = β ^ 3 := by ring
    linarith
  have hβ1 : 1 ≤ β := by
    have := Real.add_one_le_exp (log β)
    rw [Real.exp_log hβ0] at this
    linarith [F.hlog]
  have h3 : β ^ 3 ≤ β ^ 6 := pow_le_pow_right₀ hβ1 (by norm_num)
  rw [div_le_iff₀ (by positivity)]
  have h4 : P ^ 2 * (2 * 10 ^ 28 * P ^ 2) ≤ P ^ 2 * β ^ 6 :=
    mul_le_mul_of_nonneg_left (h1.trans h3) (sq_nonneg P)
  have e : P ^ 2 * (2 * 10 ^ 28 * P ^ 2) = 2 * 10 ^ 28 * P ^ 4 := by ring
  have h5 : 0 ≤ P ^ 4 := by positivity
  linarith

set_option maxHeartbeats 4000000 in
/-- **The weighted component of `‖F_a‖_Y`**: `a^{-1/4}‖√E xf'‖_H ≤ 9P_*`, from the pointwise bound
`E(xf')² ≤ 25P_*²Ef + 2·10⁸P_*⁴/β⁶`, the exact reaction mass `∫_0^∞ mEf = 2aν∫_0^∞m = ν√(2πa)` and
`∫_0^∞ m = √(π/(2a)) ≤ 1`. -/
lemma hc_weighted (F : AsmFacts K K' β ν y) (G : RelFacts K K' β ν y)
    (hxf : ∀ x, 0 ≤ x → |x * asmF' K K' β ν y x| ≤ 30 * Pstar y.2.2.2.1 * (1 + x))
    (hmI : IntegrableOn (fun x => 1 / ν * exp (asmW K K' β ν y x) * asmF K K' β ν y x *
      gw y.2.2.2.1 x) (Ioi 0))
    (hm : ∫ x in Ioi 0, 1 / ν * exp (asmW K K' β ν y x) * asmF K K' β ν y x * gw y.2.2.2.1 x =
      2 * y.2.2.2.1 * ∫ x in Ioi 0, gw y.2.2.2.1 x) :
    IntegrableOn (fun x => (√(exp (asmW K K' β ν y x)) * -(x * asmF' K K' β ν y x)) ^ 2 *
      gw y.2.2.2.1 x) (Ioi 0) ∧
    y.2.2.2.1 ^ (-(1 / 4 : ℝ)) * √(∫ x in Ioi 0, (√(exp (asmW K K' β ν y x)) *
      -(x * asmF' K K' β ν y x)) ^ 2 * gw y.2.2.2.1 x) ≤ 9 * Pstar y.2.2.2.1 := by
  set P := Pstar y.2.2.2.1 with hPdef
  set a := y.2.2.2.1 with hadef
  have hP0 : 0 < P := F.Pb_pos
  have ha0 : 0 < a := by linarith [F.ha]
  have hν0 : 0 < ν := by linarith [F.hν.1]
  have hν1 : ν ≤ 1 := F.hν.2
  have hβ0 := F.hβ
  set C₂ := 2 * 10 ^ 8 * P ^ 4 / β ^ 6 with hC₂
  have hC₂0 : 0 ≤ C₂ := by positivity
  have hC₂P : C₂ ≤ P ^ 2 := F.cold_tail_le
  have e1 : ∀ x, (√(exp (asmW K K' β ν y x)) * -(x * asmF' K K' β ν y x)) ^ 2 * gw a x =
      exp (asmW K K' β ν y x) * (x * asmF' K K' β ν y x) ^ 2 * gw a x := by
    intro x; rw [mul_pow, Real.sq_sqrt (exp_pos _).le, neg_sq]
  have hgI : IntegrableOn (fun x => 25 * P ^ 2 * ν *
      (1 / ν * exp (asmW K K' β ν y x) * asmF K K' β ν y x * gw a x) + C₂ * gw a x) (Ioi 0) :=
    (hmI.const_mul (25 * P ^ 2 * ν)).add ((integrableOn_gw ha0).const_mul C₂)
  have hpt : ∀ x ∈ Ioi (0 : ℝ),
      (√(exp (asmW K K' β ν y x)) * -(x * asmF' K K' β ν y x)) ^ 2 * gw a x ≤
        25 * P ^ 2 * ν * (1 / ν * exp (asmW K K' β ν y x) * asmF K K' β ν y x * gw a x) +
          C₂ * gw a x := by
    intro x hx
    rw [e1]
    have h : exp (asmW K K' β ν y x) * (x * asmF' K K' β ν y x) ^ 2 ≤
        25 * P ^ 2 * (exp (asmW K K' β ν y x) * asmF K K' β ν y x) + C₂ :=
      F.Fa_weight_pointwise G hxf hx
    have hm0 := (gw_pos a x).le
    have h2 := mul_le_mul_of_nonneg_right h hm0
    have e2 : 25 * P ^ 2 * ν * (1 / ν * exp (asmW K K' β ν y x) * asmF K K' β ν y x * gw a x) =
        25 * P ^ 2 * (exp (asmW K K' β ν y x) * asmF K K' β ν y x) * gw a x := by
      field_simp
    rw [e2]
    have e3 : (25 * P ^ 2 * (exp (asmW K K' β ν y x) * asmF K K' β ν y x) + C₂) * gw a x =
        25 * P ^ 2 * (exp (asmW K K' β ν y x) * asmF K K' β ν y x) * gw a x + C₂ * gw a x := by
      ring
    linarith
  have hcont : ContinuousOn (fun x => (√(exp (asmW K K' β ν y x)) *
      -(x * asmF' K K' β ν y x)) ^ 2 * gw a x) (Ioi 0) := by
    intro x hx
    have hode := F.ode x (le_of_lt hx)
    have hw := hode.2.2.1.continuousAt
    have hf' := hode.2.1.continuousAt
    apply ContinuousAt.continuousWithinAt
    exact (((Real.continuous_sqrt.continuousAt.comp (Real.continuous_exp.continuousAt.comp hw)).mul
      ((continuousAt_id.mul hf').neg)).pow 2).mul (continuous_gw a).continuousAt
  have hint : IntegrableOn (fun x => (√(exp (asmW K K' β ν y x)) *
      -(x * asmF' K K' β ν y x)) ^ 2 * gw a x) (Ioi 0) := by
    refine Integrable.mono' hgI (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a x).le)]
    exact hpt x hx
  refine ⟨hint, ?_⟩
  apply rpow_quarter_bound ha0 hP0.le
  have hJ := setIntegral_mono_on hint hgI measurableSet_Ioi hpt
  have hgint : ∫ x in Ioi 0, (25 * P ^ 2 * ν *
      (1 / ν * exp (asmW K K' β ν y x) * asmF K K' β ν y x * gw a x) + C₂ * gw a x) =
      25 * P ^ 2 * ν * (2 * a * ∫ x in Ioi 0, gw a x) + C₂ * ∫ x in Ioi 0, gw a x := by
    rw [integral_add (hmI.const_mul _) ((integrableOn_gw ha0).const_mul C₂), integral_const_mul,
      integral_const_mul, hm]
  rw [hgint, integral_gw_Ioi ha0] at hJ
  have hI0 : 0 ≤ √(π / (2 * a)) := Real.sqrt_nonneg _
  have hI1 : √(π / (2 * a)) ≤ 1 := by
    rw [Real.sqrt_le_one, div_le_one (by positivity)]; linarith [Real.pi_lt_four, F.ha]
  have h2a := two_a_mass_le ha0
  have hsa : 1 ≤ √a := by rw [Real.one_le_sqrt]; linarith [F.ha]
  have h1 : 25 * P ^ 2 * ν * (2 * a * √(π / (2 * a))) ≤ 75 * P ^ 2 * √a := by
    have h0 : 0 ≤ 2 * a * √(π / (2 * a)) := by positivity
    have hνa : ν * (2 * a * √(π / (2 * a))) ≤ 3 * √a := by
      have := mul_le_mul_of_nonneg_right hν1 h0
      linarith
    have := mul_le_mul_of_nonneg_left hνa (by positivity : (0 : ℝ) ≤ 25 * P ^ 2)
    have e : 25 * P ^ 2 * ν * (2 * a * √(π / (2 * a))) =
        25 * P ^ 2 * (ν * (2 * a * √(π / (2 * a)))) := by ring
    linarith
  have h2 : C₂ * √(π / (2 * a)) ≤ P ^ 2 * √a := by
    calc C₂ * √(π / (2 * a)) ≤ P ^ 2 * 1 := mul_le_mul hC₂P hI1 hI0 (sq_nonneg _)
      _ ≤ P ^ 2 * √a := mul_le_mul_of_nonneg_left hsa (sq_nonneg _)
  linarith


set_option maxHeartbeats 4000000 in
/-- **Lemma `highv4:coefficients` at an assembled profile**: from the regional facts, the
geometric column bounds, the coefficient bound, the pin slopes and the exact reaction mass. -/
lemma hc_main (F : AsmFacts K K' β ν y) (G : RelFacts K K' β ν y) {ω : ℝ → ℝ}
    (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) {M ε δ C : ℝ} (hM : 0 < M) (hε : 0 < ε)
    (hC : 400 + 2 * (|∫ η, ω η * deriv innerTheta η|⁻¹ * ∫ η, |ω η|) ≤ C)
    (hxf : ∀ x, 0 ≤ x → |x * asmF' K K' β ν y x| ≤ 30 * Pstar y.2.2.2.1 * (1 + x) ∧
      |x * asmW' K K' β ν y x + 2| ≤ 30 * Pstar y.2.2.2.1 * (1 + x))
    (hco : ∀ ξ, 0 ≤ ξ → exp (asmW K K' β ν y ξ) + exp (asmW K K' β ν y ξ) * asmF K K' β ν y ξ +
      mMu K ν y.2.2.2.1 y.2.2.1 ≤ 73 * Pstar y.2.2.2.1 ^ 2)
    (hpin : ∀ ξ, |innerC0 + Pstar y.2.2.2.1 * (ξ - 1)| ≤ 1 →
      aEll β y < ξ ∧ ξ ≤ aR β y ∧
      |asmF' K K' β ν y ξ / Pstar y.2.2.2.1 -
          -√(innerF (innerTheta (innerC0 + Pstar y.2.2.2.1 * (ξ - 1))))| +
        |asmW' K K' β ν y ξ / Pstar y.2.2.2.1 +
          -√(innerF (innerTheta (innerC0 + Pstar y.2.2.2.1 * (ξ - 1))))| ≤ δ)
    (hmI : IntegrableOn (fun x => 1 / ν * exp (asmW K K' β ν y x) * asmF K K' β ν y x *
      gw y.2.2.2.1 x) (Ioi 0))
    (hm : ∫ x in Ioi 0, 1 / ν * exp (asmW K K' β ν y x) * asmF K K' β ν y x * gw y.2.2.2.1 x =
      2 * y.2.2.2.1 * ∫ x in Ioi 0, gw y.2.2.2.1 x)
    (hPM1 : 1 ≤ M * log (Pstar y.2.2.2.1))
    (hPM2 : 16 * M ^ 2 + 2 * |innerC0| ≤ Pstar y.2.2.2.1)
    (hclose : |∫ η, ω η * deriv innerTheta η|⁻¹ * (∫ η, |ω η|) *
      (2 * δ + (3 + |innerC0|) / Pstar y.2.2.2.1) ≤ min ε (1 / 2)) :
    (∀ x x', 0 ≤ x → 0 ≤ x' →
      |exp (asmW K K' β ν y x)| + |exp (asmW K K' β ν y x') * asmF K K' β ν y x'| +
        mMu K ν y.2.2.2.1 y.2.2.1 ≤ C * Pstar y.2.2.2.1 ^ 2) ∧
    (∀ h : ℝ → ℝ, IntegrableOn (fun x => h x ^ 2 * gw y.2.2.2.1 x) (Ioi 0) →
      IntegrableOn (fun x => ((-√(exp (asmW K K' β ν y x)) * h x) ^ 2 +
          (ν⁻¹ * √(exp (asmW K K' β ν y x)) * h x) ^ 2) * gw y.2.2.2.1 x) (Ioi 0) ∧
      ∫ x in Ioi 0, ((-√(exp (asmW K K' β ν y x)) * h x) ^ 2 +
          (ν⁻¹ * √(exp (asmW K K' β ν y x)) * h x) ^ 2) * gw y.2.2.2.1 x ≤
        (C * Pstar y.2.2.2.1) ^ 2 * ∫ x in Ioi 0, h x ^ 2 * gw y.2.2.2.1 x) ∧
    (∀ x, |innerC0 + Pstar y.2.2.2.1 * (x - 1)| ≤ 1 →
      0 < x ∧ |innerC0 + Pstar y.2.2.2.1 * (x - 1)| ≤ M * log (Pstar y.2.2.2.1)) ∧
    pinRaw ω (Pstar y.2.2.2.1) (fun x => -(x * asmW' K K' β ν y x) - 2) ≠ 0 ∧
    |pinRaw ω (Pstar y.2.2.2.1) (fun x => -(x * asmW' K K' β ν y x) - 2) - 1| ≤ ε ∧
    (∀ (V : ℝ → ℝ) (S : ℝ), (∀ x, 0 ≤ x →
        |innerC0 + Pstar y.2.2.2.1 * (x - 1)| ≤ M * log (Pstar y.2.2.2.1) → |V x| ≤ S) →
      |pinRaw ω (Pstar y.2.2.2.1) V /
          pinRaw ω (Pstar y.2.2.2.1) (fun x => -(x * asmW' K K' β ν y x) - 2)| ≤
        C * S / Pstar y.2.2.2.1) ∧
    (∀ x, 0 ≤ x → |innerC0 + Pstar y.2.2.2.1 * (x - 1)| ≤ M * log (Pstar y.2.2.2.1) →
      |-(x * asmF' K K' β ν y x)| ≤ C * Pstar y.2.2.2.1 ∧
      |-(x * asmW' K K' β ν y x) - 2| ≤ C * Pstar y.2.2.2.1) ∧
    IntegrableOn (fun x => (√(exp (asmW K K' β ν y x)) * -(x * asmF' K K' β ν y x)) ^ 2 *
      gw y.2.2.2.1 x) (Ioi 0) ∧
    y.2.2.2.1 ^ (-(1 / 4 : ℝ)) * √(∫ x in Ioi 0, (√(exp (asmW K K' β ν y x)) *
      -(x * asmF' K K' β ν y x)) ^ 2 * gw y.2.2.2.1 x) ≤ C * Pstar y.2.2.2.1 := by
  set P := Pstar y.2.2.2.1 with hPdef
  have hP0 : 0 < P := F.Pb_pos
  have hK₁0 : 0 ≤ |∫ η, ω η * deriv innerTheta η|⁻¹ * ∫ η, |ω η| :=
    mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (integral_nonneg fun η => abs_nonneg _)
  have hC400 : 400 ≤ C := by linarith
  have hμ0 := F.hμ.1
  -- the pin lies in `(ℓ, R] ⊆ (1/2, 2)`
  have hpinpos : ∀ x, |innerC0 + P * (x - 1)| ≤ 1 → 0 < x ∧ x ≤ 2 := by
    intro x hx
    obtain ⟨h1, h2, -⟩ := hpin x hx
    exact ⟨by linarith [F.hℓ0], by linarith [F.hR2]⟩
  have hw' : ∀ x, |innerC0 + P * (x - 1)| ≤ 1 →
      |asmW' K K' β ν y x / P + -√(innerF (innerTheta (innerC0 + P * (x - 1))))| ≤ δ := by
    intro x hx
    obtain ⟨-, -, h⟩ := hpin x hx
    have := abs_nonneg (asmF' K K' β ν y x / P -
      -√(innerF (innerTheta (innerC0 + P * (x - 1)))))
    linarith
  have hnorm := pin_normalisation (w' := asmW' K K' β ν y) hP0 hω hωs hd₀ hpinpos
    (fun x hx => (F.ode x (hpinpos x hx).1.le).2.2.2.continuousAt) hw'
  have hclose' := hnorm.trans hclose
  have hcε : |pinRaw ω P (fun x => -(x * asmW' K K' β ν y x) - 2) - 1| ≤ ε :=
    hclose'.trans (min_le_left _ _)
  have hc12 : |pinRaw ω P (fun x => -(x * asmW' K K' β ν y x) - 2) - 1| ≤ 1 / 2 :=
    hclose'.trans (min_le_right _ _)
  have hpin12 : 1 / 2 ≤ pinRaw ω P (fun x => -(x * asmW' K K' β ν y x) - 2) := by
    have := (abs_le.mp hc12).1; linarith
  -- the pin point `x₀ = 1 - c₀/P`
  have hx₀ : innerC0 + P * (1 - innerC0 / P - 1) = 0 := by field_simp; ring
  have hlogP0 : 0 ≤ M * log P := by linarith
  refine ⟨?_, ?_, ?_, ?_, hcε, ?_, ?_, ?_⟩
  · -- the coefficient bounds
    intro x x' hx hx'
    have h1 := hco x hx
    have h2 := hco x' hx'
    have hf := F.fpos x hx
    have hf' := F.fpos x' hx'
    have hE := exp_pos (asmW K K' β ν y x)
    have hE' := exp_pos (asmW K K' β ν y x')
    have hEf := mul_pos hE hf
    rw [abs_of_pos hE, abs_of_pos (mul_pos hE' hf')]
    have h3 : 146 * P ^ 2 ≤ C * P ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg P)
    linarith
  · -- `‖C_r‖_{H → X} ≤ CP`
    intro h hh
    have hEc : ContinuousOn (fun x => exp (asmW K K' β ν y x)) (Ioi 0) := fun x hx =>
      (Real.continuous_exp.continuousAt.comp
        (F.ode x (le_of_lt hx)).2.2.1.continuousAt).continuousWithinAt
    have hEb : ∀ x ∈ Ioi (0 : ℝ), exp (asmW K K' β ν y x) ≤ 73 * P ^ 2 := by
      intro x hx
      have h1 := hco x (le_of_lt hx)
      have := mul_pos (exp_pos (asmW K K' β ν y x)) (F.fpos x (le_of_lt hx))
      linarith
    obtain ⟨hi, hb⟩ := source_row_bound F.hν hEc (fun x => exp_pos _) hEb h hh
    refine ⟨hi, hb.trans ?_⟩
    have hI0 : 0 ≤ ∫ x in Ioi 0, h x ^ 2 * gw y.2.2.2.1 x :=
      setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (gw_pos _ x).le
    have h3 : 365 * P ^ 2 ≤ (C * P) ^ 2 := by
      have : (365 : ℝ) ≤ C ^ 2 := by nlinarith
      have e : (C * P) ^ 2 = C ^ 2 * P ^ 2 := by ring
      rw [e]; exact mul_le_mul_of_nonneg_right this (sq_nonneg P)
    exact mul_le_mul_of_nonneg_right h3 hI0
  · -- the pin lies in `I_M`
    intro x hx
    exact ⟨(hpinpos x hx).1, hx.trans hPM1⟩
  · -- `ℓ_raw F_a ≠ 0`
    linarith
  · -- `|ℓU| ≤ CP⁻¹ sup_{I_M}|U|`
    intro V S hVS
    have hS : ∀ x, |innerC0 + P * (x - 1)| ≤ 1 → |V x| ≤ S := fun x hx =>
      hVS x (hpinpos x hx).1.le (hx.trans hPM1)
    have hS0 : 0 ≤ S := by
      have h0 : |innerC0 + P * (1 - innerC0 / P - 1)| ≤ 1 := by rw [hx₀, abs_zero]; norm_num
      exact (abs_nonneg _).trans (hS _ h0)
    have hb := pinRaw_bound hP0 hω hωs (fun x hx => (hpinpos x hx).1) hS
    have hpos12 : 0 < pinRaw ω P (fun x => -(x * asmW' K K' β ν y x) - 2) := by linarith
    rw [abs_div, abs_of_pos hpos12, div_le_iff₀ hpos12]
    have hCS : 0 ≤ C * S / P := by positivity
    have e : |∫ η, ω η * deriv innerTheta η|⁻¹ * S * (∫ η, |ω η|) / P =
        (|∫ η, ω η * deriv innerTheta η|⁻¹ * ∫ η, |ω η|) * (S / P) := by ring
    have h1 : (|∫ η, ω η * deriv innerTheta η|⁻¹ * ∫ η, |ω η|) * (S / P) ≤ C * S / P * (1 / 2) := by
      have e2 : C * S / P * (1 / 2) = (C / 2) * (S / P) := by ring
      rw [e2]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : C * S / P * (1 / 2) ≤
        C * S / P * pinRaw ω P (fun x => -(x * asmW' K K' β ν y x) - 2) :=
      mul_le_mul_of_nonneg_left hpin12 hCS
    linarith
  · -- the sup of `F_a` on `I_M`
    intro x hx hη
    have hMl := log_mul_le_half hM (by linarith [abs_nonneg innerC0] : 16 * M ^ 2 ≤ P)
    have hc0 : |innerC0| ≤ P / 2 := by nlinarith [sq_nonneg M]
    have hx2 : x ≤ 2 := by
      have h1 := (abs_le.mp hη).2
      have h2 := neg_abs_le innerC0
      have h3 : P * (x - 1) ≤ P * 1 := by linarith
      have := le_of_mul_le_mul_left h3 hP0
      linarith
    obtain ⟨h1, h2⟩ := hxf x hx
    have h90 : 30 * P * (1 + x) ≤ C * P := by nlinarith
    refine ⟨by rw [abs_neg]; linarith, ?_⟩
    have e : -(x * asmW' K K' β ν y x) - 2 = -(x * asmW' K K' β ν y x + 2) := by ring
    rw [e, abs_neg]; linarith
  · -- the weighted component
    obtain ⟨hi, hb⟩ := F.hc_weighted G (fun x hx => (hxf x hx).1) hmI hm
    refine ⟨hi, hb.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (by linarith) hP0.le

end AsmFacts


set_option maxHeartbeats 4000000 in
/-- **Lemma `highv4:coefficients` for the constructed family**: for any continuous `ω` vanishing
for `|η| ≥ 1` with `d₀ = ∫ωϑ' ≠ 0` and any `M > 0`, there is `C` such that for every `ε > 0`, for
all sufficiently large `β`, uniformly in `ν ∈ [1/2, 1]`, at the matching zero (`P = P_*(a)`,
`E = e^w`, `L = ν⁻¹`, `H = L²((0, ∞), e^{-ax²/2}dx)`, `η = c₀ + P(x - 1)`,
`I_M = {|η| ≤ M log P}`, `F_a = (-xf', -xw' - 2)`, `ℓ_raw = pinRaw ω P`, `ℓ = ℓ_raw/ℓ_raw F_a`):
`‖E‖_∞ + ‖Ef‖_∞ + μ ≤ CP²`; `‖C_rh‖_X ≤ CP‖h‖_H` for `C_rh = (-1, L)√E h`; the pin lies in
`I_M`; `ℓ_raw F_a ≠ 0` with `|ℓ_raw F_a - 1| ≤ ε` (so `ℓ` is well defined and `ℓF_a = 1`);
`|ℓU| ≤ CP⁻¹ sup_{I_M}|U_v|`; and `‖F_a‖_Y ≤ CP`: `sup_{I_M}|F_a| ≤ CP` and
`a^{-1/4}‖√E (F_a)_u‖_H ≤ CP`. -/
theorem highv4_coefficients_family (hF : ColdFamily K K') {ω : ℝ → ℝ} (hω : Continuous ω)
    (hωs : ∀ η, 1 ≤ |η| → ω η = 0) (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) {M : ℝ}
    (hM : 0 < M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε > 0, ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      (∀ x x', 0 ≤ x → 0 ≤ x' →
        |exp (asmW K K' β ν (mZero K K' β ν) x)| +
          |exp (asmW K K' β ν (mZero K K' β ν) x') * asmF K K' β ν (mZero K K' β ν) x'| +
          mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ≤
        C * Pstar (mZero K K' β ν).2.2.2.1 ^ 2) ∧
      (∀ h : ℝ → ℝ, IntegrableOn (fun x => h x ^ 2 * gw (mZero K K' β ν).2.2.2.1 x) (Ioi 0) →
        IntegrableOn (fun x => ((-√(exp (asmW K K' β ν (mZero K K' β ν) x)) * h x) ^ 2 +
            (ν⁻¹ * √(exp (asmW K K' β ν (mZero K K' β ν) x)) * h x) ^ 2) *
            gw (mZero K K' β ν).2.2.2.1 x) (Ioi 0) ∧
        ∫ x in Ioi 0, ((-√(exp (asmW K K' β ν (mZero K K' β ν) x)) * h x) ^ 2 +
            (ν⁻¹ * √(exp (asmW K K' β ν (mZero K K' β ν) x)) * h x) ^ 2) *
            gw (mZero K K' β ν).2.2.2.1 x ≤
          (C * Pstar (mZero K K' β ν).2.2.2.1) ^ 2 *
            ∫ x in Ioi 0, h x ^ 2 * gw (mZero K K' β ν).2.2.2.1 x) ∧
      (∀ x, |innerC0 + Pstar (mZero K K' β ν).2.2.2.1 * (x - 1)| ≤ 1 →
        0 < x ∧ |innerC0 + Pstar (mZero K K' β ν).2.2.2.1 * (x - 1)| ≤
          M * log (Pstar (mZero K K' β ν).2.2.2.1)) ∧
      pinRaw ω (Pstar (mZero K K' β ν).2.2.2.1)
          (fun x => -(x * asmW' K K' β ν (mZero K K' β ν) x) - 2) ≠ 0 ∧
      |pinRaw ω (Pstar (mZero K K' β ν).2.2.2.1)
          (fun x => -(x * asmW' K K' β ν (mZero K K' β ν) x) - 2) - 1| ≤ ε ∧
      (∀ (V : ℝ → ℝ) (S : ℝ), (∀ x, 0 ≤ x →
          |innerC0 + Pstar (mZero K K' β ν).2.2.2.1 * (x - 1)| ≤
            M * log (Pstar (mZero K K' β ν).2.2.2.1) → |V x| ≤ S) →
        |pinRaw ω (Pstar (mZero K K' β ν).2.2.2.1) V /
            pinRaw ω (Pstar (mZero K K' β ν).2.2.2.1)
              (fun x => -(x * asmW' K K' β ν (mZero K K' β ν) x) - 2)| ≤
          C * S / Pstar (mZero K K' β ν).2.2.2.1) ∧
      (∀ x, 0 ≤ x → |innerC0 + Pstar (mZero K K' β ν).2.2.2.1 * (x - 1)| ≤
          M * log (Pstar (mZero K K' β ν).2.2.2.1) →
        |-(x * asmF' K K' β ν (mZero K K' β ν) x)| ≤ C * Pstar (mZero K K' β ν).2.2.2.1 ∧
        |-(x * asmW' K K' β ν (mZero K K' β ν) x) - 2| ≤
          C * Pstar (mZero K K' β ν).2.2.2.1) ∧
      IntegrableOn (fun x => (√(exp (asmW K K' β ν (mZero K K' β ν) x)) *
          -(x * asmF' K K' β ν (mZero K K' β ν) x)) ^ 2 * gw (mZero K K' β ν).2.2.2.1 x)
        (Ioi 0) ∧
      (mZero K K' β ν).2.2.2.1 ^ (-(1 / 4 : ℝ)) *
          √(∫ x in Ioi 0, (√(exp (asmW K K' β ν (mZero K K' β ν) x)) *
            -(x * asmF' K K' β ν (mZero K K' β ν) x)) ^ 2 * gw (mZero K K' β ν).2.2.2.1 x) ≤
        C * Pstar (mZero K K' β ν).2.2.2.1 := by
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βR, hR⟩ := rel_facts hF
  obtain ⟨CA, -, βA, hA⟩ := Fa_family hF
  obtain ⟨βH, hH⟩ := high_coefficients_family hF
  obtain ⟨βM, hMass⟩ := reaction_mass_family hF
  set K₁ := |∫ η, ω η * deriv innerTheta η|⁻¹ * ∫ η, |ω η| with hK₁
  have hK₁0 : 0 ≤ K₁ :=
    mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (integral_nonneg fun η => abs_nonneg _)
  refine ⟨400 + 2 * K₁, by positivity, fun ε hε => ?_⟩
  set ε' := min ε (1 / 2) with hε'
  have hε'0 : 0 < ε' := lt_min hε (by norm_num)
  have hT : (0 : ℝ) < 1728 * 10 ^ 34 := by norm_num
  have htend := Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero
  obtain ⟨βu, hβu⟩ := eventually_atTop.mp ((tendsto_order.1 htend).2
    (ε' / (2 * (1728 * 10 ^ 34) * (K₁ + 1))) (by positivity))
  refine ⟨max (max (max βZ βR) (max βA βH)) (max (max βM βu) (max (exp (1 / M))
    (max (16 * M ^ 2 + 2 * |innerC0|) (2 * (K₁ + 1) * (3 + |innerC0|) / ε' + 1)))),
    fun β hβ ν hν => ?_⟩
  have hβZ : βZ ≤ β := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hβ
  have hβR : βR ≤ β := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hβ
  have hβA : βA ≤ β := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) hβ
  have hβH : βH ≤ β := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) hβ
  have hβM : βM ≤ β := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_right _ _))) hβ
  have hβU : βu ≤ β := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_max_right _ _))) hβ
  have hβe : exp (1 / M) ≤ β := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _))) hβ
  have hβ16 : 16 * M ^ 2 + 2 * |innerC0| ≤ β := le_trans (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hβ
  have hβc : 2 * (K₁ + 1) * (3 + |innerC0|) / ε' + 1 ≤ β := le_trans (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hβ
  obtain ⟨hy, hy0⟩ := hZ β hβZ ν hν
  obtain ⟨F, G⟩ := hR β hβR ν hν _ hy hy0
  obtain ⟨hxf, -, -⟩ := hA β hβA ν hν
  obtain ⟨hco, hεZ, hpin⟩ := hH β hβH ν hν
  obtain ⟨hmI, hm, -⟩ := hMass β hβM ν hν
  have hβ0 : 0 < β := F.hβ
  have hP0 : 0 < Pstar (mZero K K' β ν).2.2.2.1 := F.Pb_pos
  have hPβ : β ≤ Pstar (mZero K K' β ν).2.2.2.1 := by
    have h1 := (abs_le.mp F.hPβ).1
    have h2 : β * 50000 ≤ β * (mZero K K' β ν).2.2.2.1 :=
      mul_le_mul_of_nonneg_left F.ha hβ0.le
    linarith
  have hPM1 : 1 ≤ M * log (Pstar (mZero K K' β ν).2.2.2.1) := by
    have h1 : 1 / M ≤ log β := by
      rw [← Real.exp_le_exp, Real.exp_log hβ0]; exact hβe
    have h2 : log β ≤ log (Pstar (mZero K K' β ν).2.2.2.1) := Real.log_le_log hβ0 hPβ
    have h3 : M * (1 / M) = 1 := by field_simp
    have := mul_le_mul_of_nonneg_left (h1.trans h2) hM.le
    linarith
  have hclose : K₁ * (2 * (2 * 10 ^ 34 * asmEps K K' β ν * cutZ β) +
      (3 + |innerC0|) / Pstar (mZero K K' β ν).2.2.2.1) ≤ ε' := by
    have hu := hβu β hβU
    rw [one_mul, add_zero] at hu
    have h1 : 2 * (2 * 10 ^ 34 * asmEps K K' β ν * cutZ β) ≤
        1728 * 10 ^ 34 * (log β ^ 3 / β) := by
      have e : 1728 * 10 ^ 34 * (log β ^ 3 / β) = 8 * 10 ^ 34 * (cutZ β ^ 3 / β) := by
        unfold cutZ; ring
      have e2 : 2 * (2 * 10 ^ 34 * asmEps K K' β ν * cutZ β) =
          4 * 10 ^ 34 * (asmEps K K' β ν * cutZ β) := by ring
      have e3 : 2 * cutZ β ^ 3 / β = 2 * (cutZ β ^ 3 / β) := by ring
      rw [e, e2]; rw [e3] at hεZ; linarith
    have h2 : (3 + |innerC0|) / Pstar (mZero K K' β ν).2.2.2.1 ≤ (3 + |innerC0|) / β :=
      div_le_div_of_nonneg_left (by positivity) hβ0 hPβ
    have h3 := pin_eps_arith (T := 1728 * 10 ^ 34) (u := log β ^ 3 / β) (c := 3 + |innerC0|)
      hK₁0 hT (by positivity) hβ0 hε'0 hu.le (by linarith)
    calc K₁ * (2 * (2 * 10 ^ 34 * asmEps K K' β ν * cutZ β) +
          (3 + |innerC0|) / Pstar (mZero K K' β ν).2.2.2.1)
        ≤ K₁ * (1728 * 10 ^ 34 * (log β ^ 3 / β) + (3 + |innerC0|) / β) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) hK₁0
      _ ≤ ε' := h3
  exact F.hc_main G hω hωs hd₀ hM hε le_rfl hxf hco hpin hmI hm hPM1 (hβ16.trans hPβ) hclose

end ThermoBlowup
