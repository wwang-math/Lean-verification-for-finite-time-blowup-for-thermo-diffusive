/-
Copyright (c) 2026. All rights reserved.

# Track K, File 2: Bounded Mixed Reaction Factor (`mixedreactv4:bounded`)

This file proves **Corollary `mixedreactv4:bounded`** (*A bounded mixed reaction factor with a
negligible remainder*, paper lines 20210–20312) **unconditionally for the constructed family**
(`hF : ColdFamily K K'`), with zero external hypotheses.

Specifically, for every prescribed `A > 0`, there exist `β₁ > 0` and an explicit constant `C > 0`
such that for every `ν ∈ [1/2, 1]` and every pair of logarithmic profile parameters `s, t` with
`β_s = exp s ≥ β₁`, `β_t = exp t ≥ β₁`, and `|a_t - a_s| ≤ 1` (`δ = |t - s|`):
1. There exist bounded operators `B_{t,s} : X_s² →L[ℂ] X_s` and `T_{t,s} : X_s² →L[ℂ] X_s²`
   (defined via explicit bounded measurable multipliers `b₁, b₂, τ` on `ℝ`) with
   `‖B_{t,s}‖ ≤ C * a_s ^ 2 * P_s * δ` and `‖T_{t,s}‖ ≤ P_s ^ (-A) * δ`.
2. On the common free oscillator domain `(ouDomain ha_s).prod (ouDomain ha_s)` realized in the
   single space `X_s²`, with `L_{t;s} w = Pr_t.L ha_s hν1 hν2 w - (a_t - a_s) • dilProd ha_s w`
   and `D = -dilProd ha_s`:
   `L_{t;s} w - Pr_s.L ha_s hν1 hν2 w =`
   `  (a_t - a_s) • D w + (μ_t - μ_s) • (w.1, 0) + burnSource ν Pr_s (B_{t,s} w) + T_{t,s} w`.
3. The exact same identity holds pointwise for all `x ∈ ℝ` on smooth (indeed arbitrary) pairs
   of scalar functions `(u, v)` and their spatial derivatives.
-/
import ThermoBlowup.HotProfileFamily
import ThermoBlowup.ThermalShape
import ThermoBlowup.ParamGlobal
import ThermoBlowup.FixedCutVelocity
import ThermoBlowup.FixedDomain
import ThermoBlowup.ThermalSplit
import ThermoBlowup.R10Defs

open Real Complex MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ThermoBlowup.Wave2

open ThermoBlowup.R10

section Helpers

/-- Elementary exponential-polynomial absorption: `(1 + d) * e^{-α d} ≤ 1 + 1 / α` for `d ≥ 0`
and `α > 0`. -/
lemma one_add_mul_exp_neg_le {α d : ℝ} (hα : 0 < α) (hd : 0 ≤ d) :
    (1 + d) * Real.exp (-(α * d)) ≤ 1 + 1 / α := by
  have hexp1 : 1 ≤ Real.exp (α * d) := Real.one_le_exp (mul_nonneg hα.le hd)
  have hexp2 : 1 + α * d ≤ Real.exp (α * d) := by
    linarith [Real.add_one_le_exp (α * d)]
  have h1 : Real.exp (-(α * d)) ≤ 1 := by
    rw [Real.exp_neg]; exact inv_le_one_of_one_le₀ hexp1
  have h2 : d * Real.exp (-(α * d)) ≤ 1 / α := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hα]
    nlinarith
  linarith

/-- Upper bound `Real.log (Pstar a) ≤ a` for `a ≥ 24`. -/
lemma log_Pstar_le {a : ℝ} (ha : 24 ≤ a) : Real.log (Pstar a) ≤ a := by
  have ha0 : 0 < a := by linarith
  have hP0 : 0 < Pstar a := Pstar_pos ha0
  have hP_le : Pstar a ≤ 4 * √a * Real.exp (a / 2) := (Pstar_bounds (by linarith)).2
  have h4sq : 4 * √a ≤ Real.exp (a / 2) := by
    have h1 : 1 + a / 4 ≤ Real.exp (a / 4) := by linarith [Real.add_one_le_exp (a / 4)]
    have h2 : (1 + a / 4) ^ 2 ≤ Real.exp (a / 4) ^ 2 :=
      pow_le_pow_left₀ (by linarith) h1 2
    have h3 : Real.exp (a / 4) ^ 2 = Real.exp (a / 2) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hsq : 4 * √a ≤ a := by
      have : √a ≤ a / 4 := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
      linarith
    have h4 : a ≤ (1 + a / 4) ^ 2 := by nlinarith
    linarith
  have hP_exp : Pstar a ≤ Real.exp a := by
    calc Pstar a ≤ 4 * √a * Real.exp (a / 2) := hP_le
      _ ≤ Real.exp (a / 2) * Real.exp (a / 2) := mul_le_mul_of_nonneg_right h4sq (Real.exp_pos _).le
      _ = Real.exp a := by rw [← Real.exp_add]; congr 1; ring
  exact (Real.log_le_log hP0 hP_exp).trans (by rw [Real.log_exp])

/-- Concrete lower bound `thermalV a y ≥ (1 / 4) * Pstar a` on `[1 - 1 / a, 1]` for `a ≥ 16`. -/
lemma thermalV_ge_quarter_Pstar {a y : ℝ} (ha : 16 ≤ a) (hy : y ∈ Icc (1 - 1 / a) 1) :
    (1 / 4 : ℝ) * Pstar a ≤ thermalV a y := by
  have ha0 : 0 < a := by linarith
  have hy0 : 0 ≤ y := by
    have : 1 / a ≤ 1 := by rw [div_le_one ha0]; linarith
    linarith [hy.1]
  have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨hy0, hy.2⟩
  have hgr := Wd_gronwall ha0.le hyI
  rw [Wd_one ha0, ← thermalV_eq_Wd] at hgr
  have h1y : a * (1 - y) ≤ 1 := by
    have : 1 - y ≤ 1 / a := by linarith [hy.1]
    have h := mul_le_mul_of_nonneg_left this ha0.le
    rwa [mul_one_div_cancel ha0.ne'] at h
  have hexp : (1 / 3 : ℝ) ≤ Real.exp (-(a * (1 - y))) := by
    have h1 : Real.exp (-1) ≤ Real.exp (-(a * (1 - y))) := Real.exp_le_exp.mpr (by linarith)
    have h2 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
      rw [Real.exp_neg, one_div, inv_le_inv₀ (by norm_num) (Real.exp_pos 1)]
      linarith [Real.exp_one_lt_d9]
    exact h2.trans h1
  have hP16 : 16 ≤ Pstar a := by
    have h1 := Pstar_ge_pow4 (by linarith : (1 : ℝ) ≤ a)
    have h2 : (16 : ℝ) ^ 4 ≤ a ^ 4 := pow_le_pow_left₀ (by norm_num) ha 4
    linarith
  have hmul : (Pstar a + 2) * (1 / 3) ≤ (Pstar a + 2) * Real.exp (-(a * (1 - y))) :=
    mul_le_mul_of_nonneg_left hexp (by linarith)
  linarith

/-- Depth lower bound for the constructed thermal depth: for `a ≥ 16` and `x ∈ [0, 1]`,
`(1 / 4) * Pstar a * min (1 - x) (1 / a) ≤ depth a 1 x`, and hence
`Pstar a * (1 - x) ≤ 4 * a * depth a 1 x`. -/
lemma depth_ge_quarter_and_linear {a x : ℝ} (ha : 16 ≤ a) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 / 4 : ℝ) * Pstar a * min (1 - x) (1 / a) ≤ depth a 1 x ∧
    Pstar a * (1 - x) ≤ 4 * a * depth a 1 x := by
  have ha0 : 0 < a := by linarith
  have hP0 : 0 < Pstar a := Pstar_pos ha0
  have hlb : (1 / 4 : ℝ) * Pstar a * min (1 - x) (1 / a) ≤ depth a 1 x := by
    rw [depth_one_eq_integral]
    exact depth_lower_bound (thermalV_continuous a) (by linarith) hx0 hx1 (by positivity)
      (fun y hy => by rw [thermalV_eq_Wd]; exact Wd_nonneg ha0.le hy.1)
      (fun y hy => thermalV_ge_quarter_Pstar ha hy)
  refine ⟨hlb, ?_⟩
  rcases le_total (1 - x) (1 / a) with hle | hge
  · rw [min_eq_left hle] at hlb
    have hd0 : 0 ≤ depth a 1 x := le_trans (by positivity) hlb
    have h4 : Pstar a * (1 - x) ≤ 4 * depth a 1 x := by linarith
    have ha1 : 1 ≤ a := by linarith
    nlinarith
  · rw [min_eq_right hge] at hlb
    have hPa : Pstar a ≤ 4 * a * depth a 1 x := by
      have h1 : (1 / 4 : ℝ) * (Pstar a / a) ≤ depth a 1 x := by
        have e : (1 / 4 : ℝ) * (Pstar a / a) = (1 / 4 : ℝ) * Pstar a * (1 / a) := by ring
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 4 * a)
      have h3 : 4 * a * ((1 / 4 : ℝ) * (Pstar a / a)) = Pstar a := by field_simp
      linarith
    have h1x : 1 - x ≤ 1 := by linarith
    calc Pstar a * (1 - x) ≤ Pstar a * 1 := mul_le_mul_of_nonneg_left h1x hP0.le
      _ = Pstar a := mul_one _
      _ ≤ 4 * a * depth a 1 x := hPa

/-- Polynomial decay absorption: for every `A > 0` and `C₀ ≥ 0`, `C₀ * P ^ 3 * exp (-(P / 50)) ≤
(1 / 3) * P ^ (-A)` for all sufficiently large `P`. -/
lemma exp_tail_le_inv_rpow {A C₀ : ℝ} (_hA : 0 < A) (hC₀ : 0 ≤ C₀) :
    ∃ P₀ : ℝ, 1 ≤ P₀ ∧ ∀ P ≥ P₀, C₀ * P ^ 3 * Real.exp (-(P / 50)) ≤ (1 / 3 : ℝ) * P ^ (-A) := by
  set n : ℕ := Nat.ceil (A + 4) with hndef
  have hn_ge : A + 4 ≤ (n : ℝ) := Nat.le_ceil (A + 4)
  set M : ℝ := 3 * C₀ * (n.factorial : ℝ) * 50 ^ n + 1 with hMdef
  refine ⟨max M 1, le_max_right _ _, fun P hP => ?_⟩
  have hP1 : 1 ≤ P := le_trans (le_max_right _ _) hP
  have hPM : M ≤ P := le_trans (le_max_left _ _) hP
  have hP0 : 0 < P := lt_of_lt_of_le one_pos hP1
  have hpow := Real.pow_div_factorial_le_exp (P / 50) (by positivity) n
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hexp : Real.exp (-(P / 50)) ≤ (n.factorial : ℝ) * 50 ^ n / P ^ n := by
    have hmul : (P / 50) ^ n ≤ Real.exp (P / 50) * (n.factorial : ℝ) := by
      rwa [div_le_iff₀ hfac] at hpow
    rw [div_pow, div_le_iff₀ (by positivity)] at hmul
    rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    nlinarith
  have hP_exp : P ^ (3 - (n : ℝ)) ≤ P ^ (-A - 1) :=
    Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
  have hP_ratio : P ^ 3 / P ^ n = P ^ (3 - (n : ℝ)) := by
    rw [← Real.rpow_natCast P 3, ← Real.rpow_natCast P n, ← Real.rpow_sub hP0]
    norm_num
  have hP_split : P ^ (-A - 1) = P ^ (-A) / P := by
    rw [Real.rpow_sub hP0, Real.rpow_one]
  calc C₀ * P ^ 3 * Real.exp (-(P / 50))
      ≤ C₀ * P ^ 3 * ((n.factorial : ℝ) * 50 ^ n / P ^ n) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (C₀ * (n.factorial : ℝ) * 50 ^ n) * (P ^ 3 / P ^ n) := by ring
    _ = (C₀ * (n.factorial : ℝ) * 50 ^ n) * P ^ (3 - (n : ℝ)) := by rw [hP_ratio]
    _ ≤ (C₀ * (n.factorial : ℝ) * 50 ^ n) * P ^ (-A - 1) :=
        mul_le_mul_of_nonneg_left hP_exp (by positivity)
    _ = (C₀ * (n.factorial : ℝ) * 50 ^ n / P) * P ^ (-A) := by rw [hP_split]; ring
    _ ≤ (1 / 3 : ℝ) * P ^ (-A) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hP0.le _)
        rw [div_le_iff₀ hP0]
        linarith [hPM]

/-- Helper from `AsmFacts`: on `[0, 1]`, `asmF ≤ 2 * Pstar a`, and at `x = 1`, `asmF 1 ≤ 8`. -/
lemma asmF_bounds_from_facts {K K' : ℝ → ℝ → ℝ} {β ν : ℝ} {y : V5}
    (Far : AsmFacts K K' β ν y) :
    (∀ x ∈ Icc (0 : ℝ) 1, asmF K K' β ν y x ≤ 2 * Pstar y.2.2.2.1) ∧
    asmF K K' β ν y 1 ≤ 8 := by
  set ar := y.2.2.2.1
  set Pr := Pstar ar
  have hPr0 : 0 < Pr := Far.Pb_pos
  have hc0 := innerC0_bounds
  have hZge1 : 1 ≤ cutZ β := by unfold cutZ; linarith [Far.hlog]
  have hΔ_le : ∀ Δ : ℝ,
      |Δ| ≤ 70 * (3 * 10 ^ 9 + 5) * zEps ar Pr (cutZ β) * cutZ β → |Δ| ≤ 1 := by
    intro Δ hΔ
    have h1 : zEps ar Pr (cutZ β) ≤ 32 * asmEps K K' β ν := Far.hzEps
    have h2 : cutZ β ≤ cutZ β ^ 5 := by
      have hpow : (1 : ℝ) ≤ cutZ β ^ 4 := one_le_pow₀ hZge1
      calc cutZ β = cutZ β * 1 := (mul_one _).symm
        _ ≤ cutZ β * cutZ β ^ 4 := mul_le_mul_of_nonneg_left hpow (by linarith)
        _ = cutZ β ^ 5 := by ring
    have h3 : asmEps K K' β ν * cutZ β ≤ asmEps K K' β ν * cutZ β ^ 5 :=
      mul_le_mul_of_nonneg_left h2 Far.hε0.le
    have h4 : zEps ar Pr (cutZ β) * cutZ β ≤ 32 * (asmEps K K' β ν * cutZ β ^ 5) := by
      calc zEps ar Pr (cutZ β) * cutZ β
          ≤ 32 * asmEps K K' β ν * cutZ β := mul_le_mul_of_nonneg_right h1 (by linarith)
        _ = 32 * (asmEps K K' β ν * cutZ β) := by ring
        _ ≤ 32 * (asmEps K K' β ν * cutZ β ^ 5) := mul_le_mul_of_nonneg_left h3 (by norm_num)
    have h5 : 70 * (3 * 10 ^ 9 + 5) * zEps ar Pr (cutZ β) * cutZ β ≤
        70 * (3 * 10 ^ 9 + 5) * (32 * (asmEps K K' β ν * cutZ β ^ 5)) := by
      have : 70 * (3 * 10 ^ 9 + 5) * zEps ar Pr (cutZ β) * cutZ β =
          70 * (3 * 10 ^ 9 + 5) * (zEps ar Pr (cutZ β) * cutZ β) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left h4 (by norm_num)
    linarith [Far.hsmall]
  constructor
  · intro x hx
    rcases le_or_gt x (aEll β y) with hxℓ | hxℓ
    · obtain ⟨hf_eq, -, -, hU2, -⟩ := Far.cold x ⟨hx.1, hxℓ⟩
      have hβPr : β ≤ Pr := by
        have h1 := (abs_le.mp Far.hPβ).1
        have h2 : 50000 * β ≤ β * ar := by
          have := mul_le_mul_of_nonneg_left Far.ha Far.hβ.le; linarith
        linarith [Far.hβ]
      rw [hf_eq]
      have h1 : β * ν * (cPiece K K' β ν y).1 x ≤ β * 1 * 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left Far.hν.2 Far.hβ.le) hU2
          (by linarith [(Far.cold x ⟨hx.1, hxℓ⟩).2.2.1]) (by linarith [Far.hβ])
      linarith
    · obtain ⟨Δ, hf_eq, hΔ, -⟩ := Far.mid x hxℓ (hx.2.trans Far.hR1)
      have hΔ1 : |Δ| ≤ 1 := hΔ_le Δ hΔ
      have hζ_cut : |innerC0 + Pr * (x - 1)| ≤ cutZ β := by
        rw [abs_le]; constructor
        · have : Pr * (aEll β y - 1) ≤ Pr * (x - 1) :=
            mul_le_mul_of_nonneg_left (by linarith) hPr0.le
          linarith [Far.hηℓ]
        · have : Pr * (x - 1) ≤ Pr * (aR β y - 1) :=
            mul_le_mul_of_nonneg_left (by linarith [hx.2, Far.hR1]) hPr0.le
          linarith [Far.hηR]
      have harg : |y.1 * (innerC0 + Pr * (x - 1) + Δ - y.2.1)| ≤ 2 * (cutZ β + 2) := by
        rw [abs_mul, abs_of_pos (by linarith [Far.hlam1.1])]
        have h1 : |innerC0 + Pr * (x - 1) + Δ - y.2.1| ≤ |innerC0 + Pr * (x - 1)| + |Δ| + |y.2.1| :=
          (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        have h2 : |y.2.1| ≤ 1 := abs_le.mpr Far.hs1
        have h3 : |innerC0 + Pr * (x - 1) + Δ - y.2.1| ≤ cutZ β + 2 := by linarith
        have h4 : y.1 ≤ 2 := by linarith [Far.hlam1.2]
        exact mul_le_mul h4 h3 (abs_nonneg _) (by norm_num)
      rw [hf_eq]
      have hth := innerTheta_le_one_add_abs (y.1 * (innerC0 + Pr * (x - 1) + Δ - y.2.1))
      linarith [Far.hPZ]
  · obtain ⟨Δ, hf1, hΔ, -⟩ := Far.mid 1 Far.hℓ1 Far.hR1
    have hΔ1 : |Δ| ≤ 1 := hΔ_le Δ hΔ
    have harg : |y.1 * (innerC0 + Pr * (1 - 1) + Δ - y.2.1)| ≤ 7 := by
      rw [sub_self, mul_zero, add_zero, abs_mul, abs_of_pos (by linarith [Far.hlam1.1])]
      have h1 : |innerC0 + Δ - y.2.1| ≤ |innerC0| + |Δ| + |y.2.1| :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      have h2 : |innerC0| ≤ 5 / 4 := abs_le.mpr ⟨by linarith [hc0.1], by linarith [hc0.2]⟩
      have h3 : |y.2.1| ≤ 1 := abs_le.mpr Far.hs1
      have h4 : |innerC0 + Δ - y.2.1| ≤ 13 / 4 := by linarith
      have h5 : y.1 ≤ 2 := by linarith [Far.hlam1.2]
      calc y.1 * |innerC0 + Δ - y.2.1| ≤ 2 * (13 / 4) :=
            mul_le_mul h5 h4 (abs_nonneg _) (by norm_num)
        _ ≤ 7 := by norm_num
    rw [hf1]
    exact (innerTheta_le_one_add_abs _).trans (by linarith)

/-- Realization of the coupled operator `𝓛_t` on the fixed domain `(ouDomain ha_s).prod (ouDomain ha_s)`
in the single space `X_s²`: `𝓛_{t;s} w = Pr_t.L ha_s hν1 hν2 w - (a_t - a_s) • dilProd ha_s w`. -/
noncomputable def coupledOpFixedSpace {a_s ν : ℝ} (ha_s : 0 < a_s) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (Pr_t : CoupledProfile) (a_t : ℝ)
    (w : (ouDomain ha_s).prod (ouDomain ha_s)) :
    Lp ℂ 2 (ouMeasure a_s) × Lp ℂ 2 (ouMeasure a_s) :=
  Pr_t.L ha_s hν1 hν2 w - ((a_t - a_s : ℝ) : ℂ) • dilProd ha_s w

/-- Algebraic operator-difference factorization on `(ouDomain ha_s).prod (ouDomain ha_s)` in `X_s²`
for any two `CoupledProfile`s `Pr_s, Pr_t` whose `Pr_s.E` is strictly positive everywhere and whose
normalized reaction differences `b₁, b₂, τ` are bounded measurable multipliers. -/
theorem coupledOp_diff_factorization {a_s a_t ν : ℝ} (ha_s : 0 < a_s)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (Pr_s Pr_t : CoupledProfile)
    (b₁ b₂ τ : Mult)
    (hb₁ : ∀ x, √(Pr_s.E x) * b₁.f x = Pr_t.E x - Pr_s.E x)
    (hb₂τ : ∀ x, √(Pr_s.E x) * b₂.f x + τ.f x = Pr_t.F x - Pr_s.F x) :
    let 𝓗 := Lp ℂ 2 (ouMeasure a_s)
    let B : 𝓗 × 𝓗 →L[ℂ] 𝓗 :=
      (b₁.op : 𝓗 →L[ℂ] 𝓗).comp (ContinuousLinearMap.fst ℂ 𝓗 𝓗) +
      (b₂.op : 𝓗 →L[ℂ] 𝓗).comp (ContinuousLinearMap.snd ℂ 𝓗 𝓗)
    let T : 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗 :=
      (-(τ.op : 𝓗 →L[ℂ] 𝓗)).comp (ContinuousLinearMap.snd ℂ 𝓗 𝓗) |>.prod
        (((ν : ℂ)⁻¹ • (τ.op : 𝓗 →L[ℂ] 𝓗)).comp (ContinuousLinearMap.snd ℂ 𝓗 𝓗))
    ‖B‖ ≤ b₁.K + b₂.K ∧
    ‖T‖ ≤ 2 * τ.K ∧
    ∀ w : (ouDomain ha_s).prod (ouDomain ha_s),
      coupledOpFixedSpace ha_s hν1 hν2 Pr_t a_t w - Pr_s.L ha_s hν1 hν2 w =
        ((a_t - a_s : ℝ) : ℂ) • (-dilProd ha_s w) +
        ((Pr_t.μ - Pr_s.μ : ℝ) : ℂ) • ((w : 𝓗 × 𝓗).1, (0 : 𝓗)) +
        burnSource (a := a_s) ν Pr_s (B (w : 𝓗 × 𝓗)) +
        T (w : 𝓗 × 𝓗) := by
  intro 𝓗 B T
  have hν0 : 0 < ν := by linarith
  have hνi : ‖((ν : ℂ)⁻¹)‖ ≤ 2 := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν0, inv_le_comm₀ hν0 two_pos]
    linarith
  refine ⟨?_, ?_, ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ (add_nonneg b₁.K0 b₂.K0) fun w => ?_
    change ‖b₁.op w.1 + b₂.op w.2‖ ≤ (b₁.K + b₂.K) * ‖w‖
    have h1 : ‖b₁.op w.1‖ ≤ b₁.K * ‖w‖ :=
      ((b₁.op : 𝓗 →L[ℂ] 𝓗).le_opNorm w.1).trans
        (mul_le_mul (b₁.norm_op_le) (norm_fst_le w) (norm_nonneg _) b₁.K0)
    have h2 : ‖b₂.op w.2‖ ≤ b₂.K * ‖w‖ :=
      ((b₂.op : 𝓗 →L[ℂ] 𝓗).le_opNorm w.2).trans
        (mul_le_mul (b₂.norm_op_le) (norm_snd_le w) (norm_nonneg _) b₂.K0)
    calc ‖b₁.op w.1 + b₂.op w.2‖ ≤ ‖b₁.op w.1‖ + ‖b₂.op w.2‖ := norm_add_le _ _
      _ ≤ b₁.K * ‖w‖ + b₂.K * ‖w‖ := add_le_add h1 h2
      _ = (b₁.K + b₂.K) * ‖w‖ := by ring
  · refine ContinuousLinearMap.opNorm_le_bound _ (by linarith [τ.K0]) fun w => ?_
    change ‖(-τ.op w.2, ((ν : ℂ)⁻¹) • τ.op w.2)‖ ≤ 2 * τ.K * ‖w‖
    have hτ : ‖τ.op w.2‖ ≤ τ.K * ‖w‖ :=
      ((τ.op : 𝓗 →L[ℂ] 𝓗).le_opNorm w.2).trans
        (mul_le_mul (τ.norm_op_le) (norm_snd_le w) (norm_nonneg _) τ.K0)
    rw [Prod.norm_def, norm_neg, norm_smul]
    refine max_le (by nlinarith [norm_nonneg w, τ.K0]) ?_
    calc ‖((ν : ℂ)⁻¹)‖ * ‖τ.op w.2‖ ≤ 2 * (τ.K * ‖w‖) :=
          mul_le_mul hνi hτ (norm_nonneg _) (by norm_num)
      _ = 2 * τ.K * ‖w‖ := by ring
  · intro w
    set u : 𝓗 := (w : 𝓗 × 𝓗).1
    set v : 𝓗 := (w : 𝓗 × 𝓗).2
    have hfst_diff :
        (Pr_t.Vm.op u - Pr_s.Vm.op u) + (Pr_t.Bm.op v - Pr_s.Bm.op v) =
          ((Pr_t.μ - Pr_s.μ : ℝ) : ℂ) • u +
            (-(Pr_s.SE.op (b₁.op u + b₂.op v))) + (-(τ.op v)) := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_add (Pr_t.Vm.op u - Pr_s.Vm.op u) (Pr_t.Bm.op v - Pr_s.Bm.op v),
        Lp.coeFn_sub (Pr_t.Vm.op u) (Pr_s.Vm.op u), Lp.coeFn_sub (Pr_t.Bm.op v) (Pr_s.Bm.op v),
        Pr_t.Vm.op_ae u, Pr_s.Vm.op_ae u, Pr_t.Bm.op_ae v, Pr_s.Bm.op_ae v,
        Lp.coeFn_add (((Pr_t.μ - Pr_s.μ : ℝ) : ℂ) • u + (-(Pr_s.SE.op (b₁.op u + b₂.op v)))) (-(τ.op v)),
        Lp.coeFn_add (((Pr_t.μ - Pr_s.μ : ℝ) : ℂ) • u) (-(Pr_s.SE.op (b₁.op u + b₂.op v))),
        Lp.coeFn_smul (((Pr_t.μ - Pr_s.μ : ℝ) : ℂ)) u,
        Lp.coeFn_neg (Pr_s.SE.op (b₁.op u + b₂.op v)),
        Lp.coeFn_neg (τ.op v),
        Pr_s.SE.op_ae (b₁.op u + b₂.op v),
        Lp.coeFn_add (b₁.op u) (b₂.op v),
        b₁.op_ae u, b₂.op_ae v, τ.op_ae v] with x
        ha1 hs1 hs2 htV hsV htB hsB ha2 ha3 hsm hneg1 hneg2 hSE hab hbu hbv hτv
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at ha1 hs1 hs2 ha2 ha3 hsm hneg1 hneg2 hab
      rw [ha1, hs1, hs2, htV, hsV, htB, hsB, ha2, ha3, hsm, hneg1, hneg2, hSE, hab, hbu, hbv, hτv]
      change ((Pr_t.μ - Pr_t.E x : ℝ) : ℂ) * u x - ((Pr_s.μ - Pr_s.E x : ℝ) : ℂ) * u x +
          (((-Pr_t.F x : ℝ) : ℂ) * v x - ((-Pr_s.F x : ℝ) : ℂ) * v x) =
        ((Pr_t.μ - Pr_s.μ : ℝ) : ℂ) * u x +
          -((√(Pr_s.E x) : ℂ) * ((b₁.f x : ℂ) * u x + (b₂.f x : ℂ) * v x)) +
          -((τ.f x : ℂ) * v x)
      have h1 : (√(Pr_s.E x) : ℂ) * (b₁.f x : ℂ) = ((Pr_t.E x - Pr_s.E x : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, hb₁ x]
      have h2 : (√(Pr_s.E x) : ℂ) * (b₂.f x : ℂ) + (τ.f x : ℂ) =
          ((Pr_t.F x - Pr_s.F x : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_add, hb₂τ x]
      push_cast at h1 h2 ⊢
      linear_combination h1 * u x + h2 * v x
    have hsnd_diff :
        ((Pr_t.Cm hν0).op u - (Pr_s.Cm hν0).op u) + ((Pr_t.Rm hν0).op v - (Pr_s.Rm hν0).op v) =
          ((ν : ℂ)⁻¹) • (Pr_s.SE.op (b₁.op u + b₂.op v)) + ((ν : ℂ)⁻¹) • (τ.op v) := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_add ((Pr_t.Cm hν0).op u - (Pr_s.Cm hν0).op u)
          ((Pr_t.Rm hν0).op v - (Pr_s.Rm hν0).op v),
        Lp.coeFn_sub ((Pr_t.Cm hν0).op u) ((Pr_s.Cm hν0).op u),
        Lp.coeFn_sub ((Pr_t.Rm hν0).op v) ((Pr_s.Rm hν0).op v),
        (Pr_t.Cm hν0).op_ae u, (Pr_s.Cm hν0).op_ae u,
        (Pr_t.Rm hν0).op_ae v, (Pr_s.Rm hν0).op_ae v,
        Lp.coeFn_add (((ν : ℂ)⁻¹) • (Pr_s.SE.op (b₁.op u + b₂.op v))) (((ν : ℂ)⁻¹) • (τ.op v)),
        Lp.coeFn_smul ((ν : ℂ)⁻¹) (Pr_s.SE.op (b₁.op u + b₂.op v)),
        Lp.coeFn_smul ((ν : ℂ)⁻¹) (τ.op v),
        Pr_s.SE.op_ae (b₁.op u + b₂.op v),
        Lp.coeFn_add (b₁.op u) (b₂.op v),
        b₁.op_ae u, b₂.op_ae v, τ.op_ae v] with x
        ha1 hs1 hs2 htC hsC htR hsR ha2 hsm1 hsm2 hSE hab hbu hbv hτv
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at ha1 hs1 hs2 ha2 hsm1 hsm2 hab
      rw [ha1, hs1, hs2, htC, hsC, htR, hsR, ha2, hsm1, hsm2, hSE, hab, hbu, hbv, hτv]
      change ((ν⁻¹ * Pr_t.E x : ℝ) : ℂ) * u x - ((ν⁻¹ * Pr_s.E x : ℝ) : ℂ) * u x +
          (((ν⁻¹ * Pr_t.F x : ℝ) : ℂ) * v x - ((ν⁻¹ * Pr_s.F x : ℝ) : ℂ) * v x) =
        (ν : ℂ)⁻¹ * ((√(Pr_s.E x) : ℂ) * ((b₁.f x : ℂ) * u x + (b₂.f x : ℂ) * v x)) +
          (ν : ℂ)⁻¹ * ((τ.f x : ℂ) * v x)
      have h1 : (√(Pr_s.E x) : ℂ) * (b₁.f x : ℂ) = ((Pr_t.E x - Pr_s.E x : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, hb₁ x]
      have h2 : (√(Pr_s.E x) : ℂ) * (b₂.f x : ℂ) + (τ.f x : ℂ) =
          ((Pr_t.F x - Pr_s.F x : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_add, hb₂τ x]
      push_cast at h1 h2 ⊢
      linear_combination -((ν : ℂ)⁻¹ * h1 * u x) - (ν : ℂ)⁻¹ * h2 * v x
    refine Prod.ext ?_ ?_
    · change (commonOp ha_s hν1 hν2 Pr_t.Vm.f Pr_t.Vm.meas Pr_t.Vm.K0 Pr_t.Vm.bound
          ⟨u, (Submodule.mem_prod.mp w.2).1⟩ + Pr_t.Bm.op v -
          ((a_t - a_s : ℝ) : ℂ) • (dilProd ha_s w).1) -
        (commonOp ha_s hν1 hν2 Pr_s.Vm.f Pr_s.Vm.meas Pr_s.Vm.K0 Pr_s.Vm.bound
          ⟨u, (Submodule.mem_prod.mp w.2).1⟩ + Pr_s.Bm.op v) =
        ((a_t - a_s : ℝ) : ℂ) • (-(dilProd ha_s w).1) + ((Pr_t.μ - Pr_s.μ : ℝ) : ℂ) • u +
          (-(Pr_s.SE.op (b₁.op u + b₂.op v))) + (-(τ.op v))
      simp only [commonOp]
      change (hermOp ha_s ((lamUnit hν1 hν2 : (lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2)ˣ) :
              lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2)
            (ouGen ha_s ⟨u, (Submodule.mem_prod.mp w.2).1⟩) + Pr_t.Vm.op u + Pr_t.Bm.op v -
          ((a_t - a_s : ℝ) : ℂ) • (dilProd ha_s w).1) -
        (hermOp ha_s ((lamUnit hν1 hν2 : (lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2)ˣ) :
              lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2)
            (ouGen ha_s ⟨u, (Submodule.mem_prod.mp w.2).1⟩) + Pr_s.Vm.op u + Pr_s.Bm.op v) = _
      have hsub :
          (hermOp ha_s ((lamUnit hν1 hν2 : (lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2)ˣ) :
              lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2)
            (ouGen ha_s ⟨u, (Submodule.mem_prod.mp w.2).1⟩) + Pr_t.Vm.op u + Pr_t.Bm.op v -
          ((a_t - a_s : ℝ) : ℂ) • (dilProd ha_s w).1) -
        (hermOp ha_s ((lamUnit hν1 hν2 : (lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2)ˣ) :
              lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2)
            (ouGen ha_s ⟨u, (Submodule.mem_prod.mp w.2).1⟩) + Pr_s.Vm.op u + Pr_s.Bm.op v) =
        ((a_t - a_s : ℝ) : ℂ) • (-(dilProd ha_s w).1) +
          ((Pr_t.Vm.op u - Pr_s.Vm.op u) + (Pr_t.Bm.op v - Pr_s.Bm.op v)) := by
        rw [smul_neg]; abel
      rw [hsub, hfst_diff]
      abel
    · change (ouGen ha_s ⟨v, (Submodule.mem_prod.mp w.2).2⟩ +
          ((Pr_t.Cm hν0).op u + (Pr_t.Rm hν0).op v) -
          ((a_t - a_s : ℝ) : ℂ) • (dilProd ha_s w).2) -
        (ouGen ha_s ⟨v, (Submodule.mem_prod.mp w.2).2⟩ +
          ((Pr_s.Cm hν0).op u + (Pr_s.Rm hν0).op v)) =
        ((a_t - a_s : ℝ) : ℂ) • (-(dilProd ha_s w).2) + ((Pr_t.μ - Pr_s.μ : ℝ) : ℂ) • (0 : 𝓗) +
          ((ν : ℂ)⁻¹) • (Pr_s.SE.op (b₁.op u + b₂.op v)) + ((ν : ℂ)⁻¹) • (τ.op v)
      have hsub :
          (ouGen ha_s ⟨v, (Submodule.mem_prod.mp w.2).2⟩ +
            ((Pr_t.Cm hν0).op u + (Pr_t.Rm hν0).op v) -
            ((a_t - a_s : ℝ) : ℂ) • (dilProd ha_s w).2) -
          (ouGen ha_s ⟨v, (Submodule.mem_prod.mp w.2).2⟩ +
            ((Pr_s.Cm hν0).op u + (Pr_s.Rm hν0).op v)) =
          ((a_t - a_s : ℝ) : ℂ) • (-(dilProd ha_s w).2) +
            (((Pr_t.Cm hν0).op u - (Pr_s.Cm hν0).op u) +
              ((Pr_t.Rm hν0).op v - (Pr_s.Rm hν0).op v)) := by
        rw [smul_neg]; abel
      rw [hsub, hsnd_diff, smul_zero, add_zero]
      abel

/-! ### Modular scalar derivative-bound steps (small contexts for fast compilation) -/

lemma deriv_b1_step {as Pr Er Esx wd_scaled θ x : ℝ}
    (has : 50000 ≤ as) (hPs : 1 ≤ Pstar as) (hPr0 : 0 < Pr) (hPr_le : Pr ≤ 2 * Pstar as)
    (hEr0 : 0 < Er) (hEs0 : 0 < Esx) (hθ0 : 0 < θ) (hx0 : 0 ≤ x)
    (hwd : |wd_scaled| ≤ 200 * (1 + max 0 (-(innerC0 + Pr * (x - 1)))))
    (hTH_c : x ≤ 1 → Er ≤ 4 * 10 ^ 6 * Pstar as * Real.exp (-(θ * depth as 1 x)) * √Esx)
    (hTH_h : 1 ≤ x → Er ≤ 10 ^ 4 * Pstar as / (1 + x) * √Esx) :
    |Er * wd_scaled / √Esx| ≤ (6400000000 * (1 + 1 / θ) + 6000000) * as * Pstar as := by
  set Ps := Pstar as
  have hsqEs : 0 < √Esx := Real.sqrt_pos.mpr hEs0
  have hPs0 : 0 < Ps := by linarith
  have hc0 := innerC0_bounds
  rw [abs_div, abs_mul, abs_of_pos hEr0, abs_of_pos hsqEs]
  rcases le_or_gt x 1 with hx1 | hx1
  · have hEr_div : Er / √Esx ≤ 4 * 10 ^ 6 * Ps * Real.exp (-(θ * depth as 1 x)) :=
      (div_le_iff₀ hsqEs).mpr (hTH_c hx1)
    obtain ⟨hdep_min, hdep_lin⟩ := depth_ge_quarter_and_linear (a := as) (by linarith) hx0 hx1
    have hd0 : 0 ≤ depth as 1 x := le_trans (by positivity) hdep_min
    have hnegζ : max 0 (-(innerC0 + Pr * (x - 1))) ≤ 2 + 8 * as * depth as 1 x := by
      refine max_le (by positivity) ?_
      have hPr1x : Pr * (1 - x) ≤ 2 * Ps * (1 - x) :=
        mul_le_mul_of_nonneg_right hPr_le (by linarith)
      have e : -(innerC0 + Pr * (x - 1)) = Pr * (1 - x) - innerC0 := by ring
      linarith [hc0.1, hdep_lin]
    have hwd' : |wd_scaled| ≤ 1600 * as * (1 + depth as 1 x) := by
      have h1 : 200 * (1 + (2 + 8 * as * depth as 1 x)) = 600 + 1600 * as * depth as 1 x := by ring
      have h2 : 600 ≤ 1600 * as := by linarith
      linarith
    have habs := one_add_mul_exp_neg_le hθ0 hd0
    calc Er * |wd_scaled| / √Esx = (Er / √Esx) * |wd_scaled| := by ring
      _ ≤ (4 * 10 ^ 6 * Ps * Real.exp (-(θ * depth as 1 x))) * (1600 * as * (1 + depth as 1 x)) :=
          mul_le_mul hEr_div hwd' (abs_nonneg _) (by positivity)
      _ = 6400000000 * as * Ps * ((1 + depth as 1 x) * Real.exp (-(θ * depth as 1 x))) := by ring
      _ ≤ 6400000000 * as * Ps * (1 + 1 / θ) :=
          mul_le_mul_of_nonneg_left habs (by positivity)
      _ ≤ (6400000000 * (1 + 1 / θ) + 6000000) * as * Ps := by
          have : 0 ≤ 6000000 * as * Ps := by positivity
          linarith
  · have hEr_div : Er / √Esx ≤ 10 ^ 4 * Ps := by
      rw [div_le_iff₀ hsqEs]
      have h2 : 10 ^ 4 * Ps / (1 + x) ≤ 10 ^ 4 * Ps := div_le_self (by positivity) (by linarith)
      exact (hTH_h hx1.le).trans (mul_le_mul_of_nonneg_right h2 hsqEs.le)
    have hnegζ : max 0 (-(innerC0 + Pr * (x - 1))) ≤ 2 := by
      refine max_le (by norm_num) ?_
      have : 0 ≤ Pr * (x - 1) := mul_nonneg hPr0.le (by linarith)
      linarith [hc0.1]
    have hwd' : |wd_scaled| ≤ 600 := by linarith
    calc Er * |wd_scaled| / √Esx = (Er / √Esx) * |wd_scaled| := by ring
      _ ≤ (10 ^ 4 * Ps) * 600 := mul_le_mul hEr_div hwd' (abs_nonneg _) (by positivity)
      _ = 6000000 * Ps := by ring
      _ ≤ 6000000 * as * Ps := by
          have : 1 ≤ as := by linarith
          have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 6000000 * Ps)
          linarith
      _ ≤ (6400000000 * (1 + 1 / θ) + 6000000) * as * Ps := by
          have : 0 ≤ 6400000000 * (1 + 1 / θ) * as * Ps := by positivity
          linarith

lemma deriv_b2_cold_step {as Pr Er Esx fr θ x : ℝ}
    (has : 50000 ≤ as) (hPs : 10 ^ 8 ≤ Pstar as) (hPr0 : 0 < Pr) (hPr_le : Pr ≤ 2 * Pstar as)
    (hEs0 : 0 < Esx) (hfr0 : 0 < fr) (hθ0 : 0 < θ) (hx0 : 0 ≤ x)
    (hxc : x ≤ 1 - (16 / θ) * Real.log (Pstar as) / Pstar as)
    (hKc_step : (16 / θ) * Real.log (Pstar as) / Pstar as ≤ 1 / as)
    (hfr_le : fr ≤ 4 * Pstar as)
    (hTH_c : x ≤ 1 → Er ≤ 4 * 10 ^ 6 * Pstar as * Real.exp (-(θ * depth as 1 x)) * √Esx) :
    (Er / √Esx) * fr * (10200 * (1 + |innerC0 + Pr * (x - 1)|)) ≤
      (4 * 10 ^ 6 * 4 * 10200 * 8 * (1 + 2 / θ)) * as := by
  set Ps := Pstar as
  have hPs0 : 0 < Ps := by linarith
  have hlogPs : 0 < Real.log Ps := Real.log_pos (by linarith)
  have hsqEs : 0 < √Esx := Real.sqrt_pos.mpr hEs0
  have hx1 : x ≤ 1 := hxc.trans (by linarith [div_pos (mul_pos (by positivity : 0 < 16 / θ) hlogPs) hPs0])
  have hEr_div : Er / √Esx ≤ 4 * 10 ^ 6 * Ps * Real.exp (-(θ * depth as 1 x)) :=
    (div_le_iff₀ hsqEs).mpr (hTH_c hx1)
  obtain ⟨hdep_min, hdep_lin⟩ := depth_ge_quarter_and_linear (a := as) (by linarith) hx0 hx1
  have hmin0 : 0 ≤ min (1 - x) (1 / as) := le_min (by linarith) (by positivity)
  have hd0 : 0 ≤ depth as 1 x := le_trans (mul_nonneg (by positivity) hmin0) hdep_min
  have hdep_log : (4 / θ) * Real.log Ps ≤ depth as 1 x := by
    have hmin : (16 / θ) * Real.log Ps / Ps ≤ min (1 - x) (1 / as) :=
      le_min (by linarith) hKc_step
    have h1 := mul_le_mul_of_nonneg_left hmin (by positivity : (0 : ℝ) ≤ (1 / 4 : ℝ) * Ps)
    have h2 : (1 / 4 : ℝ) * Ps * ((16 / θ) * Real.log Ps / Ps) = (4 / θ) * Real.log Ps := by
      field_simp; ring
    linarith [hdep_min]
  have hexp_half : Real.exp (-((θ / 2) * depth as 1 x)) ≤ Ps ^ (-(2 : ℝ)) := by
    have h1 : Real.exp (-((θ / 2) * depth as 1 x)) ≤ Real.exp (-(2 * Real.log Ps)) := by
      apply Real.exp_le_exp.mpr
      have h2 := mul_le_mul_of_nonneg_left hdep_log (by positivity : (0 : ℝ) ≤ θ / 2)
      have e : θ / 2 * (4 / θ * Real.log Ps) = 2 * Real.log Ps := by field_simp; ring
      linarith
    refine h1.trans (le_of_eq ?_)
    rw [Real.rpow_def_of_pos hPs0]; congr 1; ring
  have hc0 := innerC0_bounds
  have hζ_le : 1 + |innerC0 + Pr * (x - 1)| ≤ 8 * as * (1 + depth as 1 x) := by
    have h1 : |innerC0 + Pr * (x - 1)| ≤ |innerC0| + Pr * (1 - x) := by
      have e : innerC0 + Pr * (x - 1) = innerC0 - Pr * (1 - x) := by ring
      rw [e]
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg (mul_nonneg hPr0.le (by linarith))])
    have h2 : |innerC0| ≤ 5 / 4 := abs_le.mpr ⟨by linarith [hc0.1], by linarith [hc0.2]⟩
    have h3 : Pr * (1 - x) ≤ 2 * Ps * (1 - x) :=
      mul_le_mul_of_nonneg_right hPr_le (by linarith)
    have h4 : 8 * as * (1 + depth as 1 x) = 8 * as + 8 * as * depth as 1 x := by ring
    linarith [hdep_lin]
  have hexp_split : Real.exp (-(θ * depth as 1 x)) =
      Real.exp (-((θ / 2) * depth as 1 x)) * Real.exp (-((θ / 2) * depth as 1 x)) := by
    rw [← Real.exp_add]; congr 1; ring
  have habs2 := one_add_mul_exp_neg_le (by positivity : 0 < θ / 2) hd0
  have h1θ : 1 + 1 / (θ / 2) = 1 + 2 / θ := by field_simp
  rw [h1θ] at habs2
  have hP2_cancel : Ps * Ps * Ps ^ (-(2 : ℝ)) = 1 := by
    have e : Ps * Ps = Ps ^ (2 : ℝ) := by rw [Real.rpow_two]; ring
    rw [e, ← Real.rpow_add hPs0]
    simp
  calc (Er / √Esx) * fr * (10200 * (1 + |innerC0 + Pr * (x - 1)|))
      ≤ (4 * 10 ^ 6 * Ps * Real.exp (-(θ * depth as 1 x))) * (4 * Ps) *
          (10200 * (8 * as * (1 + depth as 1 x))) :=
        mul_le_mul (mul_le_mul hEr_div hfr_le hfr0.le (by positivity))
          (mul_le_mul_of_nonneg_left hζ_le (by norm_num)) (by positivity) (by positivity)
    _ = 4 * 10 ^ 6 * 4 * 10200 * 8 * as *
          ((1 + depth as 1 x) * Real.exp (-((θ / 2) * depth as 1 x))) *
          (Ps * Ps * Real.exp (-((θ / 2) * depth as 1 x))) := by
        rw [hexp_split]; ring
    _ ≤ 4 * 10 ^ 6 * 4 * 10200 * 8 * as * (1 + 2 / θ) * (Ps * Ps * Ps ^ (-(2 : ℝ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left habs2 (by positivity))
          (mul_le_mul_of_nonneg_left hexp_half (by positivity)) (by positivity) (by positivity)
    _ = (4 * 10 ^ 6 * 4 * 10200 * 8 * (1 + 2 / θ)) * as := by rw [hP2_cancel, mul_one]; ring

lemma deriv_b2_hot_step {Ps Pr Er Esx fr x : ℝ}
    (hPs : 10 ^ 8 ≤ Ps) (hPr0 : 0 < Pr) (hPr_le : Pr ≤ 2 * Ps) (_hPs_le : Ps ≤ 2 * Pr)
    (hEs0 : 0 < Esx) (hfr0 : 0 < fr) (hx1 : 1 ≤ x) (hx2 : x ≤ 2)
    (hfr_le : fr ≤ 24 * Ps ^ (-(3 : ℝ)))
    (hTH_h : Er ≤ 10 ^ 4 * Ps / (1 + x) * √Esx) :
    (Er / √Esx) * fr * (10200 * (1 + |innerC0 + Pr * (x - 1)|)) ≤
      (10 ^ 4 * 24 * 10200 * 5) * Ps := by
  have hPs0 : 0 < Ps := by linarith
  have hPs1 : 1 ≤ Ps := by linarith
  have hsqEs : 0 < √Esx := Real.sqrt_pos.mpr hEs0
  have hEr_div : Er / √Esx ≤ 10 ^ 4 * Ps := by
    rw [div_le_iff₀ hsqEs]
    have h2 : 10 ^ 4 * Ps / (1 + x) ≤ 10 ^ 4 * Ps := div_le_self (by positivity) (by linarith)
    exact hTH_h.trans (mul_le_mul_of_nonneg_right h2 hsqEs.le)
  have hc0 := innerC0_bounds
  have hζ_le : 1 + |innerC0 + Pr * (x - 1)| ≤ 5 * Ps := by
    have h1 : |innerC0 + Pr * (x - 1)| ≤ |innerC0| + Pr * (x - 1) :=
      (abs_add_le _ _).trans (by
        rw [abs_mul, abs_of_pos hPr0, abs_of_nonneg (show 0 ≤ x - 1 by linarith)])
    have h2 : |innerC0| ≤ 5 / 4 := abs_le.mpr ⟨by linarith [hc0.1], by linarith [hc0.2]⟩
    have h3 : Pr * (x - 1) ≤ 2 * Ps := by
      calc Pr * (x - 1) ≤ Pr * 1 := mul_le_mul_of_nonneg_left (by linarith) hPr0.le
        _ = Pr := mul_one _
        _ ≤ 2 * Ps := hPr_le
    linarith
  have hP_neg : Ps * Ps ^ (-(3 : ℝ)) * Ps ≤ Ps := by
    have h1 : Ps * Ps ^ (-(3 : ℝ)) * Ps = Ps ^ (-(1 : ℝ)) := by
      have e : Ps * Ps ^ (-(3 : ℝ)) * Ps = Ps ^ (2 : ℝ) * Ps ^ (-(3 : ℝ)) := by
        rw [Real.rpow_two]; ring
      rw [e, ← Real.rpow_add hPs0]
      norm_num
    rw [h1]
    exact (Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by norm_num)).trans hPs1
  calc (Er / √Esx) * fr * (10200 * (1 + |innerC0 + Pr * (x - 1)|))
      ≤ (10 ^ 4 * Ps) * (24 * Ps ^ (-(3 : ℝ))) * (10200 * (5 * Ps)) :=
        mul_le_mul (mul_le_mul hEr_div hfr_le hfr0.le (by positivity))
          (mul_le_mul_of_nonneg_left hζ_le (by norm_num)) (by positivity) (by positivity)
    _ = (10 ^ 4 * 24 * 10200 * 5) * (Ps * Ps ^ (-(3 : ℝ)) * Ps) := by ring
    _ ≤ (10 ^ 4 * 24 * 10200 * 5) * Ps := mul_le_mul_of_nonneg_left hP_neg (by positivity)

lemma deriv_b2_mid_step {as Pr Er Esx fr Kc Kmax θ x : ℝ}
    (has : 50000 ≤ as) (hPs : 10 ^ 8 ≤ Pstar as) (hPr0 : 0 < Pr) (hPr_le : Pr ≤ 2 * Pstar as)
    (hEs0 : 0 < Esx) (hfr0 : 0 < fr) (_hKc0 : 0 < Kc) (hKc_le : Kc ≤ Kmax) (h300_le : 300 ≤ Kmax)
    (hθ0 : 0 < θ) (hx0 : 0 ≤ x)
    (hxc : 1 - Kc * Real.log (Pstar as) / Pstar as < x)
    (hxh : x ≤ 1 + 300 * Real.log (Pstar as) / Pstar as)
    (hfr1 : fr ≤ 8 + 180 * Pr * |x - 1|)
    (hTH_c : x ≤ 1 → Er ≤ 4 * 10 ^ 6 * Pstar as * Real.exp (-(θ * depth as 1 x)) * √Esx)
    (hTH_h : 1 ≤ x → Er ≤ 10 ^ 4 * Pstar as / (1 + x) * √Esx) :
    (Er / √Esx) * fr * (10200 * (1 + |innerC0 + Pr * (x - 1)|)) ≤
      (4 * 10 ^ 6 * (8 + 360 * Kmax) * (10200 * (3 + 2 * Kmax))) * as ^ 2 * Pstar as := by
  set Ps := Pstar as
  have hPs0 : 0 < Ps := by linarith
  have hlogPs : 0 < Real.log Ps := Real.log_pos (by linarith)
  have hlogPs_le : Real.log Ps ≤ as := log_Pstar_le (by linarith)
  have hsqEs : 0 < √Esx := Real.sqrt_pos.mpr hEs0
  have hEr_div : Er / √Esx ≤ 4 * 10 ^ 6 * Ps := by
    rw [div_le_iff₀ hsqEs]
    rcases le_or_gt x 1 with hx1 | hx1
    · refine (hTH_c hx1).trans ?_
      have h1 := (depth_ge_quarter_and_linear (a := as) (by linarith) hx0 hx1).1
      have hmin0 : 0 ≤ min (1 - x) (1 / as) := le_min (by linarith) (by positivity)
      have hd0 : 0 ≤ depth as 1 x := le_trans (mul_nonneg (by positivity) hmin0) h1
      have he1 : Real.exp (-(θ * depth as 1 x)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [mul_nonneg hθ0.le hd0])
      have hle := mul_le_mul_of_nonneg_left he1 (by positivity : (0 : ℝ) ≤ 4 * 10 ^ 6 * Ps)
      rw [mul_one] at hle
      exact mul_le_mul_of_nonneg_right hle hsqEs.le
    · refine (hTH_h hx1.le).trans ?_
      have h2 : 10 ^ 4 * Ps / (1 + x) ≤ 4 * 10 ^ 6 * Ps :=
        (div_le_self (by positivity) (by linarith)).trans (by linarith)
      exact mul_le_mul_of_nonneg_right h2 hsqEs.le
  have hx1_le : |x - 1| ≤ Kmax * Real.log Ps / Ps := by
    rw [abs_le]; constructor
    · have : Kc * Real.log Ps / Ps ≤ Kmax * Real.log Ps / Ps :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hKc_le hlogPs.le) hPs0.le
      linarith
    · have : 300 * Real.log Ps / Ps ≤ Kmax * Real.log Ps / Ps :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h300_le hlogPs.le) hPs0.le
      linarith
  have hfr_mid : fr ≤ (8 + 360 * Kmax) * as := by
    have h1 : 180 * Pr * |x - 1| ≤ 360 * Kmax * Real.log Ps := by
      calc 180 * Pr * |x - 1| ≤ 180 * (2 * Ps) * (Kmax * Real.log Ps / Ps) :=
            mul_le_mul (by linarith) hx1_le (abs_nonneg _) (by positivity)
        _ = 360 * Kmax * Real.log Ps := by field_simp; ring
    have h3 : 360 * Kmax * Real.log Ps ≤ 360 * Kmax * as :=
      mul_le_mul_of_nonneg_left hlogPs_le (by linarith)
    linarith
  have hζ_mid : 10200 * (1 + |innerC0 + Pr * (x - 1)|) ≤ 10200 * (3 + 2 * Kmax) * as := by
    have h1 : |innerC0 + Pr * (x - 1)| ≤ |innerC0| + Pr * |x - 1| :=
      (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos hPr0])
    have h2 : |innerC0| ≤ 5 / 4 :=
      abs_le.mpr ⟨by linarith [innerC0_bounds.1], by linarith [innerC0_bounds.2]⟩
    have h3 : Pr * |x - 1| ≤ 2 * Kmax * Real.log Ps := by
      calc Pr * |x - 1| ≤ (2 * Ps) * (Kmax * Real.log Ps / Ps) :=
            mul_le_mul hPr_le hx1_le (abs_nonneg _) (by positivity)
        _ = 2 * Kmax * Real.log Ps := by field_simp
    have h4 : 2 * Kmax * Real.log Ps ≤ 2 * Kmax * as :=
      mul_le_mul_of_nonneg_left hlogPs_le (by linarith)
    linarith
  calc (Er / √Esx) * fr * (10200 * (1 + |innerC0 + Pr * (x - 1)|))
      ≤ (4 * 10 ^ 6 * Ps) * ((8 + 360 * Kmax) * as) * (10200 * (3 + 2 * Kmax) * as) :=
        mul_le_mul (mul_le_mul hEr_div hfr_mid hfr0.le (by positivity))
          hζ_mid (by positivity) (by positivity)
    _ = (4 * 10 ^ 6 * (8 + 360 * Kmax) * (10200 * (3 + 2 * Kmax))) * as ^ 2 * Ps := by ring

lemma hot_cut_le_xh {βr Ps Pr aRv : ℝ}
    (hβr0 : 0 < βr) (hPs8 : 10 ^ 8 ≤ Ps) (hPr8 : 10 ^ 8 ≤ Pr)
    (hβr_le_Pr : βr ≤ Pr) (hPr_le : Pr ≤ 2 * Ps) (hPs_le : Ps ≤ 2 * Pr)
    (hηR : innerC0 + Pr * (aRv - 1) = cutZ βr) :
    aRv + 20 * 3 * Real.log Pr / Pr ≤ 1 + 300 * Real.log Ps / Ps := by
  have hPs0 : 0 < Ps := by linarith
  have hPr0 : 0 < Pr := by linarith
  have hlogβr_le : Real.log βr ≤ Real.log Pr := Real.log_le_log hβr0 hβr_le_Pr
  have hlogPr_le : Real.log Pr ≤ 2 * Real.log Ps := by
    have h1 := Real.log_le_log hPr0 hPr_le
    rw [Real.log_mul two_ne_zero hPs0.ne'] at h1
    have h2 : Real.log 2 ≤ Real.log Ps := Real.log_le_log two_pos (by linarith)
    linarith
  have hlogPr_ge2 : 2 ≤ Real.log Pr := by
    have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have he2 : Real.exp 2 ≤ 9 := by
      have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [e]; nlinarith [Real.exp_pos 1]
    have h1 : Real.exp 2 ≤ Pr := by linarith
    have := Real.log_le_log (Real.exp_pos 2) h1
    rwa [Real.log_exp] at this
  have haR_eq : aRv = 1 + (cutZ βr - innerC0) / Pr := by
    have : aRv - 1 = (cutZ βr - innerC0) / Pr := by rw [eq_div_iff hPr0.ne']; linarith
    linarith
  have h1 : aRv + 20 * 3 * Real.log Pr / Pr = 1 + (cutZ βr - innerC0 + 60 * Real.log Pr) / Pr := by
    rw [haR_eq]; ring
  have h2 : cutZ βr - innerC0 + 60 * Real.log Pr ≤ 67 * Real.log Pr := by
    unfold cutZ; linarith [innerC0_bounds.1, hlogβr_le, hlogPr_ge2]
  have hlogPs0 : 0 < Real.log Ps := Real.log_pos (by linarith)
  have h3 : (cutZ βr - innerC0 + 60 * Real.log Pr) / Pr ≤ 268 * Real.log Ps / Ps := by
    calc (cutZ βr - innerC0 + 60 * Real.log Pr) / Pr
        ≤ (67 * Real.log Pr) / Pr := div_le_div_of_nonneg_right h2 hPr0.le
      _ ≤ (67 * (2 * Real.log Ps)) / (Ps / 2) :=
          div_le_div₀ (by positivity) (by linarith) (by positivity) (by linarith)
      _ = 268 * Real.log Ps / Ps := by field_simp; norm_num
  have h4 : 268 * Real.log Ps / Ps ≤ 300 * Real.log Ps / Ps :=
    div_le_div_of_nonneg_right (by linarith) hPs0.le
  linarith

lemma deriv_tau_remote_step {Ps Pr Er fr α A x : ℝ}
    (_hPs0 : 0 < Ps) (hPr1 : 1 ≤ Pr) (hPr_le : Pr ≤ 2 * Ps) (hPs_le : Ps ≤ 2 * Pr)
    (hfr0 : 0 < fr) (hx2 : 2 < x) (hα : α ≤ 1 / 4)
    (hEr_hot : Er ≤ 6 * Pr ^ 2 / x ^ 2)
    (hfr_hot : fr ≤ Real.exp (-(Pr / 25)) * (x / 2) ^ α)
    (hTail : 12 * (30600 : ℝ) ^ 3 * Ps ^ 3 * Real.exp (-(Ps / 50)) ≤ (1 / 3 : ℝ) * Ps ^ (-A)) :
    10200 * (1 + |innerC0 + Pr * (x - 1)|) * (Er * fr) ≤ (1 / 3 : ℝ) * Ps ^ (-A) := by
  have hPr0 : 0 < Pr := by linarith
  have hx2m : x ^ (-(2 : ℝ)) = (x ^ 2)⁻¹ := by
    rw [Real.rpow_neg (by linarith), show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  have h1 : Er ≤ 30600 * Pr ^ 2 * x ^ (-(2 : ℝ)) := by
    rw [hx2m, ← div_eq_mul_inv]
    exact hEr_hot.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg Pr)) (by positivity))
  have h2 : fr ≤ 30600 * Real.exp (-((1 / 25 : ℝ) * Pr)) * (x / 2) ^ α := by
    refine hfr_hot.trans ?_
    rw [show -((1 / 25 : ℝ) * Pr) = -(Pr / 25) by ring]
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num))
      (Real.rpow_nonneg (by linarith) _)
  have hErfr : Er * fr ≤ 30600 * Pr ^ 2 * x ^ (-(2 : ℝ)) *
      (30600 * Real.exp (-((1 / 25 : ℝ) * Pr)) * (x / 2) ^ α) :=
    mul_le_mul h1 h2 hfr0.le (by positivity)
  have hc0 := innerC0_bounds
  have hrr : |10200 * (1 + |innerC0 + Pr * (x - 1)|)| ≤ 30600 * Pr * (1 + x) := by
    rw [abs_of_pos (by positivity)]
    have ha1 : |innerC0 + Pr * (x - 1)| ≤ |innerC0| + Pr * (x - 1) :=
      (abs_add_le _ _).trans (by
        rw [abs_mul, abs_of_pos hPr0, abs_of_nonneg (show 0 ≤ x - 1 by linarith)])
    have ha2 : |innerC0| ≤ 5 / 4 := abs_le.mpr ⟨by linarith [hc0.1], by linarith [hc0.2]⟩
    have hPrx : Pr * (x - 1) ≤ Pr * x := mul_le_mul_of_nonneg_left (by linarith) hPr0.le
    have h3 : 1 + |innerC0 + Pr * (x - 1)| ≤ 3 * Pr * (1 + x) := by nlinarith
    linarith
  have hrt := remote_reaction_tail (Ef := Er * fr) (rr := 10200 * (1 + |innerC0 + Pr * (x - 1)|))
    (C := 30600) (P := Pr) (c := 1 / 25) (α := α) hx2 (by norm_num) hPr0.le hα hErfr hrr
  rw [abs_of_pos (by positivity : (0 : ℝ) < 10200 * (1 + |innerC0 + Pr * (x - 1)|))] at hrt
  have hPr_to_Ps : 3 / 2 * (30600 : ℝ) ^ 3 * Pr ^ 3 * Real.exp (-((1 / 25 : ℝ) * Pr)) ≤
      12 * (30600 : ℝ) ^ 3 * Ps ^ 3 * Real.exp (-(Ps / 50)) := by
    have hpow3 : Pr ^ 3 ≤ (2 * Ps) ^ 3 := pow_le_pow_left₀ hPr0.le hPr_le 3
    have hexp : Real.exp (-((1 / 25 : ℝ) * Pr)) ≤ Real.exp (-(Ps / 50)) :=
      Real.exp_le_exp.mpr (by linarith)
    calc 3 / 2 * (30600 : ℝ) ^ 3 * Pr ^ 3 * Real.exp (-((1 / 25 : ℝ) * Pr))
        ≤ 3 / 2 * (30600 : ℝ) ^ 3 * (2 * Ps) ^ 3 * Real.exp (-(Ps / 50)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow3 (by positivity)) hexp (Real.exp_pos _).le (by positivity)
      _ = 12 * (30600 : ℝ) ^ 3 * Ps ^ 3 * Real.exp (-(Ps / 50)) := by ring
  calc 10200 * (1 + |innerC0 + Pr * (x - 1)|) * (Er * fr)
      = (Er * fr) * (10200 * (1 + |innerC0 + Pr * (x - 1)|)) := by ring
    _ ≤ 3 / 2 * (30600 : ℝ) ^ 3 * Pr ^ 3 * Real.exp (-((1 / 25 : ℝ) * Pr)) := hrt
    _ ≤ 12 * (30600 : ℝ) ^ 3 * Ps ^ 3 * Real.exp (-(Ps / 50)) := hPr_to_Ps
    _ ≤ (1 / 3 : ℝ) * Ps ^ (-A) := hTail

end Helpers

/-! ### Unconditional constructed-family Corollary `mixedreactv4:bounded` -/

section MixedReactBoundedFamily

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 4000000 in
/-- Uniform derivative bounds along a unit-`a` segment for the three scalar multipliers of
Corollary `mixedreactv4:bounded` (`b₁`, `b₂` on `[0, 2]`, and `τ` on `(2, ∞)`), proved
unconditionally for the constructed family `hF : ColdFamily K K'`. -/
theorem mixedreactv4_multiplier_bounds (hF : ColdFamily K K') {A : ℝ} (hA : 0 < A) :
    ∃ C > 0, ∃ β₁ > 0, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      ∀ s t : ℝ, β₁ ≤ Real.exp s → β₁ ≤ Real.exp t →
        |(mZero K K' (Real.exp t) ν).2.2.2.1 - (mZero K K' (Real.exp s) ν).2.2.2.1| ≤ 1 →
        let βs := Real.exp s
        let βt := Real.exp t
        let as := (mZero K K' βs ν).2.2.2.1
        let Ps := Pstar as
        let Es := profE K K' βs ν (mZero K K' βs ν)
        let Et := profE K K' βt ν (mZero K K' βt ν)
        let Fs := fun x => Es x * asmF K K' βs ν (mZero K K' βs ν) (max x 0)
        let Ft := fun x => Et x * asmF K K' βt ν (mZero K K' βt ν) (max x 0)
        (∀ x : ℝ, |(Et x - Es x) / √(Es x)| ≤ C * as ^ 2 * Ps * |t - s|) ∧
        (∀ x : ℝ, x ≤ 2 → |(Ft x - Fs x) / √(Es x)| ≤ C * as ^ 2 * Ps * |t - s|) ∧
        (∀ x : ℝ, 2 < x → |Ft x - Fs x| ≤ (1 / 3 : ℝ) * Ps ^ (-A) * |t - s|) := by
  obtain ⟨βT, hκ, hTH⟩ := thermal_halfratio hF
  obtain ⟨βP, hPF⟩ := param_functions hF
  obtain ⟨βG, -, hFG⟩ := fixedCut_global hF
  obtain ⟨βH, hHot3⟩ := hot_profile_family hF (B := 3) (by norm_num)
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hA_asm⟩ := asm_facts hF
  obtain ⟨_CFa, -, βFa, hFa⟩ := Fa_family hF
  set θ : ℝ := Real.exp (-(11 / 20)) - 1 / 2 with hθdef
  have hθ0 : 0 < θ := by linarith
  set Kc : ℝ := 16 / θ with hKcdef
  have hKc0 : 0 < Kc := by positivity
  set Kmax : ℝ := max Kc 300 with hKmaxdef
  have hKmax300 : 300 ≤ Kmax := le_max_right _ _
  have hKmaxKc : Kc ≤ Kmax := le_max_left _ _
  obtain ⟨P₀, -, hTail⟩ := exp_tail_le_inv_rpow hA (by positivity : (0 : ℝ) ≤ 12 * (30600 : ℝ) ^ 3)
  set C₁ : ℝ := 6400000000 * (1 + 1 / θ) + 6000000
  set C₂a : ℝ := 4 * 10 ^ 6 * 4 * 10200 * 8 * (1 + 2 / θ)
  set C₂b : ℝ := 4 * 10 ^ 6 * (8 + 360 * Kmax) * (10200 * (3 + 2 * Kmax))
  set C₂c : ℝ := 10 ^ 4 * 24 * 10200 * 5
  set C : ℝ := max C₁ (max C₂a (max C₂b C₂c))
  have hC0 : 0 < C := lt_of_lt_of_le (by positivity : 0 < C₁) (le_max_left _ _)
  set β_cut : ℝ := Real.exp (384 * Kmax + 110)
  set β₁ : ℝ := max (max (max βT βP) (max βG βH))
    (max (max (max βZ βA) βFa) (max (max P₀ β_cut) 2))
  have hβ₁pos : 0 < β₁ :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  refine ⟨C, hC0, β₁, hβ₁pos, fun ν hν s t hs ht hdiff => ?_⟩
  have hν0 : 0 < ν := by linarith [hν.1]
  have hle_T : βT ≤ β₁ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
  have hle_P : βP ≤ β₁ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
  have hle_G : βG ≤ β₁ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
  have hle_H : βH ≤ β₁ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
  have hle_Z : βZ ≤ β₁ :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) (le_max_right _ _)
  have hle_A : βA ≤ β₁ :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) (le_max_right _ _)
  have hle_Fa : βFa ≤ β₁ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)
  have hle_P₀ : P₀ ≤ β₁ :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) (le_max_right _ _)
  have hle_cut : β_cut ≤ β₁ :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) (le_max_right _ _)
  have hle_two : 2 ≤ β₁ := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  set βs := Real.exp s
  set βt := Real.exp t
  set as := (mZero K K' βs ν).2.2.2.1
  set Ps := Pstar as
  set Es := profE K K' βs ν (mZero K K' βs ν)
  set Et := profE K K' βt ν (mZero K K' βt ν)
  set Fs := fun x => Es x * asmF K K' βs ν (mZero K K' βs ν) (max x 0)
  set Ft := fun x => Et x * asmF K K' βt ν (mZero K K' βt ν) (max x 0)
  set lo := min s t
  set hi := max s t
  have hs_mem : s ∈ Icc lo hi := ⟨min_le_left _ _, le_max_left _ _⟩
  have ht_mem : t ∈ Icc lo hi := ⟨min_le_right _ _, le_max_right _ _⟩
  have hβr_ge : ∀ r ∈ Icc lo hi, β₁ ≤ Real.exp r := fun r hr => by
    have hlo : β₁ ≤ Real.exp lo := by
      unfold lo; rcases le_total s t with hst | hts
      · rwa [min_eq_left hst]
      · rwa [min_eq_right hts]
    exact hlo.trans (Real.exp_le_exp.mpr hr.1)
  have hmono_a : StrictMonoOn (fun β => (mZero K K' β ν).2.2.2.1) (Ici βG) := (hFG ν hν).1
  have har_near : ∀ r ∈ Icc lo hi, |(mZero K K' (Real.exp r) ν).2.2.2.1 - as| ≤ 1 := fun r hr => by
    have h1 : βG ≤ Real.exp lo := hle_G.trans (hβr_ge lo ⟨le_rfl, min_le_max⟩)
    have h2 : βG ≤ Real.exp r := hle_G.trans (hβr_ge r hr)
    have h3 : βG ≤ Real.exp hi := hle_G.trans (hβr_ge hi ⟨min_le_max, le_rfl⟩)
    have hlo_le := hmono_a.monotoneOn h1 h2 (Real.exp_le_exp.mpr hr.1)
    have hhi_le := hmono_a.monotoneOn h2 h3 (Real.exp_le_exp.mpr hr.2)
    have hdiff' := abs_le.mp hdiff
    rw [abs_le]
    rcases le_total s t with hst | hts
    · rw [show lo = s from min_eq_left hst] at hlo_le
      rw [show hi = t from max_eq_right hst] at hhi_le
      constructor <;> linarith
    · rw [show lo = t from min_eq_right hts] at hlo_le
      rw [show hi = s from max_eq_left hts] at hhi_le
      constructor <;> linarith
  obtain ⟨hys, hys0⟩ := hZ βs (hle_Z.trans hs) ν hν
  have Fas := hA_asm βs (hle_A.trans hs) ν hν _ hys hys0
  have has50 : 50000 ≤ as := Fas.ha
  have has0 : 0 < as := by linarith
  have hPs8 : 10 ^ 8 ≤ Ps := Fas.hPb
  have hPs0 : 0 < Ps := by linarith
  have hlogPs_pos : 0 < Real.log Ps := Real.log_pos (by linarith)
  have hlogPs_le_as : Real.log Ps ≤ as := log_Pstar_le (by linarith)
  have hβs_le_Ps : βs ≤ Ps := by
    have h1 := (abs_le.mp Fas.hPβ).1
    have h2 : 50000 * βs ≤ βs * as := by
      have := mul_le_mul_of_nonneg_left has50 Fas.hβ.le; linarith
    linarith [Fas.hβ]
  have hPs_ge_P₀ : P₀ ≤ Ps := (hle_P₀.trans hs).trans hβs_le_Ps
  have has_big : 384 * Kmax + 100 ≤ as := by
    have hlogβs : 384 * Kmax + 110 ≤ Real.log βs := by
      have h := Real.log_le_log (Real.exp_pos _) (hle_cut.trans hs)
      rwa [Real.log_exp] at h
    have hloglog : Real.log (Real.log βs) ≤ Real.log βs - 1 :=
      Real.log_le_sub_one_of_pos (by linarith [Fas.hlog])
    have hab : -(Real.log (Real.log βs) + 7) ≤ as - 2 * Real.log βs := (abs_le.mp Fas.haβ).1
    linarith [Fas.hlog]
  have hKmax_step : Kmax * Real.log Ps / Ps ≤ 1 / as := by
    have hP4 : as ^ 4 / 384 ≤ Ps := Pstar_ge_pow4 (by linarith)
    rw [div_le_div_iff₀ hPs0 has0]
    have h1 : Kmax * Real.log Ps * as ≤ Kmax * as ^ 2 := by
      calc Kmax * Real.log Ps * as ≤ Kmax * as * as :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogPs_le_as (by linarith)) has0.le
        _ = Kmax * as ^ 2 := by ring
    have h2 : 384 * Kmax ≤ as ^ 2 := by
      have : as ≤ as ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
      linarith
    have h3 : Kmax * as ^ 2 ≤ as ^ 4 / 384 := by
      have := mul_le_mul_of_nonneg_right h2 (sq_nonneg as)
      linarith
    linarith
  have hKmax_half : Kmax * Real.log Ps / Ps ≤ 1 / 2 :=
    hKmax_step.trans ((div_le_div_iff₀ has0 two_pos).mpr (by linarith))
  have hKc_step : Kc * Real.log Ps / Ps ≤ 1 / as :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hKmaxKc hlogPs_pos.le) hPs0.le).trans hKmax_step
  have hKc_half : Kc * Real.log Ps / Ps ≤ 1 / 2 :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hKmaxKc hlogPs_pos.le) hPs0.le).trans hKmax_half
  have h300_one : 300 * Real.log Ps / Ps ≤ 1 := by
    have h1 : 300 * Real.log Ps / Ps ≤ Kmax * Real.log Ps / Ps :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hKmax300 hlogPs_pos.le) hPs0.le
    linarith
  -- Step lemma at intermediate `r ∈ [lo, hi]` and `x ≥ 0`
  have hstep : ∀ r ∈ Icc lo hi, ∀ x : ℝ, 0 ≤ x →
      let βr := Real.exp r
      let yr := mZero K K' βr ν
      let Er := Real.exp (asmW K K' βr ν yr x)
      ∃ wd rd : ℝ,
        HasDerivAt (fun u => Real.exp (asmW K K' (Real.exp u) ν (mZero K K' (Real.exp u) ν) x))
          (Er * (βr * wd)) r ∧
        HasDerivAt (fun u => Real.exp (asmW K K' (Real.exp u) ν (mZero K K' (Real.exp u) ν) x) *
            asmF K K' (Real.exp u) ν (mZero K K' (Real.exp u) ν) x)
          (ν * (βr * rd)) r ∧
        |Er * (βr * wd) / √(Real.exp (asmW K K' βs ν (mZero K K' βs ν) x))| ≤ C * as ^ 2 * Ps ∧
        (x ≤ 2 → |ν * (βr * rd) / √(Real.exp (asmW K K' βs ν (mZero K K' βs ν) x))| ≤ C * as ^ 2 * Ps) ∧
        (2 < x → |ν * (βr * rd)| ≤ (1 / 3 : ℝ) * Ps ^ (-A)) := by
    intro r hr x hx0
    set βr := Real.exp r
    set yr := mZero K K' βr ν
    set ar := yr.2.2.2.1
    set Pr := Pstar ar
    set Er := Real.exp (asmW K K' βr ν yr x)
    set fr := asmF K K' βr ν yr x
    set Esx := Real.exp (asmW K K' βs ν (mZero K K' βs ν) x)
    have hβr : β₁ ≤ βr := hβr_ge r hr
    have hnear : |ar - as| ≤ 1 := har_near r hr
    have hnear' : |as - ar| ≤ 1 := by rwa [abs_sub_comm]
    obtain ⟨hyr, hyr0⟩ := hZ βr (hle_Z.trans hβr) ν hν
    have Far := hA_asm βr (hle_A.trans hβr) ν hν _ hyr hyr0
    obtain ⟨hPr_le, hTH_c, hTH_h⟩ := hTH ν hν βs βr (hle_T.trans hs) (hle_T.trans hβr) hnear
    obtain ⟨hPs_le, -, -⟩ := hTH ν hν βr βs (hle_T.trans hβr) (hle_T.trans hs) hnear'
    obtain ⟨wd, -, rd, hwd, -, hrd, hwd_bd, -, hrd_bd⟩ := hPF βr (hle_P.trans hβr) ν hν x hx0
    have hPr0 : 0 < Pr := Far.Pb_pos
    have hEs_pos : 0 < Esx := Real.exp_pos _
    have hsqEs_pos : 0 < √Esx := Real.sqrt_pos.mpr hEs_pos
    have hEr0 : 0 < Er := Real.exp_pos _
    have hfr0 : 0 < fr := Far.fpos x hx0
    have hdE : HasDerivAt
        (fun u => Real.exp (asmW K K' (Real.exp u) ν (mZero K K' (Real.exp u) ν) x))
        (Er * (βr * wd)) r := by
      have h1 : HasDerivAt (fun u => asmW K K' (Real.exp u) ν (mZero K K' (Real.exp u) ν) x)
          (wd * Real.exp r) r := by
        simpa only [Function.comp_def] using hwd.comp r (Real.hasDerivAt_exp r)
      exact h1.exp.congr_deriv (by change Real.exp (asmW K K' βr ν yr x) * (wd * βr) = Er * (βr * wd); ring)
    have hdF : HasDerivAt
        (fun u => Real.exp (asmW K K' (Real.exp u) ν (mZero K K' (Real.exp u) ν) x) *
            asmF K K' (Real.exp u) ν (mZero K K' (Real.exp u) ν) x)
        (ν * (βr * rd)) r := by
      have h0 : HasDerivAt
          (fun u => 1 / ν * Real.exp (asmW K K' (Real.exp u) ν (mZero K K' (Real.exp u) ν) x) *
            asmF K K' (Real.exp u) ν (mZero K K' (Real.exp u) ν) x)
          (rd * Real.exp r) r := by
        simpa only [Function.comp_def] using hrd.comp r (Real.hasDerivAt_exp r)
      have h1 := h0.const_mul ν
      have heq : (fun u => ν * (1 / ν * Real.exp (asmW K K' (Real.exp u) ν
            (mZero K K' (Real.exp u) ν) x) *
            asmF K K' (Real.exp u) ν (mZero K K' (Real.exp u) ν) x)) =
          fun u => Real.exp (asmW K K' (Real.exp u) ν (mZero K K' (Real.exp u) ν) x) *
            asmF K K' (Real.exp u) ν (mZero K K' (Real.exp u) ν) x := by
        funext u; field_simp
      rw [heq] at h1
      exact h1.congr_deriv (by change ν * (rd * βr) = ν * (βr * rd); ring)
    have hνrd_bd : |ν * (βr * rd)| ≤ 10200 * (1 + |innerC0 + Pr * (x - 1)|) * (Er * fr) := by
      rw [abs_mul, abs_of_pos hν0]
      refine (mul_le_mul_of_nonneg_left hrd_bd hν0.le).trans (le_of_eq ?_)
      change ν * (10200 * (1 + |innerC0 + Pr * (x - 1)|) * (1 / ν * Er * fr)) =
        10200 * (1 + |innerC0 + Pr * (x - 1)|) * (Er * fr)
      field_simp
    -- (1) Bound on `b₁` derivative
    have hB1 : |Er * (βr * wd) / √Esx| ≤ C * as ^ 2 * Ps := by
      have h1 := deriv_b1_step has50 (by linarith) hPr0 hPr_le hEr0 hEs_pos hθ0 hx0 hwd_bd
        (fun hx1 => (hTH_c x ⟨hx0, hx1⟩).2) (fun hx1 => hTH_h x hx1)
      have hC1C : C₁ ≤ C := le_max_left _ _
      have ha1 : as ≤ as ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
      calc |Er * (βr * wd) / √Esx| ≤ C₁ * as * Ps := h1
        _ ≤ C * as ^ 2 * Ps :=
            mul_le_mul_of_nonneg_right (mul_le_mul hC1C ha1 has0.le hC0.le) hPs0.le
    -- (2) Bound on `b₂` derivative (`x ≤ 2`)
    have hB2 : x ≤ 2 → |ν * (βr * rd) / √Esx| ≤ C * as ^ 2 * Ps := by
      intro hx2
      rw [abs_div, abs_of_pos hsqEs_pos]
      have hmain : |ν * (βr * rd)| / √Esx ≤ (Er / √Esx) * fr * (10200 * (1 + |innerC0 + Pr * (x - 1)|)) := by
        calc |ν * (βr * rd)| / √Esx
            ≤ (10200 * (1 + |innerC0 + Pr * (x - 1)|) * (Er * fr)) / √Esx :=
              div_le_div_of_nonneg_right hνrd_bd hsqEs_pos.le
          _ = (Er / √Esx) * fr * (10200 * (1 + |innerC0 + Pr * (x - 1)|)) := by ring
      refine hmain.trans ?_
      set xc : ℝ := 1 - Kc * Real.log Ps / Ps
      set xh : ℝ := 1 + 300 * Real.log Ps / Ps
      rcases le_or_gt x xc with hxc | hxc
      · have hx1 : x ≤ 1 := hxc.trans (by unfold xc; linarith [div_pos (mul_pos hKc0 hlogPs_pos) hPs0])
        have hfr4 : fr ≤ 4 * Ps := ((asmF_bounds_from_facts Far).1 x ⟨hx0, hx1⟩).trans (by linarith)
        have h1 := deriv_b2_cold_step has50 hPs8 hPr0 hPr_le hEs_pos hfr0 hθ0 hx0 hxc hKc_step hfr4
          (fun hx1' => (hTH_c x ⟨hx0, hx1'⟩).2)
        have hC2aC : C₂a ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
        have haP : as ≤ as ^ 2 * Ps :=
          (le_self_pow₀ (by linarith) (by norm_num)).trans (le_mul_of_one_le_right (sq_nonneg as) (by linarith))
        calc (Er / √Esx) * fr * (10200 * (1 + |innerC0 + Pr * (x - 1)|))
            ≤ C₂a * as := h1
          _ ≤ C * (as ^ 2 * Ps) := mul_le_mul hC2aC haP has0.le hC0.le
          _ = C * as ^ 2 * Ps := by ring
      · rcases le_or_gt x xh with hxh | hxh
        · -- Middle strip `xc < x ≤ xh`
          have hfr1_at1 : asmF K K' βr ν yr 1 ≤ 8 := (asmF_bounds_from_facts Far).2
          have hxc_half : (1 / 2 : ℝ) ≤ xc := by unfold xc; linarith
          have hxh_two : xh ≤ 2 := by unfold xh; linarith
          have hFa_pt := (hFa βr (hle_Fa.trans hβr) ν hν).1
          have hlip_f : |fr - asmF K K' βr ν yr 1| ≤ 180 * Pr * |x - 1| :=
            lip_of_local_deriv (g := fun ξ => asmF K K' βr ν yr ξ) (lo := xc) (hi := xh) (C := 180 * Pr)
              (fun ξ hξ => by
                have hξhalf : (1 / 2 : ℝ) ≤ ξ := hxc_half.trans hξ.1
                have hξ2 : ξ ≤ 2 := hξ.2.trans hxh_two
                refine ⟨asmF' K K' βr ν yr ξ, (Far.ode ξ (by linarith)).1, ?_⟩
                have hpt := (hFa_pt ξ (by linarith)).1
                rw [abs_mul, abs_of_pos (by linarith)] at hpt
                have h1 : (1 / 2 : ℝ) * |asmF' K K' βr ν yr ξ| ≤ ξ * |asmF' K K' βr ν yr ξ| :=
                  mul_le_mul_of_nonneg_right hξhalf (abs_nonneg _)
                have h2 : 30 * Pr * (1 + ξ) ≤ 90 * Pr := by
                  have := mul_le_mul_of_nonneg_left (by linarith : 1 + ξ ≤ 3) (by positivity : (0 : ℝ) ≤ 30 * Pr)
                  linarith
                linarith)
              ⟨by unfold xc; linarith [div_pos (mul_pos hKc0 hlogPs_pos) hPs0],
                by unfold xh; exact le_add_of_nonneg_right (by positivity)⟩
              ⟨hxc.le, hxh⟩
          have hfr_ub : fr ≤ 8 + 180 * Pr * |x - 1| := by
            have := (abs_le.mp hlip_f).2; linarith
          have h1 := deriv_b2_mid_step has50 hPs8 hPr0 hPr_le hEs_pos hfr0 hKc0 hKmaxKc hKmax300
            hθ0 hx0 hxc hxh hfr_ub (fun hx1 => (hTH_c x ⟨hx0, hx1⟩).2) (fun hx1 => hTH_h x hx1)
          have hC2bC : C₂b ≤ C :=
            le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
          exact h1.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC2bC (sq_nonneg as)) hPs0.le)
        · -- Hot strip `xh < x ≤ 2`
          have hx1 : 1 ≤ x := by
            unfold xh at hxh
            have h300p : 0 < 300 * Real.log Ps / Ps := by positivity
            linarith
          have hβr_le_Pr : βr ≤ Pr := by
            have h1 := (abs_le.mp Far.hPβ).1
            have h2 : 50000 * βr ≤ βr * ar := by
              have := mul_le_mul_of_nonneg_left Far.ha Far.hβ.le; linarith
            linarith [Far.hβ]
          have hxh_ge : aR βr yr + 20 * 3 * Real.log Pr / Pr ≤ x :=
            (hot_cut_le_xh Far.hβ hPs8 Far.hPb hβr_le_Pr hPr_le hPs_le Far.hηR).trans hxh.le
          obtain ⟨hμa_le, hhot_pt⟩ := hHot3 βr (hle_H.trans hβr) ν hν
          have hfr_hot := (hhot_pt x hxh_ge).1
          have h1x_pow : (1 + x) ^ (mMu K ν ar yr.2.2.1 / ar) ≤ 3 := by
            calc (1 + x) ^ (mMu K ν ar yr.2.2.1 / ar) ≤ (1 + x) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
              _ = 1 + x := Real.rpow_one _
              _ ≤ 3 := by linarith
          have hPr_neg3 : Pr ^ (-(3 : ℝ)) ≤ 8 * Ps ^ (-(3 : ℝ)) := by
            have h1 : Pr ^ (-(3 : ℝ)) ≤ (Ps / 2) ^ (-(3 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
            refine h1.trans (le_of_eq ?_)
            rw [div_eq_mul_inv, Real.mul_rpow hPs0.le (by norm_num),
              Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg]
            norm_num; ring
          have hfr_le : fr ≤ 24 * Ps ^ (-(3 : ℝ)) := by
            calc fr ≤ Pr ^ (-(3 : ℝ)) * (1 + x) ^ (mMu K ν ar yr.2.2.1 / ar) := hfr_hot
              _ ≤ (8 * Ps ^ (-(3 : ℝ))) * 3 :=
                  mul_le_mul hPr_neg3 h1x_pow (Real.rpow_nonneg (by linarith) _) (by positivity)
              _ = 24 * Ps ^ (-(3 : ℝ)) := by ring
          have h1 := deriv_b2_hot_step hPs8 hPr0 hPr_le hPs_le hEs_pos hfr0 hx1 hx2 hfr_le
            (hTH_h x hx1)
          have hC2cC : C₂c ≤ C :=
            le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
          have ha2 : 1 ≤ as ^ 2 := one_le_pow₀ (by linarith : (1 : ℝ) ≤ as)
          calc (Er / √Esx) * fr * (10200 * (1 + |innerC0 + Pr * (x - 1)|))
              ≤ C₂c * Ps := h1
            _ ≤ C * as ^ 2 * Ps :=
                mul_le_mul_of_nonneg_right (hC2cC.trans (le_mul_of_one_le_right hC0.le ha2)) hPs0.le
    -- (3) Bound on `τ` derivative (`2 < x`)
    have hB3 : 2 < x → |ν * (βr * rd)| ≤ (1 / 3 : ℝ) * Ps ^ (-A) := by
      intro hx2
      have hhotA1 : hotA βr yr.1 yr.2.1 ≤ 1 := by
        refine Far.hA.2.trans ?_
        rw [div_le_one (by positivity : (0 : ℝ) < βr ^ 3)]
        have hβ2 : (2 : ℝ) ≤ βr := hle_two.trans hβr
        have h8 : (2 : ℝ) ^ 3 ≤ βr ^ 3 := pow_le_pow_left₀ (by norm_num) hβ2 3
        linarith
      have hfr_hot : fr ≤ Real.exp (-(Pr / 25)) * (x / 2) ^ (mMu K ν ar yr.2.2.1 / ar) := by
        refine (Far.hotf2 x hx2.le).trans ?_
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hhotA1 (Real.exp_pos _).le |>.trans (by rw [one_mul]))
          (Real.rpow_nonneg (by linarith) _)
      have hα : mMu K ν ar yr.2.2.1 / ar ≤ 1 / 4 := by
        rw [div_le_iff₀ (by linarith [Far.ha])]; linarith [Far.hμ.2]
      exact hνrd_bd.trans (deriv_tau_remote_step hPs0 (by linarith [Far.hPb]) hPr_le hPs_le hfr0 hx2 hα
        (Far.hotE x (Far.hR2.le.trans hx2.le)).2 hfr_hot (hTail Ps hPs_ge_P₀))
    exact ⟨wd, rd, hdE, hdF, hB1, hB2, hB3⟩
  -- Apply `lip_of_local_deriv` in `u ∈ [lo, hi]` at every `x : ℝ`
  refine ⟨?_, ?_, ?_⟩
  · intro x
    set y := max x 0
    have hy0 : 0 ≤ y := le_max_right x 0
    change |(Real.exp (asmW K K' (Real.exp t) ν (mZero K K' (Real.exp t) ν) y) -
        Real.exp (asmW K K' (Real.exp s) ν (mZero K K' (Real.exp s) ν) y)) /
      √(Real.exp (asmW K K' βs ν (mZero K K' βs ν) y))| ≤ C * as ^ 2 * Ps * |t - s|
    have hlip := lip_of_local_deriv
      (g := fun u => Real.exp (asmW K K' (Real.exp u) ν (mZero K K' (Real.exp u) ν) y) /
        √(Real.exp (asmW K K' βs ν (mZero K K' βs ν) y)))
      (lo := lo) (hi := hi) (C := C * as ^ 2 * Ps)
      (fun r hr => by
        obtain ⟨wd, -, hdE, -, hB1, -, -⟩ := hstep r hr y hy0
        exact ⟨_, hdE.div_const _, hB1⟩)
      hs_mem ht_mem
    simpa only [sub_div] using hlip
  · intro x hx2
    set y := max x 0
    have hy0 : 0 ≤ y := le_max_right x 0
    have hy2 : y ≤ 2 := max_le hx2 (by norm_num)
    change |(Real.exp (asmW K K' (Real.exp t) ν (mZero K K' (Real.exp t) ν) y) *
          asmF K K' (Real.exp t) ν (mZero K K' (Real.exp t) ν) y -
        Real.exp (asmW K K' (Real.exp s) ν (mZero K K' (Real.exp s) ν) y) *
          asmF K K' (Real.exp s) ν (mZero K K' (Real.exp s) ν) y) /
      √(Real.exp (asmW K K' βs ν (mZero K K' βs ν) y))| ≤ C * as ^ 2 * Ps * |t - s|
    have hlip := lip_of_local_deriv
      (g := fun u => (Real.exp (asmW K K' (Real.exp u) ν (mZero K K' (Real.exp u) ν) y) *
          asmF K K' (Real.exp u) ν (mZero K K' (Real.exp u) ν) y) /
        √(Real.exp (asmW K K' βs ν (mZero K K' βs ν) y)))
      (lo := lo) (hi := hi) (C := C * as ^ 2 * Ps)
      (fun r hr => by
        obtain ⟨-, rd, -, hdF, -, hB2, -⟩ := hstep r hr y hy0
        exact ⟨_, hdF.div_const _, hB2 hy2⟩)
      hs_mem ht_mem
    simpa only [sub_div] using hlip
  · intro x hx2
    have hx0 : 0 ≤ x := by linarith
    have hmax : max x 0 = x := max_eq_left hx0
    change |Real.exp (asmW K K' (Real.exp t) ν (mZero K K' (Real.exp t) ν) (max x 0)) *
          asmF K K' (Real.exp t) ν (mZero K K' (Real.exp t) ν) (max x 0) -
        Real.exp (asmW K K' (Real.exp s) ν (mZero K K' (Real.exp s) ν) (max x 0)) *
          asmF K K' (Real.exp s) ν (mZero K K' (Real.exp s) ν) (max x 0)| ≤
      (1 / 3 : ℝ) * Ps ^ (-A) * |t - s|
    rw [hmax]
    exact lip_of_local_deriv
      (g := fun u => Real.exp (asmW K K' (Real.exp u) ν (mZero K K' (Real.exp u) ν) x) *
          asmF K K' (Real.exp u) ν (mZero K K' (Real.exp u) ν) x)
      (lo := lo) (hi := hi) (C := (1 / 3 : ℝ) * Ps ^ (-A))
      (fun r hr => by
        obtain ⟨-, rd, -, hdF, -, -, hB3⟩ := hstep r hr x hx0
        exact ⟨_, hdF, hB3 hx2⟩)
      hs_mem ht_mem

set_option maxHeartbeats 4000000 in
/-- **Corollary `mixedreactv4:bounded`** (*A bounded mixed reaction factor with a negligible
remainder*, paper lines 20210–20312), proved **unconditionally for the constructed family**
`hF : ColdFamily K K'`: for every fixed `A > 0`, there exist `C > 0` and `β₁ > 0` such that
for every `ν ∈ [1/2, 1]` and every pair of logarithmic profile parameters `s, t` with
`exp s ≥ β₁`, `exp t ≥ β₁`, and `|a_t - a_s| ≤ 1` (`δ = |t - s|`):
1. There exist `Pr_s, Pr_t : CoupledProfile` matching the assembled profiles at `exp s, exp t`,
   bounded measurable multipliers `b₁, b₂, τ : ℝ → ℝ`, and bounded operators
   `B_{t,s} : X_s² →L[ℂ] X_s` and `T_{t,s} : X_s² →L[ℂ] X_s²` satisfying (`mixedreactv4:boundednorms`):
   `‖B_{t,s}‖ ≤ C * a_s ^ 2 * P_s * δ` and `‖T_{t,s}‖ ≤ P_s ^ (-A) * δ`.
2. On the common free oscillator domain `(ouDomain ha_s).prod (ouDomain ha_s)` realized in the
   single space `X_s²`, (`mixedreactv4:boundedidentity`) holds exactly:
   `𝓛_{t;s} w - 𝓛_s w = (a_t - a_s) • (-dilProd ha_s w) + (μ_t - μ_s) • (w.1, 0)`
   `  + burnSource ν Pr_s (B_{t,s} w) + T_{t,s} w`.
3. For all `x ∈ ℝ` and all values `(u, v, u', v', u'', v'') ∈ ℂ⁶`, the exact same identity holds
   pointwise for the actual physical differential expressions on smooth (even compactly supported)
   columns. -/
theorem mixedreactv4_bounded (hF : ColdFamily K K') {A : ℝ} (hA : 0 < A) :
    ∃ C > 0, ∃ β₁ > 0, ∀ ν : ℝ, (hν : ν ∈ Icc (1 / 2 : ℝ) 1) →
      ∀ s t : ℝ, β₁ ≤ Real.exp s → β₁ ≤ Real.exp t →
        |(mZero K K' (Real.exp t) ν).2.2.2.1 - (mZero K K' (Real.exp s) ν).2.2.2.1| ≤ 1 →
        let βs := Real.exp s
        let βt := Real.exp t
        let as := (mZero K K' βs ν).2.2.2.1
        let at' := (mZero K K' βt ν).2.2.2.1
        let Ps := Pstar as
        let δ := |t - s|
        ∃ (ha_s : 0 < as) (Pr_s Pr_t : CoupledProfile),
          Pr_s.E = profE K K' βs ν (mZero K K' βs ν) ∧
          (∀ x, Pr_s.F x = profE K K' βs ν (mZero K K' βs ν) x *
            asmF K K' βs ν (mZero K K' βs ν) (max x 0)) ∧
          Pr_s.μ = mMu K ν as (mZero K K' βs ν).2.2.1 ∧
          Pr_t.E = profE K K' βt ν (mZero K K' βt ν) ∧
          (∀ x, Pr_t.F x = profE K K' βt ν (mZero K K' βt ν) x *
            asmF K K' βt ν (mZero K K' βt ν) (max x 0)) ∧
          Pr_t.μ = mMu K ν at' (mZero K K' βt ν).2.2.1 ∧
          ∃ (B : Lp ℂ 2 (ouMeasure as) × Lp ℂ 2 (ouMeasure as) →L[ℂ] Lp ℂ 2 (ouMeasure as))
            (T : Lp ℂ 2 (ouMeasure as) × Lp ℂ 2 (ouMeasure as) →L[ℂ]
              Lp ℂ 2 (ouMeasure as) × Lp ℂ 2 (ouMeasure as))
            (b₁ b₂ τ : ℝ → ℝ),
            ‖B‖ ≤ C * as ^ 2 * Ps * δ ∧
            ‖T‖ ≤ Ps ^ (-A) * δ ∧
            (∀ w : (ouDomain ha_s).prod (ouDomain ha_s),
              coupledOpFixedSpace ha_s hν.1 hν.2 Pr_t at' w - Pr_s.L ha_s hν.1 hν.2 w =
                ((at' - as : ℝ) : ℂ) • (-dilProd ha_s w) +
                ((Pr_t.μ - Pr_s.μ : ℝ) : ℂ) •
                  ((w : Lp ℂ 2 (ouMeasure as) × Lp ℂ 2 (ouMeasure as)).1,
                    (0 : Lp ℂ 2 (ouMeasure as))) +
                burnSource (a := as) ν Pr_s (B (w : Lp ℂ 2 (ouMeasure as) × Lp ℂ 2 (ouMeasure as))) +
                T (w : Lp ℂ 2 (ouMeasure as) × Lp ℂ 2 (ouMeasure as))) ∧
            (∀ (x : ℝ) (u v u' _v' u'' _v'' : ℂ),
              ((ν : ℂ) * u'' - (at' : ℂ) * (x : ℂ) * u' +
                  ((Pr_t.μ - Pr_t.E x : ℝ) : ℂ) * u - (Pr_t.F x : ℂ) * v) -
                ((ν : ℂ) * u'' - (as : ℂ) * (x : ℂ) * u' +
                  ((Pr_s.μ - Pr_s.E x : ℝ) : ℂ) * u - (Pr_s.F x : ℂ) * v) =
                ((at' - as : ℝ) : ℂ) * (-(x : ℂ) * u') +
                ((Pr_t.μ - Pr_s.μ : ℝ) : ℂ) * u -
                (√(Pr_s.E x) : ℂ) * ((b₁ x : ℂ) * u + (b₂ x : ℂ) * v) -
                (τ x : ℂ) * v) ∧
            (∀ (x : ℝ) (u v _u' v' _u'' v'' : ℂ),
              (v'' - (at' : ℂ) * (x : ℂ) * v' +
                  ((ν⁻¹ * Pr_t.E x : ℝ) : ℂ) * u + ((ν⁻¹ * Pr_t.F x : ℝ) : ℂ) * v) -
                (v'' - (as : ℂ) * (x : ℂ) * v' +
                  ((ν⁻¹ * Pr_s.E x : ℝ) : ℂ) * u + ((ν⁻¹ * Pr_s.F x : ℝ) : ℂ) * v) =
                ((at' - as : ℝ) : ℂ) * (-(x : ℂ) * v') +
                (ν : ℂ)⁻¹ * ((√(Pr_s.E x) : ℂ) * ((b₁ x : ℂ) * u + (b₂ x : ℂ) * v)) +
                (ν : ℂ)⁻¹ * ((τ x : ℂ) * v)) := by
  obtain ⟨Cm, hCm, βm, hβm0, hm⟩ := mixedreactv4_multiplier_bounds hF hA
  obtain ⟨βCP, hCP⟩ := coupledProfile_family hF
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hA_asm⟩ := asm_facts hF
  refine ⟨2 * Cm, by positivity, max (max βm βCP) (max βZ βA),
    lt_of_lt_of_le hβm0 (le_trans (le_max_left _ _) (le_max_left _ _)),
    fun ν hν s t hs ht hdiff => ?_⟩
  have hs_m : βm ≤ Real.exp s := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hs
  have ht_m : βm ≤ Real.exp t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
  have hs_CP : βCP ≤ Real.exp s := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hs
  have ht_CP : βCP ≤ Real.exp t := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht
  have hs_Z : βZ ≤ Real.exp s := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hs
  have hs_A : βA ≤ Real.exp s := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hs
  obtain ⟨hys, hys0⟩ := hZ (Real.exp s) hs_Z ν hν
  have Fas := hA_asm (Real.exp s) hs_A ν hν _ hys hys0
  have ha_s : 0 < (mZero K K' (Real.exp s) ν).2.2.2.1 := by linarith [Fas.ha]
  obtain ⟨Pr_s, hEs, -, hμs, hFs, hEs_cont, hFs_cont, -⟩ := hCP (Real.exp s) hs_CP ν hν
  obtain ⟨Pr_t, hEt, -, hμt, hFt, hEt_cont, hFt_cont, -⟩ := hCP (Real.exp t) ht_CP ν hν
  obtain ⟨hb₁_bd, hb₂_bd, hτ_bd⟩ := hm ν hν s t hs_m ht_m hdiff
  set as := (mZero K K' (Real.exp s) ν).2.2.2.1
  set Ps := Pstar as
  set δ := |t - s|
  have hPs0 : 0 < Ps := Pstar_pos ha_s
  have hEs_pos : ∀ x, 0 < Pr_s.E x := fun x => by rw [hEs]; exact Real.exp_pos _
  let b₁f : ℝ → ℝ := fun x => (Pr_t.E x - Pr_s.E x) / √(Pr_s.E x)
  let b₂f : ℝ → ℝ := fun x => if x ≤ 2 then (Pr_t.F x - Pr_s.F x) / √(Pr_s.E x) else 0
  let τf : ℝ → ℝ := fun x => if 2 < x then Pr_t.F x - Pr_s.F x else 0
  have hb₁_meas : Measurable b₁f :=
    ((hEt_cont.sub hEs_cont).div hEs_cont.sqrt (fun x => (Real.sqrt_pos.mpr (hEs_pos x)).ne')).measurable
  have hb₂_meas : Measurable b₂f :=
    Measurable.ite measurableSet_Iic
      (((hFt_cont.sub hFs_cont).div hEs_cont.sqrt (fun x => (Real.sqrt_pos.mpr (hEs_pos x)).ne')).measurable)
      measurable_const
  have hτ_meas : Measurable τf :=
    Measurable.ite measurableSet_Ioi (hFt_cont.sub hFs_cont).measurable measurable_const
  let b₁M : Mult := ⟨b₁f, hb₁_meas, Cm * as ^ 2 * Ps * δ, by positivity, fun x => by
    show |(Pr_t.E x - Pr_s.E x) / √(Pr_s.E x)| ≤ _
    rw [hEs, hEt]; exact hb₁_bd x⟩
  let b₂M : Mult := ⟨b₂f, hb₂_meas, Cm * as ^ 2 * Ps * δ, by positivity, fun x => by
    show |if x ≤ 2 then (Pr_t.F x - Pr_s.F x) / √(Pr_s.E x) else 0| ≤ _
    split_ifs with hx
    · rw [hFt x, hFs x, hEs]; exact hb₂_bd x hx
    · simp only [abs_zero]; positivity⟩
  let τM : Mult := ⟨τf, hτ_meas, (1 / 3 : ℝ) * Ps ^ (-A) * δ, by positivity, fun x => by
    show |if 2 < x then Pr_t.F x - Pr_s.F x else 0| ≤ _
    split_ifs with hx
    · rw [hFt x, hFs x]; exact hτ_bd x hx
    · simp only [abs_zero]; positivity⟩
  have hb₁_eq : ∀ x, √(Pr_s.E x) * b₁M.f x = Pr_t.E x - Pr_s.E x := fun x => by
    show √(Pr_s.E x) * ((Pr_t.E x - Pr_s.E x) / √(Pr_s.E x)) = Pr_t.E x - Pr_s.E x
    exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hEs_pos x)).ne'
  have hb₂τ_eq : ∀ x, √(Pr_s.E x) * b₂M.f x + τM.f x = Pr_t.F x - Pr_s.F x := fun x => by
    show √(Pr_s.E x) * (if x ≤ 2 then (Pr_t.F x - Pr_s.F x) / √(Pr_s.E x) else 0) +
      (if 2 < x then Pr_t.F x - Pr_s.F x else 0) = Pr_t.F x - Pr_s.F x
    by_cases hx : x ≤ 2
    · have hx' : ¬(2 < x) := not_lt.mpr hx
      simp only [hx, hx', ↓reduceIte, add_zero]
      exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hEs_pos x)).ne'
    · have hx' : 2 < x := lt_of_not_ge hx
      simp only [hx, hx', ↓reduceIte, mul_zero, zero_add]
  obtain ⟨hBnorm, hTnorm, hop_id⟩ :=
    coupledOp_diff_factorization ha_s hν.1 hν.2 Pr_s Pr_t b₁M b₂M τM hb₁_eq hb₂τ_eq
  refine ⟨ha_s, Pr_s, Pr_t, hEs, hFs, hμs, hEt, hFt, hμt, _, _, b₁f, b₂f, τf,
    ?_, ?_, hop_id, ?_, ?_⟩
  · refine hBnorm.trans (le_of_eq ?_)
    show Cm * as ^ 2 * Ps * δ + Cm * as ^ 2 * Ps * δ = 2 * Cm * as ^ 2 * Ps * δ
    ring
  · refine hTnorm.trans ?_
    show 2 * ((1 / 3 : ℝ) * Ps ^ (-A) * δ) ≤ Ps ^ (-A) * δ
    have hnn : 0 ≤ Ps ^ (-A) * δ := by positivity
    linarith
  · intro x u v u' v' u'' v''
    have h1 : (√(Pr_s.E x) : ℂ) * (b₁f x : ℂ) = ((Pr_t.E x - Pr_s.E x : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, hb₁_eq x]
    have h2 : (√(Pr_s.E x) : ℂ) * (b₂f x : ℂ) + (τf x : ℂ) = ((Pr_t.F x - Pr_s.F x : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_add, hb₂τ_eq x]
    push_cast at h1 h2 ⊢
    linear_combination h1 * u + h2 * v
  · intro x u v u' v' u'' v''
    have h1 : (√(Pr_s.E x) : ℂ) * (b₁f x : ℂ) = ((Pr_t.E x - Pr_s.E x : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, hb₁_eq x]
    have h2 : (√(Pr_s.E x) : ℂ) * (b₂f x : ℂ) + (τf x : ℂ) = ((Pr_t.F x - Pr_s.F x : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_add, hb₂τ_eq x]
    push_cast at h1 h2 ⊢
    linear_combination -((ν : ℂ)⁻¹ * h1 * u) - (ν : ℂ)⁻¹ * h2 * v

end MixedReactBoundedFamily

end ThermoBlowup.Wave2
