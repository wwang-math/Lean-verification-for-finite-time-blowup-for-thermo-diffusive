/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# The reference profile on logarithmic strips (for Lemma `coldgradv5:strip`)

The proof of Lemma `coldgradv5:strip` begins: "On the fixed outer logarithmic strip the actual
profile bounds give `f + |y_h| ≤ N(a)`, `E ≤ N(a)P²`, and the required spatial and first
parameter derivatives are at most `N(a)P`."  This file proves these facts for the constructed
family: on the strip `|c₀ + P_b(x − 1)| ≤ K_o log P_b`, `x ≥ 0`,

* `0 < f ≤ N(a)` and `|w₀ − w_f| ≤ N(a)` (from the inner comparison (H2) and the cold depth),
* `|x f′| + |x w₀′ + 2| ≤ N(a)P_b` (from (H5)),
* `|β ∂_β f| ≤ N(a) f` and `|β ∂_β w₀| ≤ N(a)` (from (H6)),

with `N(a) = C_S a` (resp. `C_S a⁷`), packaged in the structure `StripFacts`
(`log_strip_facts`: they hold for the constructed family for all large `β`).
-/
import ThermoBlowup.ColdGradFamily
import ThermoBlowup.LocalCoupling
import ThermoBlowup.ProfileH5
import ThermoBlowup.ProfileH6
import ThermoBlowup.MomentsCold

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

/-! ### The reference profile on a logarithmic strip -/

/-- The reference estimates on the logarithmic strip `|c₀ + P_b(x − 1)| ≤ K_o log P_b`, `x ≥ 0`
(with `ColdFacts` at the cut `K_o`): `0 < f ≤ N(a)`, `|w₀ − w_f| ≤ N(a)`,
`|xf′| + |xw₀′ + 2| ≤ N(a)P_b`, `|ḟ| ≤ N(a)f`, `|ẇ₀| ≤ N(a)`. -/
structure StripFacts (K K' : ℝ → ℝ → ℝ) (ν Ko CS β : ℝ) : Prop where
  cf : ColdFacts K K' ν Ko β
  hKoβ : Ko ≤ log β
  hstrip : ∀ x, 0 ≤ x →
    |innerC0 + Pstar (famA K K' ν β) * (x - 1)| ≤ Ko * log (Pstar (famA K K' ν β)) →
    0 < refF K K' ν β x ∧ refF K K' ν β x ≤ CS * famA K K' ν β ∧
    |refW K K' ν β x - refWmax K K' ν β| ≤ CS * famA K K' ν β ∧
    |x * refF' K K' ν β x| ≤ CS * famA K K' ν β ^ 7 * Pstar (famA K K' ν β) ∧
    |x * refW' K K' ν β x + 2| ≤ CS * famA K K' ν β ^ 7 * Pstar (famA K K' ν β) ∧
    (∃ fd, HasDerivAt (fun β' => refF K K' ν β' x) fd β ∧
      |β * fd| ≤ CS * famA K K' ν β * refF K K' ν β x) ∧
    (∃ wd, HasDerivAt (fun β' => refW K K' ν β' x) wd β ∧ |β * wd| ≤ CS * famA K K' ν β)

/-- `ϑ(η) ≤ 1 + |η|`. -/
lemma innerTheta_le_one_add_abs' (η : ℝ) : innerTheta η ≤ 1 + |η| := by
  have h := innerTheta_lip η 0
  rw [innerTheta_zero, sub_zero] at h
  have := (abs_le.mp h).2
  linarith

/-- The strip in the variable of the explicit scale `P_b` lies in the strip of width
`(2K_o + 10) log P` of the actual scale `P ∈ [P_b/2, 2P_b]`. -/
lemma strip_change_scale {Ko Pb P x : ℝ} (hKo : 7 ≤ Ko) (hKL : Ko ≤ log Pb)
    (hPb : 0 < Pb) (hP1 : Pb / 2 ≤ P) (hP2 : P ≤ 2 * Pb)
    (hx : |innerC0 + Pb * (x - 1)| ≤ Ko * log Pb) :
    |innerC0 + P * (x - 1)| ≤ (2 * Ko + 10) * log P := by
  have hc := innerC0_bounds
  have hP0 : 0 < P := by linarith
  have hlog2 : log 2 ≤ 1 := by
    have := Real.log_two_lt_d9; linarith
  have hlogP : log Pb - 1 ≤ log P := by
    have h1 : log (Pb / 2) ≤ log P := Real.log_le_log (by positivity) hP1
    rw [Real.log_div hPb.ne' (by norm_num)] at h1
    linarith
  have hc0 : |innerC0| ≤ 5 / 4 := by rw [abs_le]; constructor <;> linarith
  -- |P_b (x − 1)| ≤ K_o L_b + 5/4
  have h1 : |Pb * (x - 1)| ≤ Ko * log Pb + 5 / 4 := by
    have e : Pb * (x - 1) = (innerC0 + Pb * (x - 1)) - innerC0 := by ring
    rw [e]
    have := abs_sub (innerC0 + Pb * (x - 1)) innerC0
    linarith
  have h2 : |P * (x - 1)| ≤ 2 * (Ko * log Pb + 5 / 4) := by
    rw [abs_mul, abs_of_pos hP0]
    rw [abs_mul, abs_of_pos hPb] at h1
    have h3 : P * |x - 1| ≤ 2 * Pb * |x - 1| := mul_le_mul_of_nonneg_right hP2 (abs_nonneg _)
    nlinarith
  have h4 := abs_add_le innerC0 (P * (x - 1))
  have h5 : (2 * Ko + 10) * (log Pb - 1) ≤ (2 * Ko + 10) * log P :=
    mul_le_mul_of_nonneg_left hlogP (by linarith)
  nlinarith

/-- Arithmetic of the (H5) comparison: `|y| ≤ P + E ≤ C a⁷ P_b`. -/
lemma strip_grad_arith {Ko C₅ a P Pb t q y C' : ℝ} (hKo : 7 ≤ Ko) (hC₅ : 0 ≤ C₅) (ha1 : 1 ≤ a)
    (hP0 : 0 < P) (hPb1 : 1 ≤ Pb) (hP2 : P ≤ 2 * Pb) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h : |q - t| ≤ 2 * ((2 * Ko + 10) * (a + 2) + 2 + 1) * (1 + C₅ * a ^ 6) / P)
    (hy : |y| = |q * P|)
    (hC' : 0 ≤ C') :
    |y| ≤ ((2 + 6 * ((2 * Ko + 10) + 1) * (1 + C₅)) + C') * a ^ 7 * Pb := by
  have hq : |q| ≤ 1 + 2 * ((2 * Ko + 10) * (a + 2) + 2 + 1) * (1 + C₅ * a ^ 6) / P := by
    have e : q = (q - t) + t := by ring
    have h1 := abs_add_le (q - t) t
    rw [← e, abs_of_nonneg ht0] at h1
    linarith
  rw [hy, abs_mul, abs_of_pos hP0]
  have h2 : |q| * P ≤ (1 + 2 * ((2 * Ko + 10) * (a + 2) + 2 + 1) * (1 + C₅ * a ^ 6) / P) * P :=
    mul_le_mul_of_nonneg_right hq hP0.le
  have e2 : (1 + 2 * ((2 * Ko + 10) * (a + 2) + 2 + 1) * (1 + C₅ * a ^ 6) / P) * P
      = P + 2 * ((2 * Ko + 10) * (a + 2) + 2 + 1) * (1 + C₅ * a ^ 6) := by
    field_simp
  rw [e2] at h2
  have ha6 : 1 ≤ a ^ 6 := one_le_pow₀ ha1
  have ha7 : a ^ 7 = a * a ^ 6 := by ring
  have h3 : (2 * Ko + 10) * (a + 2) + 2 + 1 ≤ 3 * ((2 * Ko + 10) + 1) * a := by nlinarith
  have h4 : 1 + C₅ * a ^ 6 ≤ (1 + C₅) * a ^ 6 := by nlinarith
  have h5 : 2 * ((2 * Ko + 10) * (a + 2) + 2 + 1) * (1 + C₅ * a ^ 6)
      ≤ 2 * (3 * ((2 * Ko + 10) + 1) * a) * ((1 + C₅) * a ^ 6) := by
    apply mul_le_mul (by linarith) h4 (by positivity) (by positivity)
  have e6 : 2 * (3 * ((2 * Ko + 10) + 1) * a) * ((1 + C₅) * a ^ 6)
      = 6 * ((2 * Ko + 10) + 1) * (1 + C₅) * a ^ 7 := by ring
  have ha71 : 1 ≤ a ^ 7 := one_le_pow₀ ha1
  have h7 : 6 * ((2 * Ko + 10) + 1) * (1 + C₅) * a ^ 7
      ≤ 6 * ((2 * Ko + 10) + 1) * (1 + C₅) * a ^ 7 * Pb := by
    apply le_mul_of_one_le_right (by positivity) hPb1
  have h8 : P ≤ 2 * a ^ 7 * Pb := by nlinarith
  have h9 : 0 ≤ C' * a ^ 7 * Pb := by positivity
  nlinarith

/-- The same with the sign of `t` reversed. -/
lemma strip_grad_arith' {Ko C₅ a P Pb t q y : ℝ} (hKo : 7 ≤ Ko) (hC₅ : 0 ≤ C₅) (ha1 : 1 ≤ a)
    (hP0 : 0 < P) (hPb1 : 1 ≤ Pb) (hP2 : P ≤ 2 * Pb) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h : |q - -t| ≤ 2 * ((2 * Ko + 10) * (a + 2) + 2 + 1) * (1 + C₅ * a ^ 6) / P)
    (hy : |y| = |q * P|) {C' : ℝ} (hC' : 0 ≤ C') :
    |y| ≤ ((2 + 6 * ((2 * Ko + 10) + 1) * (1 + C₅)) + C') * a ^ 7 * Pb := by
  have h' : |(-q) - t| ≤ 2 * ((2 * Ko + 10) * (a + 2) + 2 + 1) * (1 + C₅ * a ^ 6) / P := by
    have e : -q - t = -(q - -t) := by ring
    rw [e, abs_neg]; exact h
  exact strip_grad_arith hKo hC₅ ha1 hP0 hPb1 hP2 ht0 ht1 h' (by rw [hy, neg_mul, abs_neg]) hC'

set_option maxHeartbeats 4000000 in
/-- **The reference estimates on logarithmic strips for the constructed family**
(from (H2), (H5), (H6) and the cold depth). -/
theorem log_strip_facts (hF : ColdFamily K K') {Ko : ℝ} (hKo : 7 ≤ Ko) :
    ∃ CS : ℝ, 0 ≤ CS ∧ ∃ β₁ : ℝ, ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      StripFacts K K' ν Ko CS β := by
  obtain ⟨C₂, hC₂, β₂, hH⟩ := profile_hyp_H hF (M := 2 * Ko + 10) (by linarith)
  obtain ⟨C₅, hC₅, β₅, hH5⟩ := profile_H5 hF (Kc := 2 * Ko + 10) (by linarith)
  obtain ⟨β₆, hH6⟩ := profile_H6 hF
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hA⟩ := asm_facts hF
  obtain ⟨βC, hCf⟩ := cold_facts hF (Kc := Ko) hKo
  have E1 := eventually_poly_le_rpow (200 * C₂ * (1 + 2 * (2 * Ko + 10))) 7
    (one_pos : (0 : ℝ) < 1)
  obtain ⟨βE, hβE⟩ := Filter.eventually_atTop.mp E1
  refine ⟨(2 + 2 * (2 * Ko + 10)) + (Ko + 11) + (2 + 6 * ((2 * Ko + 10) + 1) * (1 + C₅))
      + 10000 * (Ko + 8) + 10400 * (Ko + 1), by positivity,
    max (max (max β₂ β₅) (max β₆ βZ)) (max (max βC βE) (max βA (exp Ko))), fun β hβ ν hν => ?_⟩
  have hm1 := le_max_left (max (max β₂ β₅) (max β₆ βZ)) (max (max βC βE) (max βA (exp Ko)))
  have hm2 := le_max_right (max (max β₂ β₅) (max β₆ βZ)) (max (max βC βE) (max βA (exp Ko)))
  have hβ2 : β₂ ≤ β :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm1) hβ
  have hβ5 : β₅ ≤ β :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm1) hβ
  have hβ6 : β₆ ≤ β :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm1) hβ
  have hβZ : βZ ≤ β :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm1) hβ
  have hβC : βC ≤ β :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm2) hβ
  have hβE' : βE ≤ β :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm2) hβ
  have hβA : βA ≤ β :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm2) hβ
  have hβK : exp Ko ≤ β :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm2) hβ
  have Fs := hCf β hβC ν hν
  obtain ⟨hy, hy0⟩ := hZ β hβZ ν hν
  have FA := hA β hβA ν hν _ hy hy0
  obtain ⟨ξm, hξm, hmax, -, hH2, -, -⟩ := hH β hβ2 ν hν _ hy hy0
  obtain ⟨ξm', hξm', hmax', hH5'⟩ := hH5 β hβ5 ν hν _ hy hy0
  have hwmax : refWmax K K' ν β = asmW K K' β ν (mZero K K' β ν) ξm := refWmax_eq hξm hmax
  have hrefP : refP K K' ν β = asmP K K' β ν (mZero K K' β ν) ξm := by
    unfold refP asmP; rw [hwmax]
  have hwmax' : refWmax K K' ν β = asmW K K' β ν (mZero K K' β ν) ξm' := refWmax_eq hξm' hmax'
  have hrefP' : refP K K' ν β = asmP K K' β ν (mZero K K' β ν) ξm' := by
    unfold refP asmP; rw [hwmax']
  rw [← hrefP] at hH2
  rw [← hrefP'] at hH5'
  -- the scales
  have hν0 : 0 < ν := by linarith [hν.1]
  have ha : 50000 ≤ famA K K' ν β := Fs.ha
  have ha1 : 1 ≤ famA K K' ν β := by linarith
  have ha0 : 0 < famA K K' ν β := by linarith
  have hβ0 : 0 < β := by linarith [Fs.hβ]
  have hPb : 0 < Pstar (famA K K' ν β) := by linarith [Fs.hPb]
  have hPb1 : 1 ≤ Pstar (famA K K' ν β) := by linarith [Fs.hPb]
  obtain ⟨hP1, hP2⟩ := Fs.hP
  have hP0 : 0 < refP K K' ν β := by linarith
  have hKβ : Ko ≤ log β := by
    have := Real.log_le_log (exp_pos _) hβK
    rwa [Real.log_exp] at this
  have hLb : log β ≤ log (Pstar (famA K K' ν β)) := Real.log_le_log hβ0 Fs.hPβ
  have hLba := Fs.hlogP
  have hlog2 : log 2 ≤ 1 := by
    have := Real.log_two_lt_d9; linarith
  have hlogP : log (refP K K' ν β) ≤ famA K K' ν β + 1 := by
    have h1 : log (refP K K' ν β) ≤ log (2 * Pstar (famA K K' ν β)) :=
      Real.log_le_log hP0 hP2
    rw [Real.log_mul (by norm_num) hPb.ne'] at h1
    linarith
  have hwf : exp (refWmax K K' ν β) = ν * refP K K' ν β ^ 2 / 2 := by
    unfold refP
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  have hpowa : ∀ i j : ℕ, i ≤ j → famA K K' ν β ^ i ≤ famA K K' ν β ^ j :=
    fun i j hij => pow_le_pow_right₀ ha1 hij
  -- the smallness of the comparison error
  have hsmall : C₂ * (1 + 2 * (2 * Ko + 10)) * famA K K' ν β ^ 7 ≤ refP K K' ν β / 100 := by
    have h1 := hβE β hβE' (famA K K' ν β) ha0.le Fs.halog
    rw [Real.rpow_one] at h1
    have h2 : β ≤ 2 * refP K K' ν β := by linarith [Fs.hPβ]
    linarith
  refine { cf := Fs, hKoβ := hKβ, hstrip := ?_ }
  intro x hx0 hx
  -- the inner variable of the actual scale
  have hηP := strip_change_scale hKo (hKβ.trans hLb) hPb hP1 hP2 hx
  obtain ⟨η, hη⟩ : ∃ η, η = innerC0 + refP K K' ν β * (x - 1) := ⟨_, rfl⟩
  rw [← hη] at hηP
  have hxeq : 1 + (η - innerC0) / refP K K' ν β = x := by
    rw [hη]; field_simp; ring
  have hηa : |η| ≤ (2 * Ko + 10) * (famA K K' ν β + 1) :=
    hηP.trans (mul_le_mul_of_nonneg_left hlogP (by linarith))
  -- (H2) at this point
  have h2 := hH2 η hηP
  unfold momQ momF at h2
  rw [hxeq] at h2
  have hfamA : (mZero K K' β ν).2.2.2.1 = famA K K' ν β := rfl
  rw [hfamA] at h2
  have herr : C₂ * famA K K' ν β ^ 6 / refP K K' ν β * (1 + |η|) ≤ 1 / 100 := by
    have h3 : 1 + |η| ≤ (1 + 2 * (2 * Ko + 10)) * famA K K' ν β := by nlinarith
    have h4 : C₂ * famA K K' ν β ^ 6 * (1 + |η|)
        ≤ C₂ * famA K K' ν β ^ 6 * ((1 + 2 * (2 * Ko + 10)) * famA K K' ν β) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have e5 : C₂ * famA K K' ν β ^ 6 * ((1 + 2 * (2 * Ko + 10)) * famA K K' ν β)
        = C₂ * (1 + 2 * (2 * Ko + 10)) * famA K K' ν β ^ 7 := by ring
    have e6 : C₂ * famA K K' ν β ^ 6 / refP K K' ν β * (1 + |η|)
        = C₂ * famA K K' ν β ^ 6 * (1 + |η|) / refP K K' ν β := by ring
    rw [e6, div_le_iff₀ hP0]
    linarith
  have hQabs := abs_nonneg (exp (asmW K K' β ν (mZero K K' β ν) x) / (ν * refP K K' ν β ^ 2)
    - innerQ η)
  have hFabs := abs_nonneg (asmF K K' β ν (mZero K K' β ν) x - innerTheta η)
  have hFle : asmF K K' β ν (mZero K K' β ν) x ≤ innerTheta η + 1 / 100 := by
    have := (abs_le.mp (show |asmF K K' β ν (mZero K K' β ν) x - innerTheta η| ≤ 1 / 100 by
      linarith)).2
    linarith
  have hQge : innerQ η - 1 / 100
      ≤ exp (asmW K K' β ν (mZero K K' β ν) x) / (ν * refP K K' ν β ^ 2) := by
    have := (abs_le.mp (show |exp (asmW K K' β ν (mZero K K' β ν) x)
      / (ν * refP K K' ν β ^ 2) - innerQ η| ≤ 1 / 100 by linarith)).1
    linarith
  have hrF : refF K K' ν β x = asmF K K' β ν (mZero K K' β ν) x := by
    rw [refF_eq_abs, abs_of_nonneg hx0]
  have hrW : refW K K' ν β x = asmW K K' β ν (mZero K K' β ν) x := by
    rw [refW_eq_abs, abs_of_nonneg hx0]
  have hfpos : 0 < asmF K K' β ν (mZero K K' β ν) x := FA.fpos x hx0
  have hLbnn : 0 ≤ log (Pstar (famA K K' ν β)) := Real.log_nonneg hPb1
  refine ⟨by rw [hrF]; exact hfpos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the fuel
    rw [hrF]
    have h3 := innerTheta_le_one_add_abs' η
    have h4 : asmF K K' β ν (mZero K K' β ν) x ≤ (2 + 2 * (2 * Ko + 10)) * famA K K' ν β := by
      nlinarith
    have h5 : (0 : ℝ) ≤ (Ko + 11) + (2 + 6 * ((2 * Ko + 10) + 1) * (1 + C₅))
        + 10000 * (Ko + 8) + 10400 * (Ko + 1) := by positivity
    nlinarith
  · -- the temperature against its maximum
    have hd0 := Fs.hd0 x
    have htarget : |refW K K' ν β x - refWmax K K' ν β| ≤ (Ko + 11) * famA K K' ν β := by
      rcases le_or_gt x 1 with hx1 | hx1
      · have hxa : |x| ≤ 1 := by rw [abs_of_nonneg hx0]; exact hx1
        have hsh := (Fs.hshape x hxa).2
        rw [abs_of_nonneg hx0] at hsh
        have hζx : coldZeta Ko (famA K K' ν β) ≤ x := by
          unfold coldZeta
          have h3 := (abs_le.mp hx).1
          have h4 : (Ko * log (Pstar (famA K K' ν β)) + innerC0) / Pstar (famA K K' ν β)
              ≥ 1 - x := by
            rw [ge_iff_le, le_div_iff₀ hPb]
            nlinarith
          linarith
        have hdep := depth_one_anti ha0.le (by linarith [Fs.hζ0]) hζx
        have hed := Fs.hedge.2
        have hc := innerC0_bounds
        have h5 : Ko * log (Pstar (famA K K' ν β)) ≤ Ko * famA K K' ν β :=
          mul_le_mul_of_nonneg_left hLba (by linarith)
        rw [abs_le]
        constructor <;> nlinarith
      · -- beyond `x = 1` the temperature is within a constant of its maximum
        have hc := innerC0_bounds
        have hη5 : -(5 / 4) ≤ η := by
          rw [hη]
          have : 0 ≤ refP K K' ν β * (x - 1) := mul_nonneg hP0.le (by linarith)
          linarith
        have hθ1 : innerTheta η ≤ innerTheta (-(5 / 4)) := innerTheta_strictAnti.antitone hη5
        have hθ2 := innerTheta_le_one_add_abs' (-(5 / 4))
        have hθ3 : innerTheta η ≤ 3 := by
          rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 4)] at hθ2
          linarith
        have he3 : exp 3 ≤ 21 := by
          have h := Real.exp_one_lt_d9
          have e : exp (3 : ℝ) = exp 1 ^ 3 := by
            rw [← Real.exp_nat_mul]; norm_num
          rw [e]
          have : exp 1 ^ 3 ≤ (2.7182818286 : ℝ) ^ 3 := pow_le_pow_left₀ (exp_pos _).le h.le 3
          norm_num at this ⊢
          linarith
        have hQ1 : 1 / 42 ≤ innerQ η := by
          unfold innerQ
          have h3 : exp (-3) ≤ exp (-innerTheta η) := exp_le_exp.mpr (by linarith)
          have h4 : 1 / 21 ≤ exp (-3) := by
            rw [exp_neg, ← one_div]
            exact one_div_le_one_div_of_le (exp_pos _) he3
          linarith
        have hQ2 : 1 / 84 ≤ exp (asmW K K' β ν (mZero K K' β ν) x)
            / (ν * refP K K' ν β ^ 2) := by linarith
        rw [le_div_iff₀ (by positivity)] at hQ2
        -- exp(w_max − w) ≤ 42
        have h5 : exp (refWmax K K' ν β - refW K K' ν β x) ≤ 42 := by
          rw [exp_sub, hwf, hrW, div_le_iff₀ (exp_pos _)]
          linarith
        have he4 : (42 : ℝ) ≤ exp 4 := by
          have h := Real.exp_one_gt_d9
          have e : exp (4 : ℝ) = exp 1 ^ 4 := by
            rw [← Real.exp_nat_mul]; norm_num
          rw [e]
          have : (2.7182818283 : ℝ) ^ 4 ≤ exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) h.le 4
          norm_num at this ⊢
          linarith
        have h6 : refWmax K K' ν β - refW K K' ν β x ≤ 4 :=
          exp_le_exp.mp (h5.trans he4)
        rw [abs_le]
        constructor <;> nlinarith
    have h5 : (0 : ℝ) ≤ (2 + 2 * (2 * Ko + 10)) + (2 + 6 * ((2 * Ko + 10) + 1) * (1 + C₅))
        + 10000 * (Ko + 8) + 10400 * (Ko + 1) := by positivity
    nlinarith
  · -- the fuel gradient
    have h5 := hH5' η hηP
    rw [hxeq, hfamA] at h5
    have hrF' : refF' K K' ν β x = asmF' K K' β ν (mZero K K' β ν) x := by
      unfold refF'; exact oddExt_of_nonneg hx0
    rw [hrF']
    have h7 := strip_grad_arith (C₅ := C₅) hKo hC₅.le ha1 hP0 hPb1 hP2 (thw_pos η).le
      (thw_le_one η) (le_trans (le_add_of_nonneg_right (abs_nonneg _)) h5)
      (y := x * asmF' K K' β ν (mZero K K' β ν) x) (by
        have e : -(x * asmF' K K' β ν (mZero K K' β ν) x) / refP K K' ν β * refP K K' ν β
            = -(x * asmF' K K' β ν (mZero K K' β ν) x) := by field_simp
        rw [e, abs_neg])
      (C' := (2 + 2 * (2 * Ko + 10)) + (Ko + 11) + 10000 * (Ko + 8) + 10400 * (Ko + 1))
      (by positivity)
    refine h7.trans (le_of_eq ?_)
    ring
  · -- the temperature gradient
    have h5 := hH5' η hηP
    rw [hxeq, hfamA] at h5
    have hrW' : refW' K K' ν β x = asmW' K K' β ν (mZero K K' β ν) x := by
      unfold refW'; exact oddExt_of_nonneg hx0
    rw [hrW']
    have h6 : |(-(x * asmW' K K' β ν (mZero K K' β ν) x) - 2) / refP K K' ν β - (-thw η)|
        ≤ 2 * ((2 * Ko + 10) * (famA K K' ν β + 2) + 2 + 1) * (1 + C₅ * famA K K' ν β ^ 6)
          / refP K K' ν β := by
      rw [sub_neg_eq_add]
      exact le_trans (le_add_of_nonneg_left (abs_nonneg _)) h5
    have h7 := strip_grad_arith' (C₅ := C₅) hKo hC₅.le ha1 hP0 hPb1 hP2 (thw_pos η).le
      (thw_le_one η) h6 (y := x * asmW' K K' β ν (mZero K K' β ν) x + 2) (by
        have e : (-(x * asmW' K K' β ν (mZero K K' β ν) x) - 2) / refP K K' ν β
            * refP K K' ν β = -(x * asmW' K K' β ν (mZero K K' β ν) x + 2) := by
          field_simp; ring
        rw [e, abs_neg])
      (C' := (2 + 2 * (2 * Ko + 10)) + (Ko + 11) + 10000 * (Ko + 8) + 10400 * (Ko + 1))
      (by positivity)
    refine h7.trans (le_of_eq ?_)
    ring
  · -- the parameter derivative of the fuel
    obtain ⟨wd, fd, rd, d1, d2, d3, b1, -, -, b4⟩ := hH6 β hβ6 ν hν x hx0
    refine ⟨fd, ?_, ?_⟩
    · have e : (fun β' => refF K K' ν β' x) = fun β' => asmF K K' β' ν (mZero K K' β' ν) x := by
        funext β'; rw [refF_eq_abs, abs_of_nonneg hx0]
      rw [e]; exact d2
    · rw [hrF]
      rw [hfamA] at b4
      have hcz : cutZ (β * exp (1 / 24)) ≤ 6 * famA K K' ν β + 1 / 4 := by
        unfold cutZ
        rw [Real.log_mul hβ0.ne' (exp_pos _).ne', Real.log_exp]
        linarith
      have hmx : max 0 (innerC0 + Pstar (famA K K' ν β) * (x - 1)) ≤ Ko * famA K K' ν β := by
        apply max_le (by positivity)
        have := (abs_le.mp hx).2
        have h5 : Ko * log (Pstar (famA K K' ν β)) ≤ Ko * famA K K' ν β :=
          mul_le_mul_of_nonneg_left hLba (by linarith)
        linarith
      have h8 : 10000 * (1 + cutZ (β * exp (1 / 24))
            + max 0 (innerC0 + Pstar (famA K K' ν β) * (x - 1)))
          ≤ 10000 * (Ko + 8) * famA K K' ν β := by nlinarith
      have h9 : (0 : ℝ) ≤ (2 + 2 * (2 * Ko + 10)) + (Ko + 11)
          + (2 + 6 * ((2 * Ko + 10) + 1) * (1 + C₅)) + 10400 * (Ko + 1) := by positivity
      calc |β * fd| ≤ 10000 * (1 + cutZ (β * exp (1 / 24))
            + max 0 (innerC0 + Pstar (famA K K' ν β) * (x - 1)))
            * asmF K K' β ν (mZero K K' β ν) x := b4
        _ ≤ 10000 * (Ko + 8) * famA K K' ν β * asmF K K' β ν (mZero K K' β ν) x :=
            mul_le_mul_of_nonneg_right h8 hfpos.le
        _ ≤ _ := by
            apply mul_le_mul_of_nonneg_right _ hfpos.le
            nlinarith
  · -- the parameter derivative of the temperature
    obtain ⟨wd, fd, rd, d1, d2, d3, b1, -, -, b4⟩ := hH6 β hβ6 ν hν x hx0
    refine ⟨wd, ?_, ?_⟩
    · have e : (fun β' => refW K K' ν β' x) = fun β' => asmW K K' β' ν (mZero K K' β' ν) x := by
        funext β'; rw [refW_eq_abs, abs_of_nonneg hx0]
      rw [e]; exact d1
    · have hb := b1 (Ko * log (Pstar (famA K K' ν β))) hx
      have hr0 : 0 < 1 / ν * exp (asmW K K' β ν (mZero K K' β ν) x)
          * asmF K K' β ν (mZero K K' β ν) x := by positivity
      have h5 : |β * wd| * (1 / ν * exp (asmW K K' β ν (mZero K K' β ν) x)
            * asmF K K' β ν (mZero K K' β ν) x)
          ≤ 10400 * (1 + Ko * log (Pstar (famA K K' ν β)))
            * (1 / ν * exp (asmW K K' β ν (mZero K K' β ν) x)
              * asmF K K' β ν (mZero K K' β ν) x) := by
        have := abs_nonneg (β * rd)
        linarith
      have h6 : |β * wd| ≤ 10400 * (1 + Ko * log (Pstar (famA K K' ν β))) :=
        le_of_mul_le_mul_right h5 hr0
      have h7 : Ko * log (Pstar (famA K K' ν β)) ≤ Ko * famA K K' ν β :=
        mul_le_mul_of_nonneg_left hLba (by linarith)
      have h9 : (0 : ℝ) ≤ (2 + 2 * (2 * Ko + 10)) + (Ko + 11)
          + (2 + 6 * ((2 * Ko + 10) + 1) * (1 + C₅)) + 10000 * (Ko + 8) := by positivity
      nlinarith

end ThermoBlowup
