/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track S (Part S-a0): Uniform-in-`C` Profile Hypotheses `(H1)–(H9)`

Proves `canon_profileHypH1_H9_uniform`: there exist a single `PosPoly` `Np₀` (with `1 ≤ Np₀.coeff 0`)
and fixed constants `(ch₀, Cf₀, cf₀, ηh₀) = (1/800, 40000, 1/100, 21)`, chosen **before**
`C : CutsData`, such that for every `C : CutsData` there is `βstar` beyond which
`ProfileHypH1_H9 ν β C Np₀ ch₀ Cf₀ cf₀ ηh₀` holds uniformly for `ν ∈ [1/2, 1]`.

Split from `FinS1a.lean` to keep module imports lightweight and peak RSS low.
-/
import ThermoBlowup.DynPF3

open Real Set Filter Topology MeasureTheory
open scoped BigOperators

namespace ThermoBlowup.Dyn.Final.S

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.PF

/-- `p.eval 0 = p.coeff 0` for any `PosPoly`. -/
lemma posPoly_eval_zero (p : PosPoly) : p.eval 0 = p.coeff 0 := by
  unfold PosPoly.eval
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; simp [zero_pow hk]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h

/-- Degree of `p.maxPoly q` is at least `q.deg`. -/
lemma posPoly_deg_le_maxPoly_right (p q : PosPoly) : q.deg ≤ (p.maxPoly q).deg :=
  le_max_right p.deg q.deg

/-! ### Fixed-Degree `(H2)`, `(H5)`, `(H6a)`, `(H8a)`, `(H9a)` Helpers -/

private lemma profile_H2_deg6 (C : CutsData) :
    ∃ (C₂ β₂ : ℝ), 0 < C₂ ∧ ∀ β ≥ β₂, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      let a := refA ν β
      let P := refP ν β
      let Z := C.K * Real.log P
      ∀ x ≥ 0, |etaCoord P x| ≤ Z →
        |profEvalE ν β x / (ν * P ^ 2) - Real.exp (-(innerTheta (etaCoord P x))) / 2| +
          |profF ν β x - innerTheta (etaCoord P x)| ≤
          C₂ * (1 + a) ^ 6 * P⁻¹ * (1 + |etaCoord P x|) ^ 6 := by
  have hK1 : 10 ≤ C.K + 1 := by linarith only [cutsData_K_ge_thousand C]
  obtain ⟨C₂, hC₂, βH, hH⟩ := profile_hyp_H canonColdFamily hK1
  obtain ⟨βB, _, hB⟩ := canon_scale_bridge (Kc := C.K) (by linarith only [cutsData_K_ge_thousand C])
  refine ⟨8 * C₂ + 3 * 10 ^ 31, max βH βB, by positivity, fun β hβ ν hν => ?_⟩
  obtain ⟨hy, hy0, _, ξm, hξm, hmax, hPs0, hPs_half, hPs_two, hPs_err, hPs_tiny,
    ha50, hP8, _, _, _, _, _, _, hstrip, _, _, _, _⟩ := hB β ((le_max_right _ _).trans hβ) ν hν
  obtain ⟨ξ₁, hξ₁, hmax₁, _, hH2, _, _⟩ := hH β ((le_max_left _ _).trans hβ) ν hν _ hy hy0
  rw [← asmP_congr hξm hξ₁ hmax hmax₁] at hH2
  set a := refA ν β
  set P := refP ν β
  set Ps := asmP canonK canonK' β ν (mZero canonK canonK' β ν) ξm
  have hP0 : 0 < P := by linarith only [hP8]
  have hν0 : 0 < ν := by linarith only [hν.1]
  dsimp only
  intro x hx0 hη
  obtain ⟨hdiff_bd, hdiff_le1, hηs_bd⟩ := hstrip x hx0 hη
  set η := etaCoord P x
  set ηs := etaCoord Ps x
  have hxs : 1 + (ηs - innerC0) / Ps = x := by
    unfold ηs etaCoord; field_simp [hPs0.ne']; ring
  have hH2_x : |momQ canonK canonK' β ν (mZero canonK canonK' β ν) Ps ηs - innerQ ηs| +
      |momF canonK canonK' β ν (mZero canonK canonK' β ν) Ps ηs - innerTheta ηs| ≤
      C₂ * a ^ 6 / Ps * (1 + |ηs|) := hH2 ηs hηs_bd
  have hmomQ_eq : momQ canonK canonK' β ν (mZero canonK canonK' β ν) Ps ηs =
      profEvalE ν β x / (ν * Ps ^ 2) := by
    unfold momQ profEvalE profW; rw [hxs, abs_of_nonneg hx0]
  have hmomF_eq : momF canonK canonK' β ν (mZero canonK canonK' β ν) Ps ηs = profF ν β x := by
    unfold momF profF; rw [hxs, abs_of_nonneg hx0]
  rw [hmomQ_eq, hmomF_eq] at hH2_x
  have h1ηs : 1 + |ηs| ≤ 2 * (1 + |η|) := by
    have := abs_add_le η (ηs - η); simp only [add_sub_cancel] at this
    linarith only [this, hdiff_le1, abs_nonneg η]
  have hH2_P : |profEvalE ν β x / (ν * Ps ^ 2) - innerQ ηs| + |profF ν β x - innerTheta ηs| ≤
      4 * C₂ * a ^ 6 / P * (1 + |η|) := by
    refine hH2_x.trans ?_
    have hinv : C₂ * a ^ 6 / Ps ≤ 2 * C₂ * a ^ 6 / P := by
      rw [div_le_div_iff₀ hPs0 hP0]
      have ha6 : 0 ≤ C₂ * a ^ 6 := by positivity
      nlinarith only [hPs_half, ha6]
    have hm := mul_le_mul hinv h1ηs (by positivity) (by positivity)
    linarith only [hm, show 2 * C₂ * a ^ 6 / P * (2 * (1 + |η|)) = 4 * C₂ * a ^ 6 / P * (1 + |η|) by ring]
  have hsum_le3 : |Ps / P + 1| ≤ 3 := by
    have hle2 : Ps / P ≤ 2 := (div_le_iff₀ hP0).mpr hPs_two
    rw [abs_of_nonneg (by positivity)]; linarith only [hle2]
  have hPs_sq_diff : |(Ps / P) ^ 2 - 1| ≤ 6 * 10 ^ 30 * a ^ 3 / P := by
    rw [show (Ps / P) ^ 2 - 1 = (Ps / P - 1) * (Ps / P + 1) by ring, abs_mul]
    have hm := mul_le_mul hPs_err hsum_le3 (abs_nonneg _) (by positivity)
    linarith only [hm, show 2 * 10 ^ 30 * a ^ 3 / P * 3 = 6 * 10 ^ 30 * a ^ 3 / P by ring]
  have hPs_sq_le1 : |(Ps / P) ^ 2 - 1| ≤ 1 := by
    rw [show (Ps / P) ^ 2 - 1 = (Ps / P - 1) * (Ps / P + 1) by ring, abs_mul]
    have htiny : |Ps / P - 1| ≤ 1 / 3 := hPs_tiny.trans (by
      rw [div_le_div_iff₀ (by linarith only [cutsData_K_ge_thousand C]) (by norm_num)]
      linarith only [cutsData_K_ge_thousand C])
    linarith only [mul_le_mul htiny hsum_le3 (abs_nonneg _) (by norm_num)]
  have hiQ_le1 : |innerQ ηs| ≤ 1 := by
    unfold innerQ; rw [abs_of_pos (by positivity)]
    have : Real.exp (-innerTheta ηs) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith only [innerTheta_pos ηs])
    linarith only [this]
  have hq_diff : |profEvalE ν β x / (ν * P ^ 2) - profEvalE ν β x / (ν * Ps ^ 2)| ≤
      6 * 10 ^ 30 * a ^ 3 / P + |profEvalE ν β x / (ν * Ps ^ 2) - innerQ ηs| := by
    have heq : profEvalE ν β x / (ν * P ^ 2) - profEvalE ν β x / (ν * Ps ^ 2) =
        ((Ps / P) ^ 2 - 1) * innerQ ηs +
          ((Ps / P) ^ 2 - 1) * (profEvalE ν β x / (ν * Ps ^ 2) - innerQ ηs) := by
      field_simp [hP0.ne', hPs0.ne', hν0.ne']; ring
    rw [heq]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; linarith only [mul_le_mul hPs_sq_diff hiQ_le1 (abs_nonneg _) (by positivity)]
    · rw [abs_mul]
      linarith only [mul_le_mul_of_nonneg_right hPs_sq_le1
        (abs_nonneg (profEvalE ν β x / (ν * Ps ^ 2) - innerQ ηs))]
  have hQ_lip : |innerQ ηs - innerQ η| ≤ 6 * 10 ^ 30 * a ^ 3 * (1 + |η|) / P :=
    (innerQ_lip ηs η).trans hdiff_bd
  have hT_lip : |innerTheta ηs - innerTheta η| ≤ 6 * 10 ^ 30 * a ^ 3 * (1 + |η|) / P :=
    (innerTheta_lip ηs η).trans hdiff_bd
  have htri_q : |profEvalE ν β x / (ν * P ^ 2) - innerQ η| ≤
      |profEvalE ν β x / (ν * P ^ 2) - profEvalE ν β x / (ν * Ps ^ 2)| +
        |profEvalE ν β x / (ν * Ps ^ 2) - innerQ ηs| + |innerQ ηs - innerQ η| := by
    have h1 := abs_add_le (profEvalE ν β x / (ν * P ^ 2) - profEvalE ν β x / (ν * Ps ^ 2))
      (profEvalE ν β x / (ν * Ps ^ 2) - innerQ ηs)
    have h2 := abs_add_le (profEvalE ν β x / (ν * P ^ 2) - innerQ ηs) (innerQ ηs - innerQ η)
    simp only [sub_add_sub_cancel] at h1 h2; linarith only [h1, h2]
  have htri_f : |profF ν β x - innerTheta η| ≤
      |profF ν β x - innerTheta ηs| + |innerTheta ηs - innerTheta η| := by
    simpa [sub_add_sub_cancel] using abs_add_le (profF ν β x - innerTheta ηs) (innerTheta ηs - innerTheta η)
  have htot : |profEvalE ν β x / (ν * P ^ 2) - innerQ η| + |profF ν β x - innerTheta η| ≤
      (8 * C₂ * a ^ 6 + 18 * 10 ^ 30 * a ^ 3) / P * (1 + |η|) := by
    have h1 : 6 * 10 ^ 30 * a ^ 3 / P ≤ 6 * 10 ^ 30 * a ^ 3 * (1 + |η|) / P := by
      rw [div_le_div_iff_of_pos_right hP0]
      have ha3 : 0 ≤ 6 * 10 ^ 30 * a ^ 3 := by positivity
      nlinarith only [ha3, abs_nonneg η]
    have hsum : 2 * (|profEvalE ν β x / (ν * Ps ^ 2) - innerQ ηs| + |profF ν β x - innerTheta ηs|) ≤
        8 * C₂ * a ^ 6 / P * (1 + |η|) := by
      linarith only [hH2_P, show 2 * (4 * C₂ * a ^ 6 / P * (1 + |η|)) = 8 * C₂ * a ^ 6 / P * (1 + |η|) by ring]
    have hlin : 8 * C₂ * a ^ 6 / P * (1 + |η|) + 18 * 10 ^ 30 * a ^ 3 * (1 + |η|) / P =
        (8 * C₂ * a ^ 6 + 18 * 10 ^ 30 * a ^ 3) / P * (1 + |η|) := by ring
    have h18 : 6 * 10 ^ 30 * a ^ 3 * (1 + |η|) / P + 6 * 10 ^ 30 * a ^ 3 * (1 + |η|) / P +
        6 * 10 ^ 30 * a ^ 3 * (1 + |η|) / P = 18 * 10 ^ 30 * a ^ 3 * (1 + |η|) / P := by ring
    linarith only [htri_q, htri_f, hq_diff, hQ_lip, hT_lip, h1, hsum,
      abs_nonneg (profF ν β x - innerTheta ηs), hlin, h18]
  change |profEvalE ν β x / (ν * P ^ 2) - innerQ η| + |profF ν β x - innerTheta η| ≤
    (8 * C₂ + 3 * 10 ^ 31) * (1 + a) ^ 6 * P⁻¹ * (1 + |η|) ^ 6
  refine htot.trans ?_
  rw [div_eq_mul_inv]
  have ha36 : a ^ 3 ≤ (1 + a) ^ 6 :=
    (pow_le_pow_left₀ (by linarith only [ha50]) (by linarith) 3).trans
      (pow_le_pow_right₀ (by linarith only [ha50]) (by norm_num))
  have ha66 : a ^ 6 ≤ (1 + a) ^ 6 := pow_le_pow_left₀ (by linarith only [ha50]) (by linarith) 6
  have hcoef : 8 * C₂ * a ^ 6 + 18 * 10 ^ 30 * a ^ 3 ≤ (8 * C₂ + 3 * 10 ^ 31) * (1 + a) ^ 6 := by
    have h1 := mul_le_mul_of_nonneg_left ha66 (by positivity : (0 : ℝ) ≤ 8 * C₂)
    have h2 := mul_le_mul_of_nonneg_left ha36 (by norm_num : (0 : ℝ) ≤ 18 * 10 ^ 30)
    have ha60 : 0 ≤ (1 + a) ^ 6 := by positivity
    linarith only [h1, h2, ha60]
  have hη16 : 1 + |η| ≤ (1 + |η|) ^ 6 := by
    calc 1 + |η| = (1 + |η|) ^ 1 := (pow_one _).symm
      _ ≤ (1 + |η|) ^ 6 := pow_le_pow_right₀ (by linarith only [abs_nonneg η]) (by norm_num)
  exact mul_le_mul (mul_le_mul_of_nonneg_right hcoef (inv_nonneg.mpr hP0.le)) hη16
    (by positivity) (by positivity)

private lemma profile_H5_aux' {Kc : ℝ} (hK : 0 < Kc) :
    ∃ C : ℝ, 0 < C ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      ∀ y ∈ (matchData canonK canonK' β ν).box, (matchData canonK canonK' β ν).Gt y = 0 →
      ∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW canonK canonK' β ν y ξ ≤ asmW canonK canonK' β ν y ξm) ∧
        ∀ η, |η| ≤ Kc * Real.log (asmP canonK canonK' β ν y ξm) →
          |-((1 + (η - innerC0) / asmP canonK canonK' β ν y ξm) *
                asmF' canonK canonK' β ν y (1 + (η - innerC0) / asmP canonK canonK' β ν y ξm)) /
              asmP canonK canonK' β ν y ξm - thw η| +
            |(-((1 + (η - innerC0) / asmP canonK canonK' β ν y ξm) *
                asmW' canonK canonK' β ν y (1 + (η - innerC0) / asmP canonK canonK' β ν y ξm)) - 2) /
              asmP canonK canonK' β ν y ξm + thw η| ≤
          2 * (Kc * (y.2.2.2.1 + 2) + 2 + 1) * (1 + C * y.2.2.2.1 ^ 6) /
            asmP canonK canonK' β ν y ξm := by
  obtain ⟨C, hC, β₁, hR⟩ := ext_relative canonColdFamily hK
  obtain ⟨β₂, hS⟩ := asm_scale canonColdFamily
  refine ⟨C, hC, max β₁ β₂, fun β hβ ν hν y hy hG => ?_⟩
  obtain ⟨ξm, hξm, hmax, hrel⟩ := hR β ((le_max_left _ _).trans hβ) ν hν y hy hG
  obtain ⟨F, ξm', hξm', hmax', hP0, hPr⟩ := hS β ((le_max_right _ _).trans hβ) ν hν y hy hG
  rw [← asmP_congr hξm hξm' hmax hmax'] at hP0 hPr
  refine ⟨ξm, hξm, hmax, fun η hη => ?_⟩
  obtain ⟨h1, h2⟩ := hrel η hη
  set P := asmP canonK canonK' β ν y ξm
  set x := 1 + (η - innerC0) / P
  set a := y.2.2.2.1
  have ha1 : 1 ≤ a := by linarith only [F.ha]
  have hPb := F.Pb_pos
  obtain ⟨_, hε1⟩ := F.eps_tiny
  have hP2 : P ≤ 2 * Pstar a := by
    have : P / Pstar a ≤ 2 := by linarith only [(abs_le.mp hPr).2, hε1]
    rwa [div_le_iff₀ hPb] at this
  have hlogP : Real.log P ≤ a + 2 := by
    have h1' := (log_Pstar ha1).2
    have h2' := Real.log_le_sub_one_of_pos (by linarith only [ha1] : (0 : ℝ) < a)
    have h3 : Real.log P ≤ Real.log (2 * Pstar a) := Real.log_le_log hP0 hP2
    rw [Real.log_mul (by norm_num) hPb.ne'] at h3
    have h4 := Real.log_two_lt_d9
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith only [h1', h2', h3, h4, hlog4]
  have hP1 : 1 ≤ P := by
    have : 1 / 2 ≤ P / Pstar a := by linarith only [(abs_le.mp hPr).1, hε1]
    rw [le_div_iff₀ hPb] at this; linarith only [this, F.hPb]
  set D := Kc * (a + 2) + 2
  have hx1 : |x - 1| ≤ D / P := by
    rw [show x - 1 = (η - innerC0) / P by simp only [x]; ring, abs_div, abs_of_pos hP0]
    apply div_le_div_of_nonneg_right _ hP0.le
    have h3 := abs_sub η innerC0
    have h4 := abs_innerC0_le_two
    have h5 := mul_le_mul_of_nonneg_left hlogP hK.le
    linarith only [h3, h4, h5, hη]
  have hth := thw_pos η
  have hth1 := thw_le_one η
  set δ₁ := asmF' canonK canonK' β ν y x / P / -thw η - 1
  set δ₂ := asmW' canonK canonK' β ν y x / P - thw η
  have hδ1 : |δ₁| ≤ C * a ^ 6 / P := by
    linarith only [h1, abs_nonneg (momQ canonK canonK' β ν y P η / innerQ η - 1),
      abs_nonneg (momF canonK canonK' β ν y P η / innerTheta η - 1)]
  have hδ2 : |δ₂| ≤ C * a ^ 6 / P := by
    linarith only [h2, abs_nonneg (asmF' canonK canonK' β ν y x / (P * asmF canonK canonK' β ν y x) +
      thw η / innerTheta η)]
  have hq : asmF' canonK canonK' β ν y x / P / -thw η * -thw η = asmF' canonK canonK' β ν y x / P :=
    div_mul_cancel₀ _ (neg_ne_zero.mpr hth.ne')
  have hf' : asmF' canonK canonK' β ν y x / P = -thw η * (1 + δ₁) := by
    simp only [δ₁]; linarith only [hq]
  have hw' : asmW' canonK canonK' β ν y x / P = thw η + δ₂ := by simp only [δ₂]; ring
  have hu : -(x * asmF' canonK canonK' β ν y x) / P - thw η = thw η * ((x - 1) + x * δ₁) := by
    rw [show -(x * asmF' canonK canonK' β ν y x) / P = -x * (asmF' canonK canonK' β ν y x / P) by ring, hf']
    ring
  have hv : (-(x * asmW' canonK canonK' β ν y x) - 2) / P + thw η =
      -(thw η * (x - 1)) - x * δ₂ - 2 / P := by
    rw [show (-(x * asmW' canonK canonK' β ν y x) - 2) / P =
      -x * (asmW' canonK canonK' β ν y x / P) - 2 / P by ring, hw']
    ring
  have hxabs : |x| ≤ 1 + |x - 1| := by
    have := abs_add_le (x - 1) 1; rw [sub_add_cancel, abs_one] at this; linarith only [this]
  have hcross : |x - 1| * |δ₁| ≤ D / P * (C * a ^ 6) :=
    mul_le_mul hx1 (hδ1.trans (div_le_self (by positivity) hP1)) (abs_nonneg _) (by positivity)
  have hcross2 : |x - 1| * |δ₂| ≤ D / P * (C * a ^ 6) :=
    mul_le_mul hx1 (hδ2.trans (div_le_self (by positivity) hP1)) (abs_nonneg _) (by positivity)
  have hbu : |-(x * asmF' canonK canonK' β ν y x) / P - thw η| ≤
      D / P + C * a ^ 6 / P + D / P * (C * a ^ 6) := by
    rw [hu, abs_mul, abs_of_pos hth]
    have h3 : |(x - 1) + x * δ₁| ≤ |x - 1| + |x| * |δ₁| := by rw [← abs_mul]; exact abs_add_le _ _
    have h4 : |x| * |δ₁| ≤ |δ₁| + |x - 1| * |δ₁| := by
      linarith only [mul_le_mul_of_nonneg_right hxabs (abs_nonneg δ₁)]
    have h5 : |(x - 1) + x * δ₁| ≤ D / P + C * a ^ 6 / P + D / P * (C * a ^ 6) := by
      linarith only [h3, h4, hx1, hδ1, hcross]
    linarith only [h5, mul_le_mul_of_nonneg_right hth1 (abs_nonneg ((x - 1) + x * δ₁))]
  have hbv : |(-(x * asmW' canonK canonK' β ν y x) - 2) / P + thw η| ≤
      D / P + C * a ^ 6 / P + D / P * (C * a ^ 6) + 2 / P := by
    rw [hv]
    have h3 := abs_sub (-(thw η * (x - 1)) - x * δ₂) (2 / P)
    have h4 := abs_sub (-(thw η * (x - 1))) (x * δ₂)
    have h5 : |-(thw η * (x - 1))| ≤ D / P := by
      rw [abs_neg, abs_mul, abs_of_pos hth]
      linarith only [mul_le_mul_of_nonneg_right hth1 (abs_nonneg (x - 1)), hx1]
    have h6 : |x * δ₂| ≤ C * a ^ 6 / P + D / P * (C * a ^ 6) := by
      rw [abs_mul]; linarith only [mul_le_mul_of_nonneg_right hxabs (abs_nonneg δ₂), hδ2, hcross2]
    have h7 : |2 / P| = 2 / P := abs_of_pos (by positivity)
    linarith only [h3, h4, h5, h6, h7]
  have htot : D / P + C * a ^ 6 / P + D / P * (C * a ^ 6) +
      (D / P + C * a ^ 6 / P + D / P * (C * a ^ 6) + 2 / P) =
      2 * (D + 1) * (1 + C * a ^ 6) / P := by ring
  linarith only [hbu, hbv, htot]

private lemma profile_H5_deg7 (C : CutsData) :
    ∃ (C₅ β₅ : ℝ), 0 < C₅ ∧ ∀ β ≥ β₅, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      let a := refA ν β
      let P := refP ν β
      let Z := C.K * Real.log P
      ∀ x ≥ 0, |etaCoord P x| ≤ Z →
        |refFaU ν β x / P - (-(deriv innerTheta (etaCoord P x)))| +
          |refFaV ν β x / P - deriv innerTheta (etaCoord P x)| ≤ C₅ * (1 + a) ^ 7 / P := by
  have hCK0 : 0 < C.K := by linarith only [cutsData_K_ge_thousand C]
  obtain ⟨C₅, hC₅, βH5, hH5⟩ := profile_H5_aux' (Kc := C.K + 1) (by linarith only [hCK0])
  obtain ⟨βB, _, hB⟩ := canon_scale_bridge (Kc := C.K) (by linarith only [cutsData_K_ge_thousand C])
  obtain ⟨A₃, hA₃⟩ := eventually_pow_le_exp_half 7 (c := 4 * (4 * (C.K + 1) + 3) * (1 + C₅)) (by positivity)
  set K_coef : ℝ := 4 * (3 * (C.K + 1) + 3) * (1 + C₅) + 12 * 10 ^ 30 * (1 + 3 * C.K) + 8 * 10 ^ 30
  refine ⟨K_coef, max βH5 (max βB (Real.exp (max A₃ 1))), by positivity, fun β hβ ν hν => ?_⟩
  have hβH5 : βH5 ≤ β := (le_max_left _ _).trans hβ
  have hβB : βB ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans hβ
  have hβe : Real.exp (max A₃ 1) ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans hβ
  obtain ⟨hy, hy0, _, ξm, hξm, hmax, hPs0, hPs_half, _, hPs_err, _,
    ha50, hP8, _, hlogβ_le_a, _, hlogP_le, _, _, hstrip, _, _, _, _⟩ := hB β hβB ν hν
  obtain ⟨ξ₁, hξ₁, hmax₁, h5⟩ := hH5 β hβH5 ν hν _ hy hy0
  rw [← asmP_congr hξm hξ₁ hmax hmax₁] at h5
  set a := refA ν β
  set P := refP ν β
  set Ps := asmP canonK canonK' β ν (mZero canonK canonK' β ν) ξm
  have hP0 : 0 < P := by linarith only [hP8]
  have ha1 : 1 ≤ a := by linarith only [ha50]
  have hexp_le_P : Real.exp (a / 2) ≤ P := by
    have hsq : 1 ≤ Real.sqrt a := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ha1
    exact (le_mul_of_one_le_left (Real.exp_pos _).le hsq).trans (Pstar_bounds ha1).1
  have ha_ge : max A₃ 1 ≤ a :=
    ((Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) hβe)).mpr hβe).trans hlogβ_le_a
  have herr_le1 : 2 * ((C.K + 1) * (a + 2) + 2 + 1) * (1 + C₅ * a ^ 6) / Ps ≤ 1 := by
    rw [div_le_one hPs0]
    have h1 : (C.K + 1) * (a + 2) + 3 ≤ (4 * (C.K + 1) + 3) * a := by nlinarith only [ha1, hCK0]
    have h2 : 1 + C₅ * a ^ 6 ≤ (1 + C₅) * a ^ 6 := by
      have : 1 ≤ a ^ 6 := one_le_pow₀ ha1; nlinarith only [this, hC₅]
    have hm := mul_le_mul h1 h2 (by positivity) (by positivity)
    have h3 : 4 * ((C.K + 1) * (a + 2) + 3) * (1 + C₅ * a ^ 6) ≤ P := by
      refine le_trans ?_ ((hA₃ a ((le_max_left _ _).trans ha_ge)).trans hexp_le_P)
      linarith only [hm, show 4 * (((4 * (C.K + 1) + 3) * a) * ((1 + C₅) * a ^ 6)) =
        4 * (4 * (C.K + 1) + 3) * (1 + C₅) * a ^ 7 by ring]
    linarith only [h3, hPs_half]
  dsimp only
  intro x hx0 hη
  obtain ⟨hdiff_bd, _, hηs_bd⟩ := hstrip x hx0 hη
  set η := etaCoord P x
  set ηs := etaCoord Ps x
  have hxs : 1 + (ηs - innerC0) / Ps = x := by
    unfold ηs etaCoord; field_simp [hPs0.ne']; ring
  have h5x : |-((1 + (ηs - innerC0) / Ps) * asmF' canonK canonK' β ν (mZero canonK canonK' β ν)
        (1 + (ηs - innerC0) / Ps)) / Ps - thw ηs| +
      |(-((1 + (ηs - innerC0) / Ps) * asmW' canonK canonK' β ν (mZero canonK canonK' β ν)
        (1 + (ηs - innerC0) / Ps)) - 2) / Ps + thw ηs| ≤
      2 * ((C.K + 1) * (a + 2) + 2 + 1) * (1 + C₅ * a ^ 6) / Ps := h5 ηs hηs_bd
  rw [hxs] at h5x
  have hFaU_eq : refFaU ν β x = -(x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x) := by
    unfold refFaU profF'; simp only [hx0, ↓reduceIte]
  have hFaV_eq : refFaV ν β x = -(x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x) - 2 := by
    unfold refFaV profW'; simp only [hx0, ↓reduceIte]
  rw [← hFaU_eq, ← hFaV_eq] at h5x
  rw [deriv_innerTheta_eq_neg_thw η, neg_neg, sub_neg_eq_add]
  have hth : |thw ηs| ≤ 1 := by rw [abs_of_pos (thw_pos ηs)]; exact thw_le_one ηs
  have hFaU_le2 : |refFaU ν β x / Ps| ≤ 2 := by
    have ht := abs_add_le (refFaU ν β x / Ps - thw ηs) (thw ηs)
    simp only [sub_add_cancel] at ht
    linarith only [ht, hth, h5x, herr_le1, abs_nonneg (refFaV ν β x / Ps + thw ηs)]
  have hFaV_le2 : |refFaV ν β x / Ps| ≤ 2 := by
    have ht := abs_add_le (refFaV ν β x / Ps + thw ηs) (-thw ηs)
    simp only [add_neg_cancel_right, abs_neg] at ht
    linarith only [ht, hth, h5x, herr_le1, abs_nonneg (refFaU ν β x / Ps - thw ηs)]
  have hU_shift : |refFaU ν β x / P - refFaU ν β x / Ps| ≤ 4 * 10 ^ 30 * a ^ 3 / P := by
    rw [show refFaU ν β x / P - refFaU ν β x / Ps = (Ps / P - 1) * (refFaU ν β x / Ps) by
      field_simp [hP0.ne', hPs0.ne'], abs_mul]
    linarith only [mul_le_mul hPs_err hFaU_le2 (abs_nonneg _) (by positivity),
      show 2 * 10 ^ 30 * a ^ 3 / P * 2 = 4 * 10 ^ 30 * a ^ 3 / P by ring]
  have hV_shift : |refFaV ν β x / P - refFaV ν β x / Ps| ≤ 4 * 10 ^ 30 * a ^ 3 / P := by
    rw [show refFaV ν β x / P - refFaV ν β x / Ps = (Ps / P - 1) * (refFaV ν β x / Ps) by
      field_simp [hP0.ne', hPs0.ne'], abs_mul]
    linarith only [mul_le_mul hPs_err hFaV_le2 (abs_nonneg _) (by positivity),
      show 2 * 10 ^ 30 * a ^ 3 / P * 2 = 4 * 10 ^ 30 * a ^ 3 / P by ring]
  have hth_diff : |thw ηs - thw η| ≤ 6 * 10 ^ 30 * a ^ 3 * (1 + |η|) / P :=
    (thw_lip ηs η).trans hdiff_bd
  have htriU : |refFaU ν β x / P - thw η| ≤
      |refFaU ν β x / P - refFaU ν β x / Ps| + |refFaU ν β x / Ps - thw ηs| + |thw ηs - thw η| := by
    have h1 := abs_add_le (refFaU ν β x / P - refFaU ν β x / Ps) (refFaU ν β x / Ps - thw ηs)
    have h2 := abs_add_le (refFaU ν β x / P - thw ηs) (thw ηs - thw η)
    simp only [sub_add_sub_cancel] at h1 h2; linarith only [h1, h2]
  have htriV : |refFaV ν β x / P + thw η| ≤
      |refFaV ν β x / P - refFaV ν β x / Ps| + |refFaV ν β x / Ps + thw ηs| + |thw ηs - thw η| := by
    have h1 := abs_add_le (refFaV ν β x / P - refFaV ν β x / Ps) (refFaV ν β x / Ps + thw ηs)
    have h2 := abs_add_le (refFaV ν β x / P + thw ηs) (-(thw ηs - thw η))
    have e1 : refFaV ν β x / P - refFaV ν β x / Ps + (refFaV ν β x / Ps + thw ηs) =
        refFaV ν β x / P + thw ηs := by ring
    have e2 : refFaV ν β x / P + thw ηs + -(thw ηs - thw η) = refFaV ν β x / P + thw η := by ring
    rw [e1] at h1; rw [e2, abs_neg] at h2; linarith only [h1, h2]
  have h5_P : 2 * ((C.K + 1) * (a + 2) + 2 + 1) * (1 + C₅ * a ^ 6) / Ps ≤
      4 * ((C.K + 1) * (a + 2) + 3) * (1 + C₅ * a ^ 6) / P := by
    rw [div_le_div_iff₀ hPs0 hP0]
    have hnn : 0 ≤ 2 * ((C.K + 1) * (a + 2) + 3) * (1 + C₅ * a ^ 6) := by positivity
    nlinarith only [hPs_half, hnn]
  have h1η : 1 + |η| ≤ (1 + 3 * C.K) * (1 + a) := by
    have := mul_le_mul_of_nonneg_left hlogP_le hCK0.le
    nlinarith only [hη, this, ha50, hCK0]
  have hsum_bd : |refFaU ν β x / P - thw η| + |refFaV ν β x / P + thw η| ≤
      (4 * ((C.K + 1) * (a + 2) + 3) * (1 + C₅ * a ^ 6) +
        12 * 10 ^ 30 * a ^ 3 * ((1 + 3 * C.K) * (1 + a)) + 8 * 10 ^ 30 * a ^ 3) / P := by
    have hth2 : 2 * |thw ηs - thw η| ≤ 12 * 10 ^ 30 * a ^ 3 * ((1 + 3 * C.K) * (1 + a)) / P := by
      have hm := mul_le_mul_of_nonneg_left h1η (by positivity : 0 ≤ 12 * 10 ^ 30 * a ^ 3)
      have hd := div_le_div_of_nonneg_right hm hP0.le
      linarith only [hth_diff, hd, show 2 * (6 * 10 ^ 30 * a ^ 3 * (1 + |η|) / P) =
        12 * 10 ^ 30 * a ^ 3 * (1 + |η|) / P by ring]
    have hadd : (4 * ((C.K + 1) * (a + 2) + 3) * (1 + C₅ * a ^ 6) +
        12 * 10 ^ 30 * a ^ 3 * ((1 + 3 * C.K) * (1 + a)) + 8 * 10 ^ 30 * a ^ 3) / P =
        4 * ((C.K + 1) * (a + 2) + 3) * (1 + C₅ * a ^ 6) / P +
        12 * 10 ^ 30 * a ^ 3 * ((1 + 3 * C.K) * (1 + a)) / P + 8 * 10 ^ 30 * a ^ 3 / P := by ring
    linarith only [htriU, htriV, hU_shift, hV_shift, h5x, h5_P, hth2, hadd,
      show 4 * 10 ^ 30 * a ^ 3 / P + 4 * 10 ^ 30 * a ^ 3 / P = 8 * 10 ^ 30 * a ^ 3 / P by ring]
  refine hsum_bd.trans (div_le_div_of_nonneg_right ?_ hP0.le)
  have hA : 4 * ((C.K + 1) * (a + 2) + 3) * (1 + C₅ * a ^ 6) ≤
      4 * (3 * (C.K + 1) + 3) * (1 + C₅) * (1 + a) ^ 7 := by
    have h1 : (C.K + 1) * (a + 2) + 3 ≤ (3 * (C.K + 1) + 3) * (1 + a) := by nlinarith only [ha50, hCK0]
    have h2 : 1 + C₅ * a ^ 6 ≤ (1 + C₅) * (1 + a) ^ 6 := by
      have ha6 : a ^ 6 ≤ (1 + a) ^ 6 := pow_le_pow_left₀ (by linarith only [ha50]) (by linarith) 6
      have h16 : (1 : ℝ) ≤ (1 + a) ^ 6 := one_le_pow₀ (by linarith only [ha50])
      nlinarith only [ha6, h16, hC₅]
    linarith only [mul_le_mul h1 h2 (by positivity) (by positivity),
      show 4 * (((3 * (C.K + 1) + 3) * (1 + a)) * ((1 + C₅) * (1 + a) ^ 6)) =
        4 * (3 * (C.K + 1) + 3) * (1 + C₅) * (1 + a) ^ 7 by ring]
  have ha33 : a ^ 3 ≤ (1 + a) ^ 3 := pow_le_pow_left₀ (by linarith only [ha50]) (by linarith) 3
  have hB' : 12 * 10 ^ 30 * a ^ 3 * ((1 + 3 * C.K) * (1 + a)) ≤
      12 * 10 ^ 30 * (1 + 3 * C.K) * (1 + a) ^ 7 := by
    have h3 : (1 + a) ^ 4 ≤ (1 + a) ^ 7 := pow_le_pow_right₀ (by linarith only [ha50]) (by norm_num)
    have h4 : a ^ 3 * (1 + a) ≤ (1 + a) ^ 7 := by
      have h3' := mul_le_mul_of_nonneg_right ha33 (by linarith only [ha50] : (0 : ℝ) ≤ 1 + a)
      rw [show (1 + a) ^ 3 * (1 + a) = (1 + a) ^ 4 by ring] at h3'
      exact h3'.trans h3
    have hm := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 12 * 10 ^ 30 * (1 + 3 * C.K))
    linarith only [hm]
  have hC' : 8 * 10 ^ 30 * a ^ 3 ≤ 8 * 10 ^ 30 * (1 + a) ^ 7 := by
    have h2 : (1 + a) ^ 3 ≤ (1 + a) ^ 7 := pow_le_pow_right₀ (by linarith only [ha50]) (by norm_num)
    linarith only [mul_le_mul_of_nonneg_left (ha33.trans h2) (by norm_num : (0 : ℝ) ≤ 8 * 10 ^ 30)]
  simp only [K_coef]; linarith only [hA, hB', hC']

private lemma profile_H6a_deg1 (C : CutsData) :
    ∃ (C₆ β₆ : ℝ), 0 < C₆ ∧ ∀ β ≥ β₆, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      let a := refA ν β
      let P := refP ν β
      ∀ x ≥ 0, |etaCoord P x| ≤ C.K * Real.log P → |refSdotV ν β x| ≤ C₆ * (1 + a) := by
  have hCK0 : 0 < C.K := by linarith only [cutsData_K_ge_thousand C]
  obtain ⟨βH6, hH6⟩ := profile_H6 canonColdFamily
  obtain ⟨βB, _, hB⟩ := canon_scale_bridge (Kc := C.K) (by linarith only [cutsData_K_ge_thousand C])
  refine ⟨10400 * (1 + 2 * C.K), max βH6 βB, by positivity, fun β hβ ν hν => ?_⟩
  obtain ⟨_, _, F, _, _, _, _, _, _, _, _, ha50, _, _, _, _, hlogP_le, _, _, _, _, _, _, _⟩ :=
    hB β ((le_max_right _ _).trans hβ) ν hν
  have hν0 : 0 < ν := by linarith only [hν.1]
  dsimp only
  intro x hx0 hη
  obtain ⟨wd, _, rd, hwd, _, _, hstrip6, _, _, _⟩ := hH6 β ((le_max_left _ _).trans hβ) ν hν x hx0
  have hfun : (fun β' => profW ν β' x) =
      fun β' => asmW canonK canonK' β' ν (mZero canonK canonK' β' ν) x := by
    funext β'; unfold profW; rw [abs_of_nonneg hx0]
  have hsdot : refSdotV ν β x = β * wd := by unfold refSdotV refDot; rw [hfun, hwd.deriv]
  rw [hsdot]
  have hY : |innerC0 + refP ν β * (x - 1)| ≤ C.K * (refA ν β + 2) :=
    hη.trans (mul_le_mul_of_nonneg_left hlogP_le hCK0.le)
  have hb := hstrip6 (C.K * (refA ν β + 2)) hY
  set r := 1 / ν * Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) *
      asmF canonK canonK' β ν (mZero canonK canonK' β ν) x
  have hr0 : 0 < r := by have := F.fpos x hx0; positivity
  have hle : |β * wd| ≤ 10400 * (1 + C.K * (refA ν β + 2)) :=
    le_of_mul_le_mul_right (by linarith only [hb, abs_nonneg (β * rd)]) hr0
  refine hle.trans ?_
  nlinarith only [ha50, hCK0]

private lemma profile_H8a_deg1 (C : CutsData) :
    ∃ (C₈ β₈ : ℝ), 0 < C₈ ∧ ∀ β ≥ β₈, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      let a := refA ν β
      let P := refP ν β
      let μ := refMu ν β
      ∀ x ∈ Icc 0 (cutPoint (-C.K) P),
        gwNu a ν x * (|profF ν β x - refSdotU ν β x| + |dilOp (profF ν β) x| +
            |dilOp (refSdotU ν β) x|) ≤ C₈ * (1 + a) * μ * P := by
  have hK1 : 10 ≤ C.K - 1 := by linarith only [cutsData_K_ge_thousand C]
  obtain ⟨Cfdot, hCfdot, βfdot, hfdot⟩ := profile_H8_fdot canonColdFamily hK1
  obtain ⟨βflux, hflux⟩ := profile_H8_flux canonColdFamily hK1
  obtain ⟨CDf, hCDf, βDf, hDf⟩ := profile_H8_Dfdot canonColdFamily hK1
  obtain ⟨βx, _, hfx⟩ := fuel_dot_xderiv canonColdFamily
  obtain ⟨βB, _, hB⟩ := canon_scale_bridge (Kc := C.K) (by linarith only [cutsData_K_ge_thousand C])
  refine ⟨4 * Cfdot + 2 * CDf + 4, max (max (max βfdot βflux) (max βDf βx)) βB,
    by positivity, fun β hβ ν hν => ?_⟩
  have hm1 := (le_max_left _ _).trans hβ
  have hβfdot : βfdot ≤ β := ((le_max_left _ _).trans (le_max_left _ _)).trans hm1
  have hβflux : βflux ≤ β := ((le_max_right _ _).trans (le_max_left _ _)).trans hm1
  have hβDf : βDf ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans hm1
  have hβx : βx ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans hm1
  have hβB : βB ≤ β := (le_max_right _ _).trans hβ
  obtain ⟨hy, hy0, F, ξm, hξm, hmax, _, _, hPs_two, _, _, ha50, hP8, _, _, _, _, _, _, _, hxc_le, _, _, _⟩ :=
    hB β hβB ν hν
  obtain ⟨ξ₁, hξ₁, hmax₁, hfdot_x⟩ := hfdot β hβfdot ν hν
  obtain ⟨ξ₂, hξ₂, hmax₂, hflux_x⟩ := hflux β hβflux ν hν _ hy hy0
  obtain ⟨ξ₃, hξ₃, hmax₃, _, hDf_x⟩ := hDf β hβDf ν hν
  rw [← asmP_congr hξm hξ₁ hmax hmax₁] at hfdot_x
  rw [← asmP_congr hξm hξ₂ hmax hmax₂] at hflux_x
  rw [← asmP_congr hξm hξ₃ hmax hmax₃] at hDf_x
  set a := refA ν β; set P := refP ν β; set μ := refMu ν β
  set Ps := asmP canonK canonK' β ν (mZero canonK canonK' β ν) ξm
  have hP0 : 0 < P := by linarith only [hP8]
  have hμ0 : 0 < μ := F.hμ.1
  dsimp only
  intro x hx
  have hx_s : x ∈ Icc 0 (1 + (-((C.K - 1) * Real.log Ps) - innerC0) / Ps) :=
    ⟨hx.1, hx.2.trans (by rw [show 1 + (-((C.K - 1) * Real.log Ps) - innerC0) / Ps =
      cutPoint (-(C.K - 1)) Ps by unfold cutPoint; ring]; exact hxc_le)⟩
  have hgw_eq : gwNu a ν x = Real.exp (-(a * x ^ 2) / (2 * ν)) := by unfold gwNu; congr 1; ring
  rw [hgw_eq]
  obtain ⟨fd, hfd, hbd1⟩ := hfdot_x x hx_s
  have hfx_eq : profF ν β x = asmF canonK canonK' β ν (mZero canonK canonK' β ν) x := by
    unfold profF; rw [abs_of_nonneg hx.1]
  have hsdot_eq : refSdotU ν β x = β * fd := by
    unfold refSdotU refDot
    rw [show (fun β' => profF ν β' x) = fun β' => asmF canonK canonK' β' ν (mZero canonK canonK' β' ν) x by
      funext β'; unfold profF; rw [abs_of_nonneg hx.1], hfd.deriv]
  have hT1 : Real.exp (-(a * x ^ 2) / (2 * ν)) * |profF ν β x - refSdotU ν β x| ≤
      4 * Cfdot * a * μ * P := by
    rw [hfx_eq, hsdot_eq]
    have hbd1' : Real.exp (-(a * x ^ 2) / (2 * ν)) *
        |asmF canonK canonK' β ν (mZero canonK canonK' β ν) x - β * fd| ≤ 2 * Cfdot * a * μ * Ps := hbd1
    refine hbd1'.trans ?_
    linarith only [mul_le_mul_of_nonneg_left hPs_two (by positivity : 0 ≤ 2 * Cfdot * a * μ),
      show 2 * Cfdot * a * μ * (2 * P) = 4 * Cfdot * a * μ * P by ring]
  have hT2 : Real.exp (-(a * x ^ 2) / (2 * ν)) * |dilOp (profF ν β) x| ≤ 4 * μ * P := by
    rcases eq_or_lt_of_le hx.1 with rfl | hxpos
    · simp [dilOp]; positivity
    · have hev : profF ν β =ᶠ[𝓝 x] asmF canonK canonK' β ν (mZero canonK canonK' β ν) := by
        filter_upwards [Ioi_mem_nhds hxpos] with t ht
        unfold profF; rw [abs_of_nonneg (le_of_lt ht)]
      have hd : deriv (profF ν β) x = asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x := by
        rw [hev.deriv_eq, (F.ode x hx.1).1.deriv]
      rw [show |dilOp (profF ν β) x| = |x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x| by
        unfold dilOp; rw [hd, abs_neg]]
      have hfl : Real.exp (-(a * x ^ 2) / (2 * ν)) *
          |x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x| ≤ 2 * μ * Ps :=
        (hflux_x x hx_s).2.2
      refine hfl.trans ?_
      linarith only [mul_le_mul_of_nonneg_left hPs_two (by positivity : 0 ≤ 2 * μ),
        show 2 * μ * (2 * P) = 4 * μ * P by ring]
  have hT3 : Real.exp (-(a * x ^ 2) / (2 * ν)) * |dilOp (refSdotU ν β) x| ≤
      2 * CDf * a * μ * P := by
    rcases eq_or_lt_of_le hx.1 with rfl | hxpos
    · simp [dilOp]; positivity
    · obtain ⟨fpd, hfpd, _, _, hbd3⟩ := hDf_x x hx_s
      have hev : refSdotU ν β =ᶠ[𝓝 x]
          fun t => β * deriv (fun β' => asmF canonK canonK' β' ν (mZero canonK canonK' β' ν) t) β := by
        filter_upwards [Ioi_mem_nhds hxpos] with t ht
        unfold refSdotU refDot
        rw [show (fun β' => profF ν β' t) = fun β' => asmF canonK canonK' β' ν (mZero canonK canonK' β' ν) t by
          funext β'; unfold profF; rw [abs_of_nonneg (le_of_lt ht)]]
      have hd : deriv (refSdotU ν β) x = β * fpd := by
        rw [hev.deriv_eq, ((hfx β hβx ν hν x hxpos).const_mul β).deriv, hfpd.deriv]
      rw [show |dilOp (refSdotU ν β) x| = |x * (β * fpd)| by unfold dilOp; rw [hd, abs_neg]]
      have hbd3' : Real.exp (-(a * x ^ 2) / (2 * ν)) * |x * (β * fpd)| ≤ CDf * a * μ * Ps := hbd3
      refine hbd3'.trans ?_
      linarith only [mul_le_mul_of_nonneg_left hPs_two (by positivity : 0 ≤ CDf * a * μ),
        show CDf * a * μ * (2 * P) = 2 * CDf * a * μ * P by ring]
  rw [mul_add, mul_add]
  refine (add_le_add (add_le_add hT1 hT2) hT3).trans ?_
  have hμP : 0 ≤ μ * P := by positivity
  have h1 : 4 * Cfdot * a + 4 + 2 * CDf * a ≤ (4 * Cfdot + 2 * CDf + 4) * (1 + a) := by
    nlinarith only [ha50, hCfdot, hCDf]
  linarith only [mul_le_mul_of_nonneg_right h1 hμP]

private lemma profile_H9a_deg1 (C : CutsData) :
    ∃ β₉ : ℝ, ∀ β ≥ β₉, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      let a := refA ν β
      let P := refP ν β
      ∀ x ∈ Icc 0 (cutPoint (-C.K) P), |refFaV ν β x| ≤ 60 * (1 + a) * (1 + x ^ 2 / gw a x) := by
  obtain ⟨βcold, hcold⟩ := cold_Fav canonColdFamily
  obtain ⟨βB, _, hB⟩ := canon_scale_bridge (Kc := C.K) (by linarith only [cutsData_K_ge_thousand C])
  refine ⟨max βcold βB, fun β hβ ν hν => ?_⟩
  obtain ⟨hy, hy0, _, _, _, _, _, _, _, _, _, ha50, _, _, _, _, _, _, _, _, _, _, _, hxc_ell⟩ :=
    hB β ((le_max_right _ _).trans hβ) ν hν
  set a := refA ν β
  dsimp only
  intro x hx
  have hx_ell : x ∈ Icc 0 (aEll β (mZero canonK canonK' β ν)) :=
    ⟨hx.1, hx.2.trans (hxc_ell (cutsData_K_ge_thousand C))⟩
  have hbd : |x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x + 2| ≤
      2 * a * x ^ 2 * Real.exp (a * x ^ 2 / 2) + 3 :=
    hcold β ((le_max_left _ _).trans hβ) ν hν _ hy hy0 x hx_ell
  have hV : |refFaV ν β x| = |x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x + 2| := by
    unfold refFaV profW'; simp only [hx.1, ↓reduceIte]
    rw [show -(x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x) - 2 =
      -(x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x + 2) by ring, abs_neg]
  rw [hV]
  refine hbd.trans ?_
  have hgw_inv : x ^ 2 / gw a x = x ^ 2 * Real.exp (a * x ^ 2 / 2) := by
    unfold gw; rw [show -(a * x ^ 2) / 2 = -(a * x ^ 2 / 2) by ring, Real.exp_neg, div_inv_eq_mul]
  rw [hgw_inv]
  have hterm : 0 ≤ x ^ 2 * Real.exp (a * x ^ 2 / 2) := by positivity
  nlinarith only [ha50, hterm]

/-! ### Uniform-in-`C` `(H1)–(H9)` Theorem -/

/-- **Uniform-in-`C` `(H1)–(H9)` for the canonical profile family**: the polynomial `Np₀` and
constants `(ch₀, Cf₀, cf₀, ηh₀) = (1/800, 40000, 1/100, 21)` are chosen BEFORE `C : CutsData`,
with `1 ≤ Np₀.coeff 0`. -/
theorem canon_profileHypH1_H9_uniform :
    ∃ (Np₀ : PosPoly) (ch₀ Cf₀ cf₀ ηh₀ : ℝ),
      0 < ch₀ ∧ 0 < Cf₀ ∧ 0 < cf₀ ∧ 1 ≤ Np₀.coeff 0 ∧
      ∀ (C : CutsData), ∃ βstar : ℝ, ∀ β ≥ βstar, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
        ProfileHypH1_H9 ν β C Np₀ ch₀ Cf₀ cf₀ ηh₀ := by
  obtain ⟨N1, β1_0, hH1_0⟩ := canon_profile_H1 canonCutsData
  obtain ⟨β3, hH3⟩ := canon_profile_H3
  obtain ⟨N7, β7, hH7⟩ := canon_profile_H7
  obtain ⟨N9_0, β9_0, hH9_0⟩ := canon_profile_H9 canonCutsData
  let P8 : PosPoly := PosPoly.oneAddPow 60 (by positivity) 8
  let Np₀ : PosPoly := ((N1.maxPoly N7).maxPoly N9_0).maxPoly P8
  have hP8_eval : ∀ a, P8.eval a = 60 * (1 + a) ^ 8 := PosPoly.eval_oneAddPow 60 (by positivity) 8
  have hP8_deg : 8 ≤ Np₀.deg := by
    have h1 : P8.deg = 8 := deg_oneAddPow 60 (by positivity) 8
    rw [← h1]
    exact posPoly_deg_le_maxPoly_right _ P8
  have hcoeff0 : 1 ≤ Np₀.coeff 0 := by
    rw [← posPoly_eval_zero Np₀]
    have h1 : P8.eval 0 ≤ Np₀.eval 0 := ((N1.maxPoly N7).maxPoly N9_0).eval_le_maxPoly_right P8 le_rfl
    rw [hP8_eval 0] at h1
    norm_num at h1
    linarith only [h1]
  refine ⟨Np₀, 1 / 800, 40000, 1 / 100, 21, by norm_num, by norm_num, by norm_num, hcoeff0, fun C => ?_⟩
  obtain ⟨_, β1_C, hH1_C⟩ := canon_profile_H1 C
  obtain ⟨C₂, β2, hC₂, hH2⟩ := profile_H2_deg6 C
  obtain ⟨β4, hH4⟩ := canon_profile_H4 C
  obtain ⟨C₅, β5, hC₅, hH5⟩ := profile_H5_deg7 C
  obtain ⟨C₆, β6a, hC₆, hH6a⟩ := profile_H6a_deg1 C
  obtain ⟨_, β6, hH6⟩ := canon_profile_H6 C
  obtain ⟨C₈, β8a, hC₈, hH8a⟩ := profile_H8a_deg1 C
  obtain ⟨_, β8, hH8⟩ := canon_profile_H8 C
  obtain ⟨β9a, hH9a⟩ := profile_H9a_deg1 C
  obtain ⟨βB, _, hB⟩ := canon_scale_bridge (Kc := 10) (by norm_num)
  let A_big : ℝ := max (max C₂ C₅) (max C₆ C₈)
  let βstar : ℝ := max (max (max (max β1_0 β1_C) (max β2 β3)) (max (max β4 β5) (max β6a β6)))
    (max (max (max β7 β8a) (max β8 β9_0)) (max (max β9a βB) (Real.exp A_big)))
  refine ⟨βstar, fun β hβ ν hν => ?_⟩
  have hL := (le_max_left _ _).trans hβ
  have hR := (le_max_right _ _).trans hβ
  have hL1 := (le_max_left _ _).trans hL
  have hL2 := (le_max_right _ _).trans hL
  have hR1 := (le_max_left _ _).trans hR
  have hR2 := (le_max_right _ _).trans hR
  have hβ1_0 : β1_0 ≤ β := ((le_max_left _ _).trans (le_max_left _ _)).trans hL1
  have hβ1_C : β1_C ≤ β := ((le_max_right _ _).trans (le_max_left _ _)).trans hL1
  have hβ2 : β2 ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans hL1
  have hβ3 : β3 ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans hL1
  have hβ4 : β4 ≤ β := ((le_max_left _ _).trans (le_max_left _ _)).trans hL2
  have hβ5 : β5 ≤ β := ((le_max_right _ _).trans (le_max_left _ _)).trans hL2
  have hβ6a : β6a ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans hL2
  have hβ6 : β6 ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans hL2
  have hβ7 : β7 ≤ β := ((le_max_left _ _).trans (le_max_left _ _)).trans hR1
  have hβ8a : β8a ≤ β := ((le_max_right _ _).trans (le_max_left _ _)).trans hR1
  have hβ8 : β8 ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans hR1
  have hβ9_0 : β9_0 ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans hR1
  have hβ9a : β9a ≤ β := ((le_max_left _ _).trans (le_max_left _ _)).trans hR2
  have hβB : βB ≤ β := ((le_max_right _ _).trans (le_max_left _ _)).trans hR2
  have hβe : Real.exp A_big ≤ β := (le_max_right _ _).trans hR2
  obtain ⟨_, _, F, _, _, _, _, _, _, _, _, ha50, hP8', _, hlogβ_le_a, _, _, _, _, _, _, _, _, _⟩ :=
    hB β hβB ν hν
  set a := refA ν β
  set P := refP ν β
  have ha0 : 0 ≤ a := by linarith only [ha50]
  have hP0 : 0 < P := by linarith only [hP8']
  have hμ0 : 0 < refMu ν β := F.hμ.1
  have h1a : 1 ≤ 1 + a := by linarith only [ha0]
  have ha_ge_Abig : A_big ≤ a :=
    ((Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) hβe)).mpr hβe).trans hlogβ_le_a
  have hC₂_le : C₂ ≤ 1 + a := by
    have := ((le_max_left _ _).trans (le_max_left _ _)).trans ha_ge_Abig; linarith only [this]
  have hC₅_le : C₅ ≤ 1 + a := by
    have := ((le_max_right _ _).trans (le_max_left _ _)).trans ha_ge_Abig; linarith only [this]
  have hC₆_le : C₆ ≤ 1 + a := by
    have := ((le_max_left _ _).trans (le_max_right _ _)).trans ha_ge_Abig; linarith only [this]
  have hC₈_le : C₈ ≤ 1 + a := by
    have := ((le_max_right _ _).trans (le_max_right _ _)).trans ha_ge_Abig; linarith only [this]
  have hN1_le : N1.eval a ≤ Np₀.eval a :=
    (N1.eval_le_maxPoly_left N7 ha0).trans
      (((N1.maxPoly N7).eval_le_maxPoly_left N9_0 ha0).trans
        (((N1.maxPoly N7).maxPoly N9_0).eval_le_maxPoly_left P8 ha0))
  have hN7_le : N7.eval a ≤ Np₀.eval a :=
    (N1.eval_le_maxPoly_right N7 ha0).trans
      (((N1.maxPoly N7).eval_le_maxPoly_left N9_0 ha0).trans
        (((N1.maxPoly N7).maxPoly N9_0).eval_le_maxPoly_left P8 ha0))
  have hN9_le : N9_0.eval a ≤ Np₀.eval a :=
    ((N1.maxPoly N7).eval_le_maxPoly_right N9_0 ha0).trans
      (((N1.maxPoly N7).maxPoly N9_0).eval_le_maxPoly_left P8 ha0)
  have hP8_le : 60 * (1 + a) ^ 8 ≤ Np₀.eval a := by
    rw [← hP8_eval a]
    exact ((N1.maxPoly N7).maxPoly N9_0).eval_le_maxPoly_right P8 ha0
  have hpow8 : ∀ {d : ℕ} {K : ℝ}, d ≤ 7 → K ≤ 1 + a → K * (1 + a) ^ d ≤ Np₀.eval a := by
    intro d K hd hK
    have h1 : K * (1 + a) ^ d ≤ (1 + a) ^ (d + 1) := by
      rw [pow_succ']; exact mul_le_mul_of_nonneg_right hK (by positivity)
    have h2 : (1 + a) ^ (d + 1) ≤ (1 + a) ^ 8 := pow_le_pow_right₀ h1a (by omega)
    have h3 : (1 + a) ^ 8 ≤ 60 * (1 + a) ^ 8 := by
      have hnn : 0 ≤ (1 + a) ^ 8 := by positivity
      linarith only [hnn]
    exact h1.trans (h2.trans (h3.trans hP8_le))
  obtain ⟨h1a', h1b, h1c, h1d, _⟩ := hH1_0 β hβ1_0 ν hν
  obtain ⟨_, _, _, _, h1e⟩ := hH1_C β hβ1_C ν hν
  obtain ⟨h3a, h3b⟩ := hH3 β hβ3 ν hν
  have h4 := hH4 β hβ4 ν hν
  obtain ⟨_, h6b, h6c⟩ := hH6 β hβ6 ν hν
  obtain ⟨h7a, h7b, h7c⟩ := hH7 β hβ7 ν hν
  obtain ⟨_, h8b⟩ := hH8 β hβ8 ν hν
  obtain ⟨_, h9b⟩ := hH9_0 β hβ9_0 ν hν
  have hN1_inv : (Np₀.eval a)⁻¹ ≤ (N1.eval a)⁻¹ := inv_anti₀ (N1.eval_pos ha0) hN1_le
  refine ⟨⟨hN1_inv.trans h1a', h1b.trans hN1_le,
      (mul_le_mul_of_nonneg_right hN1_inv (Real.rpow_nonneg hP0.le _)).trans h1c,
      h1d.trans (mul_le_mul_of_nonneg_right hN1_le (Real.rpow_nonneg hP0.le _)), h1e⟩,
    ?_, ⟨?_, ?_⟩, h4, ?_, ⟨?_, h6b, h6c⟩, ⟨?_, ?_, ?_⟩, ⟨?_, h8b⟩, ⟨?_, ?_⟩⟩
  · -- (H2)
    intro x hx0 hη
    refine (hH2 β hβ2 ν hν x hx0 hη).trans ?_
    have hcoef : C₂ * (1 + a) ^ 6 ≤ Np₀.eval a := hpow8 (by norm_num) hC₂_le
    have hdeg : (1 + |etaCoord P x|) ^ 6 ≤ (1 + |etaCoord P x|) ^ Np₀.deg :=
      pow_le_pow_right₀ (by linarith only [abs_nonneg (etaCoord P x)]) (by omega)
    exact mul_le_mul (mul_le_mul_of_nonneg_right hcoef (inv_nonneg.mpr hP0.le)) hdeg
      (by positivity) (mul_nonneg (Np₀.eval_nonneg ha0) (inv_nonneg.mpr hP0.le))
  · -- (H3a)
    intro x hx0 hη hx2
    obtain ⟨hq, hf⟩ := h3a x hx0 hη hx2
    refine ⟨hq, hf.trans ?_⟩
    linarith only [Real.exp_pos (-((1 / 100 : ℝ) * (etaCoord P x - 21)))]
  · -- (H3b)
    intro x hx2
    obtain ⟨hlo, hhi, hef⟩ := h3b x hx2
    refine ⟨hlo, hhi.trans ?_, hef⟩
    have : 0 ≤ P ^ 2 * (1 + x) ^ (-2 : ℝ) :=
      mul_nonneg (sq_nonneg P) (Real.rpow_nonneg (by linarith only [hx2]) _)
    nlinarith only [this]
  · -- (H5)
    intro x hx0 hη
    exact (hH5 β hβ5 ν hν x hx0 hη).trans
      (div_le_div_of_nonneg_right (hpow8 le_rfl hC₅_le) hP0.le)
  · -- (H6a)
    intro x hx0 hη
    exact (hH6a β hβ6a ν hν x hx0 hη).trans (by
      simpa only [pow_one] using hpow8 (d := 1) (by norm_num) hC₆_le)
  · -- (H7a)
    exact h7a.trans (mul_le_mul_of_nonneg_right hN7_le hP0.le)
  · -- (H7b)
    exact h7b.trans (mul_le_mul_of_nonneg_right hN7_le hP0.le)
  · -- (H7c)
    intro x hx
    exact (h7c x hx).trans (mul_le_mul_of_nonneg_right hN7_le (sq_nonneg P))
  · -- (H8a)
    intro x hx
    refine (hH8a β hβ8a ν hν x hx).trans ?_
    have hcoef : C₈ * (1 + a) ≤ Np₀.eval a := by
      simpa only [pow_one] using hpow8 (d := 1) (by norm_num) hC₈_le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hμ0.le) hP0.le
  · -- (H9a)
    intro x hx
    refine (hH9a β hβ9a ν hν x hx).trans ?_
    have h60 : 60 * (1 + a) ≤ Np₀.eval a := by
      have h1 : 60 * (1 + a) ≤ 60 * (1 + a) ^ 8 :=
        mul_le_mul_of_nonneg_left
          (by simpa only [pow_one] using pow_le_pow_right₀ h1a (by norm_num : 1 ≤ 8))
          (by norm_num)
      exact h1.trans hP8_le
    exact mul_le_mul_of_nonneg_right h60 (add_nonneg zero_le_one (div_nonneg (sq_nonneg x) (gw_pos a x).le))
  · -- (H9b)
    intro x hx0
    exact (h9b x hx0).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN9_le hP0.le) (by linarith only [hx0]))

end ThermoBlowup.Dyn.Final.S
