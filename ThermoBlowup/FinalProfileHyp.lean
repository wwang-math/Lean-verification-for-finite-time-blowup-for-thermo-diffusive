import ThermoBlowup.DynPF3
import Batteries.Tactic.OpenPrivate

/-!
# (H1)–(H9) with constants that do not depend on the cuts

In `rc9:mainsec`, `rc9:negl`, `rc9:admissible` the polynomial `N_p` of the profile hypotheses is fixed before the analysis
cuts are enlarged. `canon_profileHypH1_H9` gives a polynomial for every choice of the cuts; its degrees do not depend on
the cuts, only the coefficients do. One more power of `1 + a` absorbs the coefficients for large `β`:
`profileHypH1_H9_unif` has one polynomial for all cuts, and only the threshold for `β` depends on them.
-/

open Real Set Filter Topology MeasureTheory
open scoped BigOperators

open private profile_H5_aux from ThermoBlowup.DynPF3

namespace ThermoBlowup.Dyn.PF

/-- **(H1) for the canonical constructed profile family, with a degree that does not depend on the cuts** (for any `C : CutsData`,
uniformly in `ν ∈ [1/2, 1]`). -/
theorem canon_profile_H1_deg (C : CutsData) :
    ∃ (c : ℝ) (hc : 0 < c) (β₁ : ℝ), ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      let a := refA ν β
      let P := refP ν β
      let μ := refMu ν β
      let L := ν⁻¹
      let xc := cutPoint (-C.K) P
      let f := profF ν β
      ((PosPoly.oneAddPow c hc 6).eval a)⁻¹ ≤ P * gw a 1 ∧ P * gw a 1 ≤ (PosPoly.oneAddPow c hc 6).eval a ∧
      ((PosPoly.oneAddPow c hc 6).eval a)⁻¹ * P ^ (-L) ≤ μ ∧ μ ≤ (PosPoly.oneAddPow c hc 6).eval a * P ^ (-L) ∧
      ∀ x ∈ Icc 0 xc, 0 < f x ∧ f x ≤ f 0 ∧ f 0 ≤ P := by
  have hK1 : 10 ≤ C.K - 1 := by linarith only [cutsData_K_ge_thousand C]
  obtain ⟨_, _, βH, hH⟩ := profile_hyp_H canonColdFamily hK1
  obtain ⟨βB, _, hB⟩ := canon_scale_bridge (Kc := C.K) (by linarith only [cutsData_K_ge_thousand C])
  refine ⟨10 ^ 6, by norm_num, max βH βB, fun β hβ ν hν => ?_⟩
  set N1 : PosPoly := PosPoly.oneAddPow (10 ^ 6) (by positivity) 6
  have hβH : βH ≤ β := le_trans (le_max_left _ _) hβ
  have hβB : βB ≤ β := le_trans (le_max_right _ _) hβ
  obtain ⟨hy, hy0, F, ξm, hξm, hmax, hPs0, hPs_half, hPs_two, _, _,
    ha50, hP8, _, _, _, _, _, _, _, hxc_le, _, _, _⟩ := hB β hβB ν hν
  obtain ⟨ξ₁, hξ₁, hmax₁, ⟨_, _, hμ_lo, hμ_hi, hgw_lo, hgw_hi, hf0_eq, _, hfuel⟩, _, _, _⟩ :=
    hH β hβH ν hν _ hy hy0
  have hPeq := asmP_congr hξm hξ₁ hmax hmax₁
  rw [← hPeq] at hμ_lo hμ_hi hgw_lo hgw_hi hfuel
  set a := refA ν β
  set P := refP ν β
  set Ps := asmP canonK canonK' β ν (mZero canonK canonK' β ν) ξm
  have hP0 : 0 < P := by linarith only [hP8]
  have hN1_eval : N1.eval a = 10 ^ 6 * (1 + a) ^ 6 := PosPoly.eval_oneAddPow _ _ 6 a
  have hN1_pos : 0 < N1.eval a := by rw [hN1_eval]; positivity
  have hgw_eq : gw a 1 = Real.exp (-(a / 2)) := by unfold gw; ring_nf
  have hgw_pos : 0 < gw a 1 := gw_pos a 1
  have hL_ge : (1 : ℝ) ≤ ν⁻¹ := one_le_inv₀ (by linarith only [hν.1]) |>.mpr hν.2
  have hL_le : ν⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith only [hν.1]) (by norm_num)]; linarith only [hν.1]
  have hinv_eq : -(1 / ν) = -ν⁻¹ := by rw [one_div]
  rw [hinv_eq] at hμ_lo hμ_hi
  have hP_rpow_lo : P ^ (-ν⁻¹) / 4 ≤ Ps ^ (-ν⁻¹) := by
    have h1 : Ps ^ (-ν⁻¹) ≥ (2 * P) ^ (-ν⁻¹) :=
      Real.rpow_le_rpow_of_nonpos hPs0 hPs_two (by linarith only [hL_ge])
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hP0.le] at h1
    have h2 : (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (-ν⁻¹) := by
      have : (2 : ℝ) ^ (-(2 : ℝ)) ≤ (2 : ℝ) ^ (-ν⁻¹) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hL_le])
      have h22 : (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_two]; norm_num
      linarith only [this, h22]
    have hm := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hP0.le (-ν⁻¹))
    linarith only [h1, hm]
  have hP_rpow_hi : Ps ^ (-ν⁻¹) ≤ 4 * P ^ (-ν⁻¹) := by
    have h1 : Ps ^ (-ν⁻¹) ≤ (P / 2) ^ (-ν⁻¹) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hPs_half (by linarith only [hL_ge])
    rw [Real.div_rpow hP0.le (by norm_num : (0 : ℝ) ≤ 2)] at h1
    have h2 : (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (-ν⁻¹) := by
      have : (2 : ℝ) ^ (-(2 : ℝ)) ≤ (2 : ℝ) ^ (-ν⁻¹) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hL_le])
      have h22 : (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_two]; norm_num
      linarith only [this, h22]
    have hdiv : P ^ (-ν⁻¹) / (2 : ℝ) ^ (-ν⁻¹) ≤ 4 * P ^ (-ν⁻¹) := by
      rw [div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)]
      nlinarith only [h2, Real.rpow_nonneg hP0.le (-ν⁻¹)]
    exact h1.trans hdiv
  refine ⟨?_, ?_, ?_, ?_, fun x hx => ?_⟩
  · -- `(N1.eval a)⁻¹ ≤ P * gw a 1`
    have h1 : 1 / 240 ≤ P * gw a 1 := by
      rw [hgw_eq]
      have hlo : 1 / 120 ≤ Ps * Real.exp (-(a / 2)) := hgw_lo
      have hm : Ps * Real.exp (-(a / 2)) ≤ (2 * P) * Real.exp (-(a / 2)) :=
        mul_le_mul_of_nonneg_right hPs_two (Real.exp_pos _).le
      linarith only [hlo, hm]
    have h2 : (N1.eval a)⁻¹ ≤ 1 / 240 := by
      rw [inv_le_comm₀ hN1_pos (by norm_num), hN1_eval]
      have : (1 : ℝ) ≤ (1 + a) ^ 6 := one_le_pow₀ (by linarith only [ha50])
      nlinarith only [this]
    exact h2.trans h1
  · -- `P * gw a 1 ≤ N1.eval a`
    have h1 : P * gw a 1 ≤ 240 * a ^ 2 := by
      rw [hgw_eq]
      have hhi : Ps * Real.exp (-(a / 2)) ≤ 120 * a ^ 2 := hgw_hi
      have hm : (P / 2) * Real.exp (-(a / 2)) ≤ Ps * Real.exp (-(a / 2)) :=
        mul_le_mul_of_nonneg_right hPs_half (Real.exp_pos _).le
      linarith only [hhi, hm]
    refine h1.trans ?_
    rw [hN1_eval]
    have h2 : a ^ 2 ≤ (1 + a) ^ 6 := by
      have ha_le : a ≤ 1 + a := by linarith
      have hs : a ^ 2 ≤ (1 + a) ^ 2 := pow_le_pow_left₀ (by linarith only [ha50]) ha_le 2
      have hp : (1 + a) ^ 2 ≤ (1 + a) ^ 6 := pow_le_pow_right₀ (by linarith only [ha50]) (by norm_num)
      exact hs.trans hp
    nlinarith only [h2]
  · -- `(N1.eval a)⁻¹ * P ^ (-ν⁻¹) ≤ refMu ν β`
    have h1 : P ^ (-ν⁻¹) / (4 * 10 ^ 5) ≤ refMu ν β := by
      change Ps ^ (-ν⁻¹) / 10 ^ 5 ≤ refMu ν β at hμ_lo
      linarith only [hμ_lo, hP_rpow_lo]
    have h2 : (N1.eval a)⁻¹ ≤ 1 / (4 * 10 ^ 5) := by
      rw [inv_le_comm₀ hN1_pos (by positivity), hN1_eval]
      have : (1 : ℝ) ≤ (1 + a) ^ 6 := one_le_pow₀ (by linarith only [ha50])
      nlinarith only [this]
    have hm := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hP0.le (-ν⁻¹))
    linarith only [h1, hm]
  · -- `refMu ν β ≤ N1.eval a * P ^ (-ν⁻¹)`
    change refMu ν β ≤ 10 ^ 5 * a ^ 6 * Ps ^ (-ν⁻¹) at hμ_hi
    have h1 : refMu ν β ≤ 4 * 10 ^ 5 * a ^ 6 * P ^ (-ν⁻¹) := by
      have hm := mul_le_mul_of_nonneg_left hP_rpow_hi (by positivity : 0 ≤ 10 ^ 5 * a ^ 6)
      linarith only [hμ_hi, hm]
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hP0.le (-ν⁻¹)))
    rw [hN1_eval]
    have ha6 : a ^ 6 ≤ (1 + a) ^ 6 := pow_le_pow_left₀ (by linarith only [ha50]) (by linarith) 6
    have ha60 : 0 ≤ a ^ 6 := by positivity
    nlinarith only [ha6, ha60]
  · -- `0 < f x ∧ f x ≤ f 0 ∧ f 0 ≤ P`
    have hx_s : x ∈ Icc 0 (1 + (-((C.K - 1) * Real.log Ps) - innerC0) / Ps) := by
      refine ⟨hx.1, hx.2.trans ?_⟩
      have he : cutPoint (-(C.K - 1)) Ps = 1 + (-((C.K - 1) * Real.log Ps) - innerC0) / Ps := by
        unfold cutPoint; ring
      rw [← he]; exact hxc_le
    obtain ⟨hfp, hfle⟩ := hfuel x hx_s
    have hfx_eq : profF ν β x = asmF canonK canonK' β ν (mZero canonK canonK' β ν) x := by
      unfold profF; rw [abs_of_nonneg hx.1]
    have hf0_eq' : profF ν β 0 = asmF canonK canonK' β ν (mZero canonK canonK' β ν) 0 := by
      unfold profF; simp
    have hf0_le_P : profF ν β 0 ≤ P := by
      rw [hf0_eq', hf0_eq]
      have h1 : -(4 * β) ≤ P - β * a := (abs_le.mp F.hPβ).1
      have h2 : β * ν ≤ β := mul_le_of_le_one_right F.hβ.le hν.2
      nlinarith only [h1, h2, ha50, F.hβ]
    rw [hfx_eq, hf0_eq'] at *
    exact ⟨hfp, hfle, hf0_le_P⟩

/-- **(H2) for the canonical constructed profile family, with a degree that does not depend on the cuts** (for any `C : CutsData`,
uniformly in `ν ∈ [1/2, 1]`). -/
theorem canon_profile_H2_deg (C : CutsData) :
    ∃ (c : ℝ) (hc : 0 < c) (β₂ : ℝ), ∀ β ≥ β₂, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      let a := refA ν β
      let P := refP ν β
      let Z := C.K * Real.log P
      let f := profF ν β
      let E := profEvalE ν β
      let qβ := fun x => E x / (ν * P ^ 2)
      ∀ x ≥ 0, |etaCoord P x| ≤ Z →
        |qβ x - Real.exp (-(innerTheta (etaCoord P x))) / 2| +
          |f x - innerTheta (etaCoord P x)| ≤
          (PosPoly.oneAddPow c hc 6).eval a * P⁻¹ * (1 + |etaCoord P x|) ^ (PosPoly.oneAddPow c hc 6).deg := by
  have hK1 : 10 ≤ C.K + 1 := by linarith only [cutsData_K_ge_thousand C]
  obtain ⟨C₂, hC₂, βH, hH⟩ := profile_hyp_H canonColdFamily hK1
  obtain ⟨βB, _, hB⟩ := canon_scale_bridge (Kc := C.K) (by linarith only [cutsData_K_ge_thousand C])
  refine ⟨8 * C₂ + 3 * 10 ^ 31, by positivity, max βH βB, fun β hβ ν hν => ?_⟩
  set N2 : PosPoly := PosPoly.oneAddPow (8 * C₂ + 3 * 10 ^ 31) (by positivity) 6
  have hβH : βH ≤ β := le_trans (le_max_left _ _) hβ
  have hβB : βB ≤ β := le_trans (le_max_right _ _) hβ
  obtain ⟨hy, hy0, F, ξm, hξm, hmax, hPs0, hPs_half, hPs_two, hPs_err, hPs_tiny,
    ha50, hP8, _, _, _, _, _, _, hstrip, _, _, _, _⟩ := hB β hβB ν hν
  obtain ⟨ξ₁, hξ₁, hmax₁, _, hH2, _, _⟩ := hH β hβH ν hν _ hy hy0
  have hPeq := asmP_congr hξm hξ₁ hmax hmax₁
  rw [← hPeq] at hH2
  set a := refA ν β
  set P := refP ν β
  set Ps := asmP canonK canonK' β ν (mZero canonK canonK' β ν) ξm
  have hP0 : 0 < P := by linarith only [hP8]
  have hν0 : 0 < ν := by linarith only [hν.1]
  have hN2_eval : N2.eval a = (8 * C₂ + 3 * 10 ^ 31) * (1 + a) ^ 6 :=
    PosPoly.eval_oneAddPow _ _ 6 a
  have hN2_deg : N2.deg = 6 := deg_oneAddPow _ _ 6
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
    unfold momQ profEvalE profW
    rw [hxs, abs_of_nonneg hx0]
  have hmomF_eq : momF canonK canonK' β ν (mZero canonK canonK' β ν) Ps ηs = profF ν β x := by
    unfold momF profF
    rw [hxs, abs_of_nonneg hx0]
  rw [hmomQ_eq, hmomF_eq] at hH2_x
  have h1ηs : 1 + |ηs| ≤ 2 * (1 + |η|) := by
    have ht : |ηs| ≤ |η| + |ηs - η| := by
      have := abs_add_le η (ηs - η); simpa [add_sub_cancel] using this
    linarith only [ht, hdiff_le1, abs_nonneg η]
  have hH2_P : |profEvalE ν β x / (ν * Ps ^ 2) - innerQ ηs| + |profF ν β x - innerTheta ηs| ≤
      4 * C₂ * a ^ 6 / P * (1 + |η|) := by
    refine hH2_x.trans ?_
    have hinv : C₂ * a ^ 6 / Ps ≤ 2 * C₂ * a ^ 6 / P := by
      rw [div_le_div_iff₀ hPs0 hP0]
      have ha6 : 0 ≤ C₂ * a ^ 6 := by positivity
      nlinarith only [hPs_half, ha6]
    have hm := mul_le_mul hinv h1ηs (by positivity) (by positivity)
    have he : 2 * C₂ * a ^ 6 / P * (2 * (1 + |η|)) = 4 * C₂ * a ^ 6 / P * (1 + |η|) := by ring
    linarith only [hm, he]
  have hsum_le3 : |Ps / P + 1| ≤ 3 := by
    have hle2 : Ps / P ≤ 2 := (div_le_iff₀ hP0).mpr hPs_two
    have hge0 : 0 ≤ Ps / P := div_nonneg hPs0.le hP0.le
    rw [abs_of_nonneg (by linarith only [hge0])]; linarith only [hle2]
  have hPs_sq_diff : |(Ps / P) ^ 2 - 1| ≤ 6 * 10 ^ 30 * a ^ 3 / P := by
    have hfac : (Ps / P) ^ 2 - 1 = (Ps / P - 1) * (Ps / P + 1) := by ring
    rw [hfac, abs_mul]
    have hm := mul_le_mul hPs_err hsum_le3 (abs_nonneg _) (by positivity)
    have he : 2 * 10 ^ 30 * a ^ 3 / P * 3 = 6 * 10 ^ 30 * a ^ 3 / P := by ring
    linarith only [hm, he]
  have hPs_sq_le1 : |(Ps / P) ^ 2 - 1| ≤ 1 := by
    have hfac : (Ps / P) ^ 2 - 1 = (Ps / P - 1) * (Ps / P + 1) := by ring
    rw [hfac, abs_mul]
    have htiny : |Ps / P - 1| ≤ 1 / 3 := by
      refine hPs_tiny.trans ?_
      rw [div_le_div_iff₀ (by linarith only [cutsData_K_ge_thousand C]) (by norm_num)]
      linarith only [cutsData_K_ge_thousand C]
    have hm := mul_le_mul htiny hsum_le3 (abs_nonneg _) (by norm_num)
    linarith only [hm]
  have hiQ_le1 : |innerQ ηs| ≤ 1 := by
    unfold innerQ
    rw [abs_of_pos (by positivity)]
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
    · rw [abs_mul]
      have hm := mul_le_mul hPs_sq_diff hiQ_le1 (abs_nonneg _) (by positivity)
      linarith only [hm]
    · rw [abs_mul]
      have hm := mul_le_mul_of_nonneg_right hPs_sq_le1
        (abs_nonneg (profEvalE ν β x / (ν * Ps ^ 2) - innerQ ηs))
      linarith only [hm]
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
    have e1 : profEvalE ν β x / (ν * P ^ 2) - profEvalE ν β x / (ν * Ps ^ 2) +
        (profEvalE ν β x / (ν * Ps ^ 2) - innerQ ηs) = profEvalE ν β x / (ν * P ^ 2) - innerQ ηs := by ring
    have e2 : profEvalE ν β x / (ν * P ^ 2) - innerQ ηs + (innerQ ηs - innerQ η) =
        profEvalE ν β x / (ν * P ^ 2) - innerQ η := by ring
    rw [e1] at h1; rw [e2] at h2; linarith only [h1, h2]
  have htri_f : |profF ν β x - innerTheta η| ≤
      |profF ν β x - innerTheta ηs| + |innerTheta ηs - innerTheta η| := by
    have h := abs_add_le (profF ν β x - innerTheta ηs) (innerTheta ηs - innerTheta η)
    simpa [sub_add_sub_cancel] using h
  have htot : |profEvalE ν β x / (ν * P ^ 2) - innerQ η| + |profF ν β x - innerTheta η| ≤
      (8 * C₂ * a ^ 6 + 18 * 10 ^ 30 * a ^ 3) / P * (1 + |η|) := by
    have h1 : 6 * 10 ^ 30 * a ^ 3 / P ≤ 6 * 10 ^ 30 * a ^ 3 * (1 + |η|) / P := by
      rw [div_le_div_iff_of_pos_right hP0]
      have ha3 : 0 ≤ 6 * 10 ^ 30 * a ^ 3 := by positivity
      nlinarith only [ha3, abs_nonneg η]
    have hsum : 2 * (|profEvalE ν β x / (ν * Ps ^ 2) - innerQ ηs| + |profF ν β x - innerTheta ηs|) ≤
        8 * C₂ * a ^ 6 / P * (1 + |η|) := by
      have he : 2 * (4 * C₂ * a ^ 6 / P * (1 + |η|)) = 8 * C₂ * a ^ 6 / P * (1 + |η|) := by ring
      linarith only [hH2_P, he]
    have hf_nn : 0 ≤ |profF ν β x - innerTheta ηs| := abs_nonneg _
    have hlin : 8 * C₂ * a ^ 6 / P * (1 + |η|) + 18 * 10 ^ 30 * a ^ 3 * (1 + |η|) / P =
        (8 * C₂ * a ^ 6 + 18 * 10 ^ 30 * a ^ 3) / P * (1 + |η|) := by ring
    have h18 : 6 * 10 ^ 30 * a ^ 3 * (1 + |η|) / P + 6 * 10 ^ 30 * a ^ 3 * (1 + |η|) / P +
        6 * 10 ^ 30 * a ^ 3 * (1 + |η|) / P = 18 * 10 ^ 30 * a ^ 3 * (1 + |η|) / P := by ring
    linarith only [htri_q, htri_f, hq_diff, hQ_lip, hT_lip, h1, hsum, hf_nn, hlin, h18]
  change |profEvalE ν β x / (ν * P ^ 2) - innerQ η| + |profF ν β x - innerTheta η| ≤
    N2.eval a * P⁻¹ * (1 + |η|) ^ N2.deg
  refine htot.trans ?_
  rw [hN2_eval, hN2_deg, div_eq_mul_inv]
  have ha36 : a ^ 3 ≤ (1 + a) ^ 6 := by
    have h1 : a ^ 3 ≤ (1 + a) ^ 3 := pow_le_pow_left₀ (by linarith only [ha50]) (by linarith) 3
    have h2 : (1 + a) ^ 3 ≤ (1 + a) ^ 6 := pow_le_pow_right₀ (by linarith only [ha50]) (by norm_num)
    exact h1.trans h2
  have ha66 : a ^ 6 ≤ (1 + a) ^ 6 := pow_le_pow_left₀ (by linarith only [ha50]) (by linarith) 6
  have hcoef : 8 * C₂ * a ^ 6 + 18 * 10 ^ 30 * a ^ 3 ≤ (8 * C₂ + 3 * 10 ^ 31) * (1 + a) ^ 6 := by
    have h1 : 8 * C₂ * a ^ 6 ≤ 8 * C₂ * (1 + a) ^ 6 :=
      mul_le_mul_of_nonneg_left ha66 (by positivity)
    have h2 : 18 * 10 ^ 30 * a ^ 3 ≤ 3 * 10 ^ 31 * (1 + a) ^ 6 := by
      have hm := mul_le_mul_of_nonneg_left ha36 (by norm_num : (0 : ℝ) ≤ 18 * 10 ^ 30)
      have ha60 : 0 ≤ (1 + a) ^ 6 := by positivity
      linarith only [hm, ha60]
    linarith only [h1, h2]
  have hη16 : 1 + |η| ≤ (1 + |η|) ^ 6 := by
    have h1 : 1 ≤ 1 + |η| := by linarith only [abs_nonneg η]
    calc 1 + |η| = (1 + |η|) ^ 1 := (pow_one _).symm
      _ ≤ (1 + |η|) ^ 6 := pow_le_pow_right₀ h1 (by norm_num)
  exact mul_le_mul (mul_le_mul_of_nonneg_right hcoef (inv_nonneg.mpr hP0.le)) hη16
    (by positivity) (by positivity)

/-- **(H5) for the canonical constructed profile family, with a degree that does not depend on the cuts** (for any `C : CutsData`,
uniformly in `ν ∈ [1/2, 1]`). -/
theorem canon_profile_H5_deg (C : CutsData) :
    ∃ (c : ℝ) (hc : 0 < c) (β₅ : ℝ), ∀ β ≥ β₅, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      let a := refA ν β
      let P := refP ν β
      let Z := C.K * Real.log P
      ∀ x ≥ 0, |etaCoord P x| ≤ Z →
        |refFaU ν β x / P - (-(deriv innerTheta (etaCoord P x)))| +
          |refFaV ν β x / P - deriv innerTheta (etaCoord P x)| ≤ (PosPoly.oneAddPow c hc 7).eval a / P := by
  have hCK0 : 0 < C.K := by linarith only [cutsData_K_ge_thousand C]
  have hK1 : 0 < C.K + 1 := by linarith only [hCK0]
  obtain ⟨C₅, hC₅, βH5, hH5⟩ := profile_H5_aux hK1
  obtain ⟨βB, _, hB⟩ := canon_scale_bridge (Kc := C.K) (by linarith only [cutsData_K_ge_thousand C])
  -- Choose `A₃` so that `4 * ((C.K + 1) * (a + 2) + 3) * (1 + C₅ * a^6) ≤ exp (a / 2)` for `a ≥ A₃`
  have hev : ∀ᶠ a : ℝ in atTop,
      4 * ((C.K + 1) * (a + 2) + 3) * (1 + C₅ * a ^ 6) ≤ Real.exp (a / 2) := by
    set D : ℝ := 4 * (4 * (C.K + 1) + 3) * (1 + C₅)
    have hD0 : 0 < D := by positivity
    have hlim := tendsto_pow_mul_exp_neg_atTop_nhds_zero 7
    have hlim2 : Tendsto (fun a : ℝ => (a / 2) ^ 7 * Real.exp (-(a / 2))) atTop (𝓝 0) :=
      hlim.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    have hpos : (0 : ℝ) < 1 / (128 * D) := by positivity
    filter_upwards [hlim2.eventually (Iio_mem_nhds hpos), eventually_ge_atTop (1 : ℝ)] with a ha ha1
    have hmul : 128 * D * ((a / 2) ^ 7 * Real.exp (-(a / 2))) ≤ 1 := by
      have hlt := mul_le_mul_of_nonneg_left ha.le (by positivity : (0 : ℝ) ≤ 128 * D)
      have e : 128 * D * (1 / (128 * D)) = 1 := by field_simp [hD0.ne']
      linarith only [hlt, e]
    have hlhs : D * a ^ 7 * Real.exp (-(a / 2)) =
        128 * D * ((a / 2) ^ 7 * Real.exp (-(a / 2))) := by ring
    rw [← hlhs, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at hmul
    refine le_trans ?_ hmul
    have h1 : (C.K + 1) * (a + 2) + 3 ≤ (4 * (C.K + 1) + 3) * a := by
      nlinarith only [ha1, hCK0]
    have h2 : 1 + C₅ * a ^ 6 ≤ (1 + C₅) * a ^ 6 := by
      have : 1 ≤ a ^ 6 := one_le_pow₀ ha1
      nlinarith only [this, hC₅]
    have hm := mul_le_mul h1 h2 (by positivity) (by positivity)
    have hr : 4 * (((4 * (C.K + 1) + 3) * a) * ((1 + C₅) * a ^ 6)) = D * a ^ 7 := by
      simp only [D]; ring
    linarith only [hm, hr]
  obtain ⟨A₃, hA₃⟩ := eventually_atTop.mp hev
  set K_coef : ℝ := 4 * (3 * (C.K + 1) + 3) * (1 + C₅) + 12 * 10 ^ 30 * (1 + 3 * C.K) + 8 * 10 ^ 30
  refine ⟨K_coef, by positivity, max βH5 (max βB (Real.exp A₃)), fun β hβ ν hν => ?_⟩
  set N5 : PosPoly := PosPoly.oneAddPow K_coef (by positivity) 7
  have hβH5 : βH5 ≤ β := le_trans (le_max_left _ _) hβ
  have hβB : βB ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
  have hβe : Real.exp A₃ ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ
  obtain ⟨hy, hy0, _, ξm, hξm, hmax, hPs0, hPs_half, _, hPs_err, _,
    ha50, hP8, _, hlogβ_le_a, _, hlogP_le, _, _, hstrip, _, _, _, _⟩ := hB β hβB ν hν
  obtain ⟨ξ₁, hξ₁, hmax₁, h5⟩ := hH5 β hβH5 ν hν _ hy hy0
  have hPeq := asmP_congr hξm hξ₁ hmax hmax₁
  rw [← hPeq] at h5
  set a := refA ν β
  set P := refP ν β
  set Ps := asmP canonK canonK' β ν (mZero canonK canonK' β ν) ξm
  have hP0 : 0 < P := by linarith only [hP8]
  have ha1 : 1 ≤ a := by linarith only [ha50]
  have hexp_le_P : Real.exp (a / 2) ≤ P := by
    have h1 : Real.sqrt a * Real.exp (a / 2) ≤ P := (Pstar_bounds ha1).1
    have hsq : 1 ≤ Real.sqrt a := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ha1
    exact (le_mul_of_one_le_left (Real.exp_pos _).le hsq).trans h1
  have ha_ge_A3 : A₃ ≤ a := by
    have h1 : A₃ ≤ Real.log β :=
      (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) hβe)).mpr hβe
    exact h1.trans hlogβ_le_a
  have herr_le1 : 2 * ((C.K + 1) * (a + 2) + 2 + 1) * (1 + C₅ * a ^ 6) / Ps ≤ 1 := by
    rw [div_le_one hPs0]
    have h1 : 4 * ((C.K + 1) * (a + 2) + 3) * (1 + C₅ * a ^ 6) ≤ P :=
      (hA₃ a ha_ge_A3).trans hexp_le_P
    linarith only [h1, hPs_half]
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
  have hFaU_le2 : |refFaU ν β x / Ps| ≤ 2 := by
    have ht : |refFaU ν β x / Ps| ≤ |refFaU ν β x / Ps - thw ηs| + |thw ηs| := by
      have := abs_add_le (refFaU ν β x / Ps - thw ηs) (thw ηs)
      simpa [sub_add_cancel] using this
    have hth : |thw ηs| ≤ 1 := by rw [abs_of_pos (thw_pos ηs)]; exact thw_le_one ηs
    linarith only [ht, hth, h5x, herr_le1, abs_nonneg (refFaV ν β x / Ps + thw ηs)]
  have hFaV_le2 : |refFaV ν β x / Ps| ≤ 2 := by
    have ht : |refFaV ν β x / Ps| ≤ |refFaV ν β x / Ps + thw ηs| + |thw ηs| := by
      have := abs_add_le (refFaV ν β x / Ps + thw ηs) (-thw ηs)
      simpa [add_neg_cancel_right, abs_neg] using this
    have hth : |thw ηs| ≤ 1 := by rw [abs_of_pos (thw_pos ηs)]; exact thw_le_one ηs
    linarith only [ht, hth, h5x, herr_le1, abs_nonneg (refFaU ν β x / Ps - thw ηs)]
  have hU_shift : |refFaU ν β x / P - refFaU ν β x / Ps| ≤ 4 * 10 ^ 30 * a ^ 3 / P := by
    have heq : refFaU ν β x / P - refFaU ν β x / Ps = (Ps / P - 1) * (refFaU ν β x / Ps) := by
      field_simp [hP0.ne', hPs0.ne']
    rw [heq, abs_mul]
    have hm := mul_le_mul hPs_err hFaU_le2 (abs_nonneg _) (by positivity)
    have he : 2 * 10 ^ 30 * a ^ 3 / P * 2 = 4 * 10 ^ 30 * a ^ 3 / P := by ring
    linarith only [hm, he]
  have hV_shift : |refFaV ν β x / P - refFaV ν β x / Ps| ≤ 4 * 10 ^ 30 * a ^ 3 / P := by
    have heq : refFaV ν β x / P - refFaV ν β x / Ps = (Ps / P - 1) * (refFaV ν β x / Ps) := by
      field_simp [hP0.ne', hPs0.ne']
    rw [heq, abs_mul]
    have hm := mul_le_mul hPs_err hFaV_le2 (abs_nonneg _) (by positivity)
    have he : 2 * 10 ^ 30 * a ^ 3 / P * 2 = 4 * 10 ^ 30 * a ^ 3 / P := by ring
    linarith only [hm, he]
  have hth_diff : |thw ηs - thw η| ≤ 6 * 10 ^ 30 * a ^ 3 * (1 + |η|) / P :=
    (thw_lip ηs η).trans hdiff_bd
  have htriU : |refFaU ν β x / P - thw η| ≤
      |refFaU ν β x / P - refFaU ν β x / Ps| + |refFaU ν β x / Ps - thw ηs| + |thw ηs - thw η| := by
    have h1 := abs_add_le (refFaU ν β x / P - refFaU ν β x / Ps) (refFaU ν β x / Ps - thw ηs)
    have h2 := abs_add_le (refFaU ν β x / P - thw ηs) (thw ηs - thw η)
    have e1 : refFaU ν β x / P - refFaU ν β x / Ps + (refFaU ν β x / Ps - thw ηs) =
        refFaU ν β x / P - thw ηs := by ring
    have e2 : refFaU ν β x / P - thw ηs + (thw ηs - thw η) = refFaU ν β x / P - thw η := by ring
    rw [e1] at h1; rw [e2] at h2; linarith only [h1, h2]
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
    have h1 : C.K * Real.log P ≤ C.K * (a + 2) :=
      mul_le_mul_of_nonneg_left hlogP_le hCK0.le
    nlinarith only [hη, h1, ha50, hCK0]
  have hsum_bd : |refFaU ν β x / P - thw η| + |refFaV ν β x / P + thw η| ≤
      (4 * ((C.K + 1) * (a + 2) + 3) * (1 + C₅ * a ^ 6) +
        12 * 10 ^ 30 * a ^ 3 * ((1 + 3 * C.K) * (1 + a)) + 8 * 10 ^ 30 * a ^ 3) / P := by
    have hth2 : 2 * |thw ηs - thw η| ≤ 12 * 10 ^ 30 * a ^ 3 * ((1 + 3 * C.K) * (1 + a)) / P := by
      have hm := mul_le_mul_of_nonneg_left h1η (by positivity : 0 ≤ 12 * 10 ^ 30 * a ^ 3)
      have hd := div_le_div_of_nonneg_right hm hP0.le
      have he : 2 * (6 * 10 ^ 30 * a ^ 3 * (1 + |η|) / P) = 12 * 10 ^ 30 * a ^ 3 * (1 + |η|) / P := by ring
      linarith only [hth_diff, hd, he]
    have hadd : (4 * ((C.K + 1) * (a + 2) + 3) * (1 + C₅ * a ^ 6) +
        12 * 10 ^ 30 * a ^ 3 * ((1 + 3 * C.K) * (1 + a)) + 8 * 10 ^ 30 * a ^ 3) / P =
        4 * ((C.K + 1) * (a + 2) + 3) * (1 + C₅ * a ^ 6) / P +
        12 * 10 ^ 30 * a ^ 3 * ((1 + 3 * C.K) * (1 + a)) / P +
        8 * 10 ^ 30 * a ^ 3 / P := by ring
    have h8 : 4 * 10 ^ 30 * a ^ 3 / P + 4 * 10 ^ 30 * a ^ 3 / P = 8 * 10 ^ 30 * a ^ 3 / P := by ring
    linarith only [htriU, htriV, hU_shift, hV_shift, h5x, h5_P, hth2, hadd, h8]
  refine hsum_bd.trans (div_le_div_of_nonneg_right ?_ hP0.le)
  rw [PosPoly.eval_oneAddPow]
  have hA : 4 * ((C.K + 1) * (a + 2) + 3) * (1 + C₅ * a ^ 6) ≤
      4 * (3 * (C.K + 1) + 3) * (1 + C₅) * (1 + a) ^ 7 := by
    have h1 : (C.K + 1) * (a + 2) + 3 ≤ (3 * (C.K + 1) + 3) * (1 + a) := by
      nlinarith only [ha50, hCK0]
    have h2 : 1 + C₅ * a ^ 6 ≤ (1 + C₅) * (1 + a) ^ 6 := by
      have ha6 : a ^ 6 ≤ (1 + a) ^ 6 := pow_le_pow_left₀ (by linarith only [ha50]) (by linarith) 6
      have h16 : (1 : ℝ) ≤ (1 + a) ^ 6 := one_le_pow₀ (by linarith only [ha50])
      nlinarith only [ha6, h16, hC₅]
    have hm := mul_le_mul h1 h2 (by positivity) (by positivity)
    have hr : 4 * (((3 * (C.K + 1) + 3) * (1 + a)) * ((1 + C₅) * (1 + a) ^ 6)) =
        4 * (3 * (C.K + 1) + 3) * (1 + C₅) * (1 + a) ^ 7 := by ring
    linarith only [hm, hr]
  have hB' : 12 * 10 ^ 30 * a ^ 3 * ((1 + 3 * C.K) * (1 + a)) ≤
      12 * 10 ^ 30 * (1 + 3 * C.K) * (1 + a) ^ 7 := by
    have h1 : a ^ 3 * (1 + a) ≤ (1 + a) ^ 7 := by
      have h2 : a ^ 3 ≤ (1 + a) ^ 3 := pow_le_pow_left₀ (by linarith only [ha50]) (by linarith) 3
      have h3 : (1 + a) ^ 4 ≤ (1 + a) ^ 7 := pow_le_pow_right₀ (by linarith only [ha50]) (by norm_num)
      have h4 : a ^ 3 * (1 + a) ≤ (1 + a) ^ 3 * (1 + a) :=
        mul_le_mul_of_nonneg_right h2 (by linarith only [ha50])
      have e : (1 + a) ^ 3 * (1 + a) = (1 + a) ^ 4 := by ring
      linarith only [h4, e, h3]
    have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 12 * 10 ^ 30 * (1 + 3 * C.K))
    linarith only [hm]
  have hC' : 8 * 10 ^ 30 * a ^ 3 ≤ 8 * 10 ^ 30 * (1 + a) ^ 7 := by
    have h1 : a ^ 3 ≤ (1 + a) ^ 3 := pow_le_pow_left₀ (by linarith only [ha50]) (by linarith) 3
    have h2 : (1 + a) ^ 3 ≤ (1 + a) ^ 7 := pow_le_pow_right₀ (by linarith only [ha50]) (by norm_num)
    have hm := mul_le_mul_of_nonneg_left (h1.trans h2) (by norm_num : (0 : ℝ) ≤ 8 * 10 ^ 30)
    linarith only [hm]
  simp only [K_coef]
  linarith only [hA, hB', hC']

/-- **(H6) for the canonical constructed profile family, with a degree that does not depend on the cuts** (for any `C : CutsData`,
uniformly in `ν ∈ [1/2, 1]`). -/
theorem canon_profile_H6_deg (C : CutsData) :
    ∃ (c : ℝ) (hc : 0 < c) (β₆ : ℝ), ∀ β ≥ β₆, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      let a := refA ν β
      let P := refP ν β
      let Z := C.K * Real.log P
      let xc := cutPoint (-C.K) P
      let E := profEvalE ν β
      (∀ x ≥ 0, |etaCoord P x| ≤ Z → |refSdotV ν β x| ≤ (PosPoly.oneAddPow c hc 1).eval a) ∧
      (∀ x ≥ 2, |refSdotV ν β x| ≤ 40000) ∧
      (∀ x ∈ Icc 0 xc, |refDot (fun β' => profEvalE ν β' x) β| ≤ 40000 * P * E x) := by
  have hCK0 : 0 < C.K := by linarith only [cutsData_K_ge_thousand C]
  obtain ⟨βH6, hH6⟩ := profile_H6 canonColdFamily
  obtain ⟨βB, _, hB⟩ := canon_scale_bridge (Kc := C.K) (by linarith only [cutsData_K_ge_thousand C])
  refine ⟨10400 * (1 + 2 * C.K), by positivity, max βH6 βB, fun β hβ ν hν => ?_⟩
  set N6 : PosPoly := PosPoly.oneAddPow (10400 * (1 + 2 * C.K)) (by positivity) 1
  have hβH6 : βH6 ≤ β := le_trans (le_max_left _ _) hβ
  have hβB : βB ≤ β := le_trans (le_max_right _ _) hβ
  obtain ⟨_, _, F, _, _, _, _, _, _, _, _, ha50, _, _, _, _, hlogP_le, _, _, _, _, _, hxc1, _⟩ :=
    hB β hβB ν hν
  set a := refA ν β
  set P := refP ν β
  have hν0 : 0 < ν := by linarith only [hν.1]
  have hN6_eval : N6.eval a = 10400 * (1 + 2 * C.K) * (1 + a) ^ 1 :=
    PosPoly.eval_oneAddPow _ _ 1 a
  refine ⟨?_, ?_, ?_⟩
  · intro x hx0 hη
    obtain ⟨wd, _, rd, hwd, _, _, hstrip6, _, _, _⟩ := hH6 β hβH6 ν hν x hx0
    have hfun : (fun β' => profW ν β' x) = fun β' => asmW canonK canonK' β' ν (mZero canonK canonK' β' ν) x := by
      funext β'; unfold profW; rw [abs_of_nonneg hx0]
    have hsdot : refSdotV ν β x = β * wd := by
      unfold refSdotV refDot; rw [hfun, hwd.deriv]
    rw [hsdot]
    have hY : |innerC0 + P * (x - 1)| ≤ C.K * (a + 2) :=
      hη.trans (mul_le_mul_of_nonneg_left hlogP_le hCK0.le)
    have hb := hstrip6 (C.K * (a + 2)) hY
    set r := 1 / ν * Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) *
        asmF canonK canonK' β ν (mZero canonK canonK' β ν) x
    have hr0 : 0 < r := by
      have hf := F.fpos x hx0
      positivity
    have hle_r : |β * wd| * r ≤ 10400 * (1 + C.K * (a + 2)) * r := by
      linarith only [hb, abs_nonneg (β * rd)]
    have hle : |β * wd| ≤ 10400 * (1 + C.K * (a + 2)) := le_of_mul_le_mul_right hle_r hr0
    refine hle.trans ?_
    rw [hN6_eval, pow_one]
    nlinarith only [ha50, hCK0]
  · intro x hx2
    have hx0 : 0 ≤ x := by linarith only [hx2]
    obtain ⟨wd, _, _, hwd, _, _, _, hhot6, _, _⟩ := hH6 β hβH6 ν hν x hx0
    have hfun : (fun β' => profW ν β' x) = fun β' => asmW canonK canonK' β' ν (mZero canonK canonK' β' ν) x := by
      funext β'; unfold profW; rw [abs_of_nonneg hx0]
    have hsdot : refSdotV ν β x = β * wd := by
      unfold refSdotV refDot; rw [hfun, hwd.deriv]
    rw [hsdot]
    exact (hhot6 (by linarith only [hx2])).1.trans (by norm_num)
  · intro x hx
    obtain ⟨wd, _, _, hwd, _, _, _, _, hcold6, _⟩ := hH6 β hβH6 ν hν x hx.1
    have hfun : (fun β' => profEvalE ν β' x) =
        fun β' => Real.exp (asmW canonK canonK' β' ν (mZero canonK canonK' β' ν) x) := by
      funext β'; unfold profEvalE profW; rw [abs_of_nonneg hx.1]
    have hEd : HasDerivAt (fun β' => profEvalE ν β' x)
        (Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) * wd) β := by
      rw [hfun]; exact hwd.exp
    have hdot : refDot (fun β' => profEvalE ν β' x) β =
        β * (Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) * wd) := by
      unfold refDot; rw [hEd.deriv]
    rw [hdot]
    have hE_eq : profEvalE ν β x = Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) := by
      unfold profEvalE profW; rw [abs_of_nonneg hx.1]
    rw [hE_eq]
    have hb : |β * (Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) * wd)| ≤
        650 * P * Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) :=
      (hcold6 (hx.2.trans hxc1)).1
    refine hb.trans ?_
    have hP0 : 0 < P := F.Pb_pos
    have he0 := Real.exp_pos (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x)
    nlinarith only [hP0, he0]

/-- **(H8) for the canonical constructed profile family, with a degree that does not depend on the cuts** (for any `C : CutsData`,
uniformly in `ν ∈ [1/2, 1]`). -/
theorem canon_profile_H8_deg (C : CutsData) :
    ∃ (c : ℝ) (hc : 0 < c) (β₈ : ℝ), ∀ β ≥ β₈, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      let a := refA ν β
      let P := refP ν β
      let μ := refMu ν β
      let L := ν⁻¹
      let xc := cutPoint (-C.K) P
      let f := profF ν β
      (∀ x ∈ Icc 0 xc,
          gwNu a ν x * (|f x - refSdotU ν β x| + |dilOp f x| + |dilOp (refSdotU ν β) x|) ≤
            (PosPoly.oneAddPow c hc 1).eval a * μ * P) ∧
      (∀ x ≥ 0, (L * f x / β) ≤ 40000 * (1 + x) ^ (1 / 4 : ℝ)) := by
  have hK1 : 10 ≤ C.K - 1 := by linarith only [cutsData_K_ge_thousand C]
  obtain ⟨Cfdot, hCfdot, βfdot, hfdot⟩ := profile_H8_fdot canonColdFamily hK1
  obtain ⟨βflux, hflux⟩ := profile_H8_flux canonColdFamily hK1
  obtain ⟨CDf, hCDf, βDf, hDf⟩ := profile_H8_Dfdot canonColdFamily hK1
  obtain ⟨βx, _, hfx⟩ := fuel_dot_xderiv canonColdFamily
  obtain ⟨βenv, _, henv⟩ := core_envelope_family canonColdFamily
  obtain ⟨βB, _, hB⟩ := canon_scale_bridge (Kc := C.K) (by linarith only [cutsData_K_ge_thousand C])
  refine ⟨4 * Cfdot + 2 * CDf + 4, by positivity, max (max (max βfdot βflux) (max βDf βx)) (max βenv βB), fun β hβ ν hν => ?_⟩
  set N8 : PosPoly := PosPoly.oneAddPow (4 * Cfdot + 2 * CDf + 4) (by positivity) 1
  have hm1 := le_max_left (max (max βfdot βflux) (max βDf βx)) (max βenv βB)
  have hm2 := le_max_right (max (max βfdot βflux) (max βDf βx)) (max βenv βB)
  have hβfdot : βfdot ≤ β := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm1) hβ
  have hβflux : βflux ≤ β := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm1) hβ
  have hβDf : βDf ≤ β := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm1) hβ
  have hβx : βx ≤ β := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm1) hβ
  have hβenv : βenv ≤ β := le_trans (le_trans (le_max_left _ _) hm2) hβ
  have hβB : βB ≤ β := le_trans (le_trans (le_max_right _ _) hm2) hβ
  obtain ⟨hy, hy0, F, ξm, hξm, hmax, hPs0, _, hPs_two, _, _,
    ha50, hP8, _, _, _, _, _, _, _, hxc_le, _, _, _⟩ := hB β hβB ν hν
  obtain ⟨ξ₁, hξ₁, hmax₁, hfdot_x⟩ := hfdot β hβfdot ν hν
  obtain ⟨ξ₂, hξ₂, hmax₂, hflux_x⟩ := hflux β hβflux ν hν _ hy hy0
  obtain ⟨ξ₃, hξ₃, hmax₃, _, hDf_x⟩ := hDf β hβDf ν hν
  obtain ⟨_, henv_x⟩ := henv β hβenv ν hν
  have hPeq1 := asmP_congr hξm hξ₁ hmax hmax₁
  have hPeq2 := asmP_congr hξm hξ₂ hmax hmax₂
  have hPeq3 := asmP_congr hξm hξ₃ hmax hmax₃
  rw [← hPeq1] at hfdot_x
  rw [← hPeq2] at hflux_x
  rw [← hPeq3] at hDf_x
  set a := refA ν β
  set P := refP ν β
  set μ := refMu ν β
  set Ps := asmP canonK canonK' β ν (mZero canonK canonK' β ν) ξm
  have hP0 : 0 < P := by linarith only [hP8]
  have hμ0 : 0 < μ := F.hμ.1
  have hN8_eval : N8.eval a = (4 * Cfdot + 2 * CDf + 4) * (1 + a) ^ 1 :=
    PosPoly.eval_oneAddPow _ _ 1 a
  constructor
  · intro x hx
    have hx_s : x ∈ Icc 0 (1 + (-((C.K - 1) * Real.log Ps) - innerC0) / Ps) := by
      refine ⟨hx.1, hx.2.trans ?_⟩
      have he : cutPoint (-(C.K - 1)) Ps = 1 + (-((C.K - 1) * Real.log Ps) - innerC0) / Ps := by
        unfold cutPoint; ring
      rw [← he]; exact hxc_le
    have hgw_eq : gwNu a ν x = Real.exp (-(a * x ^ 2) / (2 * ν)) := by
      unfold gwNu; congr 1; ring
    rw [hgw_eq]
    -- Term 1: `|f x - refSdotU ν β x|`
    obtain ⟨fd, hfd, hbd1⟩ := hfdot_x x hx_s
    have hfx_eq : profF ν β x = asmF canonK canonK' β ν (mZero canonK canonK' β ν) x := by
      unfold profF; rw [abs_of_nonneg hx.1]
    have hsdot_eq : refSdotU ν β x = β * fd := by
      unfold refSdotU refDot
      have hfun : (fun β' => profF ν β' x) =
          fun β' => asmF canonK canonK' β' ν (mZero canonK canonK' β' ν) x := by
        funext β'; unfold profF; rw [abs_of_nonneg hx.1]
      rw [hfun, hfd.deriv]
    have hT1 : Real.exp (-(a * x ^ 2) / (2 * ν)) * |profF ν β x - refSdotU ν β x| ≤
        4 * Cfdot * a * μ * P := by
      rw [hfx_eq, hsdot_eq]
      have hbd1' : Real.exp (-(a * x ^ 2) / (2 * ν)) *
          |asmF canonK canonK' β ν (mZero canonK canonK' β ν) x - β * fd| ≤
          2 * Cfdot * a * μ * Ps := hbd1
      refine hbd1'.trans ?_
      have hm := mul_le_mul_of_nonneg_left hPs_two (by positivity : 0 ≤ 2 * Cfdot * a * μ)
      have he : 2 * Cfdot * a * μ * (2 * P) = 4 * Cfdot * a * μ * P := by ring
      linarith only [hm, he]
    -- Term 2: `|dilOp (profF ν β) x|`
    have hT2 : Real.exp (-(a * x ^ 2) / (2 * ν)) * |dilOp (profF ν β) x| ≤ 4 * μ * P := by
      rcases eq_or_lt_of_le hx.1 with rfl | hxpos
      · simp [dilOp]; positivity
      · have hev : profF ν β =ᶠ[𝓝 x] asmF canonK canonK' β ν (mZero canonK canonK' β ν) := by
          filter_upwards [Ioi_mem_nhds hxpos] with t ht
          unfold profF; rw [abs_of_nonneg (le_of_lt ht)]
        have hd : deriv (profF ν β) x = asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x := by
          rw [hev.deriv_eq, (F.ode x hx.1).1.deriv]
        have hdil : |dilOp (profF ν β) x| =
            |x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x| := by
          unfold dilOp; rw [hd, abs_neg]
        rw [hdil]
        have hfl : Real.exp (-(a * x ^ 2) / (2 * ν)) *
            |x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x| ≤ 2 * μ * Ps :=
          (hflux_x x hx_s).2.2
        refine hfl.trans ?_
        have hm := mul_le_mul_of_nonneg_left hPs_two (by positivity : 0 ≤ 2 * μ)
        have he : 2 * μ * (2 * P) = 4 * μ * P := by ring
        linarith only [hm, he]
    -- Term 3: `|dilOp (refSdotU ν β) x|`
    have hT3 : Real.exp (-(a * x ^ 2) / (2 * ν)) * |dilOp (refSdotU ν β) x| ≤
        2 * CDf * a * μ * P := by
      rcases eq_or_lt_of_le hx.1 with rfl | hxpos
      · simp [dilOp]; positivity
      · obtain ⟨fpd, hfpd, _, _, hbd3⟩ := hDf_x x hx_s
        have hev : refSdotU ν β =ᶠ[𝓝 x]
            fun t => β * deriv (fun β' => asmF canonK canonK' β' ν (mZero canonK canonK' β' ν) t) β := by
          filter_upwards [Ioi_mem_nhds hxpos] with t ht
          unfold refSdotU refDot
          have hfun : (fun β' => profF ν β' t) =
              fun β' => asmF canonK canonK' β' ν (mZero canonK canonK' β' ν) t := by
            funext β'; unfold profF; rw [abs_of_nonneg (le_of_lt ht)]
          rw [hfun]
        have hxd := (hfx β hβx ν hν x hxpos).const_mul β
        have hd : deriv (refSdotU ν β) x = β * fpd := by
          rw [hev.deriv_eq, hxd.deriv, hfpd.deriv]
        have hdil : |dilOp (refSdotU ν β) x| = |x * (β * fpd)| := by
          unfold dilOp; rw [hd, abs_neg]
        rw [hdil]
        have hbd3' : Real.exp (-(a * x ^ 2) / (2 * ν)) * |x * (β * fpd)| ≤
            CDf * a * μ * Ps := hbd3
        refine hbd3'.trans ?_
        have hm := mul_le_mul_of_nonneg_left hPs_two (by positivity : 0 ≤ CDf * a * μ)
        have he : CDf * a * μ * (2 * P) = 2 * CDf * a * μ * P := by ring
        linarith only [hm, he]
    rw [mul_add, mul_add]
    refine (add_le_add (add_le_add hT1 hT2) hT3).trans ?_
    rw [hN8_eval, pow_one]
    have hμP : 0 ≤ μ * P := by positivity
    have h1 : (4 * Cfdot * a + 4 + 2 * CDf * a) ≤ (4 * Cfdot + 2 * CDf + 4) * (1 + a) := by
      nlinarith only [ha50, hCfdot, hCDf]
    have hm := mul_le_mul_of_nonneg_right h1 hμP
    linarith only [hm]
  · intro x hx0
    have hfx_eq : profF ν β x = asmF canonK canonK' β ν (mZero canonK canonK' β ν) x := by
      unfold profF; rw [abs_of_nonneg hx0]
    rw [hfx_eq]
    have heq : ν⁻¹ * asmF canonK canonK' β ν (mZero canonK canonK' β ν) x / β =
        asmF canonK canonK' β ν (mZero canonK canonK' β ν) x / (β * ν) := by
      field_simp [(by linarith only [hν.1] : ν ≠ 0), F.hβ.ne']
    rw [heq]
    have h1 := (henv_x x hx0).2
    have hpos : 0 ≤ (1 + x) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by linarith only [hx0]) _
    linarith only [h1, hpos]

/-- **(H9) for the canonical constructed profile family, with a degree that does not depend on the cuts** (for any `C : CutsData`,
uniformly in `ν ∈ [1/2, 1]`). -/
theorem canon_profile_H9_deg (C : CutsData) :
    ∃ (c : ℝ) (hc : 0 < c) (β₉ : ℝ), ∀ β ≥ β₉, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      let a := refA ν β
      let P := refP ν β
      let xc := cutPoint (-C.K) P
      (∀ x ∈ Icc 0 xc, |refFaV ν β x| ≤ (PosPoly.oneAddPow c hc 1).eval a * (1 + x ^ 2 / gw a x)) ∧
      (∀ x ≥ 0, |refFaU ν β x| + |refFaV ν β x| ≤ (PosPoly.oneAddPow c hc 1).eval a * P * (1 + x)) := by
  obtain ⟨βcold, hcold⟩ := cold_Fav canonColdFamily
  obtain ⟨_, _, βFa, hFa⟩ := Fa_family canonColdFamily
  obtain ⟨βB, _, hB⟩ := canon_scale_bridge (Kc := C.K) (by linarith only [cutsData_K_ge_thousand C])
  refine ⟨60, by norm_num, max (max βcold βFa) βB, fun β hβ ν hν => ?_⟩
  set N9 : PosPoly := PosPoly.oneAddPow 60 (by positivity) 1
  have hβcold : βcold ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hβFa : βFa ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hβB : βB ≤ β := le_trans (le_max_right _ _) hβ
  obtain ⟨hy, hy0, _, _, _, _, _, _, _, _, _, ha50, hP8, _, _, _, _, _, _, _, _, _, _, hxc_ell⟩ :=
    hB β hβB ν hν
  obtain ⟨hFa_pt, _, _⟩ := hFa β hβFa ν hν
  set a := refA ν β
  set P := refP ν β
  have hN9_eval : N9.eval a = 60 * (1 + a) ^ 1 := PosPoly.eval_oneAddPow 60 _ 1 a
  have hP0 : 0 < P := by linarith only [hP8]
  constructor
  · intro x hx
    have hx_ell : x ∈ Icc 0 (aEll β (mZero canonK canonK' β ν)) :=
      ⟨hx.1, hx.2.trans (hxc_ell (cutsData_K_ge_thousand C))⟩
    have hbd : |x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x + 2| ≤
        2 * a * x ^ 2 * Real.exp (a * x ^ 2 / 2) + 3 := hcold β hβcold ν hν _ hy hy0 x hx_ell
    have hV : |refFaV ν β x| = |x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x + 2| := by
      unfold refFaV profW'; simp only [hx.1, ↓reduceIte]
      have e : -(x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x) - 2 =
          -(x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x + 2) := by ring
      rw [e, abs_neg]
    rw [hV]
    refine hbd.trans ?_
    have hgw_inv : x ^ 2 / gw a x = x ^ 2 * Real.exp (a * x ^ 2 / 2) := by
      unfold gw
      have e : -(a * x ^ 2) / 2 = -(a * x ^ 2 / 2) := by ring
      rw [e, Real.exp_neg, div_inv_eq_mul]
    rw [hgw_inv, hN9_eval, pow_one]
    have hterm : 0 ≤ x ^ 2 * Real.exp (a * x ^ 2 / 2) := by positivity
    nlinarith only [ha50, hterm]
  · intro x hx0
    have h1 : |x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x| ≤ 30 * P * (1 + x) :=
      (hFa_pt x hx0).1
    have h2 : |x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x + 2| ≤ 30 * P * (1 + x) :=
      (hFa_pt x hx0).2
    have hU : |refFaU ν β x| = |x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x| := by
      unfold refFaU profF'; simp only [hx0, ↓reduceIte, abs_neg]
    have hV : |refFaV ν β x| = |x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x + 2| := by
      unfold refFaV profW'; simp only [hx0, ↓reduceIte]
      have e : -(x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x) - 2 =
          -(x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x + 2) := by ring
      rw [e, abs_neg]
    rw [hU, hV, hN9_eval, pow_one]
    have hPx : 0 ≤ P * (1 + x) := by positivity
    nlinarith only [h1, h2, ha50, hPx]

/-- (H1)–(H9) are monotone in the polynomial. -/
lemma profileHypH1_H9_mono {ν β : ℝ} {C : CutsData} {N N' : PosPoly} {ch Cf cf ηh : ℝ} (ha0 : 0 ≤ refA ν β)
    (hP0 : 0 < refP ν β) (hμ0 : 0 < refMu ν β) (hN : N.eval (refA ν β) ≤ N'.eval (refA ν β)) (hd : N.deg ≤ N'.deg)
    (h : ProfileHypH1_H9 ν β C N ch Cf cf ηh) : ProfileHypH1_H9 ν β C N' ch Cf cf ηh := by
  obtain ⟨⟨h1a, h1b, h1c, h1d, h1e⟩, h2, h3, h4, h5, ⟨h6a, h6b, h6c⟩, ⟨h7a, h7b, h7c⟩, ⟨h8a, h8b⟩, h9a, h9b⟩ := h
  have hinv : (N'.eval (refA ν β))⁻¹ ≤ (N.eval (refA ν β))⁻¹ := inv_anti₀ (N.eval_pos ha0) hN
  refine ⟨⟨hinv.trans h1a, h1b.trans hN, (mul_le_mul_of_nonneg_right hinv (Real.rpow_nonneg hP0.le _)).trans h1c,
    h1d.trans (mul_le_mul_of_nonneg_right hN (Real.rpow_nonneg hP0.le _)), h1e⟩, ?_, h3, h4, ?_, ⟨?_, h6b, h6c⟩,
    ⟨?_, ?_, ?_⟩, ⟨?_, h8b⟩, ?_, ?_⟩
  · intro x hx0 hη
    refine (h2 x hx0 hη).trans ?_
    have hpow : (1 + |etaCoord (refP ν β) x|) ^ N.deg ≤ (1 + |etaCoord (refP ν β) x|) ^ N'.deg :=
      pow_le_pow_right₀ (by linarith only [abs_nonneg (etaCoord (refP ν β) x)]) hd
    exact mul_le_mul (mul_le_mul_of_nonneg_right hN (inv_nonneg.mpr hP0.le)) hpow (by positivity)
      (mul_nonneg (N'.eval_nonneg ha0) (inv_nonneg.mpr hP0.le))
  · exact fun x hx0 hη => (h5 x hx0 hη).trans (div_le_div_of_nonneg_right hN hP0.le)
  · exact fun x hx0 hη => (h6a x hx0 hη).trans hN
  · exact h7a.trans (mul_le_mul_of_nonneg_right hN hP0.le)
  · exact h7b.trans (mul_le_mul_of_nonneg_right hN hP0.le)
  · exact fun x hx => (h7c x hx).trans (mul_le_mul_of_nonneg_right hN (sq_nonneg _))
  · exact fun x hx => (h8a x hx).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN hμ0.le) hP0.le)
  · exact fun x hx => (h9a x hx).trans (mul_le_mul_of_nonneg_right hN
      (add_nonneg zero_le_one (div_nonneg (sq_nonneg x) (gw_pos _ x).le)))
  · exact fun x hx0 => (h9b x hx0).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN hP0.le)
      (by linarith only [hx0]))

/-- A polynomial of lower degree lies below `(1+a)^{k+1}` once `a` exceeds the coefficient. -/
lemma oneAddPow_le_unif {c : ℝ} (hc : 0 < c) {a : ℝ} (ha : c ≤ a) {k : ℕ} (hk : k ≤ 7) {Ctot : ℝ} (hC : 1 ≤ Ctot) :
    (PosPoly.oneAddPow c hc k).eval a ≤ (PosPoly.oneAddPow Ctot (by linarith) 8).eval a := by
  rw [PosPoly.eval_oneAddPow, PosPoly.eval_oneAddPow]
  have ha0 : 0 < a := hc.trans_le ha
  have h1 : c * (1 + a) ^ k ≤ (1 + a) * (1 + a) ^ 7 :=
    mul_le_mul (by linarith) (pow_le_pow_right₀ (by linarith) hk) (by positivity) (by positivity)
  have h2 : (1 + a) * (1 + a) ^ 7 = (1 + a) ^ 8 := by ring
  have h3 : 0 < (1 + a) ^ 8 := by positivity
  nlinarith only [h1, h2, h3, hC]

/-- **(H1)–(H9) with one polynomial for all cuts.** -/
theorem profileHypH1_H9_unif : ∃ Np : PosPoly, ∀ C : CutsData, ∃ βstar : ℝ, ∀ β ≥ βstar, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
    ProfileHypH1_H9 ν β C Np (1 / 800) 40000 (1 / 100) 21 := by
  obtain ⟨N7, β₇, hH7⟩ := canon_profile_H7
  refine ⟨N7.maxPoly (PosPoly.oneAddPow 1 one_pos 8), fun C => ?_⟩
  obtain ⟨c1, hc1, β₁, hH1⟩ := canon_profile_H1_deg C
  obtain ⟨c2, hc2, β₂, hH2⟩ := canon_profile_H2_deg C
  obtain ⟨β₃, hH3⟩ := canon_profile_H3
  obtain ⟨β₄, hH4⟩ := canon_profile_H4 C
  obtain ⟨c5, hc5, β₅, hH5⟩ := canon_profile_H5_deg C
  obtain ⟨c6, hc6, β₆, hH6⟩ := canon_profile_H6_deg C
  obtain ⟨c8, hc8, β₈, hH8⟩ := canon_profile_H8_deg C
  obtain ⟨c9, hc9, β₉, hH9⟩ := canon_profile_H9_deg C
  obtain ⟨βB, _, hB⟩ := canon_scale_bridge (Kc := 10) (by norm_num)
  have hev : ∀ᶠ β : ℝ in atTop, (β₁ ≤ β ∧ β₂ ≤ β ∧ β₃ ≤ β ∧ β₄ ≤ β ∧ β₅ ≤ β ∧ β₆ ≤ β ∧ β₇ ≤ β ∧ β₈ ≤ β ∧ β₉ ≤ β ∧ βB ≤ β) ∧
      (c1 ≤ Real.log β ∧ c2 ≤ Real.log β ∧ c5 ≤ Real.log β ∧ c6 ≤ Real.log β ∧ c8 ≤ Real.log β ∧ c9 ≤ Real.log β) := by
    refine ((eventually_ge_atTop _).and ((eventually_ge_atTop _).and ((eventually_ge_atTop _).and
      ((eventually_ge_atTop _).and ((eventually_ge_atTop _).and ((eventually_ge_atTop _).and
      ((eventually_ge_atTop _).and ((eventually_ge_atTop _).and ((eventually_ge_atTop _).and
      (eventually_ge_atTop _)))))))))).and ?_
    refine (Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)).and
      ((Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)).and
      ((Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)).and
      ((Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)).and
      ((Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)).and
      (Real.tendsto_log_atTop.eventually (eventually_ge_atTop _))))))
  obtain ⟨βstar, hstar⟩ := eventually_atTop.mp hev
  refine ⟨βstar, fun β hβ ν hν => ?_⟩
  obtain ⟨⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, bB⟩, l1, l2, l5, l6, l8, l9⟩ := hstar β hβ
  obtain ⟨_, _, F, _, _, _, _, _, _, _, _, ha50, hP8, _, hlog, _, _, _, _, _, _, _, _, _⟩ := hB β bB ν hν
  have ha0 : 0 ≤ refA ν β := by linarith only [ha50]
  have hP0 : 0 < refP ν β := by linarith only [hP8]
  have hμ0 : 0 < refMu ν β := F.hμ.1
  set Np := N7.maxPoly (PosPoly.oneAddPow 1 one_pos 8) with hNp
  have hr : (PosPoly.oneAddPow 1 one_pos 8).eval (refA ν β) ≤ Np.eval (refA ν β) := N7.eval_le_maxPoly_right _ ha0
  have hdeg : ∀ {c : ℝ} (hc : 0 < c), c ≤ Real.log β → ∀ {k : ℕ}, k ≤ 7 →
      (PosPoly.oneAddPow c hc k).eval (refA ν β) ≤ Np.eval (refA ν β) := fun hc hl k hk =>
    (oneAddPow_le_unif hc (hl.trans hlog) hk le_rfl).trans hr
  have hdd : 8 ≤ Np.deg := by
    have h1 : (PosPoly.oneAddPow 1 one_pos 8).deg ≤ Np.deg := le_max_right _ _
    rwa [deg_oneAddPow] at h1
  have e1 := hdeg hc1 l1 (k := 6) (by norm_num)
  have e2 := hdeg hc2 l2 (k := 6) (by norm_num)
  have e5 := hdeg hc5 l5 (k := 7) (by norm_num)
  have e6 := hdeg hc6 l6 (k := 1) (by norm_num)
  have e8 := hdeg hc8 l8 (k := 1) (by norm_num)
  have e9 := hdeg hc9 l9 (k := 1) (by norm_num)
  have e7 : N7.eval (refA ν β) ≤ Np.eval (refA ν β) := N7.eval_le_maxPoly_left _ ha0
  obtain ⟨h1a, h1b, h1c, h1d, h1e⟩ := hH1 β b1 ν hν
  have h2 := hH2 β b2 ν hν
  obtain ⟨h3a, h3b⟩ := hH3 β b3 ν hν
  have h4 := hH4 β b4 ν hν
  have h5 := hH5 β b5 ν hν
  obtain ⟨h6a, h6b, h6c⟩ := hH6 β b6 ν hν
  obtain ⟨h7a, h7b, h7c⟩ := hH7 β b7 ν hν
  obtain ⟨h8a, h8b⟩ := hH8 β b8 ν hν
  obtain ⟨h9a, h9b⟩ := hH9 β b9 ν hν
  set a := refA ν β
  set P := refP ν β
  have hinv : (Np.eval a)⁻¹ ≤ ((PosPoly.oneAddPow c1 hc1 6).eval a)⁻¹ := inv_anti₀ (PosPoly.eval_pos _ ha0) e1
  refine ⟨⟨hinv.trans h1a, h1b.trans e1, (mul_le_mul_of_nonneg_right hinv (Real.rpow_nonneg hP0.le _)).trans h1c,
    h1d.trans (mul_le_mul_of_nonneg_right e1 (Real.rpow_nonneg hP0.le _)), h1e⟩, ?_, ⟨?_, ?_⟩, h4, ?_,
    ⟨?_, h6b, h6c⟩, ⟨?_, ?_, ?_⟩, ⟨?_, h8b⟩, ?_, ?_⟩
  · intro x hx0 hη
    refine (h2 x hx0 hη).trans ?_
    have hpow : (1 + |etaCoord P x|) ^ (PosPoly.oneAddPow c2 hc2 6).deg ≤ (1 + |etaCoord P x|) ^ Np.deg :=
      pow_le_pow_right₀ (by linarith only [abs_nonneg (etaCoord P x)]) (by rw [deg_oneAddPow]; omega)
    exact mul_le_mul (mul_le_mul_of_nonneg_right e2 (inv_nonneg.mpr hP0.le)) hpow (by positivity)
      (mul_nonneg (Np.eval_nonneg ha0) (inv_nonneg.mpr hP0.le))
  · intro x hx0 hη hx2
    obtain ⟨hq, hf⟩ := h3a x hx0 hη hx2
    refine ⟨hq, hf.trans ?_⟩
    have he0 := Real.exp_pos (-((1 / 100 : ℝ) * (etaCoord P x - 21)))
    linarith only [he0]
  · intro x hx2
    obtain ⟨hlo, hhi, hef⟩ := h3b x hx2
    refine ⟨hlo, hhi.trans ?_, hef⟩
    have hpos : 0 ≤ P ^ 2 * (1 + x) ^ (-2 : ℝ) :=
      mul_nonneg (sq_nonneg P) (Real.rpow_nonneg (by linarith only [hx2]) _)
    nlinarith only [hpos]
  · exact fun x hx0 hη => (h5 x hx0 hη).trans (div_le_div_of_nonneg_right e5 hP0.le)
  · exact fun x hx0 hη => (h6a x hx0 hη).trans e6
  · exact h7a.trans (mul_le_mul_of_nonneg_right e7 hP0.le)
  · exact h7b.trans (mul_le_mul_of_nonneg_right e7 hP0.le)
  · exact fun x hx => (h7c x hx).trans (mul_le_mul_of_nonneg_right e7 (sq_nonneg P))
  · exact fun x hx => (h8a x hx).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e8 hμ0.le) hP0.le)
  · exact fun x hx => (h9a x hx).trans (mul_le_mul_of_nonneg_right e9
      (add_nonneg zero_le_one (div_nonneg (sq_nonneg x) (gw_pos a x).le)))
  · exact fun x hx0 => (h9b x hx0).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e9 hP0.le)
      (by linarith only [hx0]))

end ThermoBlowup.Dyn.PF
