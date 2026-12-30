/-
# Proposition `momv4:theorem`, equation `momv4:cold-tail`

For each `B > 0` there is `K_B` with `√(e^w) + √(Le^wf) ≤ P^{-B}` on `0 ≤ ξ ≤ 1 - K_B log P/P`, for
the constructed family. On the cold region `w ≤ θ - d(ξ) + 800βq` (the depth `d = W(ℓ) - W(ξ)`),
`e^θ = νP_b²q ≤ νP_b²·10⁴β⁻⁶` and `Le^wf = βUe^w ≤ 2βe^w`; the explicit cold derivative has
`W' ≥ P_b/4` where `a(1 - s) ≤ 1/2` (`Wd_ge_quarter`), so `d(ξ) ≥ P_b(ℓ - ξ)/4` there, and the
depth is monotone beyond (`depth_anti`).
-/
import ThermoBlowup.Moments
import ThermoBlowup.V4Inputs

open Real Set Filter Topology MeasureTheory intervalIntegral

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ} {β ν : ℝ} {y : V5}

namespace AsmFacts

/-- `a ≤ Z/2` and `P_b ≥ 49996β`. -/
lemma a_le_half_Z (F : AsmFacts K K' β ν y) : y.2.2.2.1 ≤ cutZ β / 2 := by
  have h := (abs_le.mp F.haβ).2
  have hl := F.hlog
  have hll : log (log β) + 7 ≤ log β := by
    have h1 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < log β / 16)
    rw [Real.log_div (by linarith) (by norm_num)] at h1
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 16)
    have h3 : (2 : ℝ) ≤ log 16 := by
      have : (16 : ℝ) = 2 ^ 4 := by norm_num
      rw [this, Real.log_pow]; have := Real.log_two_gt_d9; push_cast; linarith
    linarith
  unfold cutZ; linarith

/-- **The depth near the edge**: `d(ξ) ≥ P_b(ℓ - ξ)/4` when `a(1 - ξ) ≤ 1/2`. -/
lemma depth_near (F : AsmFacts K K' β ν y) {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξℓ : ξ ≤ aEll β y)
    (haξ : y.2.2.2.1 * (1 - ξ) ≤ 1 / 2) :
    Pstar y.2.2.2.1 * (aEll β y - ξ) / 4 ≤ depth y.2.2.2.1 (aEll β y) ξ := by
  have ha0 : 0 < y.2.2.2.1 := by linarith [F.ha]
  have hW1 : Wd y.2.2.2.1 1 = Pstar y.2.2.2.1 := Wd_one ha0
  apply depth_ge_near hξℓ
  intro s hs
  have hs1 : s ≤ 1 := by linarith [hs.2, F.hℓ1]
  have h := Wd_ge_quarter ha0.le ⟨by linarith [hs.1], hs1⟩ (by rw [hW1]; linarith [F.hPb])
    (by nlinarith [hs.1])
  rw [hW1] at h
  exact h

/-- **The depth far from the edge**: `d(ξ) ≥ P_b/(8a) - (Z + c₀)/4` when `a(1 - ξ) > 1/2`. -/
lemma depth_far (F : AsmFacts K K' β ν y) {ξ : ℝ} (hξ0 : 0 ≤ ξ)
    (haξ : 1 / 2 < y.2.2.2.1 * (1 - ξ)) :
    Pstar y.2.2.2.1 / (8 * y.2.2.2.1) - (cutZ β + innerC0) / 4 ≤ depth y.2.2.2.1 (aEll β y) ξ := by
  have ha0 : 0 < y.2.2.2.1 := by linarith [F.ha]
  have hPb := F.Pb_pos
  set t₁ := 1 - 1 / (2 * y.2.2.2.1) with ht₁
  have hξt : ξ ≤ t₁ := by
    rw [ht₁]
    have : 1 / (2 * y.2.2.2.1) < 1 - ξ := by rw [div_lt_iff₀ (by positivity)]; linarith
    linarith
  have ht0 : 0 ≤ t₁ := by
    rw [ht₁]
    have : 1 / (2 * y.2.2.2.1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [F.ha]
    linarith
  -- `t₁ ≤ ℓ`, i.e. `2a(Z + c₀) ≤ P_b`
  have hc := innerC0_bounds
  have haZ := F.a_le_half_Z
  have hZ1 : 1 ≤ cutZ β := by linarith [F.Z_ge]
  have hPbig : 2 * y.2.2.2.1 * (cutZ β + innerC0) ≤ Pstar y.2.2.2.1 := by
    have h1 : 2 * y.2.2.2.1 * (cutZ β + innerC0) ≤ cutZ β * (cutZ β + 1) := by
      have := mul_le_mul_of_nonneg_right haZ
        (by linarith [hc.1, F.Z_ge] : (0 : ℝ) ≤ cutZ β + innerC0)
      nlinarith
    have h2 : cutZ β * (cutZ β + 1) ≤ 2 * cutZ β ^ 7 := by
      have h3 : cutZ β ^ 2 ≤ cutZ β ^ 7 := pow_le_pow_right₀ hZ1 (by norm_num)
      have h4 : cutZ β ≤ cutZ β ^ 7 := by
        calc cutZ β = cutZ β ^ 1 := (pow_one _).symm
          _ ≤ cutZ β ^ 7 := pow_le_pow_right₀ hZ1 (by norm_num)
      nlinarith
    have h5 := F.hbig
    have h6 := (abs_le.mp F.hPβ).1
    have h7 : β ≤ β * y.2.2.2.1 - 4 * β := by nlinarith [F.ha, F.hβ]
    linarith
  have htℓ : t₁ ≤ aEll β y := by
    have hℓ : aEll β y = 1 - (cutZ β + innerC0) / Pstar y.2.2.2.1 := rfl
    rw [hℓ, ht₁]
    have : (cutZ β + innerC0) / Pstar y.2.2.2.1 ≤ 1 / (2 * y.2.2.2.1) := by
      rw [div_le_div_iff₀ hPb (by positivity)]; linarith
    linarith
  have hat : y.2.2.2.1 * (1 - t₁) ≤ 1 / 2 := by
    rw [ht₁]; field_simp; linarith
  have h1 := F.depth_near ht0 htℓ hat
  have h2 := depth_anti (ℓ := aEll β y) ha0.le hξ0 hξt
  have e : Pstar y.2.2.2.1 * (aEll β y - t₁) / 4 =
      Pstar y.2.2.2.1 / (8 * y.2.2.2.1) - (cutZ β + innerC0) / 4 := by
    have hℓ : aEll β y = 1 - (cutZ β + innerC0) / Pstar y.2.2.2.1 := rfl
    rw [hℓ, ht₁]; field_simp; ring
  linarith

end AsmFacts


set_option maxHeartbeats 4000000 in
/-- **Proposition `momv4:theorem`, equation `momv4:cold-tail`**: for every `B > 0` there is
`K_B` (`= 10B + 24`) such that, for all sufficiently large `β`, uniformly in `ν ∈ [1/2, 1]`,
`√(e^w) + √(Le^wf) ≤ P^{-B}` for `0 ≤ ξ ≤ 1 - K_B log P/P`. -/
theorem mom_cold_tail (hF : ColdFamily K K') {B : ℝ} (hB : 0 < B) :
    ∃ KB : ℝ, ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ y ∈ (matchData K K' β ν).box,
      (matchData K K' β ν).Gt y = 0 →
      ∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξm) ∧
        ∀ ξ ∈ Icc 0 (1 - KB * log (asmP K K' β ν y ξm) / asmP K K' β ν y ξm),
          √(exp (asmW K K' β ν y ξ)) + √(1 / ν * exp (asmW K K' β ν y ξ) * asmF K K' β ν y ξ) ≤
            asmP K K' β ν y ξm ^ (-B) := by
  obtain ⟨β₁, hS⟩ := asm_scale hF
  -- `(4B + 12) log β ≤ β/9` eventually
  have hev : ∀ᶠ β in atTop, (4 * B + 12) * log β ≤ β / 9 := by
    have h := Real.isLittleO_log_id_atTop.bound (by positivity : (0 : ℝ) < 1 / (9 * (4 * B + 12)))
    filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with β hβ hβ1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (log_nonneg hβ1.le), id,
      abs_of_pos (by linarith)] at hβ
    have : (4 * B + 12) * log β ≤ (4 * B + 12) * (1 / (9 * (4 * B + 12)) * β) :=
      mul_le_mul_of_nonneg_left hβ (by positivity)
    have e : (4 * B + 12) * (1 / (9 * (4 * B + 12)) * β) = β / 9 := by field_simp
    linarith
  obtain ⟨β₂, hβ₂⟩ := eventually_atTop.mp hev
  refine ⟨10 * B + 24, max β₁ β₂, fun β hβ ν hν y hy hG => ?_⟩
  obtain ⟨F, ξm, hξm, hmax, hP, hρ⟩ := hS β (le_trans (le_max_left _ _) hβ) ν hν y hy hG
  have hE := hβ₂ β (le_trans (le_max_right _ _) hβ)
  refine ⟨ξm, hξm, hmax, fun ξ hξ => ?_⟩
  set P := asmP K K' β ν y ξm with hPdef
  have hPb := F.Pb_pos
  have hν0 : 0 < ν := by linarith [F.hν.1]
  have hb := F.hβ
  have ht := F.t_small
  have hρ' := abs_le.mp hρ
  have hc := innerC0_bounds
  have hPP1 : (1 - 1 / 10 ^ 5) * Pstar y.2.2.2.1 ≤ P := by
    have : 1 - 1 / 10 ^ 5 ≤ P / Pstar y.2.2.2.1 := by linarith
    rwa [le_div_iff₀ hPb] at this
  have hPP2 : P ≤ (1 + 1 / 10 ^ 5) * Pstar y.2.2.2.1 := by
    have : P / Pstar y.2.2.2.1 ≤ 1 + 1 / 10 ^ 5 := by linarith
    rwa [div_le_iff₀ hPb] at this
  have hlogβ := F.hlog
  have hPβ := (abs_le.mp F.hPβ)
  have haZ := F.a_le_half_Z
  have ha := F.ha
  -- `β ≤ P ≤ β²`
  have hβP : β ≤ P := by
    have : β ≤ Pstar y.2.2.2.1 / 2 := by nlinarith
    linarith
  have hPβ2 : P ≤ β ^ 2 := by
    have h1 : P ≤ (1 + 1 / 10 ^ 5) * (β * y.2.2.2.1 + 4 * β) := by linarith
    have hZ : cutZ β = 6 * log β := rfl
    have h2 : y.2.2.2.1 + 5 ≤ β / 2 := by
      have : (4 * B + 12) * log β ≥ 12 * log β := by nlinarith
      linarith
    have h3 : (1 + 1 / 10 ^ 5) * (β * y.2.2.2.1 + 4 * β) ≤ 2 * (β * (y.2.2.2.1 + 5)) := by
      nlinarith
    have h4 : β * (y.2.2.2.1 + 5) ≤ β * (β / 2) := mul_le_mul_of_nonneg_left h2 hb.le
    have e : 2 * (β * (β / 2)) = β ^ 2 := by ring
    linarith
  have hP0 : 0 < P := hP
  have hlogP1 : log β ≤ log P := log_le_log hb hβP
  have hlogP2 : log P ≤ 2 * log β := by
    have := log_le_log hP0 hPβ2
    rw [Real.log_pow] at this; push_cast at this; linarith
  have hZ6 : cutZ β = 6 * log β := rfl
  -- `ξ ≤ ℓ`
  obtain ⟨hξ0, hξ1⟩ := hξ
  have hξℓ : ξ ≤ aEll β y := by
    have hℓ : aEll β y = 1 - (cutZ β + innerC0) / Pstar y.2.2.2.1 := rfl
    rw [hℓ]
    have h1 : (cutZ β + innerC0) / Pstar y.2.2.2.1 ≤ (10 * B + 24) * log P / P := by
      rw [div_le_div_iff₀ hPb hP0]
      have h2 : (cutZ β + innerC0) * P ≤ (cutZ β + 1) * ((1 + 1 / 10 ^ 5) * Pstar y.2.2.2.1) :=
        mul_le_mul (by linarith [hc.2]) hPP2 hP0.le (by linarith [F.Z_ge])
      have h3 : (cutZ β + 1) * ((1 + 1 / 10 ^ 5) * Pstar y.2.2.2.1) ≤
          (10 * B + 24) * log P * Pstar y.2.2.2.1 := by
        have h4 : (cutZ β + 1) * (1 + 1 / 10 ^ 5) ≤ (10 * B + 24) * log P := by
          have : 24 * log β ≤ (10 * B + 24) * log P := by nlinarith
          linarith
        have := mul_le_mul_of_nonneg_right h4 hPb.le
        linarith
      linarith
    linarith
  -- the cold facts at `ξ`
  have hξmem : ξ ∈ Icc 0 (aEll β y) := ⟨hξ0, hξℓ⟩
  obtain ⟨hf, hw, hU0, hU2, -⟩ := F.cold ξ hξmem
  have hd := F.colddepth ξ hξmem
  set q := coldQ ν y.2.2.2.1 (cutZ β * y.2.2.2.2) with hq
  set θ := cutZ β * y.2.2.2.2 with hθ
  have hq0 : 0 ≤ q := by rw [hq]; unfold coldQ; positivity
  have hq1 : q ≤ 10 ^ 4 / β ^ 6 := F.hq
  have hb7 : (10 : ℝ) ^ 7 ≤ β := by
    have h7 : (1 : ℝ) ≤ cutZ β ^ 7 := one_le_pow₀ (by linarith [F.Z_ge])
    linarith [F.hbig]
  have hβq : 800 * β * q ≤ 1 := by
    have h1 : β * q ≤ β * (10 ^ 4 / β ^ 6) := mul_le_mul_of_nonneg_left hq1 hb.le
    have h2 : β * (10 ^ 4 / β ^ 6) ≤ 1 / 800 := by
      rw [show β * (10 ^ 4 / β ^ 6) = 10 ^ 4 / β ^ 5 by field_simp, div_le_div_iff₀ (by positivity)
        (by norm_num)]
      have := pow_le_pow_left₀ (by norm_num) hb7 5
      norm_num at this ⊢; linarith
    linarith
  have heθ : exp θ = ν * Pstar y.2.2.2.1 ^ 2 * q := by
    rw [hq]; unfold coldQ; field_simp
  -- the depth is at least `(2B + 4) log P`
  have hdepth : (2 * B + 4) * log P ≤ depth y.2.2.2.1 (aEll β y) ξ := by
    rcases le_or_gt (y.2.2.2.1 * (1 - ξ)) (1 / 2) with hcase | hcase
    · have h1 := F.depth_near hξ0 hξℓ hcase
      have hℓ : aEll β y = 1 - (cutZ β + innerC0) / Pstar y.2.2.2.1 := rfl
      have h2 : Pstar y.2.2.2.1 * (aEll β y - ξ) ≥
          Pstar y.2.2.2.1 * ((10 * B + 24) * log P / P) - (cutZ β + innerC0) := by
        rw [hℓ]
        have := mul_le_mul_of_nonneg_left (by linarith : (10 * B + 24) * log P / P ≤ 1 - ξ) hPb.le
        have e : Pstar y.2.2.2.1 * (1 - (cutZ β + innerC0) / Pstar y.2.2.2.1 - ξ) =
            Pstar y.2.2.2.1 * (1 - ξ) - (cutZ β + innerC0) := by field_simp; ring
        linarith
      have h3 : Pstar y.2.2.2.1 * ((10 * B + 24) * log P / P) ≥
          (10 * B + 24) * log P / (1 + 1 / 10 ^ 5) := by
        rw [ge_iff_le, div_le_iff₀ (by norm_num)]
        have hlP : 0 ≤ (10 * B + 24) * log P := by
          have := log_nonneg (by linarith : (1 : ℝ) ≤ P); positivity
        have e : Pstar y.2.2.2.1 * ((10 * B + 24) * log P / P) * (1 + 1 / 10 ^ 5) =
            (10 * B + 24) * log P * ((1 + 1 / 10 ^ 5) * Pstar y.2.2.2.1 / P) := by
          field_simp
        rw [e]
        have : 1 ≤ (1 + 1 / 10 ^ 5) * Pstar y.2.2.2.1 / P := by rw [le_div_iff₀ hP0]; linarith
        nlinarith
      have h4 : (10 * B + 24) * log P / (1 + 1 / 10 ^ 5) ≥ (9 * B + 23) * log P := by
        rw [ge_iff_le, le_div_iff₀ (by norm_num)]
        have := log_nonneg (by linarith : (1 : ℝ) ≤ P)
        nlinarith
      have hL1 : 1 ≤ log P := by linarith
      have hBL : 0 ≤ B * log P := mul_nonneg hB.le (by linarith)
      have e5 : (9 * B + 23) * log P = 9 * (B * log P) + 23 * log P := by ring
      have e6 : (2 * B + 4) * log P = 2 * (B * log P) + 4 * log P := by ring
      linarith [hc.2]
    · have h1 := F.depth_far hξ0 hcase
      have h2 : β / 9 ≤ Pstar y.2.2.2.1 / (8 * y.2.2.2.1) := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]
        nlinarith
      have h3 : (2 * B + 4) * log P ≤ (4 * B + 8) * log β := by nlinarith
      linarith [hc.1]
  -- `e^w` and `Le^wf`
  have hwle : asmW K K' β ν y ξ ≤ θ + 1 - (2 * B + 4) * log P := by rw [hw]; linarith
  have hEw : exp (asmW K K' β ν y ξ) ≤ ν * Pstar y.2.2.2.1 ^ 2 * q * exp 1 *
      exp (-((2 * B + 4) * log P)) := by
    calc exp (asmW K K' β ν y ξ) ≤ exp (θ + 1 - (2 * B + 4) * log P) := exp_le_exp.mpr hwle
      _ = _ := by rw [sub_eq_add_neg, exp_add, exp_add, heθ]
  have hP4 : exp (-((2 * B + 4) * log P)) = exp (-(2 * B) * log P) / P ^ 4 := by
    rw [show -((2 * B + 4) * log P) = -(2 * B) * log P - log (P ^ 4) by
      rw [Real.log_pow]; push_cast; ring, exp_sub, exp_log (by positivity)]
  set T2 := exp (-(2 * B) * log P) with hT2
  have hT20 : 0 < T2 := exp_pos _
  have he1 : exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  -- `2βe^w ≤ T²/4`
  have hkey : 2 * β * exp (asmW K K' β ν y ξ) ≤ T2 / 4 := by
    have h1 : 2 * β * exp (asmW K K' β ν y ξ) ≤
        2 * β * (ν * Pstar y.2.2.2.1 ^ 2 * q * exp 1 * (T2 / P ^ 4)) := by
      rw [← hP4]; exact mul_le_mul_of_nonneg_left hEw (by positivity)
    have h2 : 2 * β * (ν * Pstar y.2.2.2.1 ^ 2 * q * exp 1 * (T2 / P ^ 4)) ≤
        6 * (β * q) * (Pstar y.2.2.2.1 ^ 2 / P ^ 4) * T2 := by
      have e : 2 * β * (ν * Pstar y.2.2.2.1 ^ 2 * q * exp 1 * (T2 / P ^ 4)) =
          (2 * ν * exp 1) * (β * q) * (Pstar y.2.2.2.1 ^ 2 / P ^ 4) * T2 := by ring
      rw [e]
      have : 2 * ν * exp 1 ≤ 6 := by nlinarith [F.hν.2]
      have h0 : 0 ≤ (β * q) * (Pstar y.2.2.2.1 ^ 2 / P ^ 4) * T2 := by positivity
      nlinarith
    have h3 : Pstar y.2.2.2.1 ^ 2 / P ^ 4 ≤ 2 / P ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : Pstar y.2.2.2.1 ≤ P / (1 - 1 / 10 ^ 5) := by rw [le_div_iff₀ (by norm_num)]; linarith
      have h5 : Pstar y.2.2.2.1 ^ 2 ≤ (P / (1 - 1 / 10 ^ 5)) ^ 2 := pow_le_pow_left₀ hPb.le this 2
      have e : (P / (1 - 1 / 10 ^ 5)) ^ 2 * P ^ 2 = P ^ 4 * (1 / (1 - 1 / 10 ^ 5) ^ 2) := by
        field_simp
      have h6 : (1 / (1 - 1 / 10 ^ 5) ^ 2 : ℝ) ≤ 2 := by norm_num
      have h7 := mul_le_mul_of_nonneg_right h5 (by positivity : (0 : ℝ) ≤ P ^ 2)
      nlinarith [pow_pos hP0 4]
    have h4 : β * q ≤ 1 / 800 := by linarith
    have h5 : 2 / P ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have h6 : 6 * (β * q) * (Pstar y.2.2.2.1 ^ 2 / P ^ 4) * T2 ≤ 6 * (1 / 800) * 1 * T2 := by
      apply mul_le_mul_of_nonneg_right _ hT20.le
      apply mul_le_mul (mul_le_mul_of_nonneg_left h4 (by norm_num)) (h3.trans h5) (by positivity)
        (by norm_num)
    linarith
  -- conclusion by `sqrt_tail_sum`
  have hT : P ^ (-B) = exp (-B * log P) := by
    rw [Real.rpow_def_of_pos hP0]; ring_nf
  have hTsq : (P ^ (-B)) ^ 2 = T2 := by
    rw [hT, ← exp_nat_mul]; push_cast; rw [hT2]; ring_nf
  rw [hT] at hTsq ⊢
  apply sqrt_tail_sum (exp_pos _).le
  · rw [hTsq]
    have : exp (asmW K K' β ν y ξ) ≤ 2 * β * exp (asmW K K' β ν y ξ) := by
      have := exp_pos (asmW K K' β ν y ξ); nlinarith
    linarith
  · rw [hTsq]
    have e : 1 / ν * exp (asmW K K' β ν y ξ) * asmF K K' β ν y ξ =
        β * (cPiece K K' β ν y).1 ξ * exp (asmW K K' β ν y ξ) := by
      rw [hf]; field_simp
    rw [e]
    have : β * (cPiece K K' β ν y).1 ξ * exp (asmW K K' β ν y ξ) ≤
        2 * β * exp (asmW K K' β ν y ξ) := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU2 hb.le)
        (exp_pos (asmW K K' β ν y ξ)).le
      linarith
    linarith

end ThermoBlowup
