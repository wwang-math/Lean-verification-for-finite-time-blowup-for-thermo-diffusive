/-
# Theorem `assemblev3:theorem`, Step 2: the scales and the maximum

At the matching zero, with `ε = ε_c = a_cZ²/P_c`:

* `a = 2 log β + O(log log β)`: `|a - 2 log β| ≤ log log β + 7`;
* `P_b = P_*(a) = βa(1 + O(a⁻¹))`: `|P_b - βa| ≤ 4β`;
* the temperature of the assembled profile attains its maximum on `[0, ∞)`, and
  `|max w - w_*| ≤ 10²⁸ε` with `w_* = log(νP_b²/2)`; hence the maximum scale
  `P = (2e^{max w}/ν)^{1/2}` satisfies `|P/P_b - 1| ≤ 10²⁸ε` (`assemblev3:scales`).

The maximum is located as in the paper: on the reaction interval `w = w_* - f + d ≤ w_* + Cε`
(`f > 0`, `|d - 2 log λ| ≤ Cε`, `|λ - 1| ≤ Cε`); at the hot edge
`w(R) = w_* - A + 2 log λ ≥ w_* - Cε`; the hot temperature is decreasing
(`w' ≤ v_a + 11(P²A/a)x^{μ/a - 3} < 0`, `hot_w_antitone`); and on the cold region
`w ≤ θ + 800βq ≤ w_* + 10 - Z`. No derivative of the maximum is taken.
-/
import ThermoBlowup.Assembly

open Real Set Filter Topology MeasureTheory intervalIntegral

namespace ThermoBlowup

/-- **The hot temperature is decreasing** on `[R, ∞)`: `w' ≤ v_a + 11(P²A/a)x^{μ/a}/x³`,
`v_a ≤ -2/x + 2/(ax³)`. -/
lemma hot_w_antitone {C₀ c₀ β ν a μ lam s : ℝ} {f f' w w' : ℝ → ℝ}
    (hreg : HotReg C₀ c₀ β ν a μ lam s) (hsol : HotRegionSol ν a μ c₀ β lam s f f' w w')
    {x₁ x₂ : ℝ} (h1 : hotR c₀ β a ≤ x₁) (h12 : x₁ ≤ x₂) : w x₂ ≤ w x₁ := by
  obtain ⟨-, -, ha5, -, hR1, -, hA0, -, hμ0, hμa, -, hsm⟩ := hreg.facts
  obtain ⟨hode, -, -, -, -, htemp, -⟩ := hsol
  have ha0 : 0 < a := by linarith
  have hneg : ∀ x ≥ hotR c₀ β a, w' x < 0 := by
    intro x hx
    have hx1 : 1 ≤ x := le_trans hR1 hx
    have hx0 : 0 < x := by linarith
    obtain ⟨-, ht⟩ := htemp x hx
    have hv := vA_le ha0 hx0
    have hμa' : μ / a ≤ 1 := by rw [div_le_one ha0]; linarith
    have hpow : x ^ (μ / a) ≤ x := by
      have := Real.rpow_le_rpow_of_exponent_le hx1 hμa'
      rwa [Real.rpow_one] at this
    have hpow0 : 0 ≤ x ^ (μ / a) := Real.rpow_nonneg hx0.le _
    have hT0 : 0 ≤ Pstar a ^ 2 * hotA β lam s / a := by
      have := Pstar_pos ha0; positivity
    -- multiply by `x`
    have hx2 : 1 ≤ x ^ 2 := one_le_pow₀ hx1
    have hx3 : x ≤ x ^ 3 := by nlinarith
    have k1 : x * (2 / (a * x ^ 3)) ≤ 2 / 50000 := by
      rw [show x * (2 / (a * x ^ 3)) = 2 / (a * x ^ 2) by field_simp]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have k2 : x * (11 * (Pstar a ^ 2 * hotA β lam s / a) * x ^ (μ / a) / x ^ 3) ≤
        11 * (1 / (8 * 10 ^ 20)) := by
      have e : x * (11 * (Pstar a ^ 2 * hotA β lam s / a) * x ^ (μ / a) / x ^ 3) =
          11 * (Pstar a ^ 2 * hotA β lam s / a) * (x ^ (μ / a) / x ^ 2) := by
        field_simp
      rw [e]
      have h3 : x ^ (μ / a) / x ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith
      have h4 : 11 * (Pstar a ^ 2 * hotA β lam s / a) * (x ^ (μ / a) / x ^ 2) ≤
          11 * (Pstar a ^ 2 * hotA β lam s / a) * 1 :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      have h5 : 11 * (Pstar a ^ 2 * hotA β lam s / a) ≤ 11 * (1 / (8 * 10 ^ 20)) :=
        mul_le_mul_of_nonneg_left hsm (by norm_num)
      linarith
    have k3 : x * (-(2 / x)) = -2 := by field_simp
    have hw : x * w' x ≤ x * (-(2 / x) + 2 / (a * x ^ 3) +
        11 * (Pstar a ^ 2 * hotA β lam s / a) * x ^ (μ / a) / x ^ 3) := by
      apply mul_le_mul_of_nonneg_left _ hx0.le
      linarith
    have : x * w' x < 0 := by nlinarith
    by_contra hcon
    push_neg at hcon
    nlinarith
  rcases eq_or_lt_of_le h12 with h | h
  · rw [h]
  · have hcont : ContinuousOn w (Icc x₁ x₂) := fun x hx =>
      ((hode x (le_trans h1 hx.1)).2.2.1).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope w w' h hcont
      (fun x hx => (hode x (le_trans h1 hx.1.le)).2.2.1)
    have hwc := hneg c (le_trans h1 hc.1.le)
    rw [hcd] at hwc
    have hd : 0 < x₂ - x₁ := by linarith
    have := (div_neg_iff.mp hwc)
    rcases this with ⟨-, hn⟩ | ⟨hp, -⟩
    · linarith
    · linarith

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 16000000 in
/-- **Theorem `assemblev3:theorem`, Step 2 (the scales and the maximum)**: for every
sufficiently large `β`, uniformly in `ν ∈ [1/2, 1]`, at the zero of the matching equations,
`|a - 2 log β| ≤ log log β + 7`, `|P_b - βa| ≤ 4β` (`P_b = P_*(a)`), and the temperature of the
assembled profile attains its maximum on `[0, ∞)` with `|max w - w_*| ≤ 10²⁸ε`,
`w_* = log(νP_b²/2)`, `ε = a_cZ²/P_c` (`assemblev3:scales`). -/
theorem assembled_scales (hF : ColdFamily K K') :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ y ∈ (matchData K K' β ν).box,
      (matchData K K' β ν).Gt y = 0 →
      |y.2.2.2.1 - 2 * log β| ≤ log (log β) + 7 ∧
      |Pstar y.2.2.2.1 - β * y.2.2.2.1| ≤ 4 * β ∧
      ∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξm) ∧
        |asmW K K' β ν y ξm - log (ν * Pstar y.2.2.2.1 ^ 2 / 2)| ≤
          10 ^ 28 * (mAc K K' β ν * cutZ β ^ 2 / Pstar (mAc K K' β ν)) := by
  obtain ⟨βM, hM⟩ := input_matching hF
  obtain ⟨βI, hI⟩ := input_facts hF
  obtain ⟨βE, hE⟩ := hF.cold_region_edge innerC0 (10 ^ 4)
  obtain ⟨βA, hA⟩ := assembled_profile hF
  refine ⟨max (max βM βI) (max βE βA), ?_⟩
  intro β hβ ν hν y hy hG
  have hβM : βM ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hβI : βI ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hβE : βE ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
  have hβA : βA ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ
  obtain ⟨⟨y₀, ⟨hy₀, hG₀⟩, huniq⟩, hest, -, hsmall⟩ := hM β hβM ν hν
  have I := hI β hβI ν hν
  have S := I.S
  have hb := S.β_pos
  have hν0 : 0 < ν := by linarith [hν.1]
  have hZ := S.Z_pos
  have hZg := S.Z_ge
  obtain ⟨h1, h2, hz, ha, -, hθw⟩ := I.box_mem hy
  have ha0 : 0 < y.2.2.2.1 := S.a_pos ha
  have hP : 0 < Pstar y.2.2.2.1 := Pstar_pos ha0
  have hε0 := S.ε_pos
  set ε := mAc K K' β ν * cutZ β ^ 2 / Pstar (mAc K K' β ν) with hεdef
  -- the matching estimates
  obtain ⟨hest1, -⟩ := hest y hy hG
  have hC : (matchData K K' β ν).C * (matchData K K' β ν).ε = 10 ^ 25 * ε := rfl
  rw [hC] at hest1
  have hlam := abs_nonneg (y.1 - 1)
  have hacd := abs_nonneg (y.2.2.2.1 - mAc K K' β ν)
  have hlam1 : |y.1 - 1| ≤ 40 * (10 ^ 25 * ε) := by
    have : (matchData K K' β ν).ac = mAc K K' β ν := rfl
    rw [this] at hest1; linarith
  have hac1 : |y.2.2.2.1 - mAc K K' β ν| ≤ 40 * (10 ^ 25 * ε) := by
    have : (matchData K K' β ν).ac = mAc K K' β ν := rfl
    rw [this] at hest1; linarith
  have hCε : 10 ^ 25 * ε ≤ 1 / 1000 := by
    have := S.small
    have hZ5 : 1 ≤ cutZ β ^ 5 := one_le_pow₀ S.Z_one
    have : 10 ^ 25 * ε ≤ 10 ^ 25 * ε * cutZ β ^ 5 :=
      le_mul_of_one_le_right (by positivity) hZ5
    linarith
  refine ⟨?_, ?_, ?_⟩
  -- `a = 2 log β + O(log log β)`
  · have := S.hacl
    have e : y.2.2.2.1 - 2 * log β = (y.2.2.2.1 - mAc K K' β ν) + (mAc K K' β ν - 2 * log β) := by
      ring
    rw [e]
    have := abs_add_le (y.2.2.2.1 - mAc K K' β ν) (mAc K K' β ν - 2 * log β)
    linarith
  -- `P_b = βa(1 + O(a⁻¹))`
  · have hPc := S.hPcl
    have hmv : |Pstar y.2.2.2.1 - Pstar (mAc K K' β ν)| ≤
        17 * Pstar (mAc K K' β ν) * |y.2.2.2.1 - mAc K K' β ν| := by
      apply abs_sub_le_of_deriv_Icc (lo := mAc K K' β ν - 1) (hi := mAc K K' β ν + 1)
        (φ' := PstarD)
      · intro t ht
        exact hasDerivAt_Pstar (S.a_pos ht)
      · intro t ht
        have ht0 := S.a_pos ht
        have hPt := (S.hPwin t ht).2
        have hD0 := PstarD_pos ht0
        rw [abs_of_pos hD0]
        unfold PstarD
        have h1t : 1 / (2 * t) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [S.ac_ge, ht.1]
        have hPt0 := Pstar_pos ht0
        have hPc1 : 1 ≤ Pstar (mAc K K' β ν) := by
          have := S.hPc₁; have := S.ac_ge; nlinarith [S.hβ]
        nlinarith
      · exact ⟨by linarith [S.ac_ge], by linarith [S.ac_ge]⟩
      · exact ha
    have hbound : 17 * Pstar (mAc K K' β ν) * |y.2.2.2.1 - mAc K K' β ν| ≤ β := by
      have h1' : 17 * Pstar (mAc K K' β ν) * |y.2.2.2.1 - mAc K K' β ν| ≤
          17 * Pstar (mAc K K' β ν) * (40 * (10 ^ 25 * ε)) :=
        mul_le_mul_of_nonneg_left hac1 (by have := S.Pc_pos; positivity)
      have e : 17 * Pstar (mAc K K' β ν) * (40 * (10 ^ 25 * ε)) =
          680 * 10 ^ 25 * (mAc K K' β ν * cutZ β ^ 2) := by
        rw [hεdef]; field_simp [S.Pc_pos.ne']; ring
      have h7 : cutZ β ^ 3 ≤ cutZ β ^ 7 := pow_le_pow_right₀ S.Z_one (by norm_num)
      have hacZ : mAc K K' β ν * cutZ β ^ 2 ≤ cutZ β ^ 3 := by
        have : mAc K K' β ν ≤ cutZ β := by linarith [S.ac_le]
        have := mul_le_mul_of_nonneg_right this (sq_nonneg (cutZ β))
        nlinarith
      have := S.hbig
      have h70 : (0 : ℝ) ≤ cutZ β ^ 3 := by positivity
      nlinarith
    have hac1' : |y.2.2.2.1 - mAc K K' β ν| ≤ 1 := by linarith
    have e : Pstar y.2.2.2.1 - β * y.2.2.2.1 = (Pstar y.2.2.2.1 - Pstar (mAc K K' β ν)) +
        (Pstar (mAc K K' β ν) - β * mAc K K' β ν) + β * (mAc K K' β ν - y.2.2.2.1) := by ring
    rw [e]
    have t1 := abs_add_le (Pstar y.2.2.2.1 - Pstar (mAc K K' β ν) +
      (Pstar (mAc K K' β ν) - β * mAc K K' β ν)) (β * (mAc K K' β ν - y.2.2.2.1))
    have t2 := abs_add_le (Pstar y.2.2.2.1 - Pstar (mAc K K' β ν))
      (Pstar (mAc K K' β ν) - β * mAc K K' β ν)
    have t3 : |β * (mAc K K' β ν - y.2.2.2.1)| ≤ β := by
      rw [abs_mul, abs_of_pos hb, abs_sub_comm]
      calc β * |y.2.2.2.1 - mAc K K' β ν| ≤ β * 1 := mul_le_mul_of_nonneg_left hac1' hb.le
        _ = β := mul_one β
    linarith
  -- the maximum of the temperature
  · have hμ := I.hμ _ ha _ hz
    have hreg := I.hotBox.reg ha hμ.1 hμ.2 h1 h2
    have hHsol := hotSol_spec hreg
    have hMid := zoneAt_spec hreg
    unfold ZoneOut at hMid
    obtain ⟨-, hMZ1, -, hMZ3, -, hMpt, -, -⟩ := hMid
    obtain ⟨-, haw, hzw, hq, -, -, -, -⟩ := I.cold_point ha hz hθw
    obtain ⟨hCsol, -⟩ := coldSol_spec (hE β hβE ν hν _ _ _ haw hzw hq)
    obtain ⟨-, -, -, -, -, hCcls, -, -, -⟩ := hCsol
    -- the assembled profile at `y` (the zero is unique)
    obtain ⟨y', hy', hG', hode, -⟩ := hA β hβA ν hν
    have hyy : y' = y := (huniq y' ⟨hy', hG'⟩).trans (huniq y ⟨hy, hG⟩).symm
    subst hyy
    -- the interfaces
    have hc := innerC0_bounds
    have hZP : cutZ β + 2 ≤ Pstar y'.2.2.2.1 := by
      have h7 : cutZ β ≤ cutZ β ^ 7 := by
        calc cutZ β = cutZ β ^ 1 := (pow_one _).symm
          _ ≤ cutZ β ^ 7 := pow_le_pow_right₀ S.Z_one (by norm_num)
      have h3 := S.hPc₁
      have hac := S.ac_ge
      have hZ1 := S.Z_one
      have hPc := (S.hPwin _ ha).1
      have hbig := S.hbig
      have h70 : (0 : ℝ) ≤ cutZ β ^ 7 := by positivity
      have h4 : β * 10 ^ 6 ≤ β * mAc K K' β ν := mul_le_mul_of_nonneg_left hac hb.le
      linarith
    have hℓ0 : 0 < aEll β y' := by
      unfold aEll ellZ
      have : (cutZ β + innerC0) / Pstar y'.2.2.2.1 < 1 := by rw [div_lt_one hP]; linarith
      linarith
    have hℓR : aEll β y' < aR β y' := by
      unfold aEll ellZ aR hotR
      have : -(cutZ β + innerC0) / Pstar y'.2.2.2.1 < (cutZ β - innerC0) / Pstar y'.2.2.2.1 :=
        div_lt_div_of_pos_right (by linarith) hP
      rw [neg_div] at this; linarith
    have hηℓ : innerC0 + Pstar y'.2.2.2.1 * (aEll β y' - 1) = -cutZ β := by
      unfold aEll ellZ; field_simp; ring
    have hηR : innerC0 + Pstar y'.2.2.2.1 * (aR β y' - 1) = cutZ β := by
      unfold aR hotR; field_simp; ring
    have hηmem : ∀ ξ ∈ Icc (aEll β y') (aR β y'),
        innerC0 + Pstar y'.2.2.2.1 * (ξ - 1) ∈ Icc (-cutZ β) (cutZ β) := by
      intro ξ hξ
      constructor
      · rw [← hηℓ]
        have := mul_le_mul_of_nonneg_left (sub_le_sub_right hξ.1 1) hP.le; linarith
      · rw [← hηR]
        have := mul_le_mul_of_nonneg_left (sub_le_sub_right hξ.2 1) hP.le; linarith
    obtain ⟨-, -, mR3, -⟩ := match_middle_hot hreg
    -- the temperature on the three regions
    have wcold : ∀ ξ, ξ ≤ aEll β y' → 0 ≤ ξ →
        asmW K K' β ν y' ξ = (cPiece K K' β ν y').2.2.1 ξ := fun ξ h _ => glue3_left h
    have wmid : ∀ ξ, aEll β y' < ξ → ξ ≤ aR β y' →
        asmW K K' β ν y' ξ = log (ν * Pstar y'.2.2.2.1 ^ 2 / 2) -
          (mPiece K β ν y').1 (innerC0 + Pstar y'.2.2.2.1 * (ξ - 1)) +
          (mPiece K β ν y').2.2.1 (innerC0 + Pstar y'.2.2.2.1 * (ξ - 1)) :=
      fun ξ h h' => glue3_mid h h'
    have whot : ∀ ξ ≥ aR β y', asmW K K' β ν y' ξ = (hPiece K β ν y').2.2.1 ξ := by
      intro ξ hξ
      rcases eq_or_lt_of_le hξ with h | h
      · rw [← h, wmid _ hℓR le_rfl]; exact mR3
      · exact glue3_right hℓR.le h
    -- the hot temperature decreases
    have wdec : ∀ ξ ≥ aR β y', asmW K K' β ν y' ξ ≤ asmW K K' β ν y' (aR β y') := by
      intro ξ hξ
      rw [whot ξ hξ, whot _ le_rfl]
      exact hot_w_antitone hreg hHsol le_rfl hξ
    -- the maximum on `[0, R]`
    have hcont : ContinuousOn (asmW K K' β ν y') (Icc 0 (aR β y')) := fun ξ hξ =>
      (hode ξ hξ.1).2.2.1.continuousAt.continuousWithinAt
    obtain ⟨ξm, hξm, hmax⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := aR β y')).exists_isMaxOn
      ⟨0, le_rfl, (hℓ0.trans hℓR).le⟩ hcont
    have hmaxR : asmW K K' β ν y' (aR β y') ≤ asmW K K' β ν y' ξm :=
      hmax ⟨(hℓ0.trans hℓR).le, le_rfl⟩
    refine ⟨ξm, hξm.1, ?_, ?_⟩
    · intro ξ hξ
      rcases le_or_gt ξ (aR β y') with h | h
      · exact hmax ⟨hξ, h⟩
      · exact (wdec ξ h.le).trans hmaxR
    · -- the logarithm of `λ`
      have hl1 : |y'.1 - 1| ≤ 40 * (10 ^ 25 * ε) := hlam1
      have hlog1 : log y'.1 ≤ 40 * (10 ^ 25 * ε) := by
        have := Real.log_le_sub_one_of_pos (by linarith [h1.1] : (0 : ℝ) < y'.1)
        linarith [(abs_le.mp hl1).2]
      have hlog2 : -(2 * (40 * (10 ^ 25 * ε))) ≤ log y'.1 := by
        have h3 := abs_log_one_add_le (x := y'.1 - 1) (by linarith [h1.1])
        rw [show 1 + (y'.1 - 1) = y'.1 by ring] at h3
        have := (abs_le.mp h3).1
        have h4 : 2 * |y'.1 - 1| ≤ 2 * (40 * (10 ^ 25 * ε)) := by linarith
        linarith
      -- the middle bound
      have hK : ∀ η ∈ Icc (-cutZ β) (cutZ β),
          (mPiece K β ν y').2.2.1 η ≤ 2 * log y'.1 + 2 * (3 * 10 ^ 9 + 13) * (32 * ε) := by
        intro η hη
        obtain ⟨-, -, hd, -, -⟩ := hMpt η hη
        have hzE := S.zEps_le ha
        have h3 := (abs_le.mp hd).2
        have h4 : 2 * (3 * 10 ^ 9 + 13) * zEps y'.2.2.2.1 (Pstar y'.2.2.2.1) (cutZ β) ≤
            2 * (3 * 10 ^ 9 + 13) * (32 * ε) :=
          mul_le_mul_of_nonneg_left hzE (by norm_num)
        show (zoneAt 1000 innerC0 β ν y'.2.2.2.1 (mMu K ν y'.2.2.2.1 y'.2.2.1) y'.1 y'.2.1).2.2.1 η ≤ _
        linarith
      -- the value at `R`
      have hwR : asmW K K' β ν y' (aR β y') = log (ν * Pstar y'.2.2.2.1 ^ 2 / 2) -
          hotA β y'.1 y'.2.1 + 2 * log y'.1 := by
        rw [wmid _ hℓR le_rfl, hηR]
        show log (ν * Pstar y'.2.2.2.1 ^ 2 / 2) -
          (zoneAt 1000 innerC0 β ν y'.2.2.2.1 (mMu K ν y'.2.2.2.1 y'.2.2.1) y'.1 y'.2.1).1
            (cutZ β) +
          (zoneAt 1000 innerC0 β ν y'.2.2.2.1 (mMu K ν y'.2.2.2.1 y'.2.2.1) y'.1 y'.2.1).2.2.1
            (cutZ β) = _
        rw [hMZ1, hMZ3]
        rfl
      have hA6 : hotA β y'.1 y'.2.1 ≤ 12 * ε := by
        have hAl := hotA_le S.Z_one h1 h2
        have he := S.hexpA
        have hinv := S.inv_le
        have h3 : 3 / β ^ 3 ≤ 3 / β := by
          apply div_le_div_of_nonneg_left (by norm_num) hb
          calc β = β ^ 1 := (pow_one β).symm
            _ ≤ β ^ 3 := pow_le_pow_right₀ S.hβ (by norm_num)
        have h4 : 3 / β = 3 * (1 / β) := by ring
        linarith
      -- the cold bound
      have hcoldw : ∀ ξ ∈ Icc 0 (aEll β y'), (cPiece K K' β ν y').2.2.1 ξ ≤
          log (ν * Pstar y'.2.2.2.1 ^ 2 / 2) := by
        intro ξ hξ
        obtain ⟨-, hcl⟩ := hCcls ξ hξ
        have hd : 0 ≤ depth y'.2.2.2.1 (ellC innerC0 β y'.2.2.2.1) ξ := depth_nonneg ha0.le hξ
        have h800 : 800 * β * coldQ ν y'.2.2.2.1 (cutZ β * y'.2.2.2.2) ≤ 1 := by
          have := S.βq_le ha hθw
          have hinv := S.inv_le
          have hε1 : ε ≤ 1 / 1000 := by
            have : ε ≤ 10 ^ 25 * ε := le_mul_of_one_le_left hε0.le (by norm_num)
            linarith
          have h3 : 800 * (β * coldQ ν y'.2.2.2.1 (cutZ β * y'.2.2.2.2)) ≤ 800 * (2 * ε) := by
            have := mul_le_mul_of_nonneg_left (this.trans hinv) (by norm_num : (0 : ℝ) ≤ 800)
            linarith
          have e : 800 * β * coldQ ν y'.2.2.2.1 (cutZ β * y'.2.2.2.2) =
              800 * (β * coldQ ν y'.2.2.2.1 (cutZ β * y'.2.2.2.2)) := by ring
          linarith
        have hθ := (abs_le.mp hθw).2
        have hlog : log (ν * Pstar (mAc K K' β ν) ^ 2 / 2) ≤
            log 256 + log (ν * Pstar y'.2.2.2.1 ^ 2 / 2) := by
          rw [← Real.log_mul (by norm_num) (by positivity)]
          apply Real.log_le_log (by have := S.Pc_pos; positivity)
          have hPa := (S.hPwin _ ha).1
          have := S.Pc_pos
          have h16 : Pstar (mAc K K' β ν) ≤ 16 * Pstar y'.2.2.2.1 := by linarith
          have h16' : Pstar (mAc K K' β ν) ^ 2 ≤ 256 * Pstar y'.2.2.2.1 ^ 2 := by nlinarith
          nlinarith
        have hl256 : log 256 ≤ 6 := by
          rw [show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]
          have := Real.log_two_lt_d9
          push_cast; linarith
        unfold mThc at hθ
        have h800' : 800 * β * (exp (cutZ β * y'.2.2.2.2) / (ν * Pstar y'.2.2.2.1 ^ 2)) ≤ 1 :=
          h800
        show (coldSol K K' ν innerC0 β y'.2.2.2.1 y'.2.2.1 (cutZ β * y'.2.2.2.2)).2.2.1 ξ ≤ _
        linarith [hc.1]
      rw [abs_le]
      constructor
      · -- the lower bound from `R`
        have : asmW K K' β ν y' (aR β y') ≥
            log (ν * Pstar y'.2.2.2.1 ^ 2 / 2) - 10 ^ 28 * ε := by
          rw [hwR]; nlinarith
        linarith
      · -- the upper bound
        rcases le_or_gt ξm (aEll β y') with h | h
        · rw [wcold ξm h hξm.1]
          have := hcoldw ξm ⟨hξm.1, h⟩
          nlinarith
        · rw [wmid ξm h hξm.2]
          have hF := (hMpt _ (hηmem ξm ⟨h.le, hξm.2⟩)).1
          have hD := hK _ (hηmem ξm ⟨h.le, hξm.2⟩)
          show log (ν * Pstar y'.2.2.2.1 ^ 2 / 2) -
            (zoneAt 1000 innerC0 β ν y'.2.2.2.1 (mMu K ν y'.2.2.2.1 y'.2.2.1) y'.1 y'.2.1).1
              (innerC0 + Pstar y'.2.2.2.1 * (ξm - 1)) +
            (zoneAt 1000 innerC0 β ν y'.2.2.2.1 (mMu K ν y'.2.2.2.1 y'.2.2.1) y'.1 y'.2.1).2.2.1
              (innerC0 + Pstar y'.2.2.2.1 * (ξm - 1)) - log (ν * Pstar y'.2.2.2.1 ^ 2 / 2) ≤ _
          have hD' : (zoneAt 1000 innerC0 β ν y'.2.2.2.1 (mMu K ν y'.2.2.2.1 y'.2.2.1) y'.1
              y'.2.1).2.2.1 (innerC0 + Pstar y'.2.2.2.1 * (ξm - 1)) ≤
              2 * log y'.1 + 2 * (3 * 10 ^ 9 + 13) * (32 * ε) := hD
          nlinarith


set_option maxHeartbeats 8000000 in
/-- **The Kummer rate** (`assemblev3:mu`, as a function of `(a, z)`): for `a` large and
`|z - c₀| ≤ 1`, `μ_K(a, z) = a√(2a/(πν))e^{-a/(2ν)}(1 + O(a⁻¹))`, with
`|μ_K - a√(2a/(πν))e^{-a/(2ν)}| ≤ (5/a)a√(2a/(πν))e^{-a/(2ν)}` (from
`σ(b) = √(2/π)be^{-b²/2}(1 - b⁻² + O(b⁻⁴))`, `b = ξ_z√(a/ν)`, `|ξ_z - 1| ≤ 1/P`). -/
theorem muK_asymp (hF : ColdFamily K K') :
    ∃ A : ℝ, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ c₀ a z : ℝ, A ≤ a → |z - c₀| ≤ 1 →
      |muK K ν c₀ a z - a * √(2 * a / (π * ν)) * exp (-(a / (2 * ν)))| ≤
        5 / a * (a * √(2 * a / (π * ν)) * exp (-(a / (2 * ν)))) := by
  obtain ⟨Y, Y', hY⟩ := hF.exists_varFamily
  obtain ⟨b₁, hb₁9, hb₁⟩ := hF.large_b_facts hY
  refine ⟨max (4 * b₁ ^ 2) 1000, ?_⟩
  intro ν hν c₀ a z ha hz
  have ha1000 : 1000 ≤ a := le_trans (le_max_right _ _) ha
  have hab : 4 * b₁ ^ 2 ≤ a := le_trans (le_max_left _ _) ha
  have ha0 : 0 < a := by linarith
  have hν0 : 0 < ν := by linarith [hν.1]
  have hν1 := hν.2
  obtain ⟨hP270, -, -⟩ := Pstar_large (by linarith : (400 : ℝ) ≤ a)
  have hP0 : 0 < Pstar a := by nlinarith
  -- the scaled variables
  obtain ⟨t₀, ht₀⟩ : ∃ t, t = √(a / ν) := ⟨_, rfl⟩
  have ht₀0 : 0 < t₀ := by rw [ht₀]; positivity
  have ht₀sq : t₀ ^ 2 = a / ν := by rw [ht₀]; exact Real.sq_sqrt (by positivity)
  have ht₀a : a ≤ t₀ ^ 2 := by rw [ht₀sq, le_div_iff₀ hν0]; nlinarith
  obtain ⟨ξ, hξ⟩ : ∃ x, x = xiM c₀ a z := ⟨_, rfl⟩
  have hξ1 : |ξ - 1| ≤ 1 / Pstar a := by
    rw [hξ]; unfold xiM
    rw [show 1 + (z - c₀) / Pstar a - 1 = (z - c₀) / Pstar a by ring, abs_div,
      abs_of_pos hP0]
    exact div_le_div_of_nonneg_right hz hP0.le
  have hPa : 1 / Pstar a ≤ 1 / (270 * a ^ 2) :=
    one_div_le_one_div_of_le (by positivity) hP270
  have ha2 : 1 / (270 * a ^ 2) ≤ 1 / (270 * a) := by
    apply one_div_le_one_div_of_le (by positivity); nlinarith
  have ha3 : 1 / (270 * a) ≤ 1 / 270000 := by
    apply one_div_le_one_div_of_le (by norm_num); nlinarith
  have hξb := abs_le.mp hξ1
  have hξlo : 99 / 100 ≤ ξ := by linarith
  have hξhi : ξ ≤ 101 / 100 := by linarith
  -- the matching variable `t = ξt₀ ≥ b₁`
  have ht : bM ν c₀ a z = ξ * t₀ := by rw [hξ, ht₀]; rfl
  have hsa : 2 * b₁ ≤ t₀ := by
    have h1 : (2 * b₁) ^ 2 ≤ t₀ ^ 2 := by nlinarith
    nlinarith [abs_le_abs (le_refl (2 * b₁))]
  have htb : b₁ ≤ ξ * t₀ := by nlinarith
  obtain ⟨hσ, -, -, -, -⟩ := hb₁ (ξ * t₀) htb
  set t := ξ * t₀ with htdef
  have ht0 : 0 < t := by positivity
  have htsq : 98 / 100 * a ≤ t ^ 2 := by
    have : t ^ 2 = ξ ^ 2 * t₀ ^ 2 := by rw [htdef]; ring
    rw [this]
    have hξ2 : 98 / 100 ≤ ξ ^ 2 := by nlinarith
    calc 98 / 100 * a ≤ ξ ^ 2 * t₀ ^ 2 := mul_le_mul hξ2 ht₀a ha0.le (by positivity)
      _ = ξ ^ 2 * t₀ ^ 2 := rfl
  -- `μ = aσ(t)`
  have hμ : muK K ν c₀ a z = a * ColdFamily.sigmaOf K t := by
    unfold muK; rw [ht]
  -- `M₀ = a√(2/π)t₀e^{-t₀²/2}`
  set s := √(2 / π) with hsdef
  have hs0 : 0 < s := by rw [hsdef]; positivity
  have hs7 : 7 / 10 ≤ s := by
    rw [hsdef, show (7 / 10 : ℝ) = √((7 / 10) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    apply Real.sqrt_le_sqrt
    rw [le_div_iff₀ Real.pi_pos]; nlinarith [Real.pi_le_four]
  set G₀ := t₀ * exp (-t₀ ^ 2 / 2) with hG₀
  have hG₀0 : 0 < G₀ := by positivity
  have hM0 : a * √(2 * a / (π * ν)) * exp (-(a / (2 * ν))) = a * s * G₀ := by
    rw [hsdef, hG₀, ht₀sq, ht₀]
    have e1 : 2 * a / (π * ν) = 2 / π * (a / ν) := by field_simp
    rw [e1, Real.sqrt_mul (by positivity)]
    have e2 : -(a / (2 * ν)) = -(a / ν) / 2 := by field_simp
    rw [e2]; ring
  rw [hM0, hμ]
  -- `g(t) = rG₀`
  set r := ξ * exp (-((ξ ^ 2 - 1) * t₀ ^ 2 / 2)) with hr
  have hg : t * exp (-t ^ 2 / 2) = r * G₀ := by
    rw [htdef, hr, hG₀, mul_pow, ← mul_assoc]
    have : -(ξ ^ 2 * t₀ ^ 2) / 2 = -((ξ ^ 2 - 1) * t₀ ^ 2 / 2) + -t₀ ^ 2 / 2 := by ring
    rw [this, exp_add]; ring
  -- `|r - 1| ≤ 1/(25a)`
  have hx : |-((ξ ^ 2 - 1) * t₀ ^ 2 / 2)| ≤ 1 / (90 * a) := by
    rw [abs_neg, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < t₀ ^ 2),
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 : |ξ ^ 2 - 1| ≤ 3 / Pstar a := by
      rw [show ξ ^ 2 - 1 = (ξ - 1) * (ξ + 1) by ring, abs_mul]
      have : |ξ + 1| ≤ 3 := by rw [abs_le]; constructor <;> linarith
      calc |ξ - 1| * |ξ + 1| ≤ 1 / Pstar a * 3 :=
            mul_le_mul hξ1 this (abs_nonneg _) (by positivity)
        _ = 3 / Pstar a := by ring
    have h2 : t₀ ^ 2 ≤ 2 * a := by
      rw [ht₀sq, div_le_iff₀ hν0]
      have := mul_le_mul_of_nonneg_left hν.1 ha0.le
      linarith
    have h3 : |ξ ^ 2 - 1| * t₀ ^ 2 ≤ 3 / Pstar a * (2 * a) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have h4 : 3 / Pstar a * (2 * a) ≤ 3 / (270 * a ^ 2) * (2 * a) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity) hP270
    have h5 : 3 / (270 * a ^ 2) * (2 * a) = 2 * (1 / (90 * a)) := by field_simp; ring
    linarith
  have hx1 : |-((ξ ^ 2 - 1) * t₀ ^ 2 / 2)| ≤ 1 := by
    have : 1 / (90 * a) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    linarith
  have hex := Real.abs_exp_sub_one_le hx1
  have hr1 : |r - 1| ≤ 1 / (25 * a) := by
    have e : r - 1 = ξ * (exp (-((ξ ^ 2 - 1) * t₀ ^ 2 / 2)) - 1) + (ξ - 1) := by rw [hr]; ring
    rw [e]
    have h1 := abs_add_le (ξ * (exp (-((ξ ^ 2 - 1) * t₀ ^ 2 / 2)) - 1)) (ξ - 1)
    have h2 : |ξ * (exp (-((ξ ^ 2 - 1) * t₀ ^ 2 / 2)) - 1)| ≤ 101 / 100 * (2 * (1 / (90 * a))) := by
      rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < ξ)]
      exact mul_le_mul hξhi (hex.trans (by linarith)) (abs_nonneg _) (by norm_num)
    have h3 : |ξ - 1| ≤ 1 / (270 * a) := hξ1.trans (hPa.trans ha2)
    have h4 : 101 / 100 * (2 * (1 / (90 * a))) + 1 / (270 * a) ≤ 1 / (25 * a) := by
      rw [show 101 / 100 * (2 * (1 / (90 * a))) + 1 / (270 * a) = (101 / 4500 + 1 / 270) / a by
        field_simp; ring]
      rw [show 1 / (25 * a) = (1 / 25) / a by field_simp]
      exact div_le_div_of_nonneg_right (by norm_num) ha0.le
    linarith
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr2 : r ≤ 2 := by
    have := (abs_le.mp hr1).2
    have : 1 / (25 * a) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    linarith
  -- the expansion
  rw [hg] at hσ
  have hσ' := abs_le.mp hσ
  have key : a * ColdFamily.sigmaOf K t - a * s * G₀ =
      a * s * G₀ * (r * (1 - 1 / t ^ 2) - 1) +
        a * (ColdFamily.sigmaOf K t - s * (r * G₀) * (1 - 1 / t ^ 2)) := by ring
  have e0 : √(2 / π) * t * exp (-t ^ 2 / 2) * (1 - 1 / t ^ 2) = s * (r * G₀) * (1 - 1 / t ^ 2) := by
    rw [← hsdef, mul_assoc s, hg]
  rw [e0] at hσ
  rw [key]
  have t1 := abs_add_le (a * s * G₀ * (r * (1 - 1 / t ^ 2) - 1))
    (a * (ColdFamily.sigmaOf K t - s * (r * G₀) * (1 - 1 / t ^ 2)))
  have hM00 : 0 < a * s * G₀ := by positivity
  have hti : 1 / t ^ 2 ≤ 1 / (98 / 100 * a) := one_div_le_one_div_of_le (by positivity) htsq
  have hti4 : 1 / t ^ 4 ≤ 1 / (98 / 100 * a) ^ 2 := by
    rw [show t ^ 4 = (t ^ 2) ^ 2 by ring]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) htsq 2)
  have b1 : |r * (1 - 1 / t ^ 2) - 1| ≤ 1 / (25 * a) + 2 * (1 / (98 / 100 * a)) := by
    have e : r * (1 - 1 / t ^ 2) - 1 = (r - 1) - r * (1 / t ^ 2) := by ring
    rw [e]
    have h1 := abs_sub (r - 1) (r * (1 / t ^ 2))
    have h2 : |r * (1 / t ^ 2)| ≤ 2 * (1 / (98 / 100 * a)) := by
      rw [abs_of_pos (by positivity)]
      exact mul_le_mul hr2 hti (by positivity) (by norm_num)
    linarith
  have b2 : |a * s * G₀ * (r * (1 - 1 / t ^ 2) - 1)| ≤
      a * s * G₀ * (1 / (25 * a) + 2 * (1 / (98 / 100 * a))) := by
    rw [abs_mul, abs_of_pos hM00]
    exact mul_le_mul_of_nonneg_left b1 hM00.le
  have b3 : |a * (ColdFamily.sigmaOf K t - s * (r * G₀) * (1 - 1 / t ^ 2))| ≤
      a * (40 * (r * G₀) / t ^ 4) := by
    rw [abs_mul, abs_of_pos ha0]
    exact mul_le_mul_of_nonneg_left hσ ha0.le
  have b4 : a * (40 * (r * G₀) / t ^ 4) ≤ a * s * G₀ * (80 / (7 / 10) * (1 / (98 / 100 * a) ^ 2)) := by
    have e : a * (40 * (r * G₀) / t ^ 4) = a * G₀ * (40 * r) * (1 / t ^ 4) := by ring
    rw [e]
    have h1 : 40 * r ≤ 80 := by linarith
    have h2 : a * G₀ * (40 * r) * (1 / t ^ 4) ≤ a * G₀ * 80 * (1 / (98 / 100 * a) ^ 2) := by
      apply mul_le_mul _ hti4 (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : a * G₀ * 80 ≤ a * s * G₀ * (80 / (7 / 10)) := by
      have : 1 ≤ s / (7 / 10) := by rw [le_div_iff₀ (by norm_num)]; linarith
      have e2 : a * s * G₀ * (80 / (7 / 10)) = a * G₀ * 80 * (s / (7 / 10)) := by ring
      rw [e2]
      exact le_mul_of_one_le_right (by positivity) this
    have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ 1 / (98 / 100 * a) ^ 2)
    nlinarith
  have b5 : a * s * G₀ * (1 / (25 * a) + 2 * (1 / (98 / 100 * a))) +
      a * s * G₀ * (80 / (7 / 10) * (1 / (98 / 100 * a) ^ 2)) ≤ 5 / a * (a * s * G₀) := by
    have e : 5 / a * (a * s * G₀) = a * s * G₀ * (5 / a) := by ring
    rw [e, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ hM00.le
    have h1 : 1 / (25 * a) + 2 * (1 / (98 / 100 * a)) = (1 / 25 + 200 / 98) / a := by
      field_simp; ring
    have h2 : 80 / (7 / 10) * (1 / (98 / 100 * a) ^ 2) ≤ 1 / a := by
      rw [show 80 / (7 / 10) * (1 / (98 / 100 * a) ^ 2) = (800 / 7 * (10000 / 9604)) / a * (1 / a) by
        field_simp; ring]
      have : 1 / a ≤ 1 / 1000 := one_div_le_one_div_of_le (by norm_num) ha1000
      have hpos : 0 ≤ (800 / 7 * (10000 / 9604)) / a := by positivity
      calc (800 / 7 * (10000 / 9604)) / a * (1 / a) ≤ (800 / 7 * (10000 / 9604)) / a * (1 / 1000) :=
            mul_le_mul_of_nonneg_left this hpos
        _ ≤ 1 / a := by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) ha0]
            nlinarith
    rw [h1]
    have h3 : (1 / 25 + 200 / 98) / a + 1 / a ≤ 5 / a := by
      rw [← add_div, div_le_div_iff₀ ha0 ha0]; nlinarith
    linarith
  linarith


/-- **The maximum scale** `P = (2e^{max w}/ν)^{1/2}`: `|max w - w_*| ≤ δ ≤ 1` with
`w_* = log(νP_b²/2)` gives `|P/P_b - 1| ≤ δ`. -/
lemma scale_ratio {ν Pb m δ : ℝ} (hν : 0 < ν) (hP : 0 < Pb) (hδ : δ ≤ 1)
    (hm : |m - log (ν * Pb ^ 2 / 2)| ≤ δ) : |√(2 * exp m / ν) / Pb - 1| ≤ δ := by
  have e : √(2 * exp m / ν) = Pb * exp ((m - log (ν * Pb ^ 2 / 2)) / 2) := by
    have h1 : 2 * exp m / ν = (Pb * exp ((m - log (ν * Pb ^ 2 / 2)) / 2)) ^ 2 := by
      rw [mul_pow, ← exp_nat_mul]
      push_cast
      rw [show (2 : ℝ) * ((m - log (ν * Pb ^ 2 / 2)) / 2) = m - log (ν * Pb ^ 2 / 2) by ring,
        exp_sub, exp_log (by positivity)]
      field_simp
    rw [h1, Real.sqrt_sq (by positivity)]
  rw [e, mul_div_assoc, mul_div_cancel₀ _ hP.ne']
  have hx : |(m - log (ν * Pb ^ 2 / 2)) / 2| ≤ 1 := by
    rw [abs_div, abs_two]; linarith
  have := Real.abs_exp_sub_one_le hx
  rw [abs_div, abs_two] at this
  linarith

/-- **`assemblev3:mu` at the matching zero**: `μ = a√(2a/(πν))e^{-a/(2ν)}(1 + O(a⁻¹))`. -/
theorem assembled_mu (hF : ColdFamily K K') :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ y ∈ (matchData K K' β ν).box,
      |mMu K ν y.2.2.2.1 y.2.2.1 -
          y.2.2.2.1 * √(2 * y.2.2.2.1 / (π * ν)) * exp (-(y.2.2.2.1 / (2 * ν)))| ≤
        5 / y.2.2.2.1 *
          (y.2.2.2.1 * √(2 * y.2.2.2.1 / (π * ν)) * exp (-(y.2.2.2.1 / (2 * ν)))) := by
  obtain ⟨A, hA⟩ := muK_asymp hF
  obtain ⟨βI, hI⟩ := input_facts hF
  refine ⟨max βI (exp (A + 1)), ?_⟩
  intro β hβ ν hν y hy
  have I := hI β (le_trans (le_max_left _ _) hβ) ν hν
  have S := I.S
  obtain ⟨-, -, hz, ha, -, -⟩ := I.box_mem hy
  have hlog : A + 1 ≤ log β := by
    have h := le_trans (le_max_right _ _) hβ
    rw [← log_exp (A + 1)]
    exact log_le_log (exp_pos _) h
  have haA : A ≤ y.2.2.2.1 := by linarith [S.hac₁, ha.1]
  exact hA ν hν innerC0 _ _ haA (abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩)

end ThermoBlowup
