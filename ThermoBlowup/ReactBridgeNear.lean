/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# Theorem `reactbridgev5:near` for the constructed family

Fix `H > 0` and the input strip width `K_H = 800(H + 4)`.  For two large profiles of the
constructed family with `|a_s − a_t| ≤ 1` and a measurable column `W = (W_u, W_v)` with finite
reserve norm `‖W‖_{X̃_t²}`, bounded by `S` on the strip
`I_{K_H,t} = {x ≥ 0 : |c₀ + P_t(x − 1)| ≤ K_H log P_t}`, the reaction difference

`H_{t,s}(W) = E_s^{−1/2}[(E_t − E_s)W_u + (E_tf_t − E_sf_s)W_v]`

lies in `X_s = L²(e^{−a_sx²/2}dx)` and

`‖H_{t,s}(W)‖_{X_s} ≤ C₀a_s³δe^{2000P_sδ}(S + ‖√E_tW_u‖_{X_t} + P_t^{−H}‖W‖_{X̃_t²})`,
`δ = |log β_t − log β_s|`

(`reactbridge_near_family`).  The proof integrates the multiplier bounds of
`NearMultipliers.lean`: the fuel entry by the polynomial-depth multiplier and the Gaussian
reserve transfer of Lemma `reactbridgev5:reserve` (`reserve_transfer_family`), the temperature
entry on the strip by the strip length `2(K_H log P_t + 5/4)/P_t` and the weight
`e^{−a_sx²/2} ≤ 12a_t/P_t` there, and off the strip by the reserve norm.
-/
import ThermoBlowup.NearMultipliers

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

/-! ### Two more profile facts -/

/-- `E ≤ 10⁴P_b²` on the half-line. -/
lemma near_E_le (hF : ColdFamily K K') :
    ∃ β₁ : ℝ, ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ x : ℝ, 0 ≤ x →
      exp (asmW K K' β ν (mZero K K' β ν) x) ≤ 10 ^ 4 * Pstar (famA K K' ν β) ^ 2 := by
  obtain ⟨βT, hT⟩ := thermal_shapes hF
  refine ⟨βT, fun β hβ ν hν x hx => ?_⟩
  obtain ⟨ha, hcold, hhot⟩ := hT β hβ ν hν
  have ha' : 50000 ≤ famA K K' ν β := ha
  rcases le_or_gt x 1 with hx1 | hx1
  · have h1 := (hcold x ⟨hx, hx1⟩).2
    have h1' : exp (asmW K K' β ν (mZero K K' β ν) x) ≤
        10 ^ 4 * Pstar (famA K K' ν β) ^ 2 * exp (-depth (famA K K' ν β) 1 x) := h1
    have hd0 : 0 ≤ depth (famA K K' ν β) 1 x := depth_nonneg (by linarith) ⟨hx, hx1⟩
    have h2 : exp (-depth (famA K K' ν β) 1 x) ≤ 1 := by rw [exp_le_one_iff]; linarith
    have h3 : 10 ^ 4 * Pstar (famA K K' ν β) ^ 2 * exp (-depth (famA K K' ν β) 1 x) ≤
        10 ^ 4 * Pstar (famA K K' ν β) ^ 2 * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  · have h1 := (hhot x hx1.le).2
    have h1' : exp (asmW K K' β ν (mZero K K' β ν) x) ≤
        24 * Pstar (famA K K' ν β) ^ 2 / (1 + x) ^ 2 := h1
    have h2 : 24 * Pstar (famA K K' ν β) ^ 2 / (1 + x) ^ 2 ≤ 24 * Pstar (famA K K' ν β) ^ 2 :=
      div_le_self (by positivity) (one_le_pow₀ (by linarith))
    have h3 : (0 : ℝ) ≤ Pstar (famA K K' ν β) ^ 2 := sq_nonneg _
    linarith

/-- The profile functions are continuous on the half-line. -/
lemma near_continuousOn (hF : ColdFamily K K') :
    ∃ β₁ : ℝ, ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      ContinuousOn (fun x => asmW K K' β ν (mZero K K' β ν) x) (Ici 0) ∧
      ContinuousOn (fun x => asmF K K' β ν (mZero K K' β ν) x) (Ici 0) := by
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hA⟩ := asm_facts hF
  refine ⟨max βZ βA, fun β hβ ν hν => ?_⟩
  obtain ⟨hy, hy0⟩ := hZ β (le_trans (le_max_left _ _) hβ) ν hν
  have FA := hA β (le_trans (le_max_right _ _) hβ) ν hν _ hy hy0
  exact ⟨fun ξ hξ => (FA.ode ξ hξ).2.2.1.continuousAt.continuousWithinAt,
    fun ξ hξ => (FA.ode ξ hξ).1.continuousAt.continuousWithinAt⟩

/-! ### Theorem `reactbridgev5:near` for the constructed family -/

set_option maxHeartbeats 12800000 in
/-- **Theorem `reactbridgev5:near` (nearby unknown-field reaction difference) for the constructed
family.**  Fix `H > 0` and put `K_H = 800(H + 4)`.  For every sufficiently large pair with
`|a_s − a_t| ≤ 1` (uniformly in `ν ∈ [1/2, 1]`) and every measurable column `W = (W_u, W_v)`
in the reserve space `X̃_t²` whose temperature entry is bounded by `S` on the input strip
`I_{K_H,t} = {x ≥ 0 : |c₀ + P_t(x − 1)| ≤ K_H log P_t}`,

`H_{t,s}(W) = E_s^{−1/2}[(E_t − E_s)W_u + (E_tf_t − E_sf_s)W_v]`

belongs to `X_s` and

`‖H_{t,s}(W)‖_{X_s} ≤ C₀a_s³·δ·e^{2000P_sδ}·(S + ‖√E_tW_u‖_{X_t} + P_t^{−H}‖W‖_{X̃_t²})`,

`δ = |log β_t − log β_s|`.  There is no sign assumption on `W` and no equation for `W`. -/
theorem reactbridge_near_family (hF : ColdFamily K K') {H : ℝ} (hH : 0 < H) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∃ β₁ : ℝ, 1 ≤ β₁ ∧ ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ βs βt : ℝ,
      β₁ ≤ βs → β₁ ≤ βt → |famA K K' ν βs - famA K K' ν βt| ≤ 1 →
      ∀ Wu Wv : ℝ → ℝ, Measurable Wu → Measurable Wv →
      IntegrableOn (fun x => Wu x ^ 2 * gw (famA K K' ν βt / 2) x) (Ioi 0) →
      IntegrableOn (fun x => Wv x ^ 2 * gw (famA K K' ν βt / 2) x) (Ioi 0) →
      ∀ S : ℝ, 0 ≤ S →
      (∀ x, 0 ≤ x → |innerC0 + Pstar (famA K K' ν βt) * (x - 1)| ≤
          800 * (H + 4) * log (Pstar (famA K K' ν βt)) → |Wv x| ≤ S) →
      IntegrableOn (fun x => ((√(exp (asmW K K' βs ν (mZero K K' βs ν) x)))⁻¹ * ((exp (asmW K K' βt ν (mZero K K' βt ν) x) - exp (asmW K K' βs ν (mZero K K' βs ν) x)) * Wu x + (exp (asmW K K' βt ν (mZero K K' βt ν) x) * asmF K K' βt ν (mZero K K' βt ν) x - exp (asmW K K' βs ν (mZero K K' βs ν) x) * asmF K K' βs ν (mZero K K' βs ν) x) * Wv x)) ^ 2 * gw (famA K K' ν βs) x) (Ioi 0) ∧
      √(∫ x in Ioi 0, ((√(exp (asmW K K' βs ν (mZero K K' βs ν) x)))⁻¹ * ((exp (asmW K K' βt ν (mZero K K' βt ν) x) - exp (asmW K K' βs ν (mZero K K' βs ν) x)) * Wu x + (exp (asmW K K' βt ν (mZero K K' βt ν) x) * asmF K K' βt ν (mZero K K' βt ν) x - exp (asmW K K' βs ν (mZero K K' βs ν) x) * asmF K K' βs ν (mZero K K' βs ν) x) * Wv x)) ^ 2 * gw (famA K K' ν βs) x) ≤
        C₀ * famA K K' ν βs ^ 3 * |log βt - log βs| *
          exp (2000 * Pstar (famA K K' ν βs) * |log βt - log βs|) *
          (S + √(∫ x in Ioi 0, exp (asmW K K' βt ν (mZero K K' βt ν) x) * Wu x ^ 2 * gw (famA K K' ν βt) x) +
            Pstar (famA K K' ν βt) ^ (-H) *
              √((∫ x in Ioi 0, Wu x ^ 2 * gw (famA K K' ν βt / 2) x) +
                ∫ x in Ioi 0, Wv x ^ 2 * gw (famA K K' ν βt / 2) x)) := by
  obtain ⟨βMu, hβMu, hMu⟩ := near_fuel_multiplier hF hH
  obtain ⟨CS, hCS, βMv, hβMv, hMv⟩ := near_temp_multiplier hF hH
  obtain ⟨βRT, hRT⟩ := reserve_transfer_family hF hH
  obtain ⟨βC, hC⟩ := cold_facts hF (Kc := 7) le_rfl
  obtain ⟨βE, hEle⟩ := near_E_le hF
  obtain ⟨βK, hcont⟩ := near_continuousOn hF
  obtain ⟨Kw, hKw⟩ : ∃ Kw : ℝ, Kw = 800 * (H + 4) := ⟨_, rfl⟩
  have hKw0 : 0 ≤ Kw := by rw [hKw]; positivity
  obtain ⟨nH, hnH⟩ : ∃ nH : ℝ, nH = 1 + 4 * (H + 2) * (1 + |log 4|) := ⟨_, rfl⟩
  have hnH0 : 0 ≤ nH := by rw [hnH]; positivity
  obtain ⟨gS, hgS⟩ : ∃ gS : ℝ, gS = (13 + 8 * Kw) * (3 * CS) := ⟨_, rfl⟩
  have hgS0 : 0 ≤ gS := by rw [hgS]; positivity
  obtain ⟨eR, heR⟩ : ∃ eR : ℝ, eR = exp (reserveRadius H ^ 2 / 4) := ⟨_, rfl⟩
  have heR1 : 1 ≤ eR := by rw [heR]; exact Real.one_le_exp (by positivity)
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = 4 * 6400 ^ 2 * nH ^ 2 * eR ^ 2 + 4 * 6400 ^ 2 +
      48 * (Kw + 1) * (1020000 * gS) ^ 2 + 1 := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  refine ⟨8 * √C₁, by positivity,
    max (max βMu βMv) (max (max βRT βC) (max (max βE βK) (exp (1536 * (Kw + 2))))),
    le_trans hβMu (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro ν hν βs βt hs ht hast Wu Wv hWu hWv hIu hIv S hS0 hS
  have hm1 := le_max_left (max βMu βMv) (max (max βRT βC) (max (max βE βK) (exp (1536 * (Kw + 2)))))
  have hm2 := le_max_right (max βMu βMv) (max (max βRT βC) (max (max βE βK) (exp (1536 * (Kw + 2)))))
  have hm3 := le_max_right (max βRT βC) (max (max βE βK) (exp (1536 * (Kw + 2))))
  have hm4 := le_max_left (max βRT βC) (max (max βE βK) (exp (1536 * (Kw + 2))))
  have hsMu : βMu ≤ βs := le_trans (le_trans (le_max_left _ _) hm1) hs
  have htMu : βMu ≤ βt := le_trans (le_trans (le_max_left _ _) hm1) ht
  have hsMv : βMv ≤ βs := le_trans (le_trans (le_max_right _ _) hm1) hs
  have htMv : βMv ≤ βt := le_trans (le_trans (le_max_right _ _) hm1) ht
  have hsRT : βRT ≤ βs := le_trans (le_trans (le_trans (le_max_left _ _) hm4) hm2) hs
  have htRT : βRT ≤ βt := le_trans (le_trans (le_trans (le_max_left _ _) hm4) hm2) ht
  have hsC : βC ≤ βs := le_trans (le_trans (le_trans (le_max_right _ _) hm4) hm2) hs
  have htC : βC ≤ βt := le_trans (le_trans (le_trans (le_max_right _ _) hm4) hm2) ht
  have htE : βE ≤ βt :=
    le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm3) hm2) ht
  have hsK : βK ≤ βs :=
    le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm3) hm2) hs
  have htK : βK ≤ βt :=
    le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm3) hm2) ht
  have hte : exp (1536 * (Kw + 2)) ≤ βt :=
    le_trans (le_trans (le_trans (le_max_right _ _) hm3) hm2) ht
  have cft := hC βt htC ν hν
  have cfs := hC βs hsC ν hν
  obtain ⟨hcWt, hcFt⟩ := hcont βt htK ν hν
  obtain ⟨hcWs, hcFs⟩ := hcont βs hsK ν hν
  -- names
  obtain ⟨at', hat⟩ : ∃ at' : ℝ, at' = famA K K' ν βt := ⟨_, rfl⟩
  obtain ⟨as, has⟩ : ∃ as : ℝ, as = famA K K' ν βs := ⟨_, rfl⟩
  obtain ⟨Pt, hPt⟩ : ∃ Pt : ℝ, Pt = Pstar (famA K K' ν βt) := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = |log βt - log βs| := ⟨_, rfl⟩
  obtain ⟨eM, heM⟩ : ∃ eM : ℝ, eM = exp (2000 * Pstar (famA K K' ν βs) * δ) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = δ * eM := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = Pt ^ (-H) := ⟨_, rfl⟩
  obtain ⟨q1, hq1⟩ : ∃ q1 : ℝ, q1 = Pt ^ (-(H + 1)) := ⟨_, rfl⟩
  obtain ⟨NH, hNH⟩ : ∃ NH : ℝ, NH = 1 + 4 * (H + 2) * (at' + |log 4|) := ⟨_, rfl⟩
  obtain ⟨GS, hGS⟩ : ∃ GS : ℝ, GS = (13 + 8 * Kw * at') * (CS * (at' + 2)) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Kw * log Pt := ⟨_, rfl⟩
  have hc := innerC0_bounds
  have hat50 : 50000 ≤ at' := by rw [hat]; exact cft.ha
  have has50 : 50000 ≤ as := by rw [has]; exact cfs.ha
  have hat0 : 0 < at' := by linarith
  have hPt8 : 10 ^ 8 ≤ Pt := by rw [hPt]; exact cft.hPb
  have hPt0 : 0 < Pt := by linarith
  have hlogPt : log Pt ≤ at' := by rw [hPt, hat]; exact cft.hlogP
  have hLt : 10 ^ 6 ≤ log Pt := by
    have h1 : log βt ≤ log Pt := by
      rw [hPt]; exact Real.log_le_log (by linarith [cft.hβ]) cft.hPβ
    linarith [cft.hlogβ]
  have hdiff : |as - at'| ≤ 1 := by rw [has, hat]; exact hast
  have hup : Pt ≤ 4 * √at' * exp (at' / 2) := by
    rw [hPt, hat]; exact (Pstar_bounds (by linarith [cft.ha])).2
  have hp4 : at' ^ 4 / 384 ≤ Pt := by rw [hPt, hat]; exact Pstar_ge_pow4 (by linarith [cft.ha])
  have hatK : 1536 * (Kw + 2) ≤ at' := by
    have h1 : 1536 * (Kw + 2) ≤ log βt := by
      have := Real.log_le_log (exp_pos _) hte
      rwa [Real.log_exp] at this
    have h2 : log βt ≤ at' := by rw [hat]; exact cft.hloga
    linarith
  have hL0 : 0 ≤ L := by rw [hL]; exact mul_nonneg hKw0 (by linarith)
  have hLat : L + 5 / 4 ≤ (Kw + 1) * at' := by
    rw [hL]
    have := mul_le_mul_of_nonneg_left hlogPt hKw0
    linarith
  have hsmall : 2 * (at' + 1) * (L + 5 / 4) ≤ Pt := by
    have h1 : 2 * (at' + 1) * (L + 5 / 4) ≤ 2 * (2 * at') * ((Kw + 1) * at') :=
      mul_le_mul (by linarith) hLat (by linarith) (by linarith)
    have h2 : 1536 * (Kw + 2) * (at' * at') ≤ at' * (at' * at') :=
      mul_le_mul_of_nonneg_right hatK (by positivity)
    have h3 : 0 ≤ at' * (at' * at') * (at' - 1) := mul_nonneg (by positivity) (by linarith)
    have h4 : 0 ≤ at' * at' := by positivity
    nlinarith
  have hδ0 : 0 ≤ δ := by rw [hδ]; exact abs_nonneg _
  have heM0 : 0 < eM := by rw [heM]; exact exp_pos _
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hq0 : 0 ≤ q := by rw [hq]; exact Real.rpow_nonneg hPt0.le _
  have hq10 : 0 ≤ q1 := by rw [hq1]; exact Real.rpow_nonneg hPt0.le _
  have hq1q : q1 * Pt = q := by
    rw [hq1, hq, show -(H + 1) = -H - 1 by ring, Real.rpow_sub_one hPt0.ne']
    field_simp
  have hNH0 : 0 ≤ NH := by
    rw [hNH]
    have : 0 ≤ 4 * (H + 2) * (at' + |log 4|) := by positivity
    linarith
  have hGS0 : 0 ≤ GS := by rw [hGS]; positivity
  -- restated hypotheses
  have hIu' : IntegrableOn (fun x => Wu x ^ 2 * gw (at' / 2) x) (Ioi 0) := by rw [hat]; exact hIu
  have hIv' : IntegrableOn (fun x => Wv x ^ 2 * gw (at' / 2) x) (Ioi 0) := by rw [hat]; exact hIv
  have hS' : ∀ x, 0 ≤ x → |innerC0 + Pt * (x - 1)| ≤ L → |Wv x| ≤ S := by
    intro x hx h
    apply hS x hx
    rw [← hPt, ← hKw, ← hL]; exact h
  -- measurability on the half-line
  have hEs_c : ContinuousOn (fun x => exp (asmW K K' βs ν (mZero K K' βs ν) x)) (Ici 0) := continuous_exp.comp_continuousOn hcWs
  have hEt_c : ContinuousOn (fun x => exp (asmW K K' βt ν (mZero K K' βt ν) x)) (Ici 0) := continuous_exp.comp_continuousOn hcWt
  have mEt : AEStronglyMeasurable (fun x => exp (asmW K K' βt ν (mZero K K' βt ν) x)) (volume.restrict (Ioi 0)) :=
    (hEt_c.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have mu : AEStronglyMeasurable Wu (volume.restrict (Ioi 0)) := hWu.aestronglyMeasurable
  have mv : AEStronglyMeasurable Wv (volume.restrict (Ioi 0)) := hWv.aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (fun x => ((√(exp (asmW K K' βs ν (mZero K K' βs ν) x)))⁻¹ * ((exp (asmW K K' βt ν (mZero K K' βt ν) x) - exp (asmW K K' βs ν (mZero K K' βs ν) x)) * Wu x + (exp (asmW K K' βt ν (mZero K K' βt ν) x) * asmF K K' βt ν (mZero K K' βt ν) x - exp (asmW K K' βs ν (mZero K K' βs ν) x) * asmF K K' βs ν (mZero K K' βs ν) x) * Wv x)) ^ 2 * gw as x) (volume.restrict (Ioi 0)) := by
    have hrs_c : ContinuousOn (fun x => (√(exp (asmW K K' βs ν (mZero K K' βs ν) x)))⁻¹) (Ici 0) :=
      (Real.continuous_sqrt.comp_continuousOn hEs_c).inv₀
        (fun x _ => (Real.sqrt_pos.mpr (exp_pos _)).ne')
    have hcu : ContinuousOn (fun x => exp (asmW K K' βt ν (mZero K K' βt ν) x) - exp (asmW K K' βs ν (mZero K K' βs ν) x)) (Ici 0) := hEt_c.sub hEs_c
    have hcv : ContinuousOn (fun x => exp (asmW K K' βt ν (mZero K K' βt ν) x) * asmF K K' βt ν (mZero K K' βt ν) x - exp (asmW K K' βs ν (mZero K K' βs ν) x) * asmF K K' βs ν (mZero K K' βs ν) x) (Ici 0) :=
      (hEt_c.mul hcFt).sub (hEs_c.mul hcFs)
    have m1 := (hrs_c.mono Ioi_subset_Ici_self).aestronglyMeasurable (μ := volume) measurableSet_Ioi
    have m2 := (hcu.mono Ioi_subset_Ici_self).aestronglyMeasurable (μ := volume) measurableSet_Ioi
    have m3 := (hcv.mono Ioi_subset_Ici_self).aestronglyMeasurable (μ := volume) measurableSet_Ioi
    have mg : AEStronglyMeasurable (gw as) (volume.restrict (Ioi 0)) :=
      (continuous_gw as).aestronglyMeasurable
    exact ((m1.mul ((m2.mul mu).add (m3.mul mv))).pow 2).mul mg
  -- `√E_t W_u ∈ X_t`
  have hIt : IntegrableOn (fun x => exp (asmW K K' βt ν (mZero K K' βt ν) x) * Wu x ^ 2 * gw at' x) (Ioi 0) := by
    have hdom : IntegrableOn (fun x => (10 ^ 4 * Pt ^ 2) * (Wu x ^ 2 * gw (at' / 2) x)) (Ioi 0) :=
      Integrable.const_mul hIu' _
    have mg : AEStronglyMeasurable (gw at') (volume.restrict (Ioi 0)) :=
      (continuous_gw at').aestronglyMeasurable
    refine Integrable.mono' hdom ((mEt.mul (mu.pow 2)).mul mg) ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine ae_of_all _ fun x hx => ?_
    have hx0 : (0 : ℝ) ≤ x := le_of_lt hx
    have h1 := hEle βt htE ν hν x hx0
    rw [← hPt] at h1
    have h2 : gw at' x ≤ gw (at' / 2) x := gw_le_gw_half (by linarith) (by simp) x
    have h3 : 0 ≤ exp (asmW K K' βt ν (mZero K K' βt ν) x) * Wu x ^ 2 * gw at' x :=
      mul_nonneg (mul_nonneg (exp_pos _).le (sq_nonneg _)) (gw_pos _ _).le
    rw [Real.norm_of_nonneg h3]
    calc exp (asmW K K' βt ν (mZero K K' βt ν) x) * Wu x ^ 2 * gw at' x
        ≤ (10 ^ 4 * Pt ^ 2) * Wu x ^ 2 * gw (at' / 2) x :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)) h2 (gw_pos _ _).le
            (by positivity)
      _ = (10 ^ 4 * Pt ^ 2) * (Wu x ^ 2 * gw (at' / 2) x) := by ring
  -- the Gaussian reserve transfer
  have hRT' : IntegrableOn (fun x => exp (asmW K K' βt ν (mZero K K' βt ν) x) * Wu x ^ 2 * gw as x) (Ioi 0) ∧
      √(∫ x in Ioi 0, exp (asmW K K' βt ν (mZero K K' βt ν) x) * Wu x ^ 2 * gw as x) ≤
        eR * √(∫ x in Ioi 0, exp (asmW K K' βt ν (mZero K K' βt ν) x) * Wu x ^ 2 * gw at' x) +
          q * √(∫ x in Ioi 0, Wu x ^ 2 * gw (at' / 2) x) := by
    have hIt2 : IntegrableOn (fun x => exp (asmW K K' βt ν (mZero K K' βt ν) x) * Wu x ^ 2 * gw (famA K K' ν βt) x) (Ioi 0) := by
      rw [← hat]; exact hIt
    have := hRT ν hν βs βt hsRT htRT hast hWu hIt2 hIu
    rw [has, hat, heR, hq, hPt]; exact this
  obtain ⟨hF1, hI1⟩ := hRT'
  -- the strip interval
  obtain ⟨lo, hlo⟩ : ∃ lo : ℝ, lo = 1 - (L + 5 / 4) / Pt := ⟨_, rfl⟩
  obtain ⟨hi, hhi⟩ : ∃ hi : ℝ, hi = 1 + (L + 5 / 4) / Pt := ⟨_, rfl⟩
  have hLP0 : 0 ≤ (L + 5 / 4) / Pt := div_nonneg (by linarith) hPt0.le
  have hlh : lo ≤ hi := by rw [hlo, hhi]; linarith
  obtain ⟨k₃, hk₃⟩ : ∃ k₃ : ℝ, k₃ = 24 * (1020000 * GS) ^ 2 * at' * Pt * A ^ 2 * S ^ 2 := ⟨_, rfl⟩
  have hk₃0 : 0 ≤ k₃ := by rw [hk₃]; positivity
  -- the pointwise bound
  have hpt : ∀ x, 0 < x → 0 ≤ ((√(exp (asmW K K' βs ν (mZero K K' βs ν) x)))⁻¹ * ((exp (asmW K K' βt ν (mZero K K' βt ν) x) - exp (asmW K K' βs ν (mZero K K' βs ν) x)) * Wu x + (exp (asmW K K' βt ν (mZero K K' βt ν) x) * asmF K K' βt ν (mZero K K' βt ν) x - exp (asmW K K' βs ν (mZero K K' βs ν) x) * asmF K K' βs ν (mZero K K' βs ν) x) * Wv x)) ^ 2 * gw as x ∧ ((√(exp (asmW K K' βs ν (mZero K K' βs ν) x)))⁻¹ * ((exp (asmW K K' βt ν (mZero K K' βt ν) x) - exp (asmW K K' βs ν (mZero K K' βs ν) x)) * Wu x + (exp (asmW K K' βt ν (mZero K K' βt ν) x) * asmF K K' βt ν (mZero K K' βt ν) x - exp (asmW K K' βs ν (mZero K K' βs ν) x) * asmF K K' βs ν (mZero K K' βs ν) x) * Wv x)) ^ 2 * gw as x ≤
      (4 * (6400 * at') ^ 2 * A ^ 2 * NH ^ 2) * (exp (asmW K K' βt ν (mZero K K' βt ν) x) * Wu x ^ 2 * gw as x) +
        (4 * (6400 * at') ^ 2 * A ^ 2 * q ^ 2) * (Wu x ^ 2 * gw (at' / 2) x) +
        k₃ * (Icc lo hi).indicator (fun _ : ℝ => (1 : ℝ)) x +
        (A ^ 2 * q ^ 2) * (Wv x ^ 2 * gw (at' / 2) x) := by
    intro x hx
    have hx0 : (0 : ℝ) ≤ x := le_of_lt hx
    refine ⟨mul_nonneg (sq_nonneg _) (gw_pos _ _).le, ?_⟩
    have hdE := hMu ν hν βs βt hsMu htMu hast x hx0
    rw [← hδ, ← heM, ← hA, ← hPt, ← hq, ← hat, ← hNH] at hdE
    have hMvx := hMv ν hν βs βt hsMv htMv hast x hx0
    rw [← hδ, ← heM, ← hA, ← hPt, ← hq1, ← hat, ← hKw, ← hL, ← hGS] at hMvx
    obtain ⟨hMv1, hMv2⟩ := hMvx
    obtain ⟨Es, hEs⟩ : ∃ Es : ℝ, Es = exp (asmW K K' βs ν (mZero K K' βs ν) x) := ⟨_, rfl⟩
    obtain ⟨Et, hEt⟩ : ∃ Et : ℝ, Et = exp (asmW K K' βt ν (mZero K K' βt ν) x) := ⟨_, rfl⟩
    obtain ⟨fs, hfs⟩ : ∃ fs : ℝ, fs = asmF K K' βs ν (mZero K K' βs ν) x := ⟨_, rfl⟩
    obtain ⟨ft, hft⟩ : ∃ ft : ℝ, ft = asmF K K' βt ν (mZero K K' βt ν) x := ⟨_, rfl⟩
    rw [← hEs, ← hEt] at hdE hMv1 hMv2 ⊢
    rw [← hfs, ← hft] at hMv1 hMv2 ⊢
    have hEs0 : 0 < Es := by rw [hEs]; exact exp_pos _
    have hEt0 : 0 < Et := by rw [hEt]; exact exp_pos _
    have hgs0 : 0 ≤ gw as x := (gw_pos _ _).le
    have hgh : gw as x ≤ gw (at' / 2) x := gw_le_gw_half (by linarith) hdiff x
    have hind0 : 0 ≤ (Icc lo hi).indicator (fun _ : ℝ => (1 : ℝ)) x :=
      indicator_nonneg (fun _ _ => zero_le_one) x
    have hF40 : 0 ≤ (A ^ 2 * q ^ 2) * (Wv x ^ 2 * gw (at' / 2) x) :=
      mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (gw_pos _ _).le)
    by_cases hstr : |innerC0 + Pt * (x - 1)| ≤ L
    · -- on the strip
      have hdR := hMv1 hstr
      have hpa := near_pointwise_arith (u := Wu x) (v := Wv x) (gs := gw as x)
        (gh := gw (at' / 2) x) hEs0 hEt0 hA0 (by positivity : (0 : ℝ) ≤ 6400 * at') hNH0 hq0
        (by positivity : (0 : ℝ) ≤ 1020000 * GS * Pt) hgs0 hgh hdE hdR
      have hv : Wv x ^ 2 ≤ S ^ 2 := by
        have := hS' x hx0 hstr
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
      have hg12 : gw as x ≤ 12 * at' / Pt :=
        gw_strip_le (by linarith) hdiff hPt0 hup hsmall hstr
      have hmem : x ∈ Icc lo hi := by
        have h1 := abs_le.mp hstr
        have h2 : Pt * (x - 1) ≤ L + 5 / 4 := by linarith [hc.1]
        have h3 : -(L + 5 / 4) ≤ Pt * (x - 1) := by linarith [hc.2]
        rw [hlo, hhi]
        constructor
        · have : -((L + 5 / 4) / Pt) ≤ x - 1 := by
            rw [← neg_div, div_le_iff₀ hPt0]; linarith
          linarith
        · have : x - 1 ≤ (L + 5 / 4) / Pt := by
            rw [le_div_iff₀ hPt0]; linarith
          linarith
      rw [indicator_of_mem hmem]
      have h4 : 2 * (1020000 * GS * Pt) ^ 2 * A ^ 2 * (Wv x ^ 2 * gw as x) ≤ k₃ * 1 := by
        have h5 : Wv x ^ 2 * gw as x ≤ S ^ 2 * (12 * at' / Pt) :=
          mul_le_mul hv hg12 hgs0 (sq_nonneg _)
        have h6 : 2 * (1020000 * GS * Pt) ^ 2 * A ^ 2 * (Wv x ^ 2 * gw as x) ≤
            2 * (1020000 * GS * Pt) ^ 2 * A ^ 2 * (S ^ 2 * (12 * at' / Pt)) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
        have e : 2 * (1020000 * GS * Pt) ^ 2 * A ^ 2 * (S ^ 2 * (12 * at' / Pt)) = k₃ * 1 := by
          rw [hk₃]; field_simp; ring
        linarith
      linarith
    · -- off the strip
      have hdR := hMv2 hstr
      have hpa := near_pointwise_arith (u := Wu x) (v := Wv x) (gs := gw as x)
        (gh := gw (at' / 2) x) hEs0 hEt0 hA0 (by positivity : (0 : ℝ) ≤ 6400 * at') hNH0 hq0
        (by positivity : (0 : ℝ) ≤ 10200 * (q1 * (1 + x))) hgs0 hgh hdE hdR
      have hg2 : (1 + x) ^ 2 * gw as x ≤ 2 * gw (at' / 2) x :=
        gw_poly_le_gw_half (by linarith) hdiff x
      have h4 : 2 * (10200 * (q1 * (1 + x))) ^ 2 * A ^ 2 * (Wv x ^ 2 * gw as x) ≤
          (A ^ 2 * q ^ 2) * (Wv x ^ 2 * gw (at' / 2) x) := by
        have e : 2 * (10200 * (q1 * (1 + x))) ^ 2 * A ^ 2 * (Wv x ^ 2 * gw as x)
            = 2 * 10200 ^ 2 * q1 ^ 2 * A ^ 2 * Wv x ^ 2 * ((1 + x) ^ 2 * gw as x) := by ring
        have h5 : 2 * 10200 ^ 2 * q1 ^ 2 * A ^ 2 * Wv x ^ 2 * ((1 + x) ^ 2 * gw as x) ≤
            2 * 10200 ^ 2 * q1 ^ 2 * A ^ 2 * Wv x ^ 2 * (2 * gw (at' / 2) x) :=
          mul_le_mul_of_nonneg_left hg2 (by positivity)
        have h6 : (20400 * q1) ^ 2 ≤ q ^ 2 := by
          apply pow_le_pow_left₀ (by positivity)
          rw [← hq1q]
          have := mul_le_mul_of_nonneg_left (by linarith : (20400 : ℝ) ≤ Pt) hq10
          linarith
        have h7 : (20400 * q1) ^ 2 * (A ^ 2 * (Wv x ^ 2 * gw (at' / 2) x)) ≤
            q ^ 2 * (A ^ 2 * (Wv x ^ 2 * gw (at' / 2) x)) :=
          mul_le_mul_of_nonneg_right h6
            (mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (gw_pos _ _).le))
        have e2 : 2 * 10200 ^ 2 * q1 ^ 2 * A ^ 2 * Wv x ^ 2 * (2 * gw (at' / 2) x)
            = (20400 * q1) ^ 2 * (A ^ 2 * (Wv x ^ 2 * gw (at' / 2) x)) := by ring
        have e3 : q ^ 2 * (A ^ 2 * (Wv x ^ 2 * gw (at' / 2) x))
            = (A ^ 2 * q ^ 2) * (Wv x ^ 2 * gw (at' / 2) x) := by ring
        linarith
      have h8 : 0 ≤ k₃ * (Icc lo hi).indicator (fun _ : ℝ => (1 : ℝ)) x := mul_nonneg hk₃0 hind0
      linarith
  -- integration
  obtain ⟨hHint, hHle⟩ := near_integrate hlh hk₃0 hF1 hIu' hIv' hmeas hpt
  refine ⟨by rw [← has]; exact hHint, ?_⟩
  rw [← hδ, ← heM, ← hPt, ← hq, ← has, ← hat]
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = ∫ x in Ioi 0, ((√(exp (asmW K K' βs ν (mZero K K' βs ν) x)))⁻¹ * ((exp (asmW K K' βt ν (mZero K K' βt ν) x) - exp (asmW K K' βs ν (mZero K K' βs ν) x)) * Wu x + (exp (asmW K K' βt ν (mZero K K' βt ν) x) * asmF K K' βt ν (mZero K K' βt ν) x - exp (asmW K K' βs ν (mZero K K' βs ν) x) * asmF K K' βs ν (mZero K K' βs ν) x) * Wv x)) ^ 2 * gw as x := ⟨_, rfl⟩
  obtain ⟨I₁, hI₁⟩ : ∃ I₁ : ℝ, I₁ = ∫ x in Ioi 0, exp (asmW K K' βt ν (mZero K K' βt ν) x) * Wu x ^ 2 * gw as x := ⟨_, rfl⟩
  obtain ⟨X2, hX2⟩ : ∃ X2 : ℝ, X2 = ∫ x in Ioi 0, exp (asmW K K' βt ν (mZero K K' βt ν) x) * Wu x ^ 2 * gw at' x := ⟨_, rfl⟩
  obtain ⟨Ju, hJu⟩ : ∃ Ju : ℝ, Ju = ∫ x in Ioi 0, Wu x ^ 2 * gw (at' / 2) x := ⟨_, rfl⟩
  obtain ⟨Jv, hJv⟩ : ∃ Jv : ℝ, Jv = ∫ x in Ioi 0, Wv x ^ 2 * gw (at' / 2) x := ⟨_, rfl⟩
  rw [← hI, ← hI₁, ← hJu, ← hJv] at hHle
  rw [← hI₁, ← hX2, ← hJu] at hI1
  rw [← hI, ← hX2, ← hJu, ← hJv]
  have hI₁0 : 0 ≤ I₁ := by
    rw [hI₁]
    exact setIntegral_nonneg measurableSet_Ioi fun x _ =>
      mul_nonneg (mul_nonneg (exp_pos _).le (sq_nonneg _)) (gw_pos _ _).le
  have hJu0 : 0 ≤ Ju := by
    rw [hJu]
    exact setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (gw_pos _ _).le
  have hJv0 : 0 ≤ Jv := by
    rw [hJv]
    exact setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (gw_pos _ _).le
  -- the strip length
  obtain ⟨c₃, hc₃⟩ : ∃ c₃ : ℝ, c₃ = 48 * (Kw + 1) * at' ^ 2 * (1020000 * GS) ^ 2 := ⟨_, rfl⟩
  have hc₃0 : 0 ≤ c₃ := by rw [hc₃]; positivity
  have hk3len : k₃ * (hi - lo) ≤ A ^ 2 * c₃ * S ^ 2 := by
    have e : k₃ * (hi - lo) = 48 * (1020000 * GS) ^ 2 * at' * A ^ 2 * S ^ 2 * (L + 5 / 4) := by
      rw [hk₃, hhi, hlo]; field_simp; ring
    rw [e]
    have h1 : 48 * (1020000 * GS) ^ 2 * at' * A ^ 2 * S ^ 2 * (L + 5 / 4) ≤
        48 * (1020000 * GS) ^ 2 * at' * A ^ 2 * S ^ 2 * ((Kw + 1) * at') :=
      mul_le_mul_of_nonneg_left hLat (by positivity)
    have e2 : 48 * (1020000 * GS) ^ 2 * at' * A ^ 2 * S ^ 2 * ((Kw + 1) * at')
        = A ^ 2 * c₃ * S ^ 2 := by rw [hc₃]; ring
    linarith
  have hIle : I ≤ 4 * (6400 * at') ^ 2 * A ^ 2 * NH ^ 2 * I₁ +
      4 * (6400 * at') ^ 2 * A ^ 2 * q ^ 2 * Ju + A ^ 2 * c₃ * S ^ 2 + A ^ 2 * q ^ 2 * Jv := by
    linarith
  have hfin := near_final_arith (X := √X2) hI₁0 hJu0 hJv0 (Real.sqrt_nonneg _) hS0 hA0 hq0 heR1
    hc₃0 hIle hI1
  -- the polynomial bound of the constant
  have hNHle : NH ≤ nH * at' := by
    rw [hNH, hnH]
    have h1 : |log 4| ≤ |log 4| * at' := le_mul_of_one_le_right (abs_nonneg _) (by linarith)
    have h2 : 0 ≤ 4 * (H + 2) := by positivity
    nlinarith
  have hGSle : GS ≤ gS * at' ^ 2 := by
    rw [hGS, hgS]
    have h1 : 13 + 8 * Kw * at' ≤ (13 + 8 * Kw) * at' := by nlinarith
    have h2 : CS * (at' + 2) ≤ 3 * CS * at' := by nlinarith
    have h3 : (13 + 8 * Kw * at') * (CS * (at' + 2)) ≤ ((13 + 8 * Kw) * at') * (3 * CS * at') :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have e : ((13 + 8 * Kw) * at') * (3 * CS * at') = (13 + 8 * Kw) * (3 * CS) * at' ^ 2 := by ring
    linarith
  have hat1 : (1 : ℝ) ≤ at' := by linarith
  have hp2 : at' ^ 2 ≤ at' ^ 6 := pow_le_pow_right₀ hat1 (by norm_num)
  have hp4' : at' ^ 4 ≤ at' ^ 6 := pow_le_pow_right₀ hat1 (by norm_num)
  have hp0 : (1 : ℝ) ≤ at' ^ 6 := one_le_pow₀ hat1
  have hB : 4 * (6400 * at') ^ 2 * NH ^ 2 * eR ^ 2 + 4 * (6400 * at') ^ 2 + c₃ + 1 ≤
      C₁ * at' ^ 6 := by
    have t1 : NH ^ 2 ≤ (nH * at') ^ 2 := pow_le_pow_left₀ hNH0 hNHle 2
    have t2 : (1020000 * GS) ^ 2 ≤ (1020000 * (gS * at' ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hGSle (by norm_num)) 2
    have s1 : 4 * (6400 * at') ^ 2 * NH ^ 2 * eR ^ 2 ≤
        4 * 6400 ^ 2 * nH ^ 2 * eR ^ 2 * at' ^ 6 := by
      have h1 : 4 * (6400 * at') ^ 2 * NH ^ 2 * eR ^ 2 ≤
          4 * (6400 * at') ^ 2 * (nH * at') ^ 2 * eR ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left t1 (by positivity)) (sq_nonneg _)
      have e : 4 * (6400 * at') ^ 2 * (nH * at') ^ 2 * eR ^ 2
          = 4 * 6400 ^ 2 * nH ^ 2 * eR ^ 2 * at' ^ 4 := by ring
      have h2 : 4 * 6400 ^ 2 * nH ^ 2 * eR ^ 2 * at' ^ 4 ≤ 4 * 6400 ^ 2 * nH ^ 2 * eR ^ 2 * at' ^ 6 :=
        mul_le_mul_of_nonneg_left hp4' (by positivity)
      linarith
    have s2 : 4 * (6400 * at') ^ 2 ≤ 4 * 6400 ^ 2 * at' ^ 6 := by
      have e : 4 * (6400 * at') ^ 2 = 4 * 6400 ^ 2 * at' ^ 2 := by ring
      have h2 : 4 * 6400 ^ 2 * at' ^ 2 ≤ 4 * 6400 ^ 2 * at' ^ 6 :=
        mul_le_mul_of_nonneg_left hp2 (by positivity)
      linarith
    have s3 : c₃ ≤ 48 * (Kw + 1) * (1020000 * gS) ^ 2 * at' ^ 6 := by
      rw [hc₃]
      have h1 : 48 * (Kw + 1) * at' ^ 2 * (1020000 * GS) ^ 2 ≤
          48 * (Kw + 1) * at' ^ 2 * (1020000 * (gS * at' ^ 2)) ^ 2 :=
        mul_le_mul_of_nonneg_left t2 (by positivity)
      have e : 48 * (Kw + 1) * at' ^ 2 * (1020000 * (gS * at' ^ 2)) ^ 2
          = 48 * (Kw + 1) * (1020000 * gS) ^ 2 * at' ^ 6 := by ring
      linarith
    rw [hC₁]
    have e : (4 * 6400 ^ 2 * nH ^ 2 * eR ^ 2 + 4 * 6400 ^ 2 + 48 * (Kw + 1) * (1020000 * gS) ^ 2 + 1)
        * at' ^ 6 = 4 * 6400 ^ 2 * nH ^ 2 * eR ^ 2 * at' ^ 6 + 4 * 6400 ^ 2 * at' ^ 6
          + 48 * (Kw + 1) * (1020000 * gS) ^ 2 * at' ^ 6 + at' ^ 6 := by ring
    rw [e]; linarith
  have hsqB : √(4 * (6400 * at') ^ 2 * NH ^ 2 * eR ^ 2 + 4 * (6400 * at') ^ 2 + c₃ + 1) ≤
      √C₁ * (8 * as ^ 3) := by
    have h1 : √(4 * (6400 * at') ^ 2 * NH ^ 2 * eR ^ 2 + 4 * (6400 * at') ^ 2 + c₃ + 1) ≤
        √(C₁ * at' ^ 6) := Real.sqrt_le_sqrt hB
    have h2 : √(C₁ * at' ^ 6) = √C₁ * at' ^ 3 := by
      rw [Real.sqrt_mul hC₁0, show at' ^ 6 = (at' ^ 3) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    have h3 : at' ≤ 2 * as := by
      have := (abs_le.mp hdiff).1
      linarith
    have h4 : at' ^ 3 ≤ (2 * as) ^ 3 := pow_le_pow_left₀ hat0.le h3 3
    have h5 : (2 * as) ^ 3 = 8 * as ^ 3 := by ring
    have h6 : √C₁ * at' ^ 3 ≤ √C₁ * (8 * as ^ 3) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
    linarith
  have hZ0 : 0 ≤ S + √X2 + q * √(Ju + Jv) := by
    have := Real.sqrt_nonneg X2
    have := mul_nonneg hq0 (Real.sqrt_nonneg (Ju + Jv))
    linarith
  calc √I ≤ A * √(4 * (6400 * at') ^ 2 * NH ^ 2 * eR ^ 2 + 4 * (6400 * at') ^ 2 + c₃ + 1) *
        (S + √X2 + q * √(Ju + Jv)) := hfin
    _ ≤ A * (√C₁ * (8 * as ^ 3)) * (S + √X2 + q * √(Ju + Jv)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqB hA0) hZ0
    _ = 8 * √C₁ * as ^ 3 * δ * eM * (S + √X2 + q * √(Ju + Jv)) := by rw [hA]; ring

end ThermoBlowup
