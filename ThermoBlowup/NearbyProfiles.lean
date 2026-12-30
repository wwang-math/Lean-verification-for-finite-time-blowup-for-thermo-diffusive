/-
# Nearby profiles of the constructed family

For two profiles `r, s` of the family with `|b_r - b_s| ≤ 1/10` (`b = log β`): the scales are
comparable (`P_r ≤ 2P_s`, `|a_r - a_s| ≤ 1`, `log P_r ≤ 2 log P_s`), and at every `ξ ≥ 0`
`|w_r(ξ) - w_s(ξ)| ≤ 450(1 + P_s)|b_r - b_s|` (from `|ẇ| ≤ 200(1 + |ζ|₋)` and
`|ζ|₋ ≤ |c₀| + P_b ≤ 5/4 + 2P_s` on the parameter interval), hence
`√(E_r/E_s) ≤ e^{450(1 + P_s)|b_r - b_s|}`. These are the scale relations of nearby profiles and
the physical first-parameter bounds used in Lemma `ct17:transfer` and Theorem
`reactbridgev5:near` (`|ẇ_b(x)| ≤ C(1 + |c₀| + P_b)`, `P_b ≤ 2P_s`).
-/
import ThermoBlowup.ParamGlobal
import ThermoBlowup.UC8Pairings

open Real Set Filter Topology Metric MeasureTheory

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

/-- `e^{3/10} ≤ 2`. -/
lemma exp_three_tenths_le : exp (3 / 10 : ℝ) ≤ 2 := by
  calc exp (3 / 10 : ℝ) ≤ exp (log 2) := exp_le_exp.mpr (by linarith [Real.log_two_gt_d9])
    _ = 2 := exp_log (by norm_num)

set_option maxHeartbeats 8000000 in
/-- **Nearby profiles of the constructed family.** For every sufficiently large `βs, βr` with
`|log βr - log βs| ≤ 1/10`, uniformly in `ν ∈ [1/2, 1]`: `P_r ≤ 2P_s`, `|a_r - a_s| ≤ 1`,
`log P_r ≤ 2 log P_s`, and `|w_r(ξ) - w_s(ξ)| ≤ 450(1 + P_s)|log βr - log βs|` and
`√(E_r(ξ)/E_s(ξ)) ≤ e^{450(1 + P_s)|log βr - log βs|}` at every `ξ ≥ 0`. -/
theorem nearby_profiles (hF : ColdFamily K K') :
    ∃ β₁ ≥ (1 : ℝ), ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ βs βr : ℝ, β₁ ≤ βs → β₁ ≤ βr →
      |log βr - log βs| ≤ 1 / 10 →
      Pstar (mZero K K' βr ν).2.2.2.1 ≤ 2 * Pstar (mZero K K' βs ν).2.2.2.1 ∧
      |(mZero K K' βr ν).2.2.2.1 - (mZero K K' βs ν).2.2.2.1| ≤ 1 ∧
      log (Pstar (mZero K K' βr ν).2.2.2.1) ≤ 2 * log (Pstar (mZero K K' βs ν).2.2.2.1) ∧
      ∀ ξ ≥ (0 : ℝ),
        |asmW K K' βr ν (mZero K K' βr ν) ξ - asmW K K' βs ν (mZero K K' βs ν) ξ| ≤
          450 * (1 + Pstar (mZero K K' βs ν).2.2.2.1) * |log βr - log βs| ∧
        √(exp (asmW K K' βr ν (mZero K K' βr ν) ξ) / exp (asmW K K' βs ν (mZero K K' βs ν) ξ)) ≤
          exp (450 * (1 + Pstar (mZero K K' βs ν).2.2.2.1) * |log βr - log βs|) := by
  obtain ⟨βG, hβG, hG⟩ := fixedCut_global hF
  obtain ⟨βC, hC⟩ := fixedCut_C1 hF
  obtain ⟨βP, hP⟩ := param_functions hF
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hA⟩ := asm_facts hF
  set β₁ := max (max βG βC) (max βP (max βZ βA)) + 1 with hβ₁
  have hβ₁1 : 1 ≤ β₁ := by
    have := le_max_left (max βG βC) (max βP (max βZ βA))
    have := le_max_left βG βC
    linarith
  refine ⟨β₁, hβ₁1, fun ν hν βs βr hs hr hb => ?_⟩
  have hm1 := le_max_left (max βG βC) (max βP (max βZ βA))
  have hm2 := le_max_right (max βG βC) (max βP (max βZ βA))
  have hge : ∀ β, β₁ ≤ β → βG ≤ β ∧ βC ≤ β ∧ βP ≤ β ∧ βZ ≤ β ∧ βA ≤ β ∧ 1 ≤ β := by
    intro β hβ
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · linarith [le_max_left βG βC]
    · linarith [le_max_right βG βC]
    · linarith [le_max_left βP (max βZ βA)]
    · linarith [le_max_left βZ βA, le_max_right βP (max βZ βA)]
    · linarith [le_max_right βZ βA, le_max_right βP (max βZ βA)]
    · linarith [hβG.le, le_max_left βG βC]
  obtain ⟨hsG, hsC, hsP, hsZ, hsA, hs1⟩ := hge βs hs
  obtain ⟨hrG, hrC, hrP, hrZ, hrA, hr1⟩ := hge βr hr
  have hs0 : 0 < βs := by linarith
  have hr0 : 0 < βr := by linarith
  obtain ⟨-, hlip⟩ := hG ν hν
  -- the facts at `βs`
  obtain ⟨hy, hy0⟩ := hZ βs hsZ ν hν
  have Fs := hA βs hsA ν hν _ hy hy0
  set Ps := Pstar (mZero K K' βs ν).2.2.2.1 with hPs
  have hPs0 : 0 < Ps := Pstar_pos (by linarith [Fs.ha])
  have hPsbig : 10 ^ 8 ≤ Ps := Fs.hPb
  -- `P_b ≤ 2P_s` on the parameter interval
  have hPcomp : ∀ β, β₁ ≤ β → |log β - log βs| ≤ 1 / 10 →
      Pstar (mZero K K' β ν).2.2.2.1 ≤ 2 * Ps := by
    intro β hβ hd
    obtain ⟨hβG', -, -, -, -, -⟩ := hge β hβ
    obtain ⟨-, h2⟩ := hlip βs β hsG hβG'
    have hPβ0 : 0 < Pstar (mZero K K' β ν).2.2.2.1 := by
      obtain ⟨-, hβC', -, -, -, -⟩ := hge β hβ
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hP0⟩ := hC β hβC' ν hν
      exact hP0
    have h3 : log (Pstar (mZero K K' β ν).2.2.2.1) ≤ log Ps + 3 / 10 := by
      have := (abs_le.mp h2).2
      linarith
    calc Pstar (mZero K K' β ν).2.2.2.1 = exp (log (Pstar (mZero K K' β ν).2.2.2.1)) :=
          (exp_log hPβ0).symm
      _ ≤ exp (log Ps + 3 / 10) := exp_le_exp.mpr h3
      _ = Ps * exp (3 / 10) := by rw [exp_add, exp_log hPs0]
      _ ≤ Ps * 2 := mul_le_mul_of_nonneg_left exp_three_tenths_le hPs0.le
      _ = 2 * Ps := by ring
  have hPr := hPcomp βr hr hb
  -- `log P_r ≤ 2 log P_s`
  have hlogP : log (Pstar (mZero K K' βr ν).2.2.2.1) ≤ 2 * log Ps := by
    obtain ⟨-, h2⟩ := hlip βs βr hsG hrG
    have h3 := (abs_le.mp h2).2
    have h4 : 1 ≤ log Ps := by
      have h5 : exp 1 ≤ Ps := by
        have := Real.exp_one_lt_d9; linarith
      calc (1 : ℝ) = log (exp 1) := (log_exp 1).symm
        _ ≤ log Ps := log_le_log (exp_pos 1) h5
    linarith
  -- the segment of parameters (in `b = log β`)
  set s := uIcc (log βs) (log βr) with hsdef
  have hseg : ∀ b ∈ s, β₁ ≤ exp b ∧ |log (exp b) - log βs| ≤ 1 / 10 := by
    intro b hb'
    rw [log_exp]
    have hb1 : min (log βs) (log βr) ≤ b := hb'.1
    have hb2 : b ≤ max (log βs) (log βr) := hb'.2
    have hl1 : log β₁ ≤ log βs := log_le_log (by linarith) hs
    have hl2 : log β₁ ≤ log βr := log_le_log (by linarith) hr
    constructor
    · have : log β₁ ≤ b := le_trans (le_min hl1 hl2) hb1
      calc β₁ = exp (log β₁) := (exp_log (by linarith)).symm
        _ ≤ exp b := exp_le_exp.mpr this
    · rcases le_total (log βs) (log βr) with h | h
      · rw [min_eq_left h] at hb1; rw [max_eq_right h] at hb2
        rw [abs_le] at hb ⊢; constructor <;> linarith
      · rw [min_eq_right h] at hb1; rw [max_eq_left h] at hb2
        rw [abs_le] at hb ⊢; constructor <;> linarith
  have hsc : Convex ℝ s := convex_uIcc _ _
  have hss : log βs ∈ s := left_mem_uIcc
  have hsr : log βr ∈ s := right_mem_uIcc
  -- `|a_r - a_s| ≤ 1`
  have ha : |(mZero K K' βr ν).2.2.2.1 - (mZero K K' βs ν).2.2.2.1| ≤ 1 := by
    have hex : ∀ b : ℝ, ∃ D : ℝ, b ∈ s →
        HasDerivAt (fun b => (mZero K K' (exp b) ν).2.2.2.1) D b ∧ |D| ≤ 11 / 5 := by
      intro b
      by_cases hb' : b ∈ s
      · obtain ⟨h1, -⟩ := hseg b hb'
        obtain ⟨-, hβC', -, -, -, -⟩ := hge (exp b) h1
        obtain ⟨a', -, -, -, hda, ha1, ha2, -⟩ := hC (exp b) hβC' ν hν
        refine ⟨a' * exp b, fun _ => ⟨hda.comp b (hasDerivAt_exp b), ?_⟩⟩
        rw [abs_le]; constructor <;> linarith
      · exact ⟨0, fun h => absurd h hb'⟩
    choose D hD using hex
    have h := hsc.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun b => (mZero K K' (exp b) ν).2.2.2.1) (f' := D)
      (fun b hb' => (hD b hb').1.hasDerivWithinAt) (fun b hb' => by
        rw [Real.norm_eq_abs]; exact (hD b hb').2) hss hsr
    simp only [Real.norm_eq_abs, exp_log hs0, exp_log hr0] at h
    have : 11 / 5 * |log βr - log βs| ≤ 11 / 5 * (1 / 10) :=
      mul_le_mul_of_nonneg_left hb (by norm_num)
    linarith
  refine ⟨hPr, ha, hlogP, fun ξ hξ => ?_⟩
  -- the temperature
  have hw : |asmW K K' βr ν (mZero K K' βr ν) ξ - asmW K K' βs ν (mZero K K' βs ν) ξ| ≤
      450 * (1 + Ps) * |log βr - log βs| := by
    have hex : ∀ b : ℝ, ∃ D : ℝ, b ∈ s →
        HasDerivAt (fun b => asmW K K' (exp b) ν (mZero K K' (exp b) ν) ξ) D b ∧
          |D| ≤ 450 * (1 + Ps) := by
      intro b
      by_cases hb' : b ∈ s
      · obtain ⟨h1, h2⟩ := hseg b hb'
        obtain ⟨-, -, hβP', -, -, -⟩ := hge (exp b) h1
        obtain ⟨wd, -, -, d1, -, -, b1, -, -⟩ := hP (exp b) hβP' ν hν ξ hξ
        refine ⟨wd * exp b, fun _ => ⟨d1.comp b (hasDerivAt_exp b), ?_⟩⟩
        have hPb := hPcomp (exp b) h1 h2
        have hc := innerC0_bounds
        have hm : max 0 (-(innerC0 + Pstar (mZero K K' (exp b) ν).2.2.2.1 * (ξ - 1))) ≤
            5 / 4 + 2 * Ps := by
          apply max_le (by linarith)
          have h3 : 0 ≤ Pstar (mZero K K' (exp b) ν).2.2.2.1 * ξ := by
            have : 0 < Pstar (mZero K K' (exp b) ν).2.2.2.1 := by
              obtain ⟨-, hβC', -, -, -, -⟩ := hge (exp b) h1
              obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hP0⟩ := hC (exp b) hβC' ν hν
              exact hP0
            positivity
          linarith
        rw [show wd * exp b = exp b * wd by ring]
        linarith
      · exact ⟨0, fun h => absurd h hb'⟩
    choose D hD using hex
    have h := hsc.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun b => asmW K K' (exp b) ν (mZero K K' (exp b) ν) ξ) (f' := D)
      (fun b hb' => (hD b hb').1.hasDerivWithinAt) (fun b hb' => by
        rw [Real.norm_eq_abs]; exact (hD b hb').2) hss hsr
    simp only [Real.norm_eq_abs, exp_log hs0, exp_log hr0] at h
    exact h
  refine ⟨hw, ?_⟩
  exact sqrt_E_ratio (by positivity) hw

end ThermoBlowup
