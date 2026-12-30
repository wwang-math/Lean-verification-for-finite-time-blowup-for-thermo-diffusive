/-
# The profile derivative bounds (H6) for the constructed family

Hypothesis (H6) of the forward-time argument (Section `uc8:profile`; stated in the proof of
`centralenvv4:forcing`) asks, with the dot `∂_b = β∂_β`, `r = LEf`, `E = e^w`, `L = 1/ν`:
on strips `|ẇ| + |ṙ/r| ≤ N(a)`; on the hot half-line `|ẇ| ≤ C`, `|ṙ/r| ≤ CP(1 + x)`; on the cold
interval `|Ė| ≤ CPE`, `|(Ef)˙| ≤ CP²E` pointwise. For the constructed family these follow from
`param_functions` (`|βẇ| ≤ 200(1 + |ζ|₋)`, `|βṙ| ≤ 10200(1 + |ζ|)r`, `ζ = c₀ + P(ξ - 1)`) and the
fuel envelope `f ≤ P` on `[0, 1]` (`AsmFacts.f_envelope`); the cold fuel itself obeys the sharp
bound `|βḟ| ≤ 10000(1 + Ẑ₁ + max(0, ζ))f` (`param_fuel_sharp`).
-/
import ThermoBlowup.F0Family

open Real Set Filter Topology

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 2000000 in
/-- **(H6) for the constructed family.** For all sufficiently large `β₀`, uniformly in
`ν ∈ [1/2, 1]`, at every `ξ ≥ 0` (with `P = P_*(a)`, `ζ = c₀ + P(ξ - 1)`, `E = e^w`,
`r = ν⁻¹Ef`), the parameter derivatives `ẇ, ḟ, ṙ` at `β₀` exist and
* on every strip `|ζ| ≤ Y`: `|βẇ| + |βṙ|/r ≤ 10400(1 + Y)`;
* on the hot half-line `ξ ≥ 1`: `|βẇ| ≤ 450` and `|βṙ| ≤ 30600P(1 + ξ)r`;
* on the cold interval `ξ ≤ 1`: `|β(Eẇ)| ≤ 650PE` and `|β(νṙ)| = |(Ef)˙| ≤ 33150P²E`;
* everywhere `|βḟ| ≤ 10000(1 + Ẑ₁ + max(0, ζ))f`. -/
theorem profile_H6 (hF : ColdFamily K K') :
    ∃ β₁ : ℝ, ∀ β₀ ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ ξ : ℝ, 0 ≤ ξ →
      ∃ wd fd rd : ℝ, HasDerivAt (fun β => asmW K K' β ν (mZero K K' β ν) ξ) wd β₀ ∧
        HasDerivAt (fun β => asmF K K' β ν (mZero K K' β ν) ξ) fd β₀ ∧
        HasDerivAt (fun β => 1 / ν * exp (asmW K K' β ν (mZero K K' β ν) ξ) *
          asmF K K' β ν (mZero K K' β ν) ξ) rd β₀ ∧
        (∀ Y : ℝ, |innerC0 + Pstar (mZero K K' β₀ ν).2.2.2.1 * (ξ - 1)| ≤ Y →
          |β₀ * wd| * (1 / ν * exp (asmW K K' β₀ ν (mZero K K' β₀ ν) ξ) *
              asmF K K' β₀ ν (mZero K K' β₀ ν) ξ) + |β₀ * rd| ≤
            10400 * (1 + Y) * (1 / ν * exp (asmW K K' β₀ ν (mZero K K' β₀ ν) ξ) *
              asmF K K' β₀ ν (mZero K K' β₀ ν) ξ)) ∧
        (1 ≤ ξ → |β₀ * wd| ≤ 450 ∧
          |β₀ * rd| ≤ 30600 * Pstar (mZero K K' β₀ ν).2.2.2.1 * (1 + ξ) *
            (1 / ν * exp (asmW K K' β₀ ν (mZero K K' β₀ ν) ξ) *
              asmF K K' β₀ ν (mZero K K' β₀ ν) ξ)) ∧
        (ξ ≤ 1 → |β₀ * (exp (asmW K K' β₀ ν (mZero K K' β₀ ν) ξ) * wd)| ≤
            650 * Pstar (mZero K K' β₀ ν).2.2.2.1 * exp (asmW K K' β₀ ν (mZero K K' β₀ ν) ξ) ∧
          |β₀ * (ν * rd)| ≤ 33150 * Pstar (mZero K K' β₀ ν).2.2.2.1 ^ 2 *
            exp (asmW K K' β₀ ν (mZero K K' β₀ ν) ξ)) ∧
        |β₀ * fd| ≤ 10000 * (1 + cutZ (β₀ * exp (1 / 24)) +
            max 0 (innerC0 + Pstar (mZero K K' β₀ ν).2.2.2.1 * (ξ - 1))) *
          asmF K K' β₀ ν (mZero K K' β₀ ν) ξ := by
  obtain ⟨βP, hP⟩ := param_functions hF
  obtain ⟨βS, hS⟩ := param_fuel_sharp hF
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hA⟩ := asm_facts hF
  refine ⟨max (max βP βS) (max βZ βA), fun β₀ hβ₀ ν hν ξ hξ0 => ?_⟩
  have hβP : βP ≤ β₀ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ₀
  have hβS : βS ≤ β₀ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ₀
  have hβZ : βZ ≤ β₀ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ₀
  have hβA : βA ≤ β₀ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ₀
  obtain ⟨hy, hy0⟩ := hZ β₀ hβZ ν hν
  have F := hA β₀ hβA ν hν _ hy hy0
  obtain ⟨wd, fd, rd, d1, d2, d3, b1, -, b3⟩ := hP β₀ hβP ν hν ξ hξ0
  obtain ⟨fd', d2', b2'⟩ := hS β₀ hβS ν hν ξ hξ0
  have hfd : fd' = fd := d2'.unique d2
  rw [hfd] at b2'
  refine ⟨wd, fd, rd, d1, d2, d3, ?_, ?_, ?_, b2'⟩
  · -- the strips
    intro Y hY
    have hr0 : 0 ≤ 1 / ν * exp (asmW K K' β₀ ν (mZero K K' β₀ ν) ξ) *
        asmF K K' β₀ ν (mZero K K' β₀ ν) ξ := by
      have := F.fpos ξ hξ0
      have hν0 : 0 < ν := by linarith [hν.1]
      positivity
    have hm : max 0 (-(innerC0 + Pstar (mZero K K' β₀ ν).2.2.2.1 * (ξ - 1))) ≤ Y :=
      max_le ((abs_nonneg _).trans hY) ((neg_le_abs _).trans hY)
    have h1 : |β₀ * wd| ≤ 200 * (1 + Y) := b1.trans (by linarith)
    have h2 : |β₀ * rd| ≤ 10200 * (1 + Y) * (1 / ν * exp (asmW K K' β₀ ν (mZero K K' β₀ ν) ξ) *
        asmF K K' β₀ ν (mZero K K' β₀ ν) ξ) :=
      b3.trans (mul_le_mul_of_nonneg_right (by linarith) hr0)
    have h3 := mul_le_mul_of_nonneg_right h1 hr0
    linarith
  · -- the hot half-line
    intro hξ1
    have hc := innerC0_bounds
    have hP1 : 1 ≤ Pstar (mZero K K' β₀ ν).2.2.2.1 := by linarith [F.hPb]
    have hζ : -(5 / 4 : ℝ) ≤ innerC0 + Pstar (mZero K K' β₀ ν).2.2.2.1 * (ξ - 1) := by
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ Pstar (mZero K K' β₀ ν).2.2.2.1)
        (by linarith : (0 : ℝ) ≤ ξ - 1)
      linarith
    have hm : max 0 (-(innerC0 + Pstar (mZero K K' β₀ ν).2.2.2.1 * (ξ - 1))) ≤ 5 / 4 :=
      max_le (by norm_num) (by linarith)
    refine ⟨b1.trans (by linarith), b3.trans ?_⟩
    have hr0 : 0 ≤ 1 / ν * exp (asmW K K' β₀ ν (mZero K K' β₀ ν) ξ) *
        asmF K K' β₀ ν (mZero K K' β₀ ν) ξ := by
      have := F.fpos ξ hξ0
      have hν0 : 0 < ν := by linarith [hν.1]
      positivity
    refine mul_le_mul_of_nonneg_right ?_ hr0
    have habs : |innerC0 + Pstar (mZero K K' β₀ ν).2.2.2.1 * (ξ - 1)| ≤
        5 / 4 + Pstar (mZero K K' β₀ ν).2.2.2.1 * ξ := by
      rw [abs_le]; constructor
      · have := mul_nonneg (by linarith : (0 : ℝ) ≤ Pstar (mZero K K' β₀ ν).2.2.2.1) hξ0
        linarith
      · nlinarith
    have h1 : 1 + (5 / 4 + Pstar (mZero K K' β₀ ν).2.2.2.1 * ξ) ≤
        3 * Pstar (mZero K K' β₀ ν).2.2.2.1 * (1 + ξ) := by nlinarith
    nlinarith
  · -- the cold interval
    intro hξ1
    have hc := innerC0_bounds
    have hP1 : 1 ≤ Pstar (mZero K K' β₀ ν).2.2.2.1 := by linarith [F.hPb]
    have hν0 : 0 < ν := by linarith [hν.1]
    have habs : |innerC0 + Pstar (mZero K K' β₀ ν).2.2.2.1 * (ξ - 1)| ≤
        5 / 4 + Pstar (mZero K K' β₀ ν).2.2.2.1 := by
      rw [abs_le]; constructor
      · have := mul_nonneg (by linarith : (0 : ℝ) ≤ Pstar (mZero K K' β₀ ν).2.2.2.1) hξ0
        nlinarith
      · have := mul_nonpos_of_nonneg_of_nonpos
          (by linarith : (0 : ℝ) ≤ Pstar (mZero K K' β₀ ν).2.2.2.1) (by linarith : ξ - 1 ≤ 0)
        linarith
    have hm : max 0 (-(innerC0 + Pstar (mZero K K' β₀ ν).2.2.2.1 * (ξ - 1))) ≤
        5 / 4 + Pstar (mZero K K' β₀ ν).2.2.2.1 :=
      max_le (by linarith) ((neg_le_abs _).trans habs)
    have hE := exp_pos (asmW K K' β₀ ν (mZero K K' β₀ ν) ξ)
    have hf0 := (F.fpos ξ hξ0).le
    have hfP : asmF K K' β₀ ν (mZero K K' β₀ ν) ξ ≤ Pstar (mZero K K' β₀ ν).2.2.2.1 :=
      (F.f_envelope hξ0).1 hξ1
    constructor
    · have e : β₀ * (exp (asmW K K' β₀ ν (mZero K K' β₀ ν) ξ) * wd) =
          exp (asmW K K' β₀ ν (mZero K K' β₀ ν) ξ) * (β₀ * wd) := by ring
      rw [e, abs_mul, abs_of_pos hE]
      have h1 : |β₀ * wd| ≤ 650 * Pstar (mZero K K' β₀ ν).2.2.2.1 := b1.trans (by linarith)
      have := mul_le_mul_of_nonneg_left h1 hE.le
      linarith
    · have e : β₀ * (ν * rd) = ν * (β₀ * rd) := by ring
      rw [e, abs_mul, abs_of_pos hν0]
      have h1 : |β₀ * rd| ≤ 10200 * (9 / 4 + Pstar (mZero K K' β₀ ν).2.2.2.1) *
          (1 / ν * exp (asmW K K' β₀ ν (mZero K K' β₀ ν) ξ) *
            asmF K K' β₀ ν (mZero K K' β₀ ν) ξ) := by
        refine b3.trans (mul_le_mul_of_nonneg_right (by linarith) ?_)
        positivity
      have hνr : ν * (1 / ν * exp (asmW K K' β₀ ν (mZero K K' β₀ ν) ξ) *
          asmF K K' β₀ ν (mZero K K' β₀ ν) ξ) =
          exp (asmW K K' β₀ ν (mZero K K' β₀ ν) ξ) * asmF K K' β₀ ν (mZero K K' β₀ ν) ξ := by
        rw [← mul_assoc, ← mul_assoc, mul_one_div_cancel hν0.ne', one_mul]
      have h4 : exp (asmW K K' β₀ ν (mZero K K' β₀ ν) ξ) * asmF K K' β₀ ν (mZero K K' β₀ ν) ξ ≤
          exp (asmW K K' β₀ ν (mZero K K' β₀ ν) ξ) * Pstar (mZero K K' β₀ ν).2.2.2.1 :=
        mul_le_mul_of_nonneg_left hfP hE.le
      have h5 : 10200 * (9 / 4 + Pstar (mZero K K' β₀ ν).2.2.2.1) ≤
          33150 * Pstar (mZero K K' β₀ ν).2.2.2.1 := by linarith
      calc ν * |β₀ * rd|
          ≤ ν * (10200 * (9 / 4 + Pstar (mZero K K' β₀ ν).2.2.2.1) *
            (1 / ν * exp (asmW K K' β₀ ν (mZero K K' β₀ ν) ξ) *
              asmF K K' β₀ ν (mZero K K' β₀ ν) ξ)) := mul_le_mul_of_nonneg_left h1 hν0.le
        _ = 10200 * (9 / 4 + Pstar (mZero K K' β₀ ν).2.2.2.1) *
            (ν * (1 / ν * exp (asmW K K' β₀ ν (mZero K K' β₀ ν) ξ) *
              asmF K K' β₀ ν (mZero K K' β₀ ν) ξ)) := by ring
        _ = 10200 * (9 / 4 + Pstar (mZero K K' β₀ ν).2.2.2.1) *
            (exp (asmW K K' β₀ ν (mZero K K' β₀ ν) ξ) * asmF K K' β₀ ν (mZero K K' β₀ ν) ξ) := by
          rw [hνr]
        _ ≤ 33150 * Pstar (mZero K K' β₀ ν).2.2.2.1 *
            (exp (asmW K K' β₀ ν (mZero K K' β₀ ν) ξ) * Pstar (mZero K K' β₀ ν).2.2.2.1) :=
          mul_le_mul h5 h4 (by positivity) (by positivity)
        _ = 33150 * Pstar (mZero K K' β₀ ν).2.2.2.1 ^ 2 *
            exp (asmW K K' β₀ ν (mZero K K' β₀ ν) ξ) := by ring

end ThermoBlowup
