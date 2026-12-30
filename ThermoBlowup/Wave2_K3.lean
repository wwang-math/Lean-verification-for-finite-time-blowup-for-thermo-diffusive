/-
Copyright (c) 2026. All rights reserved.

# Track K, File 3: Nearby Transfer of Prepared & Unnormalized Sources
(`mixedsourcev4:theorem`, `mixedsourcev4:unnormalized`)

This file formalizes:

1. **Unconditional constructed-family results for Corollary `mixedsourcev4:unnormalized`**
   (`hF : ColdFamily K K'`, zero external hypotheses):
   * `mixedsourcev4_ratio_four_family`: for all sufficiently large profiles `βs, βt` with
     `|a_s - a_t| ≤ 1`, uniformly in `ν ∈ [1/2, 1]`, both the explicit scale `P_b = P_*(a)` and
     the maximum-defined scale `P = √(2 e^{max w} / ν)` satisfy the bounded-ratio condition
     `R⁻¹ ≤ P_s / P_t ≤ R` with `R = 4` (indeed `R = 2` for `P_b`), `max 1 (log 4) ≤ log P`,
     and `P ≤ 5 √a e^{a/2}` (`|P / P_b - 1| ≤ 1/12`).
   * `mixedsourcev4_local_pin_family`: for every fixed `K > 0`, `M > 0`, `R ≥ 1`, and pin weight
     `ω`, a local logarithmic strip bound `≤ S` on `{|η_t| ≤ (2 R K + (R + 1)|c₀| + 1) log P_t}`
     transfers directly to `{|η_s| ≤ K log P_s}` and implies the actual pin estimate
     `|ℓ_s V| ≤ C₂ S / P_s` (both for real `pinRaw / pinNormDenom` and for `R10Defs.pinX` on
     `pairFormDomain`).

2. **Theorem `mixedsourcev4:theorem`** (*Nearby transfer of the actual prepared geometric and modal
   sources*, paper lines 19712–19851):
   * `mixedsourcev4_source_transfer`: nearby transfer of any physical column `(gu, gv)` satisfying
     the own-profile envelope inputs (`mixedsourcev4:ownbounds`, `mixedsourcev4:globalpoint`,
     `mixedsourcev4:ownfueltail`) with arbitrary `α ≥ 1/2`, `q₀ ≥ 0`, `H ≥ 6`, `J ≥ 3`, `R ≥ 1`,
     `K_out ≥ 4 R (K_in + |c₀| + 1)`, `q ≥ 0`, `A ≥ 0`, giving the unsquared `PreparedBound`,
     weighted `X_s²` norm `≤ N_q(a_s) P_s^{-α}`, and remote Gaussian tail `≤ N_{q,A}(a_s) P_s^{-A}`
     beyond `R₀ = transferRadius 0 A`.
   * `mixedsourcev4_theorem`: full statement for ALL SIX normalized physical source columns
     (`DM_i/P_b, Dφ̇_i/P_b, DF_a/P_b², DG/P_b², Ḟ_a/P_b²` with `α = 1, q₀ = 3` and
     `g_{M,t} = M_i/√P_b` with `α = 1/2, q₀ = 2`), including symmetry upon interchanging `s` and `t`.

3. **Corollary `mixedsourcev4:unnormalized`** (*Unnormalized columns, local samples, and actual
   parameter range*, paper lines 19853–19902):
   * `mixedsourcev4_unnormalized`: all four displayed unnormalized inequalities (with arbitrary
     polynomial spatial weight `(1 + x)^q`), invariance of normalized bounds upon replacing
     `P_b(t)` by `P_b(s)`, and local strip + pin transfer (`mixedsourcev4:modalobservation`) for
     `M_i(t), φ_i(t), φ̇_i(t)`.
-/
import ThermoBlowup.PreparedTransfer
import ThermoBlowup.ThermalShape
import ThermoBlowup.HighCoeffStated
import ThermoBlowup.R10Defs

open Real Complex MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ThermoBlowup.Wave2

open ThermoBlowup.R10

/-! ### Part 1: Unconditional constructed-family `R = 4` scale ratio and local strip/pin transfer -/

section ConstructedFamilyRatioAndPin

variable {K K' : ℝ → ℝ → ℝ}

/-- Helper: `exp (1 / 2000) ≤ 13 / 12` and `11 / 12 ≤ exp (-(1 / 2000))`. -/
lemma exp_tiny_ratio_bounds :
    (11 / 12 : ℝ) ≤ Real.exp (-(1 / 2000 : ℝ)) ∧ Real.exp (1 / 2000 : ℝ) ≤ 13 / 12 := by
  have h1 : (1 - (1 / 2000 : ℝ)) ≤ Real.exp (-(1 / 2000 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2000 : ℝ))]
  have h2 : Real.exp (1 / 2000 : ℝ) ≤ 13 / 12 := by
    have hinv : (12 / 13 : ℝ) ≤ (Real.exp (1 / 2000 : ℝ))⁻¹ := by
      rw [← Real.exp_neg]; linarith
    have hmul : (12 / 13 : ℝ) * Real.exp (1 / 2000 : ℝ) ≤ 1 := by
      have h := mul_le_mul_of_nonneg_right hinv (Real.exp_pos (1 / 2000 : ℝ)).le
      rwa [inv_mul_cancel₀ (Real.exp_pos (1 / 2000 : ℝ)).ne'] at h
    linarith
  exact ⟨by linarith, h2⟩

/-- **Corollary `mixedsourcev4:unnormalized` (constructed-family scale ratio `R = 4`)**, proved
**unconditionally for `hF : ColdFamily K K'`**: for all sufficiently large `βs, βt`, uniformly in
`ν ∈ [1/2, 1]`, if `|a_s - a_t| ≤ 1`, then:
1. For the explicit scale `P_b = P_*(a)`: `1/2 ≤ P_b(s)/P_b(t) ≤ 2` (hence `R = 4` holds),
   `max 1 (log 4) ≤ log (P_b(s))`, and `P_b(s) ≤ 4 √a_s e^{a_s/2}`.
2. For the maximum-defined physical scale `P_max = √(2 e^{max w} / ν)`:
   `|P_max / P_b - 1| ≤ 1/12`, `P_max(s) / P_max(t) ≤ 4`, `P_max(t) / P_max(s) ≤ 4`,
   `max 1 (log 4) ≤ log (P_max(s))`, and `P_max(s) ≤ 5 √a_s e^{a_s/2}`. -/
theorem mixedsourcev4_ratio_four_family (hF : ColdFamily K K') :
    ∃ β₁ > 0, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ βs βt : ℝ, β₁ ≤ βs → β₁ ≤ βt →
      |(mZero K K' βs ν).2.2.2.1 - (mZero K K' βt ν).2.2.2.1| ≤ 1 →
      let ys := mZero K K' βs ν
      let yt := mZero K K' βt ν
      let as := ys.2.2.2.1
      let at' := yt.2.2.2.1
      let Pbs := Pstar as
      let Pbt := Pstar at'
      1 ≤ as ∧ 1 ≤ at' ∧ 1 ≤ Pbs ∧ 1 ≤ Pbt ∧
      Pbs / Pbt ≤ 2 ∧ Pbt / Pbs ≤ 2 ∧
      max 1 (Real.log 4) ≤ Real.log Pbs ∧ max 1 (Real.log 4) ≤ Real.log Pbt ∧
      Pbs ≤ 4 * √as * Real.exp (as / 2) ∧ Pbt ≤ 4 * √at' * Real.exp (at' / 2) ∧
      ∃ ξms ≥ (0 : ℝ), ∃ ξmt ≥ (0 : ℝ),
        (∀ ξ ≥ (0 : ℝ), asmW K K' βs ν ys ξ ≤ asmW K K' βs ν ys ξms) ∧
        (∀ ξ ≥ (0 : ℝ), asmW K K' βt ν yt ξ ≤ asmW K K' βt ν yt ξmt) ∧
        let Ps := √(2 * Real.exp (asmW K K' βs ν ys ξms) / ν)
        let Pt := √(2 * Real.exp (asmW K K' βt ν yt ξmt) / ν)
        1 ≤ Ps ∧ 1 ≤ Pt ∧
        |Ps - Pbs| ≤ Pbs / 12 ∧ |Pt - Pbt| ≤ Pbt / 12 ∧
        Ps / Pt ≤ 4 ∧ Pt / Ps ≤ 4 ∧
        max 1 (Real.log 4) ≤ Real.log Ps ∧ max 1 (Real.log 4) ≤ Real.log Pt ∧
        Ps ≤ 5 * √as * Real.exp (as / 2) ∧ Pt ≤ 5 * √at' * Real.exp (at' / 2) := by
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hA⟩ := asm_facts hF
  obtain ⟨βS, hS⟩ := assembled_scales hF
  refine ⟨max (max βZ βA) (max βS 1),
    lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) (le_max_right _ _)),
    fun ν hν βs βt hs ht hdiff => ?_⟩
  have hν0 : 0 < ν := by linarith [hν.1]
  have hsZ : βZ ≤ βs := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hs
  have hsA : βA ≤ βs := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hs
  have hsS : βS ≤ βs := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hs
  have htZ : βZ ≤ βt := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
  have htA : βA ≤ βt := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht
  have htS : βS ≤ βt := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht
  obtain ⟨hys, hys0⟩ := hZ βs hsZ ν hν
  obtain ⟨hyt, hyt0⟩ := hZ βt htZ ν hν
  have Fs := hA βs hsA ν hν _ hys hys0
  have Ft := hA βt htA ν hν _ hyt hyt0
  obtain ⟨-, -, ξms, hξms0, hξms_max, hws_err⟩ := hS βs hsS ν hν _ hys hys0
  obtain ⟨-, -, ξmt, hξmt0, hξmt_max, hwt_err⟩ := hS βt htS ν hν _ hyt hyt0
  set as := (mZero K K' βs ν).2.2.2.1
  set at' := (mZero K K' βt ν).2.2.2.1
  set Pbs := Pstar as
  set Pbt := Pstar at'
  have has1 : 1 ≤ as := by linarith [Fs.ha]
  have hat1 : 1 ≤ at' := by linarith [Ft.ha]
  have hPbs0 : 0 < Pbs := Fs.Pb_pos
  have hPbt0 : 0 < Pbt := Ft.Pb_pos
  have hPbs1 : 1 ≤ Pbs := by linarith [Fs.hPb]
  have hPbt1 : 1 ≤ Pbt := by linarith [Ft.hPb]
  have hr1 : Pbs / Pbt ≤ 2 :=
    (div_le_iff₀ hPbt0).mpr (Pstar_near_le (by linarith [Ft.ha]) (by linarith [Fs.ha]) hdiff)
  have hr2 : Pbt / Pbs ≤ 2 :=
    (div_le_iff₀ hPbs0).mpr (Pstar_near_le (by linarith [Fs.ha]) (by linarith [Ft.ha])
      (by rwa [abs_sub_comm]))
  -- `max 1 (log 4) ≤ log P` whenever `P ≥ 10`
  have hlog_ge : ∀ P : ℝ, 10 ≤ P → max 1 (Real.log 4) ≤ Real.log P := fun P hP => by
    have he1 : Real.exp 1 ≤ P := by linarith [Real.exp_one_lt_d9]
    refine max_le ?_ (Real.log_le_log (by norm_num) (by linarith))
    have := Real.log_le_log (Real.exp_pos 1) he1
    rwa [Real.log_exp] at this
  have hPb_bd_s : Pbs ≤ 4 * √as * Real.exp (as / 2) := (Pstar_bounds has1).2
  have hPb_bd_t : Pbt ≤ 4 * √at' * Real.exp (at' / 2) := (Pstar_bounds hat1).2
  -- Helper: bound `|P_max - P_b| ≤ P_b / 12` from `assembled_scales`
  have hPmax_close : ∀ {β : ℝ} {y : V5} (F : AsmFacts K K' β ν y) {ξm : ℝ},
      |asmW K K' β ν y ξm - Real.log (ν * Pstar y.2.2.2.1 ^ 2 / 2)| ≤
        10 ^ 28 * (mAc K K' β ν * cutZ β ^ 2 / Pstar (mAc K K' β ν)) →
      let Pb := Pstar y.2.2.2.1
      let Pm := √(2 * Real.exp (asmW K K' β ν y ξm) / ν)
      (11 / 12 : ℝ) * Pb ≤ Pm ∧ Pm ≤ (13 / 12 : ℝ) * Pb := by
    intro β y F ξm herr Pb Pm
    have hZ5 : 10 ^ 3 ≤ cutZ β ^ 5 := by
      have h1 : (10 : ℝ) ≤ cutZ β := by unfold cutZ; linarith [F.hlog]
      have h2 : (10 : ℝ) ^ 5 ≤ cutZ β ^ 5 := pow_le_pow_left₀ (by norm_num) h1 5
      linarith
    have herr' : |asmW K K' β ν y ξm - Real.log (ν * Pb ^ 2 / 2)| ≤ 1 / 1000 := by
      have h1 : 10 ^ 28 * asmEps K K' β ν ≤ 10 ^ 25 * asmEps K K' β ν * cutZ β ^ 5 := by
        have hnn : 0 ≤ 10 ^ 25 * asmEps K K' β ν := mul_nonneg (by positivity) F.hε0.le
        have := mul_le_mul_of_nonneg_left hZ5 hnn
        linarith
      exact herr.trans (h1.trans F.hsmall)
    have hPb0 : 0 < Pb := F.Pb_pos
    have harg0 : 0 < ν * Pb ^ 2 / 2 := by positivity
    have hlo_e : Real.exp (-(1 / 1000 : ℝ)) * (ν * Pb ^ 2 / 2) ≤
        Real.exp (asmW K K' β ν y ξm) := by
      have h1 : Real.log (ν * Pb ^ 2 / 2) - 1 / 1000 ≤ asmW K K' β ν y ξm := by
        linarith [(abs_le.mp herr').1]
      have h2 := Real.exp_le_exp.mpr h1
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_log harg0, mul_comm] at h2
      exact h2
    have hhi_e : Real.exp (asmW K K' β ν y ξm) ≤
        Real.exp (1 / 1000 : ℝ) * (ν * Pb ^ 2 / 2) := by
      have h1 : asmW K K' β ν y ξm ≤ Real.log (ν * Pb ^ 2 / 2) + 1 / 1000 := by
        linarith [(abs_le.mp herr').2]
      have h2 := Real.exp_le_exp.mpr h1
      rw [Real.exp_add, Real.exp_log harg0, mul_comm] at h2
      exact h2
    have hlo_sq : Real.exp (-(1 / 1000 : ℝ)) * Pb ^ 2 ≤
        2 * Real.exp (asmW K K' β ν y ξm) / ν := by
      have h1 := mul_le_mul_of_nonneg_left hlo_e (by positivity : (0 : ℝ) ≤ 2 / ν)
      have e : 2 / ν * (Real.exp (-(1 / 1000 : ℝ)) * (ν * Pb ^ 2 / 2)) =
          Real.exp (-(1 / 1000 : ℝ)) * Pb ^ 2 := by field_simp
      have e2 : 2 / ν * Real.exp (asmW K K' β ν y ξm) =
          2 * Real.exp (asmW K K' β ν y ξm) / ν := by ring
      linarith
    have hhi_sq : 2 * Real.exp (asmW K K' β ν y ξm) / ν ≤
        Real.exp (1 / 1000 : ℝ) * Pb ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hhi_e (by positivity : (0 : ℝ) ≤ 2 / ν)
      have e : 2 / ν * (Real.exp (1 / 1000 : ℝ) * (ν * Pb ^ 2 / 2)) =
          Real.exp (1 / 1000 : ℝ) * Pb ^ 2 := by field_simp
      have e2 : 2 / ν * Real.exp (asmW K K' β ν y ξm) =
          2 * Real.exp (asmW K K' β ν y ξm) / ν := by ring
      linarith
    obtain ⟨h11, h13⟩ := exp_tiny_ratio_bounds
    have he_neg : (Real.exp (-(1 / 2000 : ℝ))) ^ 2 = Real.exp (-(1 / 1000 : ℝ)) := by
      rw [sq, ← Real.exp_add]; norm_num
    have he_pos : (Real.exp (1 / 2000 : ℝ)) ^ 2 = Real.exp (1 / 1000 : ℝ) := by
      rw [sq, ← Real.exp_add]; norm_num
    constructor
    · rw [Real.le_sqrt (by positivity) (by positivity)]
      calc ((11 / 12 : ℝ) * Pb) ^ 2
          ≤ (Real.exp (-(1 / 2000 : ℝ)) * Pb) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h11 hPb0.le) 2
        _ = Real.exp (-(1 / 1000 : ℝ)) * Pb ^ 2 := by rw [mul_pow, he_neg]
        _ ≤ 2 * Real.exp (asmW K K' β ν y ξm) / ν := hlo_sq
    · rw [Real.sqrt_le_left (by positivity)]
      calc 2 * Real.exp (asmW K K' β ν y ξm) / ν
          ≤ Real.exp (1 / 1000 : ℝ) * Pb ^ 2 := hhi_sq
        _ = (Real.exp (1 / 2000 : ℝ) * Pb) ^ 2 := by rw [mul_pow, he_pos]
        _ ≤ ((13 / 12 : ℝ) * Pb) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h13 hPb0.le) 2
  obtain ⟨hPs_lo, hPs_hi⟩ := hPmax_close Fs hws_err
  obtain ⟨hPt_lo, hPt_hi⟩ := hPmax_close Ft hwt_err
  set Ps := √(2 * Real.exp (asmW K K' βs ν (mZero K K' βs ν) ξms) / ν)
  set Pt := √(2 * Real.exp (asmW K K' βt ν (mZero K K' βt ν) ξmt) / ν)
  have hPs10 : 10 ≤ Ps := by linarith [Fs.hPb]
  have hPt10 : 10 ≤ Pt := by linarith [Ft.hPb]
  have hPs0 : 0 < Ps := by linarith
  have hPt0 : 0 < Pt := by linarith
  refine ⟨has1, hat1, hPbs1, hPbt1, hr1, hr2,
    hlog_ge Pbs (by linarith [Fs.hPb]), hlog_ge Pbt (by linarith [Ft.hPb]),
    hPb_bd_s, hPb_bd_t, ξms, hξms0, ξmt, hξmt0, hξms_max, hξmt_max,
    by linarith, by linarith,
    abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
    ?_, ?_, hlog_ge Ps hPs10, hlog_ge Pt hPt10, ?_, ?_⟩
  · rw [div_le_iff₀ hPt0]
    have hPbs_le : Pbs ≤ 2 * Pbt := (div_le_iff₀ hPbt0).mp hr1
    linarith
  · rw [div_le_iff₀ hPs0]
    have hPbt_le : Pbt ≤ 2 * Pbs := (div_le_iff₀ hPbs0).mp hr2
    linarith
  · calc Ps ≤ (13 / 12 : ℝ) * Pbs := hPs_hi
      _ ≤ (13 / 12 : ℝ) * (4 * √as * Real.exp (as / 2)) :=
          mul_le_mul_of_nonneg_left hPb_bd_s (by norm_num)
      _ ≤ 5 * √as * Real.exp (as / 2) := by
          have : 0 ≤ √as * Real.exp (as / 2) := by positivity
          linarith
  · calc Pt ≤ (13 / 12 : ℝ) * Pbt := hPt_hi
      _ ≤ (13 / 12 : ℝ) * (4 * √at' * Real.exp (at' / 2)) :=
          mul_le_mul_of_nonneg_left hPb_bd_t (by norm_num)
      _ ≤ 5 * √at' * Real.exp (at' / 2) := by
          have : 0 ≤ √at' * Real.exp (at' / 2) := by positivity
          linarith

/-- **Corollary `mixedsourcev4:unnormalized` (local logarithmic strip & actual pin transfer,
equation `mixedsourcev4:modalobservation`)**, proved **unconditionally for `hF : ColdFamily K K'`**
for both real functions (`pinRaw / pinNormDenom`) and complex `pairFormDomain` elements (`pinX`):
given `R ≥ 1`, `M > 0`, `K > 0`, and pin weight `ω`, for all sufficiently large profiles `βs, βt`
with `Ps = P_*(a_s)`, `Pt = P_*(a_t)` satisfying `1/R ≤ Ps/Pt ≤ R`:
1. Any local strip bound `≤ S` on `{|η_t| ≤ (2 R K + (R + 1)|c₀| + 1) log P_t}` transfers
   unchanged to `{|η_s| ≤ K log P_s}` (for arbitrary normed-space-valued functions `U`).
2. When `K ≥ M`, the same local bound implies the actual pin estimate
   `|pinRaw ω Ps V / pinNormDenom ω Ps w'_s| ≤ C * S / Ps` (for real `V`) and
   `‖pinX ha_s ω Ps w'_s U‖ ≤ C * S / Ps` (for `U ∈ pairFormDomain ha_s`). -/
theorem mixedsourcev4_local_pin_family (hF : ColdFamily K K')
    {ω : ℝ → ℝ} (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) {R M Ks : ℝ}
    (hR : 1 ≤ R) (hM : 0 < M) (hKs : 0 < Ks) :
    ∃ C > 0, ∃ β₁ > 0, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ βs βt : ℝ, β₁ ≤ βs → β₁ ≤ βt →
      let ys := mZero K K' βs ν
      let yt := mZero K K' βt ν
      let as := ys.2.2.2.1
      let Ps := Pstar as
      let Pt := Pstar yt.2.2.2.1
      let w's := asmW' K K' βs ν ys
      let Ks' := 2 * R * max Ks M + (R + 1) * |innerC0| + 1
      Ps / Pt ≤ R → Pt / Ps ≤ R →
      ∃ ha_s : 0 < as,
        -- (1) Strip value transfer for any normed-space-valued function
        (∀ {E : Type*} [NormedAddCommGroup E] (U : ℝ → E) (S : ℝ),
          (∀ x, 0 ≤ x → |etaCoord innerC0 Pt x| ≤ (2 * R * Ks + (R + 1) * |innerC0| + 1) * Real.log Pt →
            ‖U x‖ ≤ S) →
          ∀ x, 0 ≤ x → |etaCoord innerC0 Ps x| ≤ Ks * Real.log Ps → ‖U x‖ ≤ S) ∧
        -- (2) Actual real pin bound (`mixedsourcev4:modalobservation`)
        (∀ (V : ℝ → ℝ) (S : ℝ),
          (∀ x, 0 ≤ x → |etaCoord innerC0 Pt x| ≤ Ks' * Real.log Pt → |V x| ≤ S) →
          |pinRaw ω Ps V / pinNormDenom ω Ps w's| ≤ C * S / Ps) ∧
        -- (3) Actual complex `R10Defs.pinX` bound on `pairFormDomain ha_s`
        (∀ (U : Lp ℂ 2 (ouMeasure as) × Lp ℂ 2 (ouMeasure as)) (S : ℝ),
          0 ≤ S → pairFormDomain ha_s U →
          (∀ x, 0 ≤ x → |etaCoord innerC0 Pt x| ≤ Ks' * Real.log Pt →
            ‖ouRep ha_s U.1 x‖ ≤ S ∧ ‖ouRep ha_s U.2 x‖ ≤ S) →
          ‖pinX ha_s ω Ps w's U‖ ≤ C * S / Ps) := by
  obtain ⟨C₂, hC₂, βHC_ex⟩ := highv4_coefficients_family hF hω hωs hd₀ hM
  obtain ⟨βHC, hHC⟩ := βHC_ex (1 / 2) (by norm_num)
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hA⟩ := asm_facts hF
  set Cpin : ℝ := 2 * |∫ η, ω η * deriv innerTheta η|⁻¹ * (∫ η, |ω η|)
  have hCpin0 : 0 ≤ Cpin :=
    mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr (abs_nonneg _)))
      (integral_nonneg fun _ => abs_nonneg _)
  set C : ℝ := max C₂ Cpin + 1
  have hC0 : 0 < C := by
    have : 0 ≤ max C₂ Cpin := le_trans hC₂ (le_max_left _ _)
    linarith
  set β₁ : ℝ := max (max βHC (max βZ βA)) (max (Real.exp 1) R + 1)
  have hβ₁0 : 0 < β₁ :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < max (Real.exp 1) R + 1) (le_max_right _ _)
  refine ⟨C, hC0, β₁, hβ₁0, fun ν hν βs βt hs ht hr1 hr2 => ?_⟩
  have hsHC : βHC ≤ βs := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hs
  have hsZ : βZ ≤ βs := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hs
  have hsA : βA ≤ βs := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hs
  have htZ : βZ ≤ βt := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) ht
  have htA : βA ≤ βt := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) ht
  have hsR : max (Real.exp 1) R ≤ βs := by
    have := le_trans (le_max_right _ _) hs; linarith
  have htR : max (Real.exp 1) R ≤ βt := by
    have := le_trans (le_max_right _ _) ht; linarith
  obtain ⟨hys, hys0⟩ := hZ βs hsZ ν hν
  obtain ⟨hyt, hyt0⟩ := hZ βt htZ ν hν
  have Fs := hA βs hsA ν hν _ hys hys0
  have Ft := hA βt htA ν hν _ hyt hyt0
  obtain ⟨-, -, hstrip_sub, -, hpin_near1, hpin_real, -, -, -⟩ := hHC βs hsHC ν hν
  set as := (mZero K K' βs ν).2.2.2.1
  set Ps := Pstar as
  set Pt := Pstar (mZero K K' βt ν).2.2.2.1
  set w's := asmW' K K' βs ν (mZero K K' βs ν)
  have ha_s : 0 < as := by linarith [Fs.ha]
  have hPs0 : 0 < Ps := Fs.Pb_pos
  have hPt0 : 0 < Pt := Ft.Pb_pos
  have hβs_le_Ps : βs ≤ Ps := by
    have h1 := (abs_le.mp Fs.hPβ).1
    have h2 : 50000 * βs ≤ βs * as := by
      have := mul_le_mul_of_nonneg_left Fs.ha Fs.hβ.le; linarith
    linarith [Fs.hβ]
  have hβt_le_Pt : βt ≤ Pt := by
    have h1 := (abs_le.mp Ft.hPβ).1
    have h2 : 50000 * βt ≤ βt * (mZero K K' βt ν).2.2.2.1 := by
      have := mul_le_mul_of_nonneg_left Ft.ha Ft.hβ.le; linarith
    linarith [Ft.hβ]
  have hls : max 1 (Real.log R) ≤ Real.log Ps := by
    have h1 : Real.exp 1 ≤ Ps := (le_max_left _ _).trans (hsR.trans hβs_le_Ps)
    have h2 : R ≤ Ps := (le_max_right _ _).trans (hsR.trans hβs_le_Ps)
    refine max_le ?_ (Real.log_le_log (by linarith) h2)
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have hlt : max 1 (Real.log R) ≤ Real.log Pt := by
    have h1 : Real.exp 1 ≤ Pt := (le_max_left _ _).trans (htR.trans hβt_le_Pt)
    have h2 : R ≤ Pt := (le_max_right _ _).trans (htR.trans hβt_le_Pt)
    refine max_le ?_ (Real.log_le_log (by linarith) h2)
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have hcut_gen : ∀ (K₀ : ℝ), 0 < K₀ → ∀ x, |etaCoord innerC0 Ps x| ≤ K₀ * Real.log Ps →
      |etaCoord innerC0 Pt x| ≤ (2 * R * K₀ + (R + 1) * |innerC0| + 1) * Real.log Pt :=
    (log_cutoffs (Kin := 1) (Kout := 4 * R * (1 + |innerC0| + 1)) hR one_pos le_rfl hPs0 hPt0
      hr1 hr2 hls hlt).2
  refine ⟨ha_s, ?_, ?_, ?_⟩
  · -- (1) General strip transfer
    intro E _ U S hloc x hx0 hηs
    exact hloc x hx0 (hcut_gen Ks hKs x hηs)
  · -- (2) Real pin bound
    intro V S hloc
    have hKM : 0 < max Ks M := lt_of_lt_of_le hM (le_max_right _ _)
    have hV_s : ∀ x, 0 ≤ x → |innerC0 + Ps * (x - 1)| ≤ M * Real.log Ps → |V x| ≤ S := by
      intro x hx0 hηs
      have hηs' : |etaCoord innerC0 Ps x| ≤ max Ks M * Real.log Ps := by
        unfold etaCoord
        have hlogPs : 0 ≤ Real.log Ps := le_trans zero_le_one (le_trans (le_max_left _ _) hls)
        exact hηs.trans (mul_le_mul_of_nonneg_right (le_max_right Ks M) hlogPs)
      exact hloc x hx0 (hcut_gen (max Ks M) hKM x hηs')
    have hS0 : 0 ≤ S := by
      set x₀ : ℝ := 1 - innerC0 / Ps
      have hη0 : innerC0 + Ps * (x₀ - 1) = 0 := by unfold x₀; field_simp; ring
      have hsub0 := hstrip_sub x₀ (by rw [hη0, abs_zero]; norm_num)
      exact le_trans (abs_nonneg _) (hV_s x₀ hsub0.1.le hsub0.2)
    have hp := hpin_real V S hV_s
    have hC2C : C₂ ≤ C := (le_max_left C₂ Cpin).trans (by linarith)
    exact hp.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC2C hS0) hPs0.le)
  · -- (3) Complex `pinX` bound on `pairFormDomain ha_s`
    intro U S hS0 hdom hloc
    have hKM : 0 < max Ks M := lt_of_lt_of_le hM (le_max_right _ _)
    have hstrip_U : stripSup ha_s Ps M U ≤ S := by
      refine stripSup_le hS0 fun x hx => ?_
      have hηs' : |etaCoord innerC0 Ps x| ≤ max Ks M * Real.log Ps := by
        unfold etaCoord
        have hlogPs : 0 ≤ Real.log Ps := le_trans zero_le_one (le_trans (le_max_left _ _) hls)
        exact hx.2.trans (mul_le_mul_of_nonneg_right (le_max_right Ks M) hlogPs)
      exact hloc x hx.1 (hcut_gen (max Ks M) hKM x hηs')
    have hpin_pos : ∀ x, |innerC0 + Ps * (x - 1)| ≤ 1 → 0 < x := fun x hx => (hstrip_sub x hx).1
    have hpin_mem : ∀ x, |innerC0 + Ps * (x - 1)| ≤ 1 → x ∈ obsStrip Ps M := fun x hx =>
      ⟨(hstrip_sub x hx).1.le, (hstrip_sub x hx).2⟩
    have hpb := pinX_bound_of_stripSup (ha := ha_s) (ω := ω) (w' := w's) (P := Ps) (M := M)
      hPs0 hω hωs hpin_pos hpin_mem hdom
    have hden_ge : (1 / 2 : ℝ) ≤ |pinNormDenom ω Ps w's| := by
      unfold pinNormDenom
      have h1 := (abs_le.mp hpin_near1).1
      rw [abs_of_pos (by linarith)]
      linarith
    have hden_inv : |pinNormDenom ω Ps w's|⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) two_pos]
      linarith
    have hCpin_le : |pinNormDenom ω Ps w's|⁻¹ * |∫ η, ω η * deriv innerTheta η|⁻¹ * (∫ η, |ω η|) ≤ C := by
      have h1 : |pinNormDenom ω Ps w's|⁻¹ * |∫ η, ω η * deriv innerTheta η|⁻¹ * (∫ η, |ω η|) ≤ Cpin := by
        unfold Cpin
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hden_inv (inv_nonneg.mpr (abs_nonneg _)))
          (integral_nonneg fun _ => abs_nonneg _)
      exact h1.trans ((le_max_right C₂ Cpin).trans (by linarith))
    calc ‖pinX ha_s ω Ps w's U‖
        ≤ (|pinNormDenom ω Ps w's|⁻¹ * |∫ η, ω η * deriv innerTheta η|⁻¹ * (∫ η, |ω η|)) / Ps *
            stripSup ha_s Ps M U := hpb
      _ ≤ (C / Ps) * S :=
          mul_le_mul (div_le_div_of_nonneg_right hCpin_le hPs0.le) hstrip_U
            (stripSup_nonneg ha_s Ps M U) (by positivity)
      _ = C * S / Ps := by ring

end ConstructedFamilyRatioAndPin

/-! ### Part 2: Theorem `mixedsourcev4:theorem` -/

section MixedSourceTheorem

/-- Bundle of the own-profile physical envelope inputs (`mixedsourcev4:ownbounds`,
`mixedsourcev4:globalpoint`, `mixedsourcev4:ownfueltail`) supplied by Theorems
`centralenvv4:spatial` / `geomprepv4:theorem` for a physical column `g = (gu, gv)` at profile
`(a, P)` with decay exponent `α ≥ 1/2`, polynomial growth power `q₀ ≥ 0`, and hot cut `K_in`. -/
structure OwnSourceEnvelope (a P c₀ H J Kin α q₀ K₀ m₀ : ℝ) (gu gv : ℝ → ℝ) : Prop where
  hu : Measurable gu
  hv : Measurable gv
  hInt : IntegrableOn (fun x => (gu x ^ 2 + gv x ^ 2) * gw a x) (Ioi 0)
  hL2 : √(∫ x in Ioi 0, (gu x ^ 2 + gv x ^ 2) * gw a x) ≤ K₀ * (1 + a) ^ m₀ * P ^ (-α)
  hcpt : ∀ x ∈ Icc (0 : ℝ) 3, √(gu x ^ 2 + gv x ^ 2) ≤ K₀ * (1 + a) ^ m₀
  hhot : ∀ x, 0 ≤ x → cutX c₀ P Kin ≤ x → |gu x| ≤ K₀ * (1 + a) ^ m₀ * P ^ (-H) * (1 + x) ^ J
  henv : ∀ x, 0 ≤ x → √(gu x ^ 2 + gv x ^ 2) ≤ K₀ * (1 + a) ^ m₀ * (1 + x) ^ q₀

/-- Unsquared nearby transfer for a single normalized physical source column `g_t = (gu, gv)`
(core engine of Theorem `mixedsourcev4:theorem`): gives `PreparedBound`, unsquared weighted
`X_s²` norm `≤ N_q(a_s) P_s^{-α}`, and unsquared remote tail `≤ N_{q,A}(a_s) P_s^{-A}` beyond
`transferRadius 0 A`. -/
theorem mixedsourcev4_source_transfer {R c₀ H J Kin Kout α q₀ q A K₀ m₀ cP : ℝ}
    (hR : 1 ≤ R) (hH : 0 ≤ H) (hKin : 0 < Kin) (hKout : 4 * R * (Kin + |c₀| + 1) ≤ Kout)
    (hα : 1 / 2 ≤ α) (hq₀ : 0 ≤ q₀) (hq : 0 ≤ q) (hA : 0 ≤ A) (hK₀ : 0 ≤ K₀) (hm₀ : 0 ≤ m₀)
    (hcP : 0 < cP) :
    ∃ C m : ℝ, 0 ≤ C ∧ 0 ≤ m ∧
      ∀ {as at' Ps Pt : ℝ} {gu gv : ℝ → ℝ},
        1 ≤ as → |as - at'| ≤ 1 → 1 ≤ Ps → 0 < Pt →
        Ps / Pt ≤ R → Pt / Ps ≤ R →
        max 1 (Real.log R) ≤ Real.log Ps → max 1 (Real.log R) ≤ Real.log Pt →
        Ps ≤ cP * √as * Real.exp (as / 2) →
        OwnSourceEnvelope at' Pt c₀ H J Kin α q₀ K₀ m₀ gu gv →
        PreparedBound as Ps c₀ H J Kout (C * (1 + as) ^ m) gu gv ∧
        IntegrableOn (fun x => (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw as x) (Ioi 0) ∧
        √(∫ x in Ioi 0, (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw as x) ≤
          C * (1 + as) ^ m * Ps ^ (-α) ∧
        √(∫ x in Ioi (transferRadius 0 A),
            (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw as x) ≤
          C * (1 + as) ^ m * Ps ^ (-A) := by
  obtain ⟨C0, m0, hC0, hm0, hT⟩ :=
    prepared_transfer hR hH hKin hKout hα hq₀ hq hA hK₀ hm₀ hcP
  refine ⟨max C0 (√C0), m0, le_trans hC0 (le_max_left _ _), hm0, ?_⟩
  intro as at' Ps Pt gu gv has hdiff hPs hPt hn1 hn2 hls hlt hscale henv
  have hPs0 : 0 < Ps := by linarith
  have h1as : 1 ≤ 1 + as := by linarith
  have hL2_sq : ∫ x in Ioi 0, (gu x ^ 2 + gv x ^ 2) * gw at' x ≤
      (K₀ * (1 + at') ^ m₀ * Pt ^ (-α)) ^ 2 := by
    have hI0 : 0 ≤ ∫ x in Ioi 0, (gu x ^ 2 + gv x ^ 2) * gw at' x :=
      setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (by positivity) (gw_pos _ _).le
    rw [← Real.sq_sqrt hI0]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) henv.hL2 2
  obtain ⟨hpb, hint, hwq, htail⟩ :=
    hT has hdiff hPs hPt hn1 hn2 hls hlt hscale henv.hu henv.hv henv.hInt hL2_sq henv.hcpt
      henv.hhot henv.henv
  have hC_ge : C0 ≤ max C0 (√C0) := le_max_left _ _
  have hsC_ge : √C0 ≤ max C0 (√C0) := le_max_right _ _
  have hm_half : (1 + as) ^ (m0 / 2) ≤ (1 + as) ^ m0 :=
    Real.rpow_le_rpow_of_exponent_le h1as (by linarith)
  have hpb' : PreparedBound as Ps c₀ H J Kout (max C0 (√C0) * (1 + as) ^ m0) gu gv := by
    have hmul : C0 * (1 + as) ^ m0 ≤ max C0 (√C0) * (1 + as) ^ m0 :=
      mul_le_mul_of_nonneg_right hC_ge (Real.rpow_nonneg (by linarith) _)
    exact ⟨hpb.1, hpb.2.1.trans hmul, fun x hx => (hpb.2.2.1 x hx).trans hmul,
      fun x hx0 hxc => (hpb.2.2.2 x hx0 hxc).trans hmul⟩
  refine ⟨hpb', hint, ?_, ?_⟩
  · have hrhs : √(C0 * (1 + as) ^ m0 * Ps ^ (-(2 * α))) =
        √C0 * (1 + as) ^ (m0 / 2) * Ps ^ (-α) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hC0,
        Real.sqrt_eq_rpow ((1 + as) ^ m0), ← Real.rpow_mul (by linarith),
        Real.sqrt_eq_rpow (Ps ^ _), ← Real.rpow_mul hPs0.le]
      rw [show m0 * (1 / 2 : ℝ) = m0 / 2 by ring, show -(2 * α) * (1 / 2 : ℝ) = -α by ring]
    calc √(∫ x in Ioi 0, (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw as x)
        ≤ √(C0 * (1 + as) ^ m0 * Ps ^ (-(2 * α))) := Real.sqrt_le_sqrt hwq
      _ = √C0 * (1 + as) ^ (m0 / 2) * Ps ^ (-α) := hrhs
      _ ≤ max C0 (√C0) * (1 + as) ^ m0 * Ps ^ (-α) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hsC_ge hm_half (Real.rpow_nonneg (by linarith) _) (by positivity))
            (Real.rpow_nonneg hPs0.le _)
  · have hrhs : √(C0 * (1 + as) ^ m0 * Ps ^ (-(2 * A))) =
        √C0 * (1 + as) ^ (m0 / 2) * Ps ^ (-A) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hC0,
        Real.sqrt_eq_rpow ((1 + as) ^ m0), ← Real.rpow_mul (by linarith),
        Real.sqrt_eq_rpow (Ps ^ _), ← Real.rpow_mul hPs0.le]
      rw [show m0 * (1 / 2 : ℝ) = m0 / 2 by ring, show -(2 * A) * (1 / 2 : ℝ) = -A by ring]
    calc √(∫ x in Ioi (transferRadius 0 A),
            (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw as x)
        ≤ √(C0 * (1 + as) ^ m0 * Ps ^ (-(2 * A))) := Real.sqrt_le_sqrt htail
      _ = √C0 * (1 + as) ^ (m0 / 2) * Ps ^ (-A) := hrhs
      _ ≤ max C0 (√C0) * (1 + as) ^ m0 * Ps ^ (-A) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hsC_ge hm_half (Real.rpow_nonneg (by linarith) _) (by positivity))
            (Real.rpow_nonneg hPs0.le _)

/-- **Theorem `mixedsourcev4:theorem`** (*Nearby transfer of the actual prepared geometric and
modal sources*, paper lines 19712–19851):
Fix `H ≥ 6`, `J ≥ 3`, `R ≥ 1`, `K_in > 0`, `K_out ≥ 4 R (K_in + |c₀| + 1)`, `q ≥ 0`, `A ≥ 0`.
For any nearby pair `(a_s, P_s), (a_t, P_t)` satisfying (`mixedsourcev4:near`), and any six
normalized physical columns
- the five `O(P^{-1})` normalized sources (`g₁ = DM_i/P_b, g₂ = Dφ̇_i/P_b, g₃ = DF_a/P_b²,
  g₄ = DG/P_b², g₅ = Ḟ_a/P_b²`) satisfying the own-profile envelope with `α = 1, q₀ = 3`,
- the `O(P^{-1/2})` normalized modal column `g_M = M_i/√P_b` satisfying the own-profile envelope
  with `α = 1/2, q₀ = 2`,
every source satisfies (`mixedsourcev4:preparedtransfer`) and (`mixedsourcev4:Mprepared`) with
arbitrary polynomial spatial weight `(1 + x)^q` and arbitrary remote tail `P_s^{-A}` beyond
`transferRadius 0 A`, symmetrically upon interchanging `s` and `t`. -/
theorem mixedsourcev4_theorem {R c₀ H J Kin Kout q A K₀ m₀ cP : ℝ}
    (hR : 1 ≤ R) (hH : 6 ≤ H) (_hJ : 3 ≤ J) (hKin : 0 < Kin)
    (hKout : 4 * R * (Kin + |c₀| + 1) ≤ Kout) (hq : 0 ≤ q) (hA : 0 ≤ A)
    (hK₀ : 0 ≤ K₀) (hm₀ : 0 ≤ m₀) (hcP : 0 < cP) :
    ∃ C m : ℝ, 0 ≤ C ∧ 0 ≤ m ∧
      ∀ {as at' Ps Pt : ℝ},
        1 ≤ as → 1 ≤ at' → |as - at'| ≤ 1 → 1 ≤ Ps → 1 ≤ Pt →
        Ps / Pt ≤ R → Pt / Ps ≤ R →
        max 1 (Real.log R) ≤ Real.log Ps → max 1 (Real.log R) ≤ Real.log Pt →
        Ps ≤ cP * √as * Real.exp (as / 2) → Pt ≤ cP * √at' * Real.exp (at' / 2) →
        -- (1) Any of the five `O(P^{-1})` normalized sources `g_t ∈ {DM_i/P_b, Dφ̇_i/P_b, DF_a/P_b², DG/P_b², Ḟ_a/P_b²}`
        (∀ (gu gv : ℝ → ℝ),
          OwnSourceEnvelope at' Pt c₀ H J Kin 1 3 K₀ m₀ gu gv →
          PreparedBound as Ps c₀ H J Kout (C * (1 + as) ^ m) gu gv ∧
          IntegrableOn (fun x => (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw as x) (Ioi 0) ∧
          √(∫ x in Ioi 0, (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw as x) ≤
            C * (1 + as) ^ m / Ps ∧
          √(∫ x in Ioi (transferRadius 0 A),
              (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw as x) ≤
            C * (1 + as) ^ m * Ps ^ (-A)) ∧
        -- (2) Symmetry (`s ↔ t`) for the five `O(P^{-1})` normalized sources
        (∀ (gu gv : ℝ → ℝ),
          OwnSourceEnvelope as Ps c₀ H J Kin 1 3 K₀ m₀ gu gv →
          PreparedBound at' Pt c₀ H J Kout (C * (1 + at') ^ m) gu gv ∧
          IntegrableOn (fun x => (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw at' x) (Ioi 0) ∧
          √(∫ x in Ioi 0, (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw at' x) ≤
            C * (1 + at') ^ m / Pt ∧
          √(∫ x in Ioi (transferRadius 0 A),
              (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw at' x) ≤
            C * (1 + at') ^ m * Pt ^ (-A)) ∧
        -- (3) The normalized modal column `g_{M,t} = M_i(t) / √P_b(t)`
        (∀ (gu gv : ℝ → ℝ),
          OwnSourceEnvelope at' Pt c₀ H J Kin (1 / 2) 2 K₀ m₀ gu gv →
          PreparedBound as Ps c₀ H J Kout (C * (1 + as) ^ m) gu gv ∧
          IntegrableOn (fun x => (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw as x) (Ioi 0) ∧
          √(∫ x in Ioi 0, (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw as x) ≤
            C * (1 + as) ^ m / √Ps ∧
          √(∫ x in Ioi (transferRadius 0 A),
              (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw as x) ≤
            C * (1 + as) ^ m * Ps ^ (-A)) ∧
        -- (4) Symmetry (`s ↔ t`) for `g_{M,s} = M_i(s) / √P_b(s)`
        (∀ (gu gv : ℝ → ℝ),
          OwnSourceEnvelope as Ps c₀ H J Kin (1 / 2) 2 K₀ m₀ gu gv →
          PreparedBound at' Pt c₀ H J Kout (C * (1 + at') ^ m) gu gv ∧
          IntegrableOn (fun x => (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw at' x) (Ioi 0) ∧
          √(∫ x in Ioi 0, (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw at' x) ≤
            C * (1 + at') ^ m / √Pt ∧
          √(∫ x in Ioi (transferRadius 0 A),
              (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw at' x) ≤
            C * (1 + at') ^ m * Pt ^ (-A)) := by
  obtain ⟨C1, m1, hC1, hm1, hT1⟩ := mixedsourcev4_source_transfer (H := H) (J := J) (α := 1) (q₀ := 3)
    hR (by linarith) hKin hKout (by norm_num) (by norm_num) hq hA hK₀ hm₀ hcP
  obtain ⟨C2, m2, hC2, hm2, hT2⟩ := mixedsourcev4_source_transfer (H := H) (J := J) (α := 1 / 2) (q₀ := 2)
    hR (by linarith) hKin hKout le_rfl (by norm_num) hq hA hK₀ hm₀ hcP
  refine ⟨max C1 C2, max m1 m2, le_trans hC1 (le_max_left _ _), le_trans hm1 (le_max_left _ _), ?_⟩
  intro as at' Ps Pt has hat hdiff hPs hPt hn1 hn2 hls hlt hscale_s hscale_t
  have hPs0 : 0 < Ps := by linarith
  have hPt0 : 0 < Pt := by linarith
  have hdiff' : |at' - as| ≤ 1 := by rwa [abs_sub_comm]
  have hup : ∀ {C' m' a : ℝ}, 0 ≤ C' → C' ≤ max C1 C2 → m' ≤ max m1 m2 → 1 ≤ a →
      C' * (1 + a) ^ m' ≤ max C1 C2 * (1 + a) ^ max m1 m2 := fun {C' m' a} hC' hCle hmle ha =>
    mul_le_mul hCle (Real.rpow_le_rpow_of_exponent_le (by linarith) hmle)
      (Real.rpow_nonneg (by linarith) _) (le_trans hC' hCle)
  have hpb_mono : ∀ {a P N₁ N₂ : ℝ} {gu gv : ℝ → ℝ}, N₁ ≤ N₂ →
      PreparedBound a P c₀ H J Kout N₁ gu gv → PreparedBound a P c₀ H J Kout N₂ gu gv :=
    fun hle hp => ⟨hp.1, hp.2.1.trans hle, fun x hx => (hp.2.2.1 x hx).trans hle,
      fun x hx0 hxc => (hp.2.2.2 x hx0 hxc).trans hle⟩
  have hrpow_neg1 : ∀ {P : ℝ}, 0 < P → P ^ (-(1 : ℝ)) = P⁻¹ := fun hP => by
    rw [Real.rpow_neg hP.le, Real.rpow_one]
  have hrpow_neghalf : ∀ {P : ℝ}, 0 < P → P ^ (-(1 / 2 : ℝ)) = (√P)⁻¹ := fun hP => by
    rw [Real.rpow_neg hP.le, Real.sqrt_eq_rpow]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro gu gv henv
    obtain ⟨hp, hi, hw, htl⟩ := hT1 has hdiff hPs hPt0 hn1 hn2 hls hlt hscale_s henv
    have hle := hup hC1 (le_max_left _ _) (le_max_left _ _) has
    rw [hrpow_neg1 hPs0, ← div_eq_mul_inv] at hw
    exact ⟨hpb_mono hle hp, hi, hw.trans (div_le_div_of_nonneg_right hle hPs0.le),
      htl.trans (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hPs0.le _))⟩
  · intro gu gv henv
    obtain ⟨hp, hi, hw, htl⟩ := hT1 hat hdiff' hPt hPs0 hn2 hn1 hlt hls hscale_t henv
    have hle := hup hC1 (le_max_left _ _) (le_max_left _ _) hat
    rw [hrpow_neg1 hPt0, ← div_eq_mul_inv] at hw
    exact ⟨hpb_mono hle hp, hi, hw.trans (div_le_div_of_nonneg_right hle hPt0.le),
      htl.trans (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hPt0.le _))⟩
  · intro gu gv henv
    obtain ⟨hp, hi, hw, htl⟩ := hT2 has hdiff hPs hPt0 hn1 hn2 hls hlt hscale_s henv
    have hle := hup hC2 (le_max_right _ _) (le_max_right _ _) has
    rw [hrpow_neghalf hPs0, ← div_eq_mul_inv] at hw
    exact ⟨hpb_mono hle hp, hi, hw.trans (div_le_div_of_nonneg_right hle (Real.sqrt_nonneg _)),
      htl.trans (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hPs0.le _))⟩
  · intro gu gv henv
    obtain ⟨hp, hi, hw, htl⟩ := hT2 hat hdiff' hPt hPs0 hn2 hn1 hlt hls hscale_t henv
    have hle := hup hC2 (le_max_right _ _) (le_max_right _ _) hat
    rw [hrpow_neghalf hPt0, ← div_eq_mul_inv] at hw
    exact ⟨hpb_mono hle hp, hi, hw.trans (div_le_div_of_nonneg_right hle (Real.sqrt_nonneg _)),
      htl.trans (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hPt0.le _))⟩

end MixedSourceTheorem

/-! ### Part 3: Corollary `mixedsourcev4:unnormalized` -/

section MixedSourceUnnormalized

/-- Helper: scaling a column `(gu, gv)` by a scalar `c ≥ 0` scales both its weighted `X_s²` norm
and its `PreparedBound` by `c`. -/
lemma preparedBound_smul {a P c₀ H J K N c : ℝ} {gu gv : ℝ → ℝ} (hc : 0 ≤ c)
    (hp : PreparedBound a P c₀ H J K N gu gv) :
    PreparedBound a P c₀ H J K (c * N) (fun x => c * gu x) (fun x => c * gv x) := by
  have heq : (fun x => ((c * gu x) ^ 2 + (c * gv x) ^ 2) * gw a x) =
      fun x => c ^ 2 * ((gu x ^ 2 + gv x ^ 2) * gw a x) := by
    funext x; ring
  refine ⟨by rw [heq]; exact hp.1.const_mul (c ^ 2), ?_, ?_, ?_⟩
  · rw [heq, integral_const_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
    calc √P * (c * √(∫ x in Ioi 0, (gu x ^ 2 + gv x ^ 2) * gw a x))
        = c * (√P * √(∫ x in Ioi 0, (gu x ^ 2 + gv x ^ 2) * gw a x)) := by ring
      _ ≤ c * N := mul_le_mul_of_nonneg_left hp.2.1 hc
  · intro x hx
    rw [show (c * gu x) ^ 2 + (c * gv x) ^ 2 = c ^ 2 * (gu x ^ 2 + gv x ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
    exact mul_le_mul_of_nonneg_left (hp.2.2.1 x hx) hc
  · intro x hx0 hxc
    rw [abs_mul, abs_of_nonneg hc]
    calc P ^ H * ((1 + x) ^ (-J) * (c * |gu x|))
        = c * (P ^ H * ((1 + x) ^ (-J) * |gu x|)) := by ring
      _ ≤ c * N := mul_le_mul_of_nonneg_left (hp.2.2.2 x hx0 hxc) hc

lemma weighted_pair_norm_smul {a q c : ℝ} {gu gv : ℝ → ℝ} (hc : 0 ≤ c) :
    √(∫ x in Ioi (0 : ℝ), (1 + x) ^ (2 * q) * ((c * gu x) ^ 2 + (c * gv x) ^ 2) * gw a x) =
      c * √(∫ x in Ioi (0 : ℝ), (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw a x) := by
  have heq : (fun x => (1 + x) ^ (2 * q) * ((c * gu x) ^ 2 + (c * gv x) ^ 2) * gw a x) =
      fun x => c ^ 2 * ((1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw a x) := by
    funext x; ring
  rw [heq, integral_const_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-- **Corollary `mixedsourcev4:unnormalized`** (*Unnormalized columns, local samples, and actual
parameter range*, paper lines 19853–19902):
Under the nearby-pair assumptions of Theorem `mixedsourcev4:theorem`, given the unnormalized
physical columns `DM_i(t), Dφ̇_i(t), DF_a(t), DG(t), Ḟ_a(t), M_i(t)` whose normalized counterparts
(`÷ P_b(t)`, `÷ P_b(t)²`, `÷ √P_b(t)`) satisfy the own-profile envelopes of `mixedsourcev4:theorem`,
with `R_b⁻¹ ≤ P_b(t)/P_t ≤ R_b` and `R_b⁻¹ ≤ P_b(s)/P_s ≤ R_b`:
1. `‖(1+x)^q DM_i(t)‖_{X_s²} + ‖(1+x)^q Dφ̇_i(t)‖_{X_s²} ≤ N_q(a_s)`
2. `‖(1+x)^q DF_a(t)‖_{X_s²} + ‖(1+x)^q DG(t)‖_{X_s²} + ‖(1+x)^q Ḟ_a(t)‖_{X_s²} ≤ N_q(a_s) P_s`
3. `‖(1+x)^q M_i(t)‖_{X_s²} ≤ N_q(a_s)` and `‖M_i(t)‖_{𝒢_s^{H,J,K_out}} ≤ N(a_s) √P_s`
4. Replacing `P_b(t)` by `P_b(s)` in any normalized column (`÷ P_b`, `÷ P_b²`, `÷ √P_b`) leaves
   all `𝒢_s` and weighted `X_s²` bounds unchanged up to a fixed constant depending only on `R, R_b`.
(The local logarithmic strip & actual pin estimates and the `R = 4` automatic ratio for the
constructed family are proved unconditionally in `mixedsourcev4_local_pin_family` and
`mixedsourcev4_ratio_four_family` above.) -/
theorem mixedsourcev4_unnormalized {R Rb c₀ H J Kin Kout q A K₀ m₀ cP : ℝ}
    (hR : 1 ≤ R) (hRb : 1 ≤ Rb) (hH : 6 ≤ H) (hJ : 3 ≤ J) (hKin : 0 < Kin)
    (hKout : 4 * R * (Kin + |c₀| + 1) ≤ Kout) (hq : 0 ≤ q) (hA : 0 ≤ A)
    (hK₀ : 0 ≤ K₀) (hm₀ : 0 ≤ m₀) (hcP : 0 < cP) :
    ∃ C m : ℝ, 0 ≤ C ∧ 0 ≤ m ∧
      ∀ {as at' Ps Pt Pbs Pbt : ℝ},
        1 ≤ as → 1 ≤ at' → |as - at'| ≤ 1 → 1 ≤ Ps → 1 ≤ Pt → 0 < Pbs → 0 < Pbt →
        Ps / Pt ≤ R → Pt / Ps ≤ R →
        Pbt / Pt ≤ Rb → Pt / Pbt ≤ Rb →
        Pbs / Ps ≤ Rb → Ps / Pbs ≤ Rb →
        max 1 (Real.log R) ≤ Real.log Ps → max 1 (Real.log R) ≤ Real.log Pt →
        Ps ≤ cP * √as * Real.exp (as / 2) → Pt ≤ cP * √at' * Real.exp (at' / 2) →
        ∀ {DMu DMv Dpu Dpv DFu DFv DGu DGv Fdu Fdv Mu Mv : ℝ → ℝ},
          OwnSourceEnvelope at' Pt c₀ H J Kin 1 3 K₀ m₀ (fun x => DMu x / Pbt) (fun x => DMv x / Pbt) →
          OwnSourceEnvelope at' Pt c₀ H J Kin 1 3 K₀ m₀ (fun x => Dpu x / Pbt) (fun x => Dpv x / Pbt) →
          OwnSourceEnvelope at' Pt c₀ H J Kin 1 3 K₀ m₀ (fun x => DFu x / Pbt ^ 2) (fun x => DFv x / Pbt ^ 2) →
          OwnSourceEnvelope at' Pt c₀ H J Kin 1 3 K₀ m₀ (fun x => DGu x / Pbt ^ 2) (fun x => DGv x / Pbt ^ 2) →
          OwnSourceEnvelope at' Pt c₀ H J Kin 1 3 K₀ m₀ (fun x => Fdu x / Pbt ^ 2) (fun x => Fdv x / Pbt ^ 2) →
          OwnSourceEnvelope at' Pt c₀ H J Kin (1 / 2) 2 K₀ m₀ (fun x => Mu x / √Pbt) (fun x => Mv x / √Pbt) →
          -- (1) `‖(1+x)^q DM_i(t)‖_{X_s²} + ‖(1+x)^q Dφ̇_i(t)‖_{X_s²} ≤ N_q(a_s)`
          √(∫ x in Ioi 0, (1 + x) ^ (2 * q) * (DMu x ^ 2 + DMv x ^ 2) * gw as x) +
            √(∫ x in Ioi 0, (1 + x) ^ (2 * q) * (Dpu x ^ 2 + Dpv x ^ 2) * gw as x) ≤
              C * (1 + as) ^ m ∧
          -- (2) `‖(1+x)^q DF_a(t)‖_{X_s²} + ‖(1+x)^q DG(t)‖_{X_s²} + ‖(1+x)^q Ḟ_a(t)‖_{X_s²} ≤ N_q(a_s) P_s`
          √(∫ x in Ioi 0, (1 + x) ^ (2 * q) * (DFu x ^ 2 + DFv x ^ 2) * gw as x) +
            √(∫ x in Ioi 0, (1 + x) ^ (2 * q) * (DGu x ^ 2 + DGv x ^ 2) * gw as x) +
            √(∫ x in Ioi 0, (1 + x) ^ (2 * q) * (Fdu x ^ 2 + Fdv x ^ 2) * gw as x) ≤
              C * (1 + as) ^ m * Ps ∧
          -- (3) `‖(1+x)^q M_i(t)‖_{X_s²} ≤ N_q(a_s)` and `‖M_i(t)‖_{𝒢_s} ≤ N(a_s) √P_s`
          √(∫ x in Ioi 0, (1 + x) ^ (2 * q) * (Mu x ^ 2 + Mv x ^ 2) * gw as x) ≤
            C * (1 + as) ^ m ∧
          PreparedBound as Ps c₀ H J Kout (C * (1 + as) ^ m * √Ps) Mu Mv ∧
          -- (4) Replacing `P_b(t)` by `P_b(s)` leaves normalized bounds unchanged up to a fixed factor
          PreparedBound as Ps c₀ H J Kout (C * (1 + as) ^ m) (fun x => DMu x / Pbs) (fun x => DMv x / Pbs) ∧
          PreparedBound as Ps c₀ H J Kout (C * (1 + as) ^ m) (fun x => DFu x / Pbs ^ 2) (fun x => DFv x / Pbs ^ 2) ∧
          PreparedBound as Ps c₀ H J Kout (C * (1 + as) ^ m) (fun x => Mu x / √Pbs) (fun x => Mv x / √Pbs) := by
  obtain ⟨C0, m0, hC0, hm0, hThm⟩ := mixedsourcev4_theorem hR hH hJ hKin hKout hq hA hK₀ hm₀ hcP
  set Kscale : ℝ := 3 * (R * Rb ^ 2) ^ 2
  refine ⟨Kscale * C0, m0, by positivity, hm0, ?_⟩
  intro as at' Ps Pt Pbs Pbt has hat hdiff hPs hPt hPbs0 hPbt0 hn1 hn2 hbt1 hbt2 hbs1 hbs2
    hls hlt hsc_s hsc_t DMu DMv Dpu Dpv DFu DFv DGu DGv Fdu Fdv Mu Mv
    eDM eDp eDF eDG eFd eM
  have hPs0 : 0 < Ps := by linarith
  have hPt0 : 0 < Pt := by linarith
  have hR0 : 0 < R := by linarith
  have hRb0 : 0 < Rb := by linarith
  have hPbt_Ps : Pbt ≤ R * Rb * Ps := by
    have h1 : Pbt ≤ Rb * Pt := (div_le_iff₀ hPt0).mp hbt1
    have h2 : Pt ≤ R * Ps := (div_le_iff₀ hPs0).mp hn2
    calc Pbt ≤ Rb * Pt := h1
      _ ≤ Rb * (R * Ps) := mul_le_mul_of_nonneg_left h2 hRb0.le
      _ = R * Rb * Ps := by ring
  have hPbt_Pbs : Pbt / Pbs ≤ R * Rb ^ 2 := by
    have h1 : Ps ≤ Rb * Pbs := (div_le_iff₀ hPbs0).mp hbs2
    rw [div_le_iff₀ hPbs0]
    calc Pbt ≤ R * Rb * Ps := hPbt_Ps
      _ ≤ R * Rb * (Rb * Pbs) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = R * Rb ^ 2 * Pbs := by ring
  have hRRb1 : 1 ≤ R * Rb := one_le_mul_of_one_le_of_one_le hR hRb
  have hRRb2_1 : 1 ≤ R * Rb ^ 2 := one_le_mul_of_one_le_of_one_le hR (one_le_pow₀ hRb)
  have hRRb_le_K : R * Rb ≤ Kscale := by
    unfold Kscale
    have h1 : R * Rb ≤ R * Rb ^ 2 := by nlinarith
    have h2 : R * Rb ^ 2 ≤ (R * Rb ^ 2) ^ 2 := le_self_pow₀ hRRb2_1 (by norm_num)
    linarith
  have hRRb2_le_K : R * Rb ^ 2 ≤ Kscale := by
    unfold Kscale
    have h2 : R * Rb ^ 2 ≤ (R * Rb ^ 2) ^ 2 := le_self_pow₀ hRRb2_1 (by norm_num)
    linarith
  obtain ⟨hT1, -, hTM, -⟩ := hThm has hat hdiff hPs hPt hn1 hn2 hls hlt hsc_s hsc_t
  obtain ⟨pDM, -, wDM, -⟩ := hT1 _ _ eDM
  obtain ⟨-, -, wDp, -⟩ := hT1 _ _ eDp
  obtain ⟨pDF, -, wDF, -⟩ := hT1 _ _ eDF
  obtain ⟨-, -, wDG, -⟩ := hT1 _ _ eDG
  obtain ⟨-, -, wFd, -⟩ := hT1 _ _ eFd
  obtain ⟨pM, -, wM, -⟩ := hTM _ _ eM
  set N0 : ℝ := C0 * (1 + as) ^ m0
  have hN0 : 0 ≤ N0 := by positivity
  -- Helper: recover unnormalized weighted norm from `Pbt ^ k`-normalized norm
  have hscale_L2 : ∀ {c : ℝ} {u v : ℝ → ℝ}, 0 < c →
      √(∫ x in Ioi 0, (1 + x) ^ (2 * q) * (u x ^ 2 + v x ^ 2) * gw as x) =
        c * √(∫ x in Ioi 0, (1 + x) ^ (2 * q) * ((u x / c) ^ 2 + (v x / c) ^ 2) * gw as x) := by
    intro c u v hc
    have e1 : u = fun x => c * (u x / c) := funext fun x => (mul_div_cancel₀ _ hc.ne').symm
    have e2 : v = fun x => c * (v x / c) := funext fun x => (mul_div_cancel₀ _ hc.ne').symm
    conv_lhs => rw [e1, e2]
    exact weighted_pair_norm_smul hc.le
  have hDM_u : √(∫ x in Ioi 0, (1 + x) ^ (2 * q) * (DMu x ^ 2 + DMv x ^ 2) * gw as x) ≤
      R * Rb * N0 := by
    rw [hscale_L2 hPbt0]
    calc Pbt * √(∫ x in Ioi 0, (1 + x) ^ (2 * q) * ((DMu x / Pbt) ^ 2 + (DMv x / Pbt) ^ 2) * gw as x)
        ≤ Pbt * (N0 / Ps) := mul_le_mul_of_nonneg_left wDM hPbt0.le
      _ = (Pbt / Ps) * N0 := by ring
      _ ≤ (R * Rb) * N0 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hPs0).mpr hPbt_Ps) hN0
  have hDp_u : √(∫ x in Ioi 0, (1 + x) ^ (2 * q) * (Dpu x ^ 2 + Dpv x ^ 2) * gw as x) ≤
      R * Rb * N0 := by
    rw [hscale_L2 hPbt0]
    calc Pbt * √(∫ x in Ioi 0, (1 + x) ^ (2 * q) * ((Dpu x / Pbt) ^ 2 + (Dpv x / Pbt) ^ 2) * gw as x)
        ≤ Pbt * (N0 / Ps) := mul_le_mul_of_nonneg_left wDp hPbt0.le
      _ = (Pbt / Ps) * N0 := by ring
      _ ≤ (R * Rb) * N0 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hPs0).mpr hPbt_Ps) hN0
  have hsq_u : ∀ {u v : ℝ → ℝ},
      √(∫ x in Ioi 0, (1 + x) ^ (2 * q) * ((u x / Pbt ^ 2) ^ 2 + (v x / Pbt ^ 2) ^ 2) * gw as x) ≤
        N0 / Ps →
      √(∫ x in Ioi 0, (1 + x) ^ (2 * q) * (u x ^ 2 + v x ^ 2) * gw as x) ≤
        (R * Rb) ^ 2 * N0 * Ps := by
    intro u v h
    rw [hscale_L2 (sq_pos_of_pos hPbt0)]
    have hP2 : Pbt ^ 2 ≤ (R * Rb * Ps) ^ 2 := pow_le_pow_left₀ hPbt0.le hPbt_Ps 2
    calc Pbt ^ 2 * √(∫ x in Ioi 0, (1 + x) ^ (2 * q) *
            ((u x / Pbt ^ 2) ^ 2 + (v x / Pbt ^ 2) ^ 2) * gw as x)
        ≤ Pbt ^ 2 * (N0 / Ps) := mul_le_mul_of_nonneg_left h (sq_nonneg Pbt)
      _ ≤ (R * Rb * Ps) ^ 2 * (N0 / Ps) := mul_le_mul_of_nonneg_right hP2 (by positivity)
      _ = (R * Rb) ^ 2 * N0 * Ps := by field_simp
  have hsqRRb : √(R * Rb) ≤ R * Rb := by
    rw [Real.sqrt_le_left (by positivity)]; exact le_self_pow₀ hRRb1 (by norm_num)
  have hsqPbt_Ps : √Pbt ≤ √(R * Rb) * √Ps := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hPbt_Ps
  have hM_u : √(∫ x in Ioi 0, (1 + x) ^ (2 * q) * (Mu x ^ 2 + Mv x ^ 2) * gw as x) ≤
      R * Rb * N0 := by
    rw [hscale_L2 (Real.sqrt_pos.mpr hPbt0)]
    calc √Pbt * √(∫ x in Ioi 0, (1 + x) ^ (2 * q) *
            ((Mu x / √Pbt) ^ 2 + (Mv x / √Pbt) ^ 2) * gw as x)
        ≤ √Pbt * (N0 / √Ps) := mul_le_mul_of_nonneg_left wM (Real.sqrt_nonneg _)
      _ ≤ (√(R * Rb) * √Ps) * (N0 / √Ps) := mul_le_mul_of_nonneg_right hsqPbt_Ps (by positivity)
      _ = √(R * Rb) * N0 := by have := (Real.sqrt_pos.mpr hPs0).ne'; field_simp
      _ ≤ R * Rb * N0 := mul_le_mul_of_nonneg_right hsqRRb hN0
  have hpb_mono : ∀ {N₁ N₂ : ℝ} {gu gv : ℝ → ℝ}, N₁ ≤ N₂ →
      PreparedBound as Ps c₀ H J Kout N₁ gu gv → PreparedBound as Ps c₀ H J Kout N₂ gu gv :=
    fun hle hp => ⟨hp.1, hp.2.1.trans hle, fun x hx => (hp.2.2.1 x hx).trans hle,
      fun x hx0 hxc => (hp.2.2.2 x hx0 hxc).trans hle⟩
  have hKN0 : Kscale * N0 = Kscale * C0 * (1 + as) ^ m0 := by dsimp only [N0]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) `DM + Dφ̇`
    have h2 : 2 * (R * Rb) ≤ Kscale := by
      unfold Kscale
      have h1 : R * Rb ≤ R * Rb ^ 2 :=
        mul_le_mul_of_nonneg_left (le_self_pow₀ hRb (by norm_num)) (by positivity)
      have h2 : R * Rb ^ 2 ≤ (R * Rb ^ 2) ^ 2 := le_self_pow₀ hRRb2_1 (by norm_num)
      linarith
    calc √(∫ x in Ioi 0, (1 + x) ^ (2 * q) * (DMu x ^ 2 + DMv x ^ 2) * gw as x) +
          √(∫ x in Ioi 0, (1 + x) ^ (2 * q) * (Dpu x ^ 2 + Dpv x ^ 2) * gw as x)
        ≤ R * Rb * N0 + R * Rb * N0 := add_le_add hDM_u hDp_u
      _ = 2 * (R * Rb) * N0 := by ring
      _ ≤ Kscale * N0 := mul_le_mul_of_nonneg_right h2 hN0
      _ = Kscale * C0 * (1 + as) ^ m0 := hKN0
  · -- (2) `DF + DG + Fdot`
    have h3 : 3 * (R * Rb) ^ 2 ≤ Kscale := by
      unfold Kscale
      have h1 : R * Rb ≤ R * Rb ^ 2 :=
        mul_le_mul_of_nonneg_left (le_self_pow₀ hRb (by norm_num)) (by positivity)
      have h2 : (R * Rb) ^ 2 ≤ (R * Rb ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      linarith
    calc √(∫ x in Ioi 0, (1 + x) ^ (2 * q) * (DFu x ^ 2 + DFv x ^ 2) * gw as x) +
          √(∫ x in Ioi 0, (1 + x) ^ (2 * q) * (DGu x ^ 2 + DGv x ^ 2) * gw as x) +
          √(∫ x in Ioi 0, (1 + x) ^ (2 * q) * (Fdu x ^ 2 + Fdv x ^ 2) * gw as x)
        ≤ (R * Rb) ^ 2 * N0 * Ps + (R * Rb) ^ 2 * N0 * Ps + (R * Rb) ^ 2 * N0 * Ps :=
          add_le_add (add_le_add (hsq_u wDF) (hsq_u wDG)) (hsq_u wFd)
      _ = 3 * (R * Rb) ^ 2 * N0 * Ps := by ring
      _ ≤ Kscale * N0 * Ps := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hN0) hPs0.le
      _ = Kscale * C0 * (1 + as) ^ m0 * Ps := by rw [hKN0]
  · -- (3a) `M_i` in weighted `X_s²`
    exact hM_u.trans ((mul_le_mul_of_nonneg_right hRRb_le_K hN0).trans_eq hKN0)
  · -- (3b) `M_i` in `𝒢_s`
    have h1 := preparedBound_smul (c := √Pbt) (Real.sqrt_nonneg _) pM
    have heu : (fun x => √Pbt * (Mu x / √Pbt)) = Mu :=
      funext fun x => mul_div_cancel₀ _ (Real.sqrt_pos.mpr hPbt0).ne'
    have hev : (fun x => √Pbt * (Mv x / √Pbt)) = Mv :=
      funext fun x => mul_div_cancel₀ _ (Real.sqrt_pos.mpr hPbt0).ne'
    rw [heu, hev] at h1
    refine hpb_mono ?_ h1
    calc √Pbt * N0 ≤ (√(R * Rb) * √Ps) * N0 := mul_le_mul_of_nonneg_right hsqPbt_Ps hN0
      _ = √(R * Rb) * N0 * √Ps := by ring
      _ ≤ Kscale * N0 * √Ps :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hsqRRb.trans hRRb_le_K) hN0)
            (Real.sqrt_nonneg _)
      _ = Kscale * C0 * (1 + as) ^ m0 * √Ps := by rw [hKN0]
  · -- (4a) Replace `P_b(t)` by `P_b(s)` in `DM / P_b`
    have h1 := preparedBound_smul (c := Pbt / Pbs) (by positivity) pDM
    have heu : (fun x => Pbt / Pbs * (DMu x / Pbt)) = fun x => DMu x / Pbs := by
      funext x; field_simp
    have hev : (fun x => Pbt / Pbs * (DMv x / Pbt)) = fun x => DMv x / Pbs := by
      funext x; field_simp
    rw [heu, hev] at h1
    exact hpb_mono ((mul_le_mul_of_nonneg_right (hPbt_Pbs.trans hRRb2_le_K) hN0).trans_eq hKN0) h1
  · -- (4b) Replace `P_b(t)` by `P_b(s)` in `DF / P_b²`
    have h1 := preparedBound_smul (c := (Pbt / Pbs) ^ 2) (by positivity) pDF
    have heu : (fun x => (Pbt / Pbs) ^ 2 * (DFu x / Pbt ^ 2)) = fun x => DFu x / Pbs ^ 2 := by
      funext x; field_simp
    have hev : (fun x => (Pbt / Pbs) ^ 2 * (DFv x / Pbt ^ 2)) = fun x => DFv x / Pbs ^ 2 := by
      funext x; field_simp
    rw [heu, hev] at h1
    have hsq_le : (Pbt / Pbs) ^ 2 ≤ Kscale := by
      have h1' : (Pbt / Pbs) ^ 2 ≤ (R * Rb ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hPbt_Pbs 2
      unfold Kscale; linarith [sq_nonneg (R * Rb ^ 2)]
    exact hpb_mono ((mul_le_mul_of_nonneg_right hsq_le hN0).trans_eq hKN0) h1
  · -- (4c) Replace `√P_b(t)` by `√P_b(s)` in `M / √P_b`
    have h1 := preparedBound_smul (c := √(Pbt / Pbs)) (Real.sqrt_nonneg _) pM
    have hsqrt_div : √(Pbt / Pbs) = √Pbt / √Pbs := Real.sqrt_div hPbt0.le Pbs
    have heu : (fun x => √(Pbt / Pbs) * (Mu x / √Pbt)) = fun x => Mu x / √Pbs := by
      funext x
      rw [hsqrt_div, div_mul_div_comm, mul_comm (√Pbt),
        mul_div_mul_right _ _ (Real.sqrt_pos.mpr hPbt0).ne']
    have hev : (fun x => √(Pbt / Pbs) * (Mv x / √Pbt)) = fun x => Mv x / √Pbs := by
      funext x
      rw [hsqrt_div, div_mul_div_comm, mul_comm (√Pbt),
        mul_div_mul_right _ _ (Real.sqrt_pos.mpr hPbt0).ne']
    rw [heu, hev] at h1
    have hsq_le : √(Pbt / Pbs) ≤ Kscale := by
      have h1' : √(Pbt / Pbs) ≤ √(R * Rb ^ 2) := Real.sqrt_le_sqrt hPbt_Pbs
      have h2' : √(R * Rb ^ 2) ≤ R * Rb ^ 2 := by
        rw [Real.sqrt_le_left (by positivity)]; exact le_self_pow₀ hRRb2_1 (by norm_num)
      exact (h1'.trans h2').trans hRRb2_le_K
    exact hpb_mono ((mul_le_mul_of_nonneg_right hsq_le hN0).trans_eq hKN0) h1

end MixedSourceUnnormalized

end ThermoBlowup.Wave2
