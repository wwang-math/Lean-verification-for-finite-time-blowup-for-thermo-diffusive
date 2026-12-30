/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# The multipliers of Theorem `reactbridgev5:near` (nearby unknown-field reaction difference)

For two large profiles of the constructed family with `|a_s − a_t| ≤ 1`, write `b = log β`,
`δ = |b_t − b_s|`, `E = e^{w}`.  This file proves the pointwise coefficient bounds of the proof
of Theorem `reactbridgev5:near`, by the mean value theorem in the parameter with the physical
first-parameter bounds of the family (`param_functions`):

* `near_interval`: `δ ≤ 5/9` (since `da/db ≥ 9/5`), and all scales on the parameter interval
  are comparable within the factor `8`;
* `near_temperature`, `near_timeexp`: `|w_{b'} − w_b| ≤ 2000P_s|b' − b|` and the time
  exponential `E_r ≤ e^{2000P_sδ}√(E_sE_t)` (`reactbridgev5:timeexp`);
* `near_E_diff`, `near_r_diff`: the two entries of the parameter representation of `H_{t,s}`;
* `near_strip_fuel`, `near_cold_fuel`, `near_hot_fuel`: the fuel of every intermediate profile
  on, below and above the input strip `I_{K,t}`, `K = 800(H + 4)`;
* `near_fuel_multiplier` (`reactbridgev5:fuel`):
  `|E_t − E_s| ≤ 6400a_tδe^{2000P_sδ}√E_s(N_H(a_t)√E_t + P_t^{−H})`;
* `near_temp_multiplier` (`reactbridgev5:temperature`): on the strip
  `|E_tf_t − E_sf_s| ≤ N(a_t)P_tδe^{2000P_sδ}√E_s`, off the strip
  `≤ 10200P_t^{−(H+1)}(1 + x)δe^{2000P_sδ}√E_s`;

together with the Gaussian weight comparisons (`gw_le_gw_half`, `gw_poly_le_gw_half`,
`gw_strip_le`), the integration lemma `near_integrate` and the arithmetic
(`near_pointwise_arith`, `near_final_arith`) used in `ReactBridgeNear.lean`.
-/
import ThermoBlowup.StripFacts
import ThermoBlowup.GlobalProfileBounds
import ThermoBlowup.ReserveFamily
import ThermoBlowup.NearbyProfiles
import ThermoBlowup.Wave2_K2
import ThermoBlowup.AssemblyHot

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

/-! ### The parameter interval of a nearby pair -/

/-- `e^{5/3} ≤ 8`. -/
lemma exp_five_thirds_le : exp (5 / 3 : ℝ) ≤ 8 := by
  have h1 : exp (5 / 3 : ℝ) ≤ exp 2 := exp_le_exp.mpr (by norm_num)
  have h2 : exp (2 : ℝ) = exp 1 * exp 1 := by rw [← exp_add]; norm_num
  have h3 := Real.exp_one_lt_d9
  have h4 : (0 : ℝ) < exp 1 := exp_pos 1
  nlinarith

set_option maxHeartbeats 1600000 in
/-- **The parameter interval of a pair with `|a_s − a_t| ≤ 1`.**  Since `da/db ≥ 9/5`
(`b = log β`), `δ = |b_t − b_s| ≤ 5/9`; every intermediate parameter is large, and all scales
`P_b` on the interval are comparable within the factor `8` (`log P_b` is `3`-Lipschitz in `b`). -/
theorem near_interval (hF : ColdFamily K K') :
    ∃ β₁ : ℝ, 1 ≤ β₁ ∧ ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ βs βt : ℝ, β₁ ≤ βs → β₁ ≤ βt →
      |famA K K' ν βs - famA K K' ν βt| ≤ 1 →
      |log βt - log βs| ≤ 5 / 9 ∧
      ∀ b ∈ uIcc (log βs) (log βt), min βs βt ≤ exp b ∧
        |b - log βs| ≤ |log βt - log βs| ∧ |b - log βt| ≤ |log βt - log βs| ∧
        Pstar (famA K K' ν (exp b)) ≤ 8 * Pstar (famA K K' ν βs) ∧
        Pstar (famA K K' ν (exp b)) ≤ 8 * Pstar (famA K K' ν βt) ∧
        Pstar (famA K K' ν βt) ≤ 8 * Pstar (famA K K' ν (exp b)) ∧
        Pstar (famA K K' ν βs) ≤ 8 * Pstar (famA K K' ν (exp b)) ∧
        |famA K K' ν (exp b) - famA K K' ν βt| ≤ 2 := by
  obtain ⟨βG, hβG, hG⟩ := fixedCut_global hF
  obtain ⟨βC, hC⟩ := fixedCut_C1 hF
  obtain ⟨β₁, hβ₁⟩ : ∃ β₁ : ℝ, β₁ = max (max βG βC) 1 := ⟨_, rfl⟩
  have hβ₁1 : 1 ≤ β₁ := by rw [hβ₁]; exact le_max_right _ _
  refine ⟨β₁, hβ₁1, fun ν hν βs βt hs ht hast => ?_⟩
  have hge : ∀ β, β₁ ≤ β → βG ≤ β ∧ βC ≤ β ∧ 1 ≤ β := fun β hβ => by
    rw [hβ₁] at hβ
    exact ⟨le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ,
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ, le_trans (le_max_right _ _) hβ⟩
  have hβ₁0 : 0 < β₁ := lt_of_lt_of_le one_pos hβ₁1
  have hs0 : 0 < βs := lt_of_lt_of_le hβ₁0 hs
  have ht0 : 0 < βt := lt_of_lt_of_le hβ₁0 ht
  obtain ⟨-, hlip⟩ := hG ν hν
  have hexpge : ∀ b, log β₁ ≤ b → β₁ ≤ exp b := fun b hb => by
    calc β₁ = exp (log β₁) := (exp_log hβ₁0).symm
      _ ≤ exp b := exp_le_exp.mpr hb
  -- the derivative of `g(b) = a(e^b)`
  have hder : ∀ b, log β₁ ≤ b → ∃ D : ℝ,
      HasDerivAt (fun b => famA K K' ν (exp b)) D b ∧ 9 / 5 ≤ D ∧ D ≤ 11 / 5 := by
    intro b hb
    obtain ⟨-, hβC', -⟩ := hge (exp b) (hexpge b hb)
    obtain ⟨a', -, -, -, hda, ha1, ha2, -⟩ := hC (exp b) hβC' ν hν
    have hda' : HasDerivAt (fun β => famA K K' ν β) a' (exp b) := hda
    refine ⟨a' * exp b, hda'.comp b (hasDerivAt_exp b), ?_, ?_⟩ <;> linarith
  have hls : log β₁ ≤ log βs := log_le_log hβ₁0 hs
  have hlt : log β₁ ≤ log βt := log_le_log hβ₁0 ht
  -- the lower mean value inequality
  have hmv : ∀ x y, log β₁ ≤ x → x ≤ y →
      9 / 5 * (y - x) ≤ famA K K' ν (exp y) - famA K K' ν (exp x) := by
    intro x y hx hxy
    have hD : Convex ℝ (Ici (log β₁)) := convex_Ici _
    refine hD.mul_sub_le_image_sub_of_le_deriv (f := fun b => famA K K' ν (exp b)) ?_ ?_ ?_
      x hx y (le_trans hx hxy) hxy
    · intro b hb
      obtain ⟨D, hD', -, -⟩ := hder b hb
      exact hD'.continuousAt.continuousWithinAt
    · intro b hb
      rw [interior_Ici] at hb
      obtain ⟨D, hD', -, -⟩ := hder b hb.le
      exact hD'.differentiableAt.differentiableWithinAt
    · intro b hb
      rw [interior_Ici] at hb
      obtain ⟨D, hD', h1, -⟩ := hder b hb.le
      rw [hD'.deriv]; exact h1
  have hδ : |log βt - log βs| ≤ 5 / 9 := by
    obtain ⟨h1, h2⟩ := abs_le.mp hast
    rcases le_total (log βs) (log βt) with h | h
    · have := hmv _ _ hls h
      rw [exp_log hs0, exp_log ht0] at this
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have := hmv _ _ hlt h
      rw [exp_log hs0, exp_log ht0] at this
      rw [abs_of_nonpos (by linarith)]
      linarith
  refine ⟨hδ, fun b hb => ?_⟩
  -- membership
  have hb' : (log βs ≤ b ∧ b ≤ log βt) ∨ (log βt ≤ b ∧ b ≤ log βs) := Set.mem_uIcc.mp hb
  have hbs : |b - log βs| ≤ |log βt - log βs| := by
    rcases hb' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  have hbt : |b - log βt| ≤ |log βt - log βs| := by
    rcases hb' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; linarith
  have hbl : log β₁ ≤ b := by
    rcases hb' with ⟨h1, -⟩ | ⟨h1, -⟩ <;> linarith
  have hmin : min βs βt ≤ exp b := by
    rcases hb' with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact le_trans (min_le_left _ _) (by
        calc βs = exp (log βs) := (exp_log hs0).symm
          _ ≤ exp b := exp_le_exp.mpr h1)
    · exact le_trans (min_le_right _ _) (by
        calc βt = exp (log βt) := (exp_log ht0).symm
          _ ≤ exp b := exp_le_exp.mpr h1)
  have hb1 : β₁ ≤ exp b := hexpge b hbl
  -- positivity and comparison of the scales
  have hPpos : ∀ β, β₁ ≤ β → 0 < Pstar (famA K K' ν β) := by
    intro β hβ
    obtain ⟨-, hβC', -⟩ := hge β hβ
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hP0⟩ := hC β hβC' ν hν
    exact hP0
  have hPcmp : ∀ β β', β₁ ≤ β → β₁ ≤ β' → |log β' - log β| ≤ 5 / 9 →
      Pstar (famA K K' ν β') ≤ 8 * Pstar (famA K K' ν β) := by
    intro β β' hβ hβ' hd
    obtain ⟨hβG', -, -⟩ := hge β hβ
    obtain ⟨hβG'', -, -⟩ := hge β' hβ'
    obtain ⟨-, h2⟩ := hlip β β' hβG' hβG''
    have h2' : |log (Pstar (famA K K' ν β')) - log (Pstar (famA K K' ν β))| ≤
        3 * |log β' - log β| := h2
    have h3 : log (Pstar (famA K K' ν β')) ≤ log (Pstar (famA K K' ν β)) + 5 / 3 := by
      have := (abs_le.mp h2').2
      linarith
    have hP0 := hPpos β hβ
    have hP0' := hPpos β' hβ'
    calc Pstar (famA K K' ν β') = exp (log (Pstar (famA K K' ν β'))) := (exp_log hP0').symm
      _ ≤ exp (log (Pstar (famA K K' ν β)) + 5 / 3) := exp_le_exp.mpr h3
      _ = Pstar (famA K K' ν β) * exp (5 / 3) := by rw [exp_add, exp_log hP0]
      _ ≤ Pstar (famA K K' ν β) * 8 := mul_le_mul_of_nonneg_left exp_five_thirds_le hP0.le
      _ = 8 * Pstar (famA K K' ν β) := by ring
  have hbs' : |log (exp b) - log βs| ≤ 5 / 9 := by rw [log_exp]; linarith
  have hbt' : |log (exp b) - log βt| ≤ 5 / 9 := by rw [log_exp]; linarith
  have hsb' : |log βs - log (exp b)| ≤ 5 / 9 := by rw [abs_sub_comm]; exact hbs'
  have htb' : |log βt - log (exp b)| ≤ 5 / 9 := by rw [abs_sub_comm]; exact hbt'
  refine ⟨hmin, hbs, hbt, hPcmp βs (exp b) hs hb1 hbs', hPcmp βt (exp b) ht hb1 hbt',
    hPcmp (exp b) βt hb1 ht htb', hPcmp (exp b) βs hb1 hs hsb', ?_⟩
  -- `|a_b − a_t| ≤ 2`
  have hloc : ∀ t ∈ Icc (min (log βs) (log βt)) (max (log βs) (log βt)),
      ∃ D, HasDerivAt (fun b => famA K K' ν (exp b)) D t ∧ |D| ≤ 11 / 5 := by
    intro t ht'
    have htl : log β₁ ≤ t := le_trans (le_min hls hlt) ht'.1
    obtain ⟨D, hD', h1, h2⟩ := hder t htl
    exact ⟨D, hD', by rw [abs_le]; constructor <;> linarith⟩
  have hb'' : b ∈ Icc (min (log βs) (log βt)) (max (log βs) (log βt)) := hb
  have htm : log βt ∈ Icc (min (log βs) (log βt)) (max (log βs) (log βt)) :=
    ⟨min_le_right _ _, le_max_right _ _⟩
  have h := lip_of_local_deriv hloc htm hb''
  simp only [exp_log ht0] at h
  have h5 : 11 / 5 * |b - log βt| ≤ 11 / 5 * (5 / 9) :=
    mul_le_mul_of_nonneg_left (hbt.trans hδ) (by norm_num)
  linarith

/-! ### The temperature along the parameter interval -/

/-- The local parameter derivative of the temperature in `b = log β`, bounded by the scale. -/
lemma near_temp_deriv {wd Pt Ps x eb : ℝ} (hx : 0 ≤ x) (hPt0 : 0 ≤ Pt) (hPt : Pt ≤ 8 * Ps)
    (hPs : 10 ^ 8 ≤ Ps)
    (b1 : |eb * wd| ≤ 200 * (1 + max 0 (-(innerC0 + Pt * (x - 1))))) :
    |wd * eb| ≤ 2000 * Ps := by
  have hc := innerC0_bounds
  have hm : max 0 (-(innerC0 + Pt * (x - 1))) ≤ 5 / 4 + 8 * Ps := by
    apply max_le (by linarith)
    have h3 : 0 ≤ Pt * x := mul_nonneg hPt0 hx
    linarith
  rw [show wd * eb = eb * wd by ring]
  linarith

set_option maxHeartbeats 1600000 in
/-- **The temperature is Lipschitz along the parameter interval**, with constant `2000P_s`:
`|w_{b'}(x) − w_b(x)| ≤ 2000P_s|b' − b|` for `b, b'` between `b_s` and `b_t`, at every `x ≥ 0`
(from `|ẇ| ≤ 200(1 + |ζ|₋) ≤ 200(9/4 + P_b)` and `P_b ≤ 8P_s`). -/
theorem near_temperature (hF : ColdFamily K K') :
    ∃ β₁ : ℝ, 1 ≤ β₁ ∧ ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ βs βt : ℝ, β₁ ≤ βs → β₁ ≤ βt →
      |famA K K' ν βs - famA K K' ν βt| ≤ 1 → ∀ x : ℝ, 0 ≤ x →
      ∀ b ∈ uIcc (log βs) (log βt), ∀ b' ∈ uIcc (log βs) (log βt),
        |asmW K K' (exp b') ν (mZero K K' (exp b') ν) x -
            asmW K K' (exp b) ν (mZero K K' (exp b) ν) x| ≤
          2000 * Pstar (famA K K' ν βs) * |b' - b| := by
  obtain ⟨βI, hβI, hI⟩ := near_interval hF
  obtain ⟨βP, hP⟩ := param_functions hF
  obtain ⟨βC, hC⟩ := cold_facts hF (Kc := 7) le_rfl
  refine ⟨max βI (max βP βC), le_trans hβI (le_max_left _ _), ?_⟩
  intro ν hν βs βt hs ht hast x hx b hb b' hb'
  have hsI : βI ≤ βs := le_trans (le_max_left _ _) hs
  have htI : βI ≤ βt := le_trans (le_max_left _ _) ht
  obtain ⟨-, hint⟩ := hI ν hν βs βt hsI htI hast
  have cfs := hC βs (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hs) ν hν
  have hPs8 : 10 ^ 8 ≤ Pstar (famA K K' ν βs) := cfs.hPb
  have hloc : ∀ t ∈ Icc (min (log βs) (log βt)) (max (log βs) (log βt)),
      ∃ D, HasDerivAt (fun b => asmW K K' (exp b) ν (mZero K K' (exp b) ν) x) D t ∧
        |D| ≤ 2000 * Pstar (famA K K' ν βs) := by
    intro t ht'
    obtain ⟨hmin, -, -, hPt, -, -, -, -⟩ := hint t ht'
    have hβt : max βI (max βP βC) ≤ exp t := le_trans (le_min hs ht) hmin
    have hβP : βP ≤ exp t := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβt
    have cft := hC (exp t) (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβt) ν hν
    obtain ⟨wd, -, -, d1, -, -, b1, -, -⟩ := hP (exp t) hβP ν hν x hx
    have hPt0 : 0 ≤ Pstar (famA K K' ν (exp t)) := by
      have := cft.hPb; linarith
    have b1' : |exp t * wd| ≤
        200 * (1 + max 0 (-(innerC0 + Pstar (famA K K' ν (exp t)) * (x - 1)))) := b1
    exact ⟨wd * exp t, d1.comp t (hasDerivAt_exp t), near_temp_deriv hx hPt0 hPt hPs8 b1'⟩
  have hb1 : b ∈ Icc (min (log βs) (log βt)) (max (log βs) (log βt)) := hb
  have hb2 : b' ∈ Icc (min (log βs) (log βt)) (max (log βs) (log βt)) := hb'
  have h := lip_of_local_deriv hloc hb1 hb2
  exact h

set_option maxHeartbeats 1600000 in
/-- **The time exponential** `(reactbridgev5:timeexp)`: for `b` between `b_s` and `b_t`,
`E_b(x) ≤ e^{2000P_sδ}√(E_s(x)E_t(x))` at every `x ≥ 0`, `δ = |b_t − b_s|`. -/
theorem near_timeexp (hF : ColdFamily K K') :
    ∃ β₁ : ℝ, 1 ≤ β₁ ∧ ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ βs βt : ℝ, β₁ ≤ βs → β₁ ≤ βt →
      |famA K K' ν βs - famA K K' ν βt| ≤ 1 → ∀ x : ℝ, 0 ≤ x →
      ∀ b ∈ uIcc (log βs) (log βt),
        exp (asmW K K' (exp b) ν (mZero K K' (exp b) ν) x) ≤
          exp (2000 * Pstar (famA K K' ν βs) * |log βt - log βs|) *
            √(exp (asmW K K' βs ν (mZero K K' βs ν) x) *
              exp (asmW K K' βt ν (mZero K K' βt ν) x)) := by
  obtain ⟨βI, hβI, hI⟩ := near_interval hF
  obtain ⟨βT, hβT, hT⟩ := near_temperature hF
  obtain ⟨βC, hC⟩ := cold_facts hF (Kc := 7) le_rfl
  refine ⟨max βI (max βT βC), le_trans hβI (le_max_left _ _), ?_⟩
  intro ν hν βs βt hs ht hast x hx b hb
  have hsI : βI ≤ βs := le_trans (le_max_left _ _) hs
  have htI : βI ≤ βt := le_trans (le_max_left _ _) ht
  have hsT : βT ≤ βs := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hs
  have htT : βT ≤ βt := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht
  have cfs := hC βs (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hs) ν hν
  have hs0 : 0 < βs := by linarith
  have ht0 : 0 < βt := by linarith
  obtain ⟨-, hint⟩ := hI ν hν βs βt hsI htI hast
  obtain ⟨-, hbs, hbt, -⟩ := hint b hb
  have h1 := hT ν hν βs βt hsT htT hast x hx (log βs) left_mem_uIcc b hb
  have h2 := hT ν hν βs βt hsT htT hast x hx (log βt) right_mem_uIcc b hb
  rw [exp_log hs0] at h1
  rw [exp_log ht0] at h2
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2000 * Pstar (famA K K' ν βs) := ⟨_, rfl⟩
  rw [← hM] at h1 h2 ⊢
  have hM0 : 0 ≤ M := by
    have := cfs.hPb
    rw [hM]; linarith
  obtain ⟨wb, hwb⟩ : ∃ wb : ℝ, wb = asmW K K' (exp b) ν (mZero K K' (exp b) ν) x := ⟨_, rfl⟩
  obtain ⟨ws, hws⟩ : ∃ ws : ℝ, ws = asmW K K' βs ν (mZero K K' βs ν) x := ⟨_, rfl⟩
  obtain ⟨wt, hwt⟩ : ∃ wt : ℝ, wt = asmW K K' βt ν (mZero K K' βt ν) x := ⟨_, rfl⟩
  rw [← hwb, ← hws] at h1
  rw [← hwb, ← hwt] at h2
  rw [← hwb, ← hws, ← hwt]
  have h1' : wb ≤ ws + M * |log βt - log βs| := by
    have := (abs_le.mp h1).2
    have := mul_le_mul_of_nonneg_left hbs hM0
    linarith
  have h2' : wb ≤ wt + M * |log βt - log βs| := by
    have := (abs_le.mp h2).2
    have := mul_le_mul_of_nonneg_left hbt hM0
    linarith
  have hsq : √(exp ws * exp wt) = exp ((ws + wt) / 2) := by
    have e : exp ws * exp wt = exp ((ws + wt) / 2) * exp ((ws + wt) / 2) := by
      rw [← exp_add, ← exp_add]; congr 1; ring
    rw [e, Real.sqrt_mul_self (exp_pos _).le]
  rw [hsq, ← exp_add]
  apply exp_le_exp.mpr
  linarith

/-! ### The coefficient differences by the mean value theorem in the parameter -/

set_option maxHeartbeats 1600000 in
/-- **The fuel-entry coefficient difference**: if `|ζ_b(x)|₋ ≤ Z_m` for every intermediate
parameter, then `|E_t(x) − E_s(x)| ≤ 200(1 + Z_m)e^{2000P_sδ}√(E_sE_t)δ` (the parameter
representation of `H_{t,s}` with `|ẇ| ≤ 200(1 + |ζ|₋)` and the time exponential). -/
theorem near_E_diff (hF : ColdFamily K K') :
    ∃ β₁ : ℝ, 1 ≤ β₁ ∧ ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ βs βt : ℝ, β₁ ≤ βs → β₁ ≤ βt →
      |famA K K' ν βs - famA K K' ν βt| ≤ 1 → ∀ x : ℝ, 0 ≤ x → ∀ Zm : ℝ,
      (∀ b ∈ uIcc (log βs) (log βt),
        max 0 (-(innerC0 + Pstar (famA K K' ν (exp b)) * (x - 1))) ≤ Zm) →
      |exp (asmW K K' βt ν (mZero K K' βt ν) x) - exp (asmW K K' βs ν (mZero K K' βs ν) x)| ≤
        200 * (1 + Zm) * (exp (2000 * Pstar (famA K K' ν βs) * |log βt - log βs|) *
          √(exp (asmW K K' βs ν (mZero K K' βs ν) x) *
            exp (asmW K K' βt ν (mZero K K' βt ν) x))) * |log βt - log βs| := by
  obtain ⟨βI, hβI, hI⟩ := near_interval hF
  obtain ⟨βX, hβX, hX⟩ := near_timeexp hF
  obtain ⟨βP, hP⟩ := param_functions hF
  refine ⟨max βI (max βX βP), le_trans hβI (le_max_left _ _), ?_⟩
  intro ν hν βs βt hs ht hast x hx Zm hZ
  have hsI : βI ≤ βs := le_trans (le_max_left _ _) hs
  have htI : βI ≤ βt := le_trans (le_max_left _ _) ht
  have hsX : βX ≤ βs := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hs
  have htX : βX ≤ βt := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht
  have hs0 : 0 < βs := by linarith
  have ht0 : 0 < βt := by linarith
  obtain ⟨-, hint⟩ := hI ν hν βs βt hsI htI hast
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = exp (2000 * Pstar (famA K K' ν βs) * |log βt - log βs|) *
      √(exp (asmW K K' βs ν (mZero K K' βs ν) x) *
        exp (asmW K K' βt ν (mZero K K' βt ν) x)) := ⟨_, rfl⟩
  rw [← hCdef]
  have hloc : ∀ t ∈ Icc (min (log βs) (log βt)) (max (log βs) (log βt)),
      ∃ D, HasDerivAt (fun b => exp (asmW K K' (exp b) ν (mZero K K' (exp b) ν) x)) D t ∧
        |D| ≤ 200 * (1 + Zm) * C := by
    intro t ht'
    obtain ⟨hmin, -⟩ := hint t ht'
    have hβt : max βI (max βX βP) ≤ exp t := le_trans (le_min hs ht) hmin
    have hβP : βP ≤ exp t := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβt
    obtain ⟨wd, -, -, d1, -, -, b1, -, -⟩ := hP (exp t) hβP ν hν x hx
    have b1' : |exp t * wd| ≤
        200 * (1 + max 0 (-(innerC0 + Pstar (famA K K' ν (exp t)) * (x - 1)))) := b1
    have hE := hX ν hν βs βt hsX htX hast x hx t ht'
    rw [← hCdef] at hE
    have hd : HasDerivAt (fun b => asmW K K' (exp b) ν (mZero K K' (exp b) ν) x)
        (wd * exp t) t := d1.comp t (hasDerivAt_exp t)
    refine ⟨exp (asmW K K' (exp t) ν (mZero K K' (exp t) ν) x) * (wd * exp t), hd.exp, ?_⟩
    rw [abs_mul, abs_of_pos (exp_pos _)]
    have h1 : |wd * exp t| ≤ 200 * (1 + Zm) := by
      rw [show wd * exp t = exp t * wd by ring]
      have := hZ t ht'
      linarith
    calc exp (asmW K K' (exp t) ν (mZero K K' (exp t) ν) x) * |wd * exp t|
        ≤ C * (200 * (1 + Zm)) :=
          mul_le_mul hE h1 (abs_nonneg _) (le_trans (exp_pos _).le hE)
      _ = 200 * (1 + Zm) * C := by ring
  have hs1 : log βs ∈ Icc (min (log βs) (log βt)) (max (log βs) (log βt)) :=
    ⟨min_le_left _ _, le_max_left _ _⟩
  have ht1 : log βt ∈ Icc (min (log βs) (log βt)) (max (log βs) (log βt)) :=
    ⟨min_le_right _ _, le_max_right _ _⟩
  have h := lip_of_local_deriv hloc hs1 ht1
  simp only [exp_log hs0, exp_log ht0] at h
  exact h

set_option maxHeartbeats 1600000 in
/-- **The temperature-entry coefficient difference**: if `(1 + |ζ_b(x)|)f_b(x) ≤ G` for every
intermediate parameter, then `|E_tf_t − E_sf_s|(x) ≤ 10200Ge^{2000P_sδ}√(E_sE_t)δ` (from
`|ṙ| ≤ 10200(1 + |ζ|)r`, `r = LEf`, and the time exponential). -/
theorem near_r_diff (hF : ColdFamily K K') :
    ∃ β₁ : ℝ, 1 ≤ β₁ ∧ ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ βs βt : ℝ, β₁ ≤ βs → β₁ ≤ βt →
      |famA K K' ν βs - famA K K' ν βt| ≤ 1 → ∀ x : ℝ, 0 ≤ x → ∀ G : ℝ, 0 ≤ G →
      (∀ b ∈ uIcc (log βs) (log βt),
        (1 + |innerC0 + Pstar (famA K K' ν (exp b)) * (x - 1)|) *
          asmF K K' (exp b) ν (mZero K K' (exp b) ν) x ≤ G) →
      |exp (asmW K K' βt ν (mZero K K' βt ν) x) * asmF K K' βt ν (mZero K K' βt ν) x -
          exp (asmW K K' βs ν (mZero K K' βs ν) x) * asmF K K' βs ν (mZero K K' βs ν) x| ≤
        10200 * G * (exp (2000 * Pstar (famA K K' ν βs) * |log βt - log βs|) *
          √(exp (asmW K K' βs ν (mZero K K' βs ν) x) *
            exp (asmW K K' βt ν (mZero K K' βt ν) x))) * |log βt - log βs| := by
  obtain ⟨βI, hβI, hI⟩ := near_interval hF
  obtain ⟨βX, hβX, hX⟩ := near_timeexp hF
  obtain ⟨βP, hP⟩ := param_functions hF
  refine ⟨max βI (max βX βP), le_trans hβI (le_max_left _ _), ?_⟩
  intro ν hν βs βt hs ht hast x hx G hG0 hG
  have hν0 : 0 < ν := by linarith [hν.1]
  have hsI : βI ≤ βs := le_trans (le_max_left _ _) hs
  have htI : βI ≤ βt := le_trans (le_max_left _ _) ht
  have hsX : βX ≤ βs := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hs
  have htX : βX ≤ βt := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht
  have hs0 : 0 < βs := by linarith
  have ht0 : 0 < βt := by linarith
  obtain ⟨-, hint⟩ := hI ν hν βs βt hsI htI hast
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = exp (2000 * Pstar (famA K K' ν βs) * |log βt - log βs|) *
      √(exp (asmW K K' βs ν (mZero K K' βs ν) x) *
        exp (asmW K K' βt ν (mZero K K' βt ν) x)) := ⟨_, rfl⟩
  rw [← hCdef]
  have hloc : ∀ t ∈ Icc (min (log βs) (log βt)) (max (log βs) (log βt)),
      ∃ D, HasDerivAt (fun b => 1 / ν * exp (asmW K K' (exp b) ν (mZero K K' (exp b) ν) x) *
          asmF K K' (exp b) ν (mZero K K' (exp b) ν) x) D t ∧
        |D| ≤ 10200 * G * (1 / ν) * C := by
    intro t ht'
    obtain ⟨hmin, -⟩ := hint t ht'
    have hβt : max βI (max βX βP) ≤ exp t := le_trans (le_min hs ht) hmin
    have hβP : βP ≤ exp t := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβt
    obtain ⟨wd, fd, rd, -, -, d3, -, -, b3⟩ := hP (exp t) hβP ν hν x hx
    have b3' : |exp t * rd| ≤
        10200 * (1 + |innerC0 + Pstar (famA K K' ν (exp t)) * (x - 1)|) *
          (1 / ν * exp (asmW K K' (exp t) ν (mZero K K' (exp t) ν) x) *
            asmF K K' (exp t) ν (mZero K K' (exp t) ν) x) := b3
    have hE := hX ν hν βs βt hsX htX hast x hx t ht'
    rw [← hCdef] at hE
    have hGt := hG t ht'
    refine ⟨rd * exp t, d3.comp t (hasDerivAt_exp t), ?_⟩
    rw [show rd * exp t = exp t * rd by ring]
    refine b3'.trans ?_
    obtain ⟨Eb, hEb⟩ : ∃ Eb : ℝ, Eb = exp (asmW K K' (exp t) ν (mZero K K' (exp t) ν) x) :=
      ⟨_, rfl⟩
    obtain ⟨Zf, hZf⟩ : ∃ Zf : ℝ, Zf = (1 + |innerC0 + Pstar (famA K K' ν (exp t)) * (x - 1)|) *
        asmF K K' (exp t) ν (mZero K K' (exp t) ν) x := ⟨_, rfl⟩
    rw [← hEb] at hE ⊢
    have hEb0 : 0 < Eb := by rw [hEb]; exact exp_pos _
    have e : 10200 * (1 + |innerC0 + Pstar (famA K K' ν (exp t)) * (x - 1)|) *
        (1 / ν * Eb * asmF K K' (exp t) ν (mZero K K' (exp t) ν) x)
        = 10200 * (1 / ν) * (Zf * Eb) := by rw [hZf]; ring
    rw [e]
    rw [← hZf] at hGt
    have h1 : Zf * Eb ≤ G * C := by
      have h2 : Zf * Eb ≤ G * Eb := mul_le_mul_of_nonneg_right hGt hEb0.le
      have h3 : G * Eb ≤ G * C := mul_le_mul_of_nonneg_left hE hG0
      linarith
    have h4 : 10200 * (1 / ν) * (Zf * Eb) ≤ 10200 * (1 / ν) * (G * C) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  have hs1 : log βs ∈ Icc (min (log βs) (log βt)) (max (log βs) (log βt)) :=
    ⟨min_le_left _ _, le_max_left _ _⟩
  have ht1 : log βt ∈ Icc (min (log βs) (log βt)) (max (log βs) (log βt)) :=
    ⟨min_le_right _ _, le_max_right _ _⟩
  have h := lip_of_local_deriv hloc hs1 ht1
  simp only [exp_log hs0, exp_log ht0] at h
  obtain ⟨rt, hrt⟩ : ∃ rt : ℝ, rt = exp (asmW K K' βt ν (mZero K K' βt ν) x) *
      asmF K K' βt ν (mZero K K' βt ν) x := ⟨_, rfl⟩
  obtain ⟨rs, hrs⟩ : ∃ rs : ℝ, rs = exp (asmW K K' βs ν (mZero K K' βs ν) x) *
      asmF K K' βs ν (mZero K K' βs ν) x := ⟨_, rfl⟩
  rw [← hrt, ← hrs]
  have e2 : 1 / ν * exp (asmW K K' βt ν (mZero K K' βt ν) x) * asmF K K' βt ν (mZero K K' βt ν) x -
      1 / ν * exp (asmW K K' βs ν (mZero K K' βs ν) x) * asmF K K' βs ν (mZero K K' βs ν) x
      = 1 / ν * (rt - rs) := by rw [hrt, hrs]; ring
  rw [e2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / ν)] at h
  have h5 : |rt - rs| ≤ ν * (10200 * G * (1 / ν) * C * |log βt - log βs|) := by
    have := mul_le_mul_of_nonneg_left h hν0.le
    have e3 : ν * (1 / ν * |rt - rs|) = |rt - rs| := by field_simp
    linarith
  have e4 : ν * (10200 * G * (1 / ν) * C * |log βt - log βs|)
      = 10200 * G * C * |log βt - log βs| := by field_simp
  linarith

/-! ### The fuel of the intermediate profiles on the three regions of the input strip -/

set_option maxHeartbeats 3200000 in
/-- **On the input strip** `|c₀ + P_t(x − 1)| ≤ K log P_t`: every profile with a comparable scale
has `(1 + |ζ'|)f' ≤ (13 + 8Ka_t)·C_S(a_t + 2)` (the strip lies in the logarithmic strip of
width `16K + 7` of the other profile, where `f ≤ C_Sa`). -/
theorem near_strip_fuel (hF : ColdFamily K K') {Kw : ℝ} (hKw : 0 ≤ Kw) :
    ∃ CS : ℝ, 0 ≤ CS ∧ ∃ β₁ : ℝ, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ β' βt : ℝ, β₁ ≤ β' → β₁ ≤ βt →
      Pstar (famA K K' ν β') ≤ 8 * Pstar (famA K K' ν βt) →
      Pstar (famA K K' ν βt) ≤ 8 * Pstar (famA K K' ν β') →
      |famA K K' ν β' - famA K K' ν βt| ≤ 2 → ∀ x : ℝ, 0 ≤ x →
      |innerC0 + Pstar (famA K K' ν βt) * (x - 1)| ≤ Kw * log (Pstar (famA K K' ν βt)) →
      (1 + |innerC0 + Pstar (famA K K' ν β') * (x - 1)|) *
          asmF K K' β' ν (mZero K K' β' ν) x ≤
        (13 + 8 * Kw * famA K K' ν βt) * (CS * (famA K K' ν βt + 2)) := by
  obtain ⟨CS, hCS, βS, hS⟩ := log_strip_facts hF (Ko := 16 * Kw + 7) (by linarith)
  obtain ⟨βC, hC⟩ := cold_facts hF (Kc := 7) le_rfl
  refine ⟨CS, hCS, max βS βC, ?_⟩
  intro ν hν β' βt hβ' hβt hP1 hP2 ha x hx hstrip
  have SF := hS β' (le_trans (le_max_left _ _) hβ') ν hν
  have cft := hC βt (le_trans (le_max_right _ _) hβt) ν hν
  have cf' := hC β' (le_trans (le_max_right _ _) hβ') ν hν
  obtain ⟨Pt, hPt⟩ : ∃ Pt : ℝ, Pt = Pstar (famA K K' ν βt) := ⟨_, rfl⟩
  obtain ⟨P', hP'⟩ : ∃ P' : ℝ, P' = Pstar (famA K K' ν β') := ⟨_, rfl⟩
  obtain ⟨at', hat⟩ : ∃ at' : ℝ, at' = famA K K' ν βt := ⟨_, rfl⟩
  obtain ⟨a', ha'⟩ : ∃ a' : ℝ, a' = famA K K' ν β' := ⟨_, rfl⟩
  have hstripf := SF.hstrip x hx
  rw [← hP', ← ha'] at hstripf
  rw [← hPt, ← hP'] at hP1 hP2
  rw [← hPt] at hstrip
  rw [← ha', ← hat] at ha
  rw [← hP', ← hat]
  have hc := innerC0_bounds
  have hPt8 : 10 ^ 8 ≤ Pt := by rw [hPt]; exact cft.hPb
  have hP'8 : 10 ^ 8 ≤ P' := by rw [hP']; exact cf'.hPb
  have hPt0 : 0 < Pt := by linarith
  have hP'0 : 0 < P' := by linarith
  have hlogPt : log Pt ≤ at' := by rw [hPt, hat]; exact cft.hlogP
  have hLt : 10 ^ 6 ≤ log Pt := by
    have h1 : log βt ≤ log Pt := by
      rw [hPt]; exact Real.log_le_log (by linarith [cft.hβ]) cft.hPβ
    linarith [cft.hlogβ]
  have hat50 : 50000 ≤ at' := by rw [hat]; exact cft.ha
  -- `|P_t(x − 1)| ≤ K log P_t + 5/4`
  have h1 : Pt * |x - 1| ≤ Kw * log Pt + 5 / 4 := by
    have h2 : |Pt * (x - 1)| ≤ |innerC0 + Pt * (x - 1)| + |innerC0| := by
      have := abs_sub (innerC0 + Pt * (x - 1)) innerC0
      rwa [show innerC0 + Pt * (x - 1) - innerC0 = Pt * (x - 1) by ring] at this
    have h3 : |innerC0| ≤ 5 / 4 := by rw [abs_le]; constructor <;> linarith
    rw [abs_mul, abs_of_pos hPt0] at h2
    linarith
  have h2 : P' * |x - 1| ≤ 8 * (Kw * log Pt + 5 / 4) := by
    have := mul_le_mul_of_nonneg_right hP1 (abs_nonneg (x - 1))
    nlinarith
  have hζ' : |innerC0 + P' * (x - 1)| ≤ 8 * Kw * log Pt + 45 / 4 := by
    have h3 : |innerC0 + P' * (x - 1)| ≤ |innerC0| + |P' * (x - 1)| := abs_add_le _ _
    have h4 : |innerC0| ≤ 5 / 4 := by rw [abs_le]; constructor <;> linarith
    rw [abs_mul, abs_of_pos hP'0] at h3
    linarith
  -- `log P' ≥ log P_t − 7`
  have hlog8 : log (8 : ℝ) ≤ 7 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8)
    linarith
  have hlogP' : log Pt - 7 ≤ log P' := by
    have h3 : log Pt ≤ log (8 * P') := Real.log_le_log hPt0 hP2
    rw [Real.log_mul (by norm_num) hP'0.ne'] at h3
    linarith
  have hin : |innerC0 + P' * (x - 1)| ≤ (16 * Kw + 7) * log P' := by
    have h3 : (16 * Kw + 7) * (log Pt - 7) ≤ (16 * Kw + 7) * log P' :=
      mul_le_mul_of_nonneg_left hlogP' (by linarith)
    have h4 : 0 ≤ Kw * (log Pt - 14) := mul_nonneg hKw (by linarith)
    nlinarith
  obtain ⟨hf0, hfle, -⟩ := hstripf hin
  have hrF : refF K K' ν β' x = asmF K K' β' ν (mZero K K' β' ν) x := by
    rw [refF_eq_abs, abs_of_nonneg hx]
  rw [hrF] at hf0 hfle
  have hA1 : 1 + |innerC0 + P' * (x - 1)| ≤ 13 + 8 * Kw * at' := by
    have := mul_le_mul_of_nonneg_left hlogPt (by linarith : (0 : ℝ) ≤ 8 * Kw)
    linarith
  have hA2 : asmF K K' β' ν (mZero K K' β' ν) x ≤ CS * (at' + 2) := by
    have h5 : a' ≤ at' + 2 := by have := (abs_le.mp ha).2; linarith
    have := mul_le_mul_of_nonneg_left h5 hCS
    linarith
  exact mul_le_mul hA1 hA2 hf0.le (by nlinarith)

/-- `x^3·x^{−κ} ≤ x^{−(H+1)}` for `x ≥ 1` and `κ ≥ H + 4`. -/
lemma cube_rpow_le {P κ H : ℝ} (hP : 1 ≤ P) (hκ : H + 4 ≤ κ) :
    P * P ^ 2 * P ^ (-κ) ≤ P ^ (-(H + 1)) := by
  have hP0 : 0 < P := by linarith
  have e : P * P ^ 2 * P ^ (-κ) = P ^ ((3 : ℝ) + -κ) := by
    rw [Real.rpow_add hP0, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  rw [e]
  exact Real.rpow_le_rpow_of_exponent_le hP (by linarith)

/-- `e^{−(K L − c)/q} = e^{c/q}P^{−K/q}` for `L = log P`. -/
lemma exp_neg_log_scale {P Kw c q : ℝ} (hP : 0 < P) :
    exp (-((Kw * log P - c) / q)) = exp (c / q) * P ^ (-(Kw / q)) := by
  rw [Real.rpow_def_of_pos hP, ← exp_add]
  congr 1
  ring

set_option maxHeartbeats 3200000 in
/-- **Below the input strip** (`c₀ + P_t(x − 1) < −K log P_t`, `K ≥ 16(H + 4)`): for every
profile with `P' ≤ 8P_t`, `(1 + |ζ'|)f'√E_t ≤ P_t^{−(H+1)}`.  Here `f' ≤ 3P'`,
`1 + |ζ'| ≤ 9/4 + 32a_td_t`, `√E_t ≤ 100P_te^{−d_t/2}` and the depth is at least
`(K log P_t − 5/4)/4`. -/
theorem near_cold_fuel (hF : ColdFamily K K') {H Kw : ℝ} (hH : 0 < H)
    (hKw : 16 * (H + 4) ≤ Kw) :
    ∃ β₁ : ℝ, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ β' βt : ℝ, β₁ ≤ β' → β₁ ≤ βt →
      Pstar (famA K K' ν β') ≤ 8 * Pstar (famA K K' ν βt) → ∀ x : ℝ, 0 ≤ x →
      innerC0 + Pstar (famA K K' ν βt) * (x - 1) < -(Kw * log (Pstar (famA K K' ν βt))) →
      (1 + |innerC0 + Pstar (famA K K' ν β') * (x - 1)|) *
          asmF K K' β' ν (mZero K K' β' ν) x * √(exp (asmW K K' βt ν (mZero K K' βt ν) x)) ≤
        Pstar (famA K K' ν βt) ^ (-(H + 1)) := by
  obtain ⟨CG, hCG, βG, hG⟩ := global_profile_bounds hF
  obtain ⟨βC, hC⟩ := cold_facts hF (Kc := 7) le_rfl
  obtain ⟨βT, hT⟩ := thermal_shapes hF
  refine ⟨max (max βG βC) (max βT (max (exp (384 * Kw)) (exp (384 * (CG + 1))))), ?_⟩
  intro ν hν β' βt hβ' hβt hP1 x hx hbelow
  have hm1 := le_max_left (max βG βC) (max βT (max (exp (384 * Kw)) (exp (384 * (CG + 1)))))
  have hm2 := le_max_right (max βG βC) (max βT (max (exp (384 * Kw)) (exp (384 * (CG + 1)))))
  have hβ'G : βG ≤ β' := le_trans (le_trans (le_max_left _ _) hm1) hβ'
  have hβ'C : βC ≤ β' := le_trans (le_trans (le_max_right _ _) hm1) hβ'
  have hβtC : βC ≤ βt := le_trans (le_trans (le_max_right _ _) hm1) hβt
  have hβtT : βT ≤ βt := le_trans (le_trans (le_max_left _ _) hm2) hβt
  have hβtK : exp (384 * Kw) ≤ βt :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm2) hβt
  have hβ'e : exp (384 * (CG + 1)) ≤ β' :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm2) hβ'
  have cft := hC βt hβtC ν hν
  have cf' := hC β' hβ'C ν hν
  obtain ⟨-, hcold, -⟩ := hT βt hβtT ν hν
  have hGx := hG β' hβ'G ν hν x hx
  have hrF : refF K K' ν β' x = asmF K K' β' ν (mZero K K' β' ν) x := by
    rw [refF_eq_abs, abs_of_nonneg hx]
  rw [hrF] at hGx
  obtain ⟨hf0, hfle, -⟩ := hGx
  obtain ⟨Pt, hPt⟩ : ∃ Pt : ℝ, Pt = Pstar (famA K K' ν βt) := ⟨_, rfl⟩
  obtain ⟨P', hP'⟩ : ∃ P' : ℝ, P' = Pstar (famA K K' ν β') := ⟨_, rfl⟩
  obtain ⟨at', hat⟩ : ∃ at' : ℝ, at' = famA K K' ν βt := ⟨_, rfl⟩
  obtain ⟨a', ha'⟩ : ∃ a' : ℝ, a' = famA K K' ν β' := ⟨_, rfl⟩
  obtain ⟨f', hf'⟩ : ∃ f' : ℝ, f' = asmF K K' β' ν (mZero K K' β' ν) x := ⟨_, rfl⟩
  obtain ⟨Et, hEt⟩ : ∃ Et : ℝ, Et = exp (asmW K K' βt ν (mZero K K' βt ν) x) := ⟨_, rfl⟩
  have hc := innerC0_bounds
  have hPt8 : 10 ^ 8 ≤ Pt := by rw [hPt]; exact cft.hPb
  have hP'8 : 10 ^ 8 ≤ P' := by rw [hP']; exact cf'.hPb
  have hPt0 : 0 < Pt := by linarith
  have hP'0 : 0 < P' := by linarith
  have hat50 : 50000 ≤ at' := by rw [hat]; exact cft.ha
  have ha'50 : 50000 ≤ a' := by rw [ha']; exact cf'.ha
  have hat0 : 0 < at' := by linarith
  have hlogPt : log Pt ≤ at' := by rw [hPt, hat]; exact cft.hlogP
  have hLt : 10 ^ 6 ≤ log Pt := by
    have h1 : log βt ≤ log Pt := by
      rw [hPt]; exact Real.log_le_log (by linarith [cft.hβ]) cft.hPβ
    linarith [cft.hlogβ]
  have hKw64 : 64 ≤ Kw := by linarith
  have hatK : 384 * Kw ≤ at' := by
    have h1 : 384 * Kw ≤ log βt := by
      have := Real.log_le_log (exp_pos _) hβtK
      rwa [Real.log_exp] at this
    have h2 : log βt ≤ at' := by rw [hat]; exact cft.hloga
    linarith
  have ha'G : 384 * (CG + 1) ≤ a' := by
    have h1 : 384 * (CG + 1) ≤ log β' := by
      have := Real.log_le_log (exp_pos _) hβ'e
      rwa [Real.log_exp] at this
    have h2 : log β' ≤ a' := by rw [ha']; exact cf'.hloga
    linarith
  have hp4 : at' ^ 4 / 384 ≤ Pt := by rw [hPt, hat]; exact Pstar_ge_pow4 (by linarith [cft.ha])
  have hp4' : a' ^ 4 / 384 ≤ P' := by rw [hP', ha']; exact Pstar_ge_pow4 (by linarith [cf'.ha])
  rw [← hPt, ← hP'] at hP1
  rw [← hPt] at hbelow
  rw [← hP', ← hf', ← hEt, ← hPt]
  rw [← hf'] at hf0 hfle
  rw [← ha'] at hfle
  -- `x < 1`
  have hx1 : x < 1 := by
    by_contra h
    push Not at h
    have h1 : 0 ≤ Pt * (x - 1) := mul_nonneg hPt0.le (by linarith)
    have h2 : (64 : ℝ) * 10 ^ 6 ≤ Kw * log Pt := mul_le_mul hKw64 hLt (by norm_num) (by linarith)
    linarith [hc.1]
  -- the depth
  obtain ⟨hd1, hd2⟩ := Wave2.depth_ge_quarter_and_linear (a := at') (by linarith) hx hx1.le
  have hPsd : Pstar at' = Pt := by rw [hPt, hat]
  rw [hPsd] at hd1 hd2
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = depth at' 1 x := ⟨_, rfl⟩
  rw [← hd] at hd1 hd2
  have hPx : Kw * log Pt - 5 / 4 ≤ Pt * (1 - x) := by linarith [hc.1]
  have hKat : Kw * log Pt * at' ≤ Pt := by
    have h1 : Kw * log Pt * at' ≤ Kw * at' * at' := by
      have := mul_le_mul_of_nonneg_left hlogPt (by linarith : (0 : ℝ) ≤ Kw)
      have := mul_le_mul_of_nonneg_right this hat0.le
      linarith
    have h2 : 384 * Kw * (at' * at') ≤ at' * (at' * at') :=
      mul_le_mul_of_nonneg_right hatK (by positivity)
    have h3 : 0 ≤ at' * (at' * at') * (at' - 1) := mul_nonneg (by positivity) (by linarith)
    linarith
  have hmin : Kw * log Pt - 5 / 4 ≤ Pt * min (1 - x) (1 / at') := by
    rcases le_total (1 - x) (1 / at') with h | h
    · rw [min_eq_left h]; exact hPx
    · rw [min_eq_right h, mul_one_div, le_div_iff₀ hat0]
      have : (Kw * log Pt - 5 / 4) * at' ≤ Kw * log Pt * at' := by nlinarith
      linarith
  have hdlow : (Kw * log Pt - 5 / 4) / 4 ≤ d := by linarith
  have hd0 : 0 ≤ d := by
    have : 0 ≤ Kw * log Pt - 5 / 4 := by nlinarith
    linarith
  -- the three factors
  have hA1 : 1 + |innerC0 + P' * (x - 1)| ≤ 9 / 4 + 32 * at' * d := by
    have h3 : |innerC0 + P' * (x - 1)| ≤ |innerC0| + |P' * (x - 1)| := abs_add_le _ _
    have h4 : |innerC0| ≤ 5 / 4 := by rw [abs_le]; constructor <;> linarith
    rw [abs_mul, abs_of_pos hP'0, abs_of_neg (by linarith : x - 1 < 0)] at h3
    have h5 : P' * -(x - 1) ≤ 8 * Pt * (1 - x) := by
      have := mul_le_mul_of_nonneg_right hP1 (by linarith : (0 : ℝ) ≤ 1 - x)
      linarith
    linarith
  have hA2 : f' ≤ 24 * Pt := by
    have hβP : β' ≤ P' := by rw [hP']; exact cf'.hPβ
    have h1 : CG * a' + 2 ≤ P' := by
      have h2 : 384 * (CG + 1) * a' ≤ a' * a' := mul_le_mul_of_nonneg_right ha'G (by linarith)
      have h3 : 0 ≤ a' * a' * (a' * a' - 1) := mul_nonneg (by positivity) (by nlinarith)
      have h4 : (2 : ℝ) ≤ a' := by linarith
      nlinarith
    linarith
  have hA3 : √Et ≤ 100 * Pt * exp (-d / 2) := by
    have h1 := (hcold x ⟨hx, hx1.le⟩).2
    have h1' : Et ≤ 10 ^ 4 * Pt ^ 2 * exp (-d) := by
      rw [hEt, hPt, hd, hat]; exact h1
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have e : (100 * Pt * exp (-d / 2)) ^ 2 = 10 ^ 4 * Pt ^ 2 * exp (-d) := by
      have : exp (-d / 2) ^ 2 = exp (-d) := by
        rw [sq, ← exp_add]; congr 1; ring
      rw [mul_pow, mul_pow, this]; norm_num
    rw [e]; exact h1'
  -- the exponentials
  have he4 : exp (-d / 2) = exp (-d / 4) * exp (-d / 4) := by
    rw [← exp_add]; congr 1; ring
  have hde : d * exp (-d / 4) ≤ 4 := by
    have h1 := Real.add_one_le_exp (d / 4)
    have h2 : exp (-d / 4) * exp (d / 4) = 1 := by
      rw [← exp_add, show -d / 4 + d / 4 = 0 by ring, exp_zero]
    have h3 : 0 < exp (-d / 4) := exp_pos _
    nlinarith
  have hle1 : exp (-d / 4) ≤ 1 := by
    rw [exp_le_one_iff]; linarith
  have hB1 : (9 / 4 + 32 * at' * d) * exp (-d / 4) ≤ 131 * at' := by
    have h3 : 0 < exp (-d / 4) := exp_pos _
    nlinarith
  have hB2 : exp (-d / 4) ≤ 2 * Pt ^ (-(Kw / 16)) := by
    have h1 : exp (-d / 4) ≤ exp (-((Kw * log Pt - 5 / 4) / 16)) := by
      apply exp_le_exp.mpr; linarith
    rw [exp_neg_log_scale hPt0] at h1
    have h2 : exp ((5 / 4 : ℝ) / 16) ≤ 2 := by
      have h3 : exp ((5 / 4 : ℝ) / 16) ≤ exp (log 2) :=
        exp_le_exp.mpr (by linarith [Real.log_two_gt_d9])
      rwa [exp_log (by norm_num)] at h3
    have h4 : 0 ≤ Pt ^ (-(Kw / 16)) := Real.rpow_nonneg hPt0.le _
    have := mul_le_mul_of_nonneg_right h2 h4
    linarith
  have hB3 : 628800 * at' ≤ Pt := by
    have h1 : (50000 : ℝ) ^ 3 ≤ at' ^ 3 := pow_le_pow_left₀ (by norm_num) hat50 3
    have h2 : at' ^ 4 = at' * at' ^ 3 := by ring
    have h3 : at' * (50000 : ℝ) ^ 3 ≤ at' * at' ^ 3 := mul_le_mul_of_nonneg_left h1 hat0.le
    norm_num at h3
    linarith
  have hsqE : 0 ≤ √Et := Real.sqrt_nonneg _
  have hpw0 : 0 ≤ Pt ^ (-(Kw / 16)) := Real.rpow_nonneg hPt0.le _
  calc (1 + |innerC0 + P' * (x - 1)|) * f' * √Et
      ≤ (9 / 4 + 32 * at' * d) * (24 * Pt) * (100 * Pt * exp (-d / 2)) :=
        mul_le_mul (mul_le_mul hA1 hA2 hf0.le (by positivity)) hA3 hsqE (by positivity)
    _ = 2400 * Pt ^ 2 * ((9 / 4 + 32 * at' * d) * exp (-d / 4)) * exp (-d / 4) := by
        rw [he4]; ring
    _ ≤ 2400 * Pt ^ 2 * (131 * at') * (2 * Pt ^ (-(Kw / 16))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hB1 (by positivity)) hB2 (exp_pos _).le
          (by positivity)
    _ = (628800 * at') * Pt ^ 2 * Pt ^ (-(Kw / 16)) := by ring
    _ ≤ Pt * Pt ^ 2 * Pt ^ (-(Kw / 16)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB3 (by positivity)) hpw0
    _ ≤ Pt ^ (-(H + 1)) := cube_rpow_le (by linarith) (by linarith)

set_option maxHeartbeats 3200000 in
/-- **Above the input strip** (`c₀ + P_t(x − 1) > K log P_t`, `K ≥ 800(H + 4)`): for every
profile with a comparable scale, `(1 + |ζ'|)f'√E_t ≤ P_t^{−(H+1)}(1 + x)`.  Here
`1 + |ζ'| ≤ 8P_t(1 + x)`, `√E_t ≤ 5P_t/(1 + x)` and the hot fuel is
`f' ≤ 46e^{−(K log P_t − 1)/800}(1 + x)`. -/
theorem near_hot_fuel (hF : ColdFamily K K') {H Kw : ℝ} (hH : 0 < H)
    (hKw : 800 * (H + 4) ≤ Kw) :
    ∃ β₁ : ℝ, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ β' βt : ℝ, β₁ ≤ β' → β₁ ≤ βt →
      Pstar (famA K K' ν β') ≤ 8 * Pstar (famA K K' ν βt) →
      Pstar (famA K K' ν βt) ≤ 8 * Pstar (famA K K' ν β') → ∀ x : ℝ, 0 ≤ x →
      Kw * log (Pstar (famA K K' ν βt)) < innerC0 + Pstar (famA K K' ν βt) * (x - 1) →
      (1 + |innerC0 + Pstar (famA K K' ν β') * (x - 1)|) *
          asmF K K' β' ν (mZero K K' β' ν) x * √(exp (asmW K K' βt ν (mZero K K' βt ν) x)) ≤
        Pstar (famA K K' ν βt) ^ (-(H + 1)) * (1 + x) := by
  obtain ⟨βC, hC⟩ := cold_facts hF (Kc := 7) le_rfl
  obtain ⟨βT, hT⟩ := thermal_shapes hF
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hA⟩ := asm_facts hF
  obtain ⟨βR, hR⟩ := assembled_reference_bound hF
  refine ⟨max (max βC βT) (max (max βZ βA) (max βR (exp (384 * Kw)))), ?_⟩
  intro ν hν β' βt hβ' hβt hP1 hP2 x hx habove
  have hm1 := le_max_left (max βC βT) (max (max βZ βA) (max βR (exp (384 * Kw))))
  have hm2 := le_max_right (max βC βT) (max (max βZ βA) (max βR (exp (384 * Kw))))
  have hβ'C : βC ≤ β' := le_trans (le_trans (le_max_left _ _) hm1) hβ'
  have hβtC : βC ≤ βt := le_trans (le_trans (le_max_left _ _) hm1) hβt
  have hβtT : βT ≤ βt := le_trans (le_trans (le_max_right _ _) hm1) hβt
  have hβ'Z : βZ ≤ β' := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm2) hβ'
  have hβ'A : βA ≤ β' :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm2) hβ'
  have hβ'R : βR ≤ β' :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm2) hβ'
  have hβtK : exp (384 * Kw) ≤ βt :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm2) hβt
  have cft := hC βt hβtC ν hν
  have cf' := hC β' hβ'C ν hν
  obtain ⟨-, -, hhot⟩ := hT βt hβtT ν hν
  obtain ⟨hy, hy0⟩ := hZ β' hβ'Z ν hν
  have FA := hA β' hβ'A ν hν _ hy hy0
  obtain ⟨-, hrb⟩ := hR β' hβ'R ν hν _ hy hy0
  have hf0 := FA.fpos x hx
  obtain ⟨Pt, hPt⟩ : ∃ Pt : ℝ, Pt = Pstar (famA K K' ν βt) := ⟨_, rfl⟩
  obtain ⟨P', hP'⟩ : ∃ P' : ℝ, P' = Pstar (famA K K' ν β') := ⟨_, rfl⟩
  obtain ⟨at', hat⟩ : ∃ at' : ℝ, at' = famA K K' ν βt := ⟨_, rfl⟩
  obtain ⟨f', hf'⟩ : ∃ f' : ℝ, f' = asmF K K' β' ν (mZero K K' β' ν) x := ⟨_, rfl⟩
  obtain ⟨Et, hEt⟩ : ∃ Et : ℝ, Et = exp (asmW K K' βt ν (mZero K K' βt ν) x) := ⟨_, rfl⟩
  have hc := innerC0_bounds
  have hPt8 : 10 ^ 8 ≤ Pt := by rw [hPt]; exact cft.hPb
  have hP'8 : 10 ^ 8 ≤ P' := by rw [hP']; exact cf'.hPb
  have hPt0 : 0 < Pt := by linarith
  have hP'0 : 0 < P' := by linarith
  have hat50 : 50000 ≤ at' := by rw [hat]; exact cft.ha
  have hat0 : 0 < at' := by linarith
  have hlogPt : log Pt ≤ at' := by rw [hPt, hat]; exact cft.hlogP
  have hLt : 10 ^ 6 ≤ log Pt := by
    have h1 : log βt ≤ log Pt := by
      rw [hPt]; exact Real.log_le_log (by linarith [cft.hβ]) cft.hPβ
    linarith [cft.hlogβ]
  have hKw3 : 3200 ≤ Kw := by linarith
  have hatK : 384 * Kw ≤ at' := by
    have h1 : 384 * Kw ≤ log βt := by
      have := Real.log_le_log (exp_pos _) hβtK
      rwa [Real.log_exp] at this
    have h2 : log βt ≤ at' := by rw [hat]; exact cft.hloga
    linarith
  have hp4 : at' ^ 4 / 384 ≤ Pt := by rw [hPt, hat]; exact Pstar_ge_pow4 (by linarith [cft.ha])
  have hKat : Kw * log Pt * at' ≤ Pt := by
    have h1 : Kw * log Pt * at' ≤ Kw * at' * at' := by
      have := mul_le_mul_of_nonneg_left hlogPt (by linarith : (0 : ℝ) ≤ Kw)
      have := mul_le_mul_of_nonneg_right this hat0.le
      linarith
    have h2 : 384 * Kw * (at' * at') ≤ at' * (at' * at') :=
      mul_le_mul_of_nonneg_right hatK (by positivity)
    have h3 : 0 ≤ at' * (at' * at') * (at' - 1) := mul_nonneg (by positivity) (by linarith)
    linarith
  have hKL : Kw * log Pt ≤ Pt := by
    have h1 : Kw * log Pt * 1 ≤ Kw * log Pt * at' :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by linarith) (by linarith))
    linarith
  rw [← hPt, ← hP'] at hP1 hP2
  rw [← hPt] at habove
  rw [← hP', ← hf', ← hEt, ← hPt]
  rw [← hf'] at hf0
  have hfamA : (mZero K K' β' ν).2.2.2.1 = famA K K' ν β' := rfl
  rw [hfamA, ← hP'] at hrb
  -- `x > 1`
  have hKL0 : 0 ≤ Kw * log Pt := mul_nonneg (by linarith) (by linarith)
  have hx1 : 1 < x := by
    by_contra h
    push Not at h
    have h1 : Pt * (x - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hPt0.le (by linarith)
    nlinarith [hc.2]
  have hPx : Kw * log Pt - 1 ≤ Pt * (x - 1) := by linarith [hc.2]
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (Kw * log Pt - 1) / 8 := ⟨_, rfl⟩
  have hYP' : Y ≤ P' * (x - 1) := by
    have h1 : Pt * (x - 1) ≤ 8 * P' * (x - 1) :=
      mul_le_mul_of_nonneg_right hP2 (by linarith)
    rw [hY]; linarith
  have hY22 : 22 ≤ Y := by rw [hY]; nlinarith
  have hY4 : Y ≤ 4 * P' := by rw [hY]; linarith
  -- the three factors
  have hA1 : 1 + |innerC0 + P' * (x - 1)| ≤ 8 * Pt * (1 + x) := by
    have h3 : |innerC0 + P' * (x - 1)| ≤ |innerC0| + |P' * (x - 1)| := abs_add_le _ _
    have h4 : |innerC0| ≤ 5 / 4 := by rw [abs_le]; constructor <;> linarith
    rw [abs_mul, abs_of_pos hP'0, abs_of_pos (by linarith : 0 < x - 1)] at h3
    have h5 : P' * (x - 1) ≤ 8 * Pt * (x - 1) :=
      mul_le_mul_of_nonneg_right hP1 (by linarith)
    nlinarith
  have hA3 : √Et ≤ 5 * Pt / (1 + x) := by
    have h1 := (hhot x hx1.le).2
    have h1' : Et ≤ 24 * Pt ^ 2 / (1 + x) ^ 2 := by
      rw [hEt, hPt]; exact h1
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have e : (5 * Pt / (1 + x)) ^ 2 = 25 * Pt ^ 2 / (1 + x) ^ 2 := by
      rw [div_pow]; ring
    rw [e]
    have h2 : 24 * Pt ^ 2 / (1 + x) ^ 2 ≤ 25 * Pt ^ 2 / (1 + x) ^ 2 :=
      div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    linarith
  have hA2 : f' ≤ 46 * exp (-(Y / 100)) * (1 + x) := by
    rcases le_total x 2 with hx2 | hx2
    · have h1 := hrb x (by linarith) hx2
      rw [← hf'] at h1
      have h2 : exp (-(1 / 100 * (P' * (x - 1)))) ≤ exp (-(Y / 100)) := by
        apply exp_le_exp.mpr; linarith
      have h3 : 0 < exp (-(Y / 100)) := exp_pos _
      nlinarith
    · have h1 := FA.hotf2 x hx2
      rw [← hf'] at h1
      obtain ⟨hA0, hA1'⟩ := FA.hA
      obtain ⟨hμ0, hμ4⟩ := FA.hμ
      have hβ'1 : 1 ≤ β' := by linarith [cf'.hβ]
      have hA6 : hotA β' (mZero K K' β' ν).1 (mZero K K' β' ν).2.1 ≤ 6 := by
        refine hA1'.trans ?_
        rw [div_le_iff₀ (by positivity)]
        have : (1 : ℝ) ≤ β' ^ 3 := one_le_pow₀ hβ'1
        linarith
      have ha'0 : 0 < (mZero K K' β' ν).2.2.2.1 := by
        have := FA.ha; linarith
      have hexp1 : mMu K ν (mZero K K' β' ν).2.2.2.1 (mZero K K' β' ν).2.2.1 /
          (mZero K K' β' ν).2.2.2.1 ≤ 1 := by
        rw [div_le_one ha'0]; linarith
      have hpow : (x / 2) ^ (mMu K ν (mZero K K' β' ν).2.2.2.1 (mZero K K' β' ν).2.2.1 /
          (mZero K K' β' ν).2.2.2.1) ≤ 1 + x := by
        have h2 := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ x / 2) hexp1
        rw [Real.rpow_one] at h2
        linarith
      have hpow0 : 0 ≤ (x / 2) ^ (mMu K ν (mZero K K' β' ν).2.2.2.1 (mZero K K' β' ν).2.2.1 /
          (mZero K K' β' ν).2.2.2.1) := Real.rpow_nonneg (by linarith) _
      have hexp2 : exp (-(Pstar (mZero K K' β' ν).2.2.2.1 / 25)) ≤ exp (-(Y / 100)) := by
        apply exp_le_exp.mpr
        rw [hfamA, ← hP']
        linarith
      have h3 : 0 < exp (-(Y / 100)) := exp_pos _
      calc f' ≤ hotA β' (mZero K K' β' ν).1 (mZero K K' β' ν).2.1 *
            exp (-(Pstar (mZero K K' β' ν).2.2.2.1 / 25)) *
            (x / 2) ^ (mMu K ν (mZero K K' β' ν).2.2.2.1 (mZero K K' β' ν).2.2.1 /
              (mZero K K' β' ν).2.2.2.1) := h1
        _ ≤ 6 * exp (-(Y / 100)) * (1 + x) :=
            mul_le_mul (mul_le_mul hA6 hexp2 (exp_pos _).le (by norm_num)) hpow hpow0
              (by positivity)
        _ ≤ 46 * exp (-(Y / 100)) * (1 + x) := by
            have : 0 ≤ exp (-(Y / 100)) * (1 + x) := by positivity
            nlinarith
  have hB2 : exp (-(Y / 100)) ≤ 2 * Pt ^ (-(Kw / 800)) := by
    have h1 : exp (-(Y / 100)) = exp (-((Kw * log Pt - 1) / 800)) := by
      rw [hY]; congr 1; ring
    rw [h1, exp_neg_log_scale hPt0]
    have h2 : exp ((1 : ℝ) / 800) ≤ 2 := by
      have h3 : exp ((1 : ℝ) / 800) ≤ exp (log 2) :=
        exp_le_exp.mpr (by linarith [Real.log_two_gt_d9])
      rwa [exp_log (by norm_num)] at h3
    have h4 : 0 ≤ Pt ^ (-(Kw / 800)) := Real.rpow_nonneg hPt0.le _
    exact mul_le_mul_of_nonneg_right h2 h4
  have hsqE : 0 ≤ √Et := Real.sqrt_nonneg _
  have hpw0 : 0 ≤ Pt ^ (-(Kw / 800)) := Real.rpow_nonneg hPt0.le _
  have hx10 : 0 < 1 + x := by linarith
  calc (1 + |innerC0 + P' * (x - 1)|) * f' * √Et
      ≤ (8 * Pt * (1 + x)) * (46 * exp (-(Y / 100)) * (1 + x)) * (5 * Pt / (1 + x)) :=
        mul_le_mul (mul_le_mul hA1 hA2 hf0.le (by positivity)) hA3 hsqE (by positivity)
    _ = 1840 * Pt ^ 2 * exp (-(Y / 100)) * (1 + x) := by
        field_simp; ring
    _ ≤ 1840 * Pt ^ 2 * (2 * Pt ^ (-(Kw / 800))) * (1 + x) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB2 (by positivity)) hx10.le
    _ = 3680 * Pt ^ 2 * Pt ^ (-(Kw / 800)) * (1 + x) := by ring
    _ ≤ Pt * Pt ^ 2 * Pt ^ (-(Kw / 800)) * (1 + x) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hpw0) hx10.le
    _ ≤ Pt ^ (-(H + 1)) * (1 + x) :=
        mul_le_mul_of_nonneg_right (cube_rpow_le (by linarith) (by linarith)) hx10.le

/-! ### The two multipliers -/

set_option maxHeartbeats 3200000 in
/-- **The fuel-entry multiplier** `(reactbridgev5:fuel)`: at every `x ≥ 0`,
`|E_t − E_s| ≤ 6400a_t·δe^{2000P_sδ}·√E_s·(N_H(a_t)√E_t + P_t^{−H})`, with the polynomial-depth
multiplier `N_H(a) = 1 + 4(H + 2)(a + log 4)` of Lemma `reactbridgev5:reserve`
(`|ẇ_r| ≤ N(1 + d_t)` on `[0, 1]` from `P_t(1 − x) ≤ 4a_td_t`, and `|ẇ_r| ≤ 450` beyond). -/
theorem near_fuel_multiplier (hF : ColdFamily K K') {H : ℝ} (hH : 0 < H) :
    ∃ β₁ : ℝ, 1 ≤ β₁ ∧ ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ βs βt : ℝ, β₁ ≤ βs → β₁ ≤ βt →
      |famA K K' ν βs - famA K K' ν βt| ≤ 1 → ∀ x : ℝ, 0 ≤ x →
      |exp (asmW K K' βt ν (mZero K K' βt ν) x) - exp (asmW K K' βs ν (mZero K K' βs ν) x)| ≤
        6400 * famA K K' ν βt *
          (|log βt - log βs| * exp (2000 * Pstar (famA K K' ν βs) * |log βt - log βs|)) *
          √(exp (asmW K K' βs ν (mZero K K' βs ν) x)) *
          ((1 + 4 * (H + 2) * (famA K K' ν βt + |log 4|)) * √(exp (asmW K K' βt ν (mZero K K' βt ν) x)) +
            Pstar (famA K K' ν βt) ^ (-H)) := by
  obtain ⟨βI, hβI, hI⟩ := near_interval hF
  obtain ⟨βE, hβE, hE⟩ := near_E_diff hF
  obtain ⟨βM, hM⟩ := reserve_multiplier_family hF hH
  obtain ⟨βC, hC⟩ := cold_facts hF (Kc := 7) le_rfl
  refine ⟨max (max βI βE) (max βM βC),
    le_trans hβI (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro ν hν βs βt hs ht hast x hx
  have hm1 := le_max_left (max βI βE) (max βM βC)
  have hm2 := le_max_right (max βI βE) (max βM βC)
  have hsI : βI ≤ βs := le_trans (le_trans (le_max_left _ _) hm1) hs
  have htI : βI ≤ βt := le_trans (le_trans (le_max_left _ _) hm1) ht
  have hsE : βE ≤ βs := le_trans (le_trans (le_max_right _ _) hm1) hs
  have htE : βE ≤ βt := le_trans (le_trans (le_max_right _ _) hm1) ht
  have htM : βM ≤ βt := le_trans (le_trans (le_max_left _ _) hm2) ht
  have htC : βC ≤ βt := le_trans (le_trans (le_max_right _ _) hm2) ht
  obtain ⟨-, hint⟩ := hI ν hν βs βt hsI htI hast
  have cft := hC βt htC ν hν
  have hmult := hM βt htM ν hν x hx
  obtain ⟨Pt, hPt⟩ : ∃ Pt : ℝ, Pt = Pstar (famA K K' ν βt) := ⟨_, rfl⟩
  obtain ⟨at', hat⟩ : ∃ at' : ℝ, at' = famA K K' ν βt := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = freeDepth at' x := ⟨_, rfl⟩
  have hc := innerC0_bounds
  have hat50 : 50000 ≤ at' := by rw [hat]; exact cft.ha
  have hPsd : Pstar at' = Pt := by rw [hPt, hat]
  have hd0 : 0 ≤ d := by
    rw [hd]
    rcases le_or_gt x 1 with hx1 | hx1
    · rw [freeDepth_of_le hx1]; exact depth_nonneg (by linarith) ⟨hx, hx1⟩
    · rw [freeDepth_of_gt hx1]
  have hZ : ∀ b ∈ uIcc (log βs) (log βt),
      max 0 (-(innerC0 + Pstar (famA K K' ν (exp b)) * (x - 1))) ≤ 5 / 4 + 32 * at' * d := by
    intro b hb
    obtain ⟨hmin, -, -, -, hPb, -, -, -⟩ := hint b hb
    rw [← hPt] at hPb
    have hβb : βC ≤ exp b := le_trans (le_trans (le_trans (le_max_right _ _) hm2) (le_min hs ht)) hmin
    have cfb := hC (exp b) hβb ν hν
    have hPb0 : 0 ≤ Pstar (famA K K' ν (exp b)) := by
      have := cfb.hPb; linarith
    have h32 : 0 ≤ 32 * at' * d := by positivity
    apply max_le (by linarith)
    rcases le_or_gt x 1 with hx1 | hx1
    · obtain ⟨-, hd2⟩ := Wave2.depth_ge_quarter_and_linear (a := at') (by linarith) hx hx1
      have hdd : d = depth at' 1 x := by rw [hd, freeDepth_of_le hx1]
      rw [← hdd, hPsd] at hd2
      have h1 : Pstar (famA K K' ν (exp b)) * (1 - x) ≤ 8 * Pt * (1 - x) :=
        mul_le_mul_of_nonneg_right hPb (by linarith)
      linarith [hc.1]
    · have h1 : 0 ≤ Pstar (famA K K' ν (exp b)) * (x - 1) := mul_nonneg hPb0 (by linarith)
      linarith [hc.1]
  have h := hE ν hν βs βt hsE htE hast x hx _ hZ
  rw [Real.sqrt_mul (exp_pos _).le] at h
  obtain ⟨rs, hrs⟩ : ∃ rs : ℝ, rs = √(exp (asmW K K' βs ν (mZero K K' βs ν) x)) := ⟨_, rfl⟩
  obtain ⟨rt, hrt⟩ : ∃ rt : ℝ, rt = √(exp (asmW K K' βt ν (mZero K K' βt ν) x)) := ⟨_, rfl⟩
  obtain ⟨eM, heM⟩ : ∃ eM : ℝ,
      eM = exp (2000 * Pstar (famA K K' ν βs) * |log βt - log βs|) := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = |log βt - log βs| := ⟨_, rfl⟩
  have hmult' : (1 + d) * rt ≤ (1 + 4 * (H + 2) * (at' + |log 4|)) * rt + Pt ^ (-H) := by
    rw [hd, hat, hrt, hPt]; exact hmult
  rw [← hδ] at heM
  rw [← hδ, ← heM, ← hrs, ← hrt] at h
  rw [← hδ, ← heM, ← hrs, ← hrt, ← hPt, ← hat]
  have hrs0 : 0 ≤ rs := by rw [hrs]; exact Real.sqrt_nonneg _
  have hrt0 : 0 ≤ rt := by rw [hrt]; exact Real.sqrt_nonneg _
  have heM0 : 0 < eM := by rw [heM]; exact exp_pos _
  have hδ0 : 0 ≤ δ := by rw [hδ]; exact abs_nonneg _
  have h200 : 200 * (1 + (5 / 4 + 32 * at' * d)) ≤ 6400 * at' * (1 + d) := by linarith
  calc |exp (asmW K K' βt ν (mZero K K' βt ν) x) - exp (asmW K K' βs ν (mZero K K' βs ν) x)|
      ≤ 200 * (1 + (5 / 4 + 32 * at' * d)) * (eM * (rs * rt)) * δ := h
    _ ≤ 6400 * at' * (1 + d) * (eM * (rs * rt)) * δ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h200 (by positivity)) hδ0
    _ = 6400 * at' * (δ * eM) * rs * ((1 + d) * rt) := by ring
    _ ≤ 6400 * at' * (δ * eM) * rs * ((1 + 4 * (H + 2) * (at' + |log 4|)) * rt + Pt ^ (-H)) :=
        mul_le_mul_of_nonneg_left hmult' (by positivity)

set_option maxHeartbeats 6400000 in
/-- **The temperature-entry multiplier** `(reactbridgev5:temperature)`, with the input strip of
width `K_H = 800(H + 4)`: at every `x ≥ 0`, on the strip
`|E_tf_t − E_sf_s| ≤ 1020000·G_S(a_t)·P_t·δe^{2000P_sδ}·√E_s`,
`G_S(a) = (13 + 8K_Ha)C_S(a + 2)`, and off the strip
`|E_tf_t − E_sf_s| ≤ 10200·P_t^{−(H+1)}(1 + x)·δe^{2000P_sδ}·√E_s`. -/
theorem near_temp_multiplier (hF : ColdFamily K K') {H : ℝ} (hH : 0 < H) :
    ∃ CS : ℝ, 0 ≤ CS ∧ ∃ β₁ : ℝ, 1 ≤ β₁ ∧ ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ βs βt : ℝ,
      β₁ ≤ βs → β₁ ≤ βt → |famA K K' ν βs - famA K K' ν βt| ≤ 1 → ∀ x : ℝ, 0 ≤ x →
      (|innerC0 + Pstar (famA K K' ν βt) * (x - 1)| ≤
          800 * (H + 4) * log (Pstar (famA K K' ν βt)) →
        |exp (asmW K K' βt ν (mZero K K' βt ν) x) * asmF K K' βt ν (mZero K K' βt ν) x - exp (asmW K K' βs ν (mZero K K' βs ν) x) * asmF K K' βs ν (mZero K K' βs ν) x| ≤
          1020000 * ((13 + 8 * (800 * (H + 4)) * famA K K' ν βt) *
              (CS * (famA K K' ν βt + 2))) * Pstar (famA K K' ν βt) *
            (|log βt - log βs| * exp (2000 * Pstar (famA K K' ν βs) * |log βt - log βs|)) *
            √(exp (asmW K K' βs ν (mZero K K' βs ν) x))) ∧
      (¬ |innerC0 + Pstar (famA K K' ν βt) * (x - 1)| ≤
          800 * (H + 4) * log (Pstar (famA K K' ν βt)) →
        |exp (asmW K K' βt ν (mZero K K' βt ν) x) * asmF K K' βt ν (mZero K K' βt ν) x - exp (asmW K K' βs ν (mZero K K' βs ν) x) * asmF K K' βs ν (mZero K K' βs ν) x| ≤
          10200 * (Pstar (famA K K' ν βt) ^ (-(H + 1)) * (1 + x)) *
            (|log βt - log βs| * exp (2000 * Pstar (famA K K' ν βs) * |log βt - log βs|)) *
            √(exp (asmW K K' βs ν (mZero K K' βs ν) x))) := by
  have hKw0 : (0 : ℝ) ≤ 800 * (H + 4) := by positivity
  obtain ⟨βI, hβI, hI⟩ := near_interval hF
  obtain ⟨βR, hβR, hR⟩ := near_r_diff hF
  obtain ⟨CS, hCS, βS, hS⟩ := near_strip_fuel hF hKw0
  obtain ⟨βB, hB⟩ := near_cold_fuel hF (Kw := 800 * (H + 4)) hH (by linarith)
  obtain ⟨βA, hA⟩ := near_hot_fuel hF (Kw := 800 * (H + 4)) hH le_rfl
  obtain ⟨βT, hT⟩ := thermal_shapes hF
  obtain ⟨βC, hC⟩ := cold_facts hF (Kc := 7) le_rfl
  refine ⟨CS, hCS, max (max (max βI βR) (max βS βB)) (max (max βA βT) βC),
    le_trans hβI (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))), ?_⟩
  intro ν hν βs βt hs ht hast x hx
  have hm1 := le_max_left (max (max βI βR) (max βS βB)) (max (max βA βT) βC)
  have hm2 := le_max_right (max (max βI βR) (max βS βB)) (max (max βA βT) βC)
  have hgeI : ∀ β, max (max (max βI βR) (max βS βB)) (max (max βA βT) βC) ≤ β → βI ≤ β :=
    fun β hβ => le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm1) hβ
  have hgeR : ∀ β, max (max (max βI βR) (max βS βB)) (max (max βA βT) βC) ≤ β → βR ≤ β :=
    fun β hβ => le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm1) hβ
  have hgeS : ∀ β, max (max (max βI βR) (max βS βB)) (max (max βA βT) βC) ≤ β → βS ≤ β :=
    fun β hβ => le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm1) hβ
  have hgeB : ∀ β, max (max (max βI βR) (max βS βB)) (max (max βA βT) βC) ≤ β → βB ≤ β :=
    fun β hβ => le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm1) hβ
  have hgeA : ∀ β, max (max (max βI βR) (max βS βB)) (max (max βA βT) βC) ≤ β → βA ≤ β :=
    fun β hβ => le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm2) hβ
  have hgeT : ∀ β, max (max (max βI βR) (max βS βB)) (max (max βA βT) βC) ≤ β → βT ≤ β :=
    fun β hβ => le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm2) hβ
  have hgeC : ∀ β, max (max (max βI βR) (max βS βB)) (max (max βA βT) βC) ≤ β → βC ≤ β :=
    fun β hβ => le_trans (le_trans (le_max_right _ _) hm2) hβ
  obtain ⟨-, hint⟩ := hI ν hν βs βt (hgeI _ hs) (hgeI _ ht) hast
  have cft := hC βt (hgeC _ ht) ν hν
  obtain ⟨-, hcold, hhot⟩ := hT βt (hgeT _ ht) ν hν
  have hbig : ∀ b ∈ uIcc (log βs) (log βt),
      max (max (max βI βR) (max βS βB)) (max (max βA βT) βC) ≤ exp b := fun b hb =>
    le_trans (le_min hs ht) (hint b hb).1
  obtain ⟨Pt, hPt⟩ : ∃ Pt : ℝ, Pt = Pstar (famA K K' ν βt) := ⟨_, rfl⟩
  obtain ⟨at', hat⟩ : ∃ at' : ℝ, at' = famA K K' ν βt := ⟨_, rfl⟩
  obtain ⟨Et, hEt⟩ : ∃ Et : ℝ, Et = exp (asmW K K' βt ν (mZero K K' βt ν) x) := ⟨_, rfl⟩
  obtain ⟨rs, hrs⟩ : ∃ rs : ℝ, rs = √(exp (asmW K K' βs ν (mZero K K' βs ν) x)) := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = |log βt - log βs| := ⟨_, rfl⟩
  obtain ⟨eM, heM⟩ : ∃ eM : ℝ, eM = exp (2000 * Pstar (famA K K' ν βs) * δ) := ⟨_, rfl⟩
  have hc := innerC0_bounds
  have hPt8 : 10 ^ 8 ≤ Pt := by rw [hPt]; exact cft.hPb
  have hPt0 : 0 < Pt := by linarith
  have hat50 : 50000 ≤ at' := by rw [hat]; exact cft.ha
  have hEt0 : 0 < Et := by rw [hEt]; exact exp_pos _
  have hrt0 : 0 < √Et := Real.sqrt_pos.mpr hEt0
  have hrs0 : 0 ≤ rs := by rw [hrs]; exact Real.sqrt_nonneg _
  have heM0 : 0 < eM := by rw [heM]; exact exp_pos _
  have hδ0 : 0 ≤ δ := by rw [hδ]; exact abs_nonneg _
  -- `√E_t ≤ 100P_t`
  have hrt100 : √Et ≤ 100 * Pt := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rcases le_or_gt x 1 with hx1 | hx1
    · have h1 := (hcold x ⟨hx, hx1⟩).2
      have h1' : Et ≤ 10 ^ 4 * Pt ^ 2 * exp (-depth at' 1 x) := by
        rw [hEt, hPt, hat]; exact h1
      have hd0 : 0 ≤ depth at' 1 x := depth_nonneg (by linarith) ⟨hx, hx1⟩
      have h2 : exp (-depth at' 1 x) ≤ 1 := by rw [exp_le_one_iff]; linarith
      have h3 : 10 ^ 4 * Pt ^ 2 * exp (-depth at' 1 x) ≤ 10 ^ 4 * Pt ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      nlinarith
    · have h1 := (hhot x hx1.le).2
      have h1' : Et ≤ 24 * Pt ^ 2 / (1 + x) ^ 2 := by
        rw [hEt, hPt]; exact h1
      have h2 : 24 * Pt ^ 2 / (1 + x) ^ 2 ≤ 24 * Pt ^ 2 :=
        div_le_self (by positivity) (one_le_pow₀ (by linarith))
      nlinarith
  obtain ⟨Dr, hDr⟩ : ∃ Dr : ℝ, Dr = |exp (asmW K K' βt ν (mZero K K' βt ν) x) * asmF K K' βt ν (mZero K K' βt ν) x - exp (asmW K K' βs ν (mZero K K' βs ν) x) * asmF K K' βs ν (mZero K K' βs ν) x| := ⟨_, rfl⟩
  rw [← hDr, ← hδ, ← heM, ← hrs, ← hPt, ← hat]
  constructor
  · intro hstrip
    obtain ⟨GS, hGS⟩ : ∃ GS : ℝ, GS = (13 + 8 * (800 * (H + 4)) * at') * (CS * (at' + 2)) :=
      ⟨_, rfl⟩
    have hGS0 : 0 ≤ GS := by rw [hGS]; positivity
    have hG : ∀ b ∈ uIcc (log βs) (log βt),
        (1 + |innerC0 + Pstar (famA K K' ν (exp b)) * (x - 1)|) *
          asmF K K' (exp b) ν (mZero K K' (exp b) ν) x ≤ GS := by
      intro b hb
      obtain ⟨-, -, -, -, hPb, hPt', -, hab⟩ := hint b hb
      have := hS ν hν (exp b) βt (hgeS _ (hbig b hb)) (hgeS _ ht) hPb hPt' hab x hx
        (by rw [← hPt]; exact hstrip)
      rw [hGS, hat]; exact this
    have h := hR ν hν βs βt (hgeR _ hs) (hgeR _ ht) hast x hx GS hGS0 hG
    rw [← hDr, Real.sqrt_mul (exp_pos _).le, ← hδ, ← heM, ← hrs, ← hEt] at h
    rw [← hGS]
    calc Dr ≤ 10200 * GS * (eM * (rs * √Et)) * δ := h
      _ ≤ 10200 * GS * (eM * (rs * (100 * Pt))) * δ := by
          apply mul_le_mul_of_nonneg_right _ hδ0
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ heM0.le
          exact mul_le_mul_of_nonneg_left hrt100 hrs0
      _ = 1020000 * GS * Pt * (δ * eM) * rs := by ring
  · intro hoff
    have hoff' : 800 * (H + 4) * log Pt < |innerC0 + Pt * (x - 1)| := not_le.mp hoff
    obtain ⟨q1, hq1⟩ : ∃ q1 : ℝ, q1 = Pt ^ (-(H + 1)) := ⟨_, rfl⟩
    have hq10 : 0 ≤ q1 := by rw [hq1]; exact Real.rpow_nonneg hPt0.le _
    rw [← hq1]
    rcases lt_abs.mp hoff' with habove | hbelow
    · -- above the strip
      have hG : ∀ b ∈ uIcc (log βs) (log βt),
          (1 + |innerC0 + Pstar (famA K K' ν (exp b)) * (x - 1)|) *
            asmF K K' (exp b) ν (mZero K K' (exp b) ν) x ≤ q1 * (1 + x) / √Et := by
        intro b hb
        obtain ⟨-, -, -, -, hPb, hPt', -, -⟩ := hint b hb
        have := hA ν hν (exp b) βt (hgeA _ (hbig b hb)) (hgeA _ ht) hPb hPt' x hx
          (by rw [← hPt]; exact habove)
        rw [le_div_iff₀ hrt0, hq1, hPt, hEt]; exact this
      have h := hR ν hν βs βt (hgeR _ hs) (hgeR _ ht) hast x hx _ (by positivity) hG
      rw [← hDr, Real.sqrt_mul (exp_pos _).le, ← hδ, ← heM, ← hrs, ← hEt] at h
      have e : 10200 * (q1 * (1 + x) / √Et) * (eM * (rs * √Et)) * δ
          = 10200 * (q1 * (1 + x)) * (δ * eM) * rs := by
        field_simp
      rw [e] at h
      exact h
    · -- below the strip
      have hbelow' : innerC0 + Pt * (x - 1) < -(800 * (H + 4) * log Pt) := by linarith
      have hG : ∀ b ∈ uIcc (log βs) (log βt),
          (1 + |innerC0 + Pstar (famA K K' ν (exp b)) * (x - 1)|) *
            asmF K K' (exp b) ν (mZero K K' (exp b) ν) x ≤ q1 / √Et := by
        intro b hb
        obtain ⟨-, -, -, -, hPb, -, -, -⟩ := hint b hb
        have := hB ν hν (exp b) βt (hgeB _ (hbig b hb)) (hgeB _ ht) hPb x hx
          (by rw [← hPt]; exact hbelow')
        rw [le_div_iff₀ hrt0, hq1, hPt, hEt]; exact this
      have h := hR ν hν βs βt (hgeR _ hs) (hgeR _ ht) hast x hx _ (by positivity) hG
      rw [← hDr, Real.sqrt_mul (exp_pos _).le, ← hδ, ← heM, ← hrs, ← hEt] at h
      have e : 10200 * (q1 / √Et) * (eM * (rs * √Et)) * δ = 10200 * q1 * (δ * eM) * rs := by
        field_simp
      rw [e] at h
      refine h.trans ?_
      have h1 : q1 ≤ q1 * (1 + x) := by nlinarith
      have h2 : 0 ≤ (δ * eM) * rs := by positivity
      nlinarith

/-! ### Gaussian weights -/

/-- `e^{−a_sx²/2} ≤ e^{−a_tx²/4}` when `|a_s − a_t| ≤ 1`, `a_t ≥ 2`. -/
lemma gw_le_gw_half {as at' : ℝ} (hat : 2 ≤ at') (hdiff : |as - at'| ≤ 1) (x : ℝ) :
    gw as x ≤ gw (at' / 2) x := by
  have has : at' / 2 ≤ as := by have := (abs_le.mp hdiff).1; linarith
  unfold gw
  apply exp_le_exp.mpr
  have := mul_le_mul_of_nonneg_right has (sq_nonneg x)
  linarith

/-- `(1 + x)²e^{−a_sx²/2} ≤ 2e^{−a_tx²/4}` when `|a_s − a_t| ≤ 1`, `a_t ≥ 6`. -/
lemma gw_poly_le_gw_half {as at' : ℝ} (hat : 6 ≤ at') (hdiff : |as - at'| ≤ 1) (x : ℝ) :
    (1 + x) ^ 2 * gw as x ≤ 2 * gw (at' / 2) x := by
  have has : at' - 1 ≤ as := by have := (abs_le.mp hdiff).1; linarith
  have h1 : gw as x ≤ gw (at' / 2) x * exp (-(x ^ 2)) := by
    unfold gw
    rw [← exp_add]
    apply exp_le_exp.mpr
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ as - at' / 2 - 2) (sq_nonneg x)
    linarith
  have h2 : (1 + x) ^ 2 * exp (-(x ^ 2)) ≤ 2 := by
    have h3 := Real.add_one_le_exp (x ^ 2)
    have h4 : exp (-(x ^ 2)) * exp (x ^ 2) = 1 := by
      rw [← exp_add, show -(x ^ 2) + x ^ 2 = 0 by ring, exp_zero]
    have h5 : 0 < exp (-(x ^ 2)) := exp_pos _
    have h6 : (1 + x) ^ 2 ≤ 2 * (1 + x ^ 2) := by nlinarith [sq_nonneg (x - 1)]
    have h7 : (1 + x) ^ 2 * exp (-(x ^ 2)) ≤ 2 * (1 + x ^ 2) * exp (-(x ^ 2)) :=
      mul_le_mul_of_nonneg_right h6 h5.le
    have h8 : (1 + x ^ 2) * exp (-(x ^ 2)) ≤ exp (x ^ 2) * exp (-(x ^ 2)) :=
      mul_le_mul_of_nonneg_right (by linarith) h5.le
    nlinarith
  calc (1 + x) ^ 2 * gw as x ≤ (1 + x) ^ 2 * (gw (at' / 2) x * exp (-(x ^ 2))) :=
        mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    _ = gw (at' / 2) x * ((1 + x) ^ 2 * exp (-(x ^ 2))) := by ring
    _ ≤ gw (at' / 2) x * 2 := mul_le_mul_of_nonneg_left h2 (gw_pos _ _).le
    _ = 2 * gw (at' / 2) x := by ring

/-- On the input strip the Gaussian weight is `≤ 12a_t/P_t` (`e^{−a/2} ≤ 4√a/P`). -/
lemma gw_strip_le {as at' Pt x L : ℝ} (hat : 1 ≤ at') (hdiff : |as - at'| ≤ 1) (hPt0 : 0 < Pt)
    (hup : Pt ≤ 4 * √at' * exp (at' / 2))
    (hsmall : 2 * (at' + 1) * (L + 5 / 4) ≤ Pt)
    (hstrip : |innerC0 + Pt * (x - 1)| ≤ L) :
    gw as x ≤ 12 * at' / Pt := by
  have hc := innerC0_bounds
  obtain ⟨hd1, hd2⟩ := abs_le.mp hdiff
  have has0 : 0 ≤ as := by linarith
  have hPx : Pt * (1 - x) ≤ L + 5 / 4 := by
    have := (abs_le.mp hstrip).1
    linarith
  -- `2a_s(1 − x) ≤ 1`
  have h2 : 2 * as * (1 - x) ≤ 1 := by
    rcases le_or_gt (1 - x) 0 with h | h
    · have : 2 * as * (1 - x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h
      linarith
    · have h3 : 2 * as * (Pt * (1 - x)) ≤ 2 * (at' + 1) * (L + 5 / 4) :=
        mul_le_mul (by linarith) hPx (by positivity) (by linarith)
      have h4 : (2 * as * (1 - x)) * Pt ≤ 1 * Pt := by linarith
      exact le_of_mul_le_mul_right h4 hPt0
  have h5 : as - 1 ≤ as * x ^ 2 := by
    have h6 : 0 ≤ as * (x - 1) ^ 2 := mul_nonneg has0 (sq_nonneg _)
    nlinarith
  have h7 : gw as x ≤ exp (1 - at' / 2) := by
    unfold gw
    apply exp_le_exp.mpr
    linarith
  have h8 : exp (1 - at' / 2) = exp 1 * exp (-(at' / 2)) := by
    rw [← exp_add, sub_eq_add_neg]
  have h9 : exp (-(at' / 2)) ≤ 4 * √at' / Pt := by
    rw [le_div_iff₀ hPt0]
    have h10 : exp (-(at' / 2)) * exp (at' / 2) = 1 := by
      rw [← exp_add, show -(at' / 2) + at' / 2 = 0 by ring, exp_zero]
    have h11 : 0 < exp (-(at' / 2)) := exp_pos _
    have h12 : exp (-(at' / 2)) * Pt ≤ exp (-(at' / 2)) * (4 * √at' * exp (at' / 2)) :=
      mul_le_mul_of_nonneg_left hup h11.le
    have e : exp (-(at' / 2)) * (4 * √at' * exp (at' / 2))
        = 4 * √at' * (exp (-(at' / 2)) * exp (at' / 2)) := by ring
    rw [e, h10, mul_one] at h12
    exact h12
  have hsq : √at' ≤ at' := by
    rw [Real.sqrt_le_iff]
    exact ⟨by linarith, by nlinarith⟩
  have he3 : exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9
    linarith
  have hsq0 : 0 ≤ √at' := Real.sqrt_nonneg _
  calc gw as x ≤ exp 1 * exp (-(at' / 2)) := by rw [← h8]; exact h7
    _ ≤ 3 * (4 * √at' / Pt) := mul_le_mul he3 h9 (exp_pos _).le (by norm_num)
    _ = 12 * √at' / Pt := by ring
    _ ≤ 12 * at' / Pt := div_le_div_of_nonneg_right (by linarith) hPt0.le

/-- The integral over the half-line of the indicator of a bounded interval. -/
lemma integral_Ioi_indicator_Icc_le {lo hi : ℝ} (h : lo ≤ hi) :
    IntegrableOn ((Icc lo hi).indicator fun _ : ℝ => (1 : ℝ)) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), (Icc lo hi).indicator (fun _ : ℝ => (1 : ℝ)) x ≤ hi - lo := by
  have hint : Integrable ((Icc lo hi).indicator fun _ : ℝ => (1 : ℝ)) :=
    (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  refine ⟨hint.integrableOn, ?_⟩
  calc ∫ x in Ioi (0 : ℝ), (Icc lo hi).indicator (fun _ : ℝ => (1 : ℝ)) x
      ≤ ∫ x, (Icc lo hi).indicator (fun _ : ℝ => (1 : ℝ)) x :=
        setIntegral_le_integral hint
          (ae_of_all _ fun x => indicator_nonneg (fun _ _ => zero_le_one) x)
    _ = hi - lo := by
        rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le h]
        simp

/-! ### Pointwise algebra, integration and the final arithmetic -/

/-- The pointwise square of `H_{t,s}(W)` from the two multiplier bounds. -/
lemma near_pointwise_arith {Es Et fs ft u v gs gh A cU NH q m : ℝ} (hEs : 0 < Es)
    (hEt : 0 < Et) (hA : 0 ≤ A) (hcU : 0 ≤ cU) (hNH : 0 ≤ NH) (hq : 0 ≤ q) (hm : 0 ≤ m)
    (hgs : 0 ≤ gs) (hgh : gs ≤ gh)
    (hdE : |Et - Es| ≤ cU * A * √Es * (NH * √Et + q))
    (hdR : |Et * ft - Es * fs| ≤ m * A * √Es) :
    ((√Es)⁻¹ * ((Et - Es) * u + (Et * ft - Es * fs) * v)) ^ 2 * gs ≤
      4 * cU ^ 2 * A ^ 2 * NH ^ 2 * (Et * u ^ 2 * gs) + 4 * cU ^ 2 * A ^ 2 * q ^ 2 * (u ^ 2 * gh)
        + 2 * m ^ 2 * A ^ 2 * (v ^ 2 * gs) := by
  obtain ⟨rs, hrs⟩ : ∃ rs : ℝ, rs = √Es := ⟨_, rfl⟩
  obtain ⟨rt, hrt⟩ : ∃ rt : ℝ, rt = √Et := ⟨_, rfl⟩
  rw [← hrs] at hdE hdR ⊢
  rw [← hrt] at hdE
  have hrs0 : 0 < rs := by rw [hrs]; exact Real.sqrt_pos.mpr hEs
  have hrt0 : 0 ≤ rt := by rw [hrt]; exact Real.sqrt_nonneg _
  have hrt2 : rt ^ 2 = Et := by rw [hrt]; exact Real.sq_sqrt hEt.le
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = cU * A * (NH * rt + q) * |u| := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = m * A * |v| := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := by rw [hp]; positivity
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hX : |rs⁻¹ * ((Et - Es) * u + (Et * ft - Es * fs) * v)| ≤ p + r := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hrs0)]
    have h1 : |(Et - Es) * u + (Et * ft - Es * fs) * v| ≤
        |Et - Es| * |u| + |Et * ft - Es * fs| * |v| := by
      calc |(Et - Es) * u + (Et * ft - Es * fs) * v|
          ≤ |(Et - Es) * u| + |(Et * ft - Es * fs) * v| := abs_add_le _ _
        _ = |Et - Es| * |u| + |Et * ft - Es * fs| * |v| := by rw [abs_mul, abs_mul]
    have h2 : |Et - Es| * |u| ≤ cU * A * rs * (NH * rt + q) * |u| :=
      mul_le_mul_of_nonneg_right hdE (abs_nonneg u)
    have h3 : |Et * ft - Es * fs| * |v| ≤ m * A * rs * |v| :=
      mul_le_mul_of_nonneg_right hdR (abs_nonneg v)
    have h4 : rs⁻¹ * |(Et - Es) * u + (Et * ft - Es * fs) * v| ≤
        rs⁻¹ * (cU * A * rs * (NH * rt + q) * |u| + m * A * rs * |v|) :=
      mul_le_mul_of_nonneg_left (by linarith) (inv_pos.mpr hrs0).le
    have e : rs⁻¹ * (cU * A * rs * (NH * rt + q) * |u| + m * A * rs * |v|) = p + r := by
      rw [hp, hr]; field_simp
    linarith
  have hsq : (rs⁻¹ * ((Et - Es) * u + (Et * ft - Es * fs) * v)) ^ 2 ≤ (p + r) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hX 2
  have h5 : (p + r) ^ 2 ≤ 2 * p ^ 2 + 2 * r ^ 2 := by nlinarith [sq_nonneg (p - r)]
  have h6 : (NH * rt + q) ^ 2 ≤ 2 * NH ^ 2 * Et + 2 * q ^ 2 := by
    rw [← hrt2]; nlinarith [sq_nonneg (NH * rt - q)]
  have hp2 : p ^ 2 ≤ cU ^ 2 * A ^ 2 * (2 * NH ^ 2 * Et + 2 * q ^ 2) * u ^ 2 := by
    have e : p ^ 2 = cU ^ 2 * A ^ 2 * (NH * rt + q) ^ 2 * u ^ 2 := by
      rw [hp, mul_pow, mul_pow, mul_pow, sq_abs]
    rw [e]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h6 (by positivity)) (sq_nonneg u)
  have hr2 : r ^ 2 = m ^ 2 * A ^ 2 * v ^ 2 := by
    rw [hr, mul_pow, mul_pow, sq_abs]
  have h7 : (rs⁻¹ * ((Et - Es) * u + (Et * ft - Es * fs) * v)) ^ 2 ≤
      2 * (cU ^ 2 * A ^ 2 * (2 * NH ^ 2 * Et + 2 * q ^ 2) * u ^ 2) + 2 * (m ^ 2 * A ^ 2 * v ^ 2) := by
    rw [← hr2]; linarith
  have h8 := mul_le_mul_of_nonneg_right h7 hgs
  have h9 : 4 * cU ^ 2 * A ^ 2 * q ^ 2 * (u ^ 2 * gs) ≤ 4 * cU ^ 2 * A ^ 2 * q ^ 2 * (u ^ 2 * gh) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgh (sq_nonneg u)) (by positivity)
  have e2 : (2 * (cU ^ 2 * A ^ 2 * (2 * NH ^ 2 * Et + 2 * q ^ 2) * u ^ 2)
      + 2 * (m ^ 2 * A ^ 2 * v ^ 2)) * gs
      = 4 * cU ^ 2 * A ^ 2 * NH ^ 2 * (Et * u ^ 2 * gs) + 4 * cU ^ 2 * A ^ 2 * q ^ 2 * (u ^ 2 * gs)
        + 2 * m ^ 2 * A ^ 2 * (v ^ 2 * gs) := by ring
  linarith

/-- Integration of a pointwise bound by three integrable functions and the indicator of a
bounded interval. -/
lemma near_integrate {Hf F₁ F₂ F₄ : ℝ → ℝ} {k₁ k₂ k₃ k₄ lo hi : ℝ} (hlh : lo ≤ hi)
    (hk₃ : 0 ≤ k₃)
    (hF1 : IntegrableOn F₁ (Ioi 0)) (hF2 : IntegrableOn F₂ (Ioi 0))
    (hF4 : IntegrableOn F₄ (Ioi 0))
    (hHm : AEStronglyMeasurable Hf (volume.restrict (Ioi 0)))
    (hpt : ∀ x, 0 < x → 0 ≤ Hf x ∧ Hf x ≤ k₁ * F₁ x + k₂ * F₂ x +
      k₃ * (Icc lo hi).indicator (fun _ : ℝ => (1 : ℝ)) x + k₄ * F₄ x) :
    IntegrableOn Hf (Ioi 0) ∧
      ∫ x in Ioi 0, Hf x ≤ k₁ * (∫ x in Ioi 0, F₁ x) + k₂ * (∫ x in Ioi 0, F₂ x) +
        k₃ * (hi - lo) + k₄ * ∫ x in Ioi 0, F₄ x := by
  obtain ⟨hF3, hI3⟩ := integral_Ioi_indicator_Icc_le hlh
  have h1 : IntegrableOn (fun x => k₁ * F₁ x) (Ioi 0) := Integrable.const_mul hF1 k₁
  have h2 : IntegrableOn (fun x => k₂ * F₂ x) (Ioi 0) := Integrable.const_mul hF2 k₂
  have h3 : IntegrableOn (fun x => k₃ * (Icc lo hi).indicator (fun _ : ℝ => (1 : ℝ)) x) (Ioi 0) :=
    Integrable.const_mul hF3 k₃
  have h4 : IntegrableOn (fun x => k₄ * F₄ x) (Ioi 0) := Integrable.const_mul hF4 k₄
  have h12 : IntegrableOn (fun x => k₁ * F₁ x + k₂ * F₂ x) (Ioi 0) := h1.add h2
  have h123 : IntegrableOn (fun x => k₁ * F₁ x + k₂ * F₂ x +
      k₃ * (Icc lo hi).indicator (fun _ : ℝ => (1 : ℝ)) x) (Ioi 0) := h12.add h3
  have hg : IntegrableOn (fun x => k₁ * F₁ x + k₂ * F₂ x +
      k₃ * (Icc lo hi).indicator (fun _ : ℝ => (1 : ℝ)) x + k₄ * F₄ x) (Ioi 0) := h123.add h4
  have hae : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ Hf x ∧ Hf x ≤ k₁ * F₁ x + k₂ * F₂ x +
      k₃ * (Icc lo hi).indicator (fun _ : ℝ => (1 : ℝ)) x + k₄ * F₄ x := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact ae_of_all _ fun x hx => hpt x hx
  have hHi : IntegrableOn Hf (Ioi 0) := by
    refine Integrable.mono' hg hHm ?_
    filter_upwards [hae] with x hx
    rw [Real.norm_of_nonneg hx.1]; exact hx.2
  refine ⟨hHi, ?_⟩
  have hmono : ∫ x in Ioi 0, Hf x ≤ ∫ x in Ioi 0, (k₁ * F₁ x + k₂ * F₂ x +
      k₃ * (Icc lo hi).indicator (fun _ : ℝ => (1 : ℝ)) x + k₄ * F₄ x) := by
    apply MeasureTheory.integral_mono_ae hHi hg
    filter_upwards [hae] with x hx
    exact hx.2
  have hsplit : ∫ x in Ioi 0, (k₁ * F₁ x + k₂ * F₂ x +
      k₃ * (Icc lo hi).indicator (fun _ : ℝ => (1 : ℝ)) x + k₄ * F₄ x)
      = k₁ * (∫ x in Ioi 0, F₁ x) + k₂ * (∫ x in Ioi 0, F₂ x) +
        k₃ * (∫ x in Ioi 0, (Icc lo hi).indicator (fun _ : ℝ => (1 : ℝ)) x) +
        k₄ * ∫ x in Ioi 0, F₄ x := by
    rw [integral_add h123 h4, integral_add h12 h3, integral_add h1 h2,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  have h5 : k₃ * (∫ x in Ioi 0, (Icc lo hi).indicator (fun _ : ℝ => (1 : ℝ)) x) ≤ k₃ * (hi - lo) :=
    mul_le_mul_of_nonneg_left hI3 hk₃
  linarith

/-- The final arithmetic of Theorem `reactbridgev5:near`. -/
lemma near_final_arith {I I₁ Ju Jv X S A cU NH q eR c₃ : ℝ} (hI₁ : 0 ≤ I₁) (hJu : 0 ≤ Ju)
    (hJv : 0 ≤ Jv) (hX : 0 ≤ X) (hS : 0 ≤ S) (hA : 0 ≤ A) (hq : 0 ≤ q)
    (heR : 1 ≤ eR) (hc₃ : 0 ≤ c₃)
    (hI : I ≤ 4 * cU ^ 2 * A ^ 2 * NH ^ 2 * I₁ + 4 * cU ^ 2 * A ^ 2 * q ^ 2 * Ju +
      A ^ 2 * c₃ * S ^ 2 + A ^ 2 * q ^ 2 * Jv)
    (hI₁' : √I₁ ≤ eR * X + q * √Ju) :
    √I ≤ A * √(4 * cU ^ 2 * NH ^ 2 * eR ^ 2 + 4 * cU ^ 2 + c₃ + 1) *
      (S + X + q * √(Ju + Jv)) := by
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = S + X + q * √(Ju + Jv) := ⟨_, rfl⟩
  rw [← hZ]
  have hsJ0 : 0 ≤ √(Ju + Jv) := Real.sqrt_nonneg _
  have hsu : √Ju ≤ √(Ju + Jv) := Real.sqrt_le_sqrt (by linarith)
  have hsv : √Jv ≤ √(Ju + Jv) := Real.sqrt_le_sqrt (by linarith)
  have hqJ : 0 ≤ q * √(Ju + Jv) := mul_nonneg hq hsJ0
  have hZ0 : 0 ≤ Z := by rw [hZ]; linarith
  have hqu : q * √Ju ≤ Z := by
    have := mul_le_mul_of_nonneg_left hsu hq
    rw [hZ]; linarith
  have hqv : q * √Jv ≤ Z := by
    have := mul_le_mul_of_nonneg_left hsv hq
    rw [hZ]; linarith
  have hSZ : S ≤ Z := by rw [hZ]; linarith
  have hXq : eR * X + q * √Ju ≤ eR * Z := by
    have h1 : q * √Ju ≤ eR * (q * √Ju) :=
      le_mul_of_one_le_left (mul_nonneg hq (Real.sqrt_nonneg _)) heR
    have h2 : X + q * √Ju ≤ Z := by
      have := mul_le_mul_of_nonneg_left hsu hq
      rw [hZ]; linarith
    have h3 : eR * (X + q * √Ju) ≤ eR * Z := mul_le_mul_of_nonneg_left h2 (by linarith)
    linarith
  have hI1Z : I₁ ≤ eR ^ 2 * Z ^ 2 := by
    have h1 : √I₁ ≤ eR * Z := hI₁'.trans hXq
    have h2 : √I₁ ^ 2 ≤ (eR * Z) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rw [Real.sq_sqrt hI₁, mul_pow] at h2
    exact h2
  have hJuZ : q ^ 2 * Ju ≤ Z ^ 2 := by
    have h2 : (q * √Ju) ^ 2 ≤ Z ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hq (Real.sqrt_nonneg _)) hqu 2
    rw [mul_pow, Real.sq_sqrt hJu] at h2
    exact h2
  have hJvZ : q ^ 2 * Jv ≤ Z ^ 2 := by
    have h2 : (q * √Jv) ^ 2 ≤ Z ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hq (Real.sqrt_nonneg _)) hqv 2
    rw [mul_pow, Real.sq_sqrt hJv] at h2
    exact h2
  have hS2 : S ^ 2 ≤ Z ^ 2 := pow_le_pow_left₀ hS hSZ 2
  have hbound : I ≤ (A * Z) ^ 2 * (4 * cU ^ 2 * NH ^ 2 * eR ^ 2 + 4 * cU ^ 2 + c₃ + 1) := by
    have t1 : 4 * cU ^ 2 * A ^ 2 * NH ^ 2 * I₁ ≤ 4 * cU ^ 2 * A ^ 2 * NH ^ 2 * (eR ^ 2 * Z ^ 2) :=
      mul_le_mul_of_nonneg_left hI1Z (by positivity)
    have t2 : 4 * cU ^ 2 * A ^ 2 * (q ^ 2 * Ju) ≤ 4 * cU ^ 2 * A ^ 2 * Z ^ 2 :=
      mul_le_mul_of_nonneg_left hJuZ (by positivity)
    have t3 : A ^ 2 * c₃ * S ^ 2 ≤ A ^ 2 * c₃ * Z ^ 2 :=
      mul_le_mul_of_nonneg_left hS2 (by positivity)
    have t4 : A ^ 2 * (q ^ 2 * Jv) ≤ A ^ 2 * Z ^ 2 :=
      mul_le_mul_of_nonneg_left hJvZ (by positivity)
    have e : (A * Z) ^ 2 * (4 * cU ^ 2 * NH ^ 2 * eR ^ 2 + 4 * cU ^ 2 + c₃ + 1)
        = 4 * cU ^ 2 * A ^ 2 * NH ^ 2 * (eR ^ 2 * Z ^ 2) + 4 * cU ^ 2 * A ^ 2 * Z ^ 2
          + A ^ 2 * c₃ * Z ^ 2 + A ^ 2 * Z ^ 2 := by ring
    have e2 : 4 * cU ^ 2 * A ^ 2 * q ^ 2 * Ju = 4 * cU ^ 2 * A ^ 2 * (q ^ 2 * Ju) := by ring
    have e3 : A ^ 2 * q ^ 2 * Jv = A ^ 2 * (q ^ 2 * Jv) := by ring
    rw [e]; linarith
  calc √I ≤ √((A * Z) ^ 2 * (4 * cU ^ 2 * NH ^ 2 * eR ^ 2 + 4 * cU ^ 2 + c₃ + 1)) :=
        Real.sqrt_le_sqrt hbound
    _ = A * Z * √(4 * cU ^ 2 * NH ^ 2 * eR ^ 2 + 4 * cU ^ 2 + c₃ + 1) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hA hZ0)]
    _ = A * √(4 * cU ^ 2 * NH ^ 2 * eR ^ 2 + 4 * cU ^ 2 + c₃ + 1) * Z := by ring

end ThermoBlowup
