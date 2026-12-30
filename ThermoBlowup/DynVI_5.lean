/-
Copyright (c) 2026. All rights reserved.

# Track EVI (Part 5): `#21 trajsourcev6:theorem` and `#22 trajsourcev6:difference`

Delivers:
- `Need.allpairv4_kernel PF C` (literal `Prop` capturing Track A's Part IV frozen kernel
  bounds and moments for `KprepY`, `KprepX`, `Kburn`, `Kord`, `pairFormDomain` regularity,
  and measurability of the frozen-kernel norm integrands).
- **#21 (`trajsourcev6:theorem`, paper line 25085)**:
  - `trajsourcev6_theorem_gen_statement PF ρ C` (general `2 ≤ ρ`, `0 ≤ k` using
    `Dyn.V.IsSlowPathOnPow` per paper `allpairv4:speed` L20567 & Track EVIIA coordination note)
    and its proof `trajsourcev6_theorem_gen_of` from `Need.allpairv4_kernel PF C`.
  - `trajsourcev6_theorem_statement'' PF ρ C` (`2 ≤ ρ → trajsourcev6_theorem_statement' PF ρ C`)
    and its `k = 2` specialization `trajsourcev6_theorem_of`.
- **#22 (`trajsourcev6:difference`, paper line 25202)**:
  - `trajsourcev6_difference_gen_statement PF ρ C` (general `2 ≤ ρ`, `0 ≤ k`, plus joint
    measurability of `dilOp (Wu t)` and `dilOp (Wv t)` per paper L25088/L25203)
    and its proof `trajsourcev6_difference_gen_of` from `Need.allpairv4_kernel PF C`
    (discharging `#6 reactbridgev5:near` via `Dyn.V.reactbridgev5_near_of` and `#17` via
    `filteredprepv6_nearby_proved`).
  - `trajsourcev6_difference_statement'' PF ρ C` (`k = 2`) and its specialization
    `trajsourcev6_difference_of`.
-/
import ThermoBlowup.DynStmtR2
import ThermoBlowup.DynStmtR3
import ThermoBlowup.DynVI_1
import ThermoBlowup.DynVI_2
import ThermoBlowup.DynV4
import ThermoBlowup.ProfileH6

open Real Set Filter Topology MeasureTheory
open scoped ContDiff BoundedContinuousFunction Pointwise

namespace ThermoBlowup.Dyn.VI

/-! ### 1. Auxiliary polynomial, profile-comparison, envelope, and `toLpOU` helpers -/

/-- For any `PosPoly`, `P.eval a ≤ C * (1 + a)^P.deg` for all `a ≥ 0` with `C > 0`. -/
private lemma posPoly_le_const_oneAddPow (P : PosPoly) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ≥ (0 : ℝ), P.eval a ≤ C * (1 + a) ^ P.deg := by
  set C : ℝ := (∑ j ∈ Finset.range (P.deg + 1), P.coeff j) + 1
  have hC : 0 < C := by
    have hnn : 0 ≤ ∑ j ∈ Finset.range (P.deg + 1), P.coeff j :=
      Finset.sum_nonneg fun j _ => P.nonneg j
    linarith only [hnn]
  refine ⟨C, hC, fun a ha => ?_⟩
  have h1 := PosPoly.eval_le_sum_mul_oneAddPow P ha
  rw [Real.rpow_natCast] at h1
  have hpow : 0 ≤ (1 + a) ^ P.deg := pow_nonneg (by linarith only [ha]) _
  nlinarith only [h1, hpow]

/-- Nearby ratio of `refMu`: `|μ_t - μ_s| ≤ 9 * exp 5 * μ_s * |a_t - a_s|` when `|a_t - a_s| ≤ 1`. -/
private lemma refMu_near_diff :
    ∃ β₁ : ℝ, 4 < β₁ ∧ ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      ∀ βs βt : ℝ, β₁ ≤ βs → β₁ ≤ βt → |refA ν βt - refA ν βs| ≤ 1 →
        |refMu ν βt - refMu ν βs| ≤ 9 * Real.exp 5 * refMu ν βs * |refA ν βt - refA ν βs| := by
  obtain ⟨βS, hβS, hS⟩ := Dyn.V.ref_scale_bounds
  obtain ⟨βA, hβA, hLip⟩ := Dyn.V.refA_log_lip
  obtain ⟨βF, hβF, hFu⟩ := Dyn.V.profF_global_upper
  refine ⟨max (max βS βA) βF,
    lt_of_lt_of_le hβS (le_trans (le_max_left _ _) (le_max_left _ _)),
    fun ν hν βs βt hβs hβt hnear => ?_⟩
  have hβsS : βS ≤ βs := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβs
  have hβtS : βS ≤ βt := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβt
  have hβsA : βA ≤ βs := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβs
  have hβtA : βA ≤ βt := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβt
  have hβsF : βF ≤ βs := le_trans (le_max_right _ _) hβs
  have hβtF : βF ≤ βt := le_trans (le_max_right _ _) hβt
  have hβs0 : 0 < βs := by linarith only [hβS, hβsS]
  have hβt0 : 0 < βt := by linarith only [hβS, hβtS]
  have hμs0 : 0 < refMu ν βs := (hFu ν hν βs hβsF).2.2.1
  have hμt0 : 0 < refMu ν βt := (hFu ν hν βt hβtF).2.2.1
  -- MVT on `u ↦ log (refMu ν (exp u))` on `[min (log βs) (log βt), max (log βs) (log βt)]`
  set us := Real.log βs
  set ut := Real.log βt
  set u₁ := min us ut
  set u₂ := max us ut
  have hmv := (convex_Icc u₁ u₂).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u => Real.log (refMu ν (Real.exp u)))
    (f' := fun u => Real.exp u * deriv (refMu ν) (Real.exp u) / refMu ν (Real.exp u))
    (C := 9)
    (fun u hu => by
      have hβu : max (max βS βA) βF ≤ Real.exp u := by
        have hmin : min βs βt ≤ Real.exp u := by
          rcases le_total βs βt with h | h
          · rw [min_eq_left h]
            have h1 : us ≤ u := by
              have : u₁ = us := min_eq_left (Real.log_le_log hβs0 h)
              linarith only [hu.1, this]
            rw [← Real.exp_log hβs0]; exact Real.exp_le_exp.mpr h1
          · rw [min_eq_right h]
            have h1 : ut ≤ u := by
              have : u₁ = ut := min_eq_right (Real.log_le_log hβt0 h)
              linarith only [hu.1, this]
            rw [← Real.exp_log hβt0]; exact Real.exp_le_exp.mpr h1
        exact (le_min hβs hβt).trans hmin
      have hsc := hS ν hν (Real.exp u) (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβu)
      have hμu0 : 0 < refMu ν (Real.exp u) := (hFu ν hν (Real.exp u) (le_trans (le_max_right _ _) hβu)).2.2.1
      have hd1 : HasDerivAt (fun r => refMu ν (Real.exp r))
          (Real.exp u * deriv (refMu ν) (Real.exp u)) u :=
        (hsc.2.2.2.2.2.2.2.2.2.2.2.1.comp u (Real.hasDerivAt_exp u)).congr_deriv (by ring)
      exact (hd1.log hμu0.ne').hasDerivWithinAt)
    (fun u hu => by
      have hβu : max (max βS βA) βF ≤ Real.exp u := by
        have hmin : min βs βt ≤ Real.exp u := by
          rcases le_total βs βt with h | h
          · rw [min_eq_left h]
            have : u₁ = us := min_eq_left (Real.log_le_log hβs0 h)
            rw [← Real.exp_log hβs0]; exact Real.exp_le_exp.mpr (by linarith only [hu.1, this])
          · rw [min_eq_right h]
            have : u₁ = ut := min_eq_right (Real.log_le_log hβt0 h)
            rw [← Real.exp_log hβt0]; exact Real.exp_le_exp.mpr (by linarith only [hu.1, this])
        exact (le_min hβs hβt).trans hmin
      have hsc := hS ν hν (Real.exp u) (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβu)
      have hμu0 : 0 < refMu ν (Real.exp u) := (hFu ν hν (Real.exp u) (le_trans (le_max_right _ _) hβu)).2.2.1
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hμu0, div_le_iff₀ hμu0]
      exact hsc.2.2.2.2.2.2.2.2.2.2.2.2.1)
    ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.exp_log hβt0, Real.exp_log hβs0] at hmv
  have hlog_lip : |ut - us| ≤ (10 / 19 : ℝ) * |refA ν βt - refA ν βs| := by
    have h := ((hLip ν hν).2 βs βt hβsA hβtA).1
    linarith only [h]
  set y := Real.log (refMu ν βt) - Real.log (refMu ν βs)
  have hy_bd : |y| ≤ 5 * |refA ν βt - refA ν βs| := by
    have h1 : |y| ≤ 9 * |ut - us| := hmv
    linarith only [h1, hlog_lip, abs_nonneg (refA ν βt - refA ν βs)]
  have hy_5 : |y| ≤ 5 := hy_bd.trans (by linarith only [hnear])
  -- `|exp y - 1| ≤ exp |y| * |y|` via MVT on `exp`
  have hexp_mv := (convex_Icc (min 0 y) (max 0 y)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.exp) (f' := Real.exp) (C := Real.exp |y|)
    (fun z _ => (Real.hasDerivAt_exp z).hasDerivWithinAt)
    (fun z hz => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos z)]
      apply Real.exp_le_exp.mpr
      have hz_hi : z ≤ max 0 y := hz.2
      exact hz_hi.trans (max_le (abs_nonneg y) (le_abs_self y)))
    ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.exp_zero, sub_zero] at hexp_mv
  have hrat : refMu ν βt - refMu ν βs = refMu ν βs * (Real.exp y - 1) := by
    unfold y; rw [Real.exp_sub, Real.exp_log hμt0, Real.exp_log hμs0, mul_sub, mul_div_cancel₀ _ hμs0.ne', mul_one]
  rw [hrat, abs_mul, abs_of_pos hμs0]
  have hexp5 : Real.exp |y| ≤ Real.exp 5 := Real.exp_le_exp.mpr hy_5
  calc refMu ν βs * |Real.exp y - 1|
      ≤ refMu ν βs * (Real.exp |y| * |y|) := mul_le_mul_of_nonneg_left hexp_mv hμs0.le
    _ ≤ refMu ν βs * (Real.exp 5 * (9 * |refA ν βt - refA ν βs|)) := by
        apply mul_le_mul_of_nonneg_left _ hμs0.le
        exact mul_le_mul hexp5 (by linarith only [hy_bd, abs_nonneg (refA ν βt - refA ν βs)])
          (abs_nonneg _) (Real.exp_pos _).le
    _ = 9 * Real.exp 5 * refMu ν βs * |refA ν βt - refA ν βs| := by ring

/-- Uniform pointwise ratio of `√(E_t / E_s)` for nearby profiles `|a_t - a_s| ≤ 1`,
proved directly from `ProfileH6.profile_H6` and `Dyn.V.refA_log_lip` (no `Need.*`). -/
private lemma sqrt_E_ratio_near :
    ∃ β₁ : ℝ, 4 < β₁ ∧ ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      ∀ βs βt : ℝ, β₁ ≤ βs → β₁ ≤ βt → |refA ν βt - refA ν βs| ≤ 1 →
        ∀ x ≥ (0 : ℝ),
          √(profEvalE ν βt x) / √(profEvalE ν βs x) ≤
            Real.exp (700 * refP ν βs * |refA ν βt - refA ν βs|) := by
  obtain ⟨βH6, hH6⟩ := profile_H6 canonColdFamily
  obtain ⟨βS, hβS, hS⟩ := Dyn.V.ref_scale_bounds
  obtain ⟨βA, hβA, hLip⟩ := Dyn.V.refA_log_lip
  refine ⟨max (max βS βA) βH6,
    lt_of_lt_of_le hβS (le_trans (le_max_left _ _) (le_max_left _ _)),
    fun ν hν βs βt hβs hβt hnear x hx => ?_⟩
  have hβsS : βS ≤ βs := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβs
  have hβtS : βS ≤ βt := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβt
  have hβsA : βA ≤ βs := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβs
  have hβtA : βA ≤ βt := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβt
  have hβs0 : 0 < βs := by linarith only [hβS, hβsS]
  have hβt0 : 0 < βt := by linarith only [hβS, hβtS]
  have has50 : 50000 ≤ refA ν βs := (hS ν hν βs hβsS).1
  have hPs_pos : 0 < refP ν βs := by linarith only [(hS ν hν βs hβsS).2.2.2.2.2.1, hβs0]
  set us := Real.log βs
  set ut := Real.log βt
  set u₁ := min us ut
  set u₂ := max us ut
  -- For any `u ∈ [u₁, u₂]`, `|β * wd| ≤ 650 * refP ν (exp u) ≤ 1300 * refP ν βs`
  have hmv := (convex_Icc u₁ u₂).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u => profW ν (Real.exp u) x)
    (f' := fun u => Real.exp u * deriv (fun β => profW ν β x) (Real.exp u))
    (C := 1300 * refP ν βs)
    (fun u hu => by
      have hβu : max (max βS βA) βH6 ≤ Real.exp u := by
        have hmin : min βs βt ≤ Real.exp u := by
          rcases le_total βs βt with h | h
          · rw [min_eq_left h]
            have : u₁ = us := min_eq_left (Real.log_le_log hβs0 h)
            rw [← Real.exp_log hβs0]; exact Real.exp_le_exp.mpr (by linarith only [hu.1, this])
          · rw [min_eq_right h]
            have : u₁ = ut := min_eq_right (Real.log_le_log hβt0 h)
            rw [← Real.exp_log hβt0]; exact Real.exp_le_exp.mpr (by linarith only [hu.1, this])
        exact (le_min hβs hβt).trans hmin
      have hβuH6 : βH6 ≤ Real.exp u := le_trans (le_max_right _ _) hβu
      obtain ⟨wd, _, _, hwd, _, _, _, _, _, _⟩ := hH6 (Real.exp u) hβuH6 ν hν x hx
      have hwd' : HasDerivAt (fun β => profW ν β x) wd (Real.exp u) := by
        have heq : (fun β => profW ν β x) = (fun β => asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) := by
          funext β; unfold profW; rw [abs_of_nonneg hx]
        rwa [heq]
      have hd_eq : deriv (fun β => profW ν β x) (Real.exp u) = wd := hwd'.deriv
      rw [hd_eq]
      exact ((hwd'.comp u (Real.hasDerivAt_exp u)).congr_deriv (by ring)).hasDerivWithinAt)
    (fun u hu => by
      have hβu : max (max βS βA) βH6 ≤ Real.exp u := by
        have hmin : min βs βt ≤ Real.exp u := by
          rcases le_total βs βt with h | h
          · rw [min_eq_left h]
            have : u₁ = us := min_eq_left (Real.log_le_log hβs0 h)
            rw [← Real.exp_log hβs0]; exact Real.exp_le_exp.mpr (by linarith only [hu.1, this])
          · rw [min_eq_right h]
            have : u₁ = ut := min_eq_right (Real.log_le_log hβt0 h)
            rw [← Real.exp_log hβt0]; exact Real.exp_le_exp.mpr (by linarith only [hu.1, this])
        exact (le_min hβs hβt).trans hmin
      have hβuH6 : βH6 ≤ Real.exp u := le_trans (le_max_right _ _) hβu
      have hβuS : βS ≤ Real.exp u := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβu
      have hβuA : βA ≤ Real.exp u := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβu
      have hau50 : 50000 ≤ refA ν (Real.exp u) := (hS ν hν (Real.exp u) hβuS).1
      have hPu1 : 1 ≤ refP ν (Real.exp u) := by linarith only [(hS ν hν (Real.exp u) hβuS).2.2.2.2.2.1, hβS, hβuS]
      -- `|refA ν (exp u) - refA ν βs| ≤ 1` by monotonicity of `refA`
      have hau_near : |refA ν (Real.exp u) - refA ν βs| ≤ 1 := by
        have hmono := (hLip ν hν).1.monotoneOn
        have hu_le_max : Real.exp u ≤ max βs βt := by
          rcases le_total βs βt with h | h
          · rw [max_eq_right h]
            have : u₂ = ut := max_eq_right (Real.log_le_log hβs0 h)
            rw [← Real.exp_log hβt0]; exact Real.exp_le_exp.mpr (by linarith only [hu.2, this])
          · rw [max_eq_left h]
            have : u₂ = us := max_eq_left (Real.log_le_log hβt0 h)
            rw [← Real.exp_log hβs0]; exact Real.exp_le_exp.mpr (by linarith only [hu.2, this])
        have hmin_le_u : min βs βt ≤ Real.exp u := by
          rcases le_total βs βt with h | h
          · rw [min_eq_left h]
            have : u₁ = us := min_eq_left (Real.log_le_log hβs0 h)
            rw [← Real.exp_log hβs0]; exact Real.exp_le_exp.mpr (by linarith only [hu.1, this])
          · rw [min_eq_right h]
            have : u₁ = ut := min_eq_right (Real.log_le_log hβt0 h)
            rw [← Real.exp_log hβt0]; exact Real.exp_le_exp.mpr (by linarith only [hu.1, this])
        have h1 : min (refA ν βs) (refA ν βt) ≤ refA ν (Real.exp u) := by
          rcases le_total βs βt with h | h
          · rw [min_eq_left h] at hmin_le_u
            exact (min_le_left _ _).trans (hmono hβsA hβuA hmin_le_u)
          · rw [min_eq_right h] at hmin_le_u
            exact (min_le_right _ _).trans (hmono hβtA hβuA hmin_le_u)
        have h2 : refA ν (Real.exp u) ≤ max (refA ν βs) (refA ν βt) := by
          rcases le_total βs βt with h | h
          · rw [max_eq_right h] at hu_le_max
            exact (hmono hβuA hβtA hu_le_max).trans (le_max_right _ _)
          · rw [max_eq_left h] at hu_le_max
            exact (hmono hβuA hβsA hu_le_max).trans (le_max_left _ _)
        have hd := abs_le.mp hnear
        have hmin_ge : refA ν βs - 1 ≤ min (refA ν βs) (refA ν βt) :=
          le_min (by linarith) (by linarith only [hd.1])
        have hmax_le : max (refA ν βs) (refA ν βt) ≤ refA ν βs + 1 :=
          max_le (by linarith) (by linarith only [hd.2])
        exact abs_le.mpr ⟨by linarith only [h1, hmin_ge], by linarith only [h2, hmax_le]⟩
      have hPu_le : refP ν (Real.exp u) ≤ 2 * refP ν βs :=
        (Dyn.V.Pstar_near_bounds (by linarith only [has50]) (by linarith only [hau50]) hau_near).2
      obtain ⟨wd, _, _, hwd, _, _, _, hhot, hcold, _⟩ := hH6 (Real.exp u) hβuH6 ν hν x hx
      have hwd' : HasDerivAt (fun β => profW ν β x) wd (Real.exp u) := by
        have heq : (fun β => profW ν β x) = (fun β => asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) := by
          funext β; unfold profW; rw [abs_of_nonneg hx]
        rwa [heq]
      rw [Real.norm_eq_abs, hwd'.deriv]
      have hbd_u : |Real.exp u * wd| ≤ 650 * refP ν (Real.exp u) := by
        rcases le_or_gt x 1 with hx1 | hx1
        · have hc := (hcold hx1).1
          have hEpos : 0 < Real.exp (asmW canonK canonK' (Real.exp u) ν (mZero canonK canonK' (Real.exp u) ν) x) :=
            Real.exp_pos _
          have heq : Real.exp u * (Real.exp (asmW canonK canonK' (Real.exp u) ν (mZero canonK canonK' (Real.exp u) ν) x) * wd) =
              Real.exp (asmW canonK canonK' (Real.exp u) ν (mZero canonK canonK' (Real.exp u) ν) x) * (Real.exp u * wd) := by ring
          rw [heq, abs_mul, abs_of_pos hEpos] at hc
          have h1 : |Real.exp u * wd| ≤ 650 * Pstar (mZero canonK canonK' (Real.exp u) ν).2.2.2.1 :=
            le_of_mul_le_mul_left (by linarith only [hc]) hEpos
          exact h1
        · exact (hhot hx1.le).1.trans (by linarith only [hPu1])
      linarith only [hbd_u, hPu_le])
    ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.exp_log hβt0, Real.exp_log hβs0] at hmv
  have hlog_lip : |ut - us| ≤ (10 / 19 : ℝ) * |refA ν βt - refA ν βs| := by
    have h := ((hLip ν hν).2 βs βt hβsA hβtA).1
    linarith only [h]
  have hw_diff : profW ν βt x - profW ν βs x ≤ 1400 * refP ν βs * |refA ν βt - refA ν βs| := by
    have h1 : |profW ν βt x - profW ν βs x| ≤ 1300 * refP ν βs * |ut - us| := hmv
    have h2 : 1300 * refP ν βs * |ut - us| ≤ 1300 * refP ν βs * ((10 / 19 : ℝ) * |refA ν βt - refA ν βs|) :=
      mul_le_mul_of_nonneg_left hlog_lip (by positivity)
    have h3 : 1300 * refP ν βs * ((10 / 19 : ℝ) * |refA ν βt - refA ν βs|) ≤
        1400 * refP ν βs * |refA ν βt - refA ν βs| := by
      have : 0 ≤ refP ν βs * |refA ν βt - refA ν βs| := mul_nonneg hPs_pos.le (abs_nonneg _)
      nlinarith only [this]
    exact ((le_abs_self _).trans h1).trans (h2.trans h3)
  have hrat : √(profEvalE ν βt x) / √(profEvalE ν βs x) = Real.exp ((profW ν βt x - profW ν βs x) / 2) := by
    unfold profEvalE
    rw [← Real.exp_half, ← Real.exp_half, ← Real.exp_sub]; congr 1; ring
  rw [hrat]
  exact Real.exp_le_exp.mpr (by linarith only [hw_diff])

/-- Global upper bound `profEvalE ν β x ≤ exp (2 * refA ν β)` for all `x ≥ 0` and large `β`. -/
private lemma profEvalE_global_le :
    ∃ β₁ : ℝ, 4 < β₁ ∧ ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ β ≥ β₁,
      ∀ x ≥ (0 : ℝ), profEvalE ν β x ≤ Real.exp (2 * refA ν β) := by
  obtain ⟨βH1, hH1⟩ := profile_H1_scales canonColdFamily
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  refine ⟨max (max βH1 βZ) 5, lt_of_lt_of_le (by norm_num) (le_max_right _ _), fun ν hν β hβ x hx => ?_⟩
  have hβH1 : βH1 ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hβ)
  have hβZ : βZ ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hβ)
  obtain ⟨hy, hy0⟩ := hZ β hβZ ν hν
  obtain ⟨ξm, _, hmax, _, hP_le, _, _, _, _, _, _, _, _⟩ := hH1 β hβH1 ν hν _ hy hy0
  have hν0 : 0 < ν := by linarith only [hν.1]
  have hE_le : profEvalE ν β x ≤ Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) ξm) := by
    unfold profEvalE profW; rw [abs_of_nonneg hx]
    exact Real.exp_le_exp.mpr (hmax x hx)
  have hsq : Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) ξm) ≤
      asmP canonK canonK' β ν (mZero canonK canonK' β ν) ξm ^ 2 := by
    unfold asmP
    rw [Real.sq_sqrt (by positivity)]
    have h2 : 1 ≤ 2 / ν := by rw [one_le_div hν0]; linarith only [hν.2]
    calc Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) ξm)
        ≤ (2 / ν) * Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) ξm) :=
          le_mul_of_one_le_left (Real.exp_pos _).le h2
      _ = 2 * Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) ξm) / ν := by ring
  have hP2 : asmP canonK canonK' β ν (mZero canonK canonK' β ν) ξm ^ 2 ≤ Real.exp (2 * refA ν β) := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hP_le 2
    rwa [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (mZero canonK canonK' β ν).2.2.2.1 = 2 * refA ν β by
      push_cast; rfl] at h1
  exact hE_le.trans (hsq.trans hP2)

/-- Joint measurability of `(Icc s₀ s₁ ×ˢ Ioi 0).indicator (fun (t, x) => profF ν (β t) x)` and
`profEvalE ν (β t) x` whenever `β` is continuous on `[s₀, s₁]` and `βAs ≤ β t`. -/
private lemma profF_and_E_joint_ind_meas {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) :
    ∃ βAs : ℝ, ∀ {s₀ s₁ : ℝ} {β : ℝ → ℝ},
      ContinuousOn β (Icc s₀ s₁) → (∀ t ∈ Icc s₀ s₁, βAs ≤ β t) →
      Measurable ((Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (fun p : ℝ × ℝ => profF ν (β p.1) p.2)) ∧
      Measurable ((Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (fun p : ℝ × ℝ => profEvalE ν (β p.1) p.2)) := by
  obtain ⟨βAs, hAs⟩ := ProfileC1.assemblev3_theorem canonColdFamily
  refine ⟨βAs, fun {s₀ s₁ β} hβ_cont hβ_ge => ?_⟩
  have hAs_all := hAs ν hν
  have hbcf_joint : ∀ (X : ℝ) (_hX : 0 ≤ X) (G : ℝ → (Icc (0 : ℝ) X →ᵇ ℝ)),
      ContinuousOn G (Ici βAs) →
      ContinuousOn (fun p : ℝ × ℝ => if hx : p.2 ∈ Icc 0 X then G p.1 ⟨p.2, hx⟩ else 0) (Ici βAs ×ˢ Icc 0 X) := by
    intro X _ G hG p hp
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁, hG₁⟩ := Metric.continuousWithinAt_iff.mp (hG p.1 hp.1) (ε / 2) (by linarith only [hε])
    obtain ⟨δ₂, hδ₂, hGp₂⟩ := Metric.continuousWithinAt_iff.mp
      ((G p.1).continuous.continuousWithinAt (s := univ) (x := ⟨p.2, hp.2⟩)) (ε / 2) (by linarith only [hε])
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun q hq hd => ?_⟩
    simp only [hp.2, hq.2, ↓reduceDIte]
    have hd1 : dist q.1 p.1 < δ₁ := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hd (min_le_left _ _))
    have hd2 : dist (⟨q.2, hq.2⟩ : Icc (0 : ℝ) X) ⟨p.2, hp.2⟩ < δ₂ :=
      lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hd (min_le_right _ _))
    have h1 : dist (G q.1 ⟨q.2, hq.2⟩) (G p.1 ⟨q.2, hq.2⟩) < ε / 2 :=
      lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist _) (hG₁ hq.1 hd1)
    have h2 : dist (G p.1 ⟨q.2, hq.2⟩) (G p.1 ⟨p.2, hp.2⟩) < ε / 2 := hGp₂ (mem_univ _) hd2
    calc dist (G q.1 ⟨q.2, hq.2⟩) (G p.1 ⟨p.2, hp.2⟩)
        ≤ dist (G q.1 ⟨q.2, hq.2⟩) (G p.1 ⟨q.2, hq.2⟩) + dist (G p.1 ⟨q.2, hq.2⟩) (G p.1 ⟨p.2, hp.2⟩) :=
          dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε
  have hF_jcont : ∀ X ≥ (0 : ℝ), ContinuousOn (Function.uncurry (profF ν)) (Ici βAs ×ˢ Icc 0 X) := fun X hX => by
    have hC := hbcf_joint X hX (ProfileC1.refFBcfIcc canonK canonK' ν X) (hAs_all.2.2.2.2.2.1 X hX).1.continuousOn
    refine hC.congr fun p hp => ?_
    simp only [Function.uncurry, hp.2, ↓reduceDIte, ProfileC1.refFBcfIcc]
    have hsm_p := (hAs_all.2.2.2.2.2.2.2 p.1 hp.1).2.2.2.2.2.2.1.1.continuousOn.mono
      (Icc_subset_Ici_self : Icc (0 : ℝ) X ⊆ Ici 0)
    simp only [hsm_p, ↓reduceDIte]; exact Dyn.V.profF_eq_pc1 hp.2.1
  have hW_jcont : ∀ X ≥ (0 : ℝ), ContinuousOn (Function.uncurry (profW ν)) (Ici βAs ×ˢ Icc 0 X) := fun X hX => by
    have hC := hbcf_joint X hX (ProfileC1.refWBcfIcc canonK canonK' ν X) (hAs_all.2.2.2.2.2.1 X hX).2.continuousOn
    refine hC.congr fun p hp => ?_
    simp only [Function.uncurry, hp.2, ↓reduceDIte, ProfileC1.refWBcfIcc]
    have hsm_p := (hAs_all.2.2.2.2.2.2.2 p.1 hp.1).2.2.2.2.2.2.1.2.continuousOn.mono
      (Icc_subset_Ici_self : Icc (0 : ℝ) X ⊆ Ici 0)
    simp only [hsm_p, ↓reduceDIte]; exact Dyn.V.profW_eq_pc1 hp.2.1
  have hE_jcont : ∀ X ≥ (0 : ℝ), ContinuousOn (Function.uncurry (profEvalE ν)) (Ici βAs ×ˢ Icc 0 X) := fun X hX =>
    Real.continuous_exp.comp_continuousOn (hW_jcont X hX)
  have hprof_ind_m : ∀ (F : ℝ → ℝ → ℝ),
      (∀ X ≥ (0 : ℝ), ContinuousOn (Function.uncurry F) (Ici βAs ×ˢ Icc 0 X)) →
      Measurable ((Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (fun p : ℝ × ℝ => F (β p.1) p.2)) := by
    intro F hFc
    let fn : ℕ → ℝ × ℝ → ℝ := fun n =>
      (Icc s₀ s₁ ×ˢ Ioc (0 : ℝ) (n + 1 : ℝ)).indicator (fun p : ℝ × ℝ => F (β p.1) p.2)
    have hfn_m : ∀ n : ℕ, Measurable (fn n) := by
      intro n
      have hX : (0 : ℝ) ≤ (n + 1 : ℝ) := by positivity
      have hcont_c : ContinuousOn (fun p : ℝ × ℝ => F (β p.1) p.2) (Icc s₀ s₁ ×ˢ Icc 0 (n + 1 : ℝ)) := by
        have hmap : ContinuousOn (fun p : ℝ × ℝ => (β p.1, p.2)) (Icc s₀ s₁ ×ˢ Icc 0 (n + 1 : ℝ)) :=
          (hβ_cont.comp (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ)).continuousOn
            (fun p (hp : p ∈ Icc s₀ s₁ ×ˢ Icc 0 (n + 1 : ℝ)) => hp.1)).prodMk
            (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ)).continuousOn
        exact (hFc (n + 1 : ℝ) hX).comp hmap fun p hp => ⟨hβ_ge p.1 hp.1, hp.2⟩
      have hsub : Icc s₀ s₁ ×ˢ Ioc (0 : ℝ) (n + 1 : ℝ) ⊆ Icc s₀ s₁ ×ˢ Icc 0 (n + 1 : ℝ) :=
        Set.prod_mono Subset.rfl Ioc_subset_Icc_self
      have hm := (hcont_c.mono hsub).measurable_piecewise (continuousOn_const (c := (0 : ℝ)))
        (measurableSet_Icc.prod measurableSet_Ioc)
      have heq : fn n = (Icc s₀ s₁ ×ˢ Ioc (0 : ℝ) (n + 1 : ℝ)).piecewise
          (fun p : ℝ × ℝ => F (β p.1) p.2) (fun _ => (0 : ℝ)) := by
        funext p; by_cases hp : p ∈ Icc s₀ s₁ ×ˢ Ioc (0 : ℝ) (n + 1 : ℝ) <;>
          simp only [fn, Set.indicator, Set.piecewise, hp, ↓reduceIte]
      rw [heq]; exact hm
    refine measurable_of_tendsto_metrizable hfn_m (tendsto_pi_nhds.mpr fun p => ?_)
    by_cases hp : p ∈ Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)
    · obtain ⟨N, hN⟩ := exists_nat_gt p.2
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
      have hmem : p ∈ Icc s₀ s₁ ×ˢ Ioc (0 : ℝ) (n + 1 : ℝ) :=
        ⟨hp.1, hp.2, by have hN' : (N : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith only [hN, hN']⟩
      simp only [fn, Set.indicator_of_mem hmem, Set.indicator_of_mem hp]
    · refine tendsto_const_nhds.congr fun n => ?_
      have hnot : p ∉ Icc s₀ s₁ ×ˢ Ioc (0 : ℝ) (n + 1 : ℝ) := fun h => hp ⟨h.1, h.2.1⟩
      simp only [fn, Set.indicator_of_notMem hnot, Set.indicator_of_notMem hp]
  exact ⟨hprof_ind_m (profF ν) hF_jcont, hprof_ind_m (profEvalE ν) hE_jcont⟩

/-- General physical-envelope `X²` norm bound from `GaussianReserve.physical_reserve_norm`. -/
private lemma x2Norm_le_of_poly_env {m : ℕ} :
    ∃ Cm : ℝ, 0 < Cm ∧ ∀ {a M : ℝ} {gu gv : ℝ → ℝ},
      1 ≤ a → 0 ≤ M → Measurable gu → Measurable gv →
      (∀ x ≥ (0 : ℝ), |gu x| + |gv x| ≤ M * (1 + x) ^ m) →
      IntegrableOn (fun x => (gu x ^ 2 + gv x ^ 2) * gw a x) (Ioi 0) ∧
      IntegrableOn (fun x => gu x ^ 2 * gw a x) (Ioi 0) ∧
      IntegrableOn (fun x => gv x ^ 2 * gw a x) (Ioi 0) ∧
      x2Norm a gu gv ≤ Cm * M := by
  obtain ⟨Cm, hCm, hPhys⟩ := physical_reserve_norm (m := (m : ℝ)) (Nat.cast_nonneg m)
  refine ⟨Cm + 1, by linarith only [hCm], fun {a M gu gv} ha hM hgu hgv henv => ?_⟩
  have hvec : ∀ x, 0 ≤ x → √(gu x ^ 2 + gv x ^ 2) ≤ M * (1 : ℝ) ^ (0 : ℝ) * (1 + x) ^ (m : ℝ) := by
    intro x hx
    rw [Real.one_rpow, mul_one, Real.rpow_natCast]
    have hsq : √(gu x ^ 2 + gv x ^ 2) ≤ |gu x| + |gv x| := by
      rw [Real.sqrt_le_left (by positivity), ← sq_abs (gu x), ← sq_abs (gv x)]
      nlinarith only [abs_nonneg (gu x), abs_nonneg (gv x)]
    exact hsq.trans (henv x hx)
  obtain ⟨hI_half, hN_half⟩ := hPhys ha one_pos hgu hgv hvec
  rw [Real.one_rpow, mul_one] at hN_half
  have hgw_le : ∀ x : ℝ, gw a x ≤ gw (a / 2) x := fun x => by
    rw [← gwHalf_eq_gw]; exact gw_le_gwHalf (by linarith only [ha]) x
  have hI_sum : IntegrableOn (fun x => (gu x ^ 2 + gv x ^ 2) * gw a x) (Ioi 0) :=
    hI_half.mono' (((hgu.pow_const 2).add (hgv.pow_const 2)).mul (continuous_gw a).measurable).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x _ => by
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (gw_pos a x).le)]
        exact mul_le_mul_of_nonneg_left (hgw_le x) (by positivity)))
  have hI_u : IntegrableOn (fun x => gu x ^ 2 * gw a x) (Ioi 0) :=
    hI_sum.mono' ((hgu.pow_const 2).mul (continuous_gw a).measurable).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x _ => by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a x).le)]
        exact mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg (gv x)]) (gw_pos a x).le))
  have hI_v : IntegrableOn (fun x => gv x ^ 2 * gw a x) (Ioi 0) :=
    hI_sum.mono' ((hgv.pow_const 2).mul (continuous_gw a).measurable).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x _ => by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a x).le)]
        exact mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg (gu x)]) (gw_pos a x).le))
  have hle : x2Norm a gu gv ≤ √(∫ x in Ioi (0 : ℝ), (gu x ^ 2 + gv x ^ 2) * gw (a / 2) x) := by
    unfold x2Norm
    exact Real.sqrt_le_sqrt (setIntegral_mono_on hI_sum hI_half measurableSet_Ioi fun x _ =>
      mul_le_mul_of_nonneg_left (hgw_le x) (by positivity))
  exact ⟨hI_sum, hI_u, hI_v, hle.trans (hN_half.trans (by nlinarith only [hM]))⟩

/-- General-envelope (`Pt^Mexp * (1 + x)^m`) nearby transfer of prepared norm
from `(at', Pt, C.Kin)` to `(as, Ps, C.Kout)` when `|at' - as| ≤ 1`. -/
private lemma prepFnNorm_nearby_gen (C : CutsData) {Mexp K₀ m₀ : ℝ} {m : ℕ}
    (hMexp : 0 ≤ Mexp) (hK₀ : 0 ≤ K₀) (hm₀ : 0 ≤ m₀) :
    ∃ C_t m_t : ℝ, 0 < C_t ∧ 0 ≤ m_t ∧
      ∀ {as at' Ps Pt : ℝ} {gu gv : ℝ → ℝ},
        50000 ≤ as → 50000 ≤ at' → |at' - as| ≤ 1 →
        10 ^ 8 ≤ Ps → 10 ^ 8 ≤ Pt → Ps / Pt ≤ 2 → Pt / Ps ≤ 2 →
        Ps ≤ 4 * √as * Real.exp (as / 2) →
        Measurable gu → Measurable gv →
        prepFnNorm at' Pt C.H C.Jsp C.Kin gu gv ≤ K₀ * (1 + at') ^ m₀ →
        (∀ x ≥ (0 : ℝ), |gu x| + |gv x| ≤ K₀ * (1 + at') ^ m₀ * Pt ^ Mexp * (1 + x) ^ m) →
        IntegrableOn (fun x => (gu x ^ 2 + gv x ^ 2) * gw as x) (Ioi 0) ∧
        prepFnNorm as Ps C.H C.Jsp C.Kout gu gv ≤ C_t * (1 + as) ^ m_t := by
  have hH0 : 0 ≤ C.H := by linarith only [C.hH]
  have hJ0 : 0 ≤ C.Jsp := by linarith only [C.hJsp]
  have hKin0 : 0 < C.Kin := lt_trans (lt_trans (by linarith only [C.hKf]) C.hK0)
    (lt_trans C.hK01 C.hKin_gt_K1)
  have hKout : 4 * (2 : ℝ) * (C.Kin + |innerC0| + 1) ≤ C.Kout := by
    rw [C.hKout_eq]; linarith
  obtain ⟨Cg, mg, hCg_nn, hmg_nn, hG⟩ := gaussian_transfer (R := 2) (α := 1 / 2) (B := Mexp)
    (q₀ := (m : ℝ)) (q := 0) (cP := 4) (K₀ := K₀) (m₀ := m₀)
    (by norm_num) (by norm_num) hMexp (Nat.cast_nonneg m) le_rfl (by norm_num) hK₀ hm₀
  obtain ⟨Cm, hCm_pos, hEnv⟩ := x2Norm_le_of_poly_env (m := m)
  set C_t : ℝ := √(2 * Cg) + K₀ * (2 : ℝ) ^ m₀ * (1 + (2 : ℝ) ^ C.H) + 1
  set m_t : ℝ := max (mg / 2) m₀
  have hCt_pos : 0 < C_t := by positivity
  have hmt_nn : 0 ≤ m_t := le_max_of_le_right hm₀
  refine ⟨C_t, m_t, hCt_pos, hmt_nn, fun {as at' Ps Pt gu gv} has hat hdiff hPs8 hPt8 hrat1 hrat2 hscale hgu hgv hprep henv => ?_⟩
  have hPs_pos : 0 < Ps := by linarith only [hPs8]
  have hPt_pos : 0 < Pt := by linarith only [hPt8]
  have hPs1 : 1 ≤ Ps := by linarith only [hPs8]
  have hPt1 : 1 ≤ Pt := by linarith only [hPt8]
  have has1 : 1 ≤ as := by linarith only [has]
  have hat1 : 1 ≤ at' := by linarith only [hat]
  have hdiff' : |as - at'| ≤ 1 := by rwa [abs_sub_comm]
  set Mt : ℝ := K₀ * (1 + at') ^ m₀
  have hMt_nn : 0 ≤ Mt := mul_nonneg hK₀ (Real.rpow_nonneg (by linarith only [hat1]) _)
  -- Integrability at `at'` from polynomial envelope
  obtain ⟨hIt_sum, hIt_u, hIt_v, _⟩ := hEnv hat1 (mul_nonneg hMt_nn (Real.rpow_nonneg hPt_pos.le _)) hgu hgv henv
  -- Extract the three nonneg terms of `prepFnNorm at' Pt ... gu gv ≤ Mt`
  have h1_nn : 0 ≤ √Pt * √(∫ x in Ioi (0 : ℝ), (gu x ^ 2 + gv x ^ 2) * gw at' x) := by positivity
  have h2_nn : 0 ≤ sSup ((fun x => |gu x| + |gv x|) '' Icc 0 3) :=
    Real.sSup_nonneg fun _ ⟨_, _, hx⟩ => hx ▸ add_nonneg (abs_nonneg _) (abs_nonneg _)
  have h3_nn : 0 ≤ Pt ^ C.H * sSup ((fun x => (1 + x) ^ (-C.Jsp) * |gu x|) '' Ici (1 + (C.Kin * Real.log Pt - innerC0) / Pt)) := by
    apply mul_nonneg (Real.rpow_nonneg hPt_pos.le _)
    exact Real.sSup_nonneg fun _ ⟨_, _, hx⟩ => hx ▸ mul_nonneg (Real.rpow_nonneg (by
      have hc0 : innerC0 ≤ 1 := innerC0_bounds.2
      have hlogPt : 1 ≤ Real.log Pt := (Real.le_log_iff_exp_le hPt_pos).mpr (by linarith only [Real.exp_one_lt_d9, hPt8])
      have hx_mem : 1 + (C.Kin * Real.log Pt - innerC0) / Pt ≤ _ := ‹_›
      have hnum : -1 ≤ C.Kin * Real.log Pt - innerC0 := by nlinarith only [hKin0, hlogPt, hc0]
      have hdiv : -1 / Pt ≤ (C.Kin * Real.log Pt - innerC0) / Pt := div_le_div_of_nonneg_right hnum hPt_pos.le
      have h1P : 1 / Pt ≤ 1 := (div_le_one hPt_pos).mpr hPt1
      linarith only [hx_mem, hdiv, h1P, show (-1 : ℝ) / Pt = -(1 / Pt) by ring]) _) (abs_nonneg _)
  unfold prepFnNorm prepNorm at hprep
  have hx2_t : √Pt * √(∫ x in Ioi (0 : ℝ), (gu x ^ 2 + gv x ^ 2) * gw at' x) ≤ Mt := by
    linarith only [hprep, h2_nn, h3_nn]
  have hsup_t : sSup ((fun x => |gu x| + |gv x|) '' Icc 0 3) ≤ Mt := by
    linarith only [hprep, h1_nn, h3_nn]
  have htail_t : Pt ^ C.H * sSup ((fun x => (1 + x) ^ (-C.Jsp) * |gu x|) '' Ici (1 + (C.Kin * Real.log Pt - innerC0) / Pt)) ≤ Mt := by
    linarith only [hprep, h1_nn, h2_nn]
  -- Component `X_t` squared bounds
  have hsum_sq : ∫ x in Ioi (0 : ℝ), (gu x ^ 2 + gv x ^ 2) * gw at' x ≤ (Mt * Pt ^ (-(1 / 2 : ℝ))) ^ 2 := by
    have hdiv : √(∫ x in Ioi (0 : ℝ), (gu x ^ 2 + gv x ^ 2) * gw at' x) ≤ Mt * Pt ^ (-(1 / 2 : ℝ)) := by
      have h1 : √(∫ x in Ioi (0 : ℝ), (gu x ^ 2 + gv x ^ 2) * gw at' x) ≤ Mt / √Pt :=
        (le_div_iff₀' (Real.sqrt_pos.mpr hPt_pos)).mpr hx2_t
      have heq : Mt / √Pt = Mt * Pt ^ (-(1 / 2 : ℝ)) := by
        rw [div_eq_mul_inv, Real.sqrt_eq_rpow Pt, ← Real.rpow_neg hPt_pos.le]
      linarith only [h1, heq]
    have hnn : 0 ≤ ∫ x in Ioi (0 : ℝ), (gu x ^ 2 + gv x ^ 2) * gw at' x :=
      setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (by positivity) (gw_pos at' x).le
    calc ∫ x in Ioi (0 : ℝ), (gu x ^ 2 + gv x ^ 2) * gw at' x
        = √(∫ x in Ioi (0 : ℝ), (gu x ^ 2 + gv x ^ 2) * gw at' x) ^ 2 := (Real.sq_sqrt hnn).symm
      _ ≤ (Mt * Pt ^ (-(1 / 2 : ℝ))) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hdiv 2
  have hu_sq : ∫ x in Ioi (0 : ℝ), gu x ^ 2 * gw at' x ≤ (Mt * Pt ^ (-(1 / 2 : ℝ))) ^ 2 :=
    (setIntegral_mono_on hIt_u hIt_sum measurableSet_Ioi fun x _ =>
      mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg (gv x)]) (gw_pos at' x).le).trans hsum_sq
  have hv_sq : ∫ x in Ioi (0 : ℝ), gv x ^ 2 * gw at' x ≤ (Mt * Pt ^ (-(1 / 2 : ℝ))) ^ 2 :=
    (setIntegral_mono_on hIt_v hIt_sum measurableSet_Ioi fun x _ =>
      mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg (gu x)]) (gw_pos at' x).le).trans hsum_sq
  -- Apply `gaussian_transfer` to `gu` and `gv`
  have henv_u : ∀ x, 0 ≤ x → |gu x| ≤ Mt * Pt ^ Mexp * (1 + x) ^ (m : ℝ) := fun x hx => by
    rw [Real.rpow_natCast]; exact (le_add_of_nonneg_right (abs_nonneg (gv x))).trans (henv x hx)
  have henv_v : ∀ x, 0 ≤ x → |gv x| ≤ Mt * Pt ^ Mexp * (1 + x) ^ (m : ℝ) := fun x hx => by
    rw [Real.rpow_natCast]; exact (le_add_of_nonneg_left (abs_nonneg (gu x))).trans (henv x hx)
  obtain ⟨hIs_u0, hIs_u_bd⟩ := hG has1 hdiff' hPs1 hPt_pos hrat1 hrat2 hscale hgu hIt_u hu_sq henv_u
  obtain ⟨hIs_v0, hIs_v_bd⟩ := hG has1 hdiff' hPs1 hPt_pos hrat1 hrat2 hscale hgv hIt_v hv_sq henv_v
  have hsimp_r : ∀ f : ℝ → ℝ, (fun x => (1 + x) ^ (2 * (0 : ℝ)) * f x ^ 2 * gw as x) =
      fun x => f x ^ 2 * gw as x := fun f => by funext x; simp
  rw [hsimp_r] at hIs_u0 hIs_u_bd hIs_v0 hIs_v_bd
  have hIs_sum : IntegrableOn (fun x => (gu x ^ 2 + gv x ^ 2) * gw as x) (Ioi 0) :=
    (hIs_u0.add hIs_v0).congr_fun (fun x _ => by simp only [Pi.add_apply]; ring) measurableSet_Ioi
  have hIs_sum_bd : √Ps * √(∫ x in Ioi (0 : ℝ), (gu x ^ 2 + gv x ^ 2) * gw as x) ≤
      √(2 * Cg) * (1 + as) ^ (mg / 2) := by
    have hsum_eq : ∫ x in Ioi (0 : ℝ), (gu x ^ 2 + gv x ^ 2) * gw as x =
        (∫ x in Ioi (0 : ℝ), gu x ^ 2 * gw as x) + ∫ x in Ioi (0 : ℝ), gv x ^ 2 * gw as x := by
      rw [← integral_add hIs_u0 hIs_v0]
      exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
    have hbd_sum : ∫ x in Ioi (0 : ℝ), (gu x ^ 2 + gv x ^ 2) * gw as x ≤
        2 * Cg * (1 + as) ^ mg * Ps ^ (-(1 : ℝ)) := by
      rw [hsum_eq]
      have he : -(2 * (1 / 2 : ℝ)) = -1 := by norm_num
      rw [he] at hIs_u_bd hIs_v_bd
      linarith only [hIs_u_bd, hIs_v_bd]
    have hmul := Real.sqrt_le_sqrt hbd_sum
    have hsqrt_rhs : √(2 * Cg * (1 + as) ^ mg * Ps ^ (-(1 : ℝ))) =
        √(2 * Cg) * (1 + as) ^ (mg / 2) * (√Ps)⁻¹ := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.rpow_neg hPs_pos.le, Real.rpow_one, Real.sqrt_inv,
        Real.sqrt_eq_rpow ((1 + as) ^ mg), ← Real.rpow_mul (by linarith only [has1]),
        show mg * (1 / 2 : ℝ) = mg / 2 by ring]
    rw [hsqrt_rhs] at hmul
    calc √Ps * √(∫ x in Ioi (0 : ℝ), (gu x ^ 2 + gv x ^ 2) * gw as x)
        ≤ √Ps * (√(2 * Cg) * (1 + as) ^ (mg / 2) * (√Ps)⁻¹) :=
          mul_le_mul_of_nonneg_left hmul (Real.sqrt_nonneg _)
      _ = √(2 * Cg) * (1 + as) ^ (mg / 2) := by
          have hsP0 : √Ps ≠ 0 := (Real.sqrt_pos.mpr hPs_pos).ne'
          rw [mul_comm (√Ps), mul_assoc, inv_mul_cancel₀ hsP0, mul_one]
  -- Cut inclusion `cutPoint C.Kin Pt ≤ cutPoint C.Kout Ps` via `LogCutoffs.log_cutoffs`
  have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith only [Real.add_one_le_exp (1 : ℝ)])
  have hlogPs : max 1 (Real.log 2) ≤ Real.log Ps :=
    max_le ((Real.le_log_iff_exp_le hPs_pos).mpr (by linarith only [Real.exp_one_lt_d9, hPs8]))
      (hlog2.trans ((Real.le_log_iff_exp_le hPs_pos).mpr (by linarith only [Real.exp_one_lt_d9, hPs8])))
  have hlogPt : max 1 (Real.log 2) ≤ Real.log Pt :=
    max_le ((Real.le_log_iff_exp_le hPt_pos).mpr (by linarith only [Real.exp_one_lt_d9, hPt8]))
      (hlog2.trans ((Real.le_log_iff_exp_le hPt_pos).mpr (by linarith only [Real.exp_one_lt_d9, hPt8])))
  have hcut_le : cutX innerC0 Pt C.Kin ≤ cutX innerC0 Ps C.Kout :=
    (log_cutoffs (by norm_num) hKin0 hKout hPs_pos hPt_pos hrat1 hrat2 hlogPs hlogPt).1
  have htail_s : Ps ^ C.H * sSup ((fun x => (1 + x) ^ (-C.Jsp) * |gu x|) '' Ici (1 + (C.Kout * Real.log Ps - innerC0) / Ps)) ≤
      (2 : ℝ) ^ C.H * Mt := by
    set S_out := (fun x => (1 + x) ^ (-C.Jsp) * |gu x|) '' Ici (1 + (C.Kout * Real.log Ps - innerC0) / Ps)
    set S_in := (fun x => (1 + x) ^ (-C.Jsp) * |gu x|) '' Ici (1 + (C.Kin * Real.log Pt - innerC0) / Pt)
    by_cases hbdd_out : BddAbove S_out
    · obtain ⟨M_out, hM_out⟩ := hbdd_out
      have hcut_in_nn : 0 ≤ 1 + (C.Kin * Real.log Pt - innerC0) / Pt := by
        have hc0 : innerC0 ≤ 1 := innerC0_bounds.2
        have hlog1 : 1 ≤ Real.log Pt := le_trans (le_max_left _ _) hlogPt
        have hnum : -1 ≤ C.Kin * Real.log Pt - innerC0 := by nlinarith only [hKin0, hlog1, hc0]
        have hdiv : -1 / Pt ≤ (C.Kin * Real.log Pt - innerC0) / Pt := div_le_div_of_nonneg_right hnum hPt_pos.le
        have h1P : 1 / Pt ≤ 1 := (div_le_one hPt_pos).mpr hPt1
        linarith only [hdiv, h1P, show (-1 : ℝ) / Pt = -(1 / Pt) by ring]
      have hcut_out_nn : 0 ≤ 1 + (C.Kout * Real.log Ps - innerC0) / Ps := hcut_in_nn.trans hcut_le
      have hbdd_in : BddAbove S_in := by
        refine ⟨max M_out (Mt * Pt ^ Mexp * (1 + (1 + (C.Kout * Real.log Ps - innerC0) / Ps)) ^ m), ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        rcases le_or_gt (1 + (C.Kout * Real.log Ps - innerC0) / Ps) x with hge | hlt
        · exact (hM_out ⟨x, hge, rfl⟩).trans (le_max_left _ _)
        · have hx0 : 0 ≤ x := hcut_in_nn.trans hx
          have h1x_ge1 : 1 ≤ 1 + x := by linarith only [hx0]
          have hpow_neg : (1 + x) ^ (-C.Jsp) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1x_ge1 (by linarith only [hJ0])
          have h1 : (1 + x) ^ (-C.Jsp) * |gu x| ≤ |gu x| := mul_le_of_le_one_left (abs_nonneg _) hpow_neg
          have h2 : |gu x| ≤ Mt * Pt ^ Mexp * (1 + x) ^ m := by
            have := henv_u x hx0; rwa [Real.rpow_natCast] at this
          have h3 : (1 + x) ^ m ≤ (1 + (1 + (C.Kout * Real.log Ps - innerC0) / Ps)) ^ m :=
            pow_le_pow_left₀ (by linarith only [hx0]) (by linarith only [hlt]) m
          have h4 : Mt * Pt ^ Mexp * (1 + x) ^ m ≤
              Mt * Pt ^ Mexp * (1 + (1 + (C.Kout * Real.log Ps - innerC0) / Ps)) ^ m :=
            mul_le_mul_of_nonneg_left h3 (mul_nonneg hMt_nn (Real.rpow_nonneg hPt_pos.le _))
          exact (h1.trans (h2.trans h4)).trans (le_max_right _ _)
      have hsup_le : sSup S_out ≤ sSup S_in :=
        csSup_le_csSup hbdd_in (nonempty_Ici.image _) (Set.image_mono (Ici_subset_Ici.mpr hcut_le))
      have hPsH : Ps ^ C.H ≤ (2 : ℝ) ^ C.H * Pt ^ C.H := by
        have h1 : Ps ≤ 2 * Pt := (div_le_iff₀ hPt_pos).mp hrat1
        calc Ps ^ C.H ≤ (2 * Pt) ^ C.H := Real.rpow_le_rpow hPs_pos.le h1 hH0
          _ = (2 : ℝ) ^ C.H * Pt ^ C.H := Real.mul_rpow (by norm_num) hPt_pos.le
      have hSin_nn : 0 ≤ sSup S_in :=
        Real.sSup_nonneg fun _ ⟨x, hx, h⟩ => h ▸ mul_nonneg (Real.rpow_nonneg (by linarith only [hcut_in_nn.trans hx]) _) (abs_nonneg _)
      calc Ps ^ C.H * sSup S_out
          ≤ ((2 : ℝ) ^ C.H * Pt ^ C.H) * sSup S_in := mul_le_mul hPsH hsup_le
            (Real.sSup_nonneg fun _ ⟨x, hx, h⟩ => h ▸ mul_nonneg (Real.rpow_nonneg (by linarith only [hcut_out_nn.trans hx]) _) (abs_nonneg _))
            (by positivity)
        _ = (2 : ℝ) ^ C.H * (Pt ^ C.H * sSup S_in) := by ring
        _ ≤ (2 : ℝ) ^ C.H * Mt := mul_le_mul_of_nonneg_left htail_t (by positivity)
    · rw [Real.sSup_of_not_bddAbove hbdd_out, mul_zero]
      exact mul_nonneg (by positivity) hMt_nn
  -- Shift `Mt = K₀ * (1 + at')^m₀ ≤ K₀ * 2^m₀ * (1 + as)^m₀`
  have hMt_shift : Mt ≤ K₀ * (2 : ℝ) ^ m₀ * (1 + as) ^ m₀ :=
    poly_shift_le hK₀ hm₀ (by linarith only [has1]) hdiff'
  have h1as1 : 1 ≤ 1 + as := by linarith only [has1]
  have hpow1 : (1 + as) ^ (mg / 2) ≤ (1 + as) ^ m_t := Real.rpow_le_rpow_of_exponent_le h1as1 (le_max_left _ _)
  have hpow2 : (1 + as) ^ m₀ ≤ (1 + as) ^ m_t := Real.rpow_le_rpow_of_exponent_le h1as1 (le_max_right _ _)
  refine ⟨hIs_sum, ?_⟩
  unfold prepFnNorm prepNorm
  have h1 : √Ps * √(∫ x in Ioi (0 : ℝ), (gu x ^ 2 + gv x ^ 2) * gw as x) ≤ √(2 * Cg) * (1 + as) ^ m_t :=
    hIs_sum_bd.trans (mul_le_mul_of_nonneg_left hpow1 (Real.sqrt_nonneg _))
  have h2 : sSup ((fun x => |gu x| + |gv x|) '' Icc 0 3) ≤ K₀ * (2 : ℝ) ^ m₀ * (1 + as) ^ m_t :=
    hsup_t.trans (hMt_shift.trans (mul_le_mul_of_nonneg_left hpow2 (by positivity)))
  have h3 : Ps ^ C.H * sSup ((fun x => (1 + x) ^ (-C.Jsp) * |gu x|) '' Ici (1 + (C.Kout * Real.log Ps - innerC0) / Ps)) ≤
      (2 : ℝ) ^ C.H * (K₀ * (2 : ℝ) ^ m₀ * (1 + as) ^ m_t) :=
    htail_s.trans (mul_le_mul_of_nonneg_left (hMt_shift.trans (mul_le_mul_of_nonneg_left hpow2 (by positivity))) (by positivity))
  have hpow_nn : 0 ≤ (1 + as) ^ m_t := Real.rpow_nonneg (by linarith only [has1]) _
  dsimp only [C_t]
  nlinarith only [h1, h2, h3, hpow_nn]

/-- Positive homogeneity of `prepFnNorm` for scalar `c > 0`. -/
private lemma prepFnNorm_const_mul {a P H J K c : ℝ} (hc : 0 < c) (gu gv : ℝ → ℝ) :
    prepFnNorm a P H J K (fun x => c * gu x) (fun x => c * gv x) =
      c * prepFnNorm a P H J K gu gv := by
  unfold prepFnNorm prepNorm
  have h1 : √(∫ x in Ioi (0 : ℝ), ((c * gu x) ^ 2 + (c * gv x) ^ 2) * gw a x) =
      c * √(∫ x in Ioi (0 : ℝ), (gu x ^ 2 + gv x ^ 2) * gw a x) := by
    have heq : (fun x => ((c * gu x) ^ 2 + (c * gv x) ^ 2) * gw a x) =
        fun x => c ^ 2 * ((gu x ^ 2 + gv x ^ 2) * gw a x) := by funext x; ring
    rw [heq, integral_const_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  have h2 : sSup ((fun x => |c * gu x| + |c * gv x|) '' Icc 0 3) =
      c * sSup ((fun x => |gu x| + |gv x|) '' Icc 0 3) := by
    have heq : (fun x => |c * gu x| + |c * gv x|) '' Icc (0 : ℝ) 3 =
        c • ((fun x => |gu x| + |gv x|) '' Icc (0 : ℝ) 3) := by
      ext y; simp only [Set.mem_image, Set.mem_smul_set, smul_eq_mul]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨|gu x| + |gv x|, ⟨x, hx, rfl⟩, by rw [abs_mul, abs_mul, abs_of_pos hc]; ring⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, by rw [abs_mul, abs_mul, abs_of_pos hc]; ring⟩
    rw [heq, Real.sSup_smul_of_nonneg hc.le]; rfl
  have h3 : sSup ((fun x => (1 + x) ^ (-J) * |c * gu x|) '' Ici (1 + (K * Real.log P - innerC0) / P)) =
      c * sSup ((fun x => (1 + x) ^ (-J) * |gu x|) '' Ici (1 + (K * Real.log P - innerC0) / P)) := by
    have heq : (fun x => (1 + x) ^ (-J) * |c * gu x|) '' Ici (1 + (K * Real.log P - innerC0) / P) =
        c • ((fun x => (1 + x) ^ (-J) * |gu x|) '' Ici (1 + (K * Real.log P - innerC0) / P)) := by
      ext y; simp only [Set.mem_image, Set.mem_smul_set, smul_eq_mul]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨(1 + x) ^ (-J) * |gu x|, ⟨x, hx, rfl⟩, by rw [abs_mul, abs_of_pos hc]; ring⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, by rw [abs_mul, abs_of_pos hc]; ring⟩
    rw [heq, Real.sSup_smul_of_nonneg hc.le]; rfl
  rw [h1, h2, h3]; ring

/-- `prepFnNorm` vanishes on the zero pair `(0, 0)`. -/
private lemma prepFnNorm_zero (a P H J K : ℝ) :
    prepFnNorm a P H J K (fun _ => 0) (fun _ => 0) = 0 := by
  unfold prepFnNorm prepNorm
  have h1 : (∫ x in Ioi (0 : ℝ), ((0 : ℝ) ^ 2 + (0 : ℝ) ^ 2) * gw a x) = 0 := by simp
  have h2 : sSup ((fun _ : ℝ => |(0 : ℝ)| + |(0 : ℝ)|) '' Icc (0 : ℝ) 3) = 0 := by
    simp only [abs_zero, add_zero]
    exact le_antisymm (csSup_le ((nonempty_Icc.mpr (by norm_num)).image _) (by rintro _ ⟨_, _, rfl⟩; exact le_rfl))
      (Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact le_rfl))
  have h3 : sSup ((fun x : ℝ => (1 + x) ^ (-J) * |(0 : ℝ)|) '' Ici (1 + (K * Real.log P - innerC0) / P)) = 0 := by
    simp only [abs_zero, mul_zero]
    exact le_antisymm (csSup_le (nonempty_Ici.image _) (by rintro _ ⟨_, _, rfl⟩; exact le_rfl))
      (Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact le_rfl))
  rw [h1, Real.sqrt_zero, h2, h3]; ring

/-- Scalar scaling `prepFnNorm a P H J K (c • gu) (c • gv) = |c| * prepFnNorm a P H J K gu gv` for any `c : ℝ`. -/
private lemma prepFnNorm_abs_mul {a P H J K : ℝ} (c : ℝ) (gu gv : ℝ → ℝ) :
    prepFnNorm a P H J K (fun x => c * gu x) (fun x => c * gv x) =
      |c| * prepFnNorm a P H J K gu gv := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [zero_mul, abs_zero, zero_mul]; exact prepFnNorm_zero a P H J K
  · have hpos : 0 < |c| := abs_pos.mpr hc
    have h1 : prepFnNorm a P H J K (fun x => c * gu x) (fun x => c * gv x) =
        prepFnNorm a P H J K (fun x => |c| * gu x) (fun x => |c| * gv x) := by
      unfold prepFnNorm prepNorm
      have ha : (fun x => ((c * gu x) ^ 2 + (c * gv x) ^ 2) * gw a x) =
          fun x => ((|c| * gu x) ^ 2 + (|c| * gv x) ^ 2) * gw a x := by
        funext x; rw [mul_pow, mul_pow, mul_pow, mul_pow, sq_abs]
      have hb : (fun x => |c * gu x| + |c * gv x|) = fun x => |(|c|) * gu x| + |(|c|) * gv x| := by
        funext x; simp only [abs_mul, abs_abs]
      have hd : (fun x => (1 + x) ^ (-J) * |c * gu x|) = fun x => (1 + x) ^ (-J) * |(|c|) * gu x| := by
        funext x; simp only [abs_mul, abs_abs]
      rw [ha, hb, hd]
    rw [h1, prepFnNorm_const_mul hpos]

/-- `MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a)` from `AEStronglyMeasurable` and `IntegrableOn (f^2 * gw a)`. -/
private lemma memLp_ofReal_of_integrableOn_sq {a : ℝ} {f : ℝ → ℝ}
    (hf_m : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hf_int : IntegrableOn (fun x => f x ^ 2 * gw a x) (Ioi 0)) :
    MemLp (fun x : ℝ => (f x : ℂ)) 2 (ouMeasure a) := by
  have hm_ou : AEStronglyMeasurable (fun x : ℝ => (f x : ℂ)) (ouMeasure a) := by
    have hm_c : AEStronglyMeasurable (fun x : ℝ => (f x : ℂ)) (volume.restrict (Ioi 0)) :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable hf_m
    unfold ouMeasure
    exact hm_c.mono_ac (withDensity_absolutelyContinuous _ _)
  rw [memLp_two_iff_integrable_sq_norm hm_ou]
  have h1 : Integrable (fun x : ℝ => ‖(f x : ℂ)‖ ^ 2 * ouW a x) (volume.restrict (Ioi 0)) := by
    refine hf_int.congr_fun (fun x _ => ?_) measurableSet_Ioi
    have houW : ouW a x = gw a x := by unfold ouW gw; congr 1; ring
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, houW]
  have hmeas_ouW : Measurable (fun x : ℝ => ENNReal.ofReal (ouW a x)) := by
    have heq : (fun x : ℝ => ENNReal.ofReal (ouW a x)) = fun x => ENNReal.ofReal (gw a x) :=
      funext fun x => congrArg ENNReal.ofReal (by unfold ouW gw; congr 1; ring)
    rw [heq]; exact (continuous_gw a).measurable.ennreal_ofReal
  unfold ouMeasure
  rw [integrable_withDensity_iff hmeas_ouW (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  refine h1.congr (ae_of_all _ fun x => ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (ouW_pos a x).le]

/-- Linearity of `R10.toLpOU` for `MemLp` real-valued functions. -/
private lemma toLpOU_ofReal_add {a : ℝ} {f g : ℝ → ℝ}
    (hf : MemLp (fun x : ℝ => (f x : ℂ)) 2 (ouMeasure a))
    (hg : MemLp (fun x : ℝ => (g x : ℂ)) 2 (ouMeasure a)) :
    R10.toLpOU a (fun x => ((f x + g x : ℝ) : ℂ)) =
      R10.toLpOU a (fun x => (f x : ℂ)) + R10.toLpOU a (fun x => (g x : ℂ)) := by
  have heq : (fun x : ℝ => ((f x + g x : ℝ) : ℂ)) = (fun x => (f x : ℂ)) + (fun x => (g x : ℂ)) := by
    funext x; simp
  rw [heq]
  unfold R10.toLpOU
  simp only [hf.add hg, hf, hg, ↓reduceDIte, MemLp.toLp_add]

/-- Additivity of `FiveModeData.splitKernel T` in the state argument. -/
private lemma splitKernel_add {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (T : ℝ) (x y : AugSpace a) :
    S.splitKernel T (x + y) = S.splitKernel T x + S.splitKernel T y := by
  unfold FiveModeData.splitKernel
  split_ifs
  · rw [map_add, map_add]
  · simp only [map_add, add_smul, smul_add, Finset.sum_add_distrib, neg_add]
  · rw [add_zero]

/-- Triangle inequality for `FiveModeData.augYNorm` on elements in `R10.pairFormDomain`. -/
private lemma augYNorm_add_le {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (M : ℝ) (x y : AugSpace a)
    (hx : R10.pairFormDomain D.ha x.1) (hy : R10.pairFormDomain D.ha y.1) :
    S.augYNorm M (x + y) ≤ S.augYNorm M x + S.augYNorm M y := by
  unfold FiveModeData.augYNorm R10.y0C2Norm
  have h1 : R10.y0Norm D.ha D.prof (refP ν β) M (x + y).1 ≤
      R10.y0Norm D.ha D.prof (refP ν β) M x.1 + R10.y0Norm D.ha D.prof (refP ν β) M y.1 :=
    R10.y0Norm_add_le S.hP_pos hx hy
  have h2 : ‖(x + y).2‖ ≤ ‖x.2‖ + ‖y.2‖ := norm_add_le _ _
  have h3 : ‖(refP ν β : ℂ) * S.ellCLM (x + y).1‖ ≤
      ‖(refP ν β : ℂ) * S.ellCLM x.1‖ + ‖(refP ν β : ℂ) * S.ellCLM y.1‖ := by
    rw [Prod.fst_add, map_add, mul_add]
    exact norm_add_le _ _
  linarith only [h1, h2, h3]

/-! ### 2. Track A frozen-kernel interface (`Need.allpairv4_kernel`) -/

namespace Need

/-- Literal uncounted Part IV frozen-kernel interface (`allpairv4:theorem`, `fimiv7:identification`,
`filterv4:main`, `mixedsourcev4:*`, paper lines 25078–25265) for prepared (`KprepY`, `KprepX`),
burning (`Kburn`), and ordinary (`Kord`) inputs at a frozen profile `β ≥ βKer`, together with
`pairFormDomain` regularity of `splitKernel` outputs and measurability of the frozen-kernel
output norm integrands. -/
def allpairv4_kernel {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData) : Prop :=
  ∃ (cKer βKer : ℝ) (Nprep Nburn Nord : ℕ → PosPoly),
    0 < cKer ∧ βmin ≤ βKer ∧
    ∀ (β : ℝ) (hβ : βmin ≤ β), βKer ≤ β →
      let as := refA ν β
      let Ps := refP ν β
      let Es := profEvalE ν β
      let Ds := PF.coupled β hβ
      let Ss := PF.five β hβ
      ∃ (KprepY KprepX Kburn Kord : ℝ → ℝ),
        (∀ T, 0 ≤ KprepY T ∧ 0 ≤ KprepX T ∧ 0 ≤ Kburn T ∧ 0 ≤ Kord T) ∧
        -- Prepared operator bounds (`𝒢_s^{H, J, K_out}` → `𝒴_s` and `X_s²`)
        (∀ (T : ℝ) (gu gv : ℝ → ℝ),
          AEStronglyMeasurable gu (volume.restrict (Ioi 0)) →
          AEStronglyMeasurable gv (volume.restrict (Ioi 0)) →
          IntegrableOn (fun x => (gu x ^ 2 + gv x ^ 2) * gw as x) (Ioi 0) →
          let src : H2Space as :=
            (R10.toLpOU as (fun x => (gu x : ℂ)), R10.toLpOU as (fun x => (gv x : ℂ)))
          Ss.augYNorm C.M (Ss.splitKernel T (src, 0)) ≤
            KprepY T * prepFnNorm as Ps C.H C.Jsp C.Kout gu gv ∧
          ‖(Ss.splitKernel T (src, 0)).1‖ ≤
            KprepX T * prepFnNorm as Ps C.H C.Jsp C.Kout gu gv) ∧
        -- Burning operator bound (`C_{r,s} = (-1, L) √E_s` → `𝒴_s` and `X_s²`)
        (∀ (T : ℝ) (r : ℝ → ℝ),
          AEStronglyMeasurable r (volume.restrict (Ioi 0)) →
          IntegrableOn (fun x => ((√(Es x))⁻¹ * r x) ^ 2 * gw as x) (Ioi 0) →
          let src : H2Space as :=
            (R10.toLpOU as (fun x => (-(r x) : ℂ)), R10.toLpOU as (fun x => (ν⁻¹ * r x : ℂ)))
          Ss.augYNorm C.M (Ss.splitKernel T (src, 0)) + ‖(Ss.splitKernel T (src, 0)).1‖ ≤
            Kburn T * xNorm as (fun x => (√(Es x))⁻¹ * r x)) ∧
        -- Ordinary `X²` operator bound (`X_s²` → `𝒴_s` and `X_s²`)
        (∀ (T : ℝ) (gu gv : ℝ → ℝ),
          AEStronglyMeasurable gu (volume.restrict (Ioi 0)) →
          AEStronglyMeasurable gv (volume.restrict (Ioi 0)) →
          IntegrableOn (fun x => (gu x ^ 2 + gv x ^ 2) * gw as x) (Ioi 0) →
          let src : H2Space as :=
            (R10.toLpOU as (fun x => (gu x : ℂ)), R10.toLpOU as (fun x => (gv x : ℂ)))
          Ss.augYNorm C.M (Ss.splitKernel T (src, 0)) + ‖(Ss.splitKernel T (src, 0)).1‖ ≤
            Kord T * x2Norm as gu gv) ∧
        -- Form-domain regularity of split kernel outputs (analytic semigroup + smooth eigenmodes)
        (∀ (T : ℝ) (src : H2Space as), R10.pairFormDomain Ds.ha (Ss.splitKernel T (src, 0)).1) ∧
        -- Weighted time moments
        (∀ q : ℕ,
          Integrable (fun T => |T| ^ q * Real.exp (cKer * as * |T|) * KprepY T) ∧
          (∫ T, |T| ^ q * Real.exp (cKer * as * |T|) * KprepY T) ≤ (Nprep q).eval as / (Ps * as ^ q)) ∧
        (∀ q : ℕ,
          Integrable (fun T => |T| ^ q * Real.exp (cKer * as * |T|) * KprepX T) ∧
          (∫ T, |T| ^ q * Real.exp (cKer * as * |T|) * KprepX T) ≤ (Nprep q).eval as / as ^ q) ∧
        (∀ q : ℕ,
          Integrable (fun T => |T| ^ q * Real.exp (cKer * as * |T|) * Kburn T) ∧
          (∫ T, |T| ^ q * Real.exp (cKer * as * |T|) * Kburn T) ≤ (Nburn q).eval as / as ^ q) ∧
        (∀ q : ℕ,
          Integrable (fun T => |T| ^ q * Real.exp (cKer * as * |T|) * Kord T) ∧
          (∫ T, |T| ^ q * Real.exp (cKer * as * |T|) * Kord T) ≤ (Nord q).eval as * Ps / as ^ q) ∧
        -- Measurability of frozen-kernel norm integrands for jointly measurable `(Gu, Gv)` in `X_s²`
        (∀ (s₀ s₁ s : ℝ) (Gu Gv : ℝ → ℝ → ℝ),
          s₀ < s₁ → s ∈ Icc s₀ s₁ →
          Measurable ((Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry Gu)) →
          Measurable ((Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry Gv)) →
          (∀ t ∈ Icc s₀ s₁, IntegrableOn (fun x => (Gu t x ^ 2 + Gv t x ^ 2) * gw as x) (Ioi 0)) →
          AEStronglyMeasurable (fun t =>
            let src : H2Space as :=
              (R10.toLpOU as (fun x => (Gu t x : ℂ)), R10.toLpOU as (fun x => (Gv t x : ℂ)))
            Ss.augYNorm C.M (Ss.splitKernel (s - t) (src, 0))) (volume.restrict (Icc s₀ s₁)) ∧
          AEStronglyMeasurable (fun t =>
            let src : H2Space as :=
              (R10.toLpOU as (fun x => (Gu t x : ℂ)), R10.toLpOU as (fun x => (Gv t x : ℂ)))
            ‖(Ss.splitKernel (s - t) (src, 0)).1‖) (volume.restrict (Icc s₀ s₁)))

end Need

/-! ### 3. `#21 trajsourcev6:theorem` (general `k ≥ 0` and `k = 2` specialization) -/

/-- **General `k ≥ 0` Theorem `trajsourcev6:theorem` (paper line 25085 + Track EVIIA note).**
Valid for any `2 ≤ ρ` and any slow-path exponent `k ≥ 0` (`Dyn.V.IsSlowPathOnPow`). -/
def trajsourcev6_theorem_gen_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) : Prop :=
  2 ≤ ρ →
  ∀ (k Cv CA Mexp : ℝ) (m : ℕ) (N : PosPoly), 0 ≤ k → 0 < Cv → 0 ≤ CA → 0 ≤ Mexp →
    ∃ (σ βstar : ℝ), 0 < σ ∧ βmin ≤ βstar ∧
      ∀ (q : ℕ) (J' : ℝ), 0 < J' → ∃ (Nq NqJ : PosPoly),
        ∀ (s₀ s₁ : ℝ) (β : ℝ → ℝ) (Afn : ℝ → ℝ),
          (∀ t ∈ Icc s₀ s₁, βstar ≤ β t) →
          Dyn.V.IsSlowPathOnPow ν ρ k Cv CA β Afn s₀ s₁ →
          -- (1) Prepared inputs
          (∀ (Gu Gv : ℝ → ℝ → ℝ),
            Measurable (Function.uncurry Gu) → Measurable (Function.uncurry Gv) →
            (∀ t ∈ Icc s₀ s₁,
              let at' := refA ν (β t)
              let Pt := refP ν (β t)
              prepFnNorm at' Pt C.H C.Jsp C.Kin (Gu t) (Gv t) ≤ N.eval at' * Afn at' ∧
              ∀ x ≥ 0, |Gu t x| + |Gv t x| ≤
                N.eval at' * Afn at' * Pt ^ Mexp * (1 + x) ^ m) →
            ∀ (E : Set ℝ), MeasurableSet E → E ⊆ Icc s₀ s₁ →
            ∀ s ∈ Icc s₀ s₁, ∀ hβs : βmin ≤ β s,
              let as := refA ν (β s)
              let Ps := refP ν (β s)
              let Ss := PF.five (β s) hβs
              let outOf := fun t =>
                let src : H2Space as :=
                  (R10.toLpOU as (fun x => (Gu t x : ℂ)), R10.toLpOU as (fun x => (Gv t x : ℂ)))
                Ss.splitKernel (s - t) (src, 0)
              let intY := fun t => |s - t| ^ q * Real.exp (σ * as * |s - t|) * Ss.augYNorm C.M (outOf t)
              let intX := fun t => |s - t| ^ q * Real.exp (σ * as * |s - t|) * ‖(outOf t).1‖
              IntegrableOn intY E ∧ IntegrableOn intX E ∧
              (∫ t in E, intY t) ≤ Nq.eval as * Afn as / (Ps * as ^ q) ∧
              (∫ t in E, intX t) ≤ Nq.eval as * Afn as / as ^ q ∧
              (∫ t in E ∩ {t | 1 < |refA ν (β t) - as|}, intY t + intX t) ≤
                NqJ.eval as * Afn as / (Ps ^ J' * as ^ q)) ∧
          -- (2) Burning inputs
          (∀ (h : ℝ → ℝ → ℝ),
            Measurable (Function.uncurry h) →
            (∀ t ∈ Icc s₀ s₁,
              let at' := refA ν (β t)
              let Pt := refP ν (β t)
              xNorm at' (h t) ≤ N.eval at' * Afn at' ∧
              ∀ x ≥ 0, |h t x| ≤ N.eval at' * Afn at' * Pt ^ Mexp * (1 + x) ^ m) →
            ∀ (E : Set ℝ), MeasurableSet E → E ⊆ Icc s₀ s₁ →
            ∀ s ∈ Icc s₀ s₁, ∀ hβs : βmin ≤ β s,
              let as := refA ν (β s)
              let Ps := refP ν (β s)
              let Ss := PF.five (β s) hβs
              let outOf := fun t =>
                let Et := profEvalE ν (β t)
                let src : H2Space as :=
                  (R10.toLpOU as (fun x => (-(√(Et x) * h t x) : ℂ)),
                   R10.toLpOU as (fun x => (ν⁻¹ * √(Et x) * h t x : ℂ)))
                Ss.splitKernel (s - t) (src, 0)
              let intYX := fun t =>
                |s - t| ^ q * Real.exp (σ * as * |s - t|) * (Ss.augYNorm C.M (outOf t) + ‖(outOf t).1‖)
              IntegrableOn intYX E ∧
              (∫ t in E, intYX t) ≤ Nq.eval as * Afn as / as ^ q ∧
              (∫ t in E ∩ {t | 1 < |refA ν (β t) - as|}, intYX t) ≤
                NqJ.eval as * Afn as / (Ps ^ J' * as ^ q))

/-- **Repaired `#21 trajsourcev6:theorem` (`k = 2`, adding missing `2 ≤ ρ`).** -/
def trajsourcev6_theorem_statement'' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) : Prop :=
  2 ≤ ρ → trajsourcev6_theorem_statement' PF ρ C

/-- Helper: Measurability of `E ∩ {t | 1 < |refA ν (β t) - as|}` for continuous `β` on `[s₀, s₁]`. -/
private lemma measurableSet_far_inter {ν s₀ s₁ as : ℝ} {β : ℝ → ℝ} {E : Set ℝ}
    (hE : MeasurableSet E) (hEI : E ⊆ Icc s₀ s₁)
    (hβ_cont : ContinuousOn β (Icc s₀ s₁))
    (hβ_deriv : ∀ t ∈ Icc s₀ s₁, HasDerivAt (refA ν) (deriv (refA ν) (β t)) (β t)) :
    MeasurableSet (E ∩ {t | 1 < |refA ν (β t) - as|}) := by
  have hcont_a : ContinuousOn (fun t => |refA ν (β t) - as|) (Icc s₀ s₁) := by
    have h1 : ContinuousOn (fun t => refA ν (β t)) (Icc s₀ s₁) :=
      fun t ht => (hβ_deriv t ht).continuousAt.continuousWithinAt.comp (hβ_cont t ht) (fun _ _ => mem_univ _)
    exact (h1.sub continuousOn_const).abs
  let g : ℝ → ℝ := (Icc s₀ s₁).piecewise (fun t => |refA ν (β t) - as|) (fun _ => 0)
  have hg_m : Measurable g := hcont_a.measurable_piecewise continuousOn_const measurableSet_Icc
  have heq : E ∩ {t | 1 < |refA ν (β t) - as|} = E ∩ g ⁻¹' Ioi 1 := by
    ext t; simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Ioi, g]
    exact ⟨fun ⟨ht, h1⟩ => ⟨ht, by simpa [Set.piecewise, hEI ht] using h1⟩,
      fun ⟨ht, h1⟩ => ⟨ht, by simpa [Set.piecewise, hEI ht] using h1⟩⟩
  rw [heq]; exact hE.inter (hg_m measurableSet_Ioi)

set_option maxHeartbeats 1600000 in
/-- Part (1) of `#21 trajsourcev6:theorem` (prepared inputs, general `k ≥ 0`). -/
private lemma trajsourcev6_prepared_gen_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData)
    (hKer : Need.allpairv4_kernel PF C) (hρ : 2 ≤ ρ)
    {k Cv CA Mexp : ℝ} {m : ℕ} {N : PosPoly}
    (hk : 0 ≤ k) (hCv : 0 < Cv) (hCA : 0 ≤ CA) (hMexp : 0 ≤ Mexp) :
    ∃ (σ βstar : ℝ), 0 < σ ∧ βmin ≤ βstar ∧
      ∀ (q : ℕ) (J' : ℝ), 0 < J' → ∃ (Nq NqJ : PosPoly),
        ∀ (s₀ s₁ : ℝ) (β : ℝ → ℝ) (Afn : ℝ → ℝ),
          (∀ t ∈ Icc s₀ s₁, βstar ≤ β t) →
          Dyn.V.IsSlowPathOnPow ν ρ k Cv CA β Afn s₀ s₁ →
          ∀ (Gu Gv : ℝ → ℝ → ℝ),
            Measurable (Function.uncurry Gu) → Measurable (Function.uncurry Gv) →
            (∀ t ∈ Icc s₀ s₁,
              let at' := refA ν (β t)
              let Pt := refP ν (β t)
              prepFnNorm at' Pt C.H C.Jsp C.Kin (Gu t) (Gv t) ≤ N.eval at' * Afn at' ∧
              ∀ x ≥ 0, |Gu t x| + |Gv t x| ≤
                N.eval at' * Afn at' * Pt ^ Mexp * (1 + x) ^ m) →
            ∀ (E : Set ℝ), MeasurableSet E → E ⊆ Icc s₀ s₁ →
            ∀ s ∈ Icc s₀ s₁, ∀ hβs : βmin ≤ β s,
              let as := refA ν (β s)
              let Ps := refP ν (β s)
              let Ss := PF.five (β s) hβs
              let outOf := fun t =>
                let src : H2Space as :=
                  (R10.toLpOU as (fun x => (Gu t x : ℂ)), R10.toLpOU as (fun x => (Gv t x : ℂ)))
                Ss.splitKernel (s - t) (src, 0)
              let intY := fun t => |s - t| ^ q * Real.exp (σ * as * |s - t|) * Ss.augYNorm C.M (outOf t)
              let intX := fun t => |s - t| ^ q * Real.exp (σ * as * |s - t|) * ‖(outOf t).1‖
              IntegrableOn intY E ∧ IntegrableOn intX E ∧
              (∫ t in E, intY t) ≤ Nq.eval as * Afn as / (Ps * as ^ q) ∧
              (∫ t in E, intX t) ≤ Nq.eval as * Afn as / as ^ q ∧
              (∫ t in E ∩ {t | 1 < |refA ν (β t) - as|}, intY t + intX t) ≤
                NqJ.eval as * Afn as / (Ps ^ J' * as ^ q) := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  have hp1 : 1 < pExp ρ := Dyn.V.one_lt_pExp_of_ge_two hρ
  have hp0 : 0 < pExp ρ := by linarith only [hp1]
  obtain ⟨cKer, βKer, Nprep, _, Nord, hcKer, hβKer_min, hKer_spec⟩ := hKer
  obtain ⟨βS, hβS, hS⟩ := Dyn.V.ref_scale_bounds
  obtain ⟨CN, hCN_pos, hN_le⟩ := posPoly_le_const_oneAddPow N
  obtain ⟨Ct, mt, hCt_pos, hmt_nn, hPrepTr⟩ := prepFnNorm_nearby_gen C hMexp hCN_pos.le (Nat.cast_nonneg N.deg)
  obtain ⟨Cm, hCm_pos, hEnv⟩ := x2Norm_le_of_poly_env (m := m)
  set σ : ℝ := cKer / 4
  have hσ_pos : 0 < σ := by positivity
  set βstar : ℝ := max (max βKer βS) (10 ^ 8)
  have hβstar_min : βmin ≤ βstar := hβKer_min.trans (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨σ, βstar, hσ_pos, hβstar_min, ?_⟩
  intro q J' hJ'
  -- Separated-pair absorption with target `J_far = max (J' + 1) 2`
  set J_far : ℝ := max (J' + 1) 2
  set d_sep : ℝ := (N.deg : ℝ) + Mexp
  set D_sep : ℝ := 2 * CA + Mexp / 2
  obtain ⟨C_J, hCJ_pos, hAbs_J⟩ := Dyn.V.slowPath_far_absorption_const (p := pExp ρ) (k := k) (Cv := Cv)
    (η := cKer / 2) (D := D_sep) (d := d_sep) (J' := J_far)
    hp0 hk hCv (by positivity) (by positivity) (by positivity) (by positivity)
  set C_sep : ℝ := Cm * CN * (4 : ℝ) ^ Mexp
  have hCsep_pos : 0 < C_sep := by positivity
  set C_near : ℝ := Ct * Real.exp CA
  have hCnear_pos : 0 < C_near := by positivity
  set mtN : ℕ := ⌈mt⌉₊
  obtain ⟨NqJ, hNqJ_eval⟩ : ∃ P : PosPoly, ∀ a, P.eval a = C_sep * C_J * (Nord q).eval a :=
    ⟨(Nord q).smulPos (C_sep * C_J) (by positivity), fun a => PosPoly.eval_smulPos _ _ _ _⟩
  obtain ⟨Nq, hNq_eval⟩ : ∃ P : PosPoly, ∀ a, P.eval a =
      C_near * (1 + a) ^ mtN * (Nprep q).eval a + NqJ.eval a :=
    ⟨((PosPoly.oneAddPow C_near hCnear_pos mtN).mul (Nprep q)).add NqJ,
      fun a => by simp only [PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_oneAddPow]⟩
  refine ⟨Nq, NqJ, ?_⟩
  intro s₀ s₁ β Afn hβ_ge hpath Gu Gv hGu_m hGv_m hBds E hE_m hE_sub s hs hβs
  set as := refA ν (β s)
  set Ps := refP ν (β s)
  set Ss := PF.five (β s) hβs
  set outOf := fun t =>
    let src : H2Space as :=
      (R10.toLpOU as (fun x => (Gu t x : ℂ)), R10.toLpOU as (fun x => (Gv t x : ℂ)))
    Ss.splitKernel (s - t) (src, 0)
  set intY := fun t => |s - t| ^ q * Real.exp (σ * as * |s - t|) * Ss.augYNorm C.M (outOf t)
  set intX := fun t => |s - t| ^ q * Real.exp (σ * as * |s - t|) * ‖(outOf t).1‖
  have hβ_all : ∀ t ∈ Icc s₀ s₁, βKer ≤ β t ∧ βS ≤ β t ∧ (10 ^ 8 : ℝ) ≤ β t := fun t ht =>
    ⟨le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (hβ_ge t ht),
     le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (hβ_ge t ht),
     le_trans (le_max_right _ _) (hβ_ge t ht)⟩
  have hsc_s := hS ν hν (β s) (hβ_all s hs).2.1
  have has50 : 50000 ≤ as := hsc_s.1
  have has_pos : 0 < as := by linarith only [has50]
  have hPs8 : 10 ^ 8 ≤ Ps := (hβ_all s hs).2.2.trans hsc_s.2.2.2.2.2.1
  have hPs_pos : 0 < Ps := by linarith only [hPs8]
  have hAs_pos : 0 < Afn as := (hpath.2.2.1 s hs).2.2
  have hscale_s : Ps ≤ 4 * √as * Real.exp (as / 2) := (Pstar_scale (by linarith only [has50])).2
  obtain ⟨KprepY, KprepX, _, Kord, hK_nn, hK_prep, _, hK_ord, _, hM_prepY, hM_prepX, _, hM_ord, hK_meas⟩ :=
    hKer_spec (β s) hβs (hβ_all s hs).1
  -- Global `X_s²` envelope at any `t ∈ [s₀, s₁]`
  have hglob : ∀ t ∈ Icc s₀ s₁,
      IntegrableOn (fun x => (Gu t x ^ 2 + Gv t x ^ 2) * gw as x) (Ioi 0) ∧
      x2Norm as (Gu t) (Gv t) ≤
        C_sep * (1 + max as (refA ν (β t))) ^ d_sep * Real.exp (D_sep * max as (refA ν (β t))) * Afn as := by
    intro t ht
    set at' := refA ν (β t)
    set Pt := refP ν (β t)
    set A := max as at'
    have hsc_t := hS ν hν (β t) (hβ_all t ht).2.1
    have hat50 : 50000 ≤ at' := hsc_t.1
    have hAt_pos : 0 < Afn at' := (hpath.2.2.1 t ht).2.2
    have hPt_pos : 0 < Pt := by linarith only [(hβ_all t ht).2.2, hsc_t.2.2.2.2.2.1]
    have hGu_t : Measurable (Gu t) := hGu_m.comp (measurable_const.prodMk measurable_id)
    have hGv_t : Measurable (Gv t) := hGv_m.comp (measurable_const.prodMk measurable_id)
    obtain ⟨hI_sum, _, _, hx2_le⟩ := hEnv (by linarith only [has50])
      (mul_nonneg (mul_nonneg (N.eval_nonneg (by linarith only [hat50])) hAt_pos.le) (Real.rpow_nonneg hPt_pos.le _))
      hGu_t hGv_t (hBds t ht).2
    refine ⟨hI_sum, hx2_le.trans ?_⟩
    have hNt : N.eval at' ≤ CN * (1 + A) ^ N.deg :=
      (hN_le at' (by linarith only [hat50])).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith only [hat50]) (by linarith only [le_max_right as at']) _) hCN_pos.le)
    have hAt : Afn at' ≤ Afn as * Real.exp (2 * CA * A) := by
      have h1 := Dyn.V.slowPath_Afn_ratio hpath.2.2.2.2.1 hpath.2.2.2.2.2 (by linarith only [has50]) (by linarith only [hat50])
      have hdiff_le : |at' - as| ≤ 2 * A := by
        rw [abs_le]; constructor <;> linarith only [le_max_left as at', le_max_right as at', has50, hat50]
      exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [hCA, hdiff_le])) hAs_pos.le)
    have hPt_le : Pt ≤ 4 * (1 + A) * Real.exp (A / 2) := by
      have h1 := (Pstar_scale (by linarith only [hat50])).2
      have hsq : √at' ≤ 1 + A := by
        have : √at' ≤ at' := by rw [Real.sqrt_le_left (by linarith only [hat50])]; nlinarith only [hat50]
        linarith only [this, le_max_right as at']
      exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hsq (by norm_num))
        (Real.exp_le_exp.mpr (by linarith only [le_max_right as at'])) (Real.exp_pos _).le (by positivity))
    have hPtM : Pt ^ Mexp ≤ (4 : ℝ) ^ Mexp * (1 + A) ^ Mexp * Real.exp (Mexp / 2 * A) := by
      calc Pt ^ Mexp ≤ (4 * (1 + A) * Real.exp (A / 2)) ^ Mexp := Real.rpow_le_rpow hPt_pos.le hPt_le hMexp
        _ = (4 * (1 + A)) ^ Mexp * Real.exp (A / 2) ^ Mexp := Real.mul_rpow (by positivity) (Real.exp_pos _).le
        _ = (4 : ℝ) ^ Mexp * (1 + A) ^ Mexp * Real.exp (Mexp / 2 * A) := by
            rw [Real.mul_rpow (by norm_num) (by linarith only [has50, le_max_left as at']), ← Real.exp_mul]; congr 2; ring
    have hpow_comb : (1 + A) ^ N.deg * (1 + A) ^ Mexp = (1 + A) ^ d_sep := by
      rw [← Real.rpow_natCast (1 + A) N.deg, ← Real.rpow_add (by linarith only [has50, le_max_left as at'])]
    have hexp_comb : Real.exp (2 * CA * A) * Real.exp (Mexp / 2 * A) = Real.exp (D_sep * A) := by
      rw [← Real.exp_add]; congr 1; dsimp only [D_sep]; ring
    calc Cm * (N.eval at' * Afn at' * Pt ^ Mexp)
        ≤ Cm * ((CN * (1 + A) ^ N.deg) * (Afn as * Real.exp (2 * CA * A)) *
            ((4 : ℝ) ^ Mexp * (1 + A) ^ Mexp * Real.exp (Mexp / 2 * A))) := by
          apply mul_le_mul_of_nonneg_left _ hCm_pos.le
          exact mul_le_mul (mul_le_mul hNt hAt hAt_pos.le (by positivity)) hPtM (Real.rpow_nonneg hPt_pos.le _) (by positivity)
      _ = C_sep * ((1 + A) ^ N.deg * (1 + A) ^ Mexp) * (Real.exp (2 * CA * A) * Real.exp (Mexp / 2 * A)) * Afn as := by
          dsimp only [C_sep]; ring
      _ = C_sep * (1 + A) ^ d_sep * Real.exp (D_sep * A) * Afn as := by rw [hpow_comb, hexp_comb]
  -- Measurability of `intY` and `intX` on `Icc s₀ s₁`
  have hSset : MeasurableSet (Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)) := measurableSet_Icc.prod measurableSet_Ioi
  obtain ⟨hMY_k, hMX_k⟩ := hK_meas s₀ s₁ s Gu Gv hpath.1 hs (hGu_m.indicator hSset) (hGv_m.indicator hSset)
    (fun t ht => (hglob t ht).1)
  have hwt_m : AEStronglyMeasurable (fun t : ℝ => |s - t| ^ q * Real.exp (σ * as * |s - t|)) (volume.restrict (Icc s₀ s₁)) :=
    (by fun_prop : Continuous fun t : ℝ => |s - t| ^ q * Real.exp (σ * as * |s - t|)).aestronglyMeasurable
  have hintY_m : AEStronglyMeasurable intY (volume.restrict (Icc s₀ s₁)) := hwt_m.mul hMY_k
  have hintX_m : AEStronglyMeasurable intX (volume.restrict (Icc s₀ s₁)) := hwt_m.mul hMX_k
  -- Pointwise dominants on nearby and separated sets
  set domNearY : ℝ → ℝ := fun t => C_near * (1 + as) ^ mtN * Afn as * (|s - t| ^ q * Real.exp (cKer * as * |s - t|) * KprepY (s - t))
  set domNearX : ℝ → ℝ := fun t => C_near * (1 + as) ^ mtN * Afn as * (|s - t| ^ q * Real.exp (cKer * as * |s - t|) * KprepX (s - t))
  set domFar : ℝ → ℝ := fun t => C_sep * C_J * Afn as * Ps ^ (-J_far) * (|s - t| ^ q * Real.exp (cKer * as * |s - t|) * Kord (s - t))
  have hnear_pt : ∀ t ∈ Icc s₀ s₁, |refA ν (β t) - as| ≤ 1 →
      intY t ≤ domNearY t ∧ intX t ≤ domNearX t := by
    intro t ht hnear
    set at' := refA ν (β t)
    set Pt := refP ν (β t)
    have hsc_t := hS ν hν (β t) (hβ_all t ht).2.1
    have hat50 : 50000 ≤ at' := hsc_t.1
    have hPt8 : 10 ^ 8 ≤ Pt := (hβ_all t ht).2.2.trans hsc_t.2.2.2.2.2.1
    have hAt_pos : 0 < Afn at' := (hpath.2.2.1 t ht).2.2
    have hrat1 : Ps / Pt ≤ 2 := Pstar_div_le_two (by linarith only [has50]) (by linarith only [hat50]) (by rwa [abs_sub_comm])
    have hrat2 : Pt / Ps ≤ 2 := Pstar_div_le_two (by linarith only [hat50]) (by linarith only [has50]) hnear
    have hGu_t : Measurable (Gu t) := hGu_m.comp (measurable_const.prodMk measurable_id)
    have hGv_t : Measurable (Gv t) := hGv_m.comp (measurable_const.prodMk measurable_id)
    -- Scale `(Gu t, Gv t)` by `(Afn at')⁻¹` to apply `prepFnNorm_nearby_gen`
    have hprep_sc : prepFnNorm at' Pt C.H C.Jsp C.Kin (fun x => (Afn at')⁻¹ * Gu t x) (fun x => (Afn at')⁻¹ * Gv t x) ≤
        CN * (1 + at') ^ (N.deg : ℝ) := by
      rw [prepFnNorm_const_mul (inv_pos.mpr hAt_pos), Real.rpow_natCast]
      have h1 : (Afn at')⁻¹ * prepFnNorm at' Pt C.H C.Jsp C.Kin (Gu t) (Gv t) ≤ N.eval at' := by
        have h2 := mul_le_mul_of_nonneg_left (hBds t ht).1 (inv_pos.mpr hAt_pos).le
        have heq : (Afn at')⁻¹ * (N.eval at' * Afn at') = N.eval at' := by
          rw [mul_comm (Afn at')⁻¹, mul_assoc, mul_inv_cancel₀ hAt_pos.ne', mul_one]
        linarith only [h2, heq]
      exact h1.trans (hN_le at' (by linarith only [hat50]))
    have henv_sc : ∀ x ≥ (0 : ℝ), |(Afn at')⁻¹ * Gu t x| + |(Afn at')⁻¹ * Gv t x| ≤
        CN * (1 + at') ^ (N.deg : ℝ) * Pt ^ Mexp * (1 + x) ^ m := by
      intro x hx
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hAt_pos), ← mul_add, Real.rpow_natCast]
      have h1 : (Afn at')⁻¹ * (|Gu t x| + |Gv t x|) ≤ N.eval at' * Pt ^ Mexp * (1 + x) ^ m := by
        have := mul_le_mul_of_nonneg_left ((hBds t ht).2 x hx) (inv_pos.mpr hAt_pos).le
        have heq : (Afn at')⁻¹ * (N.eval at' * Afn at' * Pt ^ Mexp * (1 + x) ^ m) =
            N.eval at' * Pt ^ Mexp * (1 + x) ^ m := by
          rw [show N.eval at' * Afn at' * Pt ^ Mexp * (1 + x) ^ m =
            Afn at' * (N.eval at' * Pt ^ Mexp * (1 + x) ^ m) by ring,
            ← mul_assoc, inv_mul_cancel₀ hAt_pos.ne', one_mul]
        linarith only [this, heq]
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hN_le at' (by linarith only [hat50]))
        (Real.rpow_nonneg (by linarith only [hPt8]) _)) (pow_nonneg (by linarith only [hx]) _))
    obtain ⟨_, htr⟩ := hPrepTr has50 hat50 hnear hPs8 hPt8 hrat1 hrat2 hscale_s
      (hGu_t.const_mul _) (hGv_t.const_mul _) hprep_sc henv_sc
    have hprep_s : prepFnNorm as Ps C.H C.Jsp C.Kout (Gu t) (Gv t) ≤ C_near * (1 + as) ^ mtN * Afn as := by
      rw [prepFnNorm_const_mul (inv_pos.mpr hAt_pos)] at htr
      have h1 : prepFnNorm as Ps C.H C.Jsp C.Kout (Gu t) (Gv t) ≤ Ct * (1 + as) ^ mt * Afn at' := by
        have := mul_le_mul_of_nonneg_left htr hAt_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hAt_pos.ne', one_mul, mul_comm (Afn at')] at this
      have hAt_le : Afn at' ≤ Afn as * Real.exp CA :=
        (Dyn.V.slowPath_Afn_ratio hpath.2.2.2.2.1 hpath.2.2.2.2.2 (by linarith only [has50]) (by linarith only [hat50])).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [hCA, hnear])) hAs_pos.le)
      have hpow_le : (1 + as) ^ mt ≤ (1 + as) ^ mtN := by
        rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by linarith only [has50]) (Nat.le_ceil mt)
      calc prepFnNorm as Ps C.H C.Jsp C.Kout (Gu t) (Gv t)
          ≤ Ct * (1 + as) ^ mt * (Afn as * Real.exp CA) := h1.trans (mul_le_mul_of_nonneg_left hAt_le (by positivity))
        _ ≤ Ct * (1 + as) ^ mtN * (Afn as * Real.exp CA) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hCt_pos.le) (by positivity)
        _ = C_near * (1 + as) ^ mtN * Afn as := by dsimp only [C_near]; ring
    obtain ⟨hKY, hKX⟩ := hK_prep (s - t) (Gu t) (Gv t) hGu_t.aestronglyMeasurable hGv_t.aestronglyMeasurable (hglob t ht).1
    have hexp_le : Real.exp (σ * as * |s - t|) ≤ Real.exp (cKer * as * |s - t|) := by
      apply Real.exp_le_exp.mpr
      have hnn : 0 ≤ cKer * as * |s - t| := mul_nonneg (mul_nonneg hcKer.le has_pos.le) (abs_nonneg _)
      dsimp only [σ]; linarith only [hnn]
    constructor
    · dsimp only [intY, domNearY]
      calc |s - t| ^ q * Real.exp (σ * as * |s - t|) * Ss.augYNorm C.M (outOf t)
          ≤ |s - t| ^ q * Real.exp (cKer * as * |s - t|) * (KprepY (s - t) * (C_near * (1 + as) ^ mtN * Afn as)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (pow_nonneg (abs_nonneg _) q))
              (hKY.trans (mul_le_mul_of_nonneg_left hprep_s (hK_nn (s - t)).1))
              (R10.y0C2Norm_nonneg _ _ _ _ _) (by positivity)
        _ = C_near * (1 + as) ^ mtN * Afn as * (|s - t| ^ q * Real.exp (cKer * as * |s - t|) * KprepY (s - t)) := by ring
    · dsimp only [intX, domNearX]
      calc |s - t| ^ q * Real.exp (σ * as * |s - t|) * ‖(outOf t).1‖
          ≤ |s - t| ^ q * Real.exp (cKer * as * |s - t|) * (KprepX (s - t) * (C_near * (1 + as) ^ mtN * Afn as)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (pow_nonneg (abs_nonneg _) q))
              (hKX.trans (mul_le_mul_of_nonneg_left hprep_s (hK_nn (s - t)).2.1))
              (norm_nonneg _) (by positivity)
        _ = C_near * (1 + as) ^ mtN * Afn as * (|s - t| ^ q * Real.exp (cKer * as * |s - t|) * KprepX (s - t)) := by ring
  have hfar_pt : ∀ t ∈ Icc s₀ s₁, 1 < |refA ν (β t) - as| → intY t + intX t ≤ domFar t := by
    intro t ht hsep
    have hGu_t : Measurable (Gu t) := hGu_m.comp (measurable_const.prodMk measurable_id)
    have hGv_t : Measurable (Gv t) := hGv_m.comp (measurable_const.prodMk measurable_id)
    have hgl := hglob t ht
    have hord := hK_ord (s - t) (Gu t) (Gv t) hGu_t.aestronglyMeasurable hGv_t.aestronglyMeasurable hgl.1
    have hat50 : 50000 ≤ refA ν (β t) := (hS ν hν (β t) (hβ_all t ht).2.1).1
    have habs := hAbs_J hρ rfl hpath hs ht (by linarith only [has50]) (by linarith only [hat50]) hsep
    have hexp_split : Real.exp (σ * as * |s - t|) ≤
        Real.exp (cKer * as * |s - t|) * Real.exp (-(cKer / 2 * as * |s - t|)) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have hnn : 0 ≤ cKer * as * |s - t| := mul_nonneg (mul_nonneg hcKer.le has_pos.le) (abs_nonneg _)
      dsimp only [σ]; linarith only [hnn]
    dsimp only [intY, intX, domFar]
    have hcomb : |s - t| ^ q * Real.exp (σ * as * |s - t|) * Ss.augYNorm C.M (outOf t) +
        |s - t| ^ q * Real.exp (σ * as * |s - t|) * ‖(outOf t).1‖ =
        |s - t| ^ q * Real.exp (σ * as * |s - t|) * (Ss.augYNorm C.M (outOf t) + ‖(outOf t).1‖) := by ring
    rw [hcomb]
    calc |s - t| ^ q * Real.exp (σ * as * |s - t|) * (Ss.augYNorm C.M (outOf t) + ‖(outOf t).1‖)
        ≤ |s - t| ^ q * (Real.exp (cKer * as * |s - t|) * Real.exp (-(cKer / 2 * as * |s - t|))) *
            (Kord (s - t) * (C_sep * (1 + max as (refA ν (β t))) ^ d_sep * Real.exp (D_sep * max as (refA ν (β t))) * Afn as)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp_split (pow_nonneg (abs_nonneg _) q))
            (hord.trans (mul_le_mul_of_nonneg_left hgl.2 (hK_nn (s - t)).2.2.2))
            (add_nonneg (R10.y0C2Norm_nonneg _ _ _ _ _) (norm_nonneg _)) (by positivity)
      _ = C_sep * Afn as * (Real.exp (-(cKer / 2 * as * |s - t|)) * (1 + max as (refA ν (β t))) ^ d_sep *
            Real.exp (D_sep * max as (refA ν (β t)))) *
            (|s - t| ^ q * Real.exp (cKer * as * |s - t|) * Kord (s - t)) := by ring
      _ ≤ C_sep * Afn as * (C_J * Ps ^ (-J_far)) *
            (|s - t| ^ q * Real.exp (cKer * as * |s - t|) * Kord (s - t)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habs (by positivity))
            (mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) q) (Real.exp_pos _).le) (hK_nn (s - t)).2.2.2)
      _ = C_sep * C_J * Afn as * Ps ^ (-J_far) * (|s - t| ^ q * Real.exp (cKer * as * |s - t|) * Kord (s - t)) := by ring
  -- Integrability and integral bounds of `domNearY`, `domNearX`, `domFar`
  have hdomNY_int : Integrable domNearY := ((hM_prepY q).1.comp_sub_left s).const_mul _
  have hdomNX_int : Integrable domNearX := ((hM_prepX q).1.comp_sub_left s).const_mul _
  have hdomF_int : Integrable domFar := ((hM_ord q).1.comp_sub_left s).const_mul _
  have hdomNY_nn : ∀ t, 0 ≤ domNearY t := fun t => mul_nonneg (by positivity)
    (mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) q) (Real.exp_pos _).le) (hK_nn (s - t)).1)
  have hdomNX_nn : ∀ t, 0 ≤ domNearX t := fun t => mul_nonneg (by positivity)
    (mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) q) (Real.exp_pos _).le) (hK_nn (s - t)).2.1)
  have hdomF_nn : ∀ t, 0 ≤ domFar t := fun t => mul_nonneg (by positivity)
    (mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) q) (Real.exp_pos _).le) (hK_nn (s - t)).2.2.2)
  have hintY_nn : ∀ t, 0 ≤ intY t := fun t => mul_nonneg (by positivity) (R10.y0C2Norm_nonneg _ _ _ _ _)
  have hintX_nn : ∀ t, 0 ≤ intX t := fun t => mul_nonneg (by positivity) (norm_nonneg _)
  have hintY_dom : ∀ t ∈ Icc s₀ s₁, intY t ≤ domNearY t + domFar t := fun t ht => by
    rcases le_or_gt |refA ν (β t) - as| 1 with h | h
    · linarith only [(hnear_pt t ht h).1, hdomF_nn t]
    · linarith only [hfar_pt t ht h, hintX_nn t, hdomNY_nn t]
  have hintX_dom : ∀ t ∈ Icc s₀ s₁, intX t ≤ domNearX t + domFar t := fun t ht => by
    rcases le_or_gt |refA ν (β t) - as| 1 with h | h
    · linarith only [(hnear_pt t ht h).2, hdomF_nn t]
    · linarith only [hfar_pt t ht h, hintY_nn t, hdomNX_nn t]
  have hintY_Icc : IntegrableOn intY (Icc s₀ s₁) :=
    (hdomNY_int.add hdomF_int).integrableOn.mono' hintY_m
      ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun t ht => by
        rw [Real.norm_of_nonneg (hintY_nn t)]; exact hintY_dom t ht))
  have hintX_Icc : IntegrableOn intX (Icc s₀ s₁) :=
    (hdomNX_int.add hdomF_int).integrableOn.mono' hintX_m
      ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun t ht => by
        rw [Real.norm_of_nonneg (hintX_nn t)]; exact hintX_dom t ht))
  have hI_NY : ∫ t, domNearY t ≤ C_near * (1 + as) ^ mtN * (Nprep q).eval as * Afn as / (Ps * as ^ q) := by
    dsimp only [domNearY]
    rw [integral_const_mul, MeasureTheory.integral_sub_left_eq_self
      (fun T => |T| ^ q * Real.exp (cKer * as * |T|) * KprepY T) volume s]
    have h1 := mul_le_mul_of_nonneg_left (hM_prepY q).2 (by positivity : 0 ≤ C_near * (1 + as) ^ mtN * Afn as)
    linarith only [h1, show C_near * (1 + as) ^ mtN * Afn as * ((Nprep q).eval as / (Ps * as ^ q)) =
      C_near * (1 + as) ^ mtN * (Nprep q).eval as * Afn as / (Ps * as ^ q) by ring]
  have hI_NX : ∫ t, domNearX t ≤ C_near * (1 + as) ^ mtN * (Nprep q).eval as * Afn as / as ^ q := by
    dsimp only [domNearX]
    rw [integral_const_mul, MeasureTheory.integral_sub_left_eq_self
      (fun T => |T| ^ q * Real.exp (cKer * as * |T|) * KprepX T) volume s]
    have h1 := mul_le_mul_of_nonneg_left (hM_prepX q).2 (by positivity : 0 ≤ C_near * (1 + as) ^ mtN * Afn as)
    linarith only [h1, show C_near * (1 + as) ^ mtN * Afn as * ((Nprep q).eval as / as ^ q) =
      C_near * (1 + as) ^ mtN * (Nprep q).eval as * Afn as / as ^ q by ring]
  have hI_F : ∫ t, domFar t ≤ NqJ.eval as * Afn as / (Ps ^ (J_far - 1) * as ^ q) := by
    dsimp only [domFar]
    rw [integral_const_mul, MeasureTheory.integral_sub_left_eq_self
      (fun T => |T| ^ q * Real.exp (cKer * as * |T|) * Kord T) volume s]
    have h1 := mul_le_mul_of_nonneg_left (hM_ord q).2 (by positivity : 0 ≤ C_sep * C_J * Afn as * Ps ^ (-J_far))
    have hPsub : Ps ^ (-J_far) * Ps = (Ps ^ (J_far - 1))⁻¹ := by
      rw [← Real.rpow_neg hPs_pos.le, show -(J_far - 1) = -J_far + 1 by ring, Real.rpow_add_one hPs_pos.ne']
    have hrew : C_sep * C_J * Afn as * Ps ^ (-J_far) * ((Nord q).eval as * Ps / as ^ q) =
        NqJ.eval as * Afn as / (Ps ^ (J_far - 1) * as ^ q) := by
      rw [hNqJ_eval]
      calc C_sep * C_J * Afn as * Ps ^ (-J_far) * ((Nord q).eval as * Ps / as ^ q)
          = C_sep * C_J * (Nord q).eval as * Afn as * (Ps ^ (-J_far) * Ps) / as ^ q := by ring
        _ = C_sep * C_J * (Nord q).eval as * Afn as * (Ps ^ (J_far - 1))⁻¹ / as ^ q := by rw [hPsub]
        _ = C_sep * C_J * (Nord q).eval as * Afn as / (Ps ^ (J_far - 1) * as ^ q) := by
            rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc]
    linarith only [h1, hrew]
  refine ⟨hintY_Icc.mono_set hE_sub, hintX_Icc.mono_set hE_sub, ?_, ?_, ?_⟩
  · -- Total `intY` on `E`
    have h1 : ∫ t in E, intY t ≤ ∫ t in E, (domNearY t + domFar t) :=
      setIntegral_mono_on (hintY_Icc.mono_set hE_sub) (hdomNY_int.add hdomF_int).integrableOn hE_m
        (fun t ht => hintY_dom t (hE_sub ht))
    have h2 : ∫ t in E, (domNearY t + domFar t) ≤ ∫ t, (domNearY t + domFar t) :=
      setIntegral_le_integral (hdomNY_int.add hdomF_int) (ae_of_all _ fun t => add_nonneg (hdomNY_nn t) (hdomF_nn t))
    rw [integral_add hdomNY_int hdomF_int] at h2
    have hP_ge1 : Ps ≤ Ps ^ (J_far - 1) := by
      calc Ps = Ps ^ (1 : ℝ) := (Real.rpow_one Ps).symm
        _ ≤ Ps ^ (J_far - 1) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hPs8])
            (by dsimp only [J_far]; linarith only [le_max_right (J' + 1) (2 : ℝ)])
    have hF_div : NqJ.eval as * Afn as / (Ps ^ (J_far - 1) * as ^ q) ≤ NqJ.eval as * Afn as / (Ps * as ^ q) :=
      div_le_div_of_nonneg_left (mul_nonneg (NqJ.eval_nonneg has_pos.le) hAs_pos.le) (by positivity)
        (mul_le_mul_of_nonneg_right hP_ge1 (pow_nonneg has_pos.le q))
    have hsum : C_near * (1 + as) ^ mtN * (Nprep q).eval as * Afn as / (Ps * as ^ q) +
        NqJ.eval as * Afn as / (Ps * as ^ q) = Nq.eval as * Afn as / (Ps * as ^ q) := by
      rw [hNq_eval]; ring
    linarith only [h1, h2, hI_NY, hI_F, hF_div, hsum]
  · -- Total `intX` on `E`
    have h1 : ∫ t in E, intX t ≤ ∫ t in E, (domNearX t + domFar t) :=
      setIntegral_mono_on (hintX_Icc.mono_set hE_sub) (hdomNX_int.add hdomF_int).integrableOn hE_m
        (fun t ht => hintX_dom t (hE_sub ht))
    have h2 : ∫ t in E, (domNearX t + domFar t) ≤ ∫ t, (domNearX t + domFar t) :=
      setIntegral_le_integral (hdomNX_int.add hdomF_int) (ae_of_all _ fun t => add_nonneg (hdomNX_nn t) (hdomF_nn t))
    rw [integral_add hdomNX_int hdomF_int] at h2
    have hP_ge1 : 1 ≤ Ps ^ (J_far - 1) :=
      Real.one_le_rpow (by linarith only [hPs8]) (by dsimp only [J_far]; linarith only [le_max_right (J' + 1) (2 : ℝ)])
    have hF_div : NqJ.eval as * Afn as / (Ps ^ (J_far - 1) * as ^ q) ≤ NqJ.eval as * Afn as / as ^ q :=
      div_le_div_of_nonneg_left (mul_nonneg (NqJ.eval_nonneg has_pos.le) hAs_pos.le) (by positivity)
        (le_mul_of_one_le_left (pow_nonneg has_pos.le q) hP_ge1)
    have hsum : C_near * (1 + as) ^ mtN * (Nprep q).eval as * Afn as / as ^ q +
        NqJ.eval as * Afn as / as ^ q = Nq.eval as * Afn as / as ^ q := by
      rw [hNq_eval]; ring
    linarith only [h1, h2, hI_NX, hI_F, hF_div, hsum]
  · -- Separated integral `E ∩ {t | 1 < |refA ν (β t) - as|}`
    have hfar_m := measurableSet_far_inter (as := as) hE_m hE_sub hpath.2.1
      (fun t ht => (hS ν hν (β t) (hβ_all t ht).2.1).2.2.2.2.2.2.2.2.1)
    have h1 := setIntegral_mono_on ((hintY_Icc.add hintX_Icc).mono_set (inter_subset_left.trans hE_sub))
      hdomF_int.integrableOn hfar_m (fun t ht => hfar_pt t (hE_sub ht.1) ht.2)
    have h2 : ∫ t in E ∩ {t | 1 < |refA ν (β t) - as|}, domFar t ≤ ∫ t, domFar t :=
      setIntegral_le_integral hdomF_int (ae_of_all _ hdomF_nn)
    have hPJ : Ps ^ J' ≤ Ps ^ (J_far - 1) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hPs8]) (by dsimp only [J_far]; linarith only [le_max_left (J' + 1) (2 : ℝ)])
    have hdiv : NqJ.eval as * Afn as / (Ps ^ (J_far - 1) * as ^ q) ≤ NqJ.eval as * Afn as / (Ps ^ J' * as ^ q) :=
      div_le_div_of_nonneg_left (mul_nonneg (NqJ.eval_nonneg has_pos.le) hAs_pos.le) (by positivity)
        (mul_le_mul_of_nonneg_right hPJ (pow_nonneg has_pos.le q))
    exact (h1.trans h2).trans (hI_F.trans hdiv)

set_option maxHeartbeats 1600000 in
/-- Part (2) of `#21 trajsourcev6:theorem` (burning inputs, general `k ≥ 0`). -/
private lemma trajsourcev6_burning_gen_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData)
    (hKer : Need.allpairv4_kernel PF C) (hρ : 2 ≤ ρ)
    {k Cv CA Mexp : ℝ} {m : ℕ} {N : PosPoly}
    (hk : 0 ≤ k) (hCv : 0 < Cv) (hCA : 0 ≤ CA) (hMexp : 0 ≤ Mexp) :
    ∃ (σ βstar : ℝ), 0 < σ ∧ βmin ≤ βstar ∧
      ∀ (q : ℕ) (J' : ℝ), 0 < J' → ∃ (Nq NqJ : PosPoly),
        ∀ (s₀ s₁ : ℝ) (β : ℝ → ℝ) (Afn : ℝ → ℝ),
          (∀ t ∈ Icc s₀ s₁, βstar ≤ β t) →
          Dyn.V.IsSlowPathOnPow ν ρ k Cv CA β Afn s₀ s₁ →
          ∀ (h : ℝ → ℝ → ℝ),
            Measurable (Function.uncurry h) →
            (∀ t ∈ Icc s₀ s₁,
              let at' := refA ν (β t)
              let Pt := refP ν (β t)
              xNorm at' (h t) ≤ N.eval at' * Afn at' ∧
              ∀ x ≥ 0, |h t x| ≤ N.eval at' * Afn at' * Pt ^ Mexp * (1 + x) ^ m) →
            ∀ (E : Set ℝ), MeasurableSet E → E ⊆ Icc s₀ s₁ →
            ∀ s ∈ Icc s₀ s₁, ∀ hβs : βmin ≤ β s,
              let as := refA ν (β s)
              let Ps := refP ν (β s)
              let Ss := PF.five (β s) hβs
              let outOf := fun t =>
                let Et := profEvalE ν (β t)
                let src : H2Space as :=
                  (R10.toLpOU as (fun x => (-(√(Et x) * h t x) : ℂ)),
                   R10.toLpOU as (fun x => (ν⁻¹ * √(Et x) * h t x : ℂ)))
                Ss.splitKernel (s - t) (src, 0)
              let intYX := fun t =>
                |s - t| ^ q * Real.exp (σ * as * |s - t|) * (Ss.augYNorm C.M (outOf t) + ‖(outOf t).1‖)
              IntegrableOn intYX E ∧
              (∫ t in E, intYX t) ≤ Nq.eval as * Afn as / as ^ q ∧
              (∫ t in E ∩ {t | 1 < |refA ν (β t) - as|}, intYX t) ≤
                NqJ.eval as * Afn as / (Ps ^ J' * as ^ q) := by
  have hν1 : 1 / 2 ≤ ν := PF.hν1
  have hν2 : ν < 1 := PF.hν2
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith only [hν1]
  have hp1 : 1 < pExp ρ := Dyn.V.one_lt_pExp_of_ge_two hρ
  have hp0 : 0 < pExp ρ := by linarith only [hp1]
  have hpm1 : 0 < pExp ρ - 1 := by linarith only [hp1]
  obtain ⟨cKer, βKer, _, Nburn, Nord, hcKer, hβKer_min, hKer_spec⟩ := hKer
  obtain ⟨βS, hβS, hS⟩ := Dyn.V.ref_scale_bounds
  obtain ⟨βEr, hβEr, hEratio⟩ := sqrt_E_ratio_near
  obtain ⟨βEg, hβEg, hEglob⟩ := profEvalE_global_le
  obtain ⟨βAs, hProf_m⟩ := profF_and_E_joint_ind_meas hν
  obtain ⟨βsm, hβsm, hsm⟩ := Dyn.V.prof_physODE_and_smooth
  obtain ⟨CN, hCN_pos, hN_le⟩ := posPoly_le_const_oneAddPow N
  obtain ⟨Cg, mg, hCg_nn, hmg_nn, hGtr⟩ := gaussian_transfer (R := 2) (α := 0) (B := Mexp)
    (q₀ := (m : ℝ)) (q := 0) (cP := 4) (K₀ := CN) (m₀ := (N.deg : ℝ))
    (by norm_num) le_rfl hMexp (Nat.cast_nonneg m) le_rfl (by norm_num) hCN_pos.le (Nat.cast_nonneg N.deg)
  obtain ⟨Cm, hCm_pos, hEnv⟩ := x2Norm_le_of_poly_env (m := m)
  set kN : ℕ := ⌈k⌉₊
  set Cvel : ℝ := 700 * Cv * (2 : ℝ) ^ (pExp ρ + k)
  have hCvel_pos : 0 < Cvel := by positivity
  obtain ⟨βexp, hβexp, hexp_small⟩ := Dyn.V.posPoly_refA_mul_rpow_neg_le
    (PosPoly.oneAddPow Cvel hCvel_pos kN) hpm1 (show 0 < cKer / 4 by positivity)
  set σ : ℝ := cKer / 4
  have hσ_pos : 0 < σ := by positivity
  set βstar : ℝ := max (max (max βKer βS) (max βEr βEg)) (max (max βAs βsm) (max βexp (10 ^ 8)))
  have hβstar_min : βmin ≤ βstar :=
    hβKer_min.trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _))
  refine ⟨σ, βstar, hσ_pos, hβstar_min, ?_⟩
  intro q J' hJ'
  set J_far : ℝ := max (J' + 1) 1
  set d_sep : ℝ := (N.deg : ℝ) + Mexp
  set D_sep : ℝ := 2 * CA + Mexp / 2 + 1
  obtain ⟨C_J, hCJ_pos, hAbs_J⟩ := Dyn.V.slowPath_far_absorption_const (p := pExp ρ) (k := k) (Cv := Cv)
    (η := cKer / 2) (D := D_sep) (d := d_sep) (J' := J_far)
    hp0 hk hCv (by positivity) (by positivity) (by positivity) (by positivity)
  set C_sep : ℝ := 3 * Cm * CN * (4 : ℝ) ^ Mexp
  have hCsep_pos : 0 < C_sep := by positivity
  set C_near : ℝ := (√Cg + 1) * Real.exp CA
  have hCnear_pos : 0 < C_near := by positivity
  set mgN : ℕ := ⌈mg / 2⌉₊
  obtain ⟨NqJ, hNqJ_eval⟩ : ∃ P : PosPoly, ∀ a, P.eval a = C_sep * C_J * (Nord q).eval a :=
    ⟨(Nord q).smulPos (C_sep * C_J) (by positivity), fun a => PosPoly.eval_smulPos _ _ _ _⟩
  obtain ⟨Nq, hNq_eval⟩ : ∃ P : PosPoly, ∀ a, P.eval a =
      C_near * (1 + a) ^ mgN * (Nburn q).eval a + NqJ.eval a :=
    ⟨((PosPoly.oneAddPow C_near hCnear_pos mgN).mul (Nburn q)).add NqJ,
      fun a => by simp only [PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_oneAddPow]⟩
  refine ⟨Nq, NqJ, ?_⟩
  intro s₀ s₁ β Afn hβ_ge hpath h_fn hh_m hBds E hE_m hE_sub s hs hβs
  set as := refA ν (β s)
  set Ps := refP ν (β s)
  set Es := profEvalE ν (β s)
  set Ss := PF.five (β s) hβs
  set rFn : ℝ → ℝ → ℝ := fun t x => √(profEvalE ν (β t) x) * h_fn t x
  set Gu : ℝ → ℝ → ℝ := fun t x => -(rFn t x)
  set Gv : ℝ → ℝ → ℝ := fun t x => ν⁻¹ * rFn t x
  set outOf := fun t =>
    let Et := profEvalE ν (β t)
    let src : H2Space as :=
      (R10.toLpOU as (fun x => (-(√(Et x) * h_fn t x) : ℂ)),
       R10.toLpOU as (fun x => (ν⁻¹ * √(Et x) * h_fn t x : ℂ)))
    Ss.splitKernel (s - t) (src, 0)
  set intYX := fun t => |s - t| ^ q * Real.exp (σ * as * |s - t|) * (Ss.augYNorm C.M (outOf t) + ‖(outOf t).1‖)
  have hβ_all : ∀ t ∈ Icc s₀ s₁,
      βKer ≤ β t ∧ βS ≤ β t ∧ βEr ≤ β t ∧ βEg ≤ β t ∧ βAs ≤ β t ∧ βsm ≤ β t ∧ βexp ≤ β t ∧ (10 ^ 8 : ℝ) ≤ β t := by
    intro t ht
    have hb := hβ_ge t ht
    have hL := le_trans (le_max_left _ _) hb
    have hR := le_trans (le_max_right _ _) hb
    exact ⟨le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hL),
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hL),
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL),
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL),
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hR),
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hR),
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hR),
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hR)⟩
  have hsc_s := hS ν hν (β s) (hβ_all s hs).2.1
  have has50 : 50000 ≤ as := hsc_s.1
  have has_pos : 0 < as := by linarith only [has50]
  have hPs8 : 10 ^ 8 ≤ Ps := (hβ_all s hs).2.2.2.2.2.2.2.trans hsc_s.2.2.2.2.2.1
  have hPs_pos : 0 < Ps := by linarith only [hPs8]
  have hAs_pos : 0 < Afn as := (hpath.2.2.1 s hs).2.2
  have hscale_s : Ps ≤ 4 * √as * Real.exp (as / 2) := (Pstar_scale (by linarith only [has50])).2
  obtain ⟨_, _, Kburn, Kord, hK_nn, _, hK_burn, hK_ord, _, _, _, hM_burn, hM_ord, hK_meas⟩ :=
    hKer_spec (β s) hβs (hβ_all s hs).1
  have hGv_eq : ∀ t x, ν⁻¹ * √(profEvalE ν (β t) x) * h_fn t x = Gv t x := fun t x => by
    dsimp only [Gv, rFn]; ring
  -- Global `X_s²` envelope for `(Gu t, Gv t)`
  have hglob : ∀ t ∈ Icc s₀ s₁,
      Measurable (rFn t) ∧
      IntegrableOn (fun x => (Gu t x ^ 2 + Gv t x ^ 2) * gw as x) (Ioi 0) ∧
      x2Norm as (Gu t) (Gv t) ≤
        C_sep * (1 + max as (refA ν (β t))) ^ d_sep * Real.exp (D_sep * max as (refA ν (β t))) * Afn as := by
    intro t ht
    set at' := refA ν (β t)
    set Pt := refP ν (β t)
    set A := max as at'
    have hsc_t := hS ν hν (β t) (hβ_all t ht).2.1
    have hat50 : 50000 ≤ at' := hsc_t.1
    have hAt_pos : 0 < Afn at' := (hpath.2.2.1 t ht).2.2
    have hPt_pos : 0 < Pt := by linarith only [(hβ_all t ht).2.2.2.2.2.2.2, hsc_t.2.2.2.2.2.1]
    have hh_t : Measurable (h_fn t) := hh_m.comp (measurable_const.prodMk measurable_id)
    have hEt_c : Continuous (profEvalE ν (β t)) :=
      Real.continuous_exp.comp (hsm ν hν (β t) (hβ_all t ht).2.2.2.2.2.1).2.2.continuous
    have hr_t : Measurable (rFn t) := (Real.continuous_sqrt.comp hEt_c).measurable.mul hh_t
    have henv_t : ∀ x ≥ (0 : ℝ), |Gu t x| + |Gv t x| ≤
        (3 * Real.exp at' * N.eval at' * Afn at' * Pt ^ Mexp) * (1 + x) ^ m := by
      intro x hx
      have hνi : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 (by norm_num : (0 : ℝ) < 2)]; linarith only [hν1]
      have hEt_le : √(profEvalE ν (β t) x) ≤ Real.exp at' := by
        have h1 := Real.sqrt_le_sqrt (hEglob ν hν (β t) (hβ_all t ht).2.2.2.1 x hx)
        rwa [← Real.exp_half, show 2 * at' / 2 = at' by ring] at h1
      dsimp only [Gu, Gv, rFn]
      rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hν0), abs_of_nonneg (Real.sqrt_nonneg _)]
      have h1 : √(profEvalE ν (β t) x) * |h_fn t x| + ν⁻¹ * (√(profEvalE ν (β t) x) * |h_fn t x|) ≤
          3 * (√(profEvalE ν (β t) x) * |h_fn t x|) := by
        have hnn : 0 ≤ √(profEvalE ν (β t) x) * |h_fn t x| := mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
        nlinarith only [hνi, hnn]
      have h2 := mul_le_mul hEt_le ((hBds t ht).2 x hx) (abs_nonneg _) (Real.exp_pos _).le
      calc _ ≤ 3 * (Real.exp at' * (N.eval at' * Afn at' * Pt ^ Mexp * (1 + x) ^ m)) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
        _ = (3 * Real.exp at' * N.eval at' * Afn at' * Pt ^ Mexp) * (1 + x) ^ m := by ring
    obtain ⟨hI_sum, _, _, hx2_le⟩ := hEnv (by linarith only [has50])
      (by have := N.eval_nonneg (by linarith only [hat50]); positivity) hr_t.neg (hr_t.const_mul _) henv_t
    refine ⟨hr_t, hI_sum, hx2_le.trans ?_⟩
    have hNt : N.eval at' ≤ CN * (1 + A) ^ N.deg :=
      (hN_le at' (by linarith only [hat50])).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith only [hat50]) (by linarith only [le_max_right as at']) _) hCN_pos.le)
    have hAt : Afn at' ≤ Afn as * Real.exp (2 * CA * A) := by
      have h1 := Dyn.V.slowPath_Afn_ratio hpath.2.2.2.2.1 hpath.2.2.2.2.2 (by linarith only [has50]) (by linarith only [hat50])
      have hdiff_le : |at' - as| ≤ 2 * A := by
        rw [abs_le]; constructor <;> linarith only [le_max_left as at', le_max_right as at', has50, hat50]
      exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [hCA, hdiff_le])) hAs_pos.le)
    have hPtM : Pt ^ Mexp ≤ (4 : ℝ) ^ Mexp * (1 + A) ^ Mexp * Real.exp (Mexp / 2 * A) := by
      have h1 := (Pstar_scale (by linarith only [hat50])).2
      have hsq : √at' ≤ 1 + A := by
        have : √at' ≤ at' := by rw [Real.sqrt_le_left (by linarith only [hat50])]; nlinarith only [hat50]
        linarith only [this, le_max_right as at']
      have hPt_le : Pt ≤ 4 * (1 + A) * Real.exp (A / 2) :=
        h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hsq (by norm_num))
          (Real.exp_le_exp.mpr (by linarith only [le_max_right as at'])) (Real.exp_pos _).le (by positivity))
      calc Pt ^ Mexp ≤ (4 * (1 + A) * Real.exp (A / 2)) ^ Mexp := Real.rpow_le_rpow hPt_pos.le hPt_le hMexp
        _ = (4 * (1 + A)) ^ Mexp * Real.exp (A / 2) ^ Mexp := Real.mul_rpow (by positivity) (Real.exp_pos _).le
        _ = (4 : ℝ) ^ Mexp * (1 + A) ^ Mexp * Real.exp (Mexp / 2 * A) := by
            rw [Real.mul_rpow (by norm_num) (by linarith only [has50, le_max_left as at']), ← Real.exp_mul]; congr 2; ring
    have heAt : Real.exp at' ≤ Real.exp A := Real.exp_le_exp.mpr (le_max_right as at')
    have hpow_comb : (1 + A) ^ N.deg * (1 + A) ^ Mexp = (1 + A) ^ d_sep := by
      rw [← Real.rpow_natCast (1 + A) N.deg, ← Real.rpow_add (by linarith only [has50, le_max_left as at'])]
    have hexp_comb : Real.exp A * Real.exp (2 * CA * A) * Real.exp (Mexp / 2 * A) = Real.exp (D_sep * A) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [D_sep]; ring
    calc Cm * (3 * Real.exp at' * N.eval at' * Afn at' * Pt ^ Mexp)
        ≤ Cm * (3 * Real.exp A * (CN * (1 + A) ^ N.deg) * (Afn as * Real.exp (2 * CA * A)) *
            ((4 : ℝ) ^ Mexp * (1 + A) ^ Mexp * Real.exp (Mexp / 2 * A))) := by
          apply mul_le_mul_of_nonneg_left _ hCm_pos.le
          have h1 := mul_le_mul (mul_le_mul_of_nonneg_left heAt (by norm_num : (0 : ℝ) ≤ 3)) hNt (N.eval_nonneg (by linarith only [hat50])) (by positivity)
          have h2 := mul_le_mul h1 hAt hAt_pos.le (by positivity)
          exact mul_le_mul h2 hPtM (Real.rpow_nonneg hPt_pos.le _) (by positivity)
      _ = C_sep * ((1 + A) ^ N.deg * (1 + A) ^ Mexp) * (Real.exp A * Real.exp (2 * CA * A) * Real.exp (Mexp / 2 * A)) * Afn as := by
          dsimp only [C_sep]; ring
      _ = C_sep * (1 + A) ^ d_sep * Real.exp (D_sep * A) * Afn as := by rw [hpow_comb, hexp_comb]
  -- Joint measurability of `Gu, Gv` on `Icc s₀ s₁ ×ˢ Ioi 0`
  have hSset : MeasurableSet (Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)) := measurableSet_Icc.prod measurableSet_Ioi
  have hr_ind : Measurable ((Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry rFn)) := by
    have hEm := (hProf_m hpath.2.1 (fun t ht => (hβ_all t ht).2.2.2.2.1)).2
    have hh_ind := hh_m.indicator hSset
    have heq : (Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry rFn) =
        fun p => √((Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (fun q : ℝ × ℝ => profEvalE ν (β q.1) q.2) p) *
          (Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry h_fn) p := by
      funext p
      by_cases hp : p ∈ Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)
      · simp only [Set.indicator_of_mem hp, Function.uncurry, rFn]
      · simp only [Set.indicator_of_notMem hp, Real.sqrt_zero, zero_mul]
    rw [heq]; exact (Real.continuous_sqrt.measurable.comp hEm).mul hh_ind
  have hGu_ind : Measurable ((Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry Gu)) := by
    have heq : (Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry Gu) =
        fun p => -((Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry rFn) p) := by
      funext p; by_cases hp : p ∈ Icc s₀ s₁ ×ˢ Ioi (0 : ℝ) <;> simp [Set.indicator, hp, Function.uncurry, Gu]
    rw [heq]; exact hr_ind.neg
  have hGv_ind : Measurable ((Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry Gv)) := by
    have heq : (Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry Gv) =
        fun p => ν⁻¹ * (Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry rFn) p := by
      funext p; by_cases hp : p ∈ Icc s₀ s₁ ×ˢ Ioi (0 : ℝ) <;> simp [Set.indicator, hp, Function.uncurry, Gv]
    rw [heq]; exact hr_ind.const_mul _
  obtain ⟨hMY_k, hMX_k⟩ := hK_meas s₀ s₁ s Gu Gv hpath.1 hs hGu_ind hGv_ind (fun t ht => (hglob t ht).2.1)
  have hsrc_eq : ∀ t,
      (R10.toLpOU as (fun x => (-(√(profEvalE ν (β t) x) * h_fn t x) : ℂ)),
       R10.toLpOU as (fun x => (ν⁻¹ * √(profEvalE ν (β t) x) * h_fn t x : ℂ))) =
      (R10.toLpOU as (fun x => (Gu t x : ℂ)), R10.toLpOU as (fun x => (Gv t x : ℂ))) := fun t => by
    have hu : (fun x => (-(√(profEvalE ν (β t) x) * h_fn t x) : ℂ)) = fun x => (Gu t x : ℂ) := by
      funext x; dsimp only [Gu, rFn]; push_cast; ring
    have hv : (fun x => (ν⁻¹ * √(profEvalE ν (β t) x) * h_fn t x : ℂ)) = fun x => (Gv t x : ℂ) := by
      funext x; dsimp only [Gv, rFn]; push_cast; ring
    rw [hu, hv]
  have hMY_eq : (fun t => Ss.augYNorm C.M (outOf t)) = fun t =>
      let src : H2Space as :=
        (R10.toLpOU as (fun x => (Gu t x : ℂ)), R10.toLpOU as (fun x => (Gv t x : ℂ)))
      Ss.augYNorm C.M (Ss.splitKernel (s - t) (src, 0)) := by
    funext t; dsimp only [outOf]; rw [hsrc_eq t]
  have hMX_eq : (fun t => ‖(outOf t).1‖) = fun t =>
      let src : H2Space as :=
        (R10.toLpOU as (fun x => (Gu t x : ℂ)), R10.toLpOU as (fun x => (Gv t x : ℂ)))
      ‖(Ss.splitKernel (s - t) (src, 0)).1‖ := by
    funext t; dsimp only [outOf]; rw [hsrc_eq t]
  have hwt_m : AEStronglyMeasurable (fun t : ℝ => |s - t| ^ q * Real.exp (σ * as * |s - t|)) (volume.restrict (Icc s₀ s₁)) :=
    (by fun_prop : Continuous fun t : ℝ => |s - t| ^ q * Real.exp (σ * as * |s - t|)).aestronglyMeasurable
  have hint_m : AEStronglyMeasurable intYX (volume.restrict (Icc s₀ s₁)) :=
    hwt_m.mul ((hMY_eq.symm ▸ hMY_k).add (hMX_eq.symm ▸ hMX_k))
  -- Dominants
  set domNear : ℝ → ℝ := fun t => C_near * (1 + as) ^ mgN * Afn as * (|s - t| ^ q * Real.exp (cKer * as * |s - t|) * Kburn (s - t))
  set domFar : ℝ → ℝ := fun t => C_sep * C_J * Afn as * Ps ^ (-J_far) * (|s - t| ^ q * Real.exp (cKer * as * |s - t|) * Kord (s - t))
  have hnear_pt : ∀ t ∈ Icc s₀ s₁, |refA ν (β t) - as| ≤ 1 → intYX t ≤ domNear t := by
    intro t ht hnear
    set at' := refA ν (β t)
    set Pt := refP ν (β t)
    have hsc_t := hS ν hν (β t) (hβ_all t ht).2.1
    have hat50 : 50000 ≤ at' := hsc_t.1
    have hPt8 : 10 ^ 8 ≤ Pt := (hβ_all t ht).2.2.2.2.2.2.2.trans hsc_t.2.2.2.2.2.1
    have hPt_pos : 0 < Pt := by linarith only [hPt8]
    have hAt_pos : 0 < Afn at' := (hpath.2.2.1 t ht).2.2
    have hh_t : Measurable (h_fn t) := hh_m.comp (measurable_const.prodMk measurable_id)
    have hrat1 : Ps / Pt ≤ 2 := Pstar_div_le_two (by linarith only [has50]) (by linarith only [hat50]) (by rwa [abs_sub_comm])
    have hrat2 : Pt / Ps ≤ 2 := Pstar_div_le_two (by linarith only [hat50]) (by linarith only [has50]) hnear
    -- Transfer `xNorm` of `h_fn t / Afn at'` from `at'` to `as` via `gaussian_transfer`
    have hIt_h : IntegrableOn (fun x => ((Afn at')⁻¹ * h_fn t x) ^ 2 * gw at' x) (Ioi 0) := by
      have henv0 : ∀ x ≥ (0 : ℝ), |(Afn at')⁻¹ * h_fn t x| + |(0 : ℝ)| ≤
          (N.eval at' * Pt ^ Mexp) * (1 + x) ^ m := by
        intro x hx; rw [abs_zero, add_zero, abs_mul, abs_of_pos (inv_pos.mpr hAt_pos)]
        have := mul_le_mul_of_nonneg_left ((hBds t ht).2 x hx) (inv_pos.mpr hAt_pos).le
        have heq : (Afn at')⁻¹ * (N.eval at' * Afn at' * Pt ^ Mexp * (1 + x) ^ m) =
            N.eval at' * Pt ^ Mexp * (1 + x) ^ m := by
          rw [show N.eval at' * Afn at' * Pt ^ Mexp * (1 + x) ^ m =
            Afn at' * (N.eval at' * Pt ^ Mexp * (1 + x) ^ m) by ring,
            ← mul_assoc, inv_mul_cancel₀ hAt_pos.ne', one_mul]
        linarith only [this, heq]
      exact (hEnv (by linarith only [hat50]) (mul_nonneg (N.eval_nonneg (by linarith only [hat50]))
        (Real.rpow_nonneg hPt_pos.le _)) (hh_t.const_mul _) measurable_const henv0).2.1
    have hIt_sq : ∫ x in Ioi (0 : ℝ), ((Afn at')⁻¹ * h_fn t x) ^ 2 * gw at' x ≤
        (CN * (1 + at') ^ (N.deg : ℝ) * Pt ^ (-(0 : ℝ))) ^ 2 := by
      rw [neg_zero, Real.rpow_zero, mul_one, Real.rpow_natCast]
      have h1 : xNorm at' (fun x => (Afn at')⁻¹ * h_fn t x) ≤ CN * (1 + at') ^ N.deg := by
        rw [Dyn.V.xNorm_const_mul, abs_of_pos (inv_pos.mpr hAt_pos)]
        have h2 := mul_le_mul_of_nonneg_left (hBds t ht).1 (inv_pos.mpr hAt_pos).le
        have heq : (Afn at')⁻¹ * (N.eval at' * Afn at') = N.eval at' := by
          rw [mul_comm (Afn at')⁻¹, mul_assoc, mul_inv_cancel₀ hAt_pos.ne', mul_one]
        exact (by linarith only [h2, heq] : (Afn at')⁻¹ * xNorm at' (h_fn t) ≤ N.eval at').trans
          (hN_le at' (by linarith only [hat50]))
      have hnn : 0 ≤ ∫ x in Ioi (0 : ℝ), ((Afn at')⁻¹ * h_fn t x) ^ 2 * gw at' x :=
        setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (gw_pos at' x).le
      calc ∫ x in Ioi (0 : ℝ), ((Afn at')⁻¹ * h_fn t x) ^ 2 * gw at' x
          = xNorm at' (fun x => (Afn at')⁻¹ * h_fn t x) ^ 2 := (Real.sq_sqrt hnn).symm
        _ ≤ (CN * (1 + at') ^ N.deg) ^ 2 := pow_le_pow_left₀ (xNorm_nonneg _ _) h1 2
    have henv_sc : ∀ x, 0 ≤ x → |(Afn at')⁻¹ * h_fn t x| ≤ CN * (1 + at') ^ (N.deg : ℝ) * Pt ^ Mexp * (1 + x) ^ (m : ℝ) := by
      intro x hx; rw [abs_mul, abs_of_pos (inv_pos.mpr hAt_pos), Real.rpow_natCast, Real.rpow_natCast]
      have := mul_le_mul_of_nonneg_left ((hBds t ht).2 x hx) (inv_pos.mpr hAt_pos).le
      have heq : (Afn at')⁻¹ * (N.eval at' * Afn at' * Pt ^ Mexp * (1 + x) ^ m) =
          N.eval at' * Pt ^ Mexp * (1 + x) ^ m := by
        rw [show N.eval at' * Afn at' * Pt ^ Mexp * (1 + x) ^ m =
          Afn at' * (N.eval at' * Pt ^ Mexp * (1 + x) ^ m) by ring,
          ← mul_assoc, inv_mul_cancel₀ hAt_pos.ne', one_mul]
      exact (by linarith only [this, heq] : (Afn at')⁻¹ * |h_fn t x| ≤ N.eval at' * Pt ^ Mexp * (1 + x) ^ m).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hN_le at' (by linarith only [hat50]))
          (Real.rpow_nonneg hPt_pos.le _)) (pow_nonneg (by linarith only [hx]) _))
    obtain ⟨hIs_h0, hIs_h_bd⟩ := hGtr (by linarith only [has50]) (by rwa [abs_sub_comm]) (by linarith only [hPs8])
      hPt_pos hrat1 hrat2 hscale_s (hh_t.const_mul _) hIt_h hIt_sq henv_sc
    have hsimp_r : (fun x => (1 + x) ^ (2 * (0 : ℝ)) * ((Afn at')⁻¹ * h_fn t x) ^ 2 * gw as x) =
        fun x => ((Afn at')⁻¹ * h_fn t x) ^ 2 * gw as x := by funext x; simp
    rw [hsimp_r] at hIs_h0 hIs_h_bd
    rw [mul_zero, neg_zero, Real.rpow_zero, mul_one] at hIs_h_bd
    have hIs_h : IntegrableOn (fun x => h_fn t x ^ 2 * gw as x) (Ioi 0) :=
      IntegrableOn.congr_fun (hIs_h0.const_mul (Afn at' ^ 2))
        (fun x _ => by rw [mul_pow, inv_pow, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hAt_pos.ne'), one_mul])
        measurableSet_Ioi
    have hxN_h : xNorm as (h_fn t) ≤ C_near * (1 + as) ^ mgN * Afn as := by
      have h1 : xNorm as (fun x => (Afn at')⁻¹ * h_fn t x) ≤ √Cg * (1 + as) ^ (mg / 2) := by
        have := Real.sqrt_le_sqrt hIs_h_bd
        rwa [Real.sqrt_mul hCg_nn, Real.sqrt_eq_rpow ((1 + as) ^ mg),
          ← Real.rpow_mul (by linarith only [has50]), mul_comm mg, show (1 / 2 : ℝ) * mg = mg / 2 by ring] at this
      rw [Dyn.V.xNorm_const_mul, abs_of_pos (inv_pos.mpr hAt_pos)] at h1
      have h2 : xNorm as (h_fn t) ≤ √Cg * (1 + as) ^ (mg / 2) * Afn at' := by
        have := mul_le_mul_of_nonneg_left h1 hAt_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hAt_pos.ne', one_mul, mul_comm (Afn at')] at this
      have hAt_le : Afn at' ≤ Afn as * Real.exp CA :=
        (Dyn.V.slowPath_Afn_ratio hpath.2.2.2.2.1 hpath.2.2.2.2.2 (by linarith only [has50]) (by linarith only [hat50])).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [hCA, hnear])) hAs_pos.le)
      have hpow_le : (1 + as) ^ (mg / 2) ≤ (1 + as) ^ mgN := by
        rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by linarith only [has50]) (Nat.le_ceil _)
      have hcg1 : √Cg ≤ √Cg + 1 := by linarith
      calc xNorm as (h_fn t)
          ≤ √Cg * (1 + as) ^ (mg / 2) * (Afn as * Real.exp CA) :=
            h2.trans (mul_le_mul_of_nonneg_left hAt_le (by positivity))
        _ ≤ (√Cg + 1) * (1 + as) ^ mgN * (Afn as * Real.exp CA) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hcg1 hpow_le (Real.rpow_nonneg (by linarith only [has50]) _) (by positivity)) (by positivity)
        _ = C_near * (1 + as) ^ mgN * Afn as := by dsimp only [C_near]; ring
    -- Exponential factor from `sqrt_E_ratio_near` + `slowPath_near_a_diff`
    have hdiff_vel := Dyn.V.slowPath_near_a_diff hρ hk hpath hs ht (by linarith only [has50]) (by linarith only [hat50]) hnear
    have h700 : 700 * Ps * |at' - as| ≤ (cKer / 4) * as * |s - t| := by
      have h1 : 700 * Ps * |at' - as| ≤ Cvel * as ^ k * Ps ^ (1 - pExp ρ) * |s - t| := by
        have hmul := mul_le_mul_of_nonneg_left hdiff_vel (by positivity : 0 ≤ 700 * Ps)
        have hP1p : Ps * Ps ^ (-pExp ρ) = Ps ^ (1 - pExp ρ) := by
          rw [show (1 : ℝ) - pExp ρ = 1 + (-pExp ρ) by ring, Real.rpow_add hPs_pos, Real.rpow_one]
        calc 700 * Ps * |at' - as|
            ≤ 700 * Ps * (Cv * (2 : ℝ) ^ (pExp ρ + k) * as ^ k * Ps ^ (-pExp ρ) * |s - t|) := hmul
          _ = Cvel * as ^ k * (Ps * Ps ^ (-pExp ρ)) * |s - t| := by dsimp only [Cvel]; ring
          _ = Cvel * as ^ k * Ps ^ (1 - pExp ρ) * |s - t| := by rw [hP1p]
      have h2 : Cvel * as ^ k * Ps ^ (1 - pExp ρ) ≤ (cKer / 4) * as := by
        have hak : as ^ k ≤ (1 + as) ^ kN := by
          rw [← Real.rpow_natCast]
          exact (Real.rpow_le_rpow has_pos.le (by linarith only [has50]) hk).trans
            (Real.rpow_le_rpow_of_exponent_le (by linarith only [has50]) (Nat.le_ceil k))
        have hPβ : Ps ^ (1 - pExp ρ) ≤ (β s) ^ (-(pExp ρ - 1)) := by
          rw [show -(pExp ρ - 1) = 1 - pExp ρ by ring]
          exact Real.rpow_le_rpow_of_nonpos (by linarith only [(hβ_all s hs).2.2.2.2.2.2.2]) hsc_s.2.2.2.2.2.1 (by linarith only [hp1])
        have hsm_e := hexp_small ν hν (β s) (hβ_all s hs).2.2.2.2.2.2.1
        rw [PosPoly.eval_oneAddPow] at hsm_e
        calc Cvel * as ^ k * Ps ^ (1 - pExp ρ)
            ≤ Cvel * (1 + as) ^ kN * (β s) ^ (-(pExp ρ - 1)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hak hCvel_pos.le) hPβ (Real.rpow_nonneg hPs_pos.le _) (by positivity)
          _ ≤ cKer / 4 := hsm_e
          _ ≤ (cKer / 4) * as := le_mul_of_one_le_right (by positivity) (by linarith only [has50])
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
    set Efac := Real.exp ((cKer / 4) * as * |s - t|)
    have hpt_burn : ∀ x ∈ Ioi (0 : ℝ), |(√(Es x))⁻¹ * rFn t x| ≤ Efac * |h_fn t x| := fun x hx => by
      have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
      have hrat := (hEratio ν hν (β s) (β t) (hβ_all s hs).2.2.1 (hβ_all t ht).2.2.1 hnear x hx0).trans
        (Real.exp_le_exp.mpr h700)
      dsimp only [rFn]
      rw [← mul_assoc, abs_mul, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))]
      have heq : (√(Es x))⁻¹ * √(profEvalE ν (β t) x) = √(profEvalE ν (β t) x) / √(Es x) := by rw [div_eq_inv_mul]
      rw [heq]; exact mul_le_mul_of_nonneg_right hrat (abs_nonneg _)
    have hEs_c : Continuous Es := Real.continuous_exp.comp (hsm ν hν (β s) (hβ_all s hs).2.2.2.2.2.1).2.2.continuous
    have hburn_m : Measurable (fun x => (√(Es x))⁻¹ * rFn t x) :=
      (Real.continuous_sqrt.comp hEs_c).measurable.inv.mul (hglob t ht).1
    have hEfac_pos : 0 < Efac := Real.exp_pos _
    have hEfac_h_int : IntegrableOn (fun x => (Efac * h_fn t x) ^ 2 * gw as x) (Ioi 0) :=
      IntegrableOn.congr_fun (hIs_h.const_mul (Efac ^ 2)) (fun x _ => by ring) measurableSet_Ioi
    have hburn_int : IntegrableOn (fun x => ((√(Es x))⁻¹ * rFn t x) ^ 2 * gw as x) (Ioi 0) :=
      hEfac_h_int.mono'
        ((hburn_m.pow_const 2).mul (continuous_gw as).measurable).aestronglyMeasurable
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => by
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos as x).le)]
          apply mul_le_mul_of_nonneg_right _ (gw_pos as x).le
          rw [← sq_abs ((√(Es x))⁻¹ * rFn t x), ← sq_abs (Efac * h_fn t x), abs_mul Efac, abs_of_pos hEfac_pos]
          exact pow_le_pow_left₀ (abs_nonneg _) (hpt_burn x hx) 2))
    have hburn_xN : xNorm as (fun x => (√(Es x))⁻¹ * rFn t x) ≤ Efac * (C_near * (1 + as) ^ mgN * Afn as) := by
      have h1 : xNorm as (fun x => (√(Es x))⁻¹ * rFn t x) ≤ xNorm as (fun x => Efac * h_fn t x) := by
        unfold xNorm
        apply Real.sqrt_le_sqrt
        refine setIntegral_mono_on hburn_int hEfac_h_int measurableSet_Ioi fun x hx => ?_
        apply mul_le_mul_of_nonneg_right _ (gw_pos as x).le
        rw [← sq_abs ((√(Es x))⁻¹ * rFn t x), ← sq_abs (Efac * h_fn t x), abs_mul Efac, abs_of_pos hEfac_pos]
        exact pow_le_pow_left₀ (abs_nonneg _) (hpt_burn x hx) 2
      rw [Dyn.V.xNorm_const_mul, abs_of_pos hEfac_pos] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hxN_h hEfac_pos.le)
    have hburn := hK_burn (s - t) (rFn t) (hglob t ht).1.aestronglyMeasurable hburn_int
    have hout_eq : outOf t =
        Ss.splitKernel (s - t) ((R10.toLpOU as (fun x => (-(rFn t x) : ℂ)),
          R10.toLpOU as (fun x => (ν⁻¹ * rFn t x : ℂ))), 0) := by
      dsimp only [outOf]; rw [hsrc_eq t]
      have hu : (fun x => (Gu t x : ℂ)) = fun x => (-(rFn t x) : ℂ) := by funext x; dsimp only [Gu]; push_cast; ring
      have hv : (fun x => (Gv t x : ℂ)) = fun x => (ν⁻¹ * rFn t x : ℂ) := by funext x; dsimp only [Gv]; push_cast; ring
      rw [hu, hv]
    dsimp only at hburn
    rw [← hout_eq] at hburn
    have hexp_comb : Real.exp (σ * as * |s - t|) * Efac ≤ Real.exp (cKer * as * |s - t|) := by
      dsimp only [σ, Efac]; rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have hnn : 0 ≤ cKer * as * |s - t| := mul_nonneg (mul_nonneg hcKer.le has_pos.le) (abs_nonneg _)
      linarith only [hnn]
    dsimp only [intYX, domNear]
    calc |s - t| ^ q * Real.exp (σ * as * |s - t|) * (Ss.augYNorm C.M (outOf t) + ‖(outOf t).1‖)
        ≤ |s - t| ^ q * Real.exp (σ * as * |s - t|) * (Kburn (s - t) * (Efac * (C_near * (1 + as) ^ mgN * Afn as))) :=
          mul_le_mul_of_nonneg_left (hburn.trans (mul_le_mul_of_nonneg_left hburn_xN (hK_nn (s - t)).2.2.1)) (by positivity)
      _ = C_near * (1 + as) ^ mgN * Afn as * (|s - t| ^ q * (Real.exp (σ * as * |s - t|) * Efac) * Kburn (s - t)) := by ring
      _ ≤ C_near * (1 + as) ^ mgN * Afn as * (|s - t| ^ q * Real.exp (cKer * as * |s - t|) * Kburn (s - t)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_comb
            (pow_nonneg (abs_nonneg _) q)) (hK_nn (s - t)).2.2.1) (by positivity)
  have hfar_pt : ∀ t ∈ Icc s₀ s₁, 1 < |refA ν (β t) - as| → intYX t ≤ domFar t := by
    intro t ht hsep
    have hgl := hglob t ht
    have hord := hK_ord (s - t) (Gu t) (Gv t) hgl.1.neg.aestronglyMeasurable (hgl.1.const_mul _).aestronglyMeasurable hgl.2.1
    have hout_eq : outOf t =
        Ss.splitKernel (s - t) ((R10.toLpOU as (fun x => (Gu t x : ℂ)),
          R10.toLpOU as (fun x => (Gv t x : ℂ))), 0) := by
      dsimp only [outOf]; rw [hsrc_eq t]
    dsimp only at hord
    rw [← hout_eq] at hord
    have hat50 : 50000 ≤ refA ν (β t) := (hS ν hν (β t) (hβ_all t ht).2.1).1
    have habs := hAbs_J hρ rfl hpath hs ht (by linarith only [has50]) (by linarith only [hat50]) hsep
    have hexp_split : Real.exp (σ * as * |s - t|) ≤
        Real.exp (cKer * as * |s - t|) * Real.exp (-(cKer / 2 * as * |s - t|)) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have hnn : 0 ≤ cKer * as * |s - t| := mul_nonneg (mul_nonneg hcKer.le has_pos.le) (abs_nonneg _)
      dsimp only [σ]; linarith only [hnn]
    dsimp only [intYX, domFar]
    calc |s - t| ^ q * Real.exp (σ * as * |s - t|) * (Ss.augYNorm C.M (outOf t) + ‖(outOf t).1‖)
        ≤ |s - t| ^ q * (Real.exp (cKer * as * |s - t|) * Real.exp (-(cKer / 2 * as * |s - t|))) *
            (Kord (s - t) * (C_sep * (1 + max as (refA ν (β t))) ^ d_sep * Real.exp (D_sep * max as (refA ν (β t))) * Afn as)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp_split (pow_nonneg (abs_nonneg _) q))
            (hord.trans (mul_le_mul_of_nonneg_left hgl.2.2 (hK_nn (s - t)).2.2.2))
            (add_nonneg (R10.y0C2Norm_nonneg _ _ _ _ _) (norm_nonneg _)) (by positivity)
      _ = C_sep * Afn as * (Real.exp (-(cKer / 2 * as * |s - t|)) * (1 + max as (refA ν (β t))) ^ d_sep *
            Real.exp (D_sep * max as (refA ν (β t)))) *
            (|s - t| ^ q * Real.exp (cKer * as * |s - t|) * Kord (s - t)) := by ring
      _ ≤ C_sep * Afn as * (C_J * Ps ^ (-J_far)) * (|s - t| ^ q * Real.exp (cKer * as * |s - t|) * Kord (s - t)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habs (by positivity))
            (mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) q) (Real.exp_pos _).le) (hK_nn (s - t)).2.2.2)
      _ = C_sep * C_J * Afn as * Ps ^ (-J_far) * (|s - t| ^ q * Real.exp (cKer * as * |s - t|) * Kord (s - t)) := by ring
  have hdomN_int : Integrable domNear := ((hM_burn q).1.comp_sub_left s).const_mul _
  have hdomF_int : Integrable domFar := ((hM_ord q).1.comp_sub_left s).const_mul _
  have hdomN_nn : ∀ t, 0 ≤ domNear t := fun t => mul_nonneg (by positivity)
    (mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) q) (Real.exp_pos _).le) (hK_nn (s - t)).2.2.1)
  have hdomF_nn : ∀ t, 0 ≤ domFar t := fun t => mul_nonneg (by positivity)
    (mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) q) (Real.exp_pos _).le) (hK_nn (s - t)).2.2.2)
  have hint_nn : ∀ t, 0 ≤ intYX t := fun t => mul_nonneg (by positivity) (add_nonneg (R10.y0C2Norm_nonneg _ _ _ _ _) (norm_nonneg _))
  have hint_dom : ∀ t ∈ Icc s₀ s₁, intYX t ≤ domNear t + domFar t := fun t ht => by
    rcases le_or_gt |refA ν (β t) - as| 1 with h | h
    · linarith only [hnear_pt t ht h, hdomF_nn t]
    · linarith only [hfar_pt t ht h, hdomN_nn t]
  have hint_Icc : IntegrableOn intYX (Icc s₀ s₁) :=
    (hdomN_int.add hdomF_int).integrableOn.mono' hint_m
      ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun t ht => by
        rw [Real.norm_of_nonneg (hint_nn t)]; exact hint_dom t ht))
  have hI_N : ∫ t, domNear t ≤ C_near * (1 + as) ^ mgN * (Nburn q).eval as * Afn as / as ^ q := by
    dsimp only [domNear]
    rw [integral_const_mul, MeasureTheory.integral_sub_left_eq_self
      (fun T => |T| ^ q * Real.exp (cKer * as * |T|) * Kburn T) volume s]
    have h1 := mul_le_mul_of_nonneg_left (hM_burn q).2 (by positivity : 0 ≤ C_near * (1 + as) ^ mgN * Afn as)
    linarith only [h1, show C_near * (1 + as) ^ mgN * Afn as * ((Nburn q).eval as / as ^ q) =
      C_near * (1 + as) ^ mgN * (Nburn q).eval as * Afn as / as ^ q by ring]
  have hI_F : ∫ t, domFar t ≤ NqJ.eval as * Afn as / (Ps ^ (J_far - 1) * as ^ q) := by
    dsimp only [domFar]
    rw [integral_const_mul, MeasureTheory.integral_sub_left_eq_self
      (fun T => |T| ^ q * Real.exp (cKer * as * |T|) * Kord T) volume s]
    have h1 := mul_le_mul_of_nonneg_left (hM_ord q).2 (by positivity : 0 ≤ C_sep * C_J * Afn as * Ps ^ (-J_far))
    have hPsub : Ps ^ (-J_far) * Ps = (Ps ^ (J_far - 1))⁻¹ := by
      rw [← Real.rpow_neg hPs_pos.le, show -(J_far - 1) = -J_far + 1 by ring, Real.rpow_add_one hPs_pos.ne']
    have hrew : C_sep * C_J * Afn as * Ps ^ (-J_far) * ((Nord q).eval as * Ps / as ^ q) =
        NqJ.eval as * Afn as / (Ps ^ (J_far - 1) * as ^ q) := by
      rw [hNqJ_eval]
      calc C_sep * C_J * Afn as * Ps ^ (-J_far) * ((Nord q).eval as * Ps / as ^ q)
          = C_sep * C_J * (Nord q).eval as * Afn as * (Ps ^ (-J_far) * Ps) / as ^ q := by ring
        _ = C_sep * C_J * (Nord q).eval as * Afn as * (Ps ^ (J_far - 1))⁻¹ / as ^ q := by rw [hPsub]
        _ = C_sep * C_J * (Nord q).eval as * Afn as / (Ps ^ (J_far - 1) * as ^ q) := by
            rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc]
    linarith only [h1, hrew]
  refine ⟨hint_Icc.mono_set hE_sub, ?_, ?_⟩
  · have h1 : ∫ t in E, intYX t ≤ ∫ t in E, (domNear t + domFar t) :=
      setIntegral_mono_on (hint_Icc.mono_set hE_sub) (hdomN_int.add hdomF_int).integrableOn hE_m
        (fun t ht => hint_dom t (hE_sub ht))
    have h2 : ∫ t in E, (domNear t + domFar t) ≤ ∫ t, (domNear t + domFar t) :=
      setIntegral_le_integral (hdomN_int.add hdomF_int) (ae_of_all _ fun t => add_nonneg (hdomN_nn t) (hdomF_nn t))
    rw [integral_add hdomN_int hdomF_int] at h2
    have hP_ge1 : 1 ≤ Ps ^ (J_far - 1) :=
      Real.one_le_rpow (by linarith only [hPs8]) (by dsimp only [J_far]; linarith only [le_max_right (J' + 1) (1 : ℝ)])
    have hF_div : NqJ.eval as * Afn as / (Ps ^ (J_far - 1) * as ^ q) ≤ NqJ.eval as * Afn as / as ^ q :=
      div_le_div_of_nonneg_left (mul_nonneg (NqJ.eval_nonneg has_pos.le) hAs_pos.le) (by positivity)
        (le_mul_of_one_le_left (pow_nonneg has_pos.le q) hP_ge1)
    have hsum : C_near * (1 + as) ^ mgN * (Nburn q).eval as * Afn as / as ^ q +
        NqJ.eval as * Afn as / as ^ q = Nq.eval as * Afn as / as ^ q := by rw [hNq_eval]; ring
    linarith only [h1, h2, hI_N, hI_F, hF_div, hsum]
  · have hfar_m := measurableSet_far_inter (as := as) hE_m hE_sub hpath.2.1
      (fun t ht => (hS ν hν (β t) (hβ_all t ht).2.1).2.2.2.2.2.2.2.2.1)
    have h1 := setIntegral_mono_on (hint_Icc.mono_set (inter_subset_left.trans hE_sub))
      hdomF_int.integrableOn hfar_m (fun t ht => hfar_pt t (hE_sub ht.1) ht.2)
    have h2 : ∫ t in E ∩ {t | 1 < |refA ν (β t) - as|}, domFar t ≤ ∫ t, domFar t :=
      setIntegral_le_integral hdomF_int (ae_of_all _ hdomF_nn)
    have hPJ : Ps ^ J' ≤ Ps ^ (J_far - 1) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hPs8]) (by dsimp only [J_far]; linarith only [le_max_left (J' + 1) (1 : ℝ)])
    have hdiv : NqJ.eval as * Afn as / (Ps ^ (J_far - 1) * as ^ q) ≤ NqJ.eval as * Afn as / (Ps ^ J' * as ^ q) :=
      div_le_div_of_nonneg_left (mul_nonneg (NqJ.eval_nonneg has_pos.le) hAs_pos.le) (by positivity)
        (mul_le_mul_of_nonneg_right hPJ (pow_nonneg has_pos.le q))
    exact (h1.trans h2).trans (hI_F.trans hdiv)

/-- **Proof of general `k ≥ 0` `#21 trajsourcev6:theorem`** from `Need.allpairv4_kernel PF C`. -/
theorem trajsourcev6_theorem_gen_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData)
    (hKer : Need.allpairv4_kernel PF C) :
    trajsourcev6_theorem_gen_statement PF ρ C := by
  intro hρ k Cv CA Mexp m N hk hCv hCA hMexp
  obtain ⟨σ₁, β₁, hσ₁, hβ₁, hP1⟩ := trajsourcev6_prepared_gen_of PF ρ C hKer hρ hk hCv hCA hMexp
  obtain ⟨σ₂, β₂, hσ₂, hβ₂, hP2⟩ := trajsourcev6_burning_gen_of PF ρ C hKer hρ hk hCv hCA hMexp
  refine ⟨min σ₁ σ₂, max β₁ β₂, lt_min hσ₁ hσ₂, hβ₁.trans (le_max_left _ _), ?_⟩
  intro q J' hJ'
  obtain ⟨Nq₁, NqJ₁, h1⟩ := hP1 q J' hJ'
  obtain ⟨Nq₂, NqJ₂, h2⟩ := hP2 q J' hJ'
  refine ⟨Nq₁.add Nq₂, NqJ₁.add NqJ₂, ?_⟩
  intro s₀ s₁ β Afn hβ_ge hpath
  have hβ1 : ∀ t ∈ Icc s₀ s₁, β₁ ≤ β t := fun t ht => (le_max_left _ _).trans (hβ_ge t ht)
  have hβ2 : ∀ t ∈ Icc s₀ s₁, β₂ ≤ β t := fun t ht => (le_max_right _ _).trans (hβ_ge t ht)
  constructor
  · intro Gu Gv hGu hGv hBds E hE_m hE_sub s hs hβs
    obtain ⟨hIY1, hIX1, hbY1, hbX1, hbF1⟩ := h1 s₀ s₁ β Afn hβ1 hpath Gu Gv hGu hGv hBds E hE_m hE_sub s hs hβs
    set as := refA ν (β s)
    set Ps := refP ν (β s)
    have has0 : 0 < as := (hpath.2.2.1 s hs).2.1
    have hPs0 : 0 < Ps := Pstar_pos has0
    have hAs0 : 0 < Afn as := (hpath.2.2.1 s hs).2.2
    have hexp_le : ∀ t : ℝ, Real.exp (min σ₁ σ₂ * as * |s - t|) ≤ Real.exp (σ₁ * as * |s - t|) := fun t =>
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) has0.le) (abs_nonneg _))
    have hratio_m : AEStronglyMeasurable (fun t => Real.exp ((min σ₁ σ₂ - σ₁) * as * |s - t|)) (volume.restrict E) :=
      (by fun_prop : Continuous fun t : ℝ => Real.exp ((min σ₁ σ₂ - σ₁) * as * |s - t|)).aestronglyMeasurable
    have hpt_Y : ∀ t : ℝ, |s - t| ^ q * Real.exp (min σ₁ σ₂ * as * |s - t|) *
        (PF.five (β s) hβs).augYNorm C.M ((PF.five (β s) hβs).splitKernel (s - t)
          ((R10.toLpOU as (fun x => (Gu t x : ℂ)), R10.toLpOU as (fun x => (Gv t x : ℂ))), 0)) ≤
        |s - t| ^ q * Real.exp (σ₁ * as * |s - t|) *
        (PF.five (β s) hβs).augYNorm C.M ((PF.five (β s) hβs).splitKernel (s - t)
          ((R10.toLpOU as (fun x => (Gu t x : ℂ)), R10.toLpOU as (fun x => (Gv t x : ℂ))), 0)) := fun t =>
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hexp_le t) (pow_nonneg (abs_nonneg _) q))
        (R10.y0C2Norm_nonneg _ _ _ _ _)
    have hpt_X : ∀ t : ℝ, |s - t| ^ q * Real.exp (min σ₁ σ₂ * as * |s - t|) *
        ‖((PF.five (β s) hβs).splitKernel (s - t)
          ((R10.toLpOU as (fun x => (Gu t x : ℂ)), R10.toLpOU as (fun x => (Gv t x : ℂ))), 0)).1‖ ≤
        |s - t| ^ q * Real.exp (σ₁ * as * |s - t|) *
        ‖((PF.five (β s) hβs).splitKernel (s - t)
          ((R10.toLpOU as (fun x => (Gu t x : ℂ)), R10.toLpOU as (fun x => (Gv t x : ℂ))), 0)).1‖ := fun t =>
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hexp_le t) (pow_nonneg (abs_nonneg _) q)) (norm_nonneg _)
    have hIY : IntegrableOn (fun t => |s - t| ^ q * Real.exp (min σ₁ σ₂ * as * |s - t|) *
        (PF.five (β s) hβs).augYNorm C.M ((PF.five (β s) hβs).splitKernel (s - t)
          ((R10.toLpOU as (fun x => (Gu t x : ℂ)), R10.toLpOU as (fun x => (Gv t x : ℂ))), 0))) E := by
      have hm : AEStronglyMeasurable (fun t => Real.exp ((min σ₁ σ₂ - σ₁) * as * |s - t|) *
          (|s - t| ^ q * Real.exp (σ₁ * as * |s - t|) *
          (PF.five (β s) hβs).augYNorm C.M ((PF.five (β s) hβs).splitKernel (s - t)
            ((R10.toLpOU as (fun x => (Gu t x : ℂ)), R10.toLpOU as (fun x => (Gv t x : ℂ))), 0)))) (volume.restrict E) :=
        hratio_m.mul hIY1.aestronglyMeasurable
      have hm' : AEStronglyMeasurable (fun t => |s - t| ^ q * Real.exp (min σ₁ σ₂ * as * |s - t|) *
          (PF.five (β s) hβs).augYNorm C.M ((PF.five (β s) hβs).splitKernel (s - t)
            ((R10.toLpOU as (fun x => (Gu t x : ℂ)), R10.toLpOU as (fun x => (Gv t x : ℂ))), 0))) (volume.restrict E) :=
        hm.congr (ae_of_all _ fun t => by
          have he : Real.exp ((min σ₁ σ₂ - σ₁) * as * |s - t|) * Real.exp (σ₁ * as * |s - t|) =
              Real.exp (min σ₁ σ₂ * as * |s - t|) := by rw [← Real.exp_add]; congr 1; ring
          linear_combination |s - t| ^ q * (PF.five (β s) hβs).augYNorm C.M ((PF.five (β s) hβs).splitKernel (s - t)
            ((R10.toLpOU as (fun x => (Gu t x : ℂ)), R10.toLpOU as (fun x => (Gv t x : ℂ))), 0)) * he)
      exact hIY1.mono' hm' (ae_of_all _ fun t => by
        have hnn : 0 ≤ |s - t| ^ q * Real.exp (min σ₁ σ₂ * as * |s - t|) *
            (PF.five (β s) hβs).augYNorm C.M ((PF.five (β s) hβs).splitKernel (s - t)
              ((R10.toLpOU as (fun x => (Gu t x : ℂ)), R10.toLpOU as (fun x => (Gv t x : ℂ))), 0)) :=
          mul_nonneg (by positivity) (R10.y0C2Norm_nonneg _ _ _ _ _)
        rw [Real.norm_of_nonneg hnn]; exact hpt_Y t)
    have hIX : IntegrableOn (fun t => |s - t| ^ q * Real.exp (min σ₁ σ₂ * as * |s - t|) *
        ‖((PF.five (β s) hβs).splitKernel (s - t)
          ((R10.toLpOU as (fun x => (Gu t x : ℂ)), R10.toLpOU as (fun x => (Gv t x : ℂ))), 0)).1‖) E := by
      have hm : AEStronglyMeasurable (fun t => Real.exp ((min σ₁ σ₂ - σ₁) * as * |s - t|) *
          (|s - t| ^ q * Real.exp (σ₁ * as * |s - t|) *
          ‖((PF.five (β s) hβs).splitKernel (s - t)
            ((R10.toLpOU as (fun x => (Gu t x : ℂ)), R10.toLpOU as (fun x => (Gv t x : ℂ))), 0)).1‖)) (volume.restrict E) :=
        hratio_m.mul hIX1.aestronglyMeasurable
      have hm' : AEStronglyMeasurable (fun t => |s - t| ^ q * Real.exp (min σ₁ σ₂ * as * |s - t|) *
          ‖((PF.five (β s) hβs).splitKernel (s - t)
            ((R10.toLpOU as (fun x => (Gu t x : ℂ)), R10.toLpOU as (fun x => (Gv t x : ℂ))), 0)).1‖) (volume.restrict E) :=
        hm.congr (ae_of_all _ fun t => by
          have he : Real.exp ((min σ₁ σ₂ - σ₁) * as * |s - t|) * Real.exp (σ₁ * as * |s - t|) =
              Real.exp (min σ₁ σ₂ * as * |s - t|) := by rw [← Real.exp_add]; congr 1; ring
          linear_combination |s - t| ^ q * ‖((PF.five (β s) hβs).splitKernel (s - t)
            ((R10.toLpOU as (fun x => (Gu t x : ℂ)), R10.toLpOU as (fun x => (Gv t x : ℂ))), 0)).1‖ * he)
      exact hIX1.mono' hm' (ae_of_all _ fun t => by
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]; exact hpt_X t)
    have hNq_le : Nq₁.eval as ≤ (Nq₁.add Nq₂).eval as := by
      rw [PosPoly.eval_add]; linarith only [Nq₂.eval_nonneg has0.le]
    have hNqJ_le : NqJ₁.eval as ≤ (NqJ₁.add NqJ₂).eval as := by
      rw [PosPoly.eval_add]; linarith only [NqJ₂.eval_nonneg has0.le]
    refine ⟨hIY, hIX, ?_, ?_, ?_⟩
    · exact (setIntegral_mono_on hIY hIY1 hE_m (fun t _ => hpt_Y t)).trans
        (hbY1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hNq_le hAs0.le) (by positivity)))
    · exact (setIntegral_mono_on hIX hIX1 hE_m (fun t _ => hpt_X t)).trans
        (hbX1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hNq_le hAs0.le) (by positivity)))
    · exact (setIntegral_mono_ae_restrict (hIY.add hIX |>.mono_set inter_subset_left)
        (hIY1.add hIX1 |>.mono_set inter_subset_left) (ae_of_all _ fun t => add_le_add (hpt_Y t) (hpt_X t))).trans
        (hbF1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hNqJ_le hAs0.le) (by positivity)))
  · intro h_fn hh hBds E hE_m hE_sub s hs hβs
    obtain ⟨hI2, hb2, hbF2⟩ := h2 s₀ s₁ β Afn hβ2 hpath h_fn hh hBds E hE_m hE_sub s hs hβs
    set as := refA ν (β s)
    set Ps := refP ν (β s)
    have has0 : 0 < as := (hpath.2.2.1 s hs).2.1
    have hPs0 : 0 < Ps := Pstar_pos has0
    have hAs0 : 0 < Afn as := (hpath.2.2.1 s hs).2.2
    have hexp_le : ∀ t : ℝ, Real.exp (min σ₁ σ₂ * as * |s - t|) ≤ Real.exp (σ₂ * as * |s - t|) := fun t =>
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _) has0.le) (abs_nonneg _))
    have hratio_m : AEStronglyMeasurable (fun t => Real.exp ((min σ₁ σ₂ - σ₂) * as * |s - t|)) (volume.restrict E) :=
      (by fun_prop : Continuous fun t : ℝ => Real.exp ((min σ₁ σ₂ - σ₂) * as * |s - t|)).aestronglyMeasurable
    have hpt : ∀ t : ℝ, |s - t| ^ q * Real.exp (min σ₁ σ₂ * as * |s - t|) *
        ((PF.five (β s) hβs).augYNorm C.M ((PF.five (β s) hβs).splitKernel (s - t)
          ((R10.toLpOU as (fun x => (-(√(profEvalE ν (β t) x) * h_fn t x) : ℂ)),
            R10.toLpOU as (fun x => (ν⁻¹ * √(profEvalE ν (β t) x) * h_fn t x : ℂ))), 0)) +
          ‖((PF.five (β s) hβs).splitKernel (s - t)
            ((R10.toLpOU as (fun x => (-(√(profEvalE ν (β t) x) * h_fn t x) : ℂ)),
              R10.toLpOU as (fun x => (ν⁻¹ * √(profEvalE ν (β t) x) * h_fn t x : ℂ))), 0)).1‖) ≤
        |s - t| ^ q * Real.exp (σ₂ * as * |s - t|) *
        ((PF.five (β s) hβs).augYNorm C.M ((PF.five (β s) hβs).splitKernel (s - t)
          ((R10.toLpOU as (fun x => (-(√(profEvalE ν (β t) x) * h_fn t x) : ℂ)),
            R10.toLpOU as (fun x => (ν⁻¹ * √(profEvalE ν (β t) x) * h_fn t x : ℂ))), 0)) +
          ‖((PF.five (β s) hβs).splitKernel (s - t)
            ((R10.toLpOU as (fun x => (-(√(profEvalE ν (β t) x) * h_fn t x) : ℂ)),
              R10.toLpOU as (fun x => (ν⁻¹ * √(profEvalE ν (β t) x) * h_fn t x : ℂ))), 0)).1‖) := fun t =>
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hexp_le t) (pow_nonneg (abs_nonneg _) q))
        (add_nonneg (R10.y0C2Norm_nonneg _ _ _ _ _) (norm_nonneg _))
    dsimp only at hI2 hb2 hbF2
    have hI2' : IntegrableOn (fun t => |s - t| ^ q * Real.exp (σ₂ * as * |s - t|) *
        ((PF.five (β s) hβs).augYNorm C.M ((PF.five (β s) hβs).splitKernel (s - t)
          ((R10.toLpOU as (fun x => (-(√(profEvalE ν (β t) x) * h_fn t x) : ℂ)),
            R10.toLpOU as (fun x => (ν⁻¹ * √(profEvalE ν (β t) x) * h_fn t x : ℂ))), 0)) +
          ‖((PF.five (β s) hβs).splitKernel (s - t)
            ((R10.toLpOU as (fun x => (-(√(profEvalE ν (β t) x) * h_fn t x) : ℂ)),
              R10.toLpOU as (fun x => (ν⁻¹ * √(profEvalE ν (β t) x) * h_fn t x : ℂ))), 0)).1‖)) E := hI2
    have hI : IntegrableOn (fun t => |s - t| ^ q * Real.exp (min σ₁ σ₂ * as * |s - t|) *
        ((PF.five (β s) hβs).augYNorm C.M ((PF.five (β s) hβs).splitKernel (s - t)
          ((R10.toLpOU as (fun x => (-(√(profEvalE ν (β t) x) * h_fn t x) : ℂ)),
            R10.toLpOU as (fun x => (ν⁻¹ * √(profEvalE ν (β t) x) * h_fn t x : ℂ))), 0)) +
          ‖((PF.five (β s) hβs).splitKernel (s - t)
            ((R10.toLpOU as (fun x => (-(√(profEvalE ν (β t) x) * h_fn t x) : ℂ)),
              R10.toLpOU as (fun x => (ν⁻¹ * √(profEvalE ν (β t) x) * h_fn t x : ℂ))), 0)).1‖)) E := by
      have hm : AEStronglyMeasurable (fun t => |s - t| ^ q * Real.exp (min σ₁ σ₂ * as * |s - t|) *
          ((PF.five (β s) hβs).augYNorm C.M ((PF.five (β s) hβs).splitKernel (s - t)
            ((R10.toLpOU as (fun x => (-(√(profEvalE ν (β t) x) * h_fn t x) : ℂ)),
              R10.toLpOU as (fun x => (ν⁻¹ * √(profEvalE ν (β t) x) * h_fn t x : ℂ))), 0)) +
            ‖((PF.five (β s) hβs).splitKernel (s - t)
              ((R10.toLpOU as (fun x => (-(√(profEvalE ν (β t) x) * h_fn t x) : ℂ)),
                R10.toLpOU as (fun x => (ν⁻¹ * √(profEvalE ν (β t) x) * h_fn t x : ℂ))), 0)).1‖))
          (volume.restrict E) := (hratio_m.mul hI2'.aestronglyMeasurable).congr (ae_of_all _ fun t => by
        simp only [Pi.mul_apply]
        have he : Real.exp ((min σ₁ σ₂ - σ₂) * as * |s - t|) * Real.exp (σ₂ * as * |s - t|) =
            Real.exp (min σ₁ σ₂ * as * |s - t|) := by rw [← Real.exp_add]; congr 1; ring
        linear_combination |s - t| ^ q * ((PF.five (β s) hβs).augYNorm C.M ((PF.five (β s) hβs).splitKernel (s - t)
          ((R10.toLpOU as (fun x => (-(√(profEvalE ν (β t) x) * h_fn t x) : ℂ)),
            R10.toLpOU as (fun x => (ν⁻¹ * √(profEvalE ν (β t) x) * h_fn t x : ℂ))), 0)) +
          ‖((PF.five (β s) hβs).splitKernel (s - t)
            ((R10.toLpOU as (fun x => (-(√(profEvalE ν (β t) x) * h_fn t x) : ℂ)),
              R10.toLpOU as (fun x => (ν⁻¹ * √(profEvalE ν (β t) x) * h_fn t x : ℂ))), 0)).1‖) * he)
      exact hI2'.mono' hm (ae_of_all _ fun t => by
        have hnn : 0 ≤ |s - t| ^ q * Real.exp (min σ₁ σ₂ * as * |s - t|) *
            ((PF.five (β s) hβs).augYNorm C.M ((PF.five (β s) hβs).splitKernel (s - t)
              ((R10.toLpOU as (fun x => (-(√(profEvalE ν (β t) x) * h_fn t x) : ℂ)),
                R10.toLpOU as (fun x => (ν⁻¹ * √(profEvalE ν (β t) x) * h_fn t x : ℂ))), 0)) +
              ‖((PF.five (β s) hβs).splitKernel (s - t)
                ((R10.toLpOU as (fun x => (-(√(profEvalE ν (β t) x) * h_fn t x) : ℂ)),
                  R10.toLpOU as (fun x => (ν⁻¹ * √(profEvalE ν (β t) x) * h_fn t x : ℂ))), 0)).1‖) :=
          mul_nonneg (by positivity) (add_nonneg (R10.y0C2Norm_nonneg _ _ _ _ _) (norm_nonneg _))
        rw [Real.norm_of_nonneg hnn]; exact hpt t)
    have hNq_le : Nq₂.eval as ≤ (Nq₁.add Nq₂).eval as := by
      rw [PosPoly.eval_add]; linarith only [Nq₁.eval_nonneg has0.le]
    have hNqJ_le : NqJ₂.eval as ≤ (NqJ₁.add NqJ₂).eval as := by
      rw [PosPoly.eval_add]; linarith only [NqJ₁.eval_nonneg has0.le]
    refine ⟨hI, ?_, ?_⟩
    · exact (setIntegral_mono_on hI hI2 hE_m (fun t _ => hpt t)).trans
        (hb2.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hNq_le hAs0.le) (by positivity)))
    · exact (setIntegral_mono_ae_restrict (hI.mono_set inter_subset_left) (hI2.mono_set inter_subset_left)
        (ae_of_all _ hpt)).trans
        (hbF2.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hNqJ_le hAs0.le) (by positivity)))

/-- **Proof of `#21 trajsourcev6:theorem` (`trajsourcev6_theorem_statement''`, `k = 2` specialization).** -/
theorem trajsourcev6_theorem_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData)
    (hKer : Need.allpairv4_kernel PF C) :
    trajsourcev6_theorem_statement'' PF ρ C := by
  intro hρ Cv CA Mexp m N hCv hCA hMexp
  obtain ⟨σ, βstar, hσ, hβ, hgen⟩ := trajsourcev6_theorem_gen_of PF ρ C hKer hρ 2 Cv CA Mexp m N (by norm_num) hCv hCA hMexp
  refine ⟨σ, βstar, hσ, hβ, fun q J' hJ' => ?_⟩
  obtain ⟨Nq, NqJ, hspec⟩ := hgen q J' hJ'
  exact ⟨Nq, NqJ, fun s₀ s₁ β Afn hβ_ge hpath => hspec s₀ s₁ β Afn hβ_ge (Dyn.V.IsSlowPathOn.toPow2 hpath)⟩

/-! ### 4. `#22 trajsourcev6:difference` (general `k ≥ 0` and `k = 2` specialization) -/

/-- **General `k ≥ 0` Corollary `trajsourcev6:difference` (paper line 25202 + Track EVIIA note).**
Adds the missing `2 ≤ ρ` and joint measurability of `dilOp (Wu t)` and `dilOp (Wv t)`
(paper L25088: "All input functions are jointly measurable"), and generalizes `a^2` to `a^k`
(`0 ≤ k`) so chart trajectories with `k = 1 + pExp ρ` match directly. -/
def trajsourcev6_difference_gen_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) : Prop :=
  2 ≤ ρ →
  ∀ (k Cv : ℝ) (M₀ N : PosPoly), 0 ≤ k → 0 < Cv →
    ∃ (K σ βstar : ℝ), 0 < K ∧ 0 < σ ∧ βmin ≤ βstar ∧
      ∀ q : ℕ, ∃ Nq : PosPoly,
        ∀ (s₀ s₁ : ℝ) (β : ℝ → ℝ) (Wu Wv : ℝ → ℝ → ℝ),
          s₀ < s₁ →
          ContinuousOn β (Icc s₀ s₁) →
          (∀ t ∈ Icc s₀ s₁, βstar ≤ β t) →
          (∀ t ∈ Icc s₀ s₁, DifferentiableWithinAt ℝ (fun r => refA ν (β r)) (Icc s₀ s₁) t ∧
            |derivWithin (fun r => refA ν (β r)) (Icc s₀ s₁) t| ≤
              Cv * (refA ν (β t)) ^ k * (refP ν (β t)) ^ (-pExp ρ)) →
          Measurable (Function.uncurry Wu) →
          Measurable (Function.uncurry Wv) →
          Measurable (Function.uncurry (fun t => dilOp (Wu t))) →
          Measurable (Function.uncurry (fun t => dilOp (Wv t))) →
          (∀ t ∈ Icc s₀ s₁,
            let at' := refA ν (β t)
            let Pt := refP ν (β t)
            let Et := profEvalE ν (β t)
            let Δt := deltaScale M₀ ρ at' (β t)
            let DWu := dilOp (Wu t)
            let DWv := dilOp (Wv t)
            stripSupFn Pt K (Wu t) (Wv t) + xNorm at' (fun x => √(Et x) * Wu t x) ≤
              N.eval at' * Δt ∧
            (∀ x ≥ 0, |Wu t x| + |Wv t x| ≤ N.eval at' * Pt * Δt * (1 + x) ^ 2) ∧
            prepFnNorm at' Pt C.H C.Jsp C.Kin (fun x => DWu x / (Pt * Δt))
              (fun x => DWv x / (Pt * Δt)) ≤ N.eval at' ∧
            (∀ x ≥ 0, |DWu x| + |DWv x| ≤ N.eval at' * Pt * Δt * (1 + x) ^ 4)) →
          ∀ s ∈ Icc s₀ s₁, ∀ hβs : βmin ≤ β s,
            let as := refA ν (β s)
            let Ps := refP ν (β s)
            let μs := refMu ν (β s)
            let Es := profEvalE ν (β s)
            let fs := profF ν (β s)
            let Δs := deltaScale M₀ ρ as (β s)
            let Ss := PF.five (β s) hβs
            let outOf := fun t =>
              let at' := refA ν (β t)
              let μt := refMu ν (β t)
              let Et := profEvalE ν (β t)
              let ft := profF ν (β t)
              let dU := fun x => (at' - as) * dilOp (Wu t) x + (μt - μs) * Wu t x -
                ((Et x - Es x) * Wu t x + (Et x * ft x - Es x * fs x) * Wv t x)
              let dV := fun x => (at' - as) * dilOp (Wv t) x +
                ν⁻¹ * ((Et x - Es x) * Wu t x + (Et x * ft x - Es x * fs x) * Wv t x)
              let src : H2Space as :=
                (R10.toLpOU as (fun x => (dU x : ℂ)), R10.toLpOU as (fun x => (dV x : ℂ)))
              Ss.splitKernel (s - t) (src, 0)
            let intY := fun t => |s - t| ^ q * Real.exp (σ * as * |s - t|) * Ss.augYNorm C.M (outOf t)
            let intX := fun t => |s - t| ^ q * Real.exp (σ * as * |s - t|) * ‖(outOf t).1‖
            IntegrableOn intY (Icc s₀ s₁) ∧ IntegrableOn intX (Icc s₀ s₁) ∧
            -- `(trajsourcev6:differenceY)`
            (∫ t in Icc s₀ s₁, intY t) ≤
              (Nq.eval as * Δs / as ^ (q + 1)) * (Ps ^ (-pExp ρ) + μs * Ps ^ (2 - pExp ρ)) ∧
            -- `(trajsourcev6:differenceX)`
            (∫ t in Icc s₀ s₁, intX t) ≤
              (Nq.eval as * Δs / as ^ (q + 1)) * (Ps ^ (1 - pExp ρ) + μs * Ps ^ (2 - pExp ρ))

/-- **Repaired `#22 trajsourcev6:difference` (`k = 2`, adding `2 ≤ ρ` and joint measurability
of `dilOp (Wu t)` and `dilOp (Wv t)`).** -/
def trajsourcev6_difference_statement'' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) : Prop :=
  2 ≤ ρ →
  ∀ (Cv : ℝ) (M₀ N : PosPoly), 0 < Cv →
    ∃ (K σ βstar : ℝ), 0 < K ∧ 0 < σ ∧ βmin ≤ βstar ∧
      ∀ q : ℕ, ∃ Nq : PosPoly,
        ∀ (s₀ s₁ : ℝ) (β : ℝ → ℝ) (Wu Wv : ℝ → ℝ → ℝ),
          s₀ < s₁ →
          ContinuousOn β (Icc s₀ s₁) →
          (∀ t ∈ Icc s₀ s₁, βstar ≤ β t) →
          (∀ t ∈ Icc s₀ s₁, DifferentiableWithinAt ℝ (fun r => refA ν (β r)) (Icc s₀ s₁) t ∧
            |derivWithin (fun r => refA ν (β r)) (Icc s₀ s₁) t| ≤
              Cv * (refA ν (β t)) ^ 2 * (refP ν (β t)) ^ (-pExp ρ)) →
          Measurable (Function.uncurry Wu) →
          Measurable (Function.uncurry Wv) →
          Measurable (Function.uncurry (fun t => dilOp (Wu t))) →
          Measurable (Function.uncurry (fun t => dilOp (Wv t))) →
          (∀ t ∈ Icc s₀ s₁,
            let at' := refA ν (β t)
            let Pt := refP ν (β t)
            let Et := profEvalE ν (β t)
            let Δt := deltaScale M₀ ρ at' (β t)
            let DWu := dilOp (Wu t)
            let DWv := dilOp (Wv t)
            stripSupFn Pt K (Wu t) (Wv t) + xNorm at' (fun x => √(Et x) * Wu t x) ≤
              N.eval at' * Δt ∧
            (∀ x ≥ 0, |Wu t x| + |Wv t x| ≤ N.eval at' * Pt * Δt * (1 + x) ^ 2) ∧
            prepFnNorm at' Pt C.H C.Jsp C.Kin (fun x => DWu x / (Pt * Δt))
              (fun x => DWv x / (Pt * Δt)) ≤ N.eval at' ∧
            (∀ x ≥ 0, |DWu x| + |DWv x| ≤ N.eval at' * Pt * Δt * (1 + x) ^ 4)) →
          ∀ s ∈ Icc s₀ s₁, ∀ hβs : βmin ≤ β s,
            let as := refA ν (β s)
            let Ps := refP ν (β s)
            let μs := refMu ν (β s)
            let Es := profEvalE ν (β s)
            let fs := profF ν (β s)
            let Δs := deltaScale M₀ ρ as (β s)
            let Ss := PF.five (β s) hβs
            let outOf := fun t =>
              let at' := refA ν (β t)
              let μt := refMu ν (β t)
              let Et := profEvalE ν (β t)
              let ft := profF ν (β t)
              let dU := fun x => (at' - as) * dilOp (Wu t) x + (μt - μs) * Wu t x -
                ((Et x - Es x) * Wu t x + (Et x * ft x - Es x * fs x) * Wv t x)
              let dV := fun x => (at' - as) * dilOp (Wv t) x +
                ν⁻¹ * ((Et x - Es x) * Wu t x + (Et x * ft x - Es x * fs x) * Wv t x)
              let src : H2Space as :=
                (R10.toLpOU as (fun x => (dU x : ℂ)), R10.toLpOU as (fun x => (dV x : ℂ)))
              Ss.splitKernel (s - t) (src, 0)
            let intY := fun t => |s - t| ^ q * Real.exp (σ * as * |s - t|) * Ss.augYNorm C.M (outOf t)
            let intX := fun t => |s - t| ^ q * Real.exp (σ * as * |s - t|) * ‖(outOf t).1‖
            IntegrableOn intY (Icc s₀ s₁) ∧ IntegrableOn intX (Icc s₀ s₁) ∧
            (∫ t in Icc s₀ s₁, intY t) ≤
              (Nq.eval as * Δs / as ^ (q + 1)) * (Ps ^ (-pExp ρ) + μs * Ps ^ (2 - pExp ρ)) ∧
            (∫ t in Icc s₀ s₁, intX t) ≤
              (Nq.eval as * Δs / as ^ (q + 1)) * (Ps ^ (1 - pExp ρ) + μs * Ps ^ (2 - pExp ρ))

set_option maxHeartbeats 1200000 in
/-- **Proof of general `k ≥ 0` `#22 trajsourcev6:difference`** from `Need.allpairv4_kernel PF C`
(internally discharging `#6 reactbridgev5:near` via `Dyn.V.reactbridgev5_near_of` and `#17` via
`filteredprepv6_nearby_proved`). -/
theorem trajsourcev6_difference_gen_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData)
    (hKer : Need.allpairv4_kernel PF C) :
    trajsourcev6_difference_gen_statement PF ρ C := by
  intro hρ k Cv M₀ N hk hCv
  have hν1 : 1 / 2 ≤ ν := PF.hν1
  have hν2 : ν < 1 := PF.hν2
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith only [hν1]
  have hp1 : 1 < pExp ρ := Dyn.V.one_lt_pExp_of_ge_two hρ
  have hp0 : 0 < pExp ρ := by linarith only [hp1]
  have hpm1 : 0 < pExp ρ - 1 := by linarith only [hp1]
  -- Unpack frozen-kernel interface, `#6 reactbridgev5:near` at `H = 1`, and `#17 filteredprepv6:nearby`
  obtain ⟨cKer, βKer, Nprep, Nburn, Nord, hcKer, hβKer_min, hKer_spec⟩ := hKer
  obtain ⟨K₁, N₁, βNear, hK₁_pos, _, hNear6⟩ := Dyn.V.reactbridgev5_near_of ν hν1 hν2 1 one_pos
  obtain ⟨Nout17, β17, _, hNear17_q, _⟩ := filteredprepv6_nearby_proved ν C hν1 hν2 2 N (by norm_num)
  obtain ⟨_, hNear17⟩ := hNear17_q 0
  -- Snapshot profile bounds & envelope constants
  obtain ⟨βS, hβS, hS⟩ := Dyn.V.ref_scale_bounds
  obtain ⟨βA, hβA, hLip⟩ := Dyn.V.refA_log_lip
  obtain ⟨βMu, hβMu, hMuDiff⟩ := refMu_near_diff
  obtain ⟨βEg, hβEg, hEglob⟩ := profEvalE_global_le
  obtain ⟨βF, hβF, hFu⟩ := Dyn.V.profF_global_upper
  obtain ⟨βAs, hProf_m⟩ := profF_and_E_joint_ind_meas hν
  obtain ⟨βsm, hβsm, hsm⟩ := Dyn.V.prof_physODE_and_smooth
  obtain ⟨Cm2, hCm2_pos, hEnv2⟩ := x2Norm_le_of_poly_env (m := 2)
  obtain ⟨Cm4, hCm4_pos, hEnv4⟩ := x2Norm_le_of_poly_env (m := 4)
  obtain ⟨Cpr2, hCpr2_nn, hPhys2⟩ := physical_reserve_norm (m := (2 : ℝ)) (by norm_num)
  obtain ⟨CN, hCN_pos, hN_le⟩ := posPoly_le_const_oneAddPow N
  obtain ⟨CM₀, hCM₀_pos, hM₀_le⟩ := posPoly_le_const_oneAddPow M₀
  set cM₀ : ℝ := M₀.coeff 0
  have hcM₀_pos : 0 < cM₀ := M₀.pos_zero
  -- Exponential absorption in `#6 reactbridgev5:near`: `N₁(as) * Ps * δ ≤ (cKer / 4) * as * |s - t|`
  set kN : ℕ := ⌈k⌉₊
  set Cvel : ℝ := Cv * (2 : ℝ) ^ (pExp ρ + k)
  have hCvel_pos : 0 < Cvel := by positivity
  set Cδ : ℝ := (10 / 19 : ℝ) * Cvel
  have hCδ_pos : 0 < Cδ := by positivity
  obtain ⟨Qexp, hQexp_eval⟩ : ∃ P : PosPoly, ∀ a, P.eval a = N₁.eval a * (Cδ * (1 + a) ^ kN) :=
    ⟨N₁.mul (PosPoly.oneAddPow Cδ hCδ_pos kN), fun a => by rw [PosPoly.eval_mul, PosPoly.eval_oneAddPow]⟩
  obtain ⟨βexp, hβexp, hexp_small⟩ := Dyn.V.posPoly_refA_mul_rpow_neg_le Qexp hpm1 (show 0 < cKer / 4 by positivity)
  -- Strip inclusion `stripSet Pt K₁ ⊆ Icc 0 2` (for `BddAbove` of `|Wv|` on `stripSet Pt K₁`)
  obtain ⟨Qst, hQst_eval⟩ : ∃ P : PosPoly, ∀ a, P.eval a = |innerC0| + 1 + 3 * K₁ * a :=
    ⟨PosPoly.linear (|innerC0| + 1) (3 * K₁) (by positivity) (by positivity),
      fun a => by simp only [PosPoly.eval_linear]⟩
  obtain ⟨βst, hβst, hst_small⟩ := Dyn.V.posPoly_refA_mul_rpow_neg_le Qst one_pos (show (0 : ℝ) < 1 / 2 by norm_num)
  set σ : ℝ := cKer / 4
  have hσ_pos : 0 < σ := by positivity
  set β_lo1 := max (max (max βKer βNear) (max β17 βS)) (max (max βA βMu) (max βEg βF))
  set β_lo2 := max (max βAs βsm) (max βexp (max βst (10 ^ 8)))
  set βstar : ℝ := max β_lo1 β_lo2
  have hβstar_min : βmin ≤ βstar :=
    hβKer_min.trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
      (le_trans (le_max_left _ _) (le_max_left _ _)))
  refine ⟨K₁, σ, βstar, hK₁_pos, hσ_pos, hβstar_min, ?_⟩
  intro q
  -- Constants for the 3 nearby terms and the separated tail (`J_far = pExp ρ + 2`)
  set J_far : ℝ := pExp ρ + 2
  set d_sep : ℝ := (N.deg : ℝ) + (M₀.deg : ℝ) + 4
  set D_sep : ℝ := pExp ρ + 4
  obtain ⟨C_J, hCJ_pos, hAbs_J⟩ := Dyn.V.slowPath_far_absorption_const (p := pExp ρ) (k := k) (Cv := Cv)
    (η := cKer / 2) (D := D_sep) (d := d_sep) (J' := J_far)
    hp0 hk hCv (by positivity) (by positivity) (by positivity) (by positivity)
  set CΔ_near : ℝ := (CM₀ * (2 : ℝ) ^ M₀.deg / cM₀) * Real.exp (pExp ρ - 1)
  have hCΔn_pos : 0 < CΔ_near := by positivity
  set C1 : ℝ := 2 * Cvel * CΔ_near
  set C2 : ℝ := 18 * Real.exp 5 * Cvel * Cm2 * CN * (2 : ℝ) ^ N.deg * CΔ_near
  set C3 : ℝ := Cδ * (1 + Cpr2) * CN * (2 : ℝ) ^ N.deg * CΔ_near
  set Csep : ℝ := 200 * (Cm4 + 1) * CN * (CM₀ / cM₀)
  have hC1_pos : 0 < C1 := by positivity
  have hC2_pos : 0 < C2 := by positivity
  have hC3_pos : 0 < C3 := by positivity
  have hCsep_pos : 0 < Csep := by positivity
  -- Build `Nq : PosPoly` dominating all 4 contributions
  set P_t1 : PosPoly := ((PosPoly.oneAddPow C1 hC1_pos (kN + M₀.deg)).mul Nout17).mul (Nprep (q + 1))
  set P_t2 : PosPoly := (PosPoly.oneAddPow C2 hC2_pos (kN + N.deg + M₀.deg)).mul (Nord (q + 1))
  set P_t3 : PosPoly := ((PosPoly.oneAddPow C3 hC3_pos (kN + N.deg + M₀.deg)).mul N₁).mul (Nburn (q + 1))
  set P_far : PosPoly := (Nord q).smulPos (Csep * C_J) (by positivity)
  set Nq : PosPoly := ((P_t1.add P_t2).add P_t3).add P_far
  refine ⟨Nq, ?_⟩
  intro s₀ s₁ β Wu Wv hs₀₁ hβ_cont hβ_ge hderiv hWu_m hWv_m hDWu_m hDWv_m hBds s hs hβs
  -- Unpack threshold inequalities
  have hβ_all : ∀ t ∈ Icc s₀ s₁,
      βKer ≤ β t ∧ βNear ≤ β t ∧ β17 ≤ β t ∧ βS ≤ β t ∧ βA ≤ β t ∧ βMu ≤ β t ∧
      βEg ≤ β t ∧ βF ≤ β t ∧ βAs ≤ β t ∧ βsm ≤ β t ∧ βexp ≤ β t ∧ βst ≤ β t ∧ (10 ^ 8 : ℝ) ≤ β t := by
    intro t ht
    have hb := hβ_ge t ht
    have h1 : β_lo1 ≤ β t := (le_max_left _ _).trans hb
    have h2 : β_lo2 ≤ β t := (le_max_right _ _).trans hb
    have h11 := (le_max_left _ _).trans h1
    have h12 := (le_max_right _ _).trans h1
    have h21 := (le_max_left _ _).trans h2
    have h22 := (le_max_right _ _).trans h2
    exact ⟨(le_max_left _ _).trans ((le_max_left _ _).trans h11),
      (le_max_right _ _).trans ((le_max_left _ _).trans h11),
      (le_max_left _ _).trans ((le_max_right _ _).trans h11),
      (le_max_right _ _).trans ((le_max_right _ _).trans h11),
      (le_max_left _ _).trans ((le_max_left _ _).trans h12),
      (le_max_right _ _).trans ((le_max_left _ _).trans h12),
      (le_max_left _ _).trans ((le_max_right _ _).trans h12),
      (le_max_right _ _).trans ((le_max_right _ _).trans h12),
      (le_max_left _ _).trans h21,
      (le_max_right _ _).trans h21,
      (le_max_left _ _).trans h22,
      (le_max_left _ _).trans ((le_max_right _ _).trans h22),
      (le_max_right _ _).trans ((le_max_right _ _).trans h22)⟩
  -- Build `IsSlowPathOnPow ν ρ k Cv 0 β (fun _ => 1) s₀ s₁`
  have hpath1 : Dyn.V.IsSlowPathOnPow ν ρ k Cv 0 β (fun _ => 1) s₀ s₁ := by
    refine ⟨hs₀₁, hβ_cont, fun t ht => ?_, hderiv, contDiffOn_const, ?_⟩
    · have ha50 : 50000 ≤ refA ν (β t) := (hS ν hν (β t) (hβ_all t ht).2.2.2.1).1
      exact ⟨by linarith only [(hβ_all t ht).2.2.2.2.2.2.2.2.2.2.2.2], by linarith only [ha50], one_pos⟩
    · intro a ha
      have hd0 : derivWithin (fun _ : ℝ => (1 : ℝ)) (Ici 1) a = 0 :=
        (hasDerivAt_const a (1 : ℝ)).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 1 a ha)
      exact ⟨one_pos, by rw [hd0, zero_div, abs_zero]⟩
  set as := refA ν (β s)
  set Ps := refP ν (β s)
  set μs := refMu ν (β s)
  set Es := profEvalE ν (β s)
  set fs := profF ν (β s)
  set Δs := deltaScale M₀ ρ as (β s)
  let Ds := PF.coupled (β s) hβs
  let Ss := PF.five (β s) hβs
  have hsc_s := hS ν hν (β s) (hβ_all s hs).2.2.2.1
  have has50 : 50000 ≤ as := hsc_s.1
  have has_pos : 0 < as := by linarith only [has50]
  have hβs8 : (10 ^ 8 : ℝ) ≤ β s := (hβ_all s hs).2.2.2.2.2.2.2.2.2.2.2.2
  have hβs_pos : 0 < β s := by linarith only [hβs8]
  have hPs8 : 10 ^ 8 ≤ Ps := hβs8.trans hsc_s.2.2.2.2.2.1
  have hPs_pos : 0 < Ps := by linarith only [hPs8]
  have hμs_pos : 0 < μs := (hFu ν hν (β s) (hβ_all s hs).2.2.2.2.2.2.2.1).2.2.1
  have hM₀s_ge : cM₀ ≤ M₀.eval as := by
    have h0 : 0 ∈ Finset.range (M₀.deg + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
    have := Finset.single_le_sum (fun j _ => mul_nonneg (M₀.nonneg j) (pow_nonneg has_pos.le j)) h0
    unfold PosPoly.eval cM₀
    simpa only [pow_zero, mul_one] using this
  have hΔs_pos : 0 < Δs := mul_pos (lt_of_lt_of_le hcM₀_pos hM₀s_ge) (Real.rpow_pos_of_pos hβs_pos _)
  obtain ⟨KprepY, KprepX, Kburn, Kord, hK_nn, hK_prep, hK_burn, hK_ord, hK_dom,
    hM_prepY, hM_prepX, hM_burn, hM_ord, hK_meas⟩ := hKer_spec (β s) hβs (hβ_all s hs).1
  -- Define the 3 component fields and total `(dU, dV)`
  set rFn : ℝ → ℝ → ℝ := fun t x =>
    (profEvalE ν (β t) x - Es x) * Wu t x + (profEvalE ν (β t) x * profF ν (β t) x - Es x * fs x) * Wv t x
  set d1U : ℝ → ℝ → ℝ := fun t x => (refA ν (β t) - as) * dilOp (Wu t) x
  set d1V : ℝ → ℝ → ℝ := fun t x => (refA ν (β t) - as) * dilOp (Wv t) x
  set d2U : ℝ → ℝ → ℝ := fun t x => (refMu ν (β t) - μs) * Wu t x
  set d2V : ℝ → ℝ → ℝ := fun _ _ => 0
  set d3U : ℝ → ℝ → ℝ := fun t x => -(rFn t x)
  set d3V : ℝ → ℝ → ℝ := fun t x => ν⁻¹ * rFn t x
  set dU : ℝ → ℝ → ℝ := fun t x => (refA ν (β t) - as) * dilOp (Wu t) x + (refMu ν (β t) - μs) * Wu t x - rFn t x
  set dV : ℝ → ℝ → ℝ := fun t x => (refA ν (β t) - as) * dilOp (Wv t) x + ν⁻¹ * rFn t x
  set outOf := fun t =>
    let src : H2Space as :=
      (R10.toLpOU as (fun x => (dU t x : ℂ)), R10.toLpOU as (fun x => (dV t x : ℂ)))
    Ss.splitKernel (s - t) (src, 0)
  set intY := fun t => |s - t| ^ q * Real.exp (σ * as * |s - t|) * Ss.augYNorm C.M (outOf t)
  set intX := fun t => |s - t| ^ q * Real.exp (σ * as * |s - t|) * ‖(outOf t).1‖
  -- Helper: `Δt / Δs` bounds for nearby (`|at' - as| ≤ 1`) and global (`A = max as at'`)
  have hΔ_near : ∀ t ∈ Icc s₀ s₁, |refA ν (β t) - as| ≤ 1 →
      deltaScale M₀ ρ (refA ν (β t)) (β t) ≤ CΔ_near * (1 + as) ^ M₀.deg * Δs := by
    intro t ht hnear
    set at' := refA ν (β t)
    have hsc_t := hS ν hν (β t) (hβ_all t ht).2.2.2.1
    have hβt_pos : 0 < β t := by linarith only [(hβ_all t ht).2.2.2.2.2.2.2.2.2.2.2.2]
    have hM₀_rat : M₀.eval at' ≤ (CM₀ * (2 : ℝ) ^ M₀.deg / cM₀) * (1 + as) ^ M₀.deg * M₀.eval as := by
      have h1 : M₀.eval at' ≤ CM₀ * (2 : ℝ) ^ M₀.deg * (1 + as) ^ M₀.deg := by
        have h2 := hM₀_le at' (by linarith only [hsc_t.1])
        have h3 : 1 + at' ≤ 2 * (1 + as) := by linarith only [(abs_le.mp hnear).2, has50]
        calc M₀.eval at' ≤ CM₀ * (1 + at') ^ M₀.deg := h2
          _ ≤ CM₀ * (2 * (1 + as)) ^ M₀.deg := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [hsc_t.1]) h3 _) hCM₀_pos.le
          _ = CM₀ * (2 : ℝ) ^ M₀.deg * (1 + as) ^ M₀.deg := by rw [mul_pow]; ring
      have hdiv : 1 ≤ M₀.eval as / cM₀ := (one_le_div hcM₀_pos).mpr hM₀s_ge
      calc M₀.eval at' ≤ CM₀ * (2 : ℝ) ^ M₀.deg * (1 + as) ^ M₀.deg * (M₀.eval as / cM₀) :=
            le_mul_of_one_le_right (by positivity) hdiv |> le_trans h1
        _ = (CM₀ * (2 : ℝ) ^ M₀.deg / cM₀) * (1 + as) ^ M₀.deg * M₀.eval as := by ring
    have hβ_rat : (β t) ^ (1 - pExp ρ) ≤ Real.exp (pExp ρ - 1) * (β s) ^ (1 - pExp ρ) := by
      have hlog := ((hLip ν hν).2 (β s) (β t) (hβ_all s hs).2.2.2.2.1 (hβ_all t ht).2.2.2.2.1).1
      have hlog1 : Real.log (β s) - Real.log (β t) ≤ 1 := by
        have h1 : |Real.log (β t) - Real.log (β s)| ≤ 1 := by linarith only [hlog, hnear]
        linarith only [(abs_le.mp h1).1]
      have hdiv_le : β s / β t ≤ Real.exp 1 := by
        rw [← Real.exp_log (div_pos hβs_pos hβt_pos), Real.log_div hβs_pos.ne' hβt_pos.ne']
        exact Real.exp_le_exp.mpr hlog1
      have hpow : (β s / β t) ^ (pExp ρ - 1) ≤ Real.exp (pExp ρ - 1) := by
        calc (β s / β t) ^ (pExp ρ - 1) ≤ Real.exp 1 ^ (pExp ρ - 1) := Real.rpow_le_rpow (by positivity) hdiv_le hpm1.le
          _ = Real.exp (pExp ρ - 1) := by rw [← Real.exp_mul, one_mul]
      have heq : (β t) ^ (1 - pExp ρ) = (β s / β t) ^ (pExp ρ - 1) * (β s) ^ (1 - pExp ρ) := by
        rw [Real.div_rpow hβs_pos.le hβt_pos.le, show (1 : ℝ) - pExp ρ = -(pExp ρ - 1) by ring,
          Real.rpow_neg hβt_pos.le, Real.rpow_neg hβs_pos.le]
        have h1 : (β s) ^ (pExp ρ - 1) ≠ 0 := (Real.rpow_pos_of_pos hβs_pos _).ne'
        rw [div_mul_eq_mul_div, mul_inv_cancel₀ h1, one_div]
      rw [heq]; exact mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hβs_pos.le _)
    unfold deltaScale
    calc M₀.eval at' * (β t) ^ (1 - pExp ρ)
        ≤ ((CM₀ * (2 : ℝ) ^ M₀.deg / cM₀) * (1 + as) ^ M₀.deg * M₀.eval as) *
            (Real.exp (pExp ρ - 1) * (β s) ^ (1 - pExp ρ)) :=
          mul_le_mul hM₀_rat hβ_rat (Real.rpow_nonneg hβt_pos.le _) (by have := M₀.eval_nonneg has_pos.le; positivity)
      _ = CΔ_near * (1 + as) ^ M₀.deg * Δs := by dsimp only [CΔ_near, Δs, deltaScale]; ring
  -- Global `X_s²` integrability and bound for `d1, d2, d3, (dU, dV)`
  have hglob : ∀ t ∈ Icc s₀ s₁,
      IntegrableOn (fun x => (d1U t x ^ 2 + d1V t x ^ 2) * gw as x) (Ioi 0) ∧
      IntegrableOn (fun x => (d2U t x ^ 2 + d2V t x ^ 2) * gw as x) (Ioi 0) ∧
      IntegrableOn (fun x => (d3U t x ^ 2 + d3V t x ^ 2) * gw as x) (Ioi 0) ∧
      IntegrableOn (fun x => (dU t x ^ 2 + dV t x ^ 2) * gw as x) (Ioi 0) ∧
      x2Norm as (dU t) (dV t) ≤
        Csep * (1 + max as (refA ν (β t))) ^ d_sep * Real.exp (D_sep * max as (refA ν (β t))) * Δs := by
    intro t ht
    set at' := refA ν (β t)
    set Pt := refP ν (β t)
    set μt := refMu ν (β t)
    set Δt := deltaScale M₀ ρ at' (β t)
    set A := max as at'
    have hsc_t := hS ν hν (β t) (hβ_all t ht).2.2.2.1
    have hat50 : 50000 ≤ at' := hsc_t.1
    have hβt8 : (10 ^ 8 : ℝ) ≤ β t := (hβ_all t ht).2.2.2.2.2.2.2.2.2.2.2.2
    have hβt_pos : 0 < β t := by linarith only [hβt8]
    have hPt_pos : 0 < Pt := by linarith only [hβt8, hsc_t.2.2.2.2.2.1]
    have hΔt_nn : 0 ≤ Δt := mul_nonneg (M₀.eval_nonneg (by linarith only [hat50])) (Real.rpow_nonneg hβt_pos.le _)
    have hA50 : 50000 ≤ A := has50.trans (le_max_left as at')
    have hWu_t : Measurable (Wu t) := hWu_m.comp (measurable_const.prodMk measurable_id)
    have hWv_t : Measurable (Wv t) := hWv_m.comp (measurable_const.prodMk measurable_id)
    have hDWu_t : Measurable (dilOp (Wu t)) := hDWu_m.comp (measurable_const.prodMk measurable_id)
    have hDWv_t : Measurable (dilOp (Wv t)) := hDWv_m.comp (measurable_const.prodMk measurable_id)
    have hEt_c : Continuous (profEvalE ν (β t)) := Real.continuous_exp.comp (hsm ν hν (β t) (hβ_all t ht).2.2.2.2.2.2.2.2.2.1).2.2.continuous
    have hEs_c : Continuous Es := Real.continuous_exp.comp (hsm ν hν (β s) (hβ_all s hs).2.2.2.2.2.2.2.2.2.1).2.2.continuous
    have hft_c : Continuous (profF ν (β t)) := (hsm ν hν (β t) (hβ_all t ht).2.2.2.2.2.2.2.2.2.1).2.1.continuous
    have hfs_c : Continuous fs := (hsm ν hν (β s) (hβ_all s hs).2.2.2.2.2.2.2.2.2.1).2.1.continuous
    have hr_t : Measurable (rFn t) :=
      ((hEt_c.sub hEs_c).measurable.mul hWu_t).add (((hEt_c.mul hft_c).sub (hEs_c.mul hfs_c)).measurable.mul hWv_t)
    -- Pointwise polynomial envelopes on `x ≥ 0`
    have h1_env : ∀ x ≥ (0 : ℝ), |d1U t x| + |d1V t x| ≤ (|at' - as| * N.eval at' * Pt * Δt) * (1 + x) ^ 4 := by
      intro x hx; dsimp only [d1U, d1V]; rw [abs_mul, abs_mul, ← mul_add]
      have h := mul_le_mul_of_nonneg_left ((hBds t ht).2.2.2 x hx) (abs_nonneg (at' - as))
      linarith only [h, show |at' - as| * (N.eval at' * Pt * Δt * (1 + x) ^ 4) =
        (|at' - as| * N.eval at' * Pt * Δt) * (1 + x) ^ 4 by ring]
    have h2_env : ∀ x ≥ (0 : ℝ), |d2U t x| + |d2V t x| ≤ (|μt - μs| * N.eval at' * Pt * Δt) * (1 + x) ^ 2 := by
      intro x hx; dsimp only [d2U, d2V]; rw [abs_zero, add_zero, abs_mul]
      have h1 : |Wu t x| ≤ N.eval at' * Pt * Δt * (1 + x) ^ 2 :=
        (le_add_of_nonneg_right (abs_nonneg (Wv t x))).trans ((hBds t ht).2.1 x hx)
      have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (μt - μs))
      linarith only [h2, show |μt - μs| * (N.eval at' * Pt * Δt * (1 + x) ^ 2) =
        (|μt - μs| * N.eval at' * Pt * Δt) * (1 + x) ^ 2 by ring]
    have h3_env : ∀ x ≥ (0 : ℝ), |d3U t x| + |d3V t x| ≤
        (18 * Real.exp (3 * A) * N.eval at' * Pt * Δt) * (1 + x) ^ 4 := by
      intro x hx
      have hEt_le : profEvalE ν (β t) x ≤ Real.exp (2 * A) :=
        (hEglob ν hν (β t) (hβ_all t ht).2.2.2.2.2.2.1 x hx).trans (Real.exp_le_exp.mpr (by linarith only [le_max_right as at']))
      have hEs_le : Es x ≤ Real.exp (2 * A) :=
        (hEglob ν hν (β s) (hβ_all s hs).2.2.2.2.2.2.1 x hx).trans (Real.exp_le_exp.mpr (by linarith only [le_max_left as at']))
      have hft_le : profF ν (β t) x ≤ 2 * Real.exp A * (1 + x) := by
        have h1 := ((hFu ν hν (β t) (hβ_all t ht).2.2.2.2.2.2.2.1).1 x hx).2
        have hβe : β t ≤ Real.exp A := by
          rw [← Real.exp_log hβt_pos]; exact Real.exp_le_exp.mpr (hsc_t.2.1.trans (le_max_right as at'))
        have h14 : (1 + x) ^ (1 / 4 : ℝ) ≤ 1 + x := by
          have := Real.rpow_le_rpow_of_exponent_le (x := 1 + x) (by linarith only [hx]) (by norm_num : (1 / 4 : ℝ) ≤ 1)
          rwa [Real.rpow_one] at this
        exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hβe (by norm_num)) h14 (by positivity) (by positivity))
      have hfs_le : fs x ≤ 2 * Real.exp A * (1 + x) := by
        have h1 := ((hFu ν hν (β s) (hβ_all s hs).2.2.2.2.2.2.2.1).1 x hx).2
        have hβe : β s ≤ Real.exp A := by
          rw [← Real.exp_log hβs_pos]; exact Real.exp_le_exp.mpr (hsc_s.2.1.trans (le_max_left as at'))
        have h14 : (1 + x) ^ (1 / 4 : ℝ) ≤ 1 + x := by
          have := Real.rpow_le_rpow_of_exponent_le (x := 1 + x) (by linarith only [hx]) (by norm_num : (1 / 4 : ℝ) ≤ 1)
          rwa [Real.rpow_one] at this
        exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hβe (by norm_num)) h14 (by positivity) (by positivity))
      have hft_nn : 0 ≤ profF ν (β t) x := ((hFu ν hν (β t) (hβ_all t ht).2.2.2.2.2.2.2.1).1 x hx).1.le
      have hfs_nn : 0 ≤ fs x := ((hFu ν hν (β s) (hβ_all s hs).2.2.2.2.2.2.2.1).1 x hx).1.le
      have hEt_pos : 0 < profEvalE ν (β t) x := Real.exp_pos _
      have hEs_pos : 0 < Es x := Real.exp_pos _
      have hEdiff : |profEvalE ν (β t) x - Es x| ≤ 2 * Real.exp (2 * A) := by
        have h1 := abs_sub (profEvalE ν (β t) x) (Es x)
        rw [abs_of_pos hEt_pos, abs_of_pos hEs_pos] at h1
        linarith only [h1, hEt_le, hEs_le]
      have hEfdiff : |profEvalE ν (β t) x * profF ν (β t) x - Es x * fs x| ≤ 4 * Real.exp (3 * A) * (1 + x) := by
        have h1 := abs_sub (profEvalE ν (β t) x * profF ν (β t) x) (Es x * fs x)
        rw [abs_of_nonneg (mul_nonneg hEt_pos.le hft_nn), abs_of_nonneg (mul_nonneg hEs_pos.le hfs_nn)] at h1
        have h2 : profEvalE ν (β t) x * profF ν (β t) x ≤ 2 * Real.exp (3 * A) * (1 + x) := by
          calc profEvalE ν (β t) x * profF ν (β t) x ≤ Real.exp (2 * A) * (2 * Real.exp A * (1 + x)) :=
                mul_le_mul hEt_le hft_le hft_nn (Real.exp_pos _).le
            _ = 2 * (Real.exp (2 * A) * Real.exp A) * (1 + x) := by ring
            _ = 2 * Real.exp (3 * A) * (1 + x) := by rw [← Real.exp_add, show 2 * A + A = 3 * A by ring]
        have h3 : Es x * fs x ≤ 2 * Real.exp (3 * A) * (1 + x) := by
          calc Es x * fs x ≤ Real.exp (2 * A) * (2 * Real.exp A * (1 + x)) :=
                mul_le_mul hEs_le hfs_le hfs_nn (Real.exp_pos _).le
            _ = 2 * (Real.exp (2 * A) * Real.exp A) * (1 + x) := by ring
            _ = 2 * Real.exp (3 * A) * (1 + x) := by rw [← Real.exp_add, show 2 * A + A = 3 * A by ring]
        linarith only [h1, h2, h3]
      have hr_bd : |rFn t x| ≤ 6 * Real.exp (3 * A) * (N.eval at' * Pt * Δt) * (1 + x) ^ 4 := by
        have ht1 := abs_add_le ((profEvalE ν (β t) x - Es x) * Wu t x)
          ((profEvalE ν (β t) x * profF ν (β t) x - Es x * fs x) * Wv t x)
        rw [abs_mul, abs_mul] at ht1
        have hWbd := (hBds t ht).2.1 x hx
        have h1x_le : (1 + x) ^ 2 ≤ (1 + x) ^ 4 := pow_le_pow_right₀ (by linarith only [hx]) (by norm_num)
        have h1x_3 : (1 + x) ^ 3 ≤ (1 + x) ^ 4 := pow_le_pow_right₀ (by linarith only [hx]) (by norm_num)
        have he23 : Real.exp (2 * A) ≤ Real.exp (3 * A) := Real.exp_le_exp.mpr (by linarith only [hA50])
        have ha : |profEvalE ν (β t) x - Es x| * |Wu t x| ≤ 2 * Real.exp (3 * A) * (N.eval at' * Pt * Δt) * (1 + x) ^ 4 := by
          have hWu_le : |Wu t x| ≤ N.eval at' * Pt * Δt * (1 + x) ^ 4 :=
            ((le_add_of_nonneg_right (abs_nonneg (Wv t x))).trans hWbd).trans
              (mul_le_mul_of_nonneg_left h1x_le (by have := N.eval_nonneg (by linarith only [hat50]); positivity))
          exact (mul_le_mul (hEdiff.trans (show 2 * Real.exp (2 * A) ≤ 2 * Real.exp (3 * A) by linarith only [he23]))
            hWu_le (abs_nonneg _) (by positivity)).trans_eq (by ring)
        have hb : |profEvalE ν (β t) x * profF ν (β t) x - Es x * fs x| * |Wv t x| ≤
            4 * Real.exp (3 * A) * (N.eval at' * Pt * Δt) * (1 + x) ^ 4 := by
          have hWv_le : |Wv t x| ≤ N.eval at' * Pt * Δt * (1 + x) ^ 2 :=
            (le_add_of_nonneg_left (abs_nonneg (Wu t x))).trans hWbd
          calc _ ≤ (4 * Real.exp (3 * A) * (1 + x)) * (N.eval at' * Pt * Δt * (1 + x) ^ 2) :=
                mul_le_mul hEfdiff hWv_le (abs_nonneg _) (by positivity)
            _ = 4 * Real.exp (3 * A) * (N.eval at' * Pt * Δt) * (1 + x) ^ 3 := by ring
            _ ≤ 4 * Real.exp (3 * A) * (N.eval at' * Pt * Δt) * (1 + x) ^ 4 :=
                mul_le_mul_of_nonneg_left h1x_3 (by have := N.eval_nonneg (by linarith only [hat50]); positivity)
        linarith only [ht1, ha, hb]
      have hνi : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 (by norm_num : (0 : ℝ) < 2)]; linarith only [hν1]
      dsimp only [d3U, d3V]
      rw [abs_neg, abs_mul, abs_of_pos (inv_pos.mpr hν0)]
      nlinarith only [hr_bd, hνi, abs_nonneg (rFn t x)]
    have hd1U_m : Measurable (d1U t) := hDWu_t.const_mul _
    have hd1V_m : Measurable (d1V t) := hDWv_t.const_mul _
    have hd2U_m : Measurable (d2U t) := hWu_t.const_mul _
    have hd2V_m : Measurable (d2V t) := measurable_const
    have hd3U_m : Measurable (d3U t) := hr_t.neg
    have hd3V_m : Measurable (d3V t) := hr_t.const_mul _
    have hI1 := (hEnv4 (a := as) (by linarith only [has50]) (by have := N.eval_nonneg (by linarith only [hat50]); positivity)
      hd1U_m hd1V_m h1_env).1
    have hI2 := (hEnv2 (a := as) (by linarith only [has50]) (by have := N.eval_nonneg (by linarith only [hat50]); positivity)
      hd2U_m hd2V_m h2_env).1
    have hI3 := (hEnv4 (a := as) (by linarith only [has50]) (by have := N.eval_nonneg (by linarith only [hat50]); positivity)
      hd3U_m hd3V_m h3_env).1
    -- Combined pointwise envelope for `(dU t, dV t)`
    have hM_tot_bd : (|at' - as| + |μt - μs| + 18 * Real.exp (3 * A)) * N.eval at' * Pt * Δt ≤
        200 * CN * (CM₀ / cM₀) * (1 + A) ^ d_sep * Real.exp (D_sep * A) * Δs := by
      have hμt_le : μt ≤ at' / 4 := by
        have h : μt / at' ≤ 1 / 4 := (hFu ν hν (β t) (hβ_all t ht).2.2.2.2.2.2.2.1).2.2.2
        rw [div_le_iff₀ (by linarith only [hat50] : 0 < at')] at h
        linarith only [h]
      have hμs_le : μs ≤ as / 4 := by
        have h : μs / as ≤ 1 / 4 := (hFu ν hν (β s) (hβ_all s hs).2.2.2.2.2.2.2.1).2.2.2
        rw [div_le_iff₀ has_pos] at h
        linarith only [h]
      have hμt_pos : 0 < μt := (hFu ν hν (β t) (hβ_all t ht).2.2.2.2.2.2.2.1).2.2.1
      have hμ_diff : |μt - μs| ≤ A := by
        have h1 := abs_sub μt μs; rw [abs_of_pos hμt_pos, abs_of_pos hμs_pos] at h1
        linarith only [h1, hμt_le, hμs_le, le_max_left as at', le_max_right as at', hA50]
      have ha_diff : |at' - as| ≤ 2 * A := by
        rw [abs_le]; constructor <;> linarith only [le_max_left as at', le_max_right as at', has50, hat50]
      have hsum_A : |at' - as| + |μt - μs| + 18 * Real.exp (3 * A) ≤ 25 * Real.exp (3 * A) := by
        have hA_e : A ≤ Real.exp (3 * A) := by linarith only [Real.add_one_le_exp (3 * A), hA50]
        linarith only [ha_diff, hμ_diff, hA_e, Real.exp_pos (3 * A)]
      have hNt : N.eval at' ≤ CN * (1 + A) ^ N.deg :=
        (hN_le at' (by linarith only [hat50])).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by linarith only [hat50]) (by linarith only [le_max_right as at']) _) hCN_pos.le)
      have hPt_le : Pt ≤ 4 * (1 + A) * Real.exp (A / 2) := by
        have h1 := (Pstar_scale (by linarith only [hat50])).2
        have hsq : √at' ≤ 1 + A := by
          have : √at' ≤ at' := by rw [Real.sqrt_le_left (by linarith only [hat50])]; nlinarith only [hat50]
          linarith only [this, le_max_right as at']
        exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hsq (by norm_num))
          (Real.exp_le_exp.mpr (by linarith only [le_max_right as at'])) (Real.exp_pos _).le (by positivity))
      have hΔ_gl : Δt ≤ (CM₀ / cM₀) * (1 + A) ^ M₀.deg * Real.exp ((pExp ρ - 1) * A) * Δs := by
        have hM1 : M₀.eval at' ≤ (CM₀ / cM₀) * (1 + A) ^ M₀.deg * M₀.eval as := by
          have h1 : M₀.eval at' ≤ CM₀ * (1 + A) ^ M₀.deg :=
            (hM₀_le at' (by linarith only [hat50])).trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by linarith only [hat50]) (by linarith only [le_max_right as at']) _) hCM₀_pos.le)
          have hdiv : 1 ≤ M₀.eval as / cM₀ := (one_le_div hcM₀_pos).mpr hM₀s_ge
          calc M₀.eval at' ≤ CM₀ * (1 + A) ^ M₀.deg * (M₀.eval as / cM₀) :=
                le_mul_of_one_le_right (by positivity) hdiv |> le_trans h1
            _ = (CM₀ / cM₀) * (1 + A) ^ M₀.deg * M₀.eval as := by ring
        have hβ1 : (β t) ^ (1 - pExp ρ) ≤ Real.exp ((pExp ρ - 1) * A) * (β s) ^ (1 - pExp ρ) := by
          have hβs_e : β s ≤ Real.exp A := by
            rw [← Real.exp_log hβs_pos]; exact Real.exp_le_exp.mpr (hsc_s.2.1.trans (le_max_left as at'))
          have hdiv : β s / β t ≤ Real.exp A := (div_le_self hβs_pos.le (by linarith only [hβt8])).trans hβs_e
          have hpow : (β s / β t) ^ (pExp ρ - 1) ≤ Real.exp ((pExp ρ - 1) * A) := by
            calc (β s / β t) ^ (pExp ρ - 1) ≤ (Real.exp A) ^ (pExp ρ - 1) := Real.rpow_le_rpow (by positivity) hdiv hpm1.le
              _ = Real.exp ((pExp ρ - 1) * A) := by rw [← Real.exp_mul]; congr 1; ring
          have heq : (β t) ^ (1 - pExp ρ) = (β s / β t) ^ (pExp ρ - 1) * (β s) ^ (1 - pExp ρ) := by
            rw [Real.div_rpow hβs_pos.le hβt_pos.le, show (1 : ℝ) - pExp ρ = -(pExp ρ - 1) by ring,
              Real.rpow_neg hβt_pos.le, Real.rpow_neg hβs_pos.le]
            have h1 : (β s) ^ (pExp ρ - 1) ≠ 0 := (Real.rpow_pos_of_pos hβs_pos _).ne'
            rw [div_mul_eq_mul_div, mul_inv_cancel₀ h1, one_div]
          rw [heq]; exact mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hβs_pos.le _)
        unfold Δt deltaScale
        calc M₀.eval at' * (β t) ^ (1 - pExp ρ)
            ≤ ((CM₀ / cM₀) * (1 + A) ^ M₀.deg * M₀.eval as) * (Real.exp ((pExp ρ - 1) * A) * (β s) ^ (1 - pExp ρ)) :=
              mul_le_mul hM1 hβ1 (Real.rpow_nonneg hβt_pos.le _) (by have := M₀.eval_nonneg has_pos.le; positivity)
          _ = (CM₀ / cM₀) * (1 + A) ^ M₀.deg * Real.exp ((pExp ρ - 1) * A) * Δs := by unfold Δs deltaScale; ring
      have hpow_le : (1 + A) ^ N.deg * (1 + A) * (1 + A) ^ M₀.deg ≤ (1 + A) ^ d_sep := by
        calc (1 + A) ^ N.deg * (1 + A) * (1 + A) ^ M₀.deg
            = (1 + A) ^ (N.deg : ℝ) * (1 + A) ^ (1 : ℝ) * (1 + A) ^ (M₀.deg : ℝ) := by
                rw [Real.rpow_natCast, Real.rpow_natCast, Real.rpow_one]
          _ = (1 + A) ^ ((N.deg : ℝ) + 1 + (M₀.deg : ℝ)) := by
                rw [← Real.rpow_add (by linarith only [hA50]), ← Real.rpow_add (by linarith only [hA50])]
          _ ≤ (1 + A) ^ d_sep :=
                Real.rpow_le_rpow_of_exponent_le (by linarith only [hA50]) (by dsimp only [d_sep]; linarith)
      have hexp_le : Real.exp (3 * A) * Real.exp (A / 2) * Real.exp ((pExp ρ - 1) * A) ≤ Real.exp (D_sep * A) := by
        rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.mpr
        dsimp only [D_sep]; nlinarith only [hA50]
      calc (|at' - as| + |μt - μs| + 18 * Real.exp (3 * A)) * N.eval at' * Pt * Δt
          ≤ (25 * Real.exp (3 * A)) * (CN * (1 + A) ^ N.deg) * (4 * (1 + A) * Real.exp (A / 2)) *
              ((CM₀ / cM₀) * (1 + A) ^ M₀.deg * Real.exp ((pExp ρ - 1) * A) * Δs) := by
            have p1 := mul_le_mul hsum_A hNt (N.eval_nonneg (by linarith only [hat50])) (by positivity)
            have p2 := mul_le_mul p1 hPt_le hPt_pos.le (by positivity)
            exact mul_le_mul p2 hΔ_gl hΔt_nn (by positivity)
        _ = 100 * CN * (CM₀ / cM₀) * ((1 + A) ^ N.deg * (1 + A) * (1 + A) ^ M₀.deg) *
              (Real.exp (3 * A) * Real.exp (A / 2) * Real.exp ((pExp ρ - 1) * A)) * Δs := by ring
        _ ≤ 100 * CN * (CM₀ / cM₀) * (1 + A) ^ d_sep * Real.exp (D_sep * A) * Δs := by
            apply mul_le_mul_of_nonneg_right _ hΔs_pos.le
            exact mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (by positivity)) hexp_le (by positivity) (by positivity)
        _ ≤ 200 * CN * (CM₀ / cM₀) * (1 + A) ^ d_sep * Real.exp (D_sep * A) * Δs := by
            have hnn : 0 ≤ CN * (CM₀ / cM₀) * (1 + A) ^ d_sep * Real.exp (D_sep * A) * Δs := by positivity
            linarith only [hnn]
    have htot_env : ∀ x ≥ (0 : ℝ), |dU t x| + |dV t x| ≤
        (200 * CN * (CM₀ / cM₀) * (1 + A) ^ d_sep * Real.exp (D_sep * A) * Δs) * (1 + x) ^ 4 := by
      intro x hx
      have h1x_24 : (1 + x) ^ 2 ≤ (1 + x) ^ 4 := pow_le_pow_right₀ (by linarith only [hx]) (by norm_num)
      have htU : |dU t x| ≤ |d1U t x| + |d2U t x| + |d3U t x| := by
        dsimp only [dU, d1U, d2U, d3U]
        have a1 := abs_sub ((at' - as) * dilOp (Wu t) x + (μt - μs) * Wu t x) (rFn t x)
        have a2 := abs_add_le ((at' - as) * dilOp (Wu t) x) ((μt - μs) * Wu t x)
        rw [abs_neg]; linarith only [a1, a2]
      have htV : |dV t x| ≤ |d1V t x| + |d2V t x| + |d3V t x| := by
        dsimp only [dV, d1V, d2V, d3V]; rw [abs_zero, add_zero]
        exact abs_add_le _ _
      have h2' : |d2U t x| + |d2V t x| ≤ (|μt - μs| * N.eval at' * Pt * Δt) * (1 + x) ^ 4 :=
        (h2_env x hx).trans (mul_le_mul_of_nonneg_left h1x_24 (by have := N.eval_nonneg (by linarith only [hat50]); positivity))
      have hsum : |dU t x| + |dV t x| ≤
          ((|at' - as| + |μt - μs| + 18 * Real.exp (3 * A)) * N.eval at' * Pt * Δt) * (1 + x) ^ 4 := by
        have h1 := h1_env x hx; have h3 := h3_env x hx
        nlinarith only [htU, htV, h1, h2', h3]
      exact hsum.trans (mul_le_mul_of_nonneg_right hM_tot_bd (pow_nonneg (by linarith only [hx]) 4))
    have hdU_m : Measurable (dU t) := ((hDWu_t.const_mul _).add (hWu_t.const_mul _)).sub hr_t
    have hdV_m : Measurable (dV t) := (hDWv_t.const_mul _).add (hr_t.const_mul _)
    obtain ⟨hItot, _, _, hx2_tot⟩ := hEnv4 (a := as) (by linarith only [has50]) (by positivity)
      hdU_m hdV_m htot_env
    refine ⟨hI1, hI2, hI3, hItot, hx2_tot.trans ?_⟩
    have : Cm4 * (200 * CN * (CM₀ / cM₀) * (1 + A) ^ d_sep * Real.exp (D_sep * A) * Δs) ≤
        Csep * (1 + A) ^ d_sep * Real.exp (D_sep * A) * Δs := by
      dsimp only [Csep]
      have hnn : 0 ≤ CN * (CM₀ / cM₀) * (1 + A) ^ d_sep * Real.exp (D_sep * A) * Δs := by positivity
      nlinarith only [hnn]
    exact this
  -- Joint measurability of `dU, dV` on `Icc s₀ s₁ ×ˢ Ioi 0`
  have hSset : MeasurableSet (Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)) := measurableSet_Icc.prod measurableSet_Ioi
  have ha_ind : Measurable ((Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (fun p : ℝ × ℝ => refA ν (β p.1) - as)) := by
    have hcont : ContinuousOn (fun p : ℝ × ℝ => refA ν (β p.1) - as) (Icc s₀ s₁ ×ˢ univ) := by
      have ha_c : ContinuousOn (fun t => refA ν (β t)) (Icc s₀ s₁) :=
        fun t ht => (hS ν hν (β t) (hβ_all t ht).2.2.2.1).2.2.2.2.2.2.2.2.1.continuousAt.continuousWithinAt.comp
          (hβ_cont t ht) (fun _ _ => mem_univ _)
      exact (ha_c.comp (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ)).continuousOn
        (fun p (hp : p ∈ Icc s₀ s₁ ×ˢ univ) => hp.1)).sub continuousOn_const
    have h1 := (hcont.mono (Set.prod_mono Subset.rfl (subset_univ _))).measurable_piecewise
      (continuousOn_const (c := (0 : ℝ))) hSset
    have heq : (Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (fun p : ℝ × ℝ => refA ν (β p.1) - as) =
        (Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).piecewise (fun p : ℝ × ℝ => refA ν (β p.1) - as) (fun _ => (0 : ℝ)) := by
      funext p; by_cases hp : p ∈ Icc s₀ s₁ ×ˢ Ioi (0 : ℝ) <;> simp only [Set.indicator, Set.piecewise, hp, ↓reduceIte]
    rw [heq]; exact h1
  have hμ_ind : Measurable ((Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (fun p : ℝ × ℝ => refMu ν (β p.1) - μs)) := by
    have hcont : ContinuousOn (fun p : ℝ × ℝ => refMu ν (β p.1) - μs) (Icc s₀ s₁ ×ˢ univ) := by
      have hμ_c : ContinuousOn (fun t => refMu ν (β t)) (Icc s₀ s₁) :=
        fun t ht => (hS ν hν (β t) (hβ_all t ht).2.2.2.1).2.2.2.2.2.2.2.2.2.2.2.1.continuousAt.continuousWithinAt.comp
          (hβ_cont t ht) (fun _ _ => mem_univ _)
      exact (hμ_c.comp (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ)).continuousOn
        (fun p (hp : p ∈ Icc s₀ s₁ ×ˢ univ) => hp.1)).sub continuousOn_const
    have h1 := (hcont.mono (Set.prod_mono Subset.rfl (subset_univ _))).measurable_piecewise
      (continuousOn_const (c := (0 : ℝ))) hSset
    have heq : (Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (fun p : ℝ × ℝ => refMu ν (β p.1) - μs) =
        (Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).piecewise (fun p : ℝ × ℝ => refMu ν (β p.1) - μs) (fun _ => (0 : ℝ)) := by
      funext p; by_cases hp : p ∈ Icc s₀ s₁ ×ˢ Ioi (0 : ℝ) <;> simp only [Set.indicator, Set.piecewise, hp, ↓reduceIte]
    rw [heq]; exact h1
  obtain ⟨hFm, hEm⟩ := hProf_m hβ_cont (fun t ht => (hβ_all t ht).2.2.2.2.2.2.2.2.1)
  have hEs_ind : Measurable ((Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (fun p : ℝ × ℝ => Es p.2)) :=
    ((Real.continuous_exp.comp (hsm ν hν (β s) (hβ_all s hs).2.2.2.2.2.2.2.2.2.1).2.2.continuous).comp continuous_snd).measurable.indicator hSset
  have hfs_ind : Measurable ((Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (fun p : ℝ × ℝ => fs p.2)) :=
    ((hsm ν hν (β s) (hβ_all s hs).2.2.2.2.2.2.2.2.2.1).2.1.continuous.comp continuous_snd).measurable.indicator hSset
  have hr_ind : Measurable ((Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry rFn)) := by
    have heq : (Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry rFn) =
        fun p => ((Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (fun q : ℝ × ℝ => profEvalE ν (β q.1) q.2) p -
          (Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (fun q : ℝ × ℝ => Es q.2) p) *
          (Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry Wu) p +
        ((Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (fun q : ℝ × ℝ => profEvalE ν (β q.1) q.2) p *
          (Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (fun q : ℝ × ℝ => profF ν (β q.1) q.2) p -
          (Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (fun q : ℝ × ℝ => Es q.2) p *
          (Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (fun q : ℝ × ℝ => fs q.2) p) *
          (Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry Wv) p := by
      funext p; by_cases hp : p ∈ Icc s₀ s₁ ×ˢ Ioi (0 : ℝ) <;>
        simp only [Set.indicator, hp, ↓reduceIte, Function.uncurry, rFn, mul_zero, sub_zero, add_zero]
    rw [heq]
    exact ((hEm.sub hEs_ind).mul (hWu_m.indicator hSset)).add
      (((hEm.mul hFm).sub (hEs_ind.mul hfs_ind)).mul (hWv_m.indicator hSset))
  have hdU_ind : Measurable ((Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry dU)) := by
    have heq : (Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry dU) =
        fun p => (Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (fun q : ℝ × ℝ => refA ν (β q.1) - as) p *
          (Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry (fun t => dilOp (Wu t))) p +
        (Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (fun q : ℝ × ℝ => refMu ν (β q.1) - μs) p *
          (Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry Wu) p -
        (Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry rFn) p := by
      funext p; by_cases hp : p ∈ Icc s₀ s₁ ×ˢ Ioi (0 : ℝ) <;>
        simp only [Set.indicator, hp, ↓reduceIte, Function.uncurry, dU, mul_zero, sub_zero, add_zero]
    rw [heq]; exact ((ha_ind.mul (hDWu_m.indicator hSset)).add (hμ_ind.mul (hWu_m.indicator hSset))).sub hr_ind
  have hdV_ind : Measurable ((Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry dV)) := by
    have heq : (Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry dV) =
        fun p => (Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (fun q : ℝ × ℝ => refA ν (β q.1) - as) p *
          (Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry (fun t => dilOp (Wv t))) p +
        ν⁻¹ * (Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry rFn) p := by
      funext p; by_cases hp : p ∈ Icc s₀ s₁ ×ˢ Ioi (0 : ℝ) <;>
        simp only [Set.indicator, hp, ↓reduceIte, Function.uncurry, dV, mul_zero, add_zero]
    rw [heq]; exact (ha_ind.mul (hDWv_m.indicator hSset)).add (hr_ind.const_mul _)
  obtain ⟨hMY_k, hMX_k⟩ := hK_meas s₀ s₁ s dU dV hs₀₁ hs hdU_ind hdV_ind (fun t ht => (hglob t ht).2.2.2.1)
  have hwt_m : AEStronglyMeasurable (fun t : ℝ => |s - t| ^ q * Real.exp (σ * as * |s - t|)) (volume.restrict (Icc s₀ s₁)) :=
    (by fun_prop : Continuous fun t : ℝ => |s - t| ^ q * Real.exp (σ * as * |s - t|)).aestronglyMeasurable
  have hintY_m : AEStronglyMeasurable intY (volume.restrict (Icc s₀ s₁)) := hwt_m.mul hMY_k
  have hintX_m : AEStronglyMeasurable intX (volume.restrict (Icc s₀ s₁)) := hwt_m.mul hMX_k
  -- Define global integrable dominants
  set dom1Y : ℝ → ℝ := fun t => C1 * (1 + as) ^ (kN + M₀.deg) * Nout17.eval as * Δs * Ps ^ (1 - pExp ρ) *
    (|s - t| ^ (q + 1) * Real.exp (cKer * as * |s - t|) * KprepY (s - t))
  set dom1X : ℝ → ℝ := fun t => C1 * (1 + as) ^ (kN + M₀.deg) * Nout17.eval as * Δs * Ps ^ (1 - pExp ρ) *
    (|s - t| ^ (q + 1) * Real.exp (cKer * as * |s - t|) * KprepX (s - t))
  set dom2 : ℝ → ℝ := fun t => C2 * (1 + as) ^ (kN + N.deg + M₀.deg) * μs * Δs * Ps ^ (1 - pExp ρ) *
    (|s - t| ^ (q + 1) * Real.exp (cKer * as * |s - t|) * Kord (s - t))
  set dom3 : ℝ → ℝ := fun t => C3 * (1 + as) ^ (kN + N.deg + M₀.deg) * N₁.eval as * Δs * Ps ^ (-pExp ρ) *
    (|s - t| ^ (q + 1) * Real.exp (cKer * as * |s - t|) * Kburn (s - t))
  set domFar : ℝ → ℝ := fun t => Csep * C_J * Δs * Ps ^ (-J_far) *
    (|s - t| ^ q * Real.exp (cKer * as * |s - t|) * Kord (s - t))
  -- Nearby 3-term split bound for `|at' - as| ≤ 1`
  have hnear_pt : ∀ t ∈ Icc s₀ s₁, |refA ν (β t) - as| ≤ 1 →
      intY t ≤ dom1Y t + dom2 t + dom3 t ∧ intX t ≤ dom1X t + dom2 t + dom3 t := by
    intro t ht hnear
    set at' := refA ν (β t)
    set Pt := refP ν (β t)
    set μt := refMu ν (β t)
    set Et := profEvalE ν (β t)
    set Δt := deltaScale M₀ ρ at' (β t)
    have hsc_t := hS ν hν (β t) (hβ_all t ht).2.2.2.1
    have hat50 : 50000 ≤ at' := hsc_t.1
    have hβt8 : (10 ^ 8 : ℝ) ≤ β t := (hβ_all t ht).2.2.2.2.2.2.2.2.2.2.2.2
    have hβt_pos : 0 < β t := by linarith only [hβt8]
    have hPt8 : 10 ^ 8 ≤ Pt := hβt8.trans hsc_t.2.2.2.2.2.1
    have hPt_pos : 0 < Pt := by linarith only [hPt8]
    have hΔt_pos : 0 < Δt := by
      have hge : cM₀ ≤ M₀.eval at' := by
        have h0 : 0 ∈ Finset.range (M₀.deg + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
        have := Finset.single_le_sum (fun j _ => mul_nonneg (M₀.nonneg j) (pow_nonneg (by linarith only [hat50]) j)) h0
        unfold PosPoly.eval cM₀
        simpa only [pow_zero, mul_one] using this
      exact mul_pos (lt_of_lt_of_le hcM₀_pos hge) (Real.rpow_pos_of_pos hβt_pos _)
    have hWu_t : Measurable (Wu t) := hWu_m.comp (measurable_const.prodMk measurable_id)
    have hWv_t : Measurable (Wv t) := hWv_m.comp (measurable_const.prodMk measurable_id)
    have hDWu_t : Measurable (dilOp (Wu t)) := hDWu_m.comp (measurable_const.prodMk measurable_id)
    have hDWv_t : Measurable (dilOp (Wv t)) := hDWv_m.comp (measurable_const.prodMk measurable_id)
    have hEt_c : Continuous Et := Real.continuous_exp.comp (hsm ν hν (β t) (hβ_all t ht).2.2.2.2.2.2.2.2.2.1).2.2.continuous
    have hEs_c : Continuous Es := Real.continuous_exp.comp (hsm ν hν (β s) (hβ_all s hs).2.2.2.2.2.2.2.2.2.1).2.2.continuous
    have hft_c : Continuous (profF ν (β t)) := (hsm ν hν (β t) (hβ_all t ht).2.2.2.2.2.2.2.2.2.1).2.1.continuous
    have hfs_c : Continuous fs := (hsm ν hν (β s) (hβ_all s hs).2.2.2.2.2.2.2.2.2.1).2.1.continuous
    have hr_t : Measurable (rFn t) :=
      ((hEt_c.sub hEs_c).measurable.mul hWu_t).add (((hEt_c.mul hft_c).sub (hEs_c.mul hfs_c)).measurable.mul hWv_t)
    have hgl := hglob t ht
    -- Split `outOf t = out1 + out2 + out3` using `toLpOU_ofReal_add`, `splitKernel_add`, `augYNorm_add_le`
    have hmem_of : ∀ {u v : ℝ → ℝ}, Measurable u → Measurable v →
        IntegrableOn (fun x => (u x ^ 2 + v x ^ 2) * gw as x) (Ioi 0) →
        MemLp (fun x : ℝ => (u x : ℂ)) 2 (ouMeasure as) ∧ MemLp (fun x : ℝ => (v x : ℂ)) 2 (ouMeasure as) := by
      intro u v hu hv hI
      have hIu : IntegrableOn (fun x => u x ^ 2 * gw as x) (Ioi 0) :=
        hI.mono' ((hu.pow_const 2).mul (continuous_gw as).measurable).aestronglyMeasurable
          ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x _ => by
            rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos as x).le)]
            exact mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg (v x)]) (gw_pos as x).le))
      have hIv : IntegrableOn (fun x => v x ^ 2 * gw as x) (Ioi 0) :=
        hI.mono' ((hv.pow_const 2).mul (continuous_gw as).measurable).aestronglyMeasurable
          ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x _ => by
            rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos as x).le)]
            exact mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg (u x)]) (gw_pos as x).le))
      exact ⟨memLp_ofReal_of_integrableOn_sq hu.aestronglyMeasurable hIu,
        memLp_ofReal_of_integrableOn_sq hv.aestronglyMeasurable hIv⟩
    obtain ⟨hm1u, hm1v⟩ := hmem_of (u := d1U t) (v := d1V t) (hDWu_t.const_mul _) (hDWv_t.const_mul _) hgl.1
    obtain ⟨hm2u, hm2v⟩ := hmem_of (u := d2U t) (v := d2V t) (hWu_t.const_mul _) measurable_const hgl.2.1
    obtain ⟨hm3u, hm3v⟩ := hmem_of (u := d3U t) (v := d3V t) hr_t.neg (hr_t.const_mul _) hgl.2.2.1
    set src1 : H2Space as := (R10.toLpOU as (fun x => (d1U t x : ℂ)), R10.toLpOU as (fun x => (d1V t x : ℂ)))
    set src2 : H2Space as := (R10.toLpOU as (fun x => (d2U t x : ℂ)), R10.toLpOU as (fun x => (d2V t x : ℂ)))
    set src3 : H2Space as := (R10.toLpOU as (fun x => (d3U t x : ℂ)), R10.toLpOU as (fun x => (d3V t x : ℂ)))
    have hsplit : outOf t = Ss.splitKernel (s - t) (src1, 0) +
        (Ss.splitKernel (s - t) (src2, 0) + Ss.splitKernel (s - t) (src3, 0)) := by
      rw [← splitKernel_add, ← splitKernel_add]
      have hsrc : (R10.toLpOU as (fun x => (dU t x : ℂ)), R10.toLpOU as (fun x => (dV t x : ℂ))) =
          src1 + (src2 + src3) := by
        ext1
        · have hu : dU t = fun x => d1U t x + (d2U t x + d3U t x) := by funext x; dsimp only [dU, d1U, d2U, d3U]; ring
          have hm23u : MemLp (fun x => ((d2U t x + d3U t x : ℝ) : ℂ)) 2 (ouMeasure as) := by
            have heq : (fun x => ((d2U t x + d3U t x : ℝ) : ℂ)) =
                (fun x => (d2U t x : ℂ)) + (fun x => (d3U t x : ℂ)) := by
              funext x; simp only [Pi.add_apply, Complex.ofReal_add]
            rw [heq]; exact hm2u.add hm3u
          rw [hu, toLpOU_ofReal_add hm1u hm23u, toLpOU_ofReal_add hm2u hm3u]; rfl
        · have hv : dV t = fun x => d1V t x + (d2V t x + d3V t x) := by funext x; dsimp only [dV, d1V, d2V, d3V]; ring
          have hm23v : MemLp (fun x => ((d2V t x + d3V t x : ℝ) : ℂ)) 2 (ouMeasure as) := by
            have heq : (fun x => ((d2V t x + d3V t x : ℝ) : ℂ)) =
                (fun x => (d2V t x : ℂ)) + (fun x => (d3V t x : ℂ)) := by
              funext x; simp only [Pi.add_apply, Complex.ofReal_add]
            rw [heq]; exact hm2v.add hm3v
          rw [hv, toLpOU_ofReal_add hm1v hm23v, toLpOU_ofReal_add hm2v hm3v]; rfl
      dsimp only [outOf]; rw [hsrc]; simp only [Prod.mk_add_mk, add_zero]
    have htriY : Ss.augYNorm C.M (outOf t) ≤
        Ss.augYNorm C.M (Ss.splitKernel (s - t) (src1, 0)) +
        Ss.augYNorm C.M (Ss.splitKernel (s - t) (src2, 0)) +
        Ss.augYNorm C.M (Ss.splitKernel (s - t) (src3, 0)) := by
      rw [hsplit]
      have hd1 := hK_dom (s - t) src1
      have hd2 := hK_dom (s - t) src2
      have hd3 := hK_dom (s - t) src3
      have hd23 : R10.pairFormDomain Ds.ha ((Ss.splitKernel (s - t) (src2, 0) + Ss.splitKernel (s - t) (src3, 0)).1) := by
        rw [Prod.fst_add]; exact hd2.add hd3
      have h1 := augYNorm_add_le Ss C.M (Ss.splitKernel (s - t) (src1, 0))
        (Ss.splitKernel (s - t) (src2, 0) + Ss.splitKernel (s - t) (src3, 0)) hd1 hd23
      have h2 := augYNorm_add_le Ss C.M (Ss.splitKernel (s - t) (src2, 0)) (Ss.splitKernel (s - t) (src3, 0)) hd2 hd3
      linarith only [h1, h2]
    have htriX : ‖(outOf t).1‖ ≤
        ‖(Ss.splitKernel (s - t) (src1, 0)).1‖ +
        ‖(Ss.splitKernel (s - t) (src2, 0)).1‖ +
        ‖(Ss.splitKernel (s - t) (src3, 0)).1‖ := by
      rw [hsplit, Prod.fst_add, Prod.fst_add]
      have h1 := norm_add_le (Ss.splitKernel (s - t) (src1, 0)).1
        ((Ss.splitKernel (s - t) (src2, 0)).1 + (Ss.splitKernel (s - t) (src3, 0)).1)
      have h2 := norm_add_le (Ss.splitKernel (s - t) (src2, 0)).1 (Ss.splitKernel (s - t) (src3, 0)).1
      linarith only [h1, h2]
    -- Common nearby scale comparisons
    have hdiff_vel := Dyn.V.slowPath_near_a_diff hρ hk hpath1 hs ht (by linarith only [has50]) (by linarith only [hat50]) hnear
    have hak : as ^ k ≤ (1 + as) ^ kN := by
      rw [← Real.rpow_natCast]
      exact (Real.rpow_le_rpow has_pos.le (by linarith only [has50]) hk).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith only [has50]) (Nat.le_ceil k))
    have hdiff_le : |at' - as| ≤ Cvel * (1 + as) ^ kN * Ps ^ (-pExp ρ) * |s - t| := by
      calc |at' - as| ≤ Cv * (2 : ℝ) ^ (pExp ρ + k) * as ^ k * Ps ^ (-pExp ρ) * |s - t| := hdiff_vel
        _ = Cvel * as ^ k * Ps ^ (-pExp ρ) * |s - t| := rfl
        _ ≤ Cvel * (1 + as) ^ kN * Ps ^ (-pExp ρ) * |s - t| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hak hCvel_pos.le)
              (Real.rpow_nonneg hPs_pos.le _)) (abs_nonneg _)
    have hPt_le_2Ps : Pt ≤ 2 * Ps :=
      (Dyn.V.Pstar_near_bounds (by linarith only [has50]) (by linarith only [hat50]) hnear).2
    have hΔt_le : Δt ≤ CΔ_near * (1 + as) ^ M₀.deg * Δs := hΔ_near t ht hnear
    have hNt_le : N.eval at' ≤ CN * (2 : ℝ) ^ N.deg * (1 + as) ^ N.deg := by
      have h1 := hN_le at' (by linarith only [hat50])
      have h2 : 1 + at' ≤ 2 * (1 + as) := by linarith only [(abs_le.mp hnear).2, has50]
      calc N.eval at' ≤ CN * (1 + at') ^ N.deg := h1
        _ ≤ CN * (2 * (1 + as)) ^ N.deg := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [hat50]) h2 _) hCN_pos.le
        _ = CN * (2 : ℝ) ^ N.deg * (1 + as) ^ N.deg := by rw [mul_pow]; ring
    have hP1p : Ps * Ps ^ (-pExp ρ) = Ps ^ (1 - pExp ρ) := by
      rw [show (1 : ℝ) - pExp ρ = 1 + (-pExp ρ) by ring, Real.rpow_add hPs_pos, Real.rpow_one]
    have hexp_sig_cKer : Real.exp (σ * as * |s - t|) ≤ Real.exp (cKer * as * |s - t|) :=
      Real.exp_le_exp.mpr (by
        dsimp only [σ]
        have hnn : 0 ≤ cKer * as * |s - t| := mul_nonneg (mul_nonneg hcKer.le has_pos.le) (abs_nonneg _)
        linarith only [hnn])
    -- **Term 1**: `(at' - as) * DW` via `#17 filteredprepv6_nearby_proved` + `KprepY/KprepX`
    have hTerm1 : |s - t| ^ q * Real.exp (σ * as * |s - t|) * Ss.augYNorm C.M (Ss.splitKernel (s - t) (src1, 0)) ≤ dom1Y t ∧
        |s - t| ^ q * Real.exp (σ * as * |s - t|) * ‖(Ss.splitKernel (s - t) (src1, 0)).1‖ ≤ dom1X t := by
      set gu1 : ℝ → ℝ := fun x => dilOp (Wu t) x / (Pt * Δt)
      set gv1 : ℝ → ℝ := fun x => dilOp (Wv t) x / (Pt * Δt)
      have hrat1 : Ps / Pt ≤ 2 := Pstar_div_le_two (by linarith only [has50]) (by linarith only [hat50]) (by rwa [abs_sub_comm])
      have hrat2 : Pt / Ps ≤ 2 := Pstar_div_le_two (by linarith only [hat50]) (by linarith only [has50]) hnear
      have hinv2 : (2 : ℝ)⁻¹ ≤ Ps / Pt := by
        have h1 : Ps / Pt = (Pt / Ps)⁻¹ := (inv_div Pt Ps).symm
        rw [h1]; exact inv_anti₀ (div_pos hPt_pos hPs_pos) hrat2
      have henv1 : ∀ x ≥ (0 : ℝ), |gu1 x| + |gv1 x| ≤ N.eval at' * (1 + x) ^ 4 := by
        intro x hx; dsimp only [gu1, gv1]
        rw [abs_div, abs_div, abs_of_pos (mul_pos hPt_pos hΔt_pos), ← add_div, div_le_iff₀ (mul_pos hPt_pos hΔt_pos)]
        have := (hBds t ht).2.2.2 x hx; linarith only [this, show N.eval at' * (1 + x) ^ 4 * (Pt * Δt) =
          N.eval at' * Pt * Δt * (1 + x) ^ 4 by ring]
      have h17 := (hNear17 (β s) (β t) (hβ_all s hs).2.2.1 (hβ_all t ht).2.2.1
        (by rwa [abs_sub_comm]) hinv2 hrat1 gu1 gv1 (hDWu_t.div_const _) (hDWv_t.div_const _)
        (hBds t ht).2.2.1 henv1).1
      have hd1_sc : d1U t = (fun x => ((at' - as) * (Pt * Δt)) * gu1 x) ∧
          d1V t = (fun x => ((at' - as) * (Pt * Δt)) * gv1 x) := by
        constructor <;> (funext x; dsimp only [d1U, d1V, gu1, gv1]; rw [mul_assoc, mul_div_cancel₀ _ (mul_pos hPt_pos hΔt_pos).ne'])
      have hprep1 : prepFnNorm as Ps C.H C.Jsp C.Kout (d1U t) (d1V t) ≤
          C1 * (1 + as) ^ (kN + M₀.deg) * Nout17.eval as * Δs * Ps ^ (1 - pExp ρ) * |s - t| := by
        rw [hd1_sc.1, hd1_sc.2, prepFnNorm_abs_mul, abs_mul, abs_of_pos (mul_pos hPt_pos hΔt_pos)]
        have hcoef : |at' - as| * (Pt * Δt) ≤ C1 * (1 + as) ^ (kN + M₀.deg) * Δs * Ps ^ (1 - pExp ρ) * |s - t| := by
          calc |at' - as| * (Pt * Δt)
              ≤ (Cvel * (1 + as) ^ kN * Ps ^ (-pExp ρ) * |s - t|) * ((2 * Ps) * (CΔ_near * (1 + as) ^ M₀.deg * Δs)) :=
                mul_le_mul hdiff_le (mul_le_mul hPt_le_2Ps hΔt_le hΔt_pos.le (by positivity)) (by positivity) (by positivity)
            _ = (2 * Cvel * CΔ_near) * ((1 + as) ^ kN * (1 + as) ^ M₀.deg) * Δs * (Ps * Ps ^ (-pExp ρ)) * |s - t| := by ring
            _ = C1 * (1 + as) ^ (kN + M₀.deg) * Δs * Ps ^ (1 - pExp ρ) * |s - t| := by
                rw [← pow_add, hP1p]
        have h1 := mul_le_mul hcoef h17 (by
          unfold prepFnNorm prepNorm
          have a1 : 0 ≤ √Ps * √(∫ x in Ioi (0 : ℝ), (gu1 x ^ 2 + gv1 x ^ 2) * gw as x) := by positivity
          have a2 : 0 ≤ sSup ((fun x => |gu1 x| + |gv1 x|) '' Icc 0 3) :=
            Real.sSup_nonneg fun _ ⟨_, _, h⟩ => h ▸ add_nonneg (abs_nonneg _) (abs_nonneg _)
          have a3 : 0 ≤ Ps ^ C.H * sSup ((fun x => (1 + x) ^ (-C.Jsp) * |gu1 x|) '' Ici (1 + (C.Kout * Real.log Ps - innerC0) / Ps)) := by
            apply mul_nonneg (Real.rpow_nonneg hPs_pos.le _)
            refine Real.sSup_nonneg fun _ ⟨x, hx, h⟩ => h ▸ mul_nonneg (Real.rpow_nonneg ?_ _) (abs_nonneg _)
            have hKout0 : 0 < C.Kout := lt_of_lt_of_le (lt_trans (lt_trans (by linarith only [C.hKf]) C.hK0)
              (lt_trans C.hK01 C.hKin_gt_K1)) C.Kin_le_Kout
            have hlogPs : 1 ≤ Real.log Ps := (Real.le_log_iff_exp_le hPs_pos).mpr (by linarith only [Real.exp_one_lt_d9, hPs8])
            have hnum : -1 ≤ C.Kout * Real.log Ps - innerC0 := by nlinarith only [hKout0, hlogPs, innerC0_bounds.2]
            have hdiv : -1 / Ps ≤ (C.Kout * Real.log Ps - innerC0) / Ps := div_le_div_of_nonneg_right hnum hPs_pos.le
            have h1P : 1 / Ps ≤ 1 := (div_le_one hPs_pos).mpr (by linarith only [hPs8])
            have hx' : 1 + (C.Kout * Real.log Ps - innerC0) / Ps ≤ x := hx
            linarith only [hx', hdiv, h1P, show (-1 : ℝ) / Ps = -(1 / Ps) by ring]
          linarith only [a1, a2, a3]) (by positivity)
        linarith only [h1, show C1 * (1 + as) ^ (kN + M₀.deg) * Δs * Ps ^ (1 - pExp ρ) * |s - t| * Nout17.eval as =
          C1 * (1 + as) ^ (kN + M₀.deg) * Nout17.eval as * Δs * Ps ^ (1 - pExp ρ) * |s - t| by ring]
      obtain ⟨hKY, hKX⟩ := hK_prep (s - t) (d1U t) (d1V t) (hDWu_t.const_mul _).aestronglyMeasurable
        (hDWv_t.const_mul _).aestronglyMeasurable hgl.1
      constructor
      · dsimp only [dom1Y]
        calc |s - t| ^ q * Real.exp (σ * as * |s - t|) * Ss.augYNorm C.M (Ss.splitKernel (s - t) (src1, 0))
            ≤ |s - t| ^ q * Real.exp (cKer * as * |s - t|) *
                (KprepY (s - t) * (C1 * (1 + as) ^ (kN + M₀.deg) * Nout17.eval as * Δs * Ps ^ (1 - pExp ρ) * |s - t|)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hexp_sig_cKer (pow_nonneg (abs_nonneg _) q))
                (hKY.trans (mul_le_mul_of_nonneg_left hprep1 (hK_nn (s - t)).1))
                (R10.y0C2Norm_nonneg _ _ _ _ _) (by positivity)
          _ = C1 * (1 + as) ^ (kN + M₀.deg) * Nout17.eval as * Δs * Ps ^ (1 - pExp ρ) *
                (|s - t| ^ (q + 1) * Real.exp (cKer * as * |s - t|) * KprepY (s - t)) := by rw [pow_succ]; ring
      · dsimp only [dom1X]
        calc |s - t| ^ q * Real.exp (σ * as * |s - t|) * ‖(Ss.splitKernel (s - t) (src1, 0)).1‖
            ≤ |s - t| ^ q * Real.exp (cKer * as * |s - t|) *
                (KprepX (s - t) * (C1 * (1 + as) ^ (kN + M₀.deg) * Nout17.eval as * Δs * Ps ^ (1 - pExp ρ) * |s - t|)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hexp_sig_cKer (pow_nonneg (abs_nonneg _) q))
                (hKX.trans (mul_le_mul_of_nonneg_left hprep1 (hK_nn (s - t)).2.1))
                (norm_nonneg _) (by positivity)
          _ = C1 * (1 + as) ^ (kN + M₀.deg) * Nout17.eval as * Δs * Ps ^ (1 - pExp ρ) *
                (|s - t| ^ (q + 1) * Real.exp (cKer * as * |s - t|) * KprepX (s - t)) := by rw [pow_succ]; ring
    -- **Term 2**: `((μt - μs) * Wu, 0)` via `refMu_near_diff` + `Kord`
    have hTerm2 : |s - t| ^ q * Real.exp (σ * as * |s - t|) *
        (Ss.augYNorm C.M (Ss.splitKernel (s - t) (src2, 0)) + ‖(Ss.splitKernel (s - t) (src2, 0)).1‖) ≤ dom2 t := by
      have hμ_le := hMuDiff ν hν (β s) (β t) (hβ_all s hs).2.2.2.2.2.1 (hβ_all t ht).2.2.2.2.2.1 hnear
      have henv2 : ∀ x ≥ (0 : ℝ), |d2U t x| + |d2V t x| ≤ (|μt - μs| * N.eval at' * Pt * Δt) * (1 + x) ^ 2 := by
        intro x hx; dsimp only [d2U, d2V]; rw [abs_zero, add_zero, abs_mul]
        have h1 := mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (abs_nonneg (Wv t x))).trans ((hBds t ht).2.1 x hx))
          (abs_nonneg (μt - μs))
        linarith only [h1, show |μt - μs| * (N.eval at' * Pt * Δt * (1 + x) ^ 2) =
          (|μt - μs| * N.eval at' * Pt * Δt) * (1 + x) ^ 2 by ring]
      have hx2_2 : x2Norm as (d2U t) (d2V t) ≤
          C2 * (1 + as) ^ (kN + N.deg + M₀.deg) * μs * Δs * Ps ^ (1 - pExp ρ) * |s - t| := by
        have h1 := (hEnv2 (by linarith only [has50]) (by have := N.eval_nonneg (by linarith only [hat50]); positivity)
          (hWu_t.const_mul _) measurable_const henv2).2.2.2
        have hμ_vel : |μt - μs| ≤ (9 * Real.exp 5 * Cvel) * (1 + as) ^ kN * μs * Ps ^ (-pExp ρ) * |s - t| := by
          calc |μt - μs| ≤ 9 * Real.exp 5 * μs * |at' - as| := hμ_le
            _ ≤ 9 * Real.exp 5 * μs * (Cvel * (1 + as) ^ kN * Ps ^ (-pExp ρ) * |s - t|) :=
                mul_le_mul_of_nonneg_left hdiff_le (by positivity)
            _ = (9 * Real.exp 5 * Cvel) * (1 + as) ^ kN * μs * Ps ^ (-pExp ρ) * |s - t| := by ring
        calc x2Norm as (d2U t) (d2V t)
            ≤ Cm2 * (|μt - μs| * N.eval at' * Pt * Δt) := h1
          _ ≤ Cm2 * (((9 * Real.exp 5 * Cvel) * (1 + as) ^ kN * μs * Ps ^ (-pExp ρ) * |s - t|) *
                (CN * (2 : ℝ) ^ N.deg * (1 + as) ^ N.deg) * (2 * Ps) * (CΔ_near * (1 + as) ^ M₀.deg * Δs)) := by
              apply mul_le_mul_of_nonneg_left _ hCm2_pos.le
              have p1 := mul_le_mul hμ_vel hNt_le (N.eval_nonneg (by linarith only [hat50])) (by positivity)
              have p2 := mul_le_mul p1 hPt_le_2Ps hPt_pos.le (by positivity)
              exact mul_le_mul p2 hΔt_le hΔt_pos.le (by positivity)
          _ = (18 * Real.exp 5 * Cvel * Cm2 * CN * (2 : ℝ) ^ N.deg * CΔ_near) *
                ((1 + as) ^ kN * (1 + as) ^ N.deg * (1 + as) ^ M₀.deg) * μs * Δs * (Ps * Ps ^ (-pExp ρ)) * |s - t| := by ring
          _ = C2 * (1 + as) ^ (kN + N.deg + M₀.deg) * μs * Δs * Ps ^ (1 - pExp ρ) * |s - t| := by
              rw [← pow_add, ← pow_add, hP1p]
      have hord := hK_ord (s - t) (d2U t) (d2V t) (hWu_t.const_mul _).aestronglyMeasurable
        measurable_const.aestronglyMeasurable hgl.2.1
      dsimp only [dom2]
      calc |s - t| ^ q * Real.exp (σ * as * |s - t|) *
            (Ss.augYNorm C.M (Ss.splitKernel (s - t) (src2, 0)) + ‖(Ss.splitKernel (s - t) (src2, 0)).1‖)
          ≤ |s - t| ^ q * Real.exp (cKer * as * |s - t|) *
              (Kord (s - t) * (C2 * (1 + as) ^ (kN + N.deg + M₀.deg) * μs * Δs * Ps ^ (1 - pExp ρ) * |s - t|)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexp_sig_cKer (pow_nonneg (abs_nonneg _) q))
              (hord.trans (mul_le_mul_of_nonneg_left hx2_2 (hK_nn (s - t)).2.2.2))
              (add_nonneg (R10.y0C2Norm_nonneg _ _ _ _ _) (norm_nonneg _)) (by positivity)
        _ = C2 * (1 + as) ^ (kN + N.deg + M₀.deg) * μs * Δs * Ps ^ (1 - pExp ρ) *
              (|s - t| ^ (q + 1) * Real.exp (cKer * as * |s - t|) * Kord (s - t)) := by rw [pow_succ]; ring
    -- **Term 3**: `(-rFn, ν⁻¹ rFn)` via `#6 reactbridgev5:near` (at `H = 1`) + `Kburn`
    have hTerm3 : |s - t| ^ q * Real.exp (σ * as * |s - t|) *
        (Ss.augYNorm C.M (Ss.splitKernel (s - t) (src3, 0)) + ‖(Ss.splitKernel (s - t) (src3, 0)).1‖) ≤ dom3 t := by
      -- Verify hypotheses of `hNear6` at `(β s, β t, Wu t, Wv t)`
      have hW_vec : ∀ x, 0 ≤ x → √(Wu t x ^ 2 + Wv t x ^ 2) ≤ (N.eval at' * Δt) * Pt ^ (1 : ℝ) * (1 + x) ^ (2 : ℝ) := by
        intro x hx
        rw [Real.rpow_one, Real.rpow_two]
        have hsq : √(Wu t x ^ 2 + Wv t x ^ 2) ≤ |Wu t x| + |Wv t x| := by
          rw [Real.sqrt_le_left (by positivity), ← sq_abs (Wu t x), ← sq_abs (Wv t x)]
          nlinarith only [abs_nonneg (Wu t x), abs_nonneg (Wv t x)]
        exact hsq.trans (((hBds t ht).2.1 x hx).trans_eq (by ring))
      obtain ⟨hHalf_sum, hHalf_bd⟩ := hPhys2 (by linarith only [hat50]) hPt_pos hWu_t hWv_t hW_vec
      have hHalf_u : IntegrableOn (fun x => Wu t x ^ 2 * gwHalf at' x) (Ioi 0) :=
        hHalf_sum.mono' ((hWu_t.pow_const 2).mul (continuous_gwHalf at').measurable).aestronglyMeasurable
          ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x _ => by
            rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gwHalf_pos at' x).le), gwHalf_eq_gw]
            exact mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg (Wv t x)]) (gw_pos _ x).le))
      have hHalf_v : IntegrableOn (fun x => Wv t x ^ 2 * gwHalf at' x) (Ioi 0) :=
        hHalf_sum.mono' ((hWv_t.pow_const 2).mul (continuous_gwHalf at').measurable).aestronglyMeasurable
          ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x _ => by
            rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gwHalf_pos at' x).le), gwHalf_eq_gw]
            exact mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg (Wu t x)]) (gw_pos _ x).le))
      have hEtWu_int : IntegrableOn (fun x => (√(Et x) * Wu t x) ^ 2 * gw at' x) (Ioi 0) := by
        have henv_eu : ∀ x ≥ (0 : ℝ), |√(Et x) * Wu t x| + |(0 : ℝ)| ≤
            (Real.exp at' * N.eval at' * Pt * Δt) * (1 + x) ^ 2 := by
          intro x hx; rw [abs_zero, add_zero, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          have hEt_le : √(Et x) ≤ Real.exp at' := by
            have := Real.sqrt_le_sqrt (hEglob ν hν (β t) (hβ_all t ht).2.2.2.2.2.2.1 x hx)
            rwa [← Real.exp_half, show 2 * at' / 2 = at' by ring] at this
          have hWu_le : |Wu t x| ≤ N.eval at' * Pt * Δt * (1 + x) ^ 2 :=
            (le_add_of_nonneg_right (abs_nonneg (Wv t x))).trans ((hBds t ht).2.1 x hx)
          exact (mul_le_mul hEt_le hWu_le (abs_nonneg _) (Real.exp_pos _).le).trans_eq (by ring)
        exact (hEnv2 (by linarith only [hat50]) (by have := N.eval_nonneg (by linarith only [hat50]); positivity)
          ((Real.continuous_sqrt.comp hEt_c).measurable.mul hWu_t) measurable_const henv_eu).2.1
      have hstrip_sub : stripSet Pt K₁ ⊆ Icc (0 : ℝ) 2 := by
        intro x hx
        have hst := hst_small ν hν (β t) (hβ_all t ht).2.2.2.2.2.2.2.2.2.2.2.1
        rw [hQst_eval, Real.rpow_neg hβt_pos.le, Real.rpow_one] at hst
        have hlogPt : Real.log Pt ≤ 3 * at' := by
          have h1 : Pt ≤ Real.exp (3 * at') := by
            have h2 := hsc_t.2.2.2.2.1
            have hβe : β t ≤ Real.exp at' := by rw [← Real.exp_log hβt_pos]; exact Real.exp_le_exp.mpr hsc_t.2.1
            have h2a : 2 * at' ≤ Real.exp (2 * at') := by linarith only [Real.add_one_le_exp (2 * at'), hat50]
            calc Pt ≤ 2 * β t * at' := h2
              _ = β t * (2 * at') := by ring
              _ ≤ Real.exp at' * Real.exp (2 * at') := mul_le_mul hβe h2a (by linarith only [hat50]) (Real.exp_pos _).le
              _ = Real.exp (3 * at') := by rw [← Real.exp_add]; congr 1; ring
          have := Real.log_le_log hPt_pos h1; rwa [Real.log_exp] at this
        have hnum : Pt * |x - 1| ≤ |innerC0| + 1 + 3 * K₁ * at' := by
          have h1 : |Pt * (x - 1)| ≤ |innerC0 + Pt * (x - 1)| + |innerC0| := by
            have := abs_sub (innerC0 + Pt * (x - 1)) innerC0
            simpa only [add_sub_cancel_left] using this
          rw [abs_mul, abs_of_pos hPt_pos] at h1
          have h2 : |innerC0 + Pt * (x - 1)| ≤ K₁ * Real.log Pt := hx.2
          have h3 : K₁ * Real.log Pt ≤ 3 * K₁ * at' := by nlinarith only [hlogPt, hK₁_pos]
          linarith only [h1, h2, h3]
        have hxm1 : |x - 1| ≤ 1 / 2 := by
          have hβP : (β t)⁻¹ ≥ Pt⁻¹ := inv_anti₀ hβt_pos hsc_t.2.2.2.2.2.1
          have h1 : |x - 1| ≤ (|innerC0| + 1 + 3 * K₁ * at') * Pt⁻¹ := by
            rw [← div_eq_mul_inv]; exact (le_div_iff₀' hPt_pos).mpr hnum
          have h2 : (|innerC0| + 1 + 3 * K₁ * at') * Pt⁻¹ ≤ (|innerC0| + 1 + 3 * K₁ * at') * (β t)⁻¹ :=
            mul_le_mul_of_nonneg_left hβP (by positivity)
          exact h1.trans (h2.trans hst)
        exact ⟨hx.1, by linarith only [(abs_le.mp hxm1).2]⟩
      have hWv_bdd : BddAbove ((fun x => |Wv t x|) '' stripSet Pt K₁) := by
        refine ⟨N.eval at' * Pt * Δt * (1 + 2) ^ 2, ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        have hxm := hstrip_sub hx
        have h1 : |Wv t x| ≤ N.eval at' * Pt * Δt * (1 + x) ^ 2 :=
          (le_add_of_nonneg_left (abs_nonneg (Wu t x))).trans ((hBds t ht).2.1 x hxm.1)
        exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [hxm.1]) (by linarith only [hxm.2]) 2)
          (by have := N.eval_nonneg (by linarith only [hat50]); positivity))
      obtain ⟨hHts_int, hHts_bd⟩ := hNear6 (β s) (β t) (hβ_all s hs).2.1 (hβ_all t ht).2.1
        (by rwa [abs_sub_comm]) (Wu t) (Wv t) hWu_t.aestronglyMeasurable hWv_t.aestronglyMeasurable
        hWv_bdd hEtWu_int hHalf_u hHalf_v
      -- Bound `reactBridgeZ ν (β t) 1 K₁ (Wu t) (Wv t) ≤ (1 + Cpr2) * N.eval at' * Δt`
      have hZ_bd : reactBridgeZ ν (β t) 1 K₁ (Wu t) (Wv t) ≤ (1 + Cpr2) * N.eval at' * Δt := by
        unfold reactBridgeZ
        have hst_le : sSup ((fun x => |Wv t x|) '' stripSet Pt K₁) ≤ stripSupFn Pt K₁ (Wu t) (Wv t) := by
          unfold stripSupFn
          by_cases hne : (stripSet Pt K₁).Nonempty
          · refine csSup_le (hne.image _) ?_
            rintro _ ⟨x, hx, rfl⟩
            have hbdd_max : BddAbove ((fun y => max |Wu t y| |Wv t y|) '' stripSet Pt K₁) := by
              refine ⟨N.eval at' * Pt * Δt * (1 + 2) ^ 2, ?_⟩
              rintro _ ⟨y, hy, rfl⟩
              have hym := hstrip_sub hy
              have h1 : max |Wu t y| |Wv t y| ≤ |Wu t y| + |Wv t y| :=
                max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
              exact h1.trans (((hBds t ht).2.1 y hym.1).trans
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [hym.1]) (by linarith only [hym.2]) 2)
                  (by have := N.eval_nonneg (by linarith only [hat50]); positivity)))
            exact (le_max_right |Wu t x| |Wv t x|).trans (le_csSup hbdd_max ⟨x, hx, rfl⟩)
          · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, Set.image_empty, Real.sSup_empty]
        have hres_le : Pt ^ (-(1 : ℝ)) * √(xTildeNorm at' (Wu t) ^ 2 + xTildeNorm at' (Wv t) ^ 2) ≤
            Cpr2 * (N.eval at' * Δt) := by
          have hIu_nn : 0 ≤ ∫ x in Ioi (0 : ℝ), Wu t x ^ 2 * gwHalf at' x :=
            setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (gwHalf_pos at' x).le
          have hIv_nn : 0 ≤ ∫ x in Ioi (0 : ℝ), Wv t x ^ 2 * gwHalf at' x :=
            setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (gwHalf_pos at' x).le
          have hsum_eq : xTildeNorm at' (Wu t) ^ 2 + xTildeNorm at' (Wv t) ^ 2 =
              ∫ x in Ioi (0 : ℝ), (Wu t x ^ 2 + Wv t x ^ 2) * gw (at' / 2) x := by
            unfold xTildeNorm; rw [Real.sq_sqrt hIu_nn, Real.sq_sqrt hIv_nn, ← integral_add hHalf_u hHalf_v]
            exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by
              simp only [gwHalf_eq_gw]; ring
          rw [hsum_eq, Real.rpow_neg hPt_pos.le, Real.rpow_one]
          rw [Real.rpow_one] at hHalf_bd
          have hmul := mul_le_mul_of_nonneg_left hHalf_bd (inv_pos.mpr hPt_pos).le
          have hrew : Pt⁻¹ * (Cpr2 * (N.eval at' * Δt) * Pt) = Cpr2 * (N.eval at' * Δt) := by
            rw [mul_comm Pt⁻¹, mul_assoc, mul_inv_cancel₀ hPt_pos.ne', mul_one]
          linarith only [hmul, hrew]
        have hmain := (hBds t ht).1
        linarith only [hst_le, hmain, hres_le]
      -- Bound `δ = |log βt - log βs|` and absorb `exp(N₁(as) * Ps * δ)` into `exp((cKer / 4) * as * |s - t|)`
      set δ := |Real.log (β t) - Real.log (β s)|
      have hδ_le : δ ≤ Cδ * (1 + as) ^ kN * Ps ^ (-pExp ρ) * |s - t| := by
        have h1 := ((hLip ν hν).2 (β s) (β t) (hβ_all s hs).2.2.2.2.1 (hβ_all t ht).2.2.2.2.1).1
        have h2 : δ ≤ (10 / 19 : ℝ) * |at' - as| := by linarith only [h1]
        calc δ ≤ (10 / 19 : ℝ) * (Cvel * (1 + as) ^ kN * Ps ^ (-pExp ρ) * |s - t|) :=
              h2.trans (mul_le_mul_of_nonneg_left hdiff_le (by norm_num))
          _ = Cδ * (1 + as) ^ kN * Ps ^ (-pExp ρ) * |s - t| := by dsimp only [Cδ]; ring
      have hexp_N1 : Real.exp (N₁.eval as * Ps * δ) ≤ Real.exp ((cKer / 4) * as * |s - t|) := by
        apply Real.exp_le_exp.mpr
        have h1 : N₁.eval as * Ps * δ ≤ Qexp.eval as * Ps ^ (1 - pExp ρ) * |s - t| := by
          rw [hQexp_eval]
          calc N₁.eval as * Ps * δ
              ≤ N₁.eval as * Ps * (Cδ * (1 + as) ^ kN * Ps ^ (-pExp ρ) * |s - t|) :=
                mul_le_mul_of_nonneg_left hδ_le (mul_nonneg (N₁.eval_nonneg has_pos.le) hPs_pos.le)
            _ = N₁.eval as * (Cδ * (1 + as) ^ kN) * (Ps * Ps ^ (-pExp ρ)) * |s - t| := by ring
            _ = N₁.eval as * (Cδ * (1 + as) ^ kN) * Ps ^ (1 - pExp ρ) * |s - t| := by rw [hP1p]
        have h2 : Qexp.eval as * Ps ^ (1 - pExp ρ) ≤ (cKer / 4) * as := by
          have hPβ : Ps ^ (1 - pExp ρ) ≤ (β s) ^ (-(pExp ρ - 1)) := by
            rw [show -(pExp ρ - 1) = 1 - pExp ρ by ring]
            exact Real.rpow_le_rpow_of_nonpos hβs_pos hsc_s.2.2.2.2.2.1 (by linarith only [hp1])
          have hsm_e := hexp_small ν hν (β s) (hβ_all s hs).2.2.2.2.2.2.2.2.2.2.1
          exact (mul_le_mul_of_nonneg_left hPβ (Qexp.eval_nonneg has_pos.le)).trans
            (hsm_e.trans (le_mul_of_one_le_right (by positivity) (by linarith only [has50])))
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
      have hHts_final : xNorm as (fun x => (√(Es x))⁻¹ * rFn t x) ≤
          C3 * (1 + as) ^ (kN + N.deg + M₀.deg) * N₁.eval as * Δs * Ps ^ (-pExp ρ) * |s - t| *
            Real.exp ((cKer / 4) * as * |s - t|) := by
        have h1 : N₁.eval as * δ * Real.exp (N₁.eval as * Ps * δ) * reactBridgeZ ν (β t) 1 K₁ (Wu t) (Wv t) ≤
            N₁.eval as * (Cδ * (1 + as) ^ kN * Ps ^ (-pExp ρ) * |s - t|) * Real.exp ((cKer / 4) * as * |s - t|) *
              ((1 + Cpr2) * (CN * (2 : ℝ) ^ N.deg * (1 + as) ^ N.deg) * (CΔ_near * (1 + as) ^ M₀.deg * Δs)) := by
          have hZ2 : reactBridgeZ ν (β t) 1 K₁ (Wu t) (Wv t) ≤
              (1 + Cpr2) * (CN * (2 : ℝ) ^ N.deg * (1 + as) ^ N.deg) * (CΔ_near * (1 + as) ^ M₀.deg * Δs) :=
            hZ_bd.trans (mul_le_mul (mul_le_mul_of_nonneg_left hNt_le (by positivity)) hΔt_le hΔt_pos.le (by positivity))
          have hZ_nn : 0 ≤ reactBridgeZ ν (β t) 1 K₁ (Wu t) (Wv t) := by
            unfold reactBridgeZ
            have a1 : 0 ≤ sSup ((fun x => |Wv t x|) '' stripSet Pt K₁) :=
              Real.sSup_nonneg fun _ ⟨_, _, h⟩ => h ▸ abs_nonneg _
            linarith only [a1, xNorm_nonneg at' (fun x => √(Et x) * Wu t x),
              mul_nonneg (Real.rpow_nonneg hPt_pos.le (-1 : ℝ)) (Real.sqrt_nonneg (xTildeNorm at' (Wu t) ^ 2 + xTildeNorm at' (Wv t) ^ 2))]
          have p1 := mul_le_mul_of_nonneg_left hδ_le (N₁.eval_nonneg has_pos.le)
          have hN₁_nn := N₁.eval_nonneg has_pos.le
          have p2 := mul_le_mul p1 hexp_N1 (Real.exp_pos _).le (by positivity)
          exact mul_le_mul p2 hZ2 hZ_nn (by positivity)
        have hrew : N₁.eval as * (Cδ * (1 + as) ^ kN * Ps ^ (-pExp ρ) * |s - t|) * Real.exp ((cKer / 4) * as * |s - t|) *
              ((1 + Cpr2) * (CN * (2 : ℝ) ^ N.deg * (1 + as) ^ N.deg) * (CΔ_near * (1 + as) ^ M₀.deg * Δs)) =
            C3 * (1 + as) ^ (kN + N.deg + M₀.deg) * N₁.eval as * Δs * Ps ^ (-pExp ρ) * |s - t| *
              Real.exp ((cKer / 4) * as * |s - t|) := by
          dsimp only [C3]; rw [pow_add, pow_add]; ring
        exact hHts_bd.trans (h1.trans_eq hrew)
      have hburn := hK_burn (s - t) (rFn t) hr_t.aestronglyMeasurable hHts_int
      have hsrc3_eq : src3 = (R10.toLpOU as (fun x => -(rFn t x : ℂ)),
          R10.toLpOU as (fun x => ((ν⁻¹ : ℝ) : ℂ) * (rFn t x : ℂ))) := by
        dsimp only [src3, d3U, d3V]
        exact Prod.ext
          (congrArg (R10.toLpOU as) (funext fun x => Complex.ofReal_neg (rFn t x)))
          (congrArg (R10.toLpOU as) (funext fun x => Complex.ofReal_mul ν⁻¹ (rFn t x)))
      have hexp_comb : Real.exp (σ * as * |s - t|) * Real.exp ((cKer / 4) * as * |s - t|) ≤ Real.exp (cKer * as * |s - t|) := by
        dsimp only [σ]; rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
        have hnn : 0 ≤ cKer * as * |s - t| := mul_nonneg (mul_nonneg hcKer.le has_pos.le) (abs_nonneg _)
        linarith only [hnn]
      dsimp only [dom3]
      rw [hsrc3_eq]
      calc |s - t| ^ q * Real.exp (σ * as * |s - t|) *
            (Ss.augYNorm C.M (Ss.splitKernel (s - t)
              ((R10.toLpOU as (fun x => -(rFn t x : ℂ)),
                R10.toLpOU as (fun x => ((ν⁻¹ : ℝ) : ℂ) * (rFn t x : ℂ))), 0)) +
              ‖(Ss.splitKernel (s - t)
                ((R10.toLpOU as (fun x => -(rFn t x : ℂ)),
                  R10.toLpOU as (fun x => ((ν⁻¹ : ℝ) : ℂ) * (rFn t x : ℂ))), 0)).1‖)
          ≤ |s - t| ^ q * Real.exp (σ * as * |s - t|) *
              (Kburn (s - t) * (C3 * (1 + as) ^ (kN + N.deg + M₀.deg) * N₁.eval as * Δs * Ps ^ (-pExp ρ) * |s - t| *
                Real.exp ((cKer / 4) * as * |s - t|))) :=
            mul_le_mul_of_nonneg_left (hburn.trans (mul_le_mul_of_nonneg_left hHts_final (hK_nn (s - t)).2.2.1)) (by positivity)
        _ = C3 * (1 + as) ^ (kN + N.deg + M₀.deg) * N₁.eval as * Δs * Ps ^ (-pExp ρ) *
              (|s - t| ^ (q + 1) * (Real.exp (σ * as * |s - t|) * Real.exp ((cKer / 4) * as * |s - t|)) * Kburn (s - t)) := by
            rw [pow_succ]; ring
        _ ≤ C3 * (1 + as) ^ (kN + N.deg + M₀.deg) * N₁.eval as * Δs * Ps ^ (-pExp ρ) *
              (|s - t| ^ (q + 1) * Real.exp (cKer * as * |s - t|) * Kburn (s - t)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_comb
              (pow_nonneg (abs_nonneg _) (q + 1))) (hK_nn (s - t)).2.2.1)
              (by have := N₁.eval_nonneg has_pos.le; positivity)
    -- Combine Terms 1, 2, 3
    have hw_nn : 0 ≤ |s - t| ^ q * Real.exp (σ * as * |s - t|) := by positivity
    constructor
    · dsimp only [intY]
      have h1 := mul_le_mul_of_nonneg_left htriY hw_nn
      have h2 : |s - t| ^ q * Real.exp (σ * as * |s - t|) * Ss.augYNorm C.M (Ss.splitKernel (s - t) (src2, 0)) ≤ dom2 t :=
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hw_nn).trans hTerm2
      have h3 : |s - t| ^ q * Real.exp (σ * as * |s - t|) * Ss.augYNorm C.M (Ss.splitKernel (s - t) (src3, 0)) ≤ dom3 t :=
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hw_nn).trans hTerm3
      linarith only [h1, hTerm1.1, h2, h3]
    · dsimp only [intX]
      have h1 := mul_le_mul_of_nonneg_left htriX hw_nn
      have h2 : |s - t| ^ q * Real.exp (σ * as * |s - t|) * ‖(Ss.splitKernel (s - t) (src2, 0)).1‖ ≤ dom2 t :=
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (R10.y0C2Norm_nonneg _ _ _ _ _)) hw_nn).trans hTerm2
      have h3 : |s - t| ^ q * Real.exp (σ * as * |s - t|) * ‖(Ss.splitKernel (s - t) (src3, 0)).1‖ ≤ dom3 t :=
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (R10.y0C2Norm_nonneg _ _ _ _ _)) hw_nn).trans hTerm3
      linarith only [h1, hTerm1.2, h2, h3]
  -- Separated-pair bound (`1 < |at' - as|`) via `Kord` + `slowPath_far_absorption_const`
  have hfar_pt : ∀ t ∈ Icc s₀ s₁, 1 < |refA ν (β t) - as| → intY t + intX t ≤ domFar t := by
    intro t ht hsep
    have hWu_t : Measurable (Wu t) := hWu_m.comp (measurable_const.prodMk measurable_id)
    have hWv_t : Measurable (Wv t) := hWv_m.comp (measurable_const.prodMk measurable_id)
    have hDWu_t : Measurable (dilOp (Wu t)) := hDWu_m.comp (measurable_const.prodMk measurable_id)
    have hDWv_t : Measurable (dilOp (Wv t)) := hDWv_m.comp (measurable_const.prodMk measurable_id)
    have hEt_c : Continuous (profEvalE ν (β t)) := Real.continuous_exp.comp (hsm ν hν (β t) (hβ_all t ht).2.2.2.2.2.2.2.2.2.1).2.2.continuous
    have hEs_c : Continuous Es := Real.continuous_exp.comp (hsm ν hν (β s) (hβ_all s hs).2.2.2.2.2.2.2.2.2.1).2.2.continuous
    have hft_c : Continuous (profF ν (β t)) := (hsm ν hν (β t) (hβ_all t ht).2.2.2.2.2.2.2.2.2.1).2.1.continuous
    have hfs_c : Continuous fs := (hsm ν hν (β s) (hβ_all s hs).2.2.2.2.2.2.2.2.2.1).2.1.continuous
    have hr_t : Measurable (rFn t) :=
      ((hEt_c.sub hEs_c).measurable.mul hWu_t).add (((hEt_c.mul hft_c).sub (hEs_c.mul hfs_c)).measurable.mul hWv_t)
    have hdU_m : Measurable (dU t) := ((hDWu_t.const_mul _).add (hWu_t.const_mul _)).sub hr_t
    have hdV_m : Measurable (dV t) := (hDWv_t.const_mul _).add (hr_t.const_mul _)
    have hgl := hglob t ht
    have hord := hK_ord (s - t) (dU t) (dV t) hdU_m.aestronglyMeasurable hdV_m.aestronglyMeasurable hgl.2.2.2.1
    have hat50 : 50000 ≤ refA ν (β t) := (hS ν hν (β t) (hβ_all t ht).2.2.2.1).1
    have habs := hAbs_J hρ rfl hpath1 hs ht (by linarith only [has50]) (by linarith only [hat50]) hsep
    have hexp_split : Real.exp (σ * as * |s - t|) ≤
        Real.exp (cKer * as * |s - t|) * Real.exp (-(cKer / 2 * as * |s - t|)) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have hnn : 0 ≤ cKer * as * |s - t| := mul_nonneg (mul_nonneg hcKer.le has_pos.le) (abs_nonneg _)
      dsimp only [σ]; linarith only [hnn]
    dsimp only [intY, intX, domFar]
    have hcomb : |s - t| ^ q * Real.exp (σ * as * |s - t|) * Ss.augYNorm C.M (outOf t) +
        |s - t| ^ q * Real.exp (σ * as * |s - t|) * ‖(outOf t).1‖ =
        |s - t| ^ q * Real.exp (σ * as * |s - t|) * (Ss.augYNorm C.M (outOf t) + ‖(outOf t).1‖) := by ring
    rw [hcomb]
    calc |s - t| ^ q * Real.exp (σ * as * |s - t|) * (Ss.augYNorm C.M (outOf t) + ‖(outOf t).1‖)
        ≤ |s - t| ^ q * (Real.exp (cKer * as * |s - t|) * Real.exp (-(cKer / 2 * as * |s - t|))) *
            (Kord (s - t) * (Csep * (1 + max as (refA ν (β t))) ^ d_sep * Real.exp (D_sep * max as (refA ν (β t))) * Δs)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp_split (pow_nonneg (abs_nonneg _) q))
            (hord.trans (mul_le_mul_of_nonneg_left hgl.2.2.2.2 (hK_nn (s - t)).2.2.2))
            (add_nonneg (R10.y0C2Norm_nonneg _ _ _ _ _) (norm_nonneg _)) (by positivity)
      _ = Csep * Δs * (Real.exp (-(cKer / 2 * as * |s - t|)) * (1 + max as (refA ν (β t))) ^ d_sep *
            Real.exp (D_sep * max as (refA ν (β t)))) *
            (|s - t| ^ q * Real.exp (cKer * as * |s - t|) * Kord (s - t)) := by ring
      _ ≤ Csep * Δs * (C_J * Ps ^ (-J_far)) * (|s - t| ^ q * Real.exp (cKer * as * |s - t|) * Kord (s - t)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habs (by positivity))
            (mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) q) (Real.exp_pos _).le) (hK_nn (s - t)).2.2.2)
      _ = Csep * C_J * Δs * Ps ^ (-J_far) * (|s - t| ^ q * Real.exp (cKer * as * |s - t|) * Kord (s - t)) := by ring
  -- Integrability and final Bochner integral bounds
  have hdom1Y_int : Integrable dom1Y := ((hM_prepY (q + 1)).1.comp_sub_left s).const_mul _
  have hdom1X_int : Integrable dom1X := ((hM_prepX (q + 1)).1.comp_sub_left s).const_mul _
  have hdom2_int : Integrable dom2 := ((hM_ord (q + 1)).1.comp_sub_left s).const_mul _
  have hdom3_int : Integrable dom3 := ((hM_burn (q + 1)).1.comp_sub_left s).const_mul _
  have hdomF_int : Integrable domFar := ((hM_ord q).1.comp_sub_left s).const_mul _
  have hdom1Y_nn : ∀ t, 0 ≤ dom1Y t := fun t => mul_nonneg (by have := Nout17.eval_nonneg has_pos.le; positivity)
    (mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le) (hK_nn (s - t)).1)
  have hdom1X_nn : ∀ t, 0 ≤ dom1X t := fun t => mul_nonneg (by have := Nout17.eval_nonneg has_pos.le; positivity)
    (mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le) (hK_nn (s - t)).2.1)
  have hdom2_nn : ∀ t, 0 ≤ dom2 t := fun t => mul_nonneg (by positivity)
    (mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le) (hK_nn (s - t)).2.2.2)
  have hdom3_nn : ∀ t, 0 ≤ dom3 t := fun t => mul_nonneg (by have := N₁.eval_nonneg has_pos.le; positivity)
    (mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le) (hK_nn (s - t)).2.2.1)
  have hdomF_nn : ∀ t, 0 ≤ domFar t := fun t => mul_nonneg (by positivity)
    (mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le) (hK_nn (s - t)).2.2.2)
  have hintY_nn : ∀ t, 0 ≤ intY t := fun t => mul_nonneg (by positivity) (R10.y0C2Norm_nonneg _ _ _ _ _)
  have hintX_nn : ∀ t, 0 ≤ intX t := fun t => mul_nonneg (by positivity) (norm_nonneg _)
  have hintY_dom : ∀ t ∈ Icc s₀ s₁, intY t ≤ ((dom1Y t + dom2 t) + dom3 t) + domFar t := fun t ht => by
    rcases le_or_gt |refA ν (β t) - as| 1 with h | h
    · linarith only [(hnear_pt t ht h).1, hdomF_nn t]
    · linarith only [hfar_pt t ht h, hintX_nn t, hdom1Y_nn t, hdom2_nn t, hdom3_nn t]
  have hintX_dom : ∀ t ∈ Icc s₀ s₁, intX t ≤ ((dom1X t + dom2 t) + dom3 t) + domFar t := fun t ht => by
    rcases le_or_gt |refA ν (β t) - as| 1 with h | h
    · linarith only [(hnear_pt t ht h).2, hdomF_nn t]
    · linarith only [hfar_pt t ht h, hintY_nn t, hdom1X_nn t, hdom2_nn t, hdom3_nn t]
  have hdom12Y_int : Integrable (fun t => dom1Y t + dom2 t) := hdom1Y_int.add hdom2_int
  have hdom123Y_int : Integrable (fun t => (dom1Y t + dom2 t) + dom3 t) := hdom12Y_int.add hdom3_int
  have hdomY_int : Integrable (fun t => ((dom1Y t + dom2 t) + dom3 t) + domFar t) := hdom123Y_int.add hdomF_int
  have hdom12X_int : Integrable (fun t => dom1X t + dom2 t) := hdom1X_int.add hdom2_int
  have hdom123X_int : Integrable (fun t => (dom1X t + dom2 t) + dom3 t) := hdom12X_int.add hdom3_int
  have hdomX_int : Integrable (fun t => ((dom1X t + dom2 t) + dom3 t) + domFar t) := hdom123X_int.add hdomF_int
  have hintY_Icc : IntegrableOn intY (Icc s₀ s₁) :=
    hdomY_int.integrableOn.mono' hintY_m ((ae_restrict_iff' measurableSet_Icc).mpr
      (Eventually.of_forall fun t ht => by rw [Real.norm_of_nonneg (hintY_nn t)]; exact hintY_dom t ht))
  have hintX_Icc : IntegrableOn intX (Icc s₀ s₁) :=
    hdomX_int.integrableOn.mono' hintX_m ((ae_restrict_iff' measurableSet_Icc).mpr
      (Eventually.of_forall fun t ht => by rw [Real.norm_of_nonneg (hintX_nn t)]; exact hintX_dom t ht))
  -- Evaluate the 5 global dominant integrals
  have hI1Y : ∫ t, dom1Y t ≤ (P_t1.eval as * Δs / as ^ (q + 1)) * Ps ^ (-pExp ρ) := by
    dsimp only [dom1Y]
    rw [integral_const_mul, MeasureTheory.integral_sub_left_eq_self
      (fun T => |T| ^ (q + 1) * Real.exp (cKer * as * |T|) * KprepY T) volume s]
    have h1 := mul_le_mul_of_nonneg_left (hM_prepY (q + 1)).2
      (by have := Nout17.eval_nonneg has_pos.le; positivity : 0 ≤ C1 * (1 + as) ^ (kN + M₀.deg) * Nout17.eval as * Δs * Ps ^ (1 - pExp ρ))
    have hPdiv : Ps ^ (1 - pExp ρ) / Ps = Ps ^ (-pExp ρ) := by
      rw [show (1 : ℝ) - pExp ρ = 1 + (-pExp ρ) by ring, Real.rpow_add hPs_pos, Real.rpow_one,
        mul_div_cancel_left₀ _ hPs_pos.ne']
    have hPt1_eq : P_t1.eval as = C1 * (1 + as) ^ (kN + M₀.deg) * Nout17.eval as * (Nprep (q + 1)).eval as := by
      simp only [P_t1, PosPoly.eval_mul, PosPoly.eval_oneAddPow]
    rw [hPt1_eq]
    calc C1 * (1 + as) ^ (kN + M₀.deg) * Nout17.eval as * Δs * Ps ^ (1 - pExp ρ) *
          (∫ T, |T| ^ (q + 1) * Real.exp (cKer * as * |T|) * KprepY T)
        ≤ C1 * (1 + as) ^ (kN + M₀.deg) * Nout17.eval as * Δs * Ps ^ (1 - pExp ρ) *
          ((Nprep (q + 1)).eval as / (Ps * as ^ (q + 1))) := h1
      _ = (C1 * (1 + as) ^ (kN + M₀.deg) * Nout17.eval as * (Nprep (q + 1)).eval as * Δs / as ^ (q + 1)) *
          (Ps ^ (1 - pExp ρ) / Ps) := by ring
      _ = _ := by rw [hPdiv]
  have hI1X : ∫ t, dom1X t ≤ (P_t1.eval as * Δs / as ^ (q + 1)) * Ps ^ (1 - pExp ρ) := by
    dsimp only [dom1X]
    rw [integral_const_mul, MeasureTheory.integral_sub_left_eq_self
      (fun T => |T| ^ (q + 1) * Real.exp (cKer * as * |T|) * KprepX T) volume s]
    have h1 := mul_le_mul_of_nonneg_left (hM_prepX (q + 1)).2
      (by have := Nout17.eval_nonneg has_pos.le; positivity : 0 ≤ C1 * (1 + as) ^ (kN + M₀.deg) * Nout17.eval as * Δs * Ps ^ (1 - pExp ρ))
    have hPt1_eq : P_t1.eval as = C1 * (1 + as) ^ (kN + M₀.deg) * Nout17.eval as * (Nprep (q + 1)).eval as := by
      simp only [P_t1, PosPoly.eval_mul, PosPoly.eval_oneAddPow]
    rw [hPt1_eq]; linarith only [h1, show C1 * (1 + as) ^ (kN + M₀.deg) * Nout17.eval as * Δs * Ps ^ (1 - pExp ρ) *
      ((Nprep (q + 1)).eval as / as ^ (q + 1)) =
      (C1 * (1 + as) ^ (kN + M₀.deg) * Nout17.eval as * (Nprep (q + 1)).eval as * Δs / as ^ (q + 1)) * Ps ^ (1 - pExp ρ) by ring]
  have hI2 : ∫ t, dom2 t ≤ (P_t2.eval as * Δs / as ^ (q + 1)) * (μs * Ps ^ (2 - pExp ρ)) := by
    dsimp only [dom2]
    rw [integral_const_mul, MeasureTheory.integral_sub_left_eq_self
      (fun T => |T| ^ (q + 1) * Real.exp (cKer * as * |T|) * Kord T) volume s]
    have h1 := mul_le_mul_of_nonneg_left (hM_ord (q + 1)).2
      (by positivity : 0 ≤ C2 * (1 + as) ^ (kN + N.deg + M₀.deg) * μs * Δs * Ps ^ (1 - pExp ρ))
    have hP2p : Ps ^ (1 - pExp ρ) * Ps = Ps ^ (2 - pExp ρ) := by
      rw [← Real.rpow_add_one hPs_pos.ne']; congr 1; ring
    have hPt2_eq : P_t2.eval as = C2 * (1 + as) ^ (kN + N.deg + M₀.deg) * (Nord (q + 1)).eval as := by
      simp only [P_t2, PosPoly.eval_mul, PosPoly.eval_oneAddPow]
    rw [hPt2_eq]
    calc _ ≤ C2 * (1 + as) ^ (kN + N.deg + M₀.deg) * μs * Δs * Ps ^ (1 - pExp ρ) *
          ((Nord (q + 1)).eval as * Ps / as ^ (q + 1)) := h1
      _ = (C2 * (1 + as) ^ (kN + N.deg + M₀.deg) * (Nord (q + 1)).eval as * Δs / as ^ (q + 1)) *
          (μs * (Ps ^ (1 - pExp ρ) * Ps)) := by ring
      _ = _ := by rw [hP2p]
  have hI3 : ∫ t, dom3 t ≤ (P_t3.eval as * Δs / as ^ (q + 1)) * Ps ^ (-pExp ρ) := by
    dsimp only [dom3]
    rw [integral_const_mul, MeasureTheory.integral_sub_left_eq_self
      (fun T => |T| ^ (q + 1) * Real.exp (cKer * as * |T|) * Kburn T) volume s]
    have h1 := mul_le_mul_of_nonneg_left (hM_burn (q + 1)).2
      (by have := N₁.eval_nonneg has_pos.le; positivity : 0 ≤ C3 * (1 + as) ^ (kN + N.deg + M₀.deg) * N₁.eval as * Δs * Ps ^ (-pExp ρ))
    have hPt3_eq : P_t3.eval as = C3 * (1 + as) ^ (kN + N.deg + M₀.deg) * N₁.eval as * (Nburn (q + 1)).eval as := by
      simp only [P_t3, PosPoly.eval_mul, PosPoly.eval_oneAddPow]
    rw [hPt3_eq]; linarith only [h1, show C3 * (1 + as) ^ (kN + N.deg + M₀.deg) * N₁.eval as * Δs * Ps ^ (-pExp ρ) *
      ((Nburn (q + 1)).eval as / as ^ (q + 1)) =
      (C3 * (1 + as) ^ (kN + N.deg + M₀.deg) * N₁.eval as * (Nburn (q + 1)).eval as * Δs / as ^ (q + 1)) * Ps ^ (-pExp ρ) by ring]
  have hIF : ∫ t, domFar t ≤ (P_far.eval as * Δs / as ^ (q + 1)) * Ps ^ (-pExp ρ) := by
    dsimp only [domFar]
    rw [integral_const_mul, MeasureTheory.integral_sub_left_eq_self
      (fun T => |T| ^ q * Real.exp (cKer * as * |T|) * Kord T) volume s]
    have h1 := mul_le_mul_of_nonneg_left (hM_ord q).2 (by positivity : 0 ≤ Csep * C_J * Δs * Ps ^ (-J_far))
    have hPfar_eq : P_far.eval as = Csep * C_J * (Nord q).eval as := PosPoly.eval_smulPos _ _ _ _
    have hPmul : Ps ^ (-J_far) * Ps = Ps ^ (-pExp ρ) * Ps⁻¹ := by
      rw [← Real.rpow_add_one hPs_pos.ne', ← Real.rpow_neg_one Ps, ← Real.rpow_add hPs_pos]
      congr 1; dsimp only [J_far]; ring
    have hPinv : Ps⁻¹ ≤ as⁻¹ := inv_anti₀ has_pos hsc_s.2.2.2.2.2.2.1
    rw [hPfar_eq]
    calc _ ≤ Csep * C_J * Δs * Ps ^ (-J_far) * ((Nord q).eval as * Ps / as ^ q) := h1
      _ = Csep * C_J * (Nord q).eval as * Δs * (Ps ^ (-J_far) * Ps) / as ^ q := by ring
      _ = (Csep * C_J * (Nord q).eval as * Δs * Ps ^ (-pExp ρ) / as ^ q) * Ps⁻¹ := by rw [hPmul]; ring
      _ ≤ (Csep * C_J * (Nord q).eval as * Δs * Ps ^ (-pExp ρ) / as ^ q) * as⁻¹ :=
          mul_le_mul_of_nonneg_left hPinv (by have := (Nord q).eval_nonneg has_pos.le; positivity)
      _ = (Csep * C_J * (Nord q).eval as * Δs / as ^ (q + 1)) * Ps ^ (-pExp ρ) := by
          rw [pow_succ, div_mul_eq_div_div, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]; ring
  have hNq_eq : Nq.eval as = P_t1.eval as + P_t2.eval as + P_t3.eval as + P_far.eval as := by
    simp only [Nq, PosPoly.eval_add]
  have hP_le1 : Ps ^ (-pExp ρ) ≤ Ps ^ (1 - pExp ρ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith only [hPs8]) (by linarith)
  have hnn1 : 0 ≤ P_t1.eval as * Δs / as ^ (q + 1) := div_nonneg (mul_nonneg (P_t1.eval_nonneg has_pos.le) hΔs_pos.le) (by positivity)
  have hnn2 : 0 ≤ P_t2.eval as * Δs / as ^ (q + 1) := div_nonneg (mul_nonneg (P_t2.eval_nonneg has_pos.le) hΔs_pos.le) (by positivity)
  have hnn3 : 0 ≤ P_t3.eval as * Δs / as ^ (q + 1) := div_nonneg (mul_nonneg (P_t3.eval_nonneg has_pos.le) hΔs_pos.le) (by positivity)
  have hnnF : 0 ≤ P_far.eval as * Δs / as ^ (q + 1) := div_nonneg (mul_nonneg (P_far.eval_nonneg has_pos.le) hΔs_pos.le) (by positivity)
  refine ⟨hintY_Icc, hintX_Icc, ?_, ?_⟩
  · -- `(trajsourcev6:differenceY)`
    have h1 := setIntegral_mono_on hintY_Icc hdomY_int.integrableOn measurableSet_Icc hintY_dom
    have h2 := setIntegral_le_integral (s := Icc s₀ s₁) hdomY_int (ae_of_all _ fun t =>
      add_nonneg (add_nonneg (add_nonneg (hdom1Y_nn t) (hdom2_nn t)) (hdom3_nn t)) (hdomF_nn t))
    rw [integral_add hdom123Y_int hdomF_int, integral_add hdom12Y_int hdom3_int, integral_add hdom1Y_int hdom2_int] at h2
    rw [hNq_eq]
    have hP0 : 0 ≤ Ps ^ (-pExp ρ) := Real.rpow_nonneg hPs_pos.le _
    have hM0 : 0 ≤ μs * Ps ^ (2 - pExp ρ) := mul_nonneg hμs_pos.le (Real.rpow_nonneg hPs_pos.le _)
    have hrhs : ((P_t1.eval as + P_t2.eval as + P_t3.eval as + P_far.eval as) * Δs / as ^ (q + 1)) *
          (Ps ^ (-pExp ρ) + μs * Ps ^ (2 - pExp ρ)) =
        (P_t1.eval as * Δs / as ^ (q + 1) + P_t2.eval as * Δs / as ^ (q + 1) +
          P_t3.eval as * Δs / as ^ (q + 1) + P_far.eval as * Δs / as ^ (q + 1)) *
          (Ps ^ (-pExp ρ) + μs * Ps ^ (2 - pExp ρ)) := by ring
    rw [hrhs]
    nlinarith only [h1, h2, hI1Y, hI2, hI3, hIF, hnn1, hnn2, hnn3, hnnF, hP0, hM0]
  · -- `(trajsourcev6:differenceX)`
    have h1 := setIntegral_mono_on hintX_Icc hdomX_int.integrableOn measurableSet_Icc hintX_dom
    have h2 := setIntegral_le_integral (s := Icc s₀ s₁) hdomX_int (ae_of_all _ fun t =>
      add_nonneg (add_nonneg (add_nonneg (hdom1X_nn t) (hdom2_nn t)) (hdom3_nn t)) (hdomF_nn t))
    rw [integral_add hdom123X_int hdomF_int, integral_add hdom12X_int hdom3_int, integral_add hdom1X_int hdom2_int] at h2
    have hI3' : ∫ t, dom3 t ≤ (P_t3.eval as * Δs / as ^ (q + 1)) * Ps ^ (1 - pExp ρ) :=
      hI3.trans (mul_le_mul_of_nonneg_left hP_le1 hnn3)
    have hIF' : ∫ t, domFar t ≤ (P_far.eval as * Δs / as ^ (q + 1)) * Ps ^ (1 - pExp ρ) :=
      hIF.trans (mul_le_mul_of_nonneg_left hP_le1 hnnF)
    rw [hNq_eq]
    have hP0 : 0 ≤ Ps ^ (1 - pExp ρ) := Real.rpow_nonneg hPs_pos.le _
    have hM0 : 0 ≤ μs * Ps ^ (2 - pExp ρ) := mul_nonneg hμs_pos.le (Real.rpow_nonneg hPs_pos.le _)
    have hrhs : ((P_t1.eval as + P_t2.eval as + P_t3.eval as + P_far.eval as) * Δs / as ^ (q + 1)) *
          (Ps ^ (1 - pExp ρ) + μs * Ps ^ (2 - pExp ρ)) =
        (P_t1.eval as * Δs / as ^ (q + 1) + P_t2.eval as * Δs / as ^ (q + 1) +
          P_t3.eval as * Δs / as ^ (q + 1) + P_far.eval as * Δs / as ^ (q + 1)) *
          (Ps ^ (1 - pExp ρ) + μs * Ps ^ (2 - pExp ρ)) := by ring
    rw [hrhs]
    nlinarith only [h1, h2, hI1X, hI2, hI3', hIF', hnn1, hnn2, hnn3, hnnF, hP0, hM0]

/-- **Proof of `#22 trajsourcev6:difference` (`trajsourcev6_difference_statement''`, `k = 2` specialization).** -/
theorem trajsourcev6_difference_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData)
    (hKer : Need.allpairv4_kernel PF C) :
    trajsourcev6_difference_statement'' PF ρ C := by
  intro hρ Cv M₀ N hCv
  obtain ⟨K, σ, βstar, hK, hσ, hβ, hgen⟩ := trajsourcev6_difference_gen_of PF ρ C hKer hρ 2 Cv M₀ N (by norm_num) hCv
  refine ⟨K, σ, βstar, hK, hσ, hβ, fun q => ?_⟩
  obtain ⟨Nq, hspec⟩ := hgen q
  refine ⟨Nq, fun s₀ s₁ β Wu Wv hs₀₁ hβc hβge hd hWu hWv hDWu hDWv hBds s hs hβs => ?_⟩
  refine hspec s₀ s₁ β Wu Wv hs₀₁ hβc hβge (fun t ht => ?_) hWu hWv hDWu hDWv hBds s hs hβs
  exact ⟨(hd t ht).1, by simpa only [Real.rpow_two] using (hd t ht).2⟩

end ThermoBlowup.Dyn.VI
