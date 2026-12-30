/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track K (Part 9): Repaired `#21 trajsourcev6:theorem` (`SEAMS S4`)

Re-proves `trajsourcev6_theorem_final_statement PF ρ C` from the repaired `allpairv4_kernel_final PF C`
(with `IsPrepFinite` guarding the prepared branch, closed via `LogCutoffs.log_cutoffs`), and specializes
to `Φ.PF` from any uniform `KernelWindow wPin ε`:
- `trajsourcev6_theorem_final_of`
- `trajsourcev6_theorem_final`
-/
import ThermoBlowup.FinStmt1
import ThermoBlowup.DynVI_1
import ThermoBlowup.DynVI_2
import ThermoBlowup.DynV4
import ThermoBlowup.ProfileH6

open Real Set Filter Topology MeasureTheory
open scoped ContDiff BoundedContinuousFunction Pointwise
open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.VI ThermoBlowup.Dyn.Final

namespace ThermoBlowup.Dyn.Final.K

/-! ### 1. Auxiliary polynomial, profile-comparison, envelope, and `toLpOU` helpers -/

/-- For any `PosPoly`, `P.eval a ≤ C * (1 + a)^P.deg` for all `a ≥ 0` with `C > 0`. -/
lemma posPoly_le_const_oneAddPow (P : PosPoly) :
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
lemma refMu_near_diff :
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
lemma sqrt_E_ratio_near :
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
lemma profEvalE_global_le :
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
lemma profF_and_E_joint_ind_meas {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) :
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
lemma x2Norm_le_of_poly_env {m : ℕ} :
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
lemma prepFnNorm_nearby_gen (C : CutsData) {Mexp K₀ m₀ : ℝ} {m : ℕ}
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
lemma prepFnNorm_const_mul {a P H J K c : ℝ} (hc : 0 < c) (gu gv : ℝ → ℝ) :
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
lemma prepFnNorm_zero (a P H J K : ℝ) :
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
lemma prepFnNorm_abs_mul {a P H J K : ℝ} (c : ℝ) (gu gv : ℝ → ℝ) :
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
lemma memLp_ofReal_of_integrableOn_sq {a : ℝ} {f : ℝ → ℝ}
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
lemma toLpOU_ofReal_add {a : ℝ} {f g : ℝ → ℝ}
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
lemma splitKernel_add {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (T : ℝ) (x y : AugSpace a) :
    S.splitKernel T (x + y) = S.splitKernel T x + S.splitKernel T y := by
  unfold FiveModeData.splitKernel
  split_ifs
  · rw [map_add, map_add]
  · simp only [map_add, add_smul, smul_add, Finset.sum_add_distrib, neg_add]
  · rw [add_zero]

/-- Triangle inequality for `FiveModeData.augYNorm` on elements in `R10.pairFormDomain`. -/
lemma augYNorm_add_le {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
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


/-- Helper: Measurability of `E ∩ {t | 1 < |refA ν (β t) - as|}` for continuous `β` on `[s₀, s₁]`. -/
lemma measurableSet_far_inter {ν s₀ s₁ as : ℝ} {β : ℝ → ℝ} {E : Set ℝ}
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



/-! ### `IsPrepFinite` cut-monotonicity and scaling helpers -/

lemma isPrepFinite_mono_cut {P₁ P₂ J K₁ K₂ : ℝ} {gu gv : ℝ → ℝ}
    (hcut : cutPoint K₁ P₁ ≤ cutPoint K₂ P₂) (h : IsPrepFinite P₁ J K₁ gu gv) :
    IsPrepFinite P₂ J K₂ gu gv :=
  ⟨h.1, let ⟨M₂, hM₂⟩ := h.2; ⟨M₂, fun x hx => hM₂ x (hcut.trans hx)⟩⟩

lemma isPrepFinite_const_mul {P J K : ℝ} {gu gv : ℝ → ℝ} (c : ℝ)
    (h : IsPrepFinite P J K gu gv) :
    IsPrepFinite P J K (fun x => c * gu x) (fun x => c * gv x) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨M₁, hM₁⟩ := h.1
    refine ⟨|c| * M₁, fun x hx => ?_⟩
    rw [abs_mul, abs_mul, ← mul_add]
    exact mul_le_mul_of_nonneg_left (hM₁ x hx) (abs_nonneg c)
  · obtain ⟨M₂, hM₂⟩ := h.2
    refine ⟨|c| * M₂, fun x hx => ?_⟩
    rw [abs_mul]
    calc (1 + x) ^ (-J) * (|c| * |gu x|)
        = |c| * ((1 + x) ^ (-J) * |gu x|) := by ring
      _ ≤ |c| * M₂ := mul_le_mul_of_nonneg_left (hM₂ x hx) (abs_nonneg c)

lemma cutPoint_Kin_le_Kout_of_ratio (C : CutsData) {Ps Pt : ℝ}
    (hPs8 : 10 ^ 8 ≤ Ps) (hPt8 : 10 ^ 8 ≤ Pt)
    (hrat1 : Ps / Pt ≤ 2) (hrat2 : Pt / Ps ≤ 2) :
    cutPoint C.Kin Pt ≤ cutPoint C.Kout Ps := by
  have hPs_pos : 0 < Ps := by linarith only [hPs8]
  have hPt_pos : 0 < Pt := by linarith only [hPt8]
  have hKin0 : 0 < C.Kin := lt_trans (lt_trans (by linarith only [C.hKf]) C.hK0)
    (lt_trans C.hK01 C.hKin_gt_K1)
  have hKout : 4 * (2 : ℝ) * (C.Kin + |innerC0| + 1) ≤ C.Kout := by
    rw [C.hKout_eq]; linarith
  have hlog2 : Real.log 2 ≤ 1 :=
    (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith only [Real.add_one_le_exp (1 : ℝ)])
  have hlogPs : max 1 (Real.log 2) ≤ Real.log Ps :=
    max_le ((Real.le_log_iff_exp_le hPs_pos).mpr (by linarith only [Real.exp_one_lt_d9, hPs8]))
      (hlog2.trans ((Real.le_log_iff_exp_le hPs_pos).mpr (by linarith only [Real.exp_one_lt_d9, hPs8])))
  have hlogPt : max 1 (Real.log 2) ≤ Real.log Pt :=
    max_le ((Real.le_log_iff_exp_le hPt_pos).mpr (by linarith only [Real.exp_one_lt_d9, hPt8]))
      (hlog2.trans ((Real.le_log_iff_exp_le hPt_pos).mpr (by linarith only [Real.exp_one_lt_d9, hPt8])))
  exact (log_cutoffs (by norm_num) hKin0 hKout hPs_pos hPt_pos hrat1 hrat2 hlogPs hlogPt).1


set_option maxHeartbeats 1600000 in
/-- Part (1) of `#21 trajsourcev6:theorem` (prepared inputs, general `k ≥ 0`). -/
private lemma trajsourcev6_prepared_final_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData)
    (hKer : allpairv4_kernel_final PF C) (hρ : 2 ≤ ρ)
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
              IsPrepFinite Pt C.Jsp C.Kin (Gu t) (Gv t) ∧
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
      hGu_t hGv_t (hBds t ht).2.2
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
        have h2 := mul_le_mul_of_nonneg_left (hBds t ht).2.1 (inv_pos.mpr hAt_pos).le
        have heq : (Afn at')⁻¹ * (N.eval at' * Afn at') = N.eval at' := by
          rw [mul_comm (Afn at')⁻¹, mul_assoc, mul_inv_cancel₀ hAt_pos.ne', mul_one]
        linarith only [h2, heq]
      exact h1.trans (hN_le at' (by linarith only [hat50]))
    have henv_sc : ∀ x ≥ (0 : ℝ), |(Afn at')⁻¹ * Gu t x| + |(Afn at')⁻¹ * Gv t x| ≤
        CN * (1 + at') ^ (N.deg : ℝ) * Pt ^ Mexp * (1 + x) ^ m := by
      intro x hx
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hAt_pos), ← mul_add, Real.rpow_natCast]
      have h1 : (Afn at')⁻¹ * (|Gu t x| + |Gv t x|) ≤ N.eval at' * Pt ^ Mexp * (1 + x) ^ m := by
        have := mul_le_mul_of_nonneg_left ((hBds t ht).2.2 x hx) (inv_pos.mpr hAt_pos).le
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
      (isPrepFinite_mono_cut (cutPoint_Kin_le_Kout_of_ratio C hPs8 hPt8 hrat1 hrat2) (hBds t ht).1)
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
private lemma trajsourcev6_burning_final_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData)
    (hKer : allpairv4_kernel_final PF C) (hρ : 2 ≤ ρ)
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


/-- **Proof of general `k ≥ 0` `#21 trajsourcev6:theorem`** from `allpairv4_kernel_final PF C`. -/
theorem trajsourcev6_theorem_final_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData)
    (hKer : allpairv4_kernel_final PF C) :
    trajsourcev6_theorem_final_statement PF ρ C := by
  intro hρ k Cv CA Mexp m N hk hCv hCA hMexp
  obtain ⟨σ₁, β₁, hσ₁, hβ₁, hP1⟩ := trajsourcev6_prepared_final_of PF ρ C hKer hρ hk hCv hCA hMexp
  obtain ⟨σ₂, β₂, hσ₂, hβ₂, hP2⟩ := trajsourcev6_burning_final_of PF ρ C hKer hρ hk hCv hCA hMexp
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


/-- **Headline `#21 trajsourcev6:theorem` for `Φ.PF`** from any uniform `KernelWindow wPin ε`. -/
theorem trajsourcev6_theorem_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    {ε : ℝ} (hker : KernelWindow wPin ε) (hν : ν⁻¹ < 1 + ε)
    (ρ : ℕ) (C : CutsData) :
    trajsourcev6_theorem_final_statement Φ.PF ρ C :=
  trajsourcev6_theorem_final_of Φ.PF ρ C (hker.allpair hν C)

end ThermoBlowup.Dyn.Final.K
