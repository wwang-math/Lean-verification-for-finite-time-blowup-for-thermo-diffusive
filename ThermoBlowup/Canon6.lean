/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Track R Item 8 (`Canon6.lean`):
Rigid Rule-5 canonical formulations of the four differentiated-column envelope theorems:
- `centralenvv4_forcing_canon` (`centralenvv4:forcing`, `paper.txt` lines 17762–17843)
- `centralenvv4_hot_canon` (`centralenvv4:hot`, `paper.txt` lines 17845–17970)
- `centralenvv4_spatial_canon` (`centralenvv4:spatial`, `paper.txt` lines 17972–18116)
- `centralenvv4_prepared_canon` (`centralenvv4:prepared`, `paper.txt` lines 18118–18172)

for the literal named differentiated columns
  `Canon.WS := dom0ToDom ha₀ (β₀ • deriv (Canon.phiSdom ...) β₀)`,
  `Canon.WA := dom0ToDom ha₀ (β₀ • deriv (Canon.phiAdom ...) β₀)`,
and their complementary projections
  `Canon.MS := Q_0 (Canon.WS)`, `Canon.MA := Q_0 (Canon.WA)`.

Every headline theorem has ZERO hypotheses on `W` or `lamDot` and ZERO operator/vector/functional/
function existentials: all existential binders are constants (`ℝ`/`ℕ`) and the positivity proof
`ha₀ : 0 < Canon.a K K' ν β₀`.
-/
import ThermoBlowup.Canon5
import ThermoBlowup.CentralSp9
import ThermoBlowup.CentralSp10
import ThermoBlowup.CentralSp11
import ThermoBlowup.CentralSp11a

open Real MeasureTheory Set Filter Topology Metric Complex
open ThermoBlowup.CentralSp ThermoBlowup.Wave2
open scoped Real ComplexConjugate InnerProductSpace

namespace ThermoBlowup.Canon

/-! ### Section 1: Named Differentiated Columns `Canon.WS`, `Canon.WA`, `Canon.MS`, `Canon.MA` -/

section NamedDerivCols

variable (K K' : ℝ → ℝ → ℝ)

/-- Canonical differentiated weak column `W_s(β₀) = β₀ φ̇_s(β₀) ∈ (ouDomain ha₀)²`. -/
noncomputable def WS (ν β₀ : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀) : (ouDomain ha₀).prod (ouDomain ha₀) :=
  dom0ToDom ha₀ (β₀ • deriv (Canon.phiSdom K K' ν β₀ hν1 hν2 ha₀) β₀)

/-- Canonical differentiated amplitude column `W_amp(β₀) = β₀ φ̇_amp(β₀) ∈ (ouDomain ha₀)²`. -/
noncomputable def WA (ν N₀ β₀ : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀) : (ouDomain ha₀).prod (ouDomain ha₀) :=
  dom0ToDom ha₀ (β₀ • deriv (Canon.phiAdom K K' ν N₀ β₀ hν1 hν2 ha₀) β₀)

/-- Canonical complementary differentiated weak column `M_s(β₀) = Q(β₀) W_s(β₀) ∈ (ouDomain ha₀)²`. -/
noncomputable def MS (ν β₀ : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀) : (ouDomain ha₀).prod (ouDomain ha₀) :=
  let W := Canon.WS K K' ν β₀ hν1 hν2 ha₀
  let H₀ := H2 (Canon.a K K' ν β₀)
  W - Canon.psiS K K' ν β₀ hν1 hν2 ha₀ (W : H₀) • Canon.phiS K K' ν β₀ hν1 hν2 ha₀ -
    Canon.psiA K K' ν β₀ hν1 hν2 ha₀ (W : H₀) • Canon.phiA K K' ν β₀ hν1 hν2 ha₀

/-- Canonical complementary differentiated amplitude column
`M_amp(β₀) = Q(β₀) W_amp(β₀) ∈ (ouDomain ha₀)²`. -/
noncomputable def MA (ν N₀ β₀ : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀) : (ouDomain ha₀).prod (ouDomain ha₀) :=
  let W := Canon.WA K K' ν N₀ β₀ hν1 hν2 ha₀
  let H₀ := H2 (Canon.a K K' ν β₀)
  W - Canon.psiS K K' ν β₀ hν1 hν2 ha₀ (W : H₀) • Canon.phiS K K' ν β₀ hν1 hν2 ha₀ -
    Canon.psiA K K' ν β₀ hν1 hν2 ha₀ (W : H₀) • Canon.phiA K K' ν β₀ hν1 hν2 ha₀

lemma WS_coe {K K' : ℝ → ℝ → ℝ} {ν β₀ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀) :
    (Canon.WS K K' ν β₀ hν1 hν2 ha₀ : H2 (Canon.a K K' ν β₀)) =
      dom0Incl ha₀ (β₀ • deriv (Canon.phiSdom K K' ν β₀ hν1 hν2 ha₀) β₀) := rfl

lemma WA_coe {K K' : ℝ → ℝ → ℝ} {ν N₀ β₀ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀) :
    (Canon.WA K K' ν N₀ β₀ hν1 hν2 ha₀ : H2 (Canon.a K K' ν β₀)) =
      dom0Incl ha₀ (β₀ • deriv (Canon.phiAdom K K' ν N₀ β₀ hν1 hν2 ha₀) β₀) := rfl

end NamedDerivCols

/-! ### Section 2: Internal `C¹` Bump, Realness, Forced Equation, and Scale-Transfer Helpers -/

section Helpers

variable {K K' : ℝ → ℝ → ℝ}

/-- Internal compactly supported `C¹` bump `(1 - η²)²` on `|η| < 1` (used internally when
calling `Canon5.pinmodesv4_theorem_canon` to obtain strip bounds on `Canon.WS`/`Canon.WA`
without requiring the user's pin weight `ω` to be `C¹`). -/
private noncomputable def smoothBump (η : ℝ) : ℝ := if |η| < 1 then (1 - η ^ 2) ^ 2 else 0

private noncomputable def smoothBump' (η : ℝ) : ℝ := if |η| < 1 then -4 * η * (1 - η ^ 2) else 0

private lemma smoothBump_nonneg (η : ℝ) : 0 ≤ smoothBump η := by
  unfold smoothBump; split_ifs <;> positivity

private lemma smoothBump_support (η : ℝ) (hη : 1 ≤ |η|) : smoothBump η = 0 := by
  simp only [smoothBump, not_lt.mpr hη, ↓reduceIte]

private lemma smoothBump_hasDerivAt (η : ℝ) : HasDerivAt smoothBump (smoothBump' η) η := by
  rcases lt_trichotomy |η| 1 with hlt | heq | hgt
  · have hnhds : {t : ℝ | |t| < 1} ∈ 𝓝 η := (isOpen_lt continuous_abs continuous_const).mem_nhds hlt
    have hev : smoothBump =ᶠ[𝓝 η] fun t => (1 - t ^ 2) ^ 2 := by
      filter_upwards [hnhds] with t ht; simp only [smoothBump, ht, ↓reduceIte]
    have hd : HasDerivAt (fun t : ℝ => (1 - t ^ 2) ^ 2) (-4 * η * (1 - η ^ 2)) η := by
      have h1 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * η)) η := by
        simpa using ((hasDerivAt_const η (1 : ℝ)).fun_sub (hasDerivAt_pow 2 η))
      have h2 := h1.pow 2
      exact h2.congr_deriv (by ring)
    simp only [smoothBump', hlt, ↓reduceIte]; exact hd.congr_of_eventuallyEq hev
  · have hzero : smoothBump' η = 0 := by simp only [smoothBump', not_lt.mpr heq.ge, ↓reduceIte]
    have hval : smoothBump η = 0 := by simp only [smoothBump, not_lt.mpr heq.ge, ↓reduceIte]
    rw [hzero, hasDerivAt_iff_tendsto_slope_zero]
    have hsq : η ^ 2 = 1 := by
      have := sq_abs η; rw [heq, one_pow] at this; exact this.symm
    have hbound : ∀ t : ℝ, |t| ≤ 1 → ‖t⁻¹ • (smoothBump (η + t) - smoothBump η)‖ ≤ 9 * |t| := fun t ht => by
      rw [hval, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
      unfold smoothBump
      split_ifs with hlt
      · have hdiff : 1 - (η + t) ^ 2 = -(2 * η * t + t ^ 2) := by linear_combination -hsq
        rw [hdiff, neg_sq, abs_of_nonneg (a := (2 * η * t + t ^ 2) ^ 2) (sq_nonneg _)]
        have habs_in : |2 * η * t + t ^ 2| ≤ 3 * |t| := by
          calc |2 * η * t + t ^ 2| ≤ |2 * η * t| + |t ^ 2| := abs_add_le _ _
            _ = 2 * |η| * |t| + |t| * |t| := by rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_pow, sq]
            _ = 2 * |t| + |t| * |t| := by rw [heq, mul_one]
            _ ≤ 2 * |t| + 1 * |t| := add_le_add le_rfl (mul_le_mul_of_nonneg_right ht (abs_nonneg _))
            _ = 3 * |t| := by ring
        have hsq_le : (2 * η * t + t ^ 2) ^ 2 ≤ (3 * |t|) ^ 2 := by
          rw [← sq_abs (2 * η * t + t ^ 2)]
          exact pow_le_pow_left₀ (abs_nonneg _) habs_in 2
        rcases eq_or_ne t 0 with rfl | ht0
        · simp
        · calc |t|⁻¹ * (2 * η * t + t ^ 2) ^ 2 ≤ |t|⁻¹ * (3 * |t|) ^ 2 :=
                mul_le_mul_of_nonneg_left hsq_le (inv_nonneg.mpr (abs_nonneg _))
            _ = 9 * |t| := by field_simp [abs_ne_zero.mpr ht0]; ring
      · simp
    refine squeeze_zero_norm' (a := fun t : ℝ => 9 * |t|) ?_ (by
      have h : Tendsto (fun t : ℝ => 9 * |t|) (𝓝[≠] 0) (𝓝 (9 * |0|)) :=
        (continuous_const.mul continuous_abs).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa using h)
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) one_pos)] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    exact hbound t ht.le
  · have hnhds : {t : ℝ | 1 < |t|} ∈ 𝓝 η := (isOpen_lt continuous_const continuous_abs).mem_nhds hgt
    have hev : smoothBump =ᶠ[𝓝 η] fun _ => (0 : ℝ) := by
      filter_upwards [hnhds] with t ht; simp only [smoothBump, not_lt.mpr ht.le, ↓reduceIte]
    simp only [smoothBump', not_lt.mpr hgt.le, ↓reduceIte]
    exact (hasDerivAt_const η (0 : ℝ)).congr_of_eventuallyEq hev

private lemma smoothBump_continuous : Continuous smoothBump :=
  continuous_iff_continuousAt.mpr fun η => (smoothBump_hasDerivAt η).continuousAt

private lemma smoothBump'_continuous : Continuous smoothBump' := by
  rw [continuous_iff_continuousAt]
  intro η
  rcases lt_trichotomy |η| 1 with hlt | heq | hgt
  · have hnhds : {t : ℝ | |t| < 1} ∈ 𝓝 η := (isOpen_lt continuous_abs continuous_const).mem_nhds hlt
    have hev : smoothBump' =ᶠ[𝓝 η] fun t => -4 * t * (1 - t ^ 2) := by
      filter_upwards [hnhds] with t ht; simp only [smoothBump', ht, ↓reduceIte]
    exact (((continuous_const.mul continuous_id).mul (continuous_const.sub (continuous_pow 2))).continuousAt).congr
      hev.symm
  · have hval : smoothBump' η = 0 := by simp only [smoothBump', not_lt.mpr heq.ge, ↓reduceIte]
    rw [ContinuousAt, hval, tendsto_zero_iff_norm_tendsto_zero]
    have hsq : η ^ 2 = 1 := by have := sq_abs η; rw [heq, one_pow] at this; exact this.symm
    have hdom : ∀ t : ℝ, ‖smoothBump' t‖ ≤ 4 * |1 - t ^ 2| := fun t => by
      rw [Real.norm_eq_abs]; unfold smoothBump'
      split_ifs with hlt
      · rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        have h1 : 4 * |t| ≤ 4 * 1 := mul_le_mul_of_nonneg_left hlt.le (by norm_num)
        nlinarith only [h1, abs_nonneg (1 - t ^ 2)]
      · rw [abs_zero]; positivity
    refine squeeze_zero (fun _ => norm_nonneg _) hdom ?_
    have h : ContinuousAt (fun t : ℝ => (4 : ℝ) * |1 - t ^ 2|) η :=
      (continuous_const.mul (continuous_abs.comp (continuous_const.sub (continuous_pow 2)))).continuousAt
    rw [ContinuousAt, hsq, sub_self, abs_zero, mul_zero] at h
    exact h
  · have hnhds : {t : ℝ | 1 < |t|} ∈ 𝓝 η := (isOpen_lt continuous_const continuous_abs).mem_nhds hgt
    have hev : smoothBump' =ᶠ[𝓝 η] fun _ => (0 : ℝ) := by
      filter_upwards [hnhds] with t ht; simp only [smoothBump', not_lt.mpr ht.le, ↓reduceIte]
    exact continuousAt_const.congr hev.symm

private lemma smoothBump_integral_ne_zero : ∫ η, smoothBump η * deriv innerTheta η ≠ 0 := by
  have hd : ∀ η, deriv innerTheta η = -Real.sqrt (innerF (innerTheta η)) := fun η =>
    (hasDerivAt_innerTheta η).deriv
  have hneg_eq : (fun η => -(smoothBump η * deriv innerTheta η)) =
      fun η => smoothBump η * Real.sqrt (innerF (innerTheta η)) := by
    ext η; rw [hd η]; ring
  have hcont : Continuous (fun η => smoothBump η * Real.sqrt (innerF (innerTheta η))) :=
    smoothBump_continuous.mul (Real.continuous_sqrt.comp (continuous_innerF.comp continuous_innerTheta))
  have hsupp : HasCompactSupport (fun η => smoothBump η * Real.sqrt (innerF (innerTheta η))) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -1) (b := 1)) ?_
    intro η hη
    rw [Function.mem_support] at hη
    by_contra hnot
    simp only [mem_Icc, not_and_or, not_le] at hnot
    have habs : 1 ≤ |η| := by
      rcases hnot with h | h
      · rw [abs_of_neg (by linarith only [h])]; linarith only [h]
      · rw [abs_of_pos (by linarith only [h])]; linarith only [h]
    exact hη (by rw [smoothBump_support η habs, zero_mul])
  have hint : Integrable (fun η => smoothBump η * Real.sqrt (innerF (innerTheta η))) :=
    hcont.integrable_of_hasCompactSupport hsupp
  have hnn : 0 ≤ fun η => smoothBump η * Real.sqrt (innerF (innerTheta η)) := fun η =>
    mul_nonneg (smoothBump_nonneg η) (Real.sqrt_nonneg _)
  have hne0 : smoothBump 0 * Real.sqrt (innerF (innerTheta 0)) ≠ 0 := by
    have ht0 : smoothBump 0 = 1 := by unfold smoothBump; norm_num
    rw [ht0, one_mul]
    exact (Real.sqrt_pos.mpr (innerF_pos (innerTheta_pos 0))).ne'
  have hpos : 0 < ∫ η, smoothBump η * Real.sqrt (innerF (innerTheta η)) :=
    (integral_pos_iff_support_of_nonneg hnn hint).mpr
      (hcont.isOpen_support.measure_pos _ ⟨0, hne0⟩)
  intro h0
  have : ∫ η, -(smoothBump η * deriv innerTheta η) = 0 := by rw [integral_neg, h0, neg_zero]
  rw [hneg_eq] at this; linarith only [hpos, this]

/-- Differentiating a locally real `dom0Submodule`-valued curve yields a real derivative. -/
private lemma star_deriv_dom0_eq {a₀ β₀ : ℝ} (ha₀ : 0 < a₀) {φ : ℝ → dom0Submodule ha₀}
    (hφ : DifferentiableAt ℝ φ β₀)
    (hreal : ∀ᶠ t in 𝓝 β₀, dom0StarL ha₀ (φ t) = φ t) :
    star (dom0Incl ha₀ (β₀ • deriv φ β₀)) = dom0Incl ha₀ (β₀ • deriv φ β₀) := by
  have hd1 : HasDerivAt (fun t => dom0StarL ha₀ (φ t)) (dom0StarL ha₀ (deriv φ β₀)) β₀ :=
    (dom0StarL ha₀).hasFDerivAt.comp_hasDerivAt β₀ hφ.hasDerivAt
  have hd2 : HasDerivAt φ (deriv φ β₀) β₀ := hφ.hasDerivAt
  have hreal_eq : (fun t => dom0StarL ha₀ (φ t)) =ᶠ[𝓝 β₀] φ := hreal
  have heq : dom0StarL ha₀ (deriv φ β₀) = deriv φ β₀ :=
    (hd1.congr_of_eventuallyEq hreal_eq.symm).unique hd2
  have hsm : dom0StarL ha₀ (β₀ • deriv φ β₀) = β₀ • deriv φ β₀ := by
    rw [map_smul, heq]
  have hinc := congrArg (dom0Incl ha₀) hsm
  rwa [dom0Incl_dom0StarL] at hinc

/-- Realness of `dom0Submodule`-vector `w` from agreement of `ouRep` on `[0, ∞)` with a real
vector `v` in `H2 a_t`. -/
private lemma dom0StarL_eq_of_ouRep_real {a₀ a_t : ℝ} (ha₀ : 0 < a₀) (ha_t : 0 < a_t)
    (w : dom0Submodule ha₀) (v : (ouDomain ha_t).prod (ouDomain ha_t))
    (hv_star : star (v : H2 a_t) = v)
    (hrep1 : ∀ x ≥ 0, ouRep ha₀ (dom0Incl ha₀ w).1 x = ouRep ha_t (v : H2 a_t).1 x)
    (hrep2 : ∀ x ≥ 0, ouRep ha₀ (dom0Incl ha₀ w).2 x = ouRep ha_t (v : H2 a_t).2 x) :
    dom0StarL ha₀ w = w := by
  apply dom0Incl_injective ha₀
  rw [dom0Incl_dom0StarL]
  have hfm1_0 : (dom0Incl ha₀ w).1 ∈ formDomain ha₀ :=
    mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp (dom0ToDom ha₀ w).2).1⟩
  have hfm2_0 : (dom0Incl ha₀ w).2 ∈ formDomain ha₀ :=
    mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp (dom0ToDom ha₀ w).2).2⟩
  have hfm1_t : (v : H2 a_t).1 ∈ formDomain ha_t :=
    mem_formDomain_of_ouDomain ha_t ⟨_, (Submodule.mem_prod.mp v.2).1⟩
  have hfm2_t : (v : H2 a_t).2 ∈ formDomain ha_t :=
    mem_formDomain_of_ouDomain ha_t ⟨_, (Submodule.mem_prod.mp v.2).2⟩
  have hcomp : ∀ (u₀ : Lp ℂ 2 (ouMeasure a₀)) (u_t : Lp ℂ 2 (ouMeasure a_t)),
      u₀ ∈ formDomain ha₀ → u_t ∈ formDomain ha_t → star u_t = u_t →
      (∀ x ≥ 0, ouRep ha₀ u₀ x = ouRep ha_t u_t x) → star u₀ = u₀ := by
    intro u₀ u_t h0 ht hst hreq
    apply Lp.ext
    filter_upwards [Lp_star_ae u₀, (ouRep_spec ha₀ h0).2.1,
      ae_ouMeasure_of_pos (b := a₀) fun x hx => hx] with x hs hre hx
    rw [hs, hre, hreq x hx.le]
    have hst' := ouRep_star ha_t ht hx.le
    rw [hst] at hst'
    exact hst'.symm
  exact Prod.ext
    (hcomp _ _ hfm1_0 hfm1_t (congrArg Prod.fst hv_star) hrep1)
    (hcomp _ _ hfm2_0 hfm2_t (congrArg Prod.snd hv_star) hrep2)

/-- Identification of `Canon.reactionDerivOp` with `forcingReactDensity` on any real vector
`φ ∈ (ouDomain ha₀)²`. -/
private lemma reactionDerivOp_eq_forcingReactDensity {ν β₀ : ℝ}
    (hν0 : 0 < ν) (ha₀ : 0 < Canon.a K K' ν β₀)
    (Pr₀ : CoupledProfile) (hPE : Pr₀.E = profE K K' β₀ ν (mZero K K' β₀ ν))
    (hE_pos : ∀ x ≥ 0, 0 < Pr₀.E x) (hf_pos : ∀ x ≥ 0, 0 < asmF K K' β₀ ν (mZero K K' β₀ ν) x)
    (φ : (ouDomain ha₀).prod (ouDomain ha₀))
    (hφ_star : star (φ : H2 (Canon.a K K' ν β₀)) = φ)
    (hRxn_ae : ((Canon.reactionDerivOp K K' ν β₀ ha₀ β₀ (dom0OfDom ha₀ φ) :
        Lp ℂ 2 (ouMeasure (Canon.a K K' ν β₀))) : ℝ → ℂ) =ᵐ[ouMeasure (Canon.a K K' ν β₀)]
      reactionDerivFactor K K' ν β₀
        (ouRep ha₀ (dom0Incl ha₀ (dom0OfDom ha₀ φ)).1)
        (ouRep ha₀ (dom0Incl ha₀ (dom0OfDom ha₀ φ)).2)) :
    let a₀ := Canon.a K K' ν β₀
    let u : ℝ → ℝ := fun x => (ouRep ha₀ (φ : H2 a₀).1 x).re
    let v : ℝ → ℝ := fun x => (ouRep ha₀ (φ : H2 a₀).2 x).re
    Canon.reactionDerivOp K K' ν β₀ ha₀ β₀ (dom0OfDom ha₀ φ) =
      R10.toLpOU a₀ (fun x =>
        (CentralSp.forcingReactDensity ν Pr₀.E (wDot K K' ν β₀) (rDot K K' ν β₀) u v x : ℂ)) := by
  intro a₀ u v
  let T := Canon.reactionDerivOp K K' ν β₀ ha₀ β₀ (dom0OfDom ha₀ φ)
  have h1 := (ouRep_re_of_star ha₀ ⟨(φ : H2 a₀).1, (Submodule.mem_prod.mp φ.2).1⟩
    (congrArg Prod.fst hφ_star)).1
  have h2 := (ouRep_re_of_star ha₀ ⟨(φ : H2 a₀).2, (Submodule.mem_prod.mp φ.2).2⟩
    (congrArg Prod.snd hφ_star)).1
  have hae : (T : ℝ → ℂ) =ᵐ[ouMeasure a₀]
      fun x => (CentralSp.forcingReactDensity ν Pr₀.E (wDot K K' ν β₀) (rDot K K' ν β₀) u v x : ℂ) := by
    filter_upwards [hRxn_ae, ae_ouMeasure_of_pos (b := a₀) fun x hx => hx] with x hxT hx
    rw [hxT, dom0Incl_dom0OfDom]
    have hu_re : ouRep ha₀ (φ : H2 a₀).1 x = (u x : ℂ) := (h1 x hx.le).1
    have hv_re : ouRep ha₀ (φ : H2 a₀).2 x = (v x : ℂ) := (h2 x hx.le).1
    have hE_eq : ProfileC1.refE K K' ν β₀ x = Pr₀.E x := by
      rw [hPE]; unfold ProfileC1.refE ProfileC1.refW profE; rw [max_eq_left hx.le]
    have hEpos_x : 0 < Pr₀.E x := hE_pos x hx.le
    have hfpos_x : 0 < asmF K K' β₀ ν (mZero K K' β₀ ν) x := hf_pos x hx.le
    have hsqE : Real.sqrt (Pr₀.E x) ≠ 0 := (Real.sqrt_pos.mpr hEpos_x).ne'
    have hR_val : ProfileC1.refR K K' ν β₀ x = 1 / ν * Pr₀.E x * asmF K K' β₀ ν (mZero K K' β₀ ν) x := by
      unfold ProfileC1.refR ProfileC1.refF
      rw [show Real.exp (ProfileC1.refW K K' ν β₀ x) = Pr₀.E x from hE_eq]
    have hR_ne : ProfileC1.refR K K' ν β₀ x ≠ 0 := by rw [hR_val]; positivity
    have hw_eq : β₀ * deriv (fun t => ProfileC1.refW K K' ν t x) β₀ = wDot K K' ν β₀ x := rfl
    have hr_eq : β₀ * deriv (fun t => ProfileC1.refR K K' ν t x) β₀ = rDot K K' ν β₀ x := rfl
    unfold reactionDerivFactor CentralSp.forcingReactDensity
    rw [hu_re, hv_re, hE_eq, hw_eq, hr_eq]
    change ((Real.sqrt (Pr₀.E x) : ℝ) : ℂ) *
        (((wDot K K' ν β₀ x : ℝ) : ℂ) * (u x : ℂ) +
          ((asmF K K' β₀ ν (mZero K K' β₀ ν) x * (rDot K K' ν β₀ x / ProfileC1.refR K K' ν β₀ x) : ℝ) : ℂ) * (v x : ℂ)) =
      (((Pr₀.E x * wDot K K' ν β₀ x * u x + ν * rDot K K' ν β₀ x * v x) / Real.sqrt (Pr₀.E x) : ℝ) : ℂ)
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_mul]
    congr 1
    rw [hR_val]
    have hsq : Real.sqrt (Pr₀.E x) ^ 2 = Pr₀.E x := Real.sq_sqrt hEpos_x.le
    field_simp [hsqE, hν0.ne', hEpos_x.ne', hfpos_x.ne']
    ring_nf
    rw [hsq]
    ring
  have hmem : MemLp (fun x =>
      (CentralSp.forcingReactDensity ν Pr₀.E (wDot K K' ν β₀) (rDot K K' ν β₀) u v x : ℂ))
      2 (ouMeasure a₀) := (Lp.memLp T).ae_eq hae
  rw [R10.toLpOU_eq_of_memLp hmem]
  exact Lp.ext (hae.trans hmem.coeFn_toLp.symm)

/-- Exact differentiated eigen-equation `centralenvv4:equation` for a moving eigenpair
`(lam_fn, φ_dom)` in `dom0Submodule ha₀`. -/
private lemma canon_W_forced_eq_of_mode {ν β₀ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (ha₀ : 0 < Canon.a K K' ν β₀) {δ : ℝ} (hδ : 0 < δ)
    {φ_dom : ℝ → dom0Submodule ha₀} {lam_fn : ℝ → ℝ}
    {φ_i : (ouDomain ha₀).prod (ouDomain ha₀)}
    (hL_hd : HasDerivAt (Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀)
      (Canon.LdomDeriv K K' ν β₀ ha₀ β₀) β₀)
    (hL_dot : ∀ U : dom0Submodule ha₀,
      β₀ • Canon.LdomDeriv K K' ν β₀ ha₀ β₀ U =
        ((β₀ * deriv (Canon.a K K' ν) β₀ : ℝ) : ℂ) • (-dom0Dil ha₀ U) +
        ((β₀ * deriv (Canon.mu K K' ν) β₀ : ℝ) : ℂ) • ((dom0Incl ha₀ U).1, 0) +
        R10.burnSource ν (Canon.prof K K' ν β₀) (Canon.reactionDerivOp K K' ν β₀ ha₀ β₀ U))
    (hRxn_ae : ((Canon.reactionDerivOp K K' ν β₀ ha₀ β₀ (dom0OfDom ha₀ φ_i) :
        Lp ℂ 2 (ouMeasure (Canon.a K K' ν β₀))) : ℝ → ℂ) =ᵐ[ouMeasure (Canon.a K K' ν β₀)]
      reactionDerivFactor K K' ν β₀
        (ouRep ha₀ (dom0Incl ha₀ (dom0OfDom ha₀ φ_i)).1)
        (ouRep ha₀ (dom0Incl ha₀ (dom0OfDom ha₀ φ_i)).2))
    (hPE : (Canon.prof K K' ν β₀).E = profE K K' β₀ ν (mZero K K' β₀ ν))
    (hE_pos : ∀ x ≥ 0, 0 < (Canon.prof K K' ν β₀).E x)
    (hf_pos : ∀ x ≥ 0, 0 < asmF K K' β₀ ν (mZero K K' β₀ ν) x)
    (hφ_cd : ContDiffOn ℝ 1 φ_dom (ball β₀ δ))
    (hlam_cd : ContDiffOn ℝ 1 lam_fn (ball β₀ δ))
    (hφ_0 : φ_dom β₀ = dom0OfDom ha₀ φ_i)
    (hφ_star : star (φ_i : H2 (Canon.a K K' ν β₀)) = φ_i)
    (heig_ball : ∀ t ∈ ball β₀ δ,
      Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t (φ_dom t) = (lam_fn t : ℂ) • dom0Incl ha₀ (φ_dom t)) :
    let W := dom0ToDom ha₀ (β₀ • deriv φ_dom β₀)
    (lam_fn β₀ : ℂ) • (W : H2 (Canon.a K K' ν β₀)) -
      Canon.L K K' ν β₀ hν1 hν2.le ha₀ W =
      CentralSp.forcingVec ha₀ (Canon.prof K K' ν β₀) ν
        (β₀ * deriv (Canon.a K K' ν) β₀)
        (β₀ * deriv (Canon.mu K K' ν) β₀)
        (β₀ * deriv lam_fn β₀)
        (wDot K K' ν β₀) (rDot K K' ν β₀) φ_i := by
  intro W
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have h1 := canon_deriv_eigen_eq ha₀ hδ (Canon.L K K' ν β₀ hν1 hν2.le ha₀)
    hL_hd (fun w => Ldom_self hν1 hν2.le ha₀ w) hφ_cd hlam_cd hφ_0 rfl heig_ball
  have h2 := hL_dot (dom0OfDom ha₀ φ_i)
  have h3 := reactionDerivOp_eq_forcingReactDensity hν0 ha₀ (Canon.prof K K' ν β₀)
    hPE hE_pos hf_pos φ_i hφ_star hRxn_ae
  rw [h2, dom0Dil_apply, dom0ToDom_dom0OfDom, dom0Incl_dom0OfDom, h3] at h1
  change (lam_fn β₀ : ℂ) • dom0Incl ha₀ (β₀ • deriv φ_dom β₀) -
    Canon.L K K' ν β₀ hν1 hν2.le ha₀ (dom0ToDom ha₀ (β₀ • deriv φ_dom β₀)) = _
  rw [h1, add_sub_right_comm]
  unfold CentralSp.forcingVec
  congr 1
  unfold CentralSp.forcingOrd
  ext1
  · simp only [Prod.fst_sub, Prod.fst_add, Prod.fst_neg, Prod.smul_fst, dilProd]
    rw [Complex.ofReal_sub, sub_smul, add_sub_assoc]; rfl
  · simp only [Prod.snd_sub, Prod.snd_add, Prod.snd_neg, Prod.smul_snd, dilProd]
    rw [smul_zero, add_zero]; rfl

/-- `exp 4 ≤ 100` (elementary numerical bound). -/
private lemma exp_four_le_100 : Real.exp 4 ≤ 100 := by
  have h1 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith only [this]
  have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h4]
  calc Real.exp 1 ^ 4 ≤ (3 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le h1 4
    _ ≤ 100 := by norm_num

/-- `4 ≤ log P` whenever `100 ≤ P`. -/
private lemma four_le_log_of_ge_100 {P : ℝ} (hP : 100 ≤ P) : 4 ≤ Real.log P :=
  (Real.le_log_iff_exp_le (by linarith only [hP])).mpr (exp_four_le_100.trans hP)

/-- Hot boundary monotonicity in `P`: for `100 ≤ P₁ ≤ P₂` and `10 ≤ K`,
`xof P₂ innerC0 (K log P₂) ≤ xof P₁ innerC0 (K log P₁)`. -/
private lemma xof_hot_le_of_le {P₁ P₂ K : ℝ} (hP₁ : 100 ≤ P₁) (hP₁₂ : P₁ ≤ P₂) (hK : 10 ≤ K) :
    xof P₂ innerC0 (K * Real.log P₂) ≤ xof P₁ innerC0 (K * Real.log P₁) := by
  let g : ℝ → ℝ := fun P => (K * Real.log P - innerC0) / P
  have hg_anti : AntitoneOn g (Ici 100) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 100) ?_ ?_ ?_
    · refine ContinuousOn.div ((continuousOn_const.mul (Real.continuousOn_log.mono ?_)).sub continuousOn_const)
        continuousOn_id (fun x hx => by have : (100 : ℝ) ≤ x := hx; linarith only [this])
      intro x hx; have : (100 : ℝ) ≤ x := hx; exact (by linarith only [this] : x ≠ 0)
    · refine DifferentiableOn.div ((differentiableOn_const K).mul (Real.differentiableOn_log.mono ?_) |>.sub
        (differentiableOn_const innerC0)) differentiableOn_id ?_
      · intro x hx; rw [interior_Ici] at hx; exact (by linarith only [mem_Ioi.mp hx] : x ≠ 0)
      · intro x hx; rw [interior_Ici] at hx; exact (by linarith only [mem_Ioi.mp hx] : x ≠ 0)
    · intro P hP
      rw [interior_Ici] at hP
      have hP100 : 100 ≤ P := (mem_Ioi.mp hP).le
      have hP0 : 0 < P := by linarith only [hP100]
      have hd_num : HasDerivAt (fun x => K * Real.log x - innerC0) (K * P⁻¹) P := by
        simpa using ((Real.hasDerivAt_log hP0.ne').const_mul K).sub_const innerC0
      have hd : HasDerivAt g ((K * P⁻¹ * P - (K * Real.log P - innerC0) * 1) / P ^ 2) P :=
        hd_num.div (hasDerivAt_id P) hP0.ne'
      rw [hd.deriv, mul_assoc, inv_mul_cancel₀ hP0.ne', mul_one, mul_one]
      have hlog4 : 4 ≤ Real.log P := four_le_log_of_ge_100 hP100
      have hc0 := innerC0_bounds
      have hnum : K - (K * Real.log P - innerC0) ≤ 0 := by nlinarith only [hK, hlog4, hc0.2]
      exact div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg P)
  have hle := hg_anti hP₁ (hP₁.trans hP₁₂) hP₁₂
  unfold xof; dsimp only [g] at hle; linarith only [hle]

/-- Cold boundary monotonicity in `P`: for `100 ≤ P₁ ≤ P₂`,
`xof P₁ innerC0 (-100 log P₁) ≤ xof P₂ innerC0 (-100 log P₂)`. -/
private lemma xof_cold_le_of_le {P₁ P₂ : ℝ} (hP₁ : 100 ≤ P₁) (hP₁₂ : P₁ ≤ P₂) :
    xof P₁ innerC0 (-(100 * Real.log P₁)) ≤ xof P₂ innerC0 (-(100 * Real.log P₂)) := by
  let h : ℝ → ℝ := fun P => (-(100 * Real.log P) - innerC0) / P
  have hh_mono : MonotoneOn h (Ici 100) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 100) ?_ ?_ ?_
    · refine ContinuousOn.div (((continuousOn_const.mul (Real.continuousOn_log.mono ?_)).neg).sub continuousOn_const)
        continuousOn_id (fun x hx => by have : (100 : ℝ) ≤ x := hx; linarith only [this])
      intro x hx; have : (100 : ℝ) ≤ x := hx; exact (by linarith only [this] : x ≠ 0)
    · refine DifferentiableOn.div ((((differentiableOn_const (100 : ℝ)).mul (Real.differentiableOn_log.mono ?_)).neg).sub
        (differentiableOn_const innerC0)) differentiableOn_id ?_
      · intro x hx; rw [interior_Ici] at hx; exact (by linarith only [mem_Ioi.mp hx] : x ≠ 0)
      · intro x hx; rw [interior_Ici] at hx; exact (by linarith only [mem_Ioi.mp hx] : x ≠ 0)
    · intro P hP
      rw [interior_Ici] at hP
      have hP100 : 100 ≤ P := (mem_Ioi.mp hP).le
      have hP0 : 0 < P := by linarith only [hP100]
      have hd_num : HasDerivAt (fun x => -(100 * Real.log x) - innerC0) (-(100 * P⁻¹)) P := by
        simpa using (((Real.hasDerivAt_log hP0.ne').const_mul 100).neg).sub_const innerC0
      have hd : HasDerivAt h ((-(100 * P⁻¹) * P - (-(100 * Real.log P) - innerC0) * 1) / P ^ 2) P :=
        hd_num.div (hasDerivAt_id P) hP0.ne'
      rw [hd.deriv]
      have hmul : -(100 * P⁻¹) * P = -100 := by field_simp [hP0.ne']
      rw [hmul, mul_one]
      have hlog4 : 4 ≤ Real.log P := four_le_log_of_ge_100 hP100
      have hc0 := innerC0_bounds
      have hnum : 0 ≤ -100 - (-(100 * Real.log P) - innerC0) := by linarith only [hlog4, hc0.1]
      exact div_nonneg hnum (sq_nonneg P)
  have hle := hh_mono hP₁ (hP₁.trans hP₁₂) hP₁₂
  unfold xof; dsimp only [h] at hle; linarith only [hle]

/-- Transferring a `P₁`-strip point `xof P₁ innerC0 η` (`|η| ≤ K log P₁`) to a `P₂`-strip
point `xof P₂ innerC0 η'` (`|η'| ≤ (2 K + 2) log P₂`) when `100 ≤ P₁ ≤ P₂ ≤ 2 P₁`. -/
private lemma xof_strip_to_larger {P₁ P₂ K η : ℝ}
    (hP₁ : 100 ≤ P₁) (hP₁₂ : P₁ ≤ P₂) (hP₂₁ : P₂ ≤ 2 * P₁) (hK : 0 ≤ K)
    (hη : |η| ≤ K * Real.log P₁) :
    ∃ η' : ℝ, |η'| ≤ (2 * K + 2) * Real.log P₂ ∧ xof P₁ innerC0 η = xof P₂ innerC0 η' := by
  have hP₁0 : 0 < P₁ := by linarith only [hP₁]
  have hP₂0 : 0 < P₂ := by linarith only [hP₁, hP₁₂]
  let η' : ℝ := innerC0 + (P₂ / P₁) * (η - innerC0)
  refine ⟨η', ?_, ?_⟩
  · have hc0 := innerC0_bounds
    have hc2 : |innerC0| ≤ 2 := abs_le.mpr ⟨by linarith only [hc0.1], by linarith only [hc0.2]⟩
    have hrat : P₂ / P₁ ≤ 2 := (div_le_iff₀ hP₁0).mpr hP₂₁
    have hrat0 : 0 ≤ P₂ / P₁ := div_nonneg hP₂0.le hP₁0.le
    have hlog12 : Real.log P₁ ≤ Real.log P₂ := Real.log_le_log hP₁0 hP₁₂
    have hlog4 : 4 ≤ Real.log P₂ := four_le_log_of_ge_100 (hP₁.trans hP₁₂)
    calc |η'| ≤ |innerC0| + |P₂ / P₁ * (η - innerC0)| := abs_add_le _ _
      _ = |innerC0| + (P₂ / P₁) * |η - innerC0| := by rw [abs_mul, abs_of_nonneg hrat0]
      _ ≤ 2 + 2 * (|η| + |innerC0|) := by
          have h1 : |η - innerC0| ≤ |η| + |innerC0| := abs_sub _ _
          have h2 : (P₂ / P₁) * |η - innerC0| ≤ 2 * (|η| + |innerC0|) :=
            mul_le_mul hrat h1 (abs_nonneg _) zero_le_two
          linarith only [hc2, h2]
      _ ≤ 2 + 2 * (K * Real.log P₁ + 2) := by linarith only [hη, hc2]
      _ = 6 + 2 * K * Real.log P₁ := by ring
      _ ≤ 2 * Real.log P₂ + 2 * K * Real.log P₂ := by
          have h3 : 2 * K * Real.log P₁ ≤ 2 * K * Real.log P₂ :=
            mul_le_mul_of_nonneg_left hlog12 (by linarith only [hK])
          linarith only [hlog4, h3]
      _ = (2 * K + 2) * Real.log P₂ := by ring
  · unfold xof η'; field_simp [hP₁0.ne', hP₂0.ne']; ring

/-- Transferring a `P₂`-strip point `xof P₂ innerC0 η` (`|η| ≤ K log P₂`) into
`R10.obsStrip P₁ (2 K + 2)` when `100 ≤ P₁ ≤ P₂ ≤ 2 P₁` and `0 ≤ xof P₂ innerC0 η`. -/
private lemma xof_strip_mem_obsStrip_smaller {P₁ P₂ K η : ℝ}
    (hP₁ : 100 ≤ P₁) (hP₁₂ : P₁ ≤ P₂) (hP₂₁ : P₂ ≤ 2 * P₁) (hK : 0 ≤ K)
    (hx0 : 0 ≤ xof P₂ innerC0 η) (hη : |η| ≤ K * Real.log P₂) :
    xof P₂ innerC0 η ∈ R10.obsStrip P₁ (2 * K + 2) := by
  refine ⟨hx0, ?_⟩
  have hP₁0 : 0 < P₁ := by linarith only [hP₁]
  have hP₂0 : 0 < P₂ := by linarith only [hP₁, hP₁₂]
  have hc0 := innerC0_bounds
  have hc2 : |innerC0| ≤ 2 := abs_le.mpr ⟨by linarith only [hc0.1], by linarith only [hc0.2]⟩
  have hrat : P₁ / P₂ ≤ 1 := (div_le_one hP₂0).mpr hP₁₂
  have hrat0 : 0 ≤ P₁ / P₂ := div_nonneg hP₁0.le hP₂0.le
  have hlog4 : 4 ≤ Real.log P₁ := four_le_log_of_ge_100 hP₁
  have hlog21 : Real.log P₂ ≤ 2 * Real.log P₁ := by
    have h1 := Real.log_le_log hP₂0 hP₂₁
    rw [Real.log_mul two_ne_zero hP₁0.ne'] at h1
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    linarith only [h1, hlog2, hlog4]
  have heq : innerC0 + P₁ * (xof P₂ innerC0 η - 1) = innerC0 + (P₁ / P₂) * (η - innerC0) := by
    unfold xof; field_simp [hP₂0.ne']; ring
  rw [heq]
  calc |innerC0 + P₁ / P₂ * (η - innerC0)|
      ≤ |innerC0| + |P₁ / P₂ * (η - innerC0)| := abs_add_le _ _
    _ = |innerC0| + (P₁ / P₂) * |η - innerC0| := by rw [abs_mul, abs_of_nonneg hrat0]
    _ ≤ 2 + 1 * (|η| + |innerC0|) := by
        have h1 : |η - innerC0| ≤ |η| + |innerC0| := abs_sub _ _
        have h2 : (P₁ / P₂) * |η - innerC0| ≤ 1 * (|η| + |innerC0|) :=
          mul_le_mul hrat h1 (abs_nonneg _) zero_le_one
        linarith only [hc2, h2]
    _ ≤ 4 + K * Real.log P₂ := by linarith only [hη, hc2]
    _ ≤ 4 + K * (2 * Real.log P₁) := by linarith only [mul_le_mul_of_nonneg_left hlog21 hK]
    _ ≤ (2 * K + 2) * Real.log P₁ := by nlinarith only [hlog4]

/-- Monotonicity of `CentralSp.preparedNorm` in `P` when `100 ≤ P₁ ≤ P₂` and `10 ≤ K_g`. -/
private lemma preparedNorm_mono_P {a P₁ P₂ H J K_g : ℝ}
    {g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)} {gu gv : ℝ → ℂ}
    (hP₁ : 100 ≤ P₁) (hP₁₂ : P₁ ≤ P₂) (hKg : 10 ≤ K_g) (hH : 0 < H)
    (hbdd : BddAbove ((fun x => (1 + x) ^ (-J) * ‖gu x‖) '' Ici (xof P₂ innerC0 (K_g * Real.log P₂))))
    (hx2_nonneg : 0 ≤ xof P₂ innerC0 (K_g * Real.log P₂)) :
    preparedNorm P₁ H J K_g g gu gv ≤ preparedNorm P₂ H J K_g g gu gv := by
  unfold preparedNorm
  have h1 : Real.sqrt P₁ * ‖g‖ ≤ Real.sqrt P₂ * ‖g‖ :=
    mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hP₁₂) (norm_nonneg g)
  have hsub : Ici (xof P₁ innerC0 (K_g * Real.log P₁)) ⊆ Ici (xof P₂ innerC0 (K_g * Real.log P₂)) :=
    Ici_subset_Ici.mpr (xof_hot_le_of_le hP₁ hP₁₂ hKg)
  have hne : ((fun x => (1 + x) ^ (-J) * ‖gu x‖) '' Ici (xof P₁ innerC0 (K_g * Real.log P₁))).Nonempty :=
    ⟨_, ⟨xof P₁ innerC0 (K_g * Real.log P₁), Set.self_mem_Ici, rfl⟩⟩
  have hsup_le :
      sSup ((fun x => (1 + x) ^ (-J) * ‖gu x‖) '' Ici (xof P₁ innerC0 (K_g * Real.log P₁))) ≤
      sSup ((fun x => (1 + x) ^ (-J) * ‖gu x‖) '' Ici (xof P₂ innerC0 (K_g * Real.log P₂))) :=
    csSup_le_csSup hbdd hne (image_mono hsub)
  have hsup_nn : 0 ≤ sSup ((fun x => (1 + x) ^ (-J) * ‖gu x‖) '' Ici (xof P₂ innerC0 (K_g * Real.log P₂))) := by
    have hmem : (1 + xof P₂ innerC0 (K_g * Real.log P₂)) ^ (-J) *
        ‖gu (xof P₂ innerC0 (K_g * Real.log P₂))‖ ∈
        (fun x => (1 + x) ^ (-J) * ‖gu x‖) '' Ici (xof P₂ innerC0 (K_g * Real.log P₂)) :=
      ⟨_, Set.self_mem_Ici, rfl⟩
    exact le_trans (mul_nonneg (Real.rpow_nonneg (by linarith only [hx2_nonneg]) _) (norm_nonneg _))
      (le_csSup hbdd hmem)
  have hPH : P₁ ^ H ≤ P₂ ^ H := Real.rpow_le_rpow (by linarith only [hP₁]) hP₁₂ hH.le
  have h3 : P₁ ^ H * sSup ((fun x => (1 + x) ^ (-J) * ‖gu x‖) '' Ici (xof P₁ innerC0 (K_g * Real.log P₁))) ≤
      P₂ ^ H * sSup ((fun x => (1 + x) ^ (-J) * ‖gu x‖) '' Ici (xof P₂ innerC0 (K_g * Real.log P₂))) :=
    mul_le_mul hPH hsup_le
      (le_trans (mul_nonneg (Real.rpow_nonneg (by
        have := xof_hot_le_of_le hP₁ hP₁₂ hKg; linarith only [hx2_nonneg, this]) _) (norm_nonneg _))
        (le_csSup (hbdd.mono (image_mono hsub)) ⟨_, Set.self_mem_Ici, rfl⟩))
      (Real.rpow_nonneg (by linarith only [hP₁, hP₁₂]) _)
  linarith only [h1, h3]

/-- Monotonicity of `R10.PreparedLow` in both `P` and `N` when `100 ≤ P₁ ≤ P₂`, `10 ≤ K_g`,
`0 < H`, and `N₁ ≤ N₂`. -/
private lemma preparedLow_mono_PN {a P₁ P₂ H J K_g N₁ N₂ : ℝ}
    {g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)}
    (hP₁ : 100 ≤ P₁) (hP₁₂ : P₁ ≤ P₂) (hKg : 10 ≤ K_g) (hH : 0 < H) (hN₁₂ : N₁ ≤ N₂) (hN₂ : 0 ≤ N₂)
    (hg : R10.PreparedLow P₂ H J K_g N₁ g) :
    R10.PreparedLow P₁ H J K_g N₂ g := by
  have hP₁0 : 0 < P₁ := by linarith only [hP₁]
  have hhot_le : xof P₂ innerC0 (K_g * Real.log P₂) ≤ xof P₁ innerC0 (K_g * Real.log P₁) :=
    xof_hot_le_of_le hP₁ hP₁₂ hKg
  have hPH : P₂ ^ (-H) ≤ P₁ ^ (-H) :=
    Real.rpow_le_rpow_of_nonpos hP₁0 hP₁₂ (by linarith only [hH])
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨gu, gv, hcu, hcv, haeu, haev, hcc, hhot⟩ := hg.exists_rep
    refine ⟨gu, gv, hcu, hcv, haeu, haev,
      fun x hx => ⟨(hcc x hx).1.trans hN₁₂, (hcc x hx).2.trans hN₁₂⟩, fun x hx0 hx => ?_⟩
    exact (hhot x hx0 (hhot_le.trans hx)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul hN₁₂ hPH (Real.rpow_nonneg (by linarith only [hP₁, hP₁₂]) _) hN₂)
        (Real.rpow_nonneg (by linarith only [hx0]) _))
  · exact hg.hnorm_fst.trans
      ((div_le_div_of_nonneg_right hN₁₂ (Real.sqrt_nonneg P₂)).trans
        (div_le_div_of_nonneg_left hN₂ (Real.sqrt_pos.mpr hP₁0) (Real.sqrt_le_sqrt hP₁₂)))
  · exact hg.hnorm_snd.trans
      ((div_le_div_of_nonneg_right hN₁₂ (Real.sqrt_nonneg P₂)).trans
        (div_le_div_of_nonneg_left hN₂ (Real.sqrt_pos.mpr hP₁0) (Real.sqrt_le_sqrt hP₁₂)))

/-- Transfer `forcingVec` scaling by a real scalar `s` (`|s| ≤ 1`). -/
private lemma forcingVec_real_smul {a ν aDot μDot lamDot s : ℝ} (ha : 0 < a) (Pr : CoupledProfile)
    (wD rD : ℝ → ℝ) (φ : (ouDomain ha).prod (ouDomain ha)) :
    CentralSp.forcingVec ha Pr ν aDot μDot lamDot wD rD ((s : ℂ) • φ) =
      (s : ℂ) • CentralSp.forcingVec ha Pr ν aDot μDot lamDot wD rD φ := by
  have hfm1 : (φ : H2 a).1 ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, (Submodule.mem_prod.mp φ.2).1⟩
  have hfm2 : (φ : H2 a).2 ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, (Submodule.mem_prod.mp φ.2).2⟩
  have hre1 : ∀ x ≥ 0, (ouRep ha (((s : ℂ) • φ : (ouDomain ha).prod (ouDomain ha)) : H2 a).1 x).re =
      s * (ouRep ha (φ : H2 a).1 x).re := fun x hx => by
    change (ouRep ha ((s : ℂ) • (φ : H2 a).1) x).re = _
    rw [ouRep_smul_of_mem ha (s : ℂ) hfm1 (smul_mem_formDomain ha _ hfm1) hx,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hre2 : ∀ x ≥ 0, (ouRep ha (((s : ℂ) • φ : (ouDomain ha).prod (ouDomain ha)) : H2 a).2 x).re =
      s * (ouRep ha (φ : H2 a).2 x).re := fun x hx => by
    change (ouRep ha ((s : ℂ) • (φ : H2 a).2) x).re = _
    rw [ouRep_smul_of_mem ha (s : ℂ) hfm2 (smul_mem_formDomain ha _ hfm2) hx,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hord : CentralSp.forcingOrd ha aDot μDot lamDot ((s : ℂ) • φ) =
      (s : ℂ) • CentralSp.forcingOrd ha aDot μDot lamDot φ := by
    unfold CentralSp.forcingOrd
    have hd1 : dilOp ha ⟨(((s : ℂ) • φ : (ouDomain ha).prod (ouDomain ha)) : H2 a).1,
          (Submodule.mem_prod.mp ((s : ℂ) • φ).2).1⟩ =
        (s : ℂ) • dilOp ha ⟨(φ : H2 a).1, (Submodule.mem_prod.mp φ.2).1⟩ :=
      ThermoBlowup.dilOp_smul ha (s : ℂ) ⟨(φ : H2 a).1, (Submodule.mem_prod.mp φ.2).1⟩
    have hd2 : dilOp ha ⟨(((s : ℂ) • φ : (ouDomain ha).prod (ouDomain ha)) : H2 a).2,
          (Submodule.mem_prod.mp ((s : ℂ) • φ).2).2⟩ =
        (s : ℂ) • dilOp ha ⟨(φ : H2 a).2, (Submodule.mem_prod.mp φ.2).2⟩ :=
      ThermoBlowup.dilOp_smul ha (s : ℂ) ⟨(φ : H2 a).2, (Submodule.mem_prod.mp φ.2).2⟩
    ext1
    · change (aDot : ℂ) • (-dilOp ha ⟨(((s : ℂ) • φ : (ouDomain ha).prod (ouDomain ha)) : H2 a).1, _⟩) +
          ((μDot - lamDot : ℝ) : ℂ) • ((s : ℂ) • (φ : H2 a).1) =
        (s : ℂ) • ((aDot : ℂ) • (-dilOp ha ⟨_, _⟩) + ((μDot - lamDot : ℝ) : ℂ) • (φ : H2 a).1)
      simp only [hd1, smul_neg, smul_add, smul_smul]
      rw [mul_comm (aDot : ℂ) (s : ℂ), mul_comm ((μDot - lamDot : ℝ) : ℂ) (s : ℂ)]
    · change (aDot : ℂ) • (-dilOp ha ⟨(((s : ℂ) • φ : (ouDomain ha).prod (ouDomain ha)) : H2 a).2, _⟩) -
          (lamDot : ℂ) • ((s : ℂ) • (φ : H2 a).2) =
        (s : ℂ) • ((aDot : ℂ) • (-dilOp ha ⟨_, _⟩) - (lamDot : ℂ) • (φ : H2 a).2)
      simp only [hd2, smul_neg, smul_sub, smul_smul]
      rw [mul_comm (aDot : ℂ) (s : ℂ), mul_comm (lamDot : ℂ) (s : ℂ)]
  have hrxn : R10.toLpOU a (fun x => (CentralSp.forcingReactDensity ν Pr.E wD rD
      (fun y => (ouRep ha (((s : ℂ) • φ : (ouDomain ha).prod (ouDomain ha)) : H2 a).1 y).re)
      (fun y => (ouRep ha (((s : ℂ) • φ : (ouDomain ha).prod (ouDomain ha)) : H2 a).2 y).re) x : ℂ)) =
      (s : ℂ) • R10.toLpOU a (fun x => (CentralSp.forcingReactDensity ν Pr.E wD rD
      (fun y => (ouRep ha (φ : H2 a).1 y).re)
      (fun y => (ouRep ha (φ : H2 a).2 y).re) x : ℂ)) := by
    let f₀ : ℝ → ℂ := fun x => (CentralSp.forcingReactDensity ν Pr.E wD rD
      (fun y => (ouRep ha (φ : H2 a).1 y).re) (fun y => (ouRep ha (φ : H2 a).2 y).re) x : ℂ)
    let f_s : ℝ → ℂ := fun x => (CentralSp.forcingReactDensity ν Pr.E wD rD
      (fun y => (ouRep ha (((s : ℂ) • φ : (ouDomain ha).prod (ouDomain ha)) : H2 a).1 y).re)
      (fun y => (ouRep ha (((s : ℂ) • φ : (ouDomain ha).prod (ouDomain ha)) : H2 a).2 y).re) x : ℂ)
    change R10.toLpOU a f_s = (s : ℂ) • R10.toLpOU a f₀
    have hae : f_s =ᵐ[ouMeasure a] fun x => (s : ℂ) * f₀ x := by
      filter_upwards [ae_ouMeasure_of_pos (b := a) fun x hx => hx] with x hx
      dsimp only [f_s, f₀, CentralSp.forcingReactDensity]
      rw [hre1 x hx.le, hre2 x hx.le, ← Complex.ofReal_mul]; congr 1; ring
    by_cases hm : MemLp f₀ 2 (ouMeasure a)
    · have hms : MemLp f_s 2 (ouMeasure a) := (hm.const_mul (s : ℂ)).ae_eq hae.symm
      rw [R10.toLpOU_eq_of_memLp hms, R10.toLpOU_eq_of_memLp hm]
      apply Lp.ext
      filter_upwards [hms.coeFn_toLp, Lp.coeFn_smul (s : ℂ) (hm.toLp f₀), hm.coeFn_toLp, hae] with x h1 h2 h3 h4
      rw [h1, h2, Pi.smul_apply, h3, h4, smul_eq_mul]
    · by_cases hs0 : s = 0
      · have hae0 : f_s =ᵐ[ouMeasure a] fun _ => (0 : ℂ) := by
          filter_upwards [hae] with x hx; rw [hx, hs0, Complex.ofReal_zero, zero_mul]
        have hms : MemLp f_s 2 (ouMeasure a) := (MemLp.zero).ae_eq hae0.symm
        rw [R10.toLpOU_eq_of_memLp hms, hs0, Complex.ofReal_zero, zero_smul]
        apply Lp.ext
        filter_upwards [hms.coeFn_toLp, hae0, Lp.coeFn_zero ℂ 2 (ouMeasure a)] with x h1 h2 h3
        rw [h1, h2, h3, Pi.zero_apply]
      · have hnot : ¬ MemLp f_s 2 (ouMeasure a) := fun hms => hm <| by
          have hae_inv : f₀ =ᵐ[ouMeasure a] fun x => ((s⁻¹ : ℝ) : ℂ) * f_s x := by
            filter_upwards [hae] with x hx
            rw [hx, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hs0, Complex.ofReal_one, one_mul]
          exact (hms.const_mul ((s⁻¹ : ℝ) : ℂ)).ae_eq hae_inv.symm
        simp only [R10.toLpOU, hnot, hm, ↓reduceDIte, smul_zero]
  unfold CentralSp.forcingVec
  dsimp only
  rw [hord, hrxn, map_smul, smul_add]

end Helpers

/-! ### Section 3: Shared Canonical Envelope Bundle `CanonCentralEnvAt` & `canon_centralenv_bundle` -/

section Bundle

variable {K K' : ℝ → ℝ → ℝ}

/-- Shared pointwise/norm/ODE/prepared-input bundle at `β₀` for the literal named differentiated
columns `Canon.WS`, `Canon.WA` and their complementary projections `Canon.MS`, `Canon.MA`.
Exported so both `Canon6` (all four `centralenvv4` headline theorems) and `Canon6b`
(`mixedreactv4:theorem`) consume a single verified source of truth. -/
structure CanonCentralEnvAt (K K' : ℝ → ℝ → ℝ) {ν N₀ K_strip H : ℝ}
    (K_s K_H C_ld C_W C_B C_F C_hot C_cold C_str C_h C_H C_sp N_mode N_D KN Cq : ℝ)
    (k_ld k_W k_H k_sp : ℕ)
    (β₀ : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (ha₀ : 0 < Canon.a K K' ν β₀) (Ps_dir : ℝ) : Prop where
  ha800 : 800 ≤ Canon.a K K' ν β₀
  hμ0 : 0 < Canon.mu K K' ν β₀
  hμ1 : Canon.mu K K' ν β₀ ≤ 1
  hPs100 : 100 ≤ Canon.Ps K K' ν β₀
  hPb0 : 0 < Canon.Pb K K' ν β₀
  hPs_le_dir : Canon.Ps K K' ν β₀ ≤ Ps_dir
  hdir_le_2Ps : Ps_dir ≤ 2 * Canon.Ps K K' ν β₀
  hdir_le_Pst : Ps_dir ≤ 9 / 2 * Canon.Pb K K' ν β₀
  hPs_le_2Pb : Canon.Ps K K' ν β₀ ≤ 2 * Canon.Pb K K' ν β₀
  hPb_le_2Ps : Canon.Pb K K' ν β₀ ≤ 2 * Canon.Ps K K' ν β₀
  hPr_canon : IsCanonProf K K' ν β₀ (Canon.prof K K' ν β₀)
  hPEc : Continuous (Canon.prof K K' ν β₀).E
  hPFc : Continuous (Canon.prof K K' ν β₀).F
  hE_pos : ∀ x ≥ 0, 0 < (Canon.prof K K' ν β₀).E x
  hDir : DirectHyp (Canon.a K K' ν β₀) ν (Canon.mu K K' ν β₀) Ps_dir innerC0 Cq
    (Canon.prof K K' ν β₀).E (Canon.prof K K' ν β₀).F
    (asmF K K' β₀ ν (mZero K K' β₀ ν)) (asmF' K K' β₀ ν (mZero K K' β₀ ν))
  -- Velocity bounds & derivative existence
  ha_d : DifferentiableAt ℝ (Canon.a K K' ν) β₀
  hμ_d : DifferentiableAt ℝ (Canon.mu K K' ν) β₀
  hlamS_d : DifferentiableAt ℝ (Canon.lamS K K' ν) β₀
  hlamA_d : DifferentiableAt ℝ (Canon.lamA K K' ν) β₀
  haDot : |β₀ * deriv (Canon.a K K' ν) β₀| ≤ 3
  hμDot : |β₀ * deriv (Canon.mu K K' ν) β₀| ≤ 4 * Canon.mu K K' ν β₀
  hlamS_dot : |β₀ * deriv (Canon.lamS K K' ν) β₀| ≤ C_ld * (Canon.a K K' ν β₀ + 1) ^ k_ld / Ps_dir
  hlamA_dot : |β₀ * deriv (Canon.lamA K K' ν) β₀| ≤ C_ld * (Canon.a K K' ν β₀ + 1) ^ k_ld / Ps_dir
  hlamS_dot_can : |β₀ * deriv (Canon.lamS K K' ν) β₀| ≤ 2 * C_ld * (Canon.a K K' ν β₀ + 1) ^ k_ld / Canon.Ps K K' ν β₀
  hlamA_dot_can : |β₀ * deriv (Canon.lamA K K' ν) β₀| ≤ 2 * C_ld * (Canon.a K K' ν β₀ + 1) ^ k_ld / Canon.Ps K K' ν β₀
  -- Static eigenpair & biorthogonality properties
  hlamS_neg : Canon.lamS K K' ν β₀ < 0
  hlamS_le1 : |Canon.lamS K K' ν β₀| ≤ 1
  hlamA_pos : 0 < Canon.lamA K K' ν β₀
  hlamA_le1 : |Canon.lamA K K' ν β₀| ≤ 1
  hφS_eig : Canon.L K K' ν β₀ hν1 hν2.le ha₀ (Canon.phiS K K' ν β₀ hν1 hν2.le ha₀) =
    (Canon.lamS K K' ν β₀ : ℂ) • (Canon.phiS K K' ν β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀))
  hφS_hilb : hilbNormSq (Canon.phiS K K' ν β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀)) = 1
  hφS_star : star (Canon.phiS K K' ν β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀)) =
    Canon.phiS K K' ν β₀ hν1 hν2.le ha₀
  hφA_eig : Canon.L K K' ν β₀ hν1 hν2.le ha₀ (Canon.phiA K K' ν β₀ hν1 hν2.le ha₀) =
    (Canon.lamA K K' ν β₀ : ℂ) • (Canon.phiA K K' ν β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀))
  hφA_0 : ouRep ha₀ (Canon.phiA K K' ν β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀)).1 0 = 1
  hφA_star : star (Canon.phiA K K' ν β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀)) =
    Canon.phiA K K' ν β₀ hν1 hν2.le ha₀
  hφS_n : ‖(Canon.phiS K K' ν β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀))‖ ≤ (KN + 1) * (Canon.a K K' ν β₀ + 1) ^ 2
  hφA_n : ‖(Canon.phiA K K' ν β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀))‖ ≤ (KN + 1) * (Canon.a K K' ν β₀ + 1) ^ 2
  hψS_S : Canon.psiS K K' ν β₀ hν1 hν2.le ha₀ (Canon.phiS K K' ν β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀)) = 1
  hψS_A : Canon.psiS K K' ν β₀ hν1 hν2.le ha₀ (Canon.phiA K K' ν β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀)) = 0
  hψA_S : Canon.psiA K K' ν β₀ hν1 hν2.le ha₀ (Canon.phiS K K' ν β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀)) = 0
  hψA_A : Canon.psiA K K' ν β₀ hν1 hν2.le ha₀ (Canon.phiA K K' ν β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀)) = 1
  hψS_real : ∀ g, Canon.psiS K K' ν β₀ hν1 hν2.le ha₀ (star g) = conj (Canon.psiS K K' ν β₀ hν1 hν2.le ha₀ g)
  hψA_real : ∀ g, Canon.psiA K K' ν β₀ hν1 hν2.le ha₀ (star g) = conj (Canon.psiA K K' ν β₀ hν1 hν2.le ha₀ g)
  hψS_n : ‖Canon.psiS K K' ν β₀ hν1 hν2.le ha₀‖ ≤ C_W * (Canon.a K K' ν β₀ + 1) ^ k_W
  hψA_n : ‖Canon.psiA K K' ν β₀ hν1 hν2.le ha₀‖ ≤ C_W * (Canon.a K K' ν β₀ + 1) ^ k_W
  -- Mode strip, hot, dilation, and compact-dilation bounds (at `Ps_dir`)
  hφS_m : ∀ η : ℝ, |η| ≤ K_s * Real.log Ps_dir →
    ‖ouRep ha₀ (Canon.phiS K K' ν β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀)).1 (xof Ps_dir innerC0 η)‖ +
    ‖ouRep ha₀ (Canon.phiS K K' ν β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀)).2 (xof Ps_dir innerC0 η)‖ +
    ‖ouRepD ha₀ (Canon.phiS K K' ν β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀)).1 (xof Ps_dir innerC0 η) / (Ps_dir : ℂ)‖ +
    ‖ouRepD ha₀ (Canon.phiS K K' ν β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀)).2 (xof Ps_dir innerC0 η) / (Ps_dir : ℂ)‖ ≤
      N_mode * (Canon.a K K' ν β₀ + 1) ^ 22
  hφA_m : ∀ η : ℝ, |η| ≤ K_s * Real.log Ps_dir →
    ‖ouRep ha₀ (Canon.phiA K K' ν β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀)).1 (xof Ps_dir innerC0 η)‖ +
    ‖ouRep ha₀ (Canon.phiA K K' ν β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀)).2 (xof Ps_dir innerC0 η)‖ +
    ‖ouRepD ha₀ (Canon.phiA K K' ν β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀)).1 (xof Ps_dir innerC0 η) / (Ps_dir : ℂ)‖ +
    ‖ouRepD ha₀ (Canon.phiA K K' ν β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀)).2 (xof Ps_dir innerC0 η) / (Ps_dir : ℂ)‖ ≤
      N_mode * (Canon.a K K' ν β₀ + 1) ^ 22
  hφS_dil :
    ‖dilOp ha₀ ⟨(Canon.phiS K K' ν β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀)).1,
        (Submodule.mem_prod.mp (Canon.phiS K K' ν β₀ hν1 hν2.le ha₀).2).1⟩‖ ≤
      (2 * N_D + 2 * C_h + 1) * (Canon.a K K' ν β₀ + 1) ^ 24 ∧
    ‖dilOp ha₀ ⟨(Canon.phiS K K' ν β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀)).2,
        (Submodule.mem_prod.mp (Canon.phiS K K' ν β₀ hν1 hν2.le ha₀).2).2⟩‖ ≤
      (2 * N_D + 2 * C_h + 1) * (Canon.a K K' ν β₀ + 1) ^ 24
  hφA_dil :
    ‖dilOp ha₀ ⟨(Canon.phiA K K' ν β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀)).1,
        (Submodule.mem_prod.mp (Canon.phiA K K' ν β₀ hν1 hν2.le ha₀).2).1⟩‖ ≤
      (2 * N_D + 2 * C_h + 1) * (Canon.a K K' ν β₀ + 1) ^ 24 ∧
    ‖dilOp ha₀ ⟨(Canon.phiA K K' ν β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀)).2,
        (Submodule.mem_prod.mp (Canon.phiA K K' ν β₀ hν1 hν2.le ha₀).2).2⟩‖ ≤
      (2 * N_D + 2 * C_h + 1) * (Canon.a K K' ν β₀ + 1) ^ 24
  hφS_h4 : ∀ x ≥ xof Ps_dir innerC0 (K_s * Real.log Ps_dir),
    ‖ouRep ha₀ (Canon.phiS K K' ν β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀)).1 x‖ ≤
      C_h * (Canon.a K K' ν β₀ + 1) ^ 22 * Ps_dir ^ (-H) * (1 + x) ^ (1 / 2 : ℝ) ∧
    ‖ouRep ha₀ (Canon.phiS K K' ν β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀)).2 x‖ ≤
      C_h * (Canon.a K K' ν β₀ + 1) ^ 22 * (1 + x) ^ (1 / 4 : ℝ) ∧
    ‖ouRepD ha₀ (Canon.phiS K K' ν β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀)).1 x‖ ≤
      C_h * (Canon.a K K' ν β₀ + 1) ^ 22 * Ps_dir ^ (-H) * (1 + x) ^ (-(1 / 2 : ℝ)) ∧
    ‖ouRepD ha₀ (Canon.phiS K K' ν β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀)).2 x‖ ≤
      C_h * (Canon.a K K' ν β₀ + 1) ^ 22 * (|Canon.lamS K K' ν β₀| + Ps_dir ^ (-H)) * (1 + x) ^ (-(1 / 2 : ℝ))
  hφA_h4 : ∀ x ≥ xof Ps_dir innerC0 (K_s * Real.log Ps_dir),
    ‖ouRep ha₀ (Canon.phiA K K' ν β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀)).1 x‖ ≤
      C_h * (Canon.a K K' ν β₀ + 1) ^ 22 * Ps_dir ^ (-H) * (1 + x) ^ (1 / 2 : ℝ) ∧
    ‖ouRep ha₀ (Canon.phiA K K' ν β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀)).2 x‖ ≤
      C_h * (Canon.a K K' ν β₀ + 1) ^ 22 * (1 + x) ^ (1 / 4 : ℝ) ∧
    ‖ouRepD ha₀ (Canon.phiA K K' ν β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀)).1 x‖ ≤
      C_h * (Canon.a K K' ν β₀ + 1) ^ 22 * Ps_dir ^ (-H) * (1 + x) ^ (-(1 / 2 : ℝ)) ∧
    ‖ouRepD ha₀ (Canon.phiA K K' ν β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀)).2 x‖ ≤
      C_h * (Canon.a K K' ν β₀ + 1) ^ 22 * (|Canon.lamA K K' ν β₀| + Ps_dir ^ (-H)) * (1 + x) ^ (-(1 / 2 : ℝ))
  hlamS_P : |Canon.lamS K K' ν β₀| ≤ max (2 / (1 - ν)) (12 * N₀) * (Canon.a K K' ν β₀ + 1) ^ 4 / Ps_dir
  hlamA_P : |Canon.lamA K K' ν β₀| ≤ max (2 / (1 - ν)) (12 * N₀) * (Canon.a K K' ν β₀ + 1) ^ 4 / Ps_dir
  -- Geometry thresholds at `Ps_dir` and `Canon.Ps`
  hP_drift : 10000 * Canon.a K K' ν β₀ ≤ Ps_dir
  hP_aT : 102 * Canon.a K K' ν β₀ * (Canon.a K K' ν β₀ + 1) ≤ Ps_dir
  hP_xc_half : 1 / 2 ≤ xof Ps_dir innerC0 (-(100 * Real.log Ps_dir))
  hP_xc_1 : xof Ps_dir innerC0 (-(100 * Real.log Ps_dir)) ≤ 1
  hP_s1 : 1 ≤ xof Ps_dir innerC0 (K_s * Real.log Ps_dir)
  hP_xh1 : 1 ≤ xof Ps_dir innerC0 (K_H * Real.log Ps_dir)
  hP_xh32 : xof Ps_dir innerC0 (K_H * Real.log Ps_dir) ≤ 3 / 2
  hP_xh1_can : 1 ≤ xof (Canon.Ps K K' ν β₀) innerC0 (K_H * Real.log (Canon.Ps K K' ν β₀))
  hP_xh32_can : xof (Canon.Ps K K' ν β₀) innerC0 (K_H * Real.log (Canon.Ps K K' ν β₀)) ≤ 3 / 2
  hP_gap : 2 / Ps_dir ≤ xof Ps_dir innerC0 (K_H * Real.log Ps_dir) - xof Ps_dir innerC0 (-(100 * Real.log Ps_dir))
  hlogPs_le : Real.log Ps_dir ≤ Canon.a K K' ν β₀ + 1
  hCq_strip : Cq * Canon.a K K' ν β₀ ^ 6 * (1 + 100 * Real.log Ps_dir) ≤ Ps_dir
  hCq_cold : Cq * Ps_dir ^ (-97 : ℝ) ≤ 1
  hstrip_x0 : ∀ η : ℝ, |η| ≤ K_strip * Real.log Ps_dir → 0 ≤ xof Ps_dir innerC0 η
  -- Realness, forced equation, norm, and strip bounds for `Canon.WS` and `Canon.WA`
  hWS_star : star (Canon.WS K K' ν β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀)) =
    Canon.WS K K' ν β₀ hν1 hν2.le ha₀
  hWA_star : star (Canon.WA K K' ν N₀ β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀)) =
    Canon.WA K K' ν N₀ β₀ hν1 hν2.le ha₀
  hWS_eq : (Canon.lamS K K' ν β₀ : ℂ) • (Canon.WS K K' ν β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀)) -
    Canon.L K K' ν β₀ hν1 hν2.le ha₀ (Canon.WS K K' ν β₀ hν1 hν2.le ha₀) =
    CentralSp.forcingVec ha₀ (Canon.prof K K' ν β₀) ν
      (β₀ * deriv (Canon.a K K' ν) β₀) (β₀ * deriv (Canon.mu K K' ν) β₀)
      (β₀ * deriv (Canon.lamS K K' ν) β₀) (wDot K K' ν β₀) (rDot K K' ν β₀)
      (Canon.phiS K K' ν β₀ hν1 hν2.le ha₀)
  hWA_eq : (Canon.lamA K K' ν β₀ : ℂ) • (Canon.WA K K' ν N₀ β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀)) -
    Canon.L K K' ν β₀ hν1 hν2.le ha₀ (Canon.WA K K' ν N₀ β₀ hν1 hν2.le ha₀) =
    CentralSp.forcingVec ha₀ (Canon.prof K K' ν β₀) ν
      (β₀ * deriv (Canon.a K K' ν) β₀) (β₀ * deriv (Canon.mu K K' ν) β₀)
      (β₀ * deriv (Canon.lamA K K' ν) β₀) (wDot K K' ν β₀) (rDot K K' ν β₀)
      (Canon.phiA K K' ν β₀ hν1 hν2.le ha₀)
  hWS_n : ‖(Canon.WS K K' ν β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀))‖ ≤ C_W * (Canon.a K K' ν β₀ + 1) ^ k_W
  hWA_n : ‖(Canon.WA K K' ν N₀ β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀))‖ ≤ C_W * (Canon.a K K' ν β₀ + 1) ^ k_W
  hWS_strip : ∀ η : ℝ, |η| ≤ K_H * Real.log Ps_dir →
    ‖ouRep ha₀ (Canon.WS K K' ν β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀)).1 (xof Ps_dir innerC0 η)‖ +
    ‖ouRep ha₀ (Canon.WS K K' ν β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀)).2 (xof Ps_dir innerC0 η)‖ ≤
      C_W * (Canon.a K K' ν β₀ + 1) ^ k_W
  hWA_strip : ∀ η : ℝ, |η| ≤ K_H * Real.log Ps_dir →
    ‖ouRep ha₀ (Canon.WA K K' ν N₀ β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀)).1 (xof Ps_dir innerC0 η)‖ +
    ‖ouRep ha₀ (Canon.WA K K' ν N₀ β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀)).2 (xof Ps_dir innerC0 η)‖ ≤
      C_W * (Canon.a K K' ν β₀ + 1) ^ k_W
  -- Forcing bounds at actual `lamDot_s, lamDot_a` (at `Ps_dir`)
  hFS :
    let a := Canon.a K K' ν β₀
    let Pr := Canon.prof K K' ν β₀
    let uS := fun x => (ouRep ha₀ (Canon.phiS K K' ν β₀ hν1 hν2.le ha₀ : H2 a).1 x).re
    let uS' := fun x => (ouRepD ha₀ (Canon.phiS K K' ν β₀ hν1 hν2.le ha₀ : H2 a).1 x).re
    let vS := fun x => (ouRep ha₀ (Canon.phiS K K' ν β₀ hν1 hν2.le ha₀ : H2 a).2 x).re
    let vS' := fun x => (ouRepD ha₀ (Canon.phiS K K' ν β₀ hν1 hν2.le ha₀ : H2 a).2 x).re
    let aDot := β₀ * deriv (Canon.a K K' ν) β₀
    let μDot := β₀ * deriv (Canon.mu K K' ν) β₀
    let lamDotS := β₀ * deriv (Canon.lamS K K' ν) β₀
    let wD := wDot K K' ν β₀
    let rD := rDot K K' ν β₀
    let FS_u := forcingFu aDot μDot lamDotS ν Pr.E wD rD uS uS' vS
    let FS_v := forcingFv aDot lamDotS ν Pr.E wD rD uS vS vS'
    let FS := forcingVec ha₀ Pr ν aDot μDot lamDotS wD rD (Canon.phiS K K' ν β₀ hν1 hν2.le ha₀)
    ContinuousOn FS_u (Ici 0) ∧ ContinuousOn FS_v (Ici 0) ∧
    ((FS.1 : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (FS_u x : ℂ)) ∧
    ((FS.2 : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (FS_v x : ℂ)) ∧
    ‖R10.toLpOU a (fun x => (forcingReactDensity ν Pr.E wD rD uS vS x : ℂ))‖ ≤ C_B * (a + 1) ^ 27 ∧
    ‖FS‖ ≤ C_F * (a + 1) ^ (max k_ld 27 + 2) * Ps_dir ∧
    (∀ x ≥ xof Ps_dir innerC0 (K_s * Real.log Ps_dir),
      |FS_u x| ≤ C_hot * (a + 1) ^ (max k_ld 4 + 22) * Ps_dir ^ (-(max (H + 5) 9 + 3)) * (1 + x) ^ (1 / 2 : ℝ) ∧
      |FS_v x| ≤ C_hot * (a + 1) ^ (max k_ld 4 + 22) * Ps_dir ^ (-1 : ℝ) * (1 + x) ^ (1 / 2 : ℝ) ∧
      |Pr.E x * wD x * uS x| + |ν * rD x * vS x| ≤
        7 * 10 ^ 7 * (C_h + 1) * (a + 1) ^ 22 * Ps_dir ^ (-(max (H + 5) 9 + 3)) * (1 + x) ^ (1 / 2 : ℝ)) ∧
    (∀ x ∈ Icc 0 (xof Ps_dir innerC0 (-(100 * Real.log Ps_dir))),
      |FS_u x| + |FS_v x| ≤ C_cold * (a + 1) ^ (k_ld + 41) ∧ |Pr.E x * wD x| + |ν * rD x| ≤ 1) ∧
    (∀ η : ℝ, |η| ≤ K_s * Real.log Ps_dir →
      |FS_u (xof Ps_dir innerC0 η)| + |FS_v (xof Ps_dir innerC0 η)| ≤ C_str * (a + 1) ^ (k_ld + 41) * Ps_dir ^ 2) ∧
    (∀ x ∈ Icc (xof Ps_dir innerC0 (-(100 * Real.log Ps_dir))) (xof Ps_dir innerC0 (K_s * Real.log Ps_dir)),
      |Pr.E x * wD x * uS x + ν * rD x * vS x| ≤ 9 * 10 ^ 6 * (K_s + 1) * N_mode * (a + 1) ^ 24 * Pr.E x)
  hFA :
    let a := Canon.a K K' ν β₀
    let Pr := Canon.prof K K' ν β₀
    let uA := fun x => (ouRep ha₀ (Canon.phiA K K' ν β₀ hν1 hν2.le ha₀ : H2 a).1 x).re
    let uA' := fun x => (ouRepD ha₀ (Canon.phiA K K' ν β₀ hν1 hν2.le ha₀ : H2 a).1 x).re
    let vA := fun x => (ouRep ha₀ (Canon.phiA K K' ν β₀ hν1 hν2.le ha₀ : H2 a).2 x).re
    let vA' := fun x => (ouRepD ha₀ (Canon.phiA K K' ν β₀ hν1 hν2.le ha₀ : H2 a).2 x).re
    let aDot := β₀ * deriv (Canon.a K K' ν) β₀
    let μDot := β₀ * deriv (Canon.mu K K' ν) β₀
    let lamDotA := β₀ * deriv (Canon.lamA K K' ν) β₀
    let wD := wDot K K' ν β₀
    let rD := rDot K K' ν β₀
    let FA_u := forcingFu aDot μDot lamDotA ν Pr.E wD rD uA uA' vA
    let FA_v := forcingFv aDot lamDotA ν Pr.E wD rD uA vA vA'
    let FA := forcingVec ha₀ Pr ν aDot μDot lamDotA wD rD (Canon.phiA K K' ν β₀ hν1 hν2.le ha₀)
    ContinuousOn FA_u (Ici 0) ∧ ContinuousOn FA_v (Ici 0) ∧
    ((FA.1 : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (FA_u x : ℂ)) ∧
    ((FA.2 : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (FA_v x : ℂ)) ∧
    ‖R10.toLpOU a (fun x => (forcingReactDensity ν Pr.E wD rD uA vA x : ℂ))‖ ≤ C_B * (a + 1) ^ 27 ∧
    ‖FA‖ ≤ C_F * (a + 1) ^ (max k_ld 27 + 2) * Ps_dir ∧
    (∀ x ≥ xof Ps_dir innerC0 (K_s * Real.log Ps_dir),
      |FA_u x| ≤ C_hot * (a + 1) ^ (max k_ld 4 + 22) * Ps_dir ^ (-(max (H + 5) 9 + 3)) * (1 + x) ^ (1 / 2 : ℝ) ∧
      |FA_v x| ≤ C_hot * (a + 1) ^ (max k_ld 4 + 22) * Ps_dir ^ (-1 : ℝ) * (1 + x) ^ (1 / 2 : ℝ) ∧
      |Pr.E x * wD x * uA x| + |ν * rD x * vA x| ≤
        7 * 10 ^ 7 * (C_h + 1) * (a + 1) ^ 22 * Ps_dir ^ (-(max (H + 5) 9 + 3)) * (1 + x) ^ (1 / 2 : ℝ)) ∧
    (∀ x ∈ Icc 0 (xof Ps_dir innerC0 (-(100 * Real.log Ps_dir))),
      |FA_u x| + |FA_v x| ≤ C_cold * (a + 1) ^ (k_ld + 41) ∧ |Pr.E x * wD x| + |ν * rD x| ≤ 1) ∧
    (∀ η : ℝ, |η| ≤ K_s * Real.log Ps_dir →
      |FA_u (xof Ps_dir innerC0 η)| + |FA_v (xof Ps_dir innerC0 η)| ≤ C_str * (a + 1) ^ (k_ld + 41) * Ps_dir ^ 2) ∧
    (∀ x ∈ Icc (xof Ps_dir innerC0 (-(100 * Real.log Ps_dir))) (xof Ps_dir innerC0 (K_s * Real.log Ps_dir)),
      |Pr.E x * wD x * uA x + ν * rD x * vA x| ≤ 9 * 10 ^ 6 * (K_s + 1) * N_mode * (a + 1) ^ 24 * Pr.E x)
  -- Spatial + hot pack outputs for BOTH `Canon.WS` and `Canon.WA` (at `Ps_dir`)
  hSpS :
    let a := Canon.a K K' ν β₀
    let W := Canon.WS K K' ν β₀ hν1 hν2.le ha₀
    let W1 : ouDomain ha₀ := ⟨(W : H2 a).1, (Submodule.mem_prod.mp W.2).1⟩
    let W2 : ouDomain ha₀ := ⟨(W : H2 a).2, (Submodule.mem_prod.mp W.2).2⟩
    √(formNormSq ha₀ W1.1) + √(formNormSq ha₀ W2.1) +
      ‖dilOp ha₀ W1‖ + ‖dilOp ha₀ W2‖ + ‖(Canon.prof K K' ν β₀).SE.op W1.1‖ ≤ C_sp * (a + 1) ^ k_sp ∧
    a * √(∫ x : ℝ, ‖(x : ℂ) * ouRep ha₀ W1.1 x‖ ^ 2 ∂(ouMeasure a)) +
      a * √(∫ x : ℝ, ‖(x : ℂ) * ouRep ha₀ W2.1 x‖ ^ 2 ∂(ouMeasure a)) ≤ C_sp * (a + 1) ^ k_sp ∧
    (∀ x ∈ Icc (0 : ℝ) 3,
      |(ouRepD ha₀ W1.1 x).re| + |(ouRepD ha₀ W2.1 x).re| ≤ C_sp * (a + 1) ^ k_sp * Ps_dir ∧
      |x * (ouRepD ha₀ W1.1 x).re| + |x * (ouRepD ha₀ W2.1 x).re| ≤ C_sp * (a + 1) ^ k_sp * Ps_dir) ∧
    (∀ x ≥ xof Ps_dir innerC0 (K_H * Real.log Ps_dir),
      |(ouRep ha₀ W1.1 x).re| + |x * (ouRepD ha₀ W1.1 x).re| ≤ C_H * (a + 1) ^ k_H * Ps_dir ^ (-H) * (1 + x) ^ (5 / 4 : ℝ) ∧
      |(ouRepD ha₀ W1.1 x).re| ≤ C_H * (a + 1) ^ k_H * Ps_dir ^ (-H) * (1 + x) ^ (1 / 4 : ℝ) ∧
      |(ouRep ha₀ W2.1 x).re| ≤ C_H * (a + 1) ^ k_H * (1 + x) ∧
      |x * (ouRepD ha₀ W2.1 x).re| ≤ C_H * (a + 1) ^ k_H * Ps_dir ^ (-1 : ℝ) * (1 + x) ∧
      |(ouRepD ha₀ W2.1 x).re| ≤ C_H * (a + 1) ^ k_H * Ps_dir ^ (-1 : ℝ))
  hSpA :
    let a := Canon.a K K' ν β₀
    let W := Canon.WA K K' ν N₀ β₀ hν1 hν2.le ha₀
    let W1 : ouDomain ha₀ := ⟨(W : H2 a).1, (Submodule.mem_prod.mp W.2).1⟩
    let W2 : ouDomain ha₀ := ⟨(W : H2 a).2, (Submodule.mem_prod.mp W.2).2⟩
    √(formNormSq ha₀ W1.1) + √(formNormSq ha₀ W2.1) +
      ‖dilOp ha₀ W1‖ + ‖dilOp ha₀ W2‖ + ‖(Canon.prof K K' ν β₀).SE.op W1.1‖ ≤ C_sp * (a + 1) ^ k_sp ∧
    a * √(∫ x : ℝ, ‖(x : ℂ) * ouRep ha₀ W1.1 x‖ ^ 2 ∂(ouMeasure a)) +
      a * √(∫ x : ℝ, ‖(x : ℂ) * ouRep ha₀ W2.1 x‖ ^ 2 ∂(ouMeasure a)) ≤ C_sp * (a + 1) ^ k_sp ∧
    (∀ x ∈ Icc (0 : ℝ) 3,
      |(ouRepD ha₀ W1.1 x).re| + |(ouRepD ha₀ W2.1 x).re| ≤ C_sp * (a + 1) ^ k_sp * Ps_dir ∧
      |x * (ouRepD ha₀ W1.1 x).re| + |x * (ouRepD ha₀ W2.1 x).re| ≤ C_sp * (a + 1) ^ k_sp * Ps_dir) ∧
    (∀ x ≥ xof Ps_dir innerC0 (K_H * Real.log Ps_dir),
      |(ouRep ha₀ W1.1 x).re| + |x * (ouRepD ha₀ W1.1 x).re| ≤ C_H * (a + 1) ^ k_H * Ps_dir ^ (-H) * (1 + x) ^ (5 / 4 : ℝ) ∧
      |(ouRepD ha₀ W1.1 x).re| ≤ C_H * (a + 1) ^ k_H * Ps_dir ^ (-H) * (1 + x) ^ (1 / 4 : ℝ) ∧
      |(ouRep ha₀ W2.1 x).re| ≤ C_H * (a + 1) ^ k_H * (1 + x) ∧
      |x * (ouRepD ha₀ W2.1 x).re| ≤ C_H * (a + 1) ^ k_H * Ps_dir ^ (-1 : ℝ) * (1 + x) ∧
      |(ouRepD ha₀ W2.1 x).re| ≤ C_H * (a + 1) ^ k_H * Ps_dir ^ (-1 : ℝ))

set_option maxHeartbeats 4000000 in
/-- Master non-circular construction of `CanonCentralEnvAt` for any `K_strip ≥ 0`, `H ≥ 6`:
1. Obtain `(C_ld, k_ld)` for `|β₀ λ̇_i| ≤ C_ld (a+1)^{k_ld} / Ps_dir` from
   `ampdiagv4_weaknumerator_family` and `ampparamv4_lambda_canon`.
2. Obtain `K_s` from `CentralSp9.centralenvv4_forcing_family` at `H₁ := max (H + 5) 9 + 3`
   (independent of `C_W, k_W`).
3. Define `K_H` explicitly from `K_strip, K_s, H`.
4. Call `Canon5.canon_pinmodes_bundle` at strip width `2 * K_H + 2` with the internal `C¹` bump
   `smoothBump` to obtain `(C_W, k_W)` for `Canon.WS, Canon.WA` on `I_{K_H}`.
5. Apply `CentralSp11a.spatial_scale_thresholds` and `CentralSp11a.spatial_column_pack` directly
   to `Canon.WS` and `Canon.WA`. -/
theorem canon_centralenv_bundle (hF : ColdFamily K K') {ν N₀ K_strip H : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀)
    (hK_strip : 0 ≤ K_strip) (hH6 : 6 ≤ H) :
    ∃ (K_s K_H C_ld C_W C_B C_F C_hot C_cold C_str C_h C_H C_sp N_mode N_D KN Cq : ℝ)
      (k_ld k_W k_H k_sp : ℕ),
      K_strip ≤ K_s ∧ 100 ≤ K_s ∧ K_strip ≤ K_H ∧ 100 ≤ K_H ∧
      K_s + 200 * (max (H + 5) 9 + 7) ≤ K_H ∧
      50 * (max (H + 5) 9 + 11) ≤ K_H ∧
      0 ≤ C_ld ∧ 0 ≤ C_W ∧ 0 ≤ C_B ∧ 0 ≤ C_F ∧ 0 ≤ C_hot ∧ 0 ≤ C_cold ∧ 0 ≤ C_str ∧
      0 ≤ C_h ∧ 0 ≤ C_H ∧ 0 ≤ C_sp ∧ 0 ≤ N_mode ∧ 0 ≤ N_D ∧ 0 ≤ KN ∧ 0 < Cq ∧
      ∃ β_min : ℝ, ∀ β₀ ≥ β_min,
        ∃ (ha₀ : 0 < Canon.a K K' ν β₀) (Ps_dir : ℝ),
          CanonCentralEnvAt K K' (ν := ν) (N₀ := N₀) (K_strip := K_strip) (H := H)
            K_s K_H C_ld C_W C_B C_F C_hot C_cold C_str C_h C_H C_sp N_mode N_D KN Cq
            k_ld k_W k_H k_sp β₀ hν1 hν2 ha₀ Ps_dir := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have h1mν : 0 < 1 - ν := by linarith only [hν2]
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hH1_pos : 0 < max (H + 5) 9 + 3 := by
    have : (9 : ℝ) ≤ max (H + 5) 9 := le_max_right _ _; linarith only [this]
  -- Step 1: Eigenvalue derivative constants `(C_ld, k_ld)` (valid with `/ Ps_dir` since `Ps_dir ≤ 9/2 * P_b`)
  obtain ⟨C_lamS, k_lamS, hClamS0, β_lamS, hlamS_fam⟩ :=
    ampdiagv4_weaknumerator_family hF hν1 hν2 hN₀
  obtain ⟨C_lamA, k_lamA, β_lamA, hClamA0, hlamA_fam⟩ :=
    ampparamv4_lambda_canon hF hν1 hν2
  obtain ⟨C_ld, hCld_def⟩ : ∃ x : ℝ, x = 5 * max C_lamS (C_lamA * (14400 * 10 ^ 5 * 480)) + 1 := ⟨_, rfl⟩
  obtain ⟨k_ld, hkld_def⟩ : ∃ k : ℕ, k = max k_lamS (k_lamA + 9) := ⟨_, rfl⟩
  have hCld0 : 0 ≤ C_ld := by rw [hCld_def]; positivity
  -- Step 2: `CentralSp9.centralenvv4_forcing_family` at `H₁ := max (H + 5) 9 + 3` and `2 * K_strip + 2`
  let K_for_in : ℝ := max (2 * K_strip + 2) 100
  have hKfor0 : 0 ≤ K_for_in := le_trans (by norm_num) (le_max_right _ _)
  obtain ⟨K_s, C_B, C_F, C_hot, C_cold, C_str, C_h, N_mode, N_D, _, KN, Cq,
      hKs_in, hKs100, _, hCB0, hCF0, hChot0, hCcold0, hCstr0, hCh0, hNmode0, hND0, _, hKN0, hCq0,
      β_for, hfor⟩ :=
    CentralSp.centralenvv4_forcing_family hF hν1 hν2 hN₀ (r := 1 / 4) (by norm_num) le_rfl
      hKfor0 hH1_pos hCld0
  have hKs_strip : K_strip ≤ K_s :=
    (by linarith only [hK_strip] : K_strip ≤ 2 * K_strip + 2).trans ((le_max_left _ _).trans hKs_in)
  -- Step 3: Explicit hot cut `K_H` (before obtaining `C_W, k_W` — strictly acyclic!)
  let K_H : ℝ := max (max K_strip (K_s + 200 * (max (H + 5) 9 + 7))) (50 * (max (H + 5) 9 + 11))
  have hKH_strip : K_strip ≤ K_H := (le_max_left _ _).trans (le_max_left _ _)
  have hKH_s : K_s + 200 * (max (H + 5) 9 + 7) ≤ K_H := (le_max_right _ _).trans (le_max_left _ _)
  have hKH_50 : 50 * (max (H + 5) 9 + 11) ≤ K_H := le_max_right _ _
  have hKH100 : 100 ≤ K_H := by
    have : (9 : ℝ) ≤ max (H + 5) 9 := le_max_right _ _; linarith only [hKs100, hKH_s, this]
  -- Step 4: Call `Canon5.canon_pinmodes_bundle` at `2 * K_H + 2` with internal `C¹` bump `smoothBump`
  obtain ⟨_, _, C_proj, C_wg, C_col, C_pm, _, _, _, k_proj, k_wg, k_col, D_pm, _,
      _, _, hCproj0, hCwg0, hCcol0, hCpm0, _, β_pm, hpm⟩ :=
    canon_pinmodes_bundle hF hν1 hν2 hN₀ (K_strip := 2 * K_H + 2) (by linarith only [hKH100])
      smoothBump_continuous smoothBump'_continuous smoothBump_hasDerivAt
      smoothBump_support smoothBump_integral_ne_zero
  obtain ⟨C_W, hCW_def⟩ : ∃ x : ℝ, x = max (max (C_wg + C_col) C_pm) C_proj + 1 := ⟨_, rfl⟩
  obtain ⟨k_W, hkW_def⟩ : ∃ k : ℕ, k = max (max (max k_wg k_col) D_pm) k_proj := ⟨_, rfl⟩
  have hCW0 : 0 ≤ C_W := by rw [hCW_def]; positivity
  -- Opaque combined constants matching `CentralSp11a.spatial_column_pack`
  obtain ⟨C_lam, hClam_def⟩ : ∃ x : ℝ, x = max (2 / (1 - ν)) (12 * N₀) := ⟨_, rfl⟩
  have hClam0 : 0 ≤ C_lam := by rw [hClam_def]; exact le_trans (by positivity) (le_max_left _ _)
  obtain ⟨k_F, hkF_def⟩ : ∃ k : ℕ, k = max k_ld 27 + 2 := ⟨_, rfl⟩
  obtain ⟨k_hot, hkhot_def⟩ : ∃ k : ℕ, k = max k_ld 4 + 22 := ⟨_, rfl⟩
  obtain ⟨k_H, hkH_def⟩ : ∃ k : ℕ, k = 2 * max (max k_W k_F) k_hot + 8 := ⟨_, rfl⟩
  obtain ⟨C_H, hCH_def⟩ : ∃ x : ℝ, x = 10 ^ 19 * (C_W + C_F + C_hot + 1) ^ 2 * (C_lam + 1) := ⟨_, rfl⟩
  obtain ⟨M_φ, hMφ_def⟩ : ∃ x : ℝ, x = KN + 1 := ⟨_, rfl⟩
  obtain ⟨M_dil, hMdil_def⟩ : ∃ x : ℝ, x = 2 * N_D + 2 * C_h + 1 := ⟨_, rfl⟩
  obtain ⟨k_m, hkm_def⟩ : ∃ k : ℕ, k = max (max k_W k_H) (max (k_ld + 2 + 24 + 41) 24) := ⟨_, rfl⟩
  obtain ⟨B, hB_def⟩ : ∃ x : ℝ, x = C_W + C_H + C_cold + C_str + C_hot + C_h + N_mode + M_φ + M_dil + C_ld + K_H + 1 := ⟨_, rfl⟩
  obtain ⟨C_sp, hCsp_def⟩ : ∃ x : ℝ, x = 10 ^ 13 * B ^ 2 := ⟨_, rfl⟩
  obtain ⟨k_sp, hksp_def⟩ : ∃ k : ℕ, k = k_m + 6 := ⟨_, rfl⟩
  have hCH0 : 0 ≤ C_H := by rw [hCH_def]; positivity
  have hMφ0 : 0 ≤ M_φ := by rw [hMφ_def]; linarith only [hKN0]
  have hMdil0 : 0 ≤ M_dil := by rw [hMdil_def]; linarith only [hND0, hCh0]
  have hCsp0 : 0 ≤ C_sp := by rw [hCsp_def]; positivity
  -- Step 5: Thresholds (`spatial_scale_thresholds`, `scale_align_Ps_Pan_at`, static family, rows realness, profile)
  obtain ⟨A_sp, hAsp800, hAsp⟩ :=
    CentralSp.spatial_scale_thresholds (K_s := K_s) (K_h := K_H) (Cq := Cq) (H := H)
      (C_aux := 40 * (10 ^ 18 * (C_W + C_F + C_hot + 1) ^ 2))
      (k_aux := 2 * max (max k_W k_F) k_hot + 4) hKs100 hKH100 hCq0 (by positivity)
  obtain ⟨_, _, _, _, _, _, β_st, hst⟩ := canon_central_static_family hF hν1 hν2
  obtain ⟨_, _, _, β_adj, hadj⟩ := central_rows_real_and_Dstar_family hF hν1 hν2 hN₀
  obtain ⟨β_Z, hZ⟩ := mZero_spec hF
  obtain ⟨C_an, hCan0, β_H2, hH2_f⟩ := profile_hyp_H hF (M := 100) (by norm_num)
  obtain ⟨β_a_big, hβ_a_big⟩ := Filter.eventually_atTop.1
    ((famA_tendsto_atTop hF hνI).eventually_ge_atTop (max A_sp 800))
  -- Thresholds ensuring `Ps_dir ≤ 2 * Canon.Ps`, `1000 ≤ Canon.Ps`, `Cq * a^6 / Ps_dir ≤ 1/12`, `0 ≤ xof` on `I_{K_strip}`
  have hpoly6 := poly_exp_decay (n := 6) (c := 1 / 3) (by norm_num)
  have hpoly1 := poly_exp_decay (n := 1) (c := 1 / 3) (by norm_num)
  have hexp_top : Tendsto (fun a : ℝ => Real.exp (a / 3)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 3))
  obtain ⟨A_al, hA_al⟩ := eventually_atTop.mp (show ∀ᶠ a : ℝ in atTop,
      (800 ≤ a) ∧ (1000 ≤ Real.exp (a / 3)) ∧
      (12 * (Cq + C_an + 1) * a ^ 6 ≤ Real.exp (a / 3)) ∧
      (100 * (a + 1) + 2 ≤ Real.exp (a / 3) / 2) ∧
      ((K_strip + 3) * (a + 1) ≤ Real.exp (a / 3)) ∧
      (K_H * (a + 1) + 2 ≤ Real.exp (a / 3) / 2) by
    have h1 := (hpoly6.const_mul (12 * (Cq + C_an + 1))).eventually (gt_mem_nhds (by rw [mul_zero]; exact one_pos))
    have h2 := (hpoly1.const_mul (2 * (K_strip + K_H + 104) * 2)).eventually (gt_mem_nhds (by rw [mul_zero]; exact one_pos))
    filter_upwards [eventually_ge_atTop (800 : ℝ), hexp_top.eventually (eventually_ge_atTop (1000 : ℝ)), h1, h2] with a ha8 he1 c1 c2
    have he0 : 0 < Real.exp (a / 3) := Real.exp_pos _
    have hinv : Real.exp (-(1 / 3 * a)) = (Real.exp (a / 3))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
    have ha1 : a + 1 ≤ 2 * a := by linarith only [ha8]
    have c1' : 12 * (Cq + C_an + 1) * a ^ 6 ≤ Real.exp (a / 3) := by
      have h := c1.le; rw [hinv] at h
      have h' : 12 * (Cq + C_an + 1) * a ^ 6 / Real.exp (a / 3) ≤ 1 := by
        linarith only [h, show 12 * (Cq + C_an + 1) * a ^ 6 / Real.exp (a / 3) =
          12 * (Cq + C_an + 1) * (a ^ 6 * (Real.exp (a / 3))⁻¹) by ring]
      exact (div_le_one he0).mp h'
    have c2' : 2 * (K_strip + K_H + 104) * (a + 1) ≤ Real.exp (a / 3) := by
      have h := c2.le; rw [pow_one, hinv] at h
      have h' : 2 * (K_strip + K_H + 104) * (2 * a) / Real.exp (a / 3) ≤ 1 := by
        linarith only [h, show 2 * (K_strip + K_H + 104) * (2 * a) / Real.exp (a / 3) =
          2 * (K_strip + K_H + 104) * 2 * (a * (Real.exp (a / 3))⁻¹) by ring]
      rw [div_le_one he0] at h'
      have hposK : 0 ≤ 2 * (K_strip + K_H + 104) := by linarith only [hK_strip, hKH100]
      exact (mul_le_mul_of_nonneg_left ha1 hposK).trans h'
    refine ⟨ha8, he1, c1', ?_, ?_, ?_⟩
    · have : 2 * (100 * (a + 1) + 2) ≤ 2 * (K_strip + K_H + 104) * (a + 1) := by nlinarith only [hK_strip, hKH100, ha8]
      linarith only [this, c2']
    · have : (K_strip + 3) * (a + 1) ≤ 2 * (K_strip + K_H + 104) * (a + 1) := by nlinarith only [hK_strip, hKH100, ha8]
      linarith only [this, c2']
    · have : 2 * (K_H * (a + 1) + 2) ≤ 2 * (K_strip + K_H + 104) * (a + 1) := by nlinarith only [hK_strip, hKH100, ha8]
      linarith only [this, c2'])
  obtain ⟨β_al, hβ_al⟩ := Filter.eventually_atTop.1
    ((famA_tendsto_atTop hF hνI).eventually_ge_atTop A_al)
  let β_min : ℝ :=
    max (max (max β_lamS β_lamA) (max β_for β_pm))
      (max (max (β_st + 1) β_adj) (max (max β_Z β_H2) (max β_a_big β_al)))
  refine ⟨K_s, K_H, C_ld, C_W, C_B, C_F, C_hot, C_cold, C_str, C_h, C_H, C_sp, N_mode, N_D, KN, Cq,
    k_ld, k_W, k_H, k_sp, hKs_strip, hKs100, hKH_strip, hKH100, hKH_s, hKH_50,
    hCld0, hCW0, hCB0, hCF0, hChot0, hCcold0, hCstr0, hCh0, hCH0, hCsp0, hNmode0, hND0, hKN0, hCq0,
    β_min, fun β₀ hβ₀ => ?_⟩
  have h1m : max (max β_lamS β_lamA) (max β_for β_pm) ≤ β₀ := (le_max_left _ _).trans hβ₀
  have h2m : max (max (β_st + 1) β_adj) (max (max β_Z β_H2) (max β_a_big β_al)) ≤ β₀ :=
    (le_max_right _ _).trans hβ₀
  have h2r : max (max β_Z β_H2) (max β_a_big β_al) ≤ β₀ := (le_max_right _ _).trans h2m
  have hβ_lamS : β_lamS ≤ β₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans h1m
  have hβ_lamA : β_lamA ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans h1m
  have hβ_for : β_for ≤ β₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans h1m
  have hβ_pm : β_pm ≤ β₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans h1m
  have hβ_st1 : β_st + 1 ≤ β₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans h2m
  have hβ_adj : β_adj ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans h2m
  have hβ_Z : β_Z ≤ β₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans h2r
  have hβ_H2 : β_H2 ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans h2r
  have hβ_ab : β_a_big ≤ β₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans h2r
  have hβ_al' : β_al ≤ β₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans h2r
  -- Unpack `Canon5.canon_pinmodes_bundle` (gives `ha₀`, `W`, `Prj`, `P`, `hlocS`, `hlocA`, `hφS_dot_n`, `hφA_dot_n`)
  obtain ⟨ha₀, δ_pm, M⟩ := hpm β₀ hβ_pm
  let W := M.hwg
  let Prj := W.hproj
  let P := Prj.hdom
  -- Unpack `Canon2.canon_central_static_family` at `β₀`
  obtain ⟨_, hst₀⟩ := hst β₀ (by linarith only [hβ_st1])
  obtain ⟨ha800, hc₀, hPEc₀, hPFc₀, hμ0, hμ1, hPs0, hPb0, hPs_le_2Pb, hPb_le_2Ps,
    hlamS_neg, hlamS_le1, hlamA_pos, hlamA_le1, hlam_ne,
    _, _, _, _, _, _, _, _, hS0, honly2,
    hφS_eig, hφS_hilb, hφS_star, _, _, _,
    hφA_eig, hφA_0, hφA_star,
    hψS_S, hψS_A, hψA_S, hψA_A,
    _, _, hψS_eig, hψA_eig, _, _, hφA_n_st⟩ := hst₀ ha₀
  -- Unpack `CentralSp9.centralenvv4_forcing_family` at `β₀`
  obtain ⟨ha_f, Pr_f, _, Ps_f, lamS_f, lamA_f, a'_f, _, μ'_f, φS_f, φA_f, _,
    hPE_f, hPμ_f, hPF_f, hPEc_f, hPFc_f, _, hPsf100, hDir_f,
    ha_hd_f, _, hμ_hd_f, haDot_f, hμDot_f,
    hlamSf_neg, hlamSf_le1, hlamSf_asymp, hφSf_eig, hφSf_n, hφSf_star,
    _, hlamAf_le1, hlamAf_rad, hrad_le_f, hφAf_eig, hφAf_0, hφAf_n, hφAf_star,
    _, _, hφSf_m, hφAf_m, hφSf_h4, hφAf_h4, hφSf_dil, hφAf_dil, hFS_f, hFA_f⟩ :=
    hfor β₀ hβ_for
  -- Unpack `ampdiagv4_weaknumerator_family` and `ampparamv4_lambda_canon`
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlamS_dot_raw⟩ :=
    hlamS_fam β₀ hβ_lamS
  obtain ⟨_, _, hlamA_dot_raw, _⟩ := hlamA_fam β₀ hβ_lamA
  -- Realness of `Canon.psiS, Canon.psiA`
  obtain ⟨hψS_real, hψA_real, _⟩ := hadj β₀ hβ_adj ha₀ (Canon.prof K K' ν β₀)
    (Canon.lamS K K' ν β₀) (Canon.lamA K K' ν β₀)
    (Canon.phiS K K' ν β₀ hν1 hν2.le ha₀) (Canon.phiA K K' ν β₀ hν1 hν2.le ha₀)
    (Canon.psiS K K' ν β₀ hν1 hν2.le ha₀) (Canon.psiA K K' ν β₀ hν1 hν2.le ha₀)
    ha800 hc₀.1 hc₀.2.1 (fun x => congrFun hc₀.2.2 x) (by rw [hc₀.2.1]; exact hμ1)
    hlamS_neg hlamS_le1 hlamA_pos hlamA_le1 hlam_ne
    hφS_eig hφS_hilb hφS_star hφA_eig hφA_0 hφA_star hψS_S hψS_A hψA_S hψA_A hψS_eig hψA_eig
  let a₀ : ℝ := Canon.a K K' ν β₀
  let Ps : ℝ := Canon.Ps K K' ν β₀
  let P_b : ℝ := Canon.Pb K K' ν β₀
  let H₀ := H2 a₀
  let Pr₀ := Canon.prof K K' ν β₀
  let L₀ := Canon.L K K' ν β₀ hν1 hν2.le ha₀
  let φS := Canon.phiS K K' ν β₀ hν1 hν2.le ha₀
  let φA := Canon.phiA K K' ν β₀ hν1 hν2.le ha₀
  let ψS := Canon.psiS K K' ν β₀ hν1 hν2.le ha₀
  let ψA := Canon.psiA K K' ν β₀ hν1 hν2.le ha₀
  let φS_f' : (ouDomain ha₀).prod (ouDomain ha₀) := φS_f
  let φA_f' : (ouDomain ha₀).prod (ouDomain ha₀) := φA_f
  have ha1 : 1 ≤ a₀ + 1 := by linarith only [ha800]
  have hPsf0 : 0 < Ps_f := by linarith only [hPsf100]
  -- Profile alignment `Pr_f` ↔ `Pr₀` and `DirectHyp` for `Pr₀`
  have hPE_eq : Pr_f.E = Pr₀.E := hPE_f.trans hc₀.1.symm
  have hPμ_eq : Pr_f.μ = Pr₀.μ := hPμ_f.trans hc₀.2.1.symm
  have hPF_eq : ∀ x, Pr_f.F x = Pr₀.F x := fun x => (hPF_f x).trans (congrFun hc₀.2.2 x).symm
  have hL_f_eq : coupledLin ha₀ hν1 hν2.le Pr_f.Vm Pr_f.Bm (Pr_f.Cm hν0) (Pr_f.Rm hν0) =
      Canon.L K K' ν β₀ hν1 hν2.le ha₀ :=
    LinearMap.ext fun U => CentralSp.coupledOp_eq_of_eq_EFmu ha₀ hν1 hν2.le hPE_eq hPF_eq hPμ_eq U
  have hDir₀ : DirectHyp a₀ ν (Canon.mu K K' ν β₀) Ps_f innerC0 Cq Pr₀.E Pr₀.F
      (asmF K K' β₀ ν (mZero K K' β₀ ν)) (asmF' K K' β₀ ν (mZero K K' β₀ ν)) := by
    have hF_fun : Pr_f.F = Pr₀.F := funext hPF_eq
    have h1 := hDir_f
    rw [hPE_eq, hF_fun, hPμ_f] at h1
    exact h1
  have hE_pos : ∀ x ≥ 0, 0 < Pr₀.E x := fun x hx => by
    rw [hc₀.1]; unfold profE; rw [max_eq_left hx]; exact Real.exp_pos _
  have hf_pos : ∀ x ≥ 0, 0 < asmF K K' β₀ ν (mZero K K' β₀ ν) x := fun x hx => (hDir₀.henv x hx).1
  -- Scale alignment: `100 ≤ Canon.Ps ≤ Ps_f ≤ 2 * Canon.Ps` and `Ps_f ≤ (9/2) * P_b` via `scale_align_Ps_Pan_at`!
  obtain ⟨hZ_box, hZ_Gt⟩ := hZ β₀ hβ_Z ν hνI
  obtain ⟨ξm, hξm0, hξm_max, hH1_an, hH2_an, _⟩ := hH2_f β₀ hβ_H2 ν hνI (mZero K K' β₀ ν) hZ_box hZ_Gt
  have hPs_eq_ξm : Ps = asmP K K' β₀ ν (mZero K K' β₀ ν) ξm :=
    Ps_eq_of_maximizer hξm0 hξm_max
  have ha_al : A_al ≤ a₀ := hβ_al β₀ hβ_al'
  obtain ⟨_, hE1000, h12Cq, h100a_half, hKstrip_exp, hKH_half⟩ := hA_al a₀ ha_al
  have hPs_lo_exp : Real.exp (a₀ / 3) ≤ Ps := by rw [hPs_eq_ξm]; exact hH1_an.1
  have hPs_hi_exp : Ps ≤ Real.exp a₀ := by rw [hPs_eq_ξm]; exact hH1_an.2.1
  have hPs1000 : 1000 ≤ Ps := hE1000.trans hPs_lo_exp
  have hPs100 : 100 ≤ Ps := by linarith only [hPs1000]
  have hEw : ∀ x ≥ 0, Pr₀.E x = Real.exp (asmW K K' β₀ ν (mZero K K' β₀ ν) x) := fun x hx => by
    rw [hc₀.1]; unfold profE; rw [max_eq_left hx]
  have hCq_div : Cq * a₀ ^ 6 / Ps_f ≤ 1 / 12 := by
    rw [div_le_iff₀ hPsf0]
    have h1 : 12 * Cq * a₀ ^ 6 ≤ Real.exp (a₀ / 3) := by
      have : 12 * Cq * a₀ ^ 6 ≤ 12 * (Cq + C_an + 1) * a₀ ^ 6 := by nlinarith only [hCan0, pow_nonneg ha₀.le 6]
      linarith only [this, h12Cq]
    linarith only [h1, hDir₀.hPa.1]
  have hPan1000 : 1000 ≤ √(2 * Real.exp (asmW K K' β₀ ν (mZero K K' β₀ ν) ξm) / ν) := by
    change 1000 ≤ asmP K K' β₀ ν (mZero K K' β₀ ν) ξm
    rw [← hPs_eq_ξm]; exact hPs1000
  obtain ⟨hPs_le_f, hPsf_le_3Ps, hPsf_diff⟩ :=
    scale_align_Ps_Pan_at hDir₀ hCq0.le hCan0.le hξm0 hξm_max hEw hPan1000 hCq_div hH2_an
  change asmP K K' β₀ ν (mZero K K' β₀ ν) ξm ≤ Ps_f at hPs_le_f
  change Ps_f ≤ 3 * asmP K K' β₀ ν (mZero K K' β₀ ν) ξm at hPsf_le_3Ps
  change |Ps_f - asmP K K' β₀ ν (mZero K K' β₀ ν) ξm| ≤ _ at hPsf_diff
  rw [← hPs_eq_ξm] at hPs_le_f hPsf_le_3Ps hPsf_diff
  have hPsf_le_2Ps : Ps_f ≤ 2 * Ps := by
    have hdiff_le : 9 * (Cq + C_an) * a₀ ^ 6 ≤ Ps := by
      have : 9 * (Cq + C_an) * a₀ ^ 6 ≤ 12 * (Cq + C_an + 1) * a₀ ^ 6 := by nlinarith only [hCq0, hCan0, pow_nonneg ha₀.le 6]
      linarith only [this, h12Cq, hPs_lo_exp]
    linarith only [(abs_le.mp hPsf_diff).2, hdiff_le]
  have hPsf_le_Pst : Ps_f ≤ 9 / 2 * P_b := by
    have h1 : Ps ≤ 2 * P_b := hPs_le_2Pb
    linarith only [hPsf_le_2Ps, h1, hPb0]
  -- Velocity identifications (`deriv Canon.a β₀ = a'_f`, `deriv Canon.mu β₀ = μ'_f`)
  have ha_hd_c : HasDerivAt (Canon.a K K' ν) a'_f β₀ := ha_hd_f
  have hμ_hd_c : HasDerivAt (Canon.mu K K' ν) μ'_f β₀ := hμ_hd_f
  have ha_d : DifferentiableAt ℝ (Canon.a K K' ν) β₀ := ha_hd_c.differentiableAt
  have hμ_d : DifferentiableAt ℝ (Canon.mu K K' ν) β₀ := hμ_hd_c.differentiableAt
  have hlamS_d : DifferentiableAt ℝ (Canon.lamS K K' ν) β₀ :=
    (P.hlamS_cd.contDiffAt (isOpen_ball.mem_nhds (Metric.mem_ball_self P.hδ))).differentiableAt one_ne_zero
  have hlamA_d : DifferentiableAt ℝ (Canon.lamA K K' ν) β₀ :=
    (P.hlamA_cd.contDiffAt (isOpen_ball.mem_nhds (Metric.mem_ball_self P.hδ))).differentiableAt one_ne_zero
  have haDot_eq : β₀ * deriv (Canon.a K K' ν) β₀ = β₀ * a'_f := by rw [ha_hd_c.deriv]
  have hμDot_eq : β₀ * deriv (Canon.mu K K' ν) β₀ = β₀ * μ'_f := by rw [hμ_hd_c.deriv]
  have haDot_bd : |β₀ * deriv (Canon.a K K' ν) β₀| ≤ 3 := by rw [haDot_eq]; exact haDot_f
  have hμDot_bd : |β₀ * deriv (Canon.mu K K' ν) β₀| ≤ 4 * Canon.mu K K' ν β₀ := by
    rw [hμDot_eq]; rwa [hPμ_f] at hμDot_f
  -- Eigenvalue derivative bounds with `/ Ps_f` and `/ Canon.Ps`
  have hlamS_dot : |β₀ * deriv (Canon.lamS K K' ν) β₀| ≤ C_ld * (a₀ + 1) ^ k_ld / Ps_f := by
    have h1 : |β₀ * deriv (Canon.lamS K K' ν) β₀| ≤ C_lamS * (a₀ + 1) ^ k_lamS / P_b := hlamS_dot_raw
    have h2 : 1 / P_b ≤ 5 / Ps_f := by rw [div_le_div_iff₀ hPb0 hPsf0]; linarith only [hPsf_le_Pst, hPb0]
    have h3 : C_lamS * (a₀ + 1) ^ k_lamS ≤ (C_ld / 5) * (a₀ + 1) ^ k_ld := by
      have hc : C_lamS ≤ C_ld / 5 := by
        rw [hCld_def, le_div_iff₀ (by norm_num : (0 : ℝ) < 5)]
        linarith only [le_max_left C_lamS (C_lamA * (14400 * 10 ^ 5 * 480))]
      have hp : (a₀ + 1) ^ k_lamS ≤ (a₀ + 1) ^ k_ld := pow_le_pow_right₀ ha1 (by rw [hkld_def]; exact le_max_left _ _)
      exact mul_le_mul hc hp (by positivity) (by positivity)
    calc |β₀ * deriv (Canon.lamS K K' ν) β₀| ≤ C_lamS * (a₀ + 1) ^ k_lamS * (1 / P_b) := by
            linarith only [h1, show C_lamS * (a₀ + 1) ^ k_lamS / P_b = C_lamS * (a₀ + 1) ^ k_lamS * (1 / P_b) by ring]
      _ ≤ ((C_ld / 5) * (a₀ + 1) ^ k_ld) * (5 / Ps_f) := mul_le_mul h3 h2 (by positivity) (by positivity)
      _ = C_ld * (a₀ + 1) ^ k_ld / Ps_f := by ring
  have hlamA_dot : |β₀ * deriv (Canon.lamA K K' ν) β₀| ≤ C_ld * (a₀ + 1) ^ k_ld / Ps_f := by
    have h1 : |β₀ * deriv (Canon.lamA K K' ν) β₀| ≤ C_lamA * (a₀ + 1) ^ k_lamA * Canon.mu K K' ν β₀ := hlamA_dot_raw
    have h2 : Canon.mu K K' ν β₀ ≤ 14400 * 10 ^ 5 * 480 * (a₀ + 1) ^ 9 / P_b :=
      (le_div_iff₀ hPb0).mpr Prj.hμP_bd
    have h3 : 1 / P_b ≤ 5 / Ps_f := by rw [div_le_div_iff₀ hPb0 hPsf0]; linarith only [hPsf_le_Pst, hPb0]
    have hc : C_lamA * (14400 * 10 ^ 5 * 480) ≤ C_ld / 5 := by
      rw [hCld_def, le_div_iff₀ (by norm_num : (0 : ℝ) < 5)]
      linarith only [le_max_right C_lamS (C_lamA * (14400 * 10 ^ 5 * 480))]
    have hp : (a₀ + 1) ^ (k_lamA + 9) ≤ (a₀ + 1) ^ k_ld :=
      pow_le_pow_right₀ ha1 (by rw [hkld_def]; exact le_max_right _ _)
    calc |β₀ * deriv (Canon.lamA K K' ν) β₀|
        ≤ C_lamA * (a₀ + 1) ^ k_lamA * (14400 * 10 ^ 5 * 480 * (a₀ + 1) ^ 9 / P_b) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = (C_lamA * (14400 * 10 ^ 5 * 480) * (a₀ + 1) ^ (k_lamA + 9)) * (1 / P_b) := by rw [pow_add]; ring
      _ ≤ ((C_ld / 5) * (a₀ + 1) ^ k_ld) * (5 / Ps_f) :=
          mul_le_mul (mul_le_mul hc hp (by positivity) (by positivity)) h3 (by positivity) (by positivity)
      _ = C_ld * (a₀ + 1) ^ k_ld / Ps_f := by ring
  have hlamS_dot_can : |β₀ * deriv (Canon.lamS K K' ν) β₀| ≤ 2 * C_ld * (a₀ + 1) ^ k_ld / Ps :=
    hlamS_dot.trans (by
      rw [div_le_div_iff₀ hPsf0 hPs0]
      change C_ld * (a₀ + 1) ^ k_ld * Ps ≤ 2 * C_ld * (a₀ + 1) ^ k_ld * Ps_f
      have h := mul_le_mul_of_nonneg_left hPs_le_f (show 0 ≤ C_ld * (a₀ + 1) ^ k_ld by positivity)
      linarith only [h, show 0 ≤ C_ld * (a₀ + 1) ^ k_ld * Ps_f by positivity])
  have hlamA_dot_can : |β₀ * deriv (Canon.lamA K K' ν) β₀| ≤ 2 * C_ld * (a₀ + 1) ^ k_ld / Ps :=
    hlamA_dot.trans (by
      rw [div_le_div_iff₀ hPsf0 hPs0]
      change C_ld * (a₀ + 1) ^ k_ld * Ps ≤ 2 * C_ld * (a₀ + 1) ^ k_ld * Ps_f
      have h := mul_le_mul_of_nonneg_left hPs_le_f (show 0 ≤ C_ld * (a₀ + 1) ^ k_ld by positivity)
      linarith only [h, show 0 ≤ C_ld * (a₀ + 1) ^ k_ld * Ps_f by positivity])
  -- Identify `lamS_f = Canon.lamS`, `lamA_f = Canon.lamA`, `φA_f' = φA`, and `φS = s • φS_f'` with `|s| ≤ 1`!
  have hr₀_pos : 0 < (1 / 32 : ℝ) * a₀ := by positivity
  have hlamSf_eq : lamS_f = Canon.lamS K K' ν β₀ := by
    have hne : φS_f'.1 ≠ 0 := fun h0 => by have h1 : ‖φS_f'.1‖ = 1 := hφSf_n; rw [h0, norm_zero] at h1; exact zero_ne_one h1
    rcases honly2 φS_f' (lamS_f : ℂ) hne (by rw [← hL_f_eq]; exact hφSf_eig)
        (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith only [hlamSf_le1, ha800]) with h | h
    · exact Complex.ofReal_injective h
    · exfalso; linarith only [Complex.ofReal_injective h, hlamSf_neg, hlamA_pos]
  have hlamAf_eq : lamA_f = Canon.lamA K K' ν β₀ := by
    have hne : φA_f'.1 ≠ 0 := fun h0 => by
      have h1 : ouRep ha₀ φA_f'.1.1 0 = 1 := hφAf_0
      rw [h0, Prod.fst_zero, CentralSp.ouRep_zero ha₀ le_rfl] at h1; exact zero_ne_one h1
    rcases honly2 φA_f' (lamA_f : ℂ) hne (by rw [← hL_f_eq]; exact hφAf_eig)
        (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith only [hlamAf_le1, ha800]) with h | h
    · exfalso
      have hlam_eq : lamA_f = Canon.lamS K K' ν β₀ := Complex.ofReal_injective h
      -- `lamA_f` lies inside `sphere 0 (2 a₀ N₀ / kumG (a₀/2))`, while `PiA_self` kills `φS`!
      have hSa_L : sphere (0 : ℂ) (2 * a₀ * N₀ / kumG (a₀ / 2)) ⊆ nonEig L₀ := fun w hw => by
        have hmem := (P.hRdom w (Or.inr hw)).2 β₀ (Metric.mem_ball_self P.hδ)
        intro u hu
        have hinv := hmem.2.1 (dom0OfDom ha₀ u)
        rw [Ldom_self, dom0ToDom_dom0OfDom, dom0Incl_dom0OfDom, hu, sub_self, map_zero] at hinv
        have h0 := congrArg (dom0Incl ha₀) hinv
        rw [dom0Incl_dom0OfDom, map_zero] at h0; exact h0.symm
      have hN₀_pos : 0 < N₀ := lt_of_lt_of_le (by unfold pocketN0; norm_num) hN₀
      have hra0 : 0 < 2 * a₀ * N₀ / kumG (a₀ / 2) := div_pos (by positivity) (kumG_pos (half_pos ha₀))
      have h1 := congrArg (fun T : H₀ →L[ℂ] H₀ => T φA_f'.1) (PiA_self hν1 hν2.le ha₀ hN₀_pos.le hSa_L)
      simp only [ContinuousLinearMap.comp_apply] at h1
      have hP_re : dom0Incl ha₀ (Canon.PiA K K' ν N₀ β₀ hν1 hν2.le ha₀ β₀ φA_f'.1) = φA_f'.1 := by
        rw [h1]
        exact rieszP_eigen_in (res_isResolventOn hν1 hν2.le ha₀) hra0.le hSa_L
          ((res_differentiableOn hν1 hν2.le ha₀).continuousOn.mono hSa_L)
          φA_f' (by rw [← hL_f_eq]; exact hφAf_eig)
          (by rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact hlamAf_rad)
      rw [P.hPiA_fac0] at hP_re
      have hA0 : ψA φA_f'.1 = 0 := by
        have h0 : ψA (Canon.L K K' ν β₀ hν1 hν2.le ha₀ φA_f') = (Canon.lamA K K' ν β₀ : ℂ) * ψA φA_f'.1 := hψA_eig φA_f'
        rw [← hL_f_eq, show coupledLin ha₀ hν1 hν2.le Pr_f.Vm Pr_f.Bm (Pr_f.Cm hν0) (Pr_f.Rm hν0) φA_f' =
          (lamA_f : ℂ) • φA_f'.1 from hφAf_eig, ψA.map_smul, smul_eq_mul, hlam_eq] at h0
        have hsub : ((Canon.lamS K K' ν β₀ : ℂ) - (Canon.lamA K K' ν β₀ : ℂ)) * ψA φA_f'.1 = 0 := by
          linear_combination h0
        exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (Complex.ofReal_injective.ne hlam_ne))
      rw [hA0, zero_smul] at hP_re; exact hne hP_re.symm
    · exact Complex.ofReal_injective h
  have hP0_split : ∀ g : H₀, rieszP (Canon.res K K' ν β₀ hν1 hν2.le ha₀) 0 ((1 / 32 : ℝ) * a₀) g =
      ψS g • (φS : H₀) + ψA g • (φA : H₀) := fun g => by
    have h := congrArg (fun T : H₀ →L[ℂ] H₀ => T g) Prj.hrieszC_split
    change rieszP (Canon.res K K' ν β₀ hν1 hν2.le ha₀) 0 ((1 / 32 : ℝ) * a₀) g =
      Canon.rieszS K K' ν β₀ hν1 hν2.le ha₀ g + Canon.rieszA K K' ν β₀ hν1 hν2.le ha₀ g at h
    rw [h]
    obtain ⟨_, hst0'⟩ := hst β₀ (by linarith only [hβ_st1])
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, hSfac, hAfac, _, _, _, _, _⟩ := hst0' ha₀
    rw [hSfac g, hAfac g]
  have hφAf_eq : φA_f' = φA := by
    apply Subtype.ext
    have hU := (rieszP_eigen_in (res_isResolventOn hν1 hν2.le ha₀) hr₀_pos.le hS0
      ((res_differentiableOn hν1 hν2.le ha₀).continuousOn.mono hS0) φA_f'
      (by rw [← hL_f_eq]; exact hφAf_eig)
      (by rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith only [hlamAf_le1, ha800])).symm.trans
      (hP0_split φA_f'.1)
    have hS0' : ψS φA_f'.1 = 0 := by
      have h := hψS_eig φA_f'
      rw [← hL_f_eq, show coupledLin ha₀ hν1 hν2.le Pr_f.Vm Pr_f.Bm (Pr_f.Cm hν0) (Pr_f.Rm hν0) φA_f' =
        (lamA_f : ℂ) • φA_f'.1 from hφAf_eig, ψS.map_smul, smul_eq_mul, hlamAf_eq] at h
      have hsub : ((Canon.lamS K K' ν β₀ : ℂ) - (Canon.lamA K K' ν β₀ : ℂ)) * ψS φA_f'.1 = 0 := by
        linear_combination -h
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (Complex.ofReal_injective.ne hlam_ne))
    rw [hS0', zero_smul, zero_add] at hU
    have hfm := mem_formDomain_of_ouDomain ha₀ ⟨(φA : H₀).1, (Submodule.mem_prod.mp φA.2).1⟩
    have hc1 : ψA φA_f'.1 = 1 := by
      have h2 := congrArg (fun p : H₀ => ouRep ha₀ p.1 0) hU
      rw [show ouRep ha₀ φA_f'.1.1 0 = 1 from hφAf_0, Prod.smul_fst,
        ouRep_smul_of_mem ha₀ _ hfm (smul_mem_formDomain ha₀ _ hfm) le_rfl,
        hφA_0, mul_one] at h2; exact h2.symm
    rw [hc1, one_smul] at hU; exact hU
  -- Real scalar `s_S` with `φS = (s_S : ℂ) • φS_f'` and `|s_S| ≤ 1`!
  have hφS_nle : ‖(φS : H₀)‖ ≤ 1 := by
    have hφS_h : ‖(φS : H₀).1‖ ^ 2 + ‖(φS : H₀).2‖ ^ 2 = 1 := hφS_hilb
    rw [Prod.norm_def]
    exact max_le (by nlinarith only [hφS_h, sq_nonneg ‖(φS : H₀).2‖, norm_nonneg (φS : H₀).1])
      (by nlinarith only [hφS_h, sq_nonneg ‖(φS : H₀).1‖, norm_nonneg (φS : H₀).2])
  obtain ⟨s_S, hsS_abs, hφS_eq_smul⟩ : ∃ s : ℝ, |s| ≤ 1 ∧ φS = (s : ℂ) • φS_f' := by
    have hU := (rieszP_eigen_in (res_isResolventOn hν1 hν2.le ha₀) hr₀_pos.le hS0
      ((res_differentiableOn hν1 hν2.le ha₀).continuousOn.mono hS0) φS_f'
      (by rw [← hL_f_eq]; exact hφSf_eig)
      (by rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith only [hlamSf_le1, ha800])).symm.trans
      (hP0_split φS_f'.1)
    have hA0' : ψA φS_f'.1 = 0 := by
      have h := hψA_eig φS_f'
      rw [← hL_f_eq, show coupledLin ha₀ hν1 hν2.le Pr_f.Vm Pr_f.Bm (Pr_f.Cm hν0) (Pr_f.Rm hν0) φS_f' =
        (lamS_f : ℂ) • φS_f'.1 from hφSf_eig, ψA.map_smul, smul_eq_mul, hlamSf_eq] at h
      have hsub : ((Canon.lamA K K' ν β₀ : ℂ) - (Canon.lamS K K' ν β₀ : ℂ)) * ψA φS_f'.1 = 0 := by
        linear_combination -h
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (Complex.ofReal_injective.ne hlam_ne.symm))
    rw [hA0', zero_smul, add_zero] at hU
    have hφS_ne : (φS : H₀) ≠ 0 := by
      intro h0; have hh : ‖(φS : H₀).1‖ ^ 2 + ‖(φS : H₀).2‖ ^ 2 = 1 := hφS_hilb
      rw [h0] at hh; simp at hh
    have hc_real : conj (ψS φS_f'.1) = ψS φS_f'.1 := by
      have h := congrArg star hU
      rw [show star φS_f'.1 = φS_f'.1 from hφSf_star, Prod_Lp_star_smul, hφS_star] at h
      have hsub : (conj (ψS φS_f'.1) - ψS φS_f'.1) • (φS : H₀) = 0 := by
        rw [sub_smul, ← h, ← hU, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hφS_ne)
    have him : (ψS φS_f'.1).im = 0 := by
      have := congrArg Complex.im hc_real; simp only [Complex.conj_im] at this; linarith only [this]
    let c : ℝ := (ψS φS_f'.1).re
    have hcC : ψS φS_f'.1 = (c : ℂ) := Complex.ext rfl (by simp [him])
    rw [hcC] at hU
    have hcn : |c| * ‖(φS : H₀)‖ = 1 := by
      have h := congrArg norm hU
      rw [show ‖φS_f'.1‖ = 1 from hφSf_n, norm_smul, Complex.norm_real, Real.norm_eq_abs] at h; exact h.symm
    have hc_ge1 : 1 ≤ |c| := by nlinarith only [hcn, hφS_nle, abs_nonneg c]
    have hc_ne : c ≠ 0 := fun h0 => by rw [h0, abs_zero] at hc_ge1; linarith only [hc_ge1]
    refine ⟨c⁻¹, ?_, Subtype.ext ?_⟩
    · rw [abs_inv]; exact inv_le_one_of_one_le₀ hc_ge1
    · change (φS : H₀) = ((c⁻¹ : ℝ) : ℂ) • φS_f'.1
      rw [hU, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hc_ne, Complex.ofReal_one, one_smul]
  -- Transfer `hφSf_m`, `hφSf_h4`, `hφSf_dil`, `hFS_f` to `φS` (using `|s_S| ≤ 1`) and `hφAf_*`, `hFA_f` to `φA` (using `φA_f' = φA`)!
  have hφS_m : ∀ η : ℝ, |η| ≤ K_s * Real.log Ps_f →
      ‖ouRep ha₀ (φS : H₀).1 (xof Ps_f innerC0 η)‖ + ‖ouRep ha₀ (φS : H₀).2 (xof Ps_f innerC0 η)‖ +
      ‖ouRepD ha₀ (φS : H₀).1 (xof Ps_f innerC0 η) / (Ps_f : ℂ)‖ +
      ‖ouRepD ha₀ (φS : H₀).2 (xof Ps_f innerC0 η) / (Ps_f : ℂ)‖ ≤ N_mode * (a₀ + 1) ^ 22 := by
    intro η hη
    have h0 := hφSf_m η hη
    have hx0 : 0 ≤ xof Ps_f innerC0 η := by
      have hlog : Real.log Ps_f ≤ a₀ := (Real.log_le_iff_le_exp hPsf0).mpr hDir₀.hPa.2
      have hc0 := innerC0_bounds
      have hKs_le_KH : K_s ≤ K_H := by
        have : (9 : ℝ) ≤ max (H + 5) 9 := le_max_right _ _; linarith only [hKH_s, this]
      have hnum : -(Ps_f) ≤ η - innerC0 := by
        have h1 : -η ≤ K_s * Real.log Ps_f := by linarith only [(abs_le.mp hη).1]
        have h2 : K_s * Real.log Ps_f ≤ K_H * a₀ :=
          mul_le_mul hKs_le_KH hlog (Real.log_nonneg (by linarith only [hPsf100])) (by linarith only [hKH100])
        have hKHa : K_H * a₀ ≤ K_H * (a₀ + 1) := by nlinarith only [hKH100]
        linarith only [h1, h2, hKHa, hc0.2, hKH_half, hDir₀.hPa.1, (Real.exp_pos (a₀ / 3)).le]
      unfold xof
      have hdiv : -(1 : ℝ) ≤ (η - innerC0) / Ps_f := by rw [le_div_iff₀ hPsf0]; linarith only [hnum]
      linarith only [hdiv]
    have hf1 := mem_formDomain_of_ouDomain ha₀ ⟨φS_f'.1.1, (Submodule.mem_prod.mp φS_f'.2).1⟩
    have hf2 := mem_formDomain_of_ouDomain ha₀ ⟨φS_f'.1.2, (Submodule.mem_prod.mp φS_f'.2).2⟩
    have h1 : ouRep ha₀ (φS : H₀).1 (xof Ps_f innerC0 η) = (s_S : ℂ) * ouRep ha₀ φS_f'.1.1 (xof Ps_f innerC0 η) := by
      rw [hφS_eq_smul]; exact ouRep_smul_of_mem ha₀ (s_S : ℂ) hf1 (smul_mem_formDomain ha₀ _ hf1) hx0
    have h2 : ouRep ha₀ (φS : H₀).2 (xof Ps_f innerC0 η) = (s_S : ℂ) * ouRep ha₀ φS_f'.1.2 (xof Ps_f innerC0 η) := by
      rw [hφS_eq_smul]; exact ouRep_smul_of_mem ha₀ (s_S : ℂ) hf2 (smul_mem_formDomain ha₀ _ hf2) hx0
    have h3 : ouRepD ha₀ (φS : H₀).1 (xof Ps_f innerC0 η) = (s_S : ℂ) * ouRepD ha₀ φS_f'.1.1 (xof Ps_f innerC0 η) := by
      rw [hφS_eq_smul]
      exact CentralSp.ouRepD_smul_of_ouDomain ha₀ (s_S : ℂ) ⟨φS_f'.1.1, (Submodule.mem_prod.mp φS_f'.2).1⟩ hx0
    have h4 : ouRepD ha₀ (φS : H₀).2 (xof Ps_f innerC0 η) = (s_S : ℂ) * ouRepD ha₀ φS_f'.1.2 (xof Ps_f innerC0 η) := by
      rw [hφS_eq_smul]
      exact CentralSp.ouRepD_smul_of_ouDomain ha₀ (s_S : ℂ) ⟨φS_f'.1.2, (Submodule.mem_prod.mp φS_f'.2).2⟩ hx0
    rw [h1, h2, h3, h4, mul_div_assoc, mul_div_assoc, norm_mul, norm_mul, norm_mul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs]
    calc |s_S| * ‖ouRep ha₀ φS_f'.1.1 (xof Ps_f innerC0 η)‖ + |s_S| * ‖ouRep ha₀ φS_f'.1.2 (xof Ps_f innerC0 η)‖ +
          |s_S| * ‖ouRepD ha₀ φS_f'.1.1 (xof Ps_f innerC0 η) / (Ps_f : ℂ)‖ +
          |s_S| * ‖ouRepD ha₀ φS_f'.1.2 (xof Ps_f innerC0 η) / (Ps_f : ℂ)‖
        = |s_S| * (‖ouRep ha₀ φS_f'.1.1 (xof Ps_f innerC0 η)‖ + ‖ouRep ha₀ φS_f'.1.2 (xof Ps_f innerC0 η)‖ +
            ‖ouRepD ha₀ φS_f'.1.1 (xof Ps_f innerC0 η) / (Ps_f : ℂ)‖ +
            ‖ouRepD ha₀ φS_f'.1.2 (xof Ps_f innerC0 η) / (Ps_f : ℂ)‖) := by ring
      _ ≤ 1 * (N_mode * (a₀ + 1) ^ 22) := mul_le_mul hsS_abs h0 (by positivity) zero_le_one
      _ = N_mode * (a₀ + 1) ^ 22 := one_mul _
  have hφA_m : ∀ η : ℝ, |η| ≤ K_s * Real.log Ps_f →
      ‖ouRep ha₀ (φA : H₀).1 (xof Ps_f innerC0 η)‖ + ‖ouRep ha₀ (φA : H₀).2 (xof Ps_f innerC0 η)‖ +
      ‖ouRepD ha₀ (φA : H₀).1 (xof Ps_f innerC0 η) / (Ps_f : ℂ)‖ +
      ‖ouRepD ha₀ (φA : H₀).2 (xof Ps_f innerC0 η) / (Ps_f : ℂ)‖ ≤ N_mode * (a₀ + 1) ^ 22 := by
    rw [← hφAf_eq]; exact hφAf_m
  have hφS_dil :
      ‖dilOp ha₀ ⟨(φS : H₀).1, (Submodule.mem_prod.mp φS.2).1⟩‖ ≤ M_dil * (a₀ + 1) ^ 24 ∧
      ‖dilOp ha₀ ⟨(φS : H₀).2, (Submodule.mem_prod.mp φS.2).2⟩‖ ≤ M_dil * (a₀ + 1) ^ 24 := by
    have hd1 : dilOp ha₀ ⟨(φS : H₀).1, (Submodule.mem_prod.mp φS.2).1⟩ =
        (s_S : ℂ) • dilOp ha₀ ⟨φS_f'.1.1, (Submodule.mem_prod.mp φS_f'.2).1⟩ := by
      have h : (⟨(φS : H₀).1, (Submodule.mem_prod.mp φS.2).1⟩ : ouDomain ha₀) =
          (s_S : ℂ) • ⟨φS_f'.1.1, (Submodule.mem_prod.mp φS_f'.2).1⟩ :=
        Subtype.ext (congrArg (fun p : (ouDomain ha₀).prod (ouDomain ha₀) => p.1.1) hφS_eq_smul)
      rw [h, ThermoBlowup.dilOp_smul ha₀]
    have hd2 : dilOp ha₀ ⟨(φS : H₀).2, (Submodule.mem_prod.mp φS.2).2⟩ =
        (s_S : ℂ) • dilOp ha₀ ⟨φS_f'.1.2, (Submodule.mem_prod.mp φS_f'.2).2⟩ := by
      have h : (⟨(φS : H₀).2, (Submodule.mem_prod.mp φS.2).2⟩ : ouDomain ha₀) =
          (s_S : ℂ) • ⟨φS_f'.1.2, (Submodule.mem_prod.mp φS_f'.2).2⟩ :=
        Subtype.ext (congrArg (fun p : (ouDomain ha₀).prod (ouDomain ha₀) => p.1.2) hφS_eq_smul)
      rw [h, ThermoBlowup.dilOp_smul ha₀]
    rw [hd1, hd2, norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, hMdil_def]
    exact ⟨(mul_le_mul hsS_abs hφSf_dil.1 (norm_nonneg _) zero_le_one).trans_eq (one_mul _),
           (mul_le_mul hsS_abs hφSf_dil.2 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)⟩
  have hφA_dil :
      ‖dilOp ha₀ ⟨(φA : H₀).1, (Submodule.mem_prod.mp φA.2).1⟩‖ ≤ M_dil * (a₀ + 1) ^ 24 ∧
      ‖dilOp ha₀ ⟨(φA : H₀).2, (Submodule.mem_prod.mp φA.2).2⟩‖ ≤ M_dil * (a₀ + 1) ^ 24 := by
    rw [← hφAf_eq, hMdil_def]; exact hφAf_dil
  -- Spatial scale thresholds at `a₀, Ps_f`
  have ha_sp : A_sp ≤ a₀ := (le_max_left A_sp 800).trans (hβ_a_big β₀ hβ_ab)
  obtain ⟨hP_drift, hP_aT, hP_xc_half, hP_xc_1, hP_s1, hP_xh1, hP_xh32, hP_gap, hP_exp3,
    hP_aux, hCq_strip, hCq_cold⟩ := hAsp a₀ ha_sp Ps_f hDir₀.hPa.1 hDir₀.hPa.2
  have hP_xh1_can : 1 ≤ xof Ps innerC0 (K_H * Real.log Ps) :=
    hP_xh1.trans (xof_hot_le_of_le hPs100 hPs_le_f (by linarith only [hKH100]))
  have hP_xh32_can : xof Ps innerC0 (K_H * Real.log Ps) ≤ 3 / 2 := by
    have hlog : Real.log Ps ≤ a₀ := (Real.log_le_iff_le_exp hPs0).mpr hPs_hi_exp
    have hc0 := innerC0_bounds
    have hnum : K_H * Real.log Ps - innerC0 ≤ Ps / 2 := by
      have h1 : K_H * Real.log Ps ≤ K_H * a₀ := mul_le_mul_of_nonneg_left hlog (by linarith only [hKH100])
      have hKHa : K_H * a₀ ≤ K_H * (a₀ + 1) := by nlinarith only [hKH100]
      linarith only [h1, hKHa, hc0.1, hKH_half, hPs_lo_exp]
    unfold xof
    have hdiv : (K_H * Real.log Ps - innerC0) / Ps ≤ 1 / 2 := by rw [div_le_iff₀ hPs0]; linarith only [hnum]
    linarith only [hdiv]
  have hlogPs_le : Real.log Ps_f ≤ a₀ + 1 :=
    ((Real.log_le_iff_le_exp hPsf0).mpr hDir₀.hPa.2).trans (by linarith only)
  have hstrip_x0 : ∀ η : ℝ, |η| ≤ K_strip * Real.log Ps_f → 0 ≤ xof Ps_f innerC0 η := by
    intro η hη
    have hc0 := innerC0_bounds
    have h1 : -η ≤ K_strip * Real.log Ps_f := by linarith only [(abs_le.mp hη).1]
    have h2 : K_strip * Real.log Ps_f ≤ K_strip * (a₀ + 1) := mul_le_mul_of_nonneg_left hlogPs_le hK_strip
    have hnum : -(Ps_f) ≤ η - innerC0 := by linarith only [h1, h2, hKstrip_exp, hDir₀.hPa.1, hc0.2, ha800]
    unfold xof
    have hdiv : -(1 : ℝ) ≤ (η - innerC0) / Ps_f := by rw [le_div_iff₀ hPsf0]; linarith only [hnum]
    linarith only [hdiv]
  have hP_H15_H : Ps_f ^ (-(max (H + 5) 9 + 3 + 5)) ≤ Ps_f ^ (-H) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith only [hPsf100]) (by
      have : H + 5 ≤ max (H + 5) 9 := le_max_left _ _; linarith only [this])
  have hφS_h4 : ∀ x ≥ xof Ps_f innerC0 (K_s * Real.log Ps_f),
      ‖ouRep ha₀ (φS : H₀).1 x‖ ≤ C_h * (a₀ + 1) ^ 22 * Ps_f ^ (-H) * (1 + x) ^ (1 / 2 : ℝ) ∧
      ‖ouRep ha₀ (φS : H₀).2 x‖ ≤ C_h * (a₀ + 1) ^ 22 * (1 + x) ^ (1 / 4 : ℝ) ∧
      ‖ouRepD ha₀ (φS : H₀).1 x‖ ≤ C_h * (a₀ + 1) ^ 22 * Ps_f ^ (-H) * (1 + x) ^ (-(1 / 2 : ℝ)) ∧
      ‖ouRepD ha₀ (φS : H₀).2 x‖ ≤ C_h * (a₀ + 1) ^ 22 * (|Canon.lamS K K' ν β₀| + Ps_f ^ (-H)) * (1 + x) ^ (-(1 / 2 : ℝ)) := by
    intro x hx
    have hx0 : 0 ≤ x := by linarith only [hP_s1, hx]
    have h0 := hφSf_h4 x hx
    rw [hlamSf_eq] at h0
    have hf1 := mem_formDomain_of_ouDomain ha₀ ⟨φS_f'.1.1, (Submodule.mem_prod.mp φS_f'.2).1⟩
    have hf2 := mem_formDomain_of_ouDomain ha₀ ⟨φS_f'.1.2, (Submodule.mem_prod.mp φS_f'.2).2⟩
    have h1 : ‖ouRep ha₀ (φS : H₀).1 x‖ ≤ ‖ouRep ha₀ φS_f'.1.1 x‖ := by
      rw [hφS_eq_smul, show ((s_S : ℂ) • φS_f' : (ouDomain ha₀).prod (ouDomain ha₀)).1.1 = (s_S : ℂ) • φS_f'.1.1 from rfl,
        ouRep_smul_of_mem ha₀ (s_S : ℂ) hf1 (smul_mem_formDomain ha₀ _ hf1) hx0, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right hsS_abs (norm_nonneg _)).trans_eq (one_mul _)
    have h2 : ‖ouRep ha₀ (φS : H₀).2 x‖ ≤ ‖ouRep ha₀ φS_f'.1.2 x‖ := by
      rw [hφS_eq_smul, show ((s_S : ℂ) • φS_f' : (ouDomain ha₀).prod (ouDomain ha₀)).1.2 = (s_S : ℂ) • φS_f'.1.2 from rfl,
        ouRep_smul_of_mem ha₀ (s_S : ℂ) hf2 (smul_mem_formDomain ha₀ _ hf2) hx0, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right hsS_abs (norm_nonneg _)).trans_eq (one_mul _)
    have h3 : ‖ouRepD ha₀ (φS : H₀).1 x‖ ≤ ‖ouRepD ha₀ φS_f'.1.1 x‖ := by
      have hs1 : (⟨(φS : H₀).1, (Submodule.mem_prod.mp φS.2).1⟩ : ouDomain ha₀) =
          (s_S : ℂ) • ⟨φS_f'.1.1, (Submodule.mem_prod.mp φS_f'.2).1⟩ :=
        Subtype.ext (congrArg (fun p : (ouDomain ha₀).prod (ouDomain ha₀) => p.1.1) hφS_eq_smul)
      have heq3 : ouRepD ha₀ (φS : H₀).1 x = (s_S : ℂ) * ouRepD ha₀ φS_f'.1.1 x := by
        change ouRepD ha₀ ((⟨(φS : H₀).1, (Submodule.mem_prod.mp φS.2).1⟩ : ouDomain ha₀) : Lp ℂ 2 (ouMeasure a₀)) x = _
        rw [hs1]; exact CentralSp.ouRepD_smul_of_ouDomain ha₀ (s_S : ℂ) ⟨φS_f'.1.1, (Submodule.mem_prod.mp φS_f'.2).1⟩ hx0
      rw [heq3, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right hsS_abs (norm_nonneg _)).trans_eq (one_mul _)
    have h4 : ‖ouRepD ha₀ (φS : H₀).2 x‖ ≤ ‖ouRepD ha₀ φS_f'.1.2 x‖ := by
      have hs2 : (⟨(φS : H₀).2, (Submodule.mem_prod.mp φS.2).2⟩ : ouDomain ha₀) =
          (s_S : ℂ) • ⟨φS_f'.1.2, (Submodule.mem_prod.mp φS_f'.2).2⟩ :=
        Subtype.ext (congrArg (fun p : (ouDomain ha₀).prod (ouDomain ha₀) => p.1.2) hφS_eq_smul)
      have heq4 : ouRepD ha₀ (φS : H₀).2 x = (s_S : ℂ) * ouRepD ha₀ φS_f'.1.2 x := by
        change ouRepD ha₀ ((⟨(φS : H₀).2, (Submodule.mem_prod.mp φS.2).2⟩ : ouDomain ha₀) : Lp ℂ 2 (ouMeasure a₀)) x = _
        rw [hs2]; exact CentralSp.ouRepD_smul_of_ouDomain ha₀ (s_S : ℂ) ⟨φS_f'.1.2, (Submodule.mem_prod.mp φS_f'.2).2⟩ hx0
      rw [heq4, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right hsS_abs (norm_nonneg _)).trans_eq (one_mul _)
    refine ⟨(h1.trans h0.1).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP_H15_H (by positivity)) (Real.rpow_nonneg (by linarith only [hx0]) _)),
      h2.trans h0.2.1,
      (h3.trans h0.2.2.1).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP_H15_H (by positivity)) (Real.rpow_nonneg (by linarith only [hx0]) _)),
      (h4.trans h0.2.2.2).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [hP_H15_H]) (by positivity)) (Real.rpow_nonneg (by linarith only [hx0]) _))⟩
  have hφA_h4 : ∀ x ≥ xof Ps_f innerC0 (K_s * Real.log Ps_f),
      ‖ouRep ha₀ (φA : H₀).1 x‖ ≤ C_h * (a₀ + 1) ^ 22 * Ps_f ^ (-H) * (1 + x) ^ (1 / 2 : ℝ) ∧
      ‖ouRep ha₀ (φA : H₀).2 x‖ ≤ C_h * (a₀ + 1) ^ 22 * (1 + x) ^ (1 / 4 : ℝ) ∧
      ‖ouRepD ha₀ (φA : H₀).1 x‖ ≤ C_h * (a₀ + 1) ^ 22 * Ps_f ^ (-H) * (1 + x) ^ (-(1 / 2 : ℝ)) ∧
      ‖ouRepD ha₀ (φA : H₀).2 x‖ ≤ C_h * (a₀ + 1) ^ 22 * (|Canon.lamA K K' ν β₀| + Ps_f ^ (-H)) * (1 + x) ^ (-(1 / 2 : ℝ)) := by
    intro x hx
    have hx0 : 0 ≤ x := by linarith only [hP_s1, hx]
    have h0 : ‖ouRep ha₀ φA_f'.1.1 x‖ ≤ C_h * (a₀ + 1) ^ 22 * Ps_f ^ (-(max (H + 5) 9 + 3 + 5)) * (1 + x) ^ (1 / 2 : ℝ) ∧
        ‖ouRep ha₀ φA_f'.1.2 x‖ ≤ C_h * (a₀ + 1) ^ 22 * (1 + x) ^ (1 / 4 : ℝ) ∧
        ‖ouRepD ha₀ φA_f'.1.1 x‖ ≤ C_h * (a₀ + 1) ^ 22 * Ps_f ^ (-(max (H + 5) 9 + 3 + 5)) * (1 + x) ^ (-(1 / 2 : ℝ)) ∧
        ‖ouRepD ha₀ φA_f'.1.2 x‖ ≤ C_h * (a₀ + 1) ^ 22 * (|lamA_f| + Ps_f ^ (-(max (H + 5) 9 + 3 + 5))) * (1 + x) ^ (-(1 / 2 : ℝ)) :=
      hφAf_h4 x hx
    rw [hφAf_eq, hlamAf_eq] at h0
    refine ⟨h0.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP_H15_H (by positivity)) (Real.rpow_nonneg (by linarith only [hx0]) _)),
      h0.2.1,
      h0.2.2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP_H15_H (by positivity)) (Real.rpow_nonneg (by linarith only [hx0]) _)),
      h0.2.2.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [hP_H15_H]) (by positivity)) (Real.rpow_nonneg (by linarith only [hx0]) _))⟩
  have hlamS_P : |Canon.lamS K K' ν β₀| ≤ C_lam * (a₀ + 1) ^ 4 / Ps_f := by
    rw [← hlamSf_eq, abs_of_neg hlamSf_neg]
    have h1 : -(1 / 2) ≤ lamS_f * ((1 - ν) * Ps_f / a₀ ^ 4) + 1 := (abs_le.mp hlamSf_asymp).1
    have h2 : -lamS_f * ((1 - ν) * Ps_f / a₀ ^ 4) ≤ 3 / 2 := by rw [neg_mul]; linarith only [h1]
    have h3 : -lamS_f ≤ 2 / (1 - ν) * a₀ ^ 4 / Ps_f := by
      have hpos : 0 < (1 - ν) * Ps_f := mul_pos h1mν hPsf0
      rw [le_div_iff₀ hPsf0]
      have h4 : -lamS_f * ((1 - ν) * Ps_f) ≤ 3 / 2 * a₀ ^ 4 := by
        have := (div_le_iff₀ (pow_pos ha₀ 4)).mp (by simpa only [mul_div_assoc] using h2 : -lamS_f * ((1 - ν) * Ps_f) / a₀ ^ 4 ≤ 3 / 2)
        linarith only [this]
      have h5 : -lamS_f * Ps_f ≤ (3 / 2 / (1 - ν)) * a₀ ^ 4 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ h1mν]; linarith only [h4]
      have h6 : 3 / 2 / (1 - ν) ≤ 2 / (1 - ν) := div_le_div_of_nonneg_right (by norm_num) h1mν.le
      calc -lamS_f * Ps_f ≤ 3 / 2 / (1 - ν) * a₀ ^ 4 := h5
        _ ≤ 2 / (1 - ν) * a₀ ^ 4 := mul_le_mul_of_nonneg_right h6 (pow_nonneg ha₀.le 4)
    have hc : 2 / (1 - ν) ≤ C_lam := by rw [hClam_def]; exact le_max_left _ _
    have hp : a₀ ^ 4 ≤ (a₀ + 1) ^ 4 := pow_le_pow_left₀ ha₀.le (by linarith only) 4
    exact h3.trans (div_le_div_of_nonneg_right (mul_le_mul hc hp (pow_nonneg ha₀.le 4) hClam0) hPsf0.le)
  have hlamA_P : |Canon.lamA K K' ν β₀| ≤ C_lam * (a₀ + 1) ^ 4 / Ps_f := by
    rw [← hlamAf_eq]
    have h1 : |lamA_f| ≤ 12 * N₀ * a₀ ^ 2 / Ps_f := hlamAf_rad.le.trans hrad_le_f
    have hc : 12 * N₀ ≤ C_lam := by rw [hClam_def]; exact le_max_right _ _
    have hp : a₀ ^ 2 ≤ (a₀ + 1) ^ 4 :=
      (pow_le_pow_left₀ ha₀.le (by linarith only) 2).trans (pow_le_pow_right₀ ha1 (by norm_num))
    exact h1.trans (div_le_div_of_nonneg_right (mul_le_mul hc hp (sq_nonneg a₀) hClam0) hPsf0.le)
  -- Realness and forced equations for `Canon.WS`, `Canon.WA`
  have hWS_star : star (Canon.WS K K' ν β₀ hν1 hν2.le ha₀ : H₀) = Canon.WS K K' ν β₀ hν1 hν2.le ha₀ := by
    rw [WS_coe]
    refine star_deriv_dom0_eq ha₀
      ((W.hphiS_cd.contDiffAt (isOpen_ball.mem_nhds (Metric.mem_ball_self P.hδ))).differentiableAt one_ne_zero) ?_
    filter_upwards [isOpen_ball.mem_nhds (Metric.mem_ball_self P.hδ)] with t ht
    exact (W.hball t ht).1
  have hWA_star : star (Canon.WA K K' ν N₀ β₀ hν1 hν2.le ha₀ : H₀) = Canon.WA K K' ν N₀ β₀ hν1 hν2.le ha₀ := by
    rw [WA_coe]
    refine star_deriv_dom0_eq ha₀
      ((P.hphiA_cd.contDiffAt (isOpen_ball.mem_nhds (Metric.mem_ball_self P.hδ))).differentiableAt one_ne_zero) ?_
    have hδ1 : 0 < min δ_pm 1 := lt_min P.hδ one_pos
    filter_upwards [isOpen_ball.mem_nhds (Metric.mem_ball_self hδ1)] with t ht
    have htw : t ∈ ball β₀ δ_pm := Metric.ball_subset_ball (min_le_left _ _) ht
    have ht1 : |t - β₀| < 1 := by
      have := Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_right _ _) ht)
      rwa [Real.dist_eq] at this
    have htst : β_st ≤ t := by linarith only [(abs_lt.mp ht1).1, hβ_st1]
    obtain ⟨ha_t, hst_t⟩ := hst t htst
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, hφAt_star, _, _, _, _, _, _, _, _, _, _, _⟩ := hst_t ha_t
    have hrep := (P.hphiA_ball t htw).2.2.2.2 ha_t
    exact dom0StarL_eq_of_ouRep_real ha₀ ha_t (Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀ t)
      (Canon.phiA K K' ν t hν1 hν2.le ha_t) hφAt_star hrep.1 hrep.2
  have hLdot₀ := P.hLdot β₀ (Metric.mem_ball_self P.hδ)
  have hWS_eq : (Canon.lamS K K' ν β₀ : ℂ) • (Canon.WS K K' ν β₀ hν1 hν2.le ha₀ : H₀) -
      L₀ (Canon.WS K K' ν β₀ hν1 hν2.le ha₀) =
      CentralSp.forcingVec ha₀ Pr₀ ν (β₀ * deriv (Canon.a K K' ν) β₀) (β₀ * deriv (Canon.mu K K' ν) β₀)
        (β₀ * deriv (Canon.lamS K K' ν) β₀) (wDot K K' ν β₀) (rDot K K' ν β₀) φS :=
    canon_W_forced_eq_of_mode hν1 hν2 ha₀ P.hδ hLdot₀.1 hLdot₀.2.2 (hLdot₀.2.1 (dom0OfDom ha₀ φS))
      hc₀.1 hE_pos hf_pos W.hphiS_cd P.hlamS_cd W.hphiS_0 hφS_star (fun t ht => (W.hball t ht).2.1)
  have hWA_eq : (Canon.lamA K K' ν β₀ : ℂ) • (Canon.WA K K' ν N₀ β₀ hν1 hν2.le ha₀ : H₀) -
      L₀ (Canon.WA K K' ν N₀ β₀ hν1 hν2.le ha₀) =
      CentralSp.forcingVec ha₀ Pr₀ ν (β₀ * deriv (Canon.a K K' ν) β₀) (β₀ * deriv (Canon.mu K K' ν) β₀)
        (β₀ * deriv (Canon.lamA K K' ν) β₀) (wDot K K' ν β₀) (rDot K K' ν β₀) φA :=
    canon_W_forced_eq_of_mode hν1 hν2 ha₀ P.hδ hLdot₀.1 hLdot₀.2.2 (hLdot₀.2.1 (dom0OfDom ha₀ φA))
      hc₀.1 hE_pos hf_pos P.hphiA_cd P.hlamA_cd P.hphiA_0 hφA_star (fun t ht => (P.hphiA_ball t ht).1)
  -- Norm & strip bounds for `Canon.WS`, `Canon.WA`, `Canon.psiS`, `Canon.psiA`
  have hWS_n : ‖(Canon.WS K K' ν β₀ hν1 hν2.le ha₀ : H₀)‖ ≤ C_W * (a₀ + 1) ^ k_W := by
    rw [WS_coe]
    have h1 : ‖dom0Incl ha₀ (β₀ • deriv (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀) β₀)‖ ≤
        C_wg * (a₀ + 1) ^ k_wg := by
      linarith only [W.hwg_bd, norm_nonneg (Canon.psiS K K' ν β₀ hν1 hν2.le ha₀ (dom0Incl ha₀ (β₀ • deriv (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀) β₀))),
        norm_nonneg (β₀ • deriv (Canon.psiSdom K K' ν β₀ hν1 hν2.le ha₀) β₀)]
    have hc : C_wg ≤ C_W := by
      rw [hCW_def]
      linarith only [hCcol0, le_max_left (C_wg + C_col) C_pm, le_max_left (max (C_wg + C_col) C_pm) C_proj]
    have hp : (a₀ + 1) ^ k_wg ≤ (a₀ + 1) ^ k_W := pow_le_pow_right₀ ha1 (by
      rw [hkW_def]; exact ((le_max_left k_wg k_col).trans (le_max_left _ _)).trans (le_max_left _ _))
    exact h1.trans (mul_le_mul hc hp (by positivity) hCW0)
  have hWA_n : ‖(Canon.WA K K' ν N₀ β₀ hν1 hν2.le ha₀ : H₀)‖ ≤ C_W * (a₀ + 1) ^ k_W := by
    rw [WA_coe]
    have h1 : ‖dom0Incl ha₀ (β₀ • deriv (Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀) β₀)‖ ≤
        C_col * (a₀ + 1) ^ k_col := W.hcol_A_bd
    have hc : C_col ≤ C_W := by
      rw [hCW_def]
      linarith only [hCwg0, le_max_left (C_wg + C_col) C_pm, le_max_left (max (C_wg + C_col) C_pm) C_proj]
    have hp : (a₀ + 1) ^ k_col ≤ (a₀ + 1) ^ k_W := pow_le_pow_right₀ ha1 (by
      rw [hkW_def]; exact ((le_max_right k_wg k_col).trans (le_max_left _ _)).trans (le_max_left _ _))
    exact h1.trans (mul_le_mul hc hp (by positivity) hCW0)
  have hψS_n : ‖ψS‖ ≤ C_W * (a₀ + 1) ^ k_W := by
    have hc : C_proj ≤ C_W := by rw [hCW_def]; linarith only [le_max_right (max (C_wg + C_col) C_pm) C_proj]
    have hp : (a₀ + 1) ^ k_proj ≤ (a₀ + 1) ^ k_W := pow_le_pow_right₀ ha1 (by rw [hkW_def]; exact le_max_right _ _)
    exact Prj.hpsiS_n.trans (mul_le_mul hc hp (by positivity) hCW0)
  have hψA_n : ‖ψA‖ ≤ C_W * (a₀ + 1) ^ k_W := by
    have hc : C_proj ≤ C_W := by rw [hCW_def]; linarith only [le_max_right (max (C_wg + C_col) C_pm) C_proj]
    have hp : (a₀ + 1) ^ k_proj ≤ (a₀ + 1) ^ k_W := pow_le_pow_right₀ ha1 (by rw [hkW_def]; exact le_max_right _ _)
    exact Prj.hpsiA_n.trans (mul_le_mul hc hp (by positivity) hCW0)
  have hCpm_le_CW : C_pm * (a₀ + 1) ^ D_pm ≤ C_W * (a₀ + 1) ^ k_W := by
    have hc : C_pm ≤ C_W := by
      rw [hCW_def]; linarith only [le_max_right (C_wg + C_col) C_pm, le_max_left (max (C_wg + C_col) C_pm) C_proj]
    have hp : (a₀ + 1) ^ D_pm ≤ (a₀ + 1) ^ k_W := pow_le_pow_right₀ ha1 (by
      rw [hkW_def]; exact (le_max_right _ D_pm).trans (le_max_left _ _))
    exact mul_le_mul hc hp (by positivity) hCW0
  have hxof_KH_nonneg : ∀ η : ℝ, |η| ≤ K_H * Real.log Ps_f → 0 ≤ xof Ps_f innerC0 η := by
    intro η hη
    have hlog : Real.log Ps_f ≤ a₀ := (Real.log_le_iff_le_exp hPsf0).mpr hDir₀.hPa.2
    have hc0 := innerC0_bounds
    have hnum : -(Ps_f) ≤ η - innerC0 := by
      have h1 : -η ≤ K_H * Real.log Ps_f := by linarith only [(abs_le.mp hη).1]
      have h2 : K_H * Real.log Ps_f ≤ K_H * a₀ := mul_le_mul_of_nonneg_left hlog (by linarith only [hKH100])
      have hKHa : K_H * a₀ ≤ K_H * (a₀ + 1) := by nlinarith only [hKH100]
      linarith only [h1, h2, hKHa, hc0.2, hKH_half, hDir₀.hPa.1, (Real.exp_pos (a₀ / 3)).le]
    unfold xof
    have hdiv : -(1 : ℝ) ≤ (η - innerC0) / Ps_f := by rw [le_div_iff₀ hPsf0]; linarith only [hnum]
    linarith only [hdiv]
  have hWS_strip : ∀ η : ℝ, |η| ≤ K_H * Real.log Ps_f →
      ‖ouRep ha₀ (Canon.WS K K' ν β₀ hν1 hν2.le ha₀ : H₀).1 (xof Ps_f innerC0 η)‖ +
      ‖ouRep ha₀ (Canon.WS K K' ν β₀ hν1 hν2.le ha₀ : H₀).2 (xof Ps_f innerC0 η)‖ ≤ C_W * (a₀ + 1) ^ k_W := fun η hη => by
    rw [WS_coe]
    have hx_mem := xof_strip_mem_obsStrip_smaller hPs100 hPs_le_f hPsf_le_2Ps (by linarith only [hKH100])
      (hxof_KH_nonneg η hη) hη
    exact (M.hlocS _ hx_mem).trans hCpm_le_CW
  have hWA_strip : ∀ η : ℝ, |η| ≤ K_H * Real.log Ps_f →
      ‖ouRep ha₀ (Canon.WA K K' ν N₀ β₀ hν1 hν2.le ha₀ : H₀).1 (xof Ps_f innerC0 η)‖ +
      ‖ouRep ha₀ (Canon.WA K K' ν N₀ β₀ hν1 hν2.le ha₀ : H₀).2 (xof Ps_f innerC0 η)‖ ≤ C_W * (a₀ + 1) ^ k_W := fun η hη => by
    rw [WA_coe]
    have hx_mem := xof_strip_mem_obsStrip_smaller hPs100 hPs_le_f hPsf_le_2Ps (by linarith only [hKH100])
      (hxof_KH_nonneg η hη) hη
    exact (M.hlocA _ hx_mem).trans hCpm_le_CW
  -- Transfer `hFS_f` (scaled by `s_S` with `|s_S| ≤ 1`) and `hFA_f` (identical `φA_f' = φA`) to `Pr₀, φS, φA`!
  have hFA_raw := hFA_f (β₀ * deriv (Canon.lamA K K' ν) β₀) hlamA_dot
  have hFA :
      let uA := fun x => (ouRep ha₀ (φA : H₀).1 x).re
      let uA' := fun x => (ouRepD ha₀ (φA : H₀).1 x).re
      let vA := fun x => (ouRep ha₀ (φA : H₀).2 x).re
      let vA' := fun x => (ouRepD ha₀ (φA : H₀).2 x).re
      let aDot := β₀ * deriv (Canon.a K K' ν) β₀
      let μDot := β₀ * deriv (Canon.mu K K' ν) β₀
      let lamDotA := β₀ * deriv (Canon.lamA K K' ν) β₀
      let wD := wDot K K' ν β₀
      let rD := rDot K K' ν β₀
      let FA_u := forcingFu aDot μDot lamDotA ν Pr₀.E wD rD uA uA' vA
      let FA_v := forcingFv aDot lamDotA ν Pr₀.E wD rD uA vA vA'
      let FA := forcingVec ha₀ Pr₀ ν aDot μDot lamDotA wD rD φA
      ContinuousOn FA_u (Ici 0) ∧ ContinuousOn FA_v (Ici 0) ∧
      ((FA.1 : ℝ → ℂ) =ᵐ[ouMeasure a₀] fun x => (FA_u x : ℂ)) ∧
      ((FA.2 : ℝ → ℂ) =ᵐ[ouMeasure a₀] fun x => (FA_v x : ℂ)) ∧
      ‖R10.toLpOU a₀ (fun x => (forcingReactDensity ν Pr₀.E wD rD uA vA x : ℂ))‖ ≤ C_B * (a₀ + 1) ^ 27 ∧
      ‖FA‖ ≤ C_F * (a₀ + 1) ^ (max k_ld 27 + 2) * Ps_f ∧
      (∀ x ≥ xof Ps_f innerC0 (K_s * Real.log Ps_f),
        |FA_u x| ≤ C_hot * (a₀ + 1) ^ (max k_ld 4 + 22) * Ps_f ^ (-(max (H + 5) 9 + 3)) * (1 + x) ^ (1 / 2 : ℝ) ∧
        |FA_v x| ≤ C_hot * (a₀ + 1) ^ (max k_ld 4 + 22) * Ps_f ^ (-1 : ℝ) * (1 + x) ^ (1 / 2 : ℝ) ∧
        |Pr₀.E x * wD x * uA x| + |ν * rD x * vA x| ≤
          7 * 10 ^ 7 * (C_h + 1) * (a₀ + 1) ^ 22 * Ps_f ^ (-(max (H + 5) 9 + 3)) * (1 + x) ^ (1 / 2 : ℝ)) ∧
      (∀ x ∈ Icc 0 (xof Ps_f innerC0 (-(100 * Real.log Ps_f))),
        |FA_u x| + |FA_v x| ≤ C_cold * (a₀ + 1) ^ (k_ld + 41) ∧ |Pr₀.E x * wD x| + |ν * rD x| ≤ 1) ∧
      (∀ η : ℝ, |η| ≤ K_s * Real.log Ps_f →
        |FA_u (xof Ps_f innerC0 η)| + |FA_v (xof Ps_f innerC0 η)| ≤ C_str * (a₀ + 1) ^ (k_ld + 41) * Ps_f ^ 2) ∧
      (∀ x ∈ Icc (xof Ps_f innerC0 (-(100 * Real.log Ps_f))) (xof Ps_f innerC0 (K_s * Real.log Ps_f)),
        |Pr₀.E x * wD x * uA x + ν * rD x * vA x| ≤ 9 * 10 ^ 6 * (K_s + 1) * N_mode * (a₀ + 1) ^ 24 * Pr₀.E x) := by
    have hburn_eq : ∀ h : Lp ℂ 2 (ouMeasure a₀), R10.burnSource ν Pr_f h = R10.burnSource ν Pr₀ h := fun h => by
      have hSE : (Pr_f.SE.op : Lp ℂ 2 (ouMeasure a₀) →L[ℂ] Lp ℂ 2 (ouMeasure a₀)) h =
          (Pr₀.SE.op : Lp ℂ 2 (ouMeasure a₀) →L[ℂ] Lp ℂ 2 (ouMeasure a₀)) h := by
        apply Lp.ext
        filter_upwards [Pr_f.SE.op_ae h, Pr₀.SE.op_ae h] with x h1 h2
        rw [h1, h2]; change ((Real.sqrt (Pr_f.E x) : ℝ) : ℂ) * _ = ((Real.sqrt (Pr₀.E x) : ℝ) : ℂ) * _; rw [hPE_eq]
      ext1 <;> simp only [R10.burnSource_fst, R10.burnSource_snd, hSE]
    have hFA_vec : forcingVec ha₀ Pr_f ν (β₀ * a'_f) (β₀ * μ'_f) (β₀ * deriv (Canon.lamA K K' ν) β₀)
        (wDot K K' ν β₀) (rDot K K' ν β₀) φA_f' =
        forcingVec ha₀ Pr₀ ν (β₀ * deriv (Canon.a K K' ν) β₀) (β₀ * deriv (Canon.mu K K' ν) β₀)
          (β₀ * deriv (Canon.lamA K K' ν) β₀) (wDot K K' ν β₀) (rDot K K' ν β₀) φA := by
      dsimp only [forcingVec]
      rw [← haDot_eq, ← hμDot_eq, hPE_eq, hφAf_eq, hburn_eq]
    change let u := fun x => (ouRep ha₀ φA_f'.1.1 x).re
        let u' := fun x => (ouRepD ha₀ φA_f'.1.1 x).re
        let v := fun x => (ouRep ha₀ φA_f'.1.2 x).re
        let v' := fun x => (ouRepD ha₀ φA_f'.1.2 x).re
        let F_u := forcingFu (β₀ * a'_f) (β₀ * μ'_f) (β₀ * deriv (Canon.lamA K K' ν) β₀) ν Pr_f.E (wDot K K' ν β₀) (rDot K K' ν β₀) u u' v
        let F_v := forcingFv (β₀ * a'_f) (β₀ * deriv (Canon.lamA K K' ν) β₀) ν Pr_f.E (wDot K K' ν β₀) (rDot K K' ν β₀) u v v'
        let Fv := forcingVec ha₀ Pr_f ν (β₀ * a'_f) (β₀ * μ'_f) (β₀ * deriv (Canon.lamA K K' ν) β₀) (wDot K K' ν β₀) (rDot K K' ν β₀) φA_f'
        ContinuousOn F_u (Ici 0) ∧ ContinuousOn F_v (Ici 0) ∧
        ((Fv.1 : ℝ → ℂ) =ᵐ[ouMeasure a₀] fun x => (F_u x : ℂ)) ∧
        ((Fv.2 : ℝ → ℂ) =ᵐ[ouMeasure a₀] fun x => (F_v x : ℂ)) ∧
        ‖R10.toLpOU a₀ (fun x => (forcingReactDensity ν Pr_f.E (wDot K K' ν β₀) (rDot K K' ν β₀) u v x : ℂ))‖ ≤ C_B * (a₀ + 1) ^ 27 ∧
        ‖Fv‖ ≤ C_F * (a₀ + 1) ^ (max k_ld 27 + 2) * Ps_f ∧
        (∀ x ≥ xof Ps_f innerC0 (K_s * Real.log Ps_f),
          |F_u x| ≤ C_hot * (a₀ + 1) ^ (max k_ld 4 + 22) * Ps_f ^ (-(max (H + 5) 9 + 3)) * (1 + x) ^ (1 / 2 : ℝ) ∧
          |F_v x| ≤ C_hot * (a₀ + 1) ^ (max k_ld 4 + 22) * Ps_f ^ (-1 : ℝ) * (1 + x) ^ (1 / 2 : ℝ) ∧
          |Pr_f.E x * wDot K K' ν β₀ x * u x| + |ν * rDot K K' ν β₀ x * v x| ≤
            7 * 10 ^ 7 * (C_h + 1) * (a₀ + 1) ^ 22 * Ps_f ^ (-(max (H + 5) 9 + 3)) * (1 + x) ^ (1 / 2 : ℝ)) ∧
        (∀ x ∈ Icc 0 (xof Ps_f innerC0 (-(100 * Real.log Ps_f))),
          |F_u x| + |F_v x| ≤ C_cold * (a₀ + 1) ^ (k_ld + 41) ∧ |Pr_f.E x * wDot K K' ν β₀ x| + |ν * rDot K K' ν β₀ x| ≤ 1) ∧
        (∀ η : ℝ, |η| ≤ K_s * Real.log Ps_f →
          |F_u (xof Ps_f innerC0 η)| + |F_v (xof Ps_f innerC0 η)| ≤ C_str * (a₀ + 1) ^ (k_ld + 41) * Ps_f ^ 2) ∧
        (∀ x ∈ Icc (xof Ps_f innerC0 (-(100 * Real.log Ps_f))) (xof Ps_f innerC0 (K_s * Real.log Ps_f)),
          |Pr_f.E x * wDot K K' ν β₀ x * u x + ν * rDot K K' ν β₀ x * v x| ≤ 9 * 10 ^ 6 * (K_s + 1) * N_mode * (a₀ + 1) ^ 24 * Pr_f.E x) at hFA_raw
    dsimp only at hFA_raw ⊢
    rw [hFA_vec, ← haDot_eq, ← hμDot_eq, hPE_eq, hφAf_eq] at hFA_raw
    exact hFA_raw
  have hFS_raw := hFS_f (β₀ * deriv (Canon.lamS K K' ν) β₀) hlamS_dot
  have hFS :
      let uS := fun x => (ouRep ha₀ (φS : H₀).1 x).re
      let uS' := fun x => (ouRepD ha₀ (φS : H₀).1 x).re
      let vS := fun x => (ouRep ha₀ (φS : H₀).2 x).re
      let vS' := fun x => (ouRepD ha₀ (φS : H₀).2 x).re
      let aDot := β₀ * deriv (Canon.a K K' ν) β₀
      let μDot := β₀ * deriv (Canon.mu K K' ν) β₀
      let lamDotS := β₀ * deriv (Canon.lamS K K' ν) β₀
      let wD := wDot K K' ν β₀
      let rD := rDot K K' ν β₀
      let FS_u := forcingFu aDot μDot lamDotS ν Pr₀.E wD rD uS uS' vS
      let FS_v := forcingFv aDot lamDotS ν Pr₀.E wD rD uS vS vS'
      let FS := forcingVec ha₀ Pr₀ ν aDot μDot lamDotS wD rD φS
      ContinuousOn FS_u (Ici 0) ∧ ContinuousOn FS_v (Ici 0) ∧
      ((FS.1 : ℝ → ℂ) =ᵐ[ouMeasure a₀] fun x => (FS_u x : ℂ)) ∧
      ((FS.2 : ℝ → ℂ) =ᵐ[ouMeasure a₀] fun x => (FS_v x : ℂ)) ∧
      ‖R10.toLpOU a₀ (fun x => (forcingReactDensity ν Pr₀.E wD rD uS vS x : ℂ))‖ ≤ C_B * (a₀ + 1) ^ 27 ∧
      ‖FS‖ ≤ C_F * (a₀ + 1) ^ (max k_ld 27 + 2) * Ps_f ∧
      (∀ x ≥ xof Ps_f innerC0 (K_s * Real.log Ps_f),
        |FS_u x| ≤ C_hot * (a₀ + 1) ^ (max k_ld 4 + 22) * Ps_f ^ (-(max (H + 5) 9 + 3)) * (1 + x) ^ (1 / 2 : ℝ) ∧
        |FS_v x| ≤ C_hot * (a₀ + 1) ^ (max k_ld 4 + 22) * Ps_f ^ (-1 : ℝ) * (1 + x) ^ (1 / 2 : ℝ) ∧
        |Pr₀.E x * wD x * uS x| + |ν * rD x * vS x| ≤
          7 * 10 ^ 7 * (C_h + 1) * (a₀ + 1) ^ 22 * Ps_f ^ (-(max (H + 5) 9 + 3)) * (1 + x) ^ (1 / 2 : ℝ)) ∧
      (∀ x ∈ Icc 0 (xof Ps_f innerC0 (-(100 * Real.log Ps_f))),
        |FS_u x| + |FS_v x| ≤ C_cold * (a₀ + 1) ^ (k_ld + 41) ∧ |Pr₀.E x * wD x| + |ν * rD x| ≤ 1) ∧
      (∀ η : ℝ, |η| ≤ K_s * Real.log Ps_f →
        |FS_u (xof Ps_f innerC0 η)| + |FS_v (xof Ps_f innerC0 η)| ≤ C_str * (a₀ + 1) ^ (k_ld + 41) * Ps_f ^ 2) ∧
      (∀ x ∈ Icc (xof Ps_f innerC0 (-(100 * Real.log Ps_f))) (xof Ps_f innerC0 (K_s * Real.log Ps_f)),
        |Pr₀.E x * wD x * uS x + ν * rD x * vS x| ≤ 9 * 10 ^ 6 * (K_s + 1) * N_mode * (a₀ + 1) ^ 24 * Pr₀.E x) := by
    have hburn_eq : ∀ h : Lp ℂ 2 (ouMeasure a₀), R10.burnSource ν Pr_f h = R10.burnSource ν Pr₀ h := fun h => by
      have hSE : (Pr_f.SE.op : Lp ℂ 2 (ouMeasure a₀) →L[ℂ] Lp ℂ 2 (ouMeasure a₀)) h =
          (Pr₀.SE.op : Lp ℂ 2 (ouMeasure a₀) →L[ℂ] Lp ℂ 2 (ouMeasure a₀)) h := by
        apply Lp.ext
        filter_upwards [Pr_f.SE.op_ae h, Pr₀.SE.op_ae h] with x h1 h2
        rw [h1, h2]; change ((Real.sqrt (Pr_f.E x) : ℝ) : ℂ) * _ = ((Real.sqrt (Pr₀.E x) : ℝ) : ℂ) * _; rw [hPE_eq]
      ext1 <;> simp only [R10.burnSource_fst, R10.burnSource_snd, hSE]
    have hFS_vec0 : forcingVec ha₀ Pr_f ν (β₀ * a'_f) (β₀ * μ'_f) (β₀ * deriv (Canon.lamS K K' ν) β₀)
        (wDot K K' ν β₀) (rDot K K' ν β₀) φS_f' =
        forcingVec ha₀ Pr₀ ν (β₀ * deriv (Canon.a K K' ν) β₀) (β₀ * deriv (Canon.mu K K' ν) β₀)
          (β₀ * deriv (Canon.lamS K K' ν) β₀) (wDot K K' ν β₀) (rDot K K' ν β₀) φS_f' := by
      dsimp only [forcingVec]; rw [← haDot_eq, ← hμDot_eq, hPE_eq, hburn_eq]
    change let u := fun x => (ouRep ha₀ φS_f'.1.1 x).re
        let u' := fun x => (ouRepD ha₀ φS_f'.1.1 x).re
        let v := fun x => (ouRep ha₀ φS_f'.1.2 x).re
        let v' := fun x => (ouRepD ha₀ φS_f'.1.2 x).re
        let F_u := forcingFu (β₀ * a'_f) (β₀ * μ'_f) (β₀ * deriv (Canon.lamS K K' ν) β₀) ν Pr_f.E (wDot K K' ν β₀) (rDot K K' ν β₀) u u' v
        let F_v := forcingFv (β₀ * a'_f) (β₀ * deriv (Canon.lamS K K' ν) β₀) ν Pr_f.E (wDot K K' ν β₀) (rDot K K' ν β₀) u v v'
        let Fv := forcingVec ha₀ Pr_f ν (β₀ * a'_f) (β₀ * μ'_f) (β₀ * deriv (Canon.lamS K K' ν) β₀) (wDot K K' ν β₀) (rDot K K' ν β₀) φS_f'
        ContinuousOn F_u (Ici 0) ∧ ContinuousOn F_v (Ici 0) ∧
        ((Fv.1 : ℝ → ℂ) =ᵐ[ouMeasure a₀] fun x => (F_u x : ℂ)) ∧
        ((Fv.2 : ℝ → ℂ) =ᵐ[ouMeasure a₀] fun x => (F_v x : ℂ)) ∧
        ‖R10.toLpOU a₀ (fun x => (forcingReactDensity ν Pr_f.E (wDot K K' ν β₀) (rDot K K' ν β₀) u v x : ℂ))‖ ≤ C_B * (a₀ + 1) ^ 27 ∧
        ‖Fv‖ ≤ C_F * (a₀ + 1) ^ (max k_ld 27 + 2) * Ps_f ∧
        (∀ x ≥ xof Ps_f innerC0 (K_s * Real.log Ps_f),
          |F_u x| ≤ C_hot * (a₀ + 1) ^ (max k_ld 4 + 22) * Ps_f ^ (-(max (H + 5) 9 + 3)) * (1 + x) ^ (1 / 2 : ℝ) ∧
          |F_v x| ≤ C_hot * (a₀ + 1) ^ (max k_ld 4 + 22) * Ps_f ^ (-1 : ℝ) * (1 + x) ^ (1 / 2 : ℝ) ∧
          |Pr_f.E x * wDot K K' ν β₀ x * u x| + |ν * rDot K K' ν β₀ x * v x| ≤
            7 * 10 ^ 7 * (C_h + 1) * (a₀ + 1) ^ 22 * Ps_f ^ (-(max (H + 5) 9 + 3)) * (1 + x) ^ (1 / 2 : ℝ)) ∧
        (∀ x ∈ Icc 0 (xof Ps_f innerC0 (-(100 * Real.log Ps_f))),
          |F_u x| + |F_v x| ≤ C_cold * (a₀ + 1) ^ (k_ld + 41) ∧ |Pr_f.E x * wDot K K' ν β₀ x| + |ν * rDot K K' ν β₀ x| ≤ 1) ∧
        (∀ η : ℝ, |η| ≤ K_s * Real.log Ps_f →
          |F_u (xof Ps_f innerC0 η)| + |F_v (xof Ps_f innerC0 η)| ≤ C_str * (a₀ + 1) ^ (k_ld + 41) * Ps_f ^ 2) ∧
        (∀ x ∈ Icc (xof Ps_f innerC0 (-(100 * Real.log Ps_f))) (xof Ps_f innerC0 (K_s * Real.log Ps_f)),
          |Pr_f.E x * wDot K K' ν β₀ x * u x + ν * rDot K K' ν β₀ x * v x| ≤ 9 * 10 ^ 6 * (K_s + 1) * N_mode * (a₀ + 1) ^ 24 * Pr_f.E x) at hFS_raw
    dsimp only at hFS_raw
    rw [hFS_vec0, ← haDot_eq, ← hμDot_eq, hPE_eq] at hFS_raw
    obtain ⟨hFuc_0, hFvc_0, hF1_0, hF2_0, hCB_0, hCF_0, hhot_0, hcold_0, hstr_0, hJ_0⟩ := hFS_raw
    have hf1 := mem_formDomain_of_ouDomain ha₀ ⟨φS_f'.1.1, (Submodule.mem_prod.mp φS_f'.2).1⟩
    have hf2 := mem_formDomain_of_ouDomain ha₀ ⟨φS_f'.1.2, (Submodule.mem_prod.mp φS_f'.2).2⟩
    have hu_sc : ∀ x ≥ 0, (ouRep ha₀ (φS : H₀).1 x).re = s_S * (ouRep ha₀ φS_f'.1.1 x).re := fun x hx => by
      rw [hφS_eq_smul, show ((s_S : ℂ) • φS_f' : (ouDomain ha₀).prod (ouDomain ha₀)).1.1 = (s_S : ℂ) • φS_f'.1.1 from rfl,
        ouRep_smul_of_mem ha₀ (s_S : ℂ) hf1 (smul_mem_formDomain ha₀ _ hf1) hx,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hv_sc : ∀ x ≥ 0, (ouRep ha₀ (φS : H₀).2 x).re = s_S * (ouRep ha₀ φS_f'.1.2 x).re := fun x hx => by
      rw [hφS_eq_smul, show ((s_S : ℂ) • φS_f' : (ouDomain ha₀).prod (ouDomain ha₀)).1.2 = (s_S : ℂ) • φS_f'.1.2 from rfl,
        ouRep_smul_of_mem ha₀ (s_S : ℂ) hf2 (smul_mem_formDomain ha₀ _ hf2) hx,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hu'_sc : ∀ x ≥ 0, (ouRepD ha₀ (φS : H₀).1 x).re = s_S * (ouRepD ha₀ φS_f'.1.1 x).re := fun x hx => by
      have hs1 : (⟨(φS : H₀).1, (Submodule.mem_prod.mp φS.2).1⟩ : ouDomain ha₀) =
          (s_S : ℂ) • ⟨φS_f'.1.1, (Submodule.mem_prod.mp φS_f'.2).1⟩ :=
        Subtype.ext (congrArg (fun p : (ouDomain ha₀).prod (ouDomain ha₀) => p.1.1) hφS_eq_smul)
      have heq : ouRepD ha₀ (φS : H₀).1 x = (s_S : ℂ) * ouRepD ha₀ φS_f'.1.1 x := by
        change ouRepD ha₀ ((⟨(φS : H₀).1, (Submodule.mem_prod.mp φS.2).1⟩ : ouDomain ha₀) : Lp ℂ 2 (ouMeasure a₀)) x = _
        rw [hs1]; exact CentralSp.ouRepD_smul_of_ouDomain ha₀ (s_S : ℂ) ⟨φS_f'.1.1, (Submodule.mem_prod.mp φS_f'.2).1⟩ hx
      rw [heq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hv'_sc : ∀ x ≥ 0, (ouRepD ha₀ (φS : H₀).2 x).re = s_S * (ouRepD ha₀ φS_f'.1.2 x).re := fun x hx => by
      have hs2 : (⟨(φS : H₀).2, (Submodule.mem_prod.mp φS.2).2⟩ : ouDomain ha₀) =
          (s_S : ℂ) • ⟨φS_f'.1.2, (Submodule.mem_prod.mp φS_f'.2).2⟩ :=
        Subtype.ext (congrArg (fun p : (ouDomain ha₀).prod (ouDomain ha₀) => p.1.2) hφS_eq_smul)
      have heq : ouRepD ha₀ (φS : H₀).2 x = (s_S : ℂ) * ouRepD ha₀ φS_f'.1.2 x := by
        change ouRepD ha₀ ((⟨(φS : H₀).2, (Submodule.mem_prod.mp φS.2).2⟩ : ouDomain ha₀) : Lp ℂ 2 (ouMeasure a₀)) x = _
        rw [hs2]; exact CentralSp.ouRepD_smul_of_ouDomain ha₀ (s_S : ℂ) ⟨φS_f'.1.2, (Submodule.mem_prod.mp φS_f'.2).2⟩ hx
      rw [heq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hFu_sc : ∀ x ≥ 0,
        forcingFu (β₀ * deriv (Canon.a K K' ν) β₀) (β₀ * deriv (Canon.mu K K' ν) β₀)
          (β₀ * deriv (Canon.lamS K K' ν) β₀) ν Pr₀.E (wDot K K' ν β₀) (rDot K K' ν β₀)
          (fun y => (ouRep ha₀ (φS : H₀).1 y).re) (fun y => (ouRepD ha₀ (φS : H₀).1 y).re)
          (fun y => (ouRep ha₀ (φS : H₀).2 y).re) x =
        s_S * forcingFu (β₀ * deriv (Canon.a K K' ν) β₀) (β₀ * deriv (Canon.mu K K' ν) β₀)
          (β₀ * deriv (Canon.lamS K K' ν) β₀) ν Pr₀.E (wDot K K' ν β₀) (rDot K K' ν β₀)
          (fun y => (ouRep ha₀ φS_f'.1.1 y).re) (fun y => (ouRepD ha₀ φS_f'.1.1 y).re)
          (fun y => (ouRep ha₀ φS_f'.1.2 y).re) x := fun x hx => by
      dsimp only [forcingFu]; rw [hu_sc x hx, hu'_sc x hx, hv_sc x hx]; ring
    have hFv_sc : ∀ x ≥ 0,
        forcingFv (β₀ * deriv (Canon.a K K' ν) β₀) (β₀ * deriv (Canon.lamS K K' ν) β₀) ν
          Pr₀.E (wDot K K' ν β₀) (rDot K K' ν β₀)
          (fun y => (ouRep ha₀ (φS : H₀).1 y).re) (fun y => (ouRep ha₀ (φS : H₀).2 y).re)
          (fun y => (ouRepD ha₀ (φS : H₀).2 y).re) x =
        s_S * forcingFv (β₀ * deriv (Canon.a K K' ν) β₀) (β₀ * deriv (Canon.lamS K K' ν) β₀) ν
          Pr₀.E (wDot K K' ν β₀) (rDot K K' ν β₀)
          (fun y => (ouRep ha₀ φS_f'.1.1 y).re) (fun y => (ouRep ha₀ φS_f'.1.2 y).re)
          (fun y => (ouRepD ha₀ φS_f'.1.2 y).re) x := fun x hx => by
      dsimp only [forcingFv]; rw [hu_sc x hx, hv_sc x hx, hv'_sc x hx]; ring
    have hFS_sc : forcingVec ha₀ Pr₀ ν (β₀ * deriv (Canon.a K K' ν) β₀) (β₀ * deriv (Canon.mu K K' ν) β₀)
        (β₀ * deriv (Canon.lamS K K' ν) β₀) (wDot K K' ν β₀) (rDot K K' ν β₀) φS =
        (s_S : ℂ) • forcingVec ha₀ Pr₀ ν (β₀ * deriv (Canon.a K K' ν) β₀) (β₀ * deriv (Canon.mu K K' ν) β₀)
          (β₀ * deriv (Canon.lamS K K' ν) β₀) (wDot K K' ν β₀) (rDot K K' ν β₀) φS_f' := by
      rw [hφS_eq_smul]; exact forcingVec_real_smul ha₀ Pr₀ _ _ φS_f'
    refine ⟨(continuousOn_const.mul hFuc_0).congr (fun x hx => hFu_sc x hx),
      (continuousOn_const.mul hFvc_0).congr (fun x hx => hFv_sc x hx), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hFS_sc, Prod.smul_fst]
      filter_upwards [Lp.coeFn_smul (s_S : ℂ) (forcingVec ha₀ Pr₀ ν (β₀ * deriv (Canon.a K K' ν) β₀)
          (β₀ * deriv (Canon.mu K K' ν) β₀) (β₀ * deriv (Canon.lamS K K' ν) β₀) (wDot K K' ν β₀) (rDot K K' ν β₀) φS_f').1,
        hF1_0, ae_ouMeasure_of_pos (b := a₀) fun x hx => hx] with x hsm h1 hx
      rw [hsm, Pi.smul_apply, h1, hFu_sc x hx.le, Complex.ofReal_mul, smul_eq_mul]
    · rw [hFS_sc, Prod.smul_snd]
      filter_upwards [Lp.coeFn_smul (s_S : ℂ) (forcingVec ha₀ Pr₀ ν (β₀ * deriv (Canon.a K K' ν) β₀)
          (β₀ * deriv (Canon.mu K K' ν) β₀) (β₀ * deriv (Canon.lamS K K' ν) β₀) (wDot K K' ν β₀) (rDot K K' ν β₀) φS_f').2,
        hF2_0, ae_ouMeasure_of_pos (b := a₀) fun x hx => hx] with x hsm h2 hx
      rw [hsm, Pi.smul_apply, h2, hFv_sc x hx.le, Complex.ofReal_mul, smul_eq_mul]
    · -- `‖toLpOU (forcingReactDensity ... φS)‖ ≤ |s_S| * ‖... φS_f'‖`
      have hrxn_eq : R10.toLpOU a₀ (fun x => (forcingReactDensity ν Pr₀.E (wDot K K' ν β₀) (rDot K K' ν β₀)
            (fun y => (ouRep ha₀ (φS : H₀).1 y).re) (fun y => (ouRep ha₀ (φS : H₀).2 y).re) x : ℂ)) =
          (s_S : ℂ) • R10.toLpOU a₀ (fun x => (forcingReactDensity ν Pr₀.E (wDot K K' ν β₀) (rDot K K' ν β₀)
            (fun y => (ouRep ha₀ φS_f'.1.1 y).re) (fun y => (ouRep ha₀ φS_f'.1.2 y).re) x : ℂ)) := by
        let f₀ : ℝ → ℂ := fun x => (forcingReactDensity ν Pr₀.E (wDot K K' ν β₀) (rDot K K' ν β₀)
          (fun y => (ouRep ha₀ φS_f'.1.1 y).re) (fun y => (ouRep ha₀ φS_f'.1.2 y).re) x : ℂ)
        let f_s : ℝ → ℂ := fun x => (forcingReactDensity ν Pr₀.E (wDot K K' ν β₀) (rDot K K' ν β₀)
          (fun y => (ouRep ha₀ (φS : H₀).1 y).re) (fun y => (ouRep ha₀ (φS : H₀).2 y).re) x : ℂ)
        change R10.toLpOU a₀ f_s = (s_S : ℂ) • R10.toLpOU a₀ f₀
        have hae : f_s =ᵐ[ouMeasure a₀] fun x => (s_S : ℂ) * f₀ x := by
          filter_upwards [ae_ouMeasure_of_pos (b := a₀) fun x hx => hx] with x hx
          dsimp only [f_s, f₀, forcingReactDensity]; rw [hu_sc x hx.le, hv_sc x hx.le, ← Complex.ofReal_mul]; congr 1; ring
        by_cases hm : MemLp f₀ 2 (ouMeasure a₀)
        · have hms : MemLp f_s 2 (ouMeasure a₀) := (hm.const_mul (s_S : ℂ)).ae_eq hae.symm
          rw [R10.toLpOU_eq_of_memLp hms, R10.toLpOU_eq_of_memLp hm]
          apply Lp.ext
          filter_upwards [hms.coeFn_toLp, Lp.coeFn_smul (s_S : ℂ) (hm.toLp f₀), hm.coeFn_toLp, hae] with x h1 h2 h3 h4
          rw [h1, h2, Pi.smul_apply, h3, h4, smul_eq_mul]
        · by_cases hs0 : s_S = 0
          · have hae0 : f_s =ᵐ[ouMeasure a₀] fun _ => (0 : ℂ) := by
              filter_upwards [hae] with x hx; rw [hx, hs0, Complex.ofReal_zero, zero_mul]
            have hms : MemLp f_s 2 (ouMeasure a₀) := (MemLp.zero).ae_eq hae0.symm
            rw [R10.toLpOU_eq_of_memLp hms, hs0, Complex.ofReal_zero, zero_smul]
            apply Lp.ext
            filter_upwards [hms.coeFn_toLp, hae0, Lp.coeFn_zero ℂ 2 (ouMeasure a₀)] with x h1 h2 h3
            rw [h1, h2, h3, Pi.zero_apply]
          · have hnot : ¬ MemLp f_s 2 (ouMeasure a₀) := fun hms => hm <| by
              have hae_inv : f₀ =ᵐ[ouMeasure a₀] fun x => ((s_S⁻¹ : ℝ) : ℂ) * f_s x := by
                filter_upwards [hae] with x hx
                rw [hx, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hs0, Complex.ofReal_one, one_mul]
              exact (hms.const_mul ((s_S⁻¹ : ℝ) : ℂ)).ae_eq hae_inv.symm
            simp only [R10.toLpOU, hnot, hm, ↓reduceDIte, smul_zero]
      rw [hrxn_eq, norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul hsS_abs hCB_0 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    · rw [hFS_sc, norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul hsS_abs hCF_0 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    · intro x hx
      have hx0 : 0 ≤ x := by linarith only [hP_s1, hx]
      have h0 := hhot_0 x hx
      dsimp only
      rw [hFu_sc x hx0, hFv_sc x hx0, hu_sc x hx0, hv_sc x hx0, abs_mul, abs_mul]
      refine ⟨(mul_le_mul hsS_abs h0.1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _),
        (mul_le_mul hsS_abs h0.2.1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _), ?_⟩
      have hrew : |Pr₀.E x * wDot K K' ν β₀ x * (s_S * (ouRep ha₀ φS_f'.1.1 x).re)| +
          |ν * rDot K K' ν β₀ x * (s_S * (ouRep ha₀ φS_f'.1.2 x).re)| =
          |s_S| * (|Pr₀.E x * wDot K K' ν β₀ x * (ouRep ha₀ φS_f'.1.1 x).re| +
            |ν * rDot K K' ν β₀ x * (ouRep ha₀ φS_f'.1.2 x).re|) := by
        rw [show Pr₀.E x * wDot K K' ν β₀ x * (s_S * (ouRep ha₀ φS_f'.1.1 x).re) =
            s_S * (Pr₀.E x * wDot K K' ν β₀ x * (ouRep ha₀ φS_f'.1.1 x).re) by ring,
          show ν * rDot K K' ν β₀ x * (s_S * (ouRep ha₀ φS_f'.1.2 x).re) =
            s_S * (ν * rDot K K' ν β₀ x * (ouRep ha₀ φS_f'.1.2 x).re) by ring]
        simp only [abs_mul]; ring
      rw [hrew]
      exact (mul_le_mul hsS_abs h0.2.2 (by positivity) zero_le_one).trans_eq (one_mul _)
    · intro x hx
      have h0 := hcold_0 x hx
      rw [hFu_sc x hx.1, hFv_sc x hx.1, abs_mul, abs_mul, ← mul_add]
      exact ⟨(mul_le_mul hsS_abs h0.1 (by positivity) zero_le_one).trans_eq (one_mul _), h0.2⟩
    · intro η hη
      have h0 := hstr_0 η hη
      have hx0 : 0 ≤ xof Ps_f innerC0 η := by
        have hKs_le_KH : K_s ≤ K_H := by
          have : (9 : ℝ) ≤ max (H + 5) 9 := le_max_right _ _; linarith only [hKH_s, this]
        exact hxof_KH_nonneg η (hη.trans (mul_le_mul_of_nonneg_right hKs_le_KH (Real.log_nonneg (by linarith only [hPsf100]))))
      rw [hFu_sc _ hx0, hFv_sc _ hx0, abs_mul, abs_mul, ← mul_add]
      exact (mul_le_mul hsS_abs h0 (by positivity) zero_le_one).trans_eq (one_mul _)
    · intro x hx
      have hx0 : 0 ≤ x := by linarith only [hP_xc_half, hx.1]
      have h0 := hJ_0 x hx
      dsimp only
      rw [hu_sc x hx0, hv_sc x hx0,
        show Pr₀.E x * wDot K K' ν β₀ x * (s_S * (ouRep ha₀ φS_f'.1.1 x).re) +
          ν * rDot K K' ν β₀ x * (s_S * (ouRep ha₀ φS_f'.1.2 x).re) =
          s_S * (Pr₀.E x * wDot K K' ν β₀ x * (ouRep ha₀ φS_f'.1.1 x).re +
            ν * rDot K K' ν β₀ x * (ouRep ha₀ φS_f'.1.2 x).re) by ring, abs_mul]
      exact (mul_le_mul hsS_abs h0 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  -- Step 6: Apply `CentralSp11a.spatial_column_pack` to `Canon.WS` and `Canon.WA`!
  have hφS_n_M : ‖(φS : H₀)‖ ≤ M_φ * (a₀ + 1) ^ 2 := by
    rw [hMφ_def]; exact hφS_nle.trans (by nlinarith only [ha1, hKN0])
  have hφA_n_M : ‖(φA : H₀)‖ ≤ M_φ * (a₀ + 1) ^ 2 := by
    have h1 : ‖φA_f'.1‖ ≤ KN * (a₀ + 1) ^ 2 := hφAf_n
    rw [hφAf_eq] at h1
    rw [hMφ_def]; exact h1.trans (mul_le_mul_of_nonneg_right (by linarith only) (sq_nonneg _))
  have hSpS := CentralSp.spatial_column_pack (k_W := k_W) (k_F := k_F) (k_hot := k_hot) (k_ld := k_ld)
    (k_φ := 2) (k_dil := 24) (k_H := k_H) (k_m := k_m) (k_sp := k_sp)
    (C_H := C_H) (B := B) (C_sp := C_sp) (H := H) Pr₀
    hkH_def hCH_def hkm_def hB_def hCsp_def hksp_def
    ha₀ ha800 hν1 hν2 hDir₀ hc₀.2.1 hPEc₀ hPFc₀ hE_pos hPsf100 hμ0 hμ1
    hlamS_le1 hlamS_P haDot_bd hμDot_bd hH6
    hCW0 hCF0 hChot0 hCcold0 hCstr0 hCh0 hNmode0 hClam0 hCld0 hMφ0 hMdil0
    hKs100 hKH_s hKH_50 hP_drift hP_aT hP_xc_half hP_xc_1 hP_s1 hP_xh1 hP_xh32 hP_gap hP_exp3
    (by simpa only [hkF_def, hkhot_def] using hP_aux) hlogPs_le hCq_strip hCq_cold
    φS hφS_star hφS_n_M hφS_dil (β₀ * deriv (Canon.lamS K K' ν) β₀) hlamS_dot
    (Canon.WS K K' ν β₀ hν1 hν2.le ha₀) hWS_star hWS_eq hWS_n hWS_strip
    ⟨hFS.1, hFS.2.1, hFS.2.2.1, hFS.2.2.2.1, by rw [hkF_def]; exact hFS.2.2.2.2.2.1,
      by rw [hkhot_def]; exact hFS.2.2.2.2.2.2.1, hFS.2.2.2.2.2.2.2.1, hFS.2.2.2.2.2.2.2.2.1, hFS.2.2.2.2.2.2.2.2.2⟩
  have hSpA := CentralSp.spatial_column_pack (k_W := k_W) (k_F := k_F) (k_hot := k_hot) (k_ld := k_ld)
    (k_φ := 2) (k_dil := 24) (k_H := k_H) (k_m := k_m) (k_sp := k_sp)
    (C_H := C_H) (B := B) (C_sp := C_sp) (H := H) Pr₀
    hkH_def hCH_def hkm_def hB_def hCsp_def hksp_def
    ha₀ ha800 hν1 hν2 hDir₀ hc₀.2.1 hPEc₀ hPFc₀ hE_pos hPsf100 hμ0 hμ1
    hlamA_le1 hlamA_P haDot_bd hμDot_bd hH6
    hCW0 hCF0 hChot0 hCcold0 hCstr0 hCh0 hNmode0 hClam0 hCld0 hMφ0 hMdil0
    hKs100 hKH_s hKH_50 hP_drift hP_aT hP_xc_half hP_xc_1 hP_s1 hP_xh1 hP_xh32 hP_gap hP_exp3
    (by simpa only [hkF_def, hkhot_def] using hP_aux) hlogPs_le hCq_strip hCq_cold
    φA hφA_star hφA_n_M hφA_dil (β₀ * deriv (Canon.lamA K K' ν) β₀) hlamA_dot
    (Canon.WA K K' ν N₀ β₀ hν1 hν2.le ha₀) hWA_star hWA_eq hWA_n hWA_strip
    ⟨hFA.1, hFA.2.1, hFA.2.2.1, hFA.2.2.2.1, by rw [hkF_def]; exact hFA.2.2.2.2.2.1,
      by rw [hkhot_def]; exact hFA.2.2.2.2.2.2.1, hFA.2.2.2.2.2.2.2.1, hFA.2.2.2.2.2.2.2.2.1, hFA.2.2.2.2.2.2.2.2.2⟩
  refine ⟨ha₀, Ps_f, ⟨ha800, hμ0, hμ1, hPs100, hPb0, hPs_le_f, hPsf_le_2Ps, hPsf_le_Pst,
    hPs_le_2Pb, hPb_le_2Ps, hc₀, hPEc₀, hPFc₀, hE_pos, hDir₀,
    ha_d, hμ_d, hlamS_d, hlamA_d, haDot_bd, hμDot_bd,
    hlamS_dot, hlamA_dot, hlamS_dot_can, hlamA_dot_can,
    hlamS_neg, hlamS_le1, hlamA_pos, hlamA_le1,
    hφS_eig, hφS_hilb, hφS_star, hφA_eig, hφA_0, hφA_star,
    by rw [← hMφ_def]; exact hφS_n_M, by rw [← hMφ_def]; exact hφA_n_M,
    hψS_S, hψS_A, hψA_S, hψA_A, hψS_real, hψA_real, hψS_n, hψA_n,
    hφS_m, hφA_m, by rw [← hMdil_def]; exact hφS_dil, by rw [← hMdil_def]; exact hφA_dil,
    hφS_h4, hφA_h4, by rw [← hClam_def]; exact hlamS_P, by rw [← hClam_def]; exact hlamA_P,
    hP_drift, hP_aT, hP_xc_half, hP_xc_1, hP_s1, hP_xh1, hP_xh32, hP_xh1_can, hP_xh32_can,
    hP_gap, hlogPs_le, hCq_strip, hCq_cold, hstrip_x0,
    hWS_star, hWA_star, hWS_eq, hWA_eq, hWS_n, hWA_n, hWS_strip, hWA_strip,
    hFS, hFA, hSpS, hSpA⟩⟩

end Bundle

/-! ### Section 4: Headline Theorems — `centralenvv4:forcing`, `:hot`, `:spatial`, `:prepared` -/

section Headlines

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 1200000 in
/-- **Item 8a — Lemma `centralenvv4:forcing` (Canonical Rule-5 statement, `paper.txt` lines 17762–17843)**:
for the literal named columns `Canon.phiS`, `Canon.phiA`, `Canon.WS`, `Canon.WA`, actual velocities
`aDot = β₀ a'(β₀)`, `μDot = β₀ μ'(β₀)`, `lamDot_i = β₀ λ̇_i(β₀)`, and canonical scale `Canon.Ps`:
proves realness of `Canon.WS`/`Canon.WA`, the exact differentiated eigen-equation `centralenvv4:equation`,
eigenvalue derivative bounds `|β₀ λ̇_i| ≤ C_ld (a+1)^{k_ld} / Canon.Ps`, and ALL `centralenvv4:forcing`
`L²`, hot, cold, strip, and mixed-reaction bounds with ZERO hypotheses on `W` or `lamDot` and
existential binders strictly constants (`ℝ`/`ℕ`) and `ha₀`. -/
theorem centralenvv4_forcing_canon (hF : ColdFamily K K') {ν N₀ K_strip H : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀)
    (hK_strip : 0 ≤ K_strip) (hH0 : 0 < H) :
    ∃ (K_h C_ld C_B C_F C_hot C_cold C_str C_J : ℝ) (k_ld : ℕ),
      K_strip ≤ K_h ∧ 100 ≤ K_h ∧
      0 ≤ C_ld ∧ 0 ≤ C_B ∧ 0 ≤ C_F ∧ 0 ≤ C_hot ∧ 0 ≤ C_cold ∧ 0 ≤ C_str ∧ 0 ≤ C_J ∧
      ∃ β_min : ℝ, ∀ β₀ ≥ β_min,
        ∃ ha₀ : 0 < Canon.a K K' ν β₀,
          let a := Canon.a K K' ν β₀
          let Ps := Canon.Ps K K' ν β₀
          let Pr := Canon.prof K K' ν β₀
          let L := Canon.L K K' ν β₀ hν1 hν2.le ha₀
          let aDot := β₀ * deriv (Canon.a K K' ν) β₀
          let μDot := β₀ * deriv (Canon.mu K K' ν) β₀
          let lamDotS := β₀ * deriv (Canon.lamS K K' ν) β₀
          let lamDotA := β₀ * deriv (Canon.lamA K K' ν) β₀
          let wD := wDot K K' ν β₀
          let rD := rDot K K' ν β₀
          let φS := Canon.phiS K K' ν β₀ hν1 hν2.le ha₀
          let φA := Canon.phiA K K' ν β₀ hν1 hν2.le ha₀
          let WS := Canon.WS K K' ν β₀ hν1 hν2.le ha₀
          let WA := Canon.WA K K' ν N₀ β₀ hν1 hν2.le ha₀
          let uS := fun x => (ouRep ha₀ (φS : H2 a).1 x).re
          let uS' := fun x => (ouRepD ha₀ (φS : H2 a).1 x).re
          let vS := fun x => (ouRep ha₀ (φS : H2 a).2 x).re
          let vS' := fun x => (ouRepD ha₀ (φS : H2 a).2 x).re
          let FS_u := forcingFu aDot μDot lamDotS ν Pr.E wD rD uS uS' vS
          let FS_v := forcingFv aDot lamDotS ν Pr.E wD rD uS vS vS'
          let FS := forcingVec ha₀ Pr ν aDot μDot lamDotS wD rD φS
          let uA := fun x => (ouRep ha₀ (φA : H2 a).1 x).re
          let uA' := fun x => (ouRepD ha₀ (φA : H2 a).1 x).re
          let vA := fun x => (ouRep ha₀ (φA : H2 a).2 x).re
          let vA' := fun x => (ouRepD ha₀ (φA : H2 a).2 x).re
          let FA_u := forcingFu aDot μDot lamDotA ν Pr.E wD rD uA uA' vA
          let FA_v := forcingFv aDot lamDotA ν Pr.E wD rD uA vA vA'
          let FA := forcingVec ha₀ Pr ν aDot μDot lamDotA wD rD φA
          800 ≤ a ∧ 100 ≤ Ps ∧
          |aDot| ≤ 3 ∧ |μDot| ≤ 4 * Canon.mu K K' ν β₀ ∧
          |lamDotS| ≤ C_ld * (a + 1) ^ k_ld / Ps ∧
          |lamDotA| ≤ C_ld * (a + 1) ^ k_ld / Ps ∧
          star (WS : H2 a) = WS ∧ star (WA : H2 a) = WA ∧
          (Canon.lamS K K' ν β₀ : ℂ) • (WS : H2 a) - L WS = FS ∧
          (Canon.lamA K K' ν β₀ : ℂ) • (WA : H2 a) - L WA = FA ∧
          -- Forcing bounds for `φS`
          ContinuousOn FS_u (Ici 0) ∧ ContinuousOn FS_v (Ici 0) ∧
          ((FS.1 : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (FS_u x : ℂ)) ∧
          ((FS.2 : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (FS_v x : ℂ)) ∧
          ‖R10.toLpOU a (fun x => (forcingReactDensity ν Pr.E wD rD uS vS x : ℂ))‖ ≤ C_B * (a + 1) ^ 27 ∧
          ‖FS‖ ≤ C_F * (a + 1) ^ (max k_ld 27 + 2) * Ps ∧
          (∀ x ≥ xof Ps innerC0 (K_h * Real.log Ps),
            |FS_u x| ≤ C_hot * (a + 1) ^ (max k_ld 4 + 22) * Ps ^ (-H) * (1 + x) ^ (1 / 2 : ℝ) ∧
            |FS_v x| ≤ C_hot * (a + 1) ^ (max k_ld 4 + 22) * Ps ^ (-1 : ℝ) * (1 + x) ^ (1 / 2 : ℝ) ∧
            |Pr.E x * wD x * uS x| + |ν * rD x * vS x| ≤ C_J * (a + 1) ^ 22 * Ps ^ (-H) * (1 + x) ^ (1 / 2 : ℝ)) ∧
          (∀ x ∈ Icc 0 (xof Ps innerC0 (-(100 * Real.log Ps))),
            |FS_u x| + |FS_v x| ≤ C_cold * (a + 1) ^ (k_ld + 41) ∧ |Pr.E x * wD x| + |ν * rD x| ≤ 1) ∧
          (∀ η : ℝ, |η| ≤ K_strip * Real.log Ps →
            |FS_u (xof Ps innerC0 η)| + |FS_v (xof Ps innerC0 η)| ≤ C_str * (a + 1) ^ (k_ld + 41) * Ps ^ 2) ∧
          -- Forcing bounds for `φA`
          ContinuousOn FA_u (Ici 0) ∧ ContinuousOn FA_v (Ici 0) ∧
          ((FA.1 : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (FA_u x : ℂ)) ∧
          ((FA.2 : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (FA_v x : ℂ)) ∧
          ‖R10.toLpOU a (fun x => (forcingReactDensity ν Pr.E wD rD uA vA x : ℂ))‖ ≤ C_B * (a + 1) ^ 27 ∧
          ‖FA‖ ≤ C_F * (a + 1) ^ (max k_ld 27 + 2) * Ps ∧
          (∀ x ≥ xof Ps innerC0 (K_h * Real.log Ps),
            |FA_u x| ≤ C_hot * (a + 1) ^ (max k_ld 4 + 22) * Ps ^ (-H) * (1 + x) ^ (1 / 2 : ℝ) ∧
            |FA_v x| ≤ C_hot * (a + 1) ^ (max k_ld 4 + 22) * Ps ^ (-1 : ℝ) * (1 + x) ^ (1 / 2 : ℝ) ∧
            |Pr.E x * wD x * uA x| + |ν * rD x * vA x| ≤ C_J * (a + 1) ^ 22 * Ps ^ (-H) * (1 + x) ^ (1 / 2 : ℝ)) ∧
          (∀ x ∈ Icc 0 (xof Ps innerC0 (-(100 * Real.log Ps))),
            |FA_u x| + |FA_v x| ≤ C_cold * (a + 1) ^ (k_ld + 41) ∧ |Pr.E x * wD x| + |ν * rD x| ≤ 1) ∧
          (∀ η : ℝ, |η| ≤ K_strip * Real.log Ps →
            |FA_u (xof Ps innerC0 η)| + |FA_v (xof Ps innerC0 η)| ≤ C_str * (a + 1) ^ (k_ld + 41) * Ps ^ 2) := by
  let H' : ℝ := max H 6
  have hH'6 : 6 ≤ H' := le_max_right H 6
  have hHH' : H ≤ H' := le_max_left H 6
  obtain ⟨K_s, _, C_ld, _, C_B, C_F, C_hot, C_cold, C_str, C_h, _, _, _, _, _, _,
      k_ld, _, _, _, hKs_2str, hKs100, _, _, _, _,
      hCld0, _, hCB0, hCF0, hChot0, hCcold0, hCstr0, hCh0, _, _, _, _, _, _, β_min, hbun⟩ :=
    canon_centralenv_bundle hF hν1 hν2 hN₀ (K_strip := 2 * K_strip + 2) (by linarith only [hK_strip]) hH'6
  have hKs_strip : K_strip ≤ K_s := (by linarith only [hK_strip] : K_strip ≤ 2 * K_strip + 2).trans hKs_2str
  refine ⟨K_s, 2 * C_ld, C_B, 2 * C_F, C_hot, C_cold, 4 * C_str, 7 * 10 ^ 7 * (C_h + 1), k_ld,
    hKs_strip, hKs100, by positivity, hCB0, by positivity, hChot0, hCcold0, by positivity, by positivity,
    β_min, fun β₀ hβ₀ => ?_⟩
  obtain ⟨ha₀, Ps_dir, E⟩ := hbun β₀ hβ₀
  have hPs0 : 0 < Canon.Ps K K' ν β₀ := by linarith only [E.hPs100]
  have hPsf0 : 0 < Ps_dir := lt_of_lt_of_le hPs0 E.hPs_le_dir
  have hhot_le : xof Ps_dir innerC0 (K_s * Real.log Ps_dir) ≤
      xof (Canon.Ps K K' ν β₀) innerC0 (K_s * Real.log (Canon.Ps K K' ν β₀)) :=
    xof_hot_le_of_le E.hPs100 E.hPs_le_dir (by linarith only [hKs100])
  have hcold_le : xof (Canon.Ps K K' ν β₀) innerC0 (-(100 * Real.log (Canon.Ps K K' ν β₀))) ≤
      xof Ps_dir innerC0 (-(100 * Real.log Ps_dir)) :=
    xof_cold_le_of_le E.hPs100 E.hPs_le_dir
  have hPH_le : Ps_dir ^ (-(max (H' + 5) 9 + 3)) ≤ Canon.Ps K K' ν β₀ ^ (-H) := by
    calc Ps_dir ^ (-(max (H' + 5) 9 + 3))
        ≤ Ps_dir ^ (-H) := Real.rpow_le_rpow_of_exponent_le (by linarith only [E.hPs100, E.hPs_le_dir]) (by
            have : H' + 5 ≤ max (H' + 5) 9 := le_max_left _ _; linarith only [this, hHH'])
      _ ≤ Canon.Ps K K' ν β₀ ^ (-H) := Real.rpow_le_rpow_of_nonpos hPs0 E.hPs_le_dir (by linarith only [hH0])
  have hP1_le : Ps_dir ^ (-1 : ℝ) ≤ Canon.Ps K K' ν β₀ ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hPs0 E.hPs_le_dir (by norm_num)
  have htr_norm : ∀ {x : ℝ}, x ≤ C_F * (Canon.a K K' ν β₀ + 1) ^ (max k_ld 27 + 2) * Ps_dir →
      x ≤ 2 * C_F * (Canon.a K K' ν β₀ + 1) ^ (max k_ld 27 + 2) * Canon.Ps K K' ν β₀ := fun hx =>
    hx.trans (by
      have h1 := mul_le_mul_of_nonneg_left E.hdir_le_2Ps (show 0 ≤ C_F * (Canon.a K K' ν β₀ + 1) ^ (max k_ld 27 + 2) by positivity)
      linarith only [h1, show 2 * C_F * (Canon.a K K' ν β₀ + 1) ^ (max k_ld 27 + 2) * Canon.Ps K K' ν β₀ =
        C_F * (Canon.a K K' ν β₀ + 1) ^ (max k_ld 27 + 2) * (2 * Canon.Ps K K' ν β₀) by ring])
  have htr_str : ∀ {x : ℝ}, x ≤ C_str * (Canon.a K K' ν β₀ + 1) ^ (k_ld + 41) * Ps_dir ^ 2 →
      x ≤ 4 * C_str * (Canon.a K K' ν β₀ + 1) ^ (k_ld + 41) * Canon.Ps K K' ν β₀ ^ 2 := fun hx =>
    hx.trans (by
      have hsq : Ps_dir ^ 2 ≤ (2 * Canon.Ps K K' ν β₀) ^ 2 :=
        pow_le_pow_left₀ hPsf0.le E.hdir_le_2Ps 2
      have h1 := mul_le_mul_of_nonneg_left hsq (show 0 ≤ C_str * (Canon.a K K' ν β₀ + 1) ^ (k_ld + 41) by positivity)
      linarith only [h1, show 4 * C_str * (Canon.a K K' ν β₀ + 1) ^ (k_ld + 41) * Canon.Ps K K' ν β₀ ^ 2 =
        C_str * (Canon.a K K' ν β₀ + 1) ^ (k_ld + 41) * (2 * Canon.Ps K K' ν β₀) ^ 2 by ring])
  -- NOTE: For the strip bound `|η| ≤ K_strip log Ps`, transfer via `xof_strip_to_larger`!
  -- To guarantee `2 * K_strip + 2 ≤ K_s`, call `canon_centralenv_bundle` with `K_strip := 2 * K_strip + 2`!
  -- Wait: we passed `K_strip` above; let's check below — instead we pass `2 * K_strip + 2` to `canon_centralenv_bundle`!
  refine ⟨ha₀, E.ha800, E.hPs100, E.haDot, E.hμDot, E.hlamS_dot_can, E.hlamA_dot_can,
    E.hWS_star, E.hWA_star, E.hWS_eq, E.hWA_eq,
    E.hFS.1, E.hFS.2.1, E.hFS.2.2.1, E.hFS.2.2.2.1, E.hFS.2.2.2.2.1,
    htr_norm E.hFS.2.2.2.2.2.1,
    fun x hx => ?_,
    fun x hx => E.hFS.2.2.2.2.2.2.2.1 x ⟨hx.1, hx.2.trans hcold_le⟩,
    fun η hη => ?_,
    E.hFA.1, E.hFA.2.1, E.hFA.2.2.1, E.hFA.2.2.2.1, E.hFA.2.2.2.2.1,
    htr_norm E.hFA.2.2.2.2.2.1,
    fun x hx => ?_,
    fun x hx => E.hFA.2.2.2.2.2.2.2.1 x ⟨hx.1, hx.2.trans hcold_le⟩,
    fun η hη => ?_⟩
  · have h := E.hFS.2.2.2.2.2.2.1 x (hhot_le.trans hx)
    have hx0 : 0 ≤ x := by linarith only [E.hP_s1, hhot_le, hx]
    refine ⟨h.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPH_le (by positivity)) (Real.rpow_nonneg (by linarith only [hx0]) _)),
      h.2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP1_le (by positivity)) (Real.rpow_nonneg (by linarith only [hx0]) _)),
      h.2.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPH_le (by positivity)) (Real.rpow_nonneg (by linarith only [hx0]) _))⟩
  · obtain ⟨η', hη', hx_eq⟩ := xof_strip_to_larger E.hPs100 E.hPs_le_dir E.hdir_le_2Ps hK_strip hη
    rw [hx_eq]
    exact htr_str (E.hFS.2.2.2.2.2.2.2.2.1 η' (hη'.trans (mul_le_mul_of_nonneg_right hKs_2str (Real.log_nonneg (by linarith only [E.hPs100, E.hPs_le_dir])))))
  · have h := E.hFA.2.2.2.2.2.2.1 x (hhot_le.trans hx)
    have hx0 : 0 ≤ x := by linarith only [E.hP_s1, hhot_le, hx]
    refine ⟨h.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPH_le (by positivity)) (Real.rpow_nonneg (by linarith only [hx0]) _)),
      h.2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP1_le (by positivity)) (Real.rpow_nonneg (by linarith only [hx0]) _)),
      h.2.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPH_le (by positivity)) (Real.rpow_nonneg (by linarith only [hx0]) _))⟩
  · obtain ⟨η', hη', hx_eq⟩ := xof_strip_to_larger E.hPs100 E.hPs_le_dir E.hdir_le_2Ps hK_strip hη
    rw [hx_eq]
    exact htr_str (E.hFA.2.2.2.2.2.2.2.2.1 η' (hη'.trans (mul_le_mul_of_nonneg_right hKs_2str (Real.log_nonneg (by linarith only [E.hPs100, E.hPs_le_dir])))))

set_option maxHeartbeats 1200000 in
/-- **Item 8b — Theorem `centralenvv4:hot` (Canonical Rule-5 statement, `paper.txt` lines 17845–17970)**:
for the literal named differentiated columns `Canon.WS` and `Canon.WA` and canonical scale `Canon.Ps`,
proves all five hot-region pointwise and derivative decay estimates `(centralenvv4:hotfuel)` and
`(centralenvv4:hottemp)` for all `x ≥ xof (Canon.Ps) innerC0 (K_H * log (Canon.Ps))` with ZERO
hypotheses on `W` or `lamDot` and existential binders strictly constants (`ℝ`/`ℕ`) and `ha₀`. -/
theorem centralenvv4_hot_canon (hF : ColdFamily K K') {ν N₀ K_strip H : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀)
    (hK_strip : 0 ≤ K_strip) (hH0 : 0 < H) :
    ∃ (K_H C_H : ℝ) (k_H : ℕ),
      K_strip ≤ K_H ∧ 100 ≤ K_H ∧ 0 ≤ C_H ∧
      ∃ β_min : ℝ, ∀ β₀ ≥ β_min,
        ∃ ha₀ : 0 < Canon.a K K' ν β₀,
          let a := Canon.a K K' ν β₀
          let Ps := Canon.Ps K K' ν β₀
          let x_h := xof Ps innerC0 (K_H * Real.log Ps)
          let WS := Canon.WS K K' ν β₀ hν1 hν2.le ha₀
          let WA := Canon.WA K K' ν N₀ β₀ hν1 hν2.le ha₀
          800 ≤ a ∧ 100 ≤ Ps ∧ 1 ≤ x_h ∧ x_h ≤ 3 / 2 ∧
          star (WS : H2 a) = WS ∧ star (WA : H2 a) = WA ∧
          (∀ x ≥ x_h,
            |(ouRep ha₀ (WS : H2 a).1 x).re| + |x * (ouRepD ha₀ (WS : H2 a).1 x).re| ≤
              C_H * (a + 1) ^ k_H * Ps ^ (-H) * (1 + x) ^ (5 / 4 : ℝ) ∧
            |(ouRepD ha₀ (WS : H2 a).1 x).re| ≤ C_H * (a + 1) ^ k_H * Ps ^ (-H) * (1 + x) ^ (1 / 4 : ℝ) ∧
            |(ouRep ha₀ (WS : H2 a).2 x).re| ≤ C_H * (a + 1) ^ k_H * (1 + x) ∧
            |x * (ouRepD ha₀ (WS : H2 a).2 x).re| ≤ C_H * (a + 1) ^ k_H * Ps ^ (-1 : ℝ) * (1 + x) ∧
            |(ouRepD ha₀ (WS : H2 a).2 x).re| ≤ C_H * (a + 1) ^ k_H * Ps ^ (-1 : ℝ)) ∧
          (∀ x ≥ x_h,
            |(ouRep ha₀ (WA : H2 a).1 x).re| + |x * (ouRepD ha₀ (WA : H2 a).1 x).re| ≤
              C_H * (a + 1) ^ k_H * Ps ^ (-H) * (1 + x) ^ (5 / 4 : ℝ) ∧
            |(ouRepD ha₀ (WA : H2 a).1 x).re| ≤ C_H * (a + 1) ^ k_H * Ps ^ (-H) * (1 + x) ^ (1 / 4 : ℝ) ∧
            |(ouRep ha₀ (WA : H2 a).2 x).re| ≤ C_H * (a + 1) ^ k_H * (1 + x) ∧
            |x * (ouRepD ha₀ (WA : H2 a).2 x).re| ≤ C_H * (a + 1) ^ k_H * Ps ^ (-1 : ℝ) * (1 + x) ∧
            |(ouRepD ha₀ (WA : H2 a).2 x).re| ≤ C_H * (a + 1) ^ k_H * Ps ^ (-1 : ℝ)) := by
  let H' : ℝ := max H 6
  have hH'6 : 6 ≤ H' := le_max_right H 6
  have hHH' : H ≤ H' := le_max_left H 6
  obtain ⟨_, K_H, _, _, _, _, _, _, _, _, C_H, _, _, _, _, _,
      _, _, k_H, _, _, _, hKH_strip, hKH100, _, _,
      _, _, _, _, _, _, _, _, hCH0, _, _, _, _, _, β_min, hbun⟩ :=
    canon_centralenv_bundle hF hν1 hν2 hN₀ hK_strip hH'6
  refine ⟨K_H, C_H, k_H, hKH_strip, hKH100, hCH0, β_min, fun β₀ hβ₀ => ?_⟩
  obtain ⟨ha₀, Ps_dir, E⟩ := hbun β₀ hβ₀
  have hPs0 : 0 < Canon.Ps K K' ν β₀ := by linarith only [E.hPs100]
  have hhot_le : xof Ps_dir innerC0 (K_H * Real.log Ps_dir) ≤
      xof (Canon.Ps K K' ν β₀) innerC0 (K_H * Real.log (Canon.Ps K K' ν β₀)) :=
    xof_hot_le_of_le E.hPs100 E.hPs_le_dir (by linarith only [hKH100])
  have hPH : Ps_dir ^ (-H') ≤ Canon.Ps K K' ν β₀ ^ (-H) :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith only [E.hPs100, E.hPs_le_dir]) (by linarith only [hHH'])).trans
      (Real.rpow_le_rpow_of_nonpos hPs0 E.hPs_le_dir (by linarith only [hH0]))
  have hP1 : Ps_dir ^ (-1 : ℝ) ≤ Canon.Ps K K' ν β₀ ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hPs0 E.hPs_le_dir (by norm_num)
  refine ⟨ha₀, E.ha800, E.hPs100, E.hP_xh1_can, E.hP_xh32_can, E.hWS_star, E.hWA_star,
    fun x hx => ?_, fun x hx => ?_⟩
  · have h := E.hSpS.2.2.2 x (hhot_le.trans hx)
    have hx0 : 0 ≤ x := by linarith only [E.hP_xh1_can, hx]
    refine ⟨h.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPH (by positivity)) (Real.rpow_nonneg (by linarith only [hx0]) _)),
      h.2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPH (by positivity)) (Real.rpow_nonneg (by linarith only [hx0]) _)),
      h.2.2.1,
      h.2.2.2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP1 (by positivity)) (by linarith only [hx0])),
      h.2.2.2.2.trans (mul_le_mul_of_nonneg_left hP1 (by positivity))⟩
  · have h := E.hSpA.2.2.2 x (hhot_le.trans hx)
    have hx0 : 0 ≤ x := by linarith only [E.hP_xh1_can, hx]
    refine ⟨h.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPH (by positivity)) (Real.rpow_nonneg (by linarith only [hx0]) _)),
      h.2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPH (by positivity)) (Real.rpow_nonneg (by linarith only [hx0]) _)),
      h.2.2.1,
      h.2.2.2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP1 (by positivity)) (by linarith only [hx0])),
      h.2.2.2.2.trans (mul_le_mul_of_nonneg_left hP1 (by positivity))⟩

set_option maxHeartbeats 1200000 in
/-- **Item 8c — Proposition `centralenvv4:spatial` (Canonical Rule-5 statement, `paper.txt` lines 17972–18116)**:
for the literal named differentiated columns `Canon.WS` and `Canon.WA` and canonical scale `Canon.Ps`,
proves form-norm, `dilOp`, `SE.op`, weighted `x W`, and compact `[0, 3]` derivative bounds with ZERO
hypotheses on `W` or `lamDot` and existential binders strictly constants (`ℝ`/`ℕ`) and `ha₀`. -/
theorem centralenvv4_spatial_canon (hF : ColdFamily K K') {ν N₀ K_strip : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀) (hK_strip : 0 ≤ K_strip) :
    ∃ (K_H C_sp : ℝ) (k_sp : ℕ),
      K_strip ≤ K_H ∧ 100 ≤ K_H ∧ 0 ≤ C_sp ∧
      ∃ β_min : ℝ, ∀ β₀ ≥ β_min,
        ∃ ha₀ : 0 < Canon.a K K' ν β₀,
          let a := Canon.a K K' ν β₀
          let Ps := Canon.Ps K K' ν β₀
          let Pr := Canon.prof K K' ν β₀
          let x_h := xof Ps innerC0 (K_H * Real.log Ps)
          let WS := Canon.WS K K' ν β₀ hν1 hν2.le ha₀
          let WS1 : ouDomain ha₀ := ⟨(WS : H2 a).1, (Submodule.mem_prod.mp WS.2).1⟩
          let WS2 : ouDomain ha₀ := ⟨(WS : H2 a).2, (Submodule.mem_prod.mp WS.2).2⟩
          let WA := Canon.WA K K' ν N₀ β₀ hν1 hν2.le ha₀
          let WA1 : ouDomain ha₀ := ⟨(WA : H2 a).1, (Submodule.mem_prod.mp WA.2).1⟩
          let WA2 : ouDomain ha₀ := ⟨(WA : H2 a).2, (Submodule.mem_prod.mp WA.2).2⟩
          800 ≤ a ∧ 100 ≤ Ps ∧ 1 ≤ x_h ∧ x_h ≤ 3 / 2 ∧
          -- Weak column `Canon.WS`
          √(formNormSq ha₀ WS1.1) + √(formNormSq ha₀ WS2.1) +
            ‖dilOp ha₀ WS1‖ + ‖dilOp ha₀ WS2‖ + ‖Pr.SE.op WS1.1‖ ≤ C_sp * (a + 1) ^ k_sp ∧
          a * √(∫ x : ℝ, ‖(x : ℂ) * ouRep ha₀ WS1.1 x‖ ^ 2 ∂(ouMeasure a)) +
            a * √(∫ x : ℝ, ‖(x : ℂ) * ouRep ha₀ WS2.1 x‖ ^ 2 ∂(ouMeasure a)) ≤ C_sp * (a + 1) ^ k_sp ∧
          (∀ x ∈ Icc (0 : ℝ) 3,
            |(ouRepD ha₀ WS1.1 x).re| + |(ouRepD ha₀ WS2.1 x).re| ≤ C_sp * (a + 1) ^ k_sp * Ps ∧
            |x * (ouRepD ha₀ WS1.1 x).re| + |x * (ouRepD ha₀ WS2.1 x).re| ≤ C_sp * (a + 1) ^ k_sp * Ps) ∧
          -- Amplitude column `Canon.WA`
          √(formNormSq ha₀ WA1.1) + √(formNormSq ha₀ WA2.1) +
            ‖dilOp ha₀ WA1‖ + ‖dilOp ha₀ WA2‖ + ‖Pr.SE.op WA1.1‖ ≤ C_sp * (a + 1) ^ k_sp ∧
          a * √(∫ x : ℝ, ‖(x : ℂ) * ouRep ha₀ WA1.1 x‖ ^ 2 ∂(ouMeasure a)) +
            a * √(∫ x : ℝ, ‖(x : ℂ) * ouRep ha₀ WA2.1 x‖ ^ 2 ∂(ouMeasure a)) ≤ C_sp * (a + 1) ^ k_sp ∧
          (∀ x ∈ Icc (0 : ℝ) 3,
            |(ouRepD ha₀ WA1.1 x).re| + |(ouRepD ha₀ WA2.1 x).re| ≤ C_sp * (a + 1) ^ k_sp * Ps ∧
            |x * (ouRepD ha₀ WA1.1 x).re| + |x * (ouRepD ha₀ WA2.1 x).re| ≤ C_sp * (a + 1) ^ k_sp * Ps) := by
  obtain ⟨_, K_H, _, _, _, _, _, _, _, _, _, C_sp, _, _, _, _,
      _, _, _, k_sp, _, _, hKH_strip, hKH100, _, _,
      _, _, _, _, _, _, _, _, _, hCsp0, _, _, _, _, β_min, hbun⟩ :=
    canon_centralenv_bundle hF hν1 hν2 hN₀ hK_strip (H := 6) le_rfl
  refine ⟨K_H, 2 * C_sp, k_sp, hKH_strip, hKH100, by positivity, β_min, fun β₀ hβ₀ => ?_⟩
  obtain ⟨ha₀, Ps_dir, E⟩ := hbun β₀ hβ₀
  have h1_le_2 : C_sp * (Canon.a K K' ν β₀ + 1) ^ k_sp ≤ 2 * C_sp * (Canon.a K K' ν β₀ + 1) ^ k_sp := by
    have : 0 ≤ C_sp * (Canon.a K K' ν β₀ + 1) ^ k_sp := by positivity
    linarith only [this]
  have hP_le : C_sp * (Canon.a K K' ν β₀ + 1) ^ k_sp * Ps_dir ≤
      2 * C_sp * (Canon.a K K' ν β₀ + 1) ^ k_sp * Canon.Ps K K' ν β₀ := by
    have h := mul_le_mul_of_nonneg_left E.hdir_le_2Ps (show 0 ≤ C_sp * (Canon.a K K' ν β₀ + 1) ^ k_sp by positivity)
    linarith only [h, show 2 * C_sp * (Canon.a K K' ν β₀ + 1) ^ k_sp * Canon.Ps K K' ν β₀ =
      C_sp * (Canon.a K K' ν β₀ + 1) ^ k_sp * (2 * Canon.Ps K K' ν β₀) by ring]
  refine ⟨ha₀, E.ha800, E.hPs100, E.hP_xh1_can, E.hP_xh32_can,
    E.hSpS.1.trans h1_le_2, E.hSpS.2.1.trans h1_le_2,
    fun x hx => ⟨(E.hSpS.2.2.1 x hx).1.trans hP_le, (E.hSpS.2.2.1 x hx).2.trans hP_le⟩,
    E.hSpA.1.trans h1_le_2, E.hSpA.2.1.trans h1_le_2,
    fun x hx => ⟨(E.hSpA.2.2.1 x hx).1.trans hP_le, (E.hSpA.2.2.1 x hx).2.trans hP_le⟩⟩

set_option maxHeartbeats 2800000 in
/-- **Item 8d — Corollary `centralenvv4:prepared` (Canonical Rule-5 statement, `paper.txt` lines 18118–18172)**:
for the literal named columns `Canon.WS`, `Canon.WA`, their named complementary projections
`Canon.MS = Q₀(Canon.WS)`, `Canon.MA = Q₀(Canon.WA)`, canonical scale `Canon.Ps`, and ANY continuous
compactly supported pin weight `ω` (NO `C¹` assumption needed on `ω`!):
proves orthogonality, realness, `preparedNorm` and `R10.PreparedLow` bounds for `dilPair (WS/WA/MS/MA)`,
`L²`, strip, `Canon.pin`, and hot decay bounds for `Canon.MS` and `Canon.MA` with ZERO hypotheses on
`W` or `lamDot` and existential binders strictly constants (`ℝ`/`ℕ`) and `ha₀`. -/
theorem centralenvv4_prepared_canon (hF : ColdFamily K K') {ν N₀ K_strip H J : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀)
    (hK_strip : 0 ≤ K_strip) (hH6 : 6 ≤ H) (hJ3 : 3 ≤ J)
    {ω : ℝ → ℝ} (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ (K_g C_pr : ℝ) (k_pr : ℕ),
      K_strip ≤ K_g ∧ 100 ≤ K_g ∧ 0 ≤ C_pr ∧
      ∃ β_min : ℝ, ∀ β₀ ≥ β_min,
        ∃ ha₀ : 0 < Canon.a K K' ν β₀,
          let a := Canon.a K K' ν β₀
          let Ps := Canon.Ps K K' ν β₀
          let P_b := Canon.Pb K K' ν β₀
          let x_g := xof Ps innerC0 (K_g * Real.log Ps)
          let WS := Canon.WS K K' ν β₀ hν1 hν2.le ha₀
          let WA := Canon.WA K K' ν N₀ β₀ hν1 hν2.le ha₀
          let MS := Canon.MS K K' ν β₀ hν1 hν2.le ha₀
          let MA := Canon.MA K K' ν N₀ β₀ hν1 hν2.le ha₀
          let ψS := Canon.psiS K K' ν β₀ hν1 hν2.le ha₀
          let ψA := Canon.psiA K K' ν β₀ hν1 hν2.le ha₀
          800 ≤ a ∧ 100 ≤ Ps ∧ 1 ≤ x_g ∧ x_g ≤ 3 / 2 ∧
          -- Weak derivative `Canon.WS` and complementary derivative `Canon.MS = Q₀(Canon.WS)`
          ψS (MS : H2 a) = 0 ∧ ψA (MS : H2 a) = 0 ∧ star (MS : H2 a) = MS ∧
          preparedNorm Ps H J K_g (dilPair ha₀ WS)
              (fun x => (x : ℂ) * ouRepD ha₀ (WS : H2 a).1 x) (fun x => (x : ℂ) * ouRepD ha₀ (WS : H2 a).2 x) +
            preparedNorm Ps H J K_g (dilPair ha₀ MS)
              (fun x => (x : ℂ) * ouRepD ha₀ (MS : H2 a).1 x) (fun x => (x : ℂ) * ouRepD ha₀ (MS : H2 a).2 x) ≤
            C_pr * (a + 1) ^ k_pr * Ps ∧
          R10.PreparedLow Ps H J K_g (C_pr * (a + 1) ^ k_pr * Ps) (dilPair ha₀ WS) ∧
          R10.PreparedLow Ps H J K_g (C_pr * (a + 1) ^ k_pr * Ps) (dilPair ha₀ MS) ∧
          ‖(MS : H2 a)‖ ≤ C_pr * (a + 1) ^ k_pr ∧
          (∀ η : ℝ, |η| ≤ K_strip * Real.log Ps →
            ‖ouRep ha₀ (MS : H2 a).1 (xof Ps innerC0 η)‖ + ‖ouRep ha₀ (MS : H2 a).2 (xof Ps innerC0 η)‖ ≤
              C_pr * (a + 1) ^ k_pr) ∧
          R10.stripSup ha₀ Ps K_strip (MS : H2 a) ≤ C_pr * (a + 1) ^ k_pr ∧
          ‖Canon.pin K K' ω ν β₀ (MS : H2 a)‖ ≤ C_pr * (a + 1) ^ k_pr / P_b ∧
          ‖Canon.pin K K' ω ν β₀ (MS : H2 a)‖ ≤ C_pr * (a + 1) ^ k_pr / Ps ∧
          (∀ x ≥ x_g,
            ‖ouRep ha₀ (MS : H2 a).1 x‖ + ‖(x : ℂ) * ouRepD ha₀ (MS : H2 a).1 x‖ ≤
              C_pr * (a + 1) ^ k_pr * Ps ^ (-H) * (1 + x) ^ (5 / 4 : ℝ) ∧
            ‖ouRep ha₀ (MS : H2 a).2 x‖ ≤ C_pr * (a + 1) ^ k_pr * (1 + x) ∧
            ‖(x : ℂ) * ouRepD ha₀ (MS : H2 a).2 x‖ ≤ C_pr * (a + 1) ^ k_pr * Ps ^ (-1 : ℝ) * (1 + x)) ∧
          -- Amplitude derivative `Canon.WA` and complementary derivative `Canon.MA = Q₀(Canon.WA)`
          ψS (MA : H2 a) = 0 ∧ ψA (MA : H2 a) = 0 ∧ star (MA : H2 a) = MA ∧
          preparedNorm Ps H J K_g (dilPair ha₀ WA)
              (fun x => (x : ℂ) * ouRepD ha₀ (WA : H2 a).1 x) (fun x => (x : ℂ) * ouRepD ha₀ (WA : H2 a).2 x) +
            preparedNorm Ps H J K_g (dilPair ha₀ MA)
              (fun x => (x : ℂ) * ouRepD ha₀ (MA : H2 a).1 x) (fun x => (x : ℂ) * ouRepD ha₀ (MA : H2 a).2 x) ≤
            C_pr * (a + 1) ^ k_pr * Ps ∧
          R10.PreparedLow Ps H J K_g (C_pr * (a + 1) ^ k_pr * Ps) (dilPair ha₀ WA) ∧
          R10.PreparedLow Ps H J K_g (C_pr * (a + 1) ^ k_pr * Ps) (dilPair ha₀ MA) ∧
          ‖(MA : H2 a)‖ ≤ C_pr * (a + 1) ^ k_pr ∧
          (∀ η : ℝ, |η| ≤ K_strip * Real.log Ps →
            ‖ouRep ha₀ (MA : H2 a).1 (xof Ps innerC0 η)‖ + ‖ouRep ha₀ (MA : H2 a).2 (xof Ps innerC0 η)‖ ≤
              C_pr * (a + 1) ^ k_pr) ∧
          R10.stripSup ha₀ Ps K_strip (MA : H2 a) ≤ C_pr * (a + 1) ^ k_pr ∧
          ‖Canon.pin K K' ω ν β₀ (MA : H2 a)‖ ≤ C_pr * (a + 1) ^ k_pr / P_b ∧
          ‖Canon.pin K K' ω ν β₀ (MA : H2 a)‖ ≤ C_pr * (a + 1) ^ k_pr / Ps ∧
          (∀ x ≥ x_g,
            ‖ouRep ha₀ (MA : H2 a).1 x‖ + ‖(x : ℂ) * ouRepD ha₀ (MA : H2 a).1 x‖ ≤
              C_pr * (a + 1) ^ k_pr * Ps ^ (-H) * (1 + x) ^ (5 / 4 : ℝ) ∧
            ‖ouRep ha₀ (MA : H2 a).2 x‖ ≤ C_pr * (a + 1) ^ k_pr * (1 + x) ∧
            ‖(x : ℂ) * ouRepD ha₀ (MA : H2 a).2 x‖ ≤ C_pr * (a + 1) ^ k_pr * Ps ^ (-1 : ℝ) * (1 + x)) := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  let K_in : ℝ := 2 * K_strip + 2
  have hKin0 : 0 ≤ K_in := by linarith only [hK_strip]
  obtain ⟨K_s, K_g, _, C_W, _, _, _, _, _, C_h, C_H, C_sp, N_mode, N_D, KN, Cq,
      _, k_W, k_H, k_sp, hKs_in, hKs100, hKg_in, hKg100, hKg_s, hKg_50,
      _, hCW0, _, _, _, _, _, hCh0, hCH0, hCsp0, hNmode0, hND0, hKN0, _, β_bun, hbun⟩ :=
    canon_centralenv_bundle hF hν1 hν2 hN₀ hKin0 hH6
  obtain ⟨_, _, hhc_all⟩ := highv4_coefficients_family hF hω hωs hd₀ (M := 1) one_pos
  obtain ⟨β_hc, hhc⟩ := hhc_all (1 / 2) (by norm_num)
  have hKg_strip : K_strip ≤ K_g := (by linarith only [hK_strip] : K_strip ≤ K_in).trans hKg_in
  -- Opaque combined constants for `comp_mode_transfer_at`
  let K_ω : ℝ := |∫ η, ω η * deriv innerTheta η|⁻¹ * ∫ η, |ω η|
  have hKω0 : 0 ≤ K_ω := mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (integral_nonneg fun _ => abs_nonneg _)
  let C_lam : ℝ := max (2 / (1 - ν)) (12 * N₀)
  have hClam0 : 0 ≤ C_lam := le_trans (by positivity) (le_max_left _ _)
  let M_φ : ℝ := KN + 1
  let M_dil : ℝ := 2 * N_D + 2 * C_h + 1
  obtain ⟨C_φv, hCφv_def⟩ : ∃ x : ℝ, x = M_φ + N_mode + 3 * C_h + 1 := ⟨_, rfl⟩
  obtain ⟨C_φc, hCφc_def⟩ : ∃ x : ℝ, x = 6000 * (2 * C_φv + 500 * (K_g + 100) * C_φv + 1) := ⟨_, rfl⟩
  obtain ⟨C_φh, hCφh_def⟩ : ∃ x : ℝ, x = 2 * C_h * (C_lam + 1) := ⟨_, rfl⟩
  obtain ⟨C_b1, hCb1_def⟩ : ∃ x : ℝ, x = max (C_W + 2 * C_W * C_W * C_φv)
      (max (C_sp + 2 * C_W * C_W * M_dil)
        (max (C_sp + 2 * C_W * C_W * C_φc) (C_H + 2 * C_W * C_W * C_φh))) := ⟨_, rfl⟩
  obtain ⟨C_pr, hCpr_def⟩ : ∃ x : ℝ, x = max 12 (9 * K_ω + 1) * C_b1 + 1 := ⟨_, rfl⟩
  obtain ⟨k_pr, hkpr_def⟩ : ∃ k : ℕ, k = max (max k_W (max k_sp k_H)) (2 * k_W + 26) := ⟨_, rfl⟩
  have hCφv0 : 0 ≤ C_φv := by rw [hCφv_def]; dsimp only [M_φ]; positivity
  have hCφc0 : 0 ≤ C_φc := by rw [hCφc_def]; positivity
  have hCφh0 : 0 ≤ C_φh := by rw [hCφh_def]; positivity
  have hCb10 : 0 ≤ C_b1 := by rw [hCb1_def]; exact le_trans (by positivity) (le_max_left _ _)
  have hCpr0 : 0 ≤ C_pr := by rw [hCpr_def]; positivity
  refine ⟨K_g, C_pr, k_pr, hKg_strip, hKg100, hCpr0, max β_bun β_hc, fun β₀ hβ₀ => ?_⟩
  obtain ⟨ha₀, Ps_f, E⟩ := hbun β₀ ((le_max_left _ _).trans hβ₀)
  obtain ⟨_, _, hpin_pos_hc, _, hpin_den_hc, _⟩ := hhc β₀ ((le_max_right _ _).trans hβ₀) ν hνI
  let a₀ := Canon.a K K' ν β₀
  let Ps := Canon.Ps K K' ν β₀
  let P_b := Canon.Pb K K' ν β₀
  let H₀ := H2 a₀
  let φS := Canon.phiS K K' ν β₀ hν1 hν2.le ha₀
  let φA := Canon.phiA K K' ν β₀ hν1 hν2.le ha₀
  let ψS := Canon.psiS K K' ν β₀ hν1 hν2.le ha₀
  let ψA := Canon.psiA K K' ν β₀ hν1 hν2.le ha₀
  let WS := Canon.WS K K' ν β₀ hν1 hν2.le ha₀
  let WA := Canon.WA K K' ν N₀ β₀ hν1 hν2.le ha₀
  let MS := Canon.MS K K' ν β₀ hν1 hν2.le ha₀
  let MA := Canon.MA K K' ν N₀ β₀ hν1 hν2.le ha₀
  have ha1 : 1 ≤ a₀ + 1 := by linarith only [E.ha800]
  have hPs0 : 0 < Ps := by linarith only [E.hPs100]
  have hPsf100 : 100 ≤ Ps_f := E.hPs100.trans E.hPs_le_dir
  have hPsf0 : 0 < Ps_f := by linarith only [hPsf100]
  have hKs_le_Kg : K_s ≤ K_g := by
    have : (9 : ℝ) ≤ max (H + 5) 9 := le_max_right _ _; linarith only [hKg_s, this]
  -- Eigenmode compact-dilation and hot-envelope inputs for `comp_mode_transfer_at`
  have hfh_hot := CentralSp.directHyp_f_hot_le ha₀ E.ha800 hν1 hν2 E.hDir hPsf100 E.hμ0 E.hμ1
    hKg100 hKg_50 E.hP_xh1 E.hP_xh32
  have hS_comp_raw := CentralSp.eigenmode_compact_dil_at (Canon.prof K K' ν β₀) ha₀ E.ha800 hν1 hν2
    E.hDir E.hPr_canon.2.1 E.hPEc E.hPFc E.hE_pos hPsf100 hKs100 hKs_le_Kg hH6 E.hμ0 E.hμ1
    E.hlamS_le1 (show 0 ≤ KN + 1 by linarith only [hKN0]) hNmode0 hCh0
    E.hP_drift E.hP_aT E.hP_xc_half E.hP_xc_1 E.hP_xh1 E.hP_xh32 E.hP_gap E.hlogPs_le
    E.hCq_strip E.hCq_cold hfh_hot φS E.hφS_eig E.hφS_star E.hφS_n E.hφS_m E.hφS_h4
  have hA_comp_raw := CentralSp.eigenmode_compact_dil_at (Canon.prof K K' ν β₀) ha₀ E.ha800 hν1 hν2
    E.hDir E.hPr_canon.2.1 E.hPEc E.hPFc E.hE_pos hPsf100 hKs100 hKs_le_Kg hH6 E.hμ0 E.hμ1
    E.hlamA_le1 (show 0 ≤ KN + 1 by linarith only [hKN0]) hNmode0 hCh0
    E.hP_drift E.hP_aT E.hP_xc_half E.hP_xc_1 E.hP_xh1 E.hP_xh32 E.hP_gap E.hlogPs_le
    E.hCq_strip E.hCq_cold hfh_hot φA E.hφA_eig E.hφA_star E.hφA_n E.hφA_m E.hφA_h4
  have hcomp_pack : 6000 * (a₀ + 1) ^ 2 *
      ((M_φ + N_mode + 3 * C_h + 1) * (a₀ + 1) ^ 22 +
        500 * (K_g + 100) * (a₀ + 1) ^ 2 * ((M_φ + N_mode + 3 * C_h + 1) * (a₀ + 1) ^ 22) +
        (M_φ + N_mode + 3 * C_h + 1) * (a₀ + 1) ^ 22 + 1) ≤ C_φc * (a₀ + 1) ^ 26 := by
    have h1_24 : (1 : ℝ) ≤ (a₀ + 1) ^ 24 := one_le_pow₀ ha1
    have hp22 : (a₀ + 1) ^ 22 ≤ (a₀ + 1) ^ 24 := pow_le_pow_right₀ ha1 (by norm_num)
    have hinner : (M_φ + N_mode + 3 * C_h + 1) * (a₀ + 1) ^ 22 +
        500 * (K_g + 100) * (a₀ + 1) ^ 2 * ((M_φ + N_mode + 3 * C_h + 1) * (a₀ + 1) ^ 22) +
        (M_φ + N_mode + 3 * C_h + 1) * (a₀ + 1) ^ 22 + 1 ≤
        (2 * C_φv + 500 * (K_g + 100) * C_φv + 1) * (a₀ + 1) ^ 24 := by
      have he1 : (a₀ + 1) ^ 2 * (a₀ + 1) ^ 22 = (a₀ + 1) ^ 24 := by rw [← pow_add]
      have h2 := mul_le_mul_of_nonneg_left hp22 hCφv0
      rw [← hCφv_def]
      have hrew : 500 * (K_g + 100) * (a₀ + 1) ^ 2 * (C_φv * (a₀ + 1) ^ 22) =
          500 * (K_g + 100) * C_φv * (a₀ + 1) ^ 24 := by rw [← he1]; ring
      rw [hrew]; linarith only [h2, h1_24]
    have h26 : (a₀ + 1) ^ 2 * (a₀ + 1) ^ 24 = (a₀ + 1) ^ 26 := by rw [← pow_add]
    calc _ ≤ 6000 * (a₀ + 1) ^ 2 * ((2 * C_φv + 500 * (K_g + 100) * C_φv + 1) * (a₀ + 1) ^ 24) :=
          mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = C_φc * ((a₀ + 1) ^ 2 * (a₀ + 1) ^ 24) := by rw [hCφc_def]; ring
      _ = C_φc * (a₀ + 1) ^ 26 := by rw [h26]
  have hφ_hot_pack : ∀ {lam : ℝ} {φ : (ouDomain ha₀).prod (ouDomain ha₀)},
      |lam| ≤ C_lam * (a₀ + 1) ^ 4 / Ps_f →
      (∀ x ≥ xof Ps_f innerC0 (K_s * Real.log Ps_f),
        ‖ouRep ha₀ (φ : H₀).1 x‖ ≤ C_h * (a₀ + 1) ^ 22 * Ps_f ^ (-H) * (1 + x) ^ (1 / 2 : ℝ) ∧
        ‖ouRep ha₀ (φ : H₀).2 x‖ ≤ C_h * (a₀ + 1) ^ 22 * (1 + x) ^ (1 / 4 : ℝ) ∧
        ‖ouRepD ha₀ (φ : H₀).1 x‖ ≤ C_h * (a₀ + 1) ^ 22 * Ps_f ^ (-H) * (1 + x) ^ (-(1 / 2 : ℝ)) ∧
        ‖ouRepD ha₀ (φ : H₀).2 x‖ ≤ C_h * (a₀ + 1) ^ 22 * (|lam| + Ps_f ^ (-H)) * (1 + x) ^ (-(1 / 2 : ℝ))) →
      ∀ x ≥ xof Ps_f innerC0 (K_g * Real.log Ps_f),
        ‖ouRep ha₀ (φ : H₀).1 x‖ + ‖(x : ℂ) * ouRepD ha₀ (φ : H₀).1 x‖ ≤
          C_φh * (a₀ + 1) ^ 26 * Ps_f ^ (-H) * (1 + x) ^ (5 / 4 : ℝ) ∧
        ‖ouRep ha₀ (φ : H₀).2 x‖ ≤ C_φh * (a₀ + 1) ^ 26 * (1 + x) ∧
        ‖(x : ℂ) * ouRepD ha₀ (φ : H₀).2 x‖ ≤ C_φh * (a₀ + 1) ^ 26 * Ps_f ^ (-1 : ℝ) * (1 + x) := by
    intro lam φ hlamP hh x hx
    have hlogP1 : 1 ≤ Real.log Ps_f := by linarith only [four_le_log_of_ge_100 hPsf100]
    have hxs_le_xg : xof Ps_f innerC0 (K_s * Real.log Ps_f) ≤ xof Ps_f innerC0 (K_g * Real.log Ps_f) := by
      unfold xof
      have h1 := mul_le_mul_of_nonneg_right hKs_le_Kg (by linarith only [hlogP1] : 0 ≤ Real.log Ps_f)
      have h2 := div_le_div_of_nonneg_right (show K_s * Real.log Ps_f - innerC0 ≤ K_g * Real.log Ps_f - innerC0 by linarith only [h1]) hPsf0.le
      linarith only [h2]
    have h := hh x (hxs_le_xg.trans hx)
    have hx0 : 0 ≤ x := by linarith only [E.hP_xh1, hx]
    have h1x : 1 ≤ 1 + x := by linarith only [hx0]
    have h1x0 : 0 < 1 + x := by linarith only [hx0]
    have hx_rpow : x * (1 + x) ^ (-(1 / 2 : ℝ)) ≤ (1 + x) ^ (1 / 2 : ℝ) := by
      have h1 : (1 + x) * (1 + x) ^ (-(1 / 2 : ℝ)) = (1 + x) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_one_add' h1x0.le (by norm_num : (1 : ℝ) + -(1 / 2) ≠ 0)]; congr 1; norm_num
      exact (mul_le_mul_of_nonneg_right (by linarith only : x ≤ 1 + x) (Real.rpow_nonneg h1x0.le _)).trans_eq h1
    have hp22_26 : (a₀ + 1) ^ 22 ≤ (a₀ + 1) ^ 26 := pow_le_pow_right₀ ha1 (by norm_num)
    have h2Ch_le : 2 * C_h * (a₀ + 1) ^ 22 ≤ C_φh * (a₀ + 1) ^ 26 := by
      rw [hCφh_def]
      calc 2 * C_h * (a₀ + 1) ^ 22 = 2 * C_h * 1 * (a₀ + 1) ^ 22 := by ring
        _ ≤ 2 * C_h * (C_lam + 1) * (a₀ + 1) ^ 26 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hClam0]) (by positivity))
              hp22_26 (by positivity) (by positivity)
    refine ⟨?_, ?_, ?_⟩
    · have hu1 : ‖ouRep ha₀ (φ : H₀).1 x‖ ≤ C_h * (a₀ + 1) ^ 22 * Ps_f ^ (-H) * (1 + x) ^ (5 / 4 : ℝ) :=
        h.1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1x (by norm_num)) (by positivity))
      have hu2 : ‖(x : ℂ) * ouRepD ha₀ (φ : H₀).1 x‖ ≤ C_h * (a₀ + 1) ^ 22 * Ps_f ^ (-H) * (1 + x) ^ (5 / 4 : ℝ) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0]
        calc x * ‖ouRepD ha₀ (φ : H₀).1 x‖
            ≤ x * (C_h * (a₀ + 1) ^ 22 * Ps_f ^ (-H) * (1 + x) ^ (-(1 / 2 : ℝ))) := mul_le_mul_of_nonneg_left h.2.2.1 hx0
          _ = C_h * (a₀ + 1) ^ 22 * Ps_f ^ (-H) * (x * (1 + x) ^ (-(1 / 2 : ℝ))) := by ring
          _ ≤ C_h * (a₀ + 1) ^ 22 * Ps_f ^ (-H) * (1 + x) ^ (5 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_left (hx_rpow.trans (Real.rpow_le_rpow_of_exponent_le h1x (by norm_num))) (by positivity)
      have htot := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2Ch_le (Real.rpow_nonneg hPsf0.le (-H)))
        (Real.rpow_nonneg h1x0.le (5 / 4 : ℝ))
      linarith only [hu1, hu2, htot]
    · have hv1 : ‖ouRep ha₀ (φ : H₀).2 x‖ ≤ C_h * (a₀ + 1) ^ 22 * (1 + x) :=
        h.2.1.trans (by
          have := Real.rpow_le_rpow_of_exponent_le h1x (show (1 / 4 : ℝ) ≤ 1 by norm_num)
          rw [Real.rpow_one] at this; exact mul_le_mul_of_nonneg_left this (by positivity))
      have htot := mul_le_mul_of_nonneg_right h2Ch_le h1x0.le
      linarith only [hv1, htot, show 0 ≤ C_h * (a₀ + 1) ^ 22 * (1 + x) by positivity]
    · have hPH1 : Ps_f ^ (-H) ≤ Ps_f ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hPsf100]) (by linarith only [hH6])
      have hlam_sum : |lam| + Ps_f ^ (-H) ≤ (C_lam + 1) * (a₀ + 1) ^ 4 * Ps_f ^ (-1 : ℝ) := by
        have hP_inv : Ps_f ^ (-1 : ℝ) = Ps_f⁻¹ := Real.rpow_neg_one Ps_f
        have h1 : |lam| ≤ C_lam * (a₀ + 1) ^ 4 * Ps_f ^ (-1 : ℝ) := by rw [hP_inv, ← div_eq_mul_inv]; exact hlamP
        have h2 : Ps_f ^ (-H) ≤ 1 * (a₀ + 1) ^ 4 * Ps_f ^ (-1 : ℝ) := by
          calc Ps_f ^ (-H) ≤ 1 * Ps_f ^ (-1 : ℝ) := by linarith only [hPH1]
            _ ≤ (a₀ + 1) ^ 4 * Ps_f ^ (-1 : ℝ) := mul_le_mul_of_nonneg_right (one_le_pow₀ ha1) (Real.rpow_nonneg hPsf0.le _)
            _ = 1 * (a₀ + 1) ^ 4 * Ps_f ^ (-1 : ℝ) := by ring
        linarith only [h1, h2]
      have hxp : (1 + x) ^ (1 / 2 : ℝ) ≤ 1 + x := by
        have := Real.rpow_le_rpow_of_exponent_le h1x (show (1 / 2 : ℝ) ≤ 1 by norm_num)
        rwa [Real.rpow_one] at this
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0]
      calc x * ‖ouRepD ha₀ (φ : H₀).2 x‖
          ≤ x * (C_h * (a₀ + 1) ^ 22 * (|lam| + Ps_f ^ (-H)) * (1 + x) ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left h.2.2.2 hx0
        _ = C_h * (a₀ + 1) ^ 22 * (|lam| + Ps_f ^ (-H)) * (x * (1 + x) ^ (-(1 / 2 : ℝ))) := by ring
        _ ≤ C_h * (a₀ + 1) ^ 22 * ((C_lam + 1) * (a₀ + 1) ^ 4 * Ps_f ^ (-1 : ℝ)) * (1 + x) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hlam_sum (by positivity))
              (hx_rpow.trans hxp) (mul_nonneg hx0 (Real.rpow_nonneg h1x0.le _)) (by positivity)
        _ = C_h * (C_lam + 1) * ((a₀ + 1) ^ 22 * (a₀ + 1) ^ 4) * Ps_f ^ (-1 : ℝ) * (1 + x) := by ring
        _ ≤ C_φh * (a₀ + 1) ^ 26 * Ps_f ^ (-1 : ℝ) * (1 + x) := by
            rw [← pow_add, hCφh_def]
            have h1 : C_h * (C_lam + 1) ≤ 2 * C_h * (C_lam + 1) := by nlinarith only [hCh0, hClam0]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h1 (by positivity)) (Real.rpow_nonneg hPsf0.le _)) h1x0.le
  have hpin_den : 1 / 2 ≤ |R10.pinNormDenom ω P_b (asmW' K K' β₀ ν (mZero K K' β₀ ν))| := by
    have h1 : -(1 / 2) ≤ ThermoBlowup.pinRaw ω P_b (fun x => -(x * asmW' K K' β₀ ν (mZero K K' β₀ ν) x) - 2) - 1 :=
      (abs_le.mp hpin_den_hc).1
    have h2 : 1 / 2 ≤ R10.pinNormDenom ω P_b (asmW' K K' β₀ ν (mZero K K' β₀ ν)) := by
      unfold R10.pinNormDenom
      linarith only [h1]
    exact h2.trans (le_abs_self _)
  -- Common `comp_mode_transfer_at` wrapper for BOTH `WS` and `WA`, plus transfer from `Ps_f` to `Canon.Ps`!
  have hφ_strip_v : ∀ (φ : (ouDomain ha₀).prod (ouDomain ha₀)),
      (∀ η : ℝ, |η| ≤ K_s * Real.log Ps_f →
        ‖ouRep ha₀ (φ : H₀).1 (xof Ps_f innerC0 η)‖ + ‖ouRep ha₀ (φ : H₀).2 (xof Ps_f innerC0 η)‖ +
        ‖ouRepD ha₀ (φ : H₀).1 (xof Ps_f innerC0 η) / (Ps_f : ℂ)‖ +
        ‖ouRepD ha₀ (φ : H₀).2 (xof Ps_f innerC0 η) / (Ps_f : ℂ)‖ ≤ N_mode * (a₀ + 1) ^ 22) →
      ∀ η : ℝ, |η| ≤ max K_in 100 * Real.log Ps_f →
        ‖ouRep ha₀ (φ : H₀).1 (xof Ps_f innerC0 η)‖ + ‖ouRep ha₀ (φ : H₀).2 (xof Ps_f innerC0 η)‖ ≤
          C_φv * (a₀ + 1) ^ 22 := by
    intro φ hm η hη
    have hlog0 : 0 ≤ Real.log Ps_f := Real.log_nonneg (by linarith only [hPsf100])
    have hmax_le : max K_in 100 ≤ K_s := max_le hKs_in hKs100
    have h0 := hm η (hη.trans (mul_le_mul_of_nonneg_right hmax_le hlog0))
    have hN_le : N_mode * (a₀ + 1) ^ 22 ≤ C_φv * (a₀ + 1) ^ 22 :=
      mul_le_mul_of_nonneg_right (by rw [hCφv_def]; dsimp only [M_φ]; linarith only [hKN0, hCh0]) (by positivity)
    linarith only [h0, hN_le, norm_nonneg (ouRepD ha₀ (φ : H₀).1 (xof Ps_f innerC0 η) / (Ps_f : ℂ)),
      norm_nonneg (ouRepD ha₀ (φ : H₀).2 (xof Ps_f innerC0 η) / (Ps_f : ℂ))]
  have hφS_dil_p : ‖dilPair ha₀ φS‖ ≤ M_dil * (a₀ + 1) ^ 24 := by
    rw [Prod.norm_def]; exact max_le E.hφS_dil.1 E.hφS_dil.2
  have hφA_dil_p : ‖dilPair ha₀ φA‖ ≤ M_dil * (a₀ + 1) ^ 24 := by
    rw [Prod.norm_def]; exact max_le E.hφA_dil.1 E.hφA_dil.2
  have hφS_n_v : ‖(φS : H₀)‖ ≤ C_φv * (a₀ + 1) ^ 22 := by
    have hp : (a₀ + 1) ^ 2 ≤ (a₀ + 1) ^ 22 := pow_le_pow_right₀ ha1 (by norm_num)
    have hc : M_φ ≤ C_φv := by rw [hCφv_def]; linarith only [hNmode0, hCh0]
    exact E.hφS_n.trans (mul_le_mul hc hp (by positivity) hCφv0)
  have hφA_n_v : ‖(φA : H₀)‖ ≤ C_φv * (a₀ + 1) ^ 22 := by
    have hp : (a₀ + 1) ^ 2 ≤ (a₀ + 1) ^ 22 := pow_le_pow_right₀ ha1 (by norm_num)
    have hc : M_φ ≤ C_φv := by rw [hCφv_def]; linarith only [hNmode0, hCh0]
    exact E.hφA_n.trans (mul_le_mul hc hp (by positivity) hCφv0)
  have hNbase_le :
      let N_W := C_W * (a₀ + 1) ^ k_W
      let N_φ := C_φv * (a₀ + 1) ^ 22
      let N_ψ := C_W * (a₀ + 1) ^ k_W
      let N_dilW := C_sp * (a₀ + 1) ^ k_sp
      let N_dilφ := M_dil * (a₀ + 1) ^ 24
      let N_compW := C_sp * (a₀ + 1) ^ k_sp
      let N_compφ := C_φc * (a₀ + 1) ^ 26
      let N_hotW := C_H * (a₀ + 1) ^ k_H
      let N_hotφ := C_φh * (a₀ + 1) ^ 26
      max (N_W + 2 * N_ψ * N_W * N_φ)
        (max (N_dilW + 2 * N_ψ * N_W * N_dilφ)
          (max (N_compW + 2 * N_ψ * N_W * N_compφ) (N_hotW + 2 * N_ψ * N_W * N_hotφ))) ≤
        C_b1 * (a₀ + 1) ^ k_pr := by
    dsimp only
    have hp_kW : (a₀ + 1) ^ k_W ≤ (a₀ + 1) ^ k_pr :=
      pow_le_pow_right₀ ha1 (by rw [hkpr_def]; exact (le_max_left _ _).trans (le_max_left _ _))
    have hp_ksp : (a₀ + 1) ^ k_sp ≤ (a₀ + 1) ^ k_pr :=
      pow_le_pow_right₀ ha1 (by rw [hkpr_def]; exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
    have hp_kH : (a₀ + 1) ^ k_H ≤ (a₀ + 1) ^ k_pr :=
      pow_le_pow_right₀ ha1 (by rw [hkpr_def]; exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
    have hp_22 : (a₀ + 1) ^ (k_W + k_W + 22) ≤ (a₀ + 1) ^ k_pr :=
      pow_le_pow_right₀ ha1 (by rw [hkpr_def]; exact le_trans (by omega) (le_max_right _ _))
    have hp_24 : (a₀ + 1) ^ (k_W + k_W + 24) ≤ (a₀ + 1) ^ k_pr :=
      pow_le_pow_right₀ ha1 (by rw [hkpr_def]; exact le_trans (by omega) (le_max_right _ _))
    have hp_26 : (a₀ + 1) ^ (k_W + k_W + 26) ≤ (a₀ + 1) ^ k_pr :=
      pow_le_pow_right₀ ha1 (by rw [hkpr_def]; exact le_trans (by omega) (le_max_right _ _))
    have hpow : ∀ n : ℕ, (a₀ + 1) ^ k_W * (a₀ + 1) ^ k_W * (a₀ + 1) ^ n = (a₀ + 1) ^ (k_W + k_W + n) := fun n => by
      rw [← pow_add, ← pow_add]
    refine max_le ?_ (max_le ?_ (max_le ?_ ?_))
    · have h1 := mul_le_mul_of_nonneg_left hp_kW hCW0
      have h2 : 2 * (C_W * (a₀ + 1) ^ k_W) * (C_W * (a₀ + 1) ^ k_W) * (C_φv * (a₀ + 1) ^ 22) ≤
          2 * C_W * C_W * C_φv * (a₀ + 1) ^ k_pr := by
        rw [show 2 * (C_W * (a₀ + 1) ^ k_W) * (C_W * (a₀ + 1) ^ k_W) * (C_φv * (a₀ + 1) ^ 22) =
          2 * C_W * C_W * C_φv * ((a₀ + 1) ^ k_W * (a₀ + 1) ^ k_W * (a₀ + 1) ^ 22) by ring, hpow 22]
        exact mul_le_mul_of_nonneg_left hp_22 (by positivity)
      have hc : C_W + 2 * C_W * C_W * C_φv ≤ C_b1 := by rw [hCb1_def]; exact le_max_left _ _
      exact (add_le_add h1 h2).trans (by
        rw [← add_mul]; exact mul_le_mul_of_nonneg_right hc (by positivity))
    · have h1 := mul_le_mul_of_nonneg_left hp_ksp hCsp0
      have h2 : 2 * (C_W * (a₀ + 1) ^ k_W) * (C_W * (a₀ + 1) ^ k_W) * (M_dil * (a₀ + 1) ^ 24) ≤
          2 * C_W * C_W * M_dil * (a₀ + 1) ^ k_pr := by
        rw [show 2 * (C_W * (a₀ + 1) ^ k_W) * (C_W * (a₀ + 1) ^ k_W) * (M_dil * (a₀ + 1) ^ 24) =
          2 * C_W * C_W * M_dil * ((a₀ + 1) ^ k_W * (a₀ + 1) ^ k_W * (a₀ + 1) ^ 24) by ring, hpow 24]
        exact mul_le_mul_of_nonneg_left hp_24 (by dsimp only [M_dil]; positivity)
      have hc : C_sp + 2 * C_W * C_W * M_dil ≤ C_b1 := by
        rw [hCb1_def]; exact (le_max_left _ _).trans (le_max_right _ _)
      exact (add_le_add h1 h2).trans (by
        rw [← add_mul]; exact mul_le_mul_of_nonneg_right hc (by positivity))
    · have h1 := mul_le_mul_of_nonneg_left hp_ksp hCsp0
      have h2 : 2 * (C_W * (a₀ + 1) ^ k_W) * (C_W * (a₀ + 1) ^ k_W) * (C_φc * (a₀ + 1) ^ 26) ≤
          2 * C_W * C_W * C_φc * (a₀ + 1) ^ k_pr := by
        rw [show 2 * (C_W * (a₀ + 1) ^ k_W) * (C_W * (a₀ + 1) ^ k_W) * (C_φc * (a₀ + 1) ^ 26) =
          2 * C_W * C_W * C_φc * ((a₀ + 1) ^ k_W * (a₀ + 1) ^ k_W * (a₀ + 1) ^ 26) by ring, hpow 26]
        exact mul_le_mul_of_nonneg_left hp_26 (by positivity)
      have hc : C_sp + 2 * C_W * C_W * C_φc ≤ C_b1 := by
        rw [hCb1_def]; exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
      exact (add_le_add h1 h2).trans (by
        rw [← add_mul]; exact mul_le_mul_of_nonneg_right hc (by positivity))
    · have h1 := mul_le_mul_of_nonneg_left hp_kH hCH0
      have h2 : 2 * (C_W * (a₀ + 1) ^ k_W) * (C_W * (a₀ + 1) ^ k_W) * (C_φh * (a₀ + 1) ^ 26) ≤
          2 * C_W * C_W * C_φh * (a₀ + 1) ^ k_pr := by
        rw [show 2 * (C_W * (a₀ + 1) ^ k_W) * (C_W * (a₀ + 1) ^ k_W) * (C_φh * (a₀ + 1) ^ 26) =
          2 * C_W * C_W * C_φh * ((a₀ + 1) ^ k_W * (a₀ + 1) ^ k_W * (a₀ + 1) ^ 26) by ring, hpow 26]
        exact mul_le_mul_of_nonneg_left hp_26 (by positivity)
      have hc : C_H + 2 * C_W * C_W * C_φh ≤ C_b1 := by
        rw [hCb1_def]; exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
      exact (add_le_add h1 h2).trans (by
        rw [← add_mul]; exact mul_le_mul_of_nonneg_right hc (by positivity))
  have hclose : ∀ (W_col : (ouDomain ha₀).prod (ouDomain ha₀)),
      star (W_col : H₀) = W_col →
      ‖(W_col : H₀)‖ ≤ C_W * (a₀ + 1) ^ k_W →
      (∀ η : ℝ, |η| ≤ K_g * Real.log Ps_f →
        ‖ouRep ha₀ (W_col : H₀).1 (xof Ps_f innerC0 η)‖ + ‖ouRep ha₀ (W_col : H₀).2 (xof Ps_f innerC0 η)‖ ≤
          C_W * (a₀ + 1) ^ k_W) →
      ‖dilPair ha₀ W_col‖ ≤ C_sp * (a₀ + 1) ^ k_sp →
      (∀ x ∈ Icc (0 : ℝ) 3,
        |x * (ouRepD ha₀ (W_col : H₀).1 x).re| + |x * (ouRepD ha₀ (W_col : H₀).2 x).re| ≤
          C_sp * (a₀ + 1) ^ k_sp * Ps_f) →
      (∀ x ≥ xof Ps_f innerC0 (K_g * Real.log Ps_f),
        |(ouRep ha₀ (W_col : H₀).1 x).re| + |x * (ouRepD ha₀ (W_col : H₀).1 x).re| ≤
          C_H * (a₀ + 1) ^ k_H * Ps_f ^ (-H) * (1 + x) ^ (5 / 4 : ℝ) ∧
        |(ouRep ha₀ (W_col : H₀).2 x).re| ≤ C_H * (a₀ + 1) ^ k_H * (1 + x) ∧
        |x * (ouRepD ha₀ (W_col : H₀).2 x).re| ≤ C_H * (a₀ + 1) ^ k_H * Ps_f ^ (-1 : ℝ) * (1 + x)) →
      let M_col : (ouDomain ha₀).prod (ouDomain ha₀) := W_col - ψS (W_col : H₀) • φS - ψA (W_col : H₀) • φA
      ψS (M_col : H₀) = 0 ∧ ψA (M_col : H₀) = 0 ∧ star (M_col : H₀) = M_col ∧
      preparedNorm Ps H J K_g (dilPair ha₀ W_col)
          (fun x => (x : ℂ) * ouRepD ha₀ (W_col : H₀).1 x) (fun x => (x : ℂ) * ouRepD ha₀ (W_col : H₀).2 x) +
        preparedNorm Ps H J K_g (dilPair ha₀ M_col)
          (fun x => (x : ℂ) * ouRepD ha₀ (M_col : H₀).1 x) (fun x => (x : ℂ) * ouRepD ha₀ (M_col : H₀).2 x) ≤
        C_pr * (a₀ + 1) ^ k_pr * Ps ∧
      R10.PreparedLow Ps H J K_g (C_pr * (a₀ + 1) ^ k_pr * Ps) (dilPair ha₀ W_col) ∧
      R10.PreparedLow Ps H J K_g (C_pr * (a₀ + 1) ^ k_pr * Ps) (dilPair ha₀ M_col) ∧
      ‖(M_col : H₀)‖ ≤ C_pr * (a₀ + 1) ^ k_pr ∧
      (∀ η : ℝ, |η| ≤ K_strip * Real.log Ps →
        ‖ouRep ha₀ (M_col : H₀).1 (xof Ps innerC0 η)‖ + ‖ouRep ha₀ (M_col : H₀).2 (xof Ps innerC0 η)‖ ≤
          C_pr * (a₀ + 1) ^ k_pr) ∧
      R10.stripSup ha₀ Ps K_strip (M_col : H₀) ≤ C_pr * (a₀ + 1) ^ k_pr ∧
      ‖Canon.pin K K' ω ν β₀ (M_col : H₀)‖ ≤ C_pr * (a₀ + 1) ^ k_pr / P_b ∧
      ‖Canon.pin K K' ω ν β₀ (M_col : H₀)‖ ≤ C_pr * (a₀ + 1) ^ k_pr / Ps ∧
      (∀ x ≥ xof Ps innerC0 (K_g * Real.log Ps),
        ‖ouRep ha₀ (M_col : H₀).1 x‖ + ‖(x : ℂ) * ouRepD ha₀ (M_col : H₀).1 x‖ ≤
          C_pr * (a₀ + 1) ^ k_pr * Ps ^ (-H) * (1 + x) ^ (5 / 4 : ℝ) ∧
        ‖ouRep ha₀ (M_col : H₀).2 x‖ ≤ C_pr * (a₀ + 1) ^ k_pr * (1 + x) ∧
        ‖(x : ℂ) * ouRepD ha₀ (M_col : H₀).2 x‖ ≤ C_pr * (a₀ + 1) ^ k_pr * Ps ^ (-1 : ℝ) * (1 + x)) := by
    intro W_col hW_star hW_n hW_strip hW_dil hW_comp hW_hot M_col
    have htr := CentralSp.comp_mode_transfer_at (K_strip := K_in) (K_g := K_g) (H := H) (J := J)
      (P_st := P_b) (w' := asmW' K K' β₀ ν (mZero K K' β₀ ν)) (K_ω := K_ω)
      ha₀ hPsf100 E.hPb0 E.hdir_le_Pst hKin0 hKg_in hKg100 hH6 hJ3 E.hP_xh1 E.hstrip_x0
      (by positivity) (by positivity) (by positivity) (by positivity) (by dsimp only [M_dil]; positivity)
      (by positivity) (by positivity) (by positivity) (by positivity)
      hω hωs (fun x hx => (hpin_pos_hc x hx).1) hpin_den rfl
      φS φA W_col ψS ψA E.hψS_S E.hψS_A E.hψA_S E.hψA_A E.hψS_real E.hψA_real E.hψS_n E.hψA_n
      E.hφS_star E.hφA_star hW_star hW_n hφS_n_v hφA_n_v hW_strip
      (hφ_strip_v φS E.hφS_m) (hφ_strip_v φA E.hφA_m)
      hW_dil hφS_dil_p hφA_dil_p hW_comp
      (fun x hx => (hS_comp_raw x hx).trans (mul_le_mul_of_nonneg_right hcomp_pack hPsf0.le))
      (fun x hx => (hA_comp_raw x hx).trans (mul_le_mul_of_nonneg_right hcomp_pack hPsf0.le))
      hW_hot (hφ_hot_pack E.hlamS_P E.hφS_h4) (hφ_hot_pack E.hlamA_P E.hφA_h4)
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, _, h10, h11, h12⟩ := htr
    -- Compare `N_base` with `C_pr * (a₀ + 1) ^ k_pr`
    have h6N_le : 6 * (C_b1 * (a₀ + 1) ^ k_pr) * Ps_f ≤ C_pr * (a₀ + 1) ^ k_pr * Ps := by
      have h12_le : 12 * C_b1 ≤ C_pr := by rw [hCpr_def]; nlinarith only [hCb10, le_max_left (12 : ℝ) (9 * K_ω + 1)]
      calc 6 * (C_b1 * (a₀ + 1) ^ k_pr) * Ps_f
          ≤ 6 * (C_b1 * (a₀ + 1) ^ k_pr) * (2 * Ps) := mul_le_mul_of_nonneg_left E.hdir_le_2Ps (by positivity)
        _ = (12 * C_b1) * (a₀ + 1) ^ k_pr * Ps := by ring
        _ ≤ C_pr * (a₀ + 1) ^ k_pr * Ps := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h12_le (by positivity)) hPs0.le
    have hN_le_Cpr : C_b1 * (a₀ + 1) ^ k_pr ≤ C_pr * (a₀ + 1) ^ k_pr := by
      have hc : C_b1 ≤ C_pr := by rw [hCpr_def]; nlinarith only [hCb10, le_max_left (12 : ℝ) (9 * K_ω + 1)]
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    have hN_P_le : C_b1 * (a₀ + 1) ^ k_pr * Ps_f ≤ C_pr * (a₀ + 1) ^ k_pr * Ps := by
      linarith only [h6N_le, show 0 ≤ C_b1 * (a₀ + 1) ^ k_pr * Ps_f by positivity]
    have hpin_eq : Canon.pin K K' ω ν β₀ (M_col : H₀) =
        R10.pinX ha₀ ω P_b (asmW' K K' β₀ ν (mZero K K' β₀ ν)) (M_col : H₀) :=
      pin_eq_pinX ha₀ E.hPb0 hω hωs (mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp M_col.2).2⟩)
    have hKω_le : 9 * K_ω * C_b1 ≤ C_pr := by
      rw [hCpr_def]; nlinarith only [hCb10, le_max_right (12 : ℝ) (9 * K_ω + 1)]
    have hhot_le : xof Ps_f innerC0 (K_g * Real.log Ps_f) ≤ xof Ps innerC0 (K_g * Real.log Ps) :=
      xof_hot_le_of_le E.hPs100 E.hPs_le_dir (by linarith only [hKg100])
    have hPH : Ps_f ^ (-H) ≤ Ps ^ (-H) :=
      Real.rpow_le_rpow_of_nonpos hPs0 E.hPs_le_dir (by linarith only [hH6])
    have hP1 : Ps_f ^ (-1 : ℝ) ≤ Ps ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hPs0 E.hPs_le_dir (by norm_num)
    -- `BddAbove` for `preparedNorm_mono_P` on `W_col` and `M_col`
    have hbdd_W : BddAbove ((fun x : ℝ => (1 + x) ^ (-J) * ‖(x : ℂ) * ouRepD ha₀ (W_col : H₀).1 x‖) ''
        Ici (xof Ps_f innerC0 (K_g * Real.log Ps_f))) := by
      refine ⟨C_H * (a₀ + 1) ^ k_H * Ps_f ^ (-H), ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      have hx_ge : xof Ps_f innerC0 (K_g * Real.log Ps_f) ≤ x := hx
      have hx0 : 0 ≤ x := by linarith only [E.hP_xh1, hx_ge]
      have h1x : 1 ≤ 1 + x := by linarith only [hx0]
      have hre := (ouRep_re_of_star ha₀ ⟨_, (Submodule.mem_prod.mp W_col.2).1⟩ (congrArg Prod.fst hW_star)).2
      have hbd := (hW_hot x hx_ge).1
      have hnorm : ‖(x : ℂ) * ouRepD ha₀ (W_col : H₀).1 x‖ = |x * (ouRepD ha₀ (W_col : H₀).1 x).re| := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, (hre x (by linarith only [E.hP_xh1, hx_ge])).2.2, ← abs_mul]
      dsimp only
      rw [hnorm]
      have hle : |x * (ouRepD ha₀ (W_col : H₀).1 x).re| ≤ C_H * (a₀ + 1) ^ k_H * Ps_f ^ (-H) * (1 + x) ^ (5 / 4 : ℝ) := by
        linarith only [hbd, abs_nonneg (ouRep ha₀ (W_col : H₀).1 x).re]
      calc (1 + x) ^ (-J) * |x * (ouRepD ha₀ (W_col : H₀).1 x).re|
          ≤ (1 + x) ^ (-J) * (C_H * (a₀ + 1) ^ k_H * Ps_f ^ (-H) * (1 + x) ^ (5 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg (by linarith only [hx0]) _)
        _ = C_H * (a₀ + 1) ^ k_H * Ps_f ^ (-H) * ((1 + x) ^ (-J) * (1 + x) ^ (5 / 4 : ℝ)) := by ring
        _ = C_H * (a₀ + 1) ^ k_H * Ps_f ^ (-H) * (1 + x) ^ (-J + 5 / 4 : ℝ) := by
            rw [← Real.rpow_add (by linarith only [hx0])]
        _ ≤ C_H * (a₀ + 1) ^ k_H * Ps_f ^ (-H) * 1 :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos h1x (by linarith only [hJ3])) (by positivity)
        _ = C_H * (a₀ + 1) ^ k_H * Ps_f ^ (-H) := mul_one _
    have hbdd_M : BddAbove ((fun x : ℝ => (1 + x) ^ (-J) * ‖(x : ℂ) * ouRepD ha₀ (M_col : H₀).1 x‖) ''
        Ici (xof Ps_f innerC0 (K_g * Real.log Ps_f))) := by
      refine ⟨C_b1 * (a₀ + 1) ^ k_pr * Ps_f ^ (-H), ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      have hx_ge : xof Ps_f innerC0 (K_g * Real.log Ps_f) ≤ x := hx
      have hx0 : 0 ≤ x := by linarith only [E.hP_xh1, hx_ge]
      have h1x : 1 ≤ 1 + x := by linarith only [hx0]
      have hbd := (h12 x hx_ge).1
      have hle : ‖(x : ℂ) * ouRepD ha₀ (M_col : H₀).1 x‖ ≤ C_b1 * (a₀ + 1) ^ k_pr * Ps_f ^ (-H) * (1 + x) ^ (5 / 4 : ℝ) := by
        have h' := hbd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNbase_le (Real.rpow_nonneg hPsf0.le _))
          (Real.rpow_nonneg (by linarith only [hx0]) _))
        linarith only [h', norm_nonneg (ouRep ha₀ (M_col : H₀).1 x)]
      calc (1 + x) ^ (-J) * ‖(x : ℂ) * ouRepD ha₀ (M_col : H₀).1 x‖
          ≤ (1 + x) ^ (-J) * (C_b1 * (a₀ + 1) ^ k_pr * Ps_f ^ (-H) * (1 + x) ^ (5 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg (by linarith only [hx0]) _)
        _ = C_b1 * (a₀ + 1) ^ k_pr * Ps_f ^ (-H) * ((1 + x) ^ (-J) * (1 + x) ^ (5 / 4 : ℝ)) := by ring
        _ = C_b1 * (a₀ + 1) ^ k_pr * Ps_f ^ (-H) * (1 + x) ^ (-J + 5 / 4 : ℝ) := by
            rw [← Real.rpow_add (by linarith only [hx0])]
        _ ≤ C_b1 * (a₀ + 1) ^ k_pr * Ps_f ^ (-H) * 1 :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos h1x (by linarith only [hJ3])) (by positivity)
        _ = C_b1 * (a₀ + 1) ^ k_pr * Ps_f ^ (-H) := mul_one _
    have hM_strip_can : ∀ η : ℝ, |η| ≤ K_strip * Real.log Ps →
        ‖ouRep ha₀ (M_col : H₀).1 (xof Ps innerC0 η)‖ + ‖ouRep ha₀ (M_col : H₀).2 (xof Ps innerC0 η)‖ ≤
          C_pr * (a₀ + 1) ^ k_pr := fun η hη => by
      obtain ⟨η', hη', hx_eq⟩ := xof_strip_to_larger E.hPs100 E.hPs_le_dir E.hdir_le_2Ps hK_strip hη
      rw [hx_eq]; exact (h8 η' hη').trans (hNbase_le.trans hN_le_Cpr)
    have hM_sup_can : R10.stripSup ha₀ Ps K_strip (M_col : H₀) ≤ C_pr * (a₀ + 1) ^ k_pr :=
      R10.stripSup_le (by positivity) fun x hx => by
        let η : ℝ := innerC0 + Ps * (x - 1)
        have hxη : xof Ps innerC0 η = x := by unfold xof η; field_simp [hPs0.ne']; ring
        have h := hM_strip_can η hx.2
        rw [hxη] at h
        exact ⟨by linarith only [h, norm_nonneg (ouRep ha₀ (M_col : H₀).2 x)],
          by linarith only [h, norm_nonneg (ouRep ha₀ (M_col : H₀).1 x)]⟩
    refine ⟨h1, h2, h3, ?_, ?_, ?_, h7.trans (hNbase_le.trans hN_le_Cpr), hM_strip_can, hM_sup_can, ?_, ?_, ?_⟩
    · have hp1 := preparedNorm_mono_P (g := dilPair ha₀ W_col)
        (gv := fun x : ℝ => (x : ℂ) * ouRepD ha₀ (W_col : H₀).2 x)
        E.hPs100 E.hPs_le_dir (by linarith only [hKg100]) (by linarith only [hH6])
        hbdd_W (by linarith only [E.hP_xh1])
      have hp2 := preparedNorm_mono_P (g := dilPair ha₀ M_col)
        (gv := fun x : ℝ => (x : ℂ) * ouRepD ha₀ (M_col : H₀).2 x)
        E.hPs100 E.hPs_le_dir (by linarith only [hKg100]) (by linarith only [hH6])
        hbdd_M (by linarith only [E.hP_xh1])
      have h4' := h4.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNbase_le (by norm_num)) hPsf0.le)
      linarith only [hp1, hp2, h4', h6N_le]
    · exact preparedLow_mono_PN E.hPs100 E.hPs_le_dir (by linarith only [hKg100]) (by linarith only [hH6])
        ((mul_le_mul_of_nonneg_right hNbase_le hPsf0.le).trans hN_P_le) (by positivity) h5
    · exact preparedLow_mono_PN E.hPs100 E.hPs_le_dir (by linarith only [hKg100]) (by linarith only [hH6])
        ((mul_le_mul_of_nonneg_right hNbase_le hPsf0.le).trans hN_P_le) (by positivity) h6
    · rw [hpin_eq]
      exact h10.trans (div_le_div_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hNbase_le (by positivity)).trans (by
          rw [show 2 * K_ω * (C_b1 * (a₀ + 1) ^ k_pr) = (2 * K_ω * C_b1) * (a₀ + 1) ^ k_pr by ring]
          exact mul_le_mul_of_nonneg_right (by linarith only [hKω_le, mul_nonneg hKω0 hCb10]) (by positivity)))
        E.hPb0.le)
    · rw [hpin_eq]
      have hPs_le_Pb : ‖R10.pinX ha₀ ω P_b (asmW' K K' β₀ ν (mZero K K' β₀ ν)) (M_col : H₀)‖ ≤
          2 * K_ω * (C_b1 * (a₀ + 1) ^ k_pr) / P_b :=
        h10.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hNbase_le (by positivity)) E.hPb0.le)
      have hdiv : 2 / P_b ≤ 4 / Ps := by rw [div_le_div_iff₀ E.hPb0 hPs0]; linarith only [E.hPs_le_2Pb]
      calc ‖R10.pinX ha₀ ω P_b (asmW' K K' β₀ ν (mZero K K' β₀ ν)) (M_col : H₀)‖
          ≤ 2 / P_b * (K_ω * (C_b1 * (a₀ + 1) ^ k_pr)) := by
            linarith only [hPs_le_Pb, show 2 * K_ω * (C_b1 * (a₀ + 1) ^ k_pr) / P_b =
              2 / P_b * (K_ω * (C_b1 * (a₀ + 1) ^ k_pr)) by ring]
        _ ≤ 4 / Ps * (K_ω * (C_b1 * (a₀ + 1) ^ k_pr)) := mul_le_mul_of_nonneg_right hdiv (by positivity)
        _ = (4 * K_ω * C_b1) * (a₀ + 1) ^ k_pr / Ps := by ring
        _ ≤ C_pr * (a₀ + 1) ^ k_pr / Ps :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
              (by linarith only [hKω_le, mul_nonneg hKω0 hCb10]) (by positivity)) hPs0.le
    · intro x hx
      have h := h12 x (hhot_le.trans hx)
      have hx0 : 0 ≤ x := by linarith only [E.hP_xh1_can, hx]
      have hN_le := hNbase_le.trans hN_le_Cpr
      refine ⟨h.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul hN_le hPH (Real.rpow_nonneg hPsf0.le _) (by positivity))
          (Real.rpow_nonneg (by linarith only [hx0]) _)),
        h.2.1.trans (mul_le_mul_of_nonneg_right hN_le (by linarith only [hx0])),
        h.2.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul hN_le hP1 (Real.rpow_nonneg hPsf0.le _) (by positivity))
          (by linarith only [hx0]))⟩
  have hWS_dil_p : ‖dilPair ha₀ WS‖ ≤ C_sp * (a₀ + 1) ^ k_sp := by
    rw [Prod.norm_def]
    exact max_le
      (by change ‖dilOp ha₀ ⟨(WS : H₀).1, (Submodule.mem_prod.mp WS.2).1⟩‖ ≤ _
          linarith only [E.hSpS.1, Real.sqrt_nonneg (formNormSq ha₀ (WS : H₀).1), Real.sqrt_nonneg (formNormSq ha₀ (WS : H₀).2),
            norm_nonneg (dilOp ha₀ ⟨(WS : H₀).2, (Submodule.mem_prod.mp WS.2).2⟩), norm_nonneg ((Canon.prof K K' ν β₀).SE.op (WS : H₀).1)])
      (by change ‖dilOp ha₀ ⟨(WS : H₀).2, (Submodule.mem_prod.mp WS.2).2⟩‖ ≤ _
          linarith only [E.hSpS.1, Real.sqrt_nonneg (formNormSq ha₀ (WS : H₀).1), Real.sqrt_nonneg (formNormSq ha₀ (WS : H₀).2),
            norm_nonneg (dilOp ha₀ ⟨(WS : H₀).1, (Submodule.mem_prod.mp WS.2).1⟩), norm_nonneg ((Canon.prof K K' ν β₀).SE.op (WS : H₀).1)])
  have hWA_dil_p : ‖dilPair ha₀ WA‖ ≤ C_sp * (a₀ + 1) ^ k_sp := by
    rw [Prod.norm_def]
    exact max_le
      (by change ‖dilOp ha₀ ⟨(WA : H₀).1, (Submodule.mem_prod.mp WA.2).1⟩‖ ≤ _
          linarith only [E.hSpA.1, Real.sqrt_nonneg (formNormSq ha₀ (WA : H₀).1), Real.sqrt_nonneg (formNormSq ha₀ (WA : H₀).2),
            norm_nonneg (dilOp ha₀ ⟨(WA : H₀).2, (Submodule.mem_prod.mp WA.2).2⟩), norm_nonneg ((Canon.prof K K' ν β₀).SE.op (WA : H₀).1)])
      (by change ‖dilOp ha₀ ⟨(WA : H₀).2, (Submodule.mem_prod.mp WA.2).2⟩‖ ≤ _
          linarith only [E.hSpA.1, Real.sqrt_nonneg (formNormSq ha₀ (WA : H₀).1), Real.sqrt_nonneg (formNormSq ha₀ (WA : H₀).2),
            norm_nonneg (dilOp ha₀ ⟨(WA : H₀).1, (Submodule.mem_prod.mp WA.2).1⟩), norm_nonneg ((Canon.prof K K' ν β₀).SE.op (WA : H₀).1)])
  have hS_out := hclose WS E.hWS_star E.hWS_n E.hWS_strip hWS_dil_p
    (fun x hx => (E.hSpS.2.2.1 x hx).2)
    (fun x hx => ⟨(E.hSpS.2.2.2 x hx).1, (E.hSpS.2.2.2 x hx).2.2.1, (E.hSpS.2.2.2 x hx).2.2.2.1⟩)
  have hA_out := hclose WA E.hWA_star E.hWA_n E.hWA_strip hWA_dil_p
    (fun x hx => (E.hSpA.2.2.1 x hx).2)
    (fun x hx => ⟨(E.hSpA.2.2.2 x hx).1, (E.hSpA.2.2.2 x hx).2.2.1, (E.hSpA.2.2.2 x hx).2.2.2.1⟩)
  exact ⟨ha₀, E.ha800, E.hPs100, E.hP_xh1_can, E.hP_xh32_can,
    hS_out.1, hS_out.2.1, hS_out.2.2.1, hS_out.2.2.2.1, hS_out.2.2.2.2.1, hS_out.2.2.2.2.2.1,
    hS_out.2.2.2.2.2.2.1, hS_out.2.2.2.2.2.2.2.1, hS_out.2.2.2.2.2.2.2.2.1,
    hS_out.2.2.2.2.2.2.2.2.2.1, hS_out.2.2.2.2.2.2.2.2.2.2.1, hS_out.2.2.2.2.2.2.2.2.2.2.2,
    hA_out.1, hA_out.2.1, hA_out.2.2.1, hA_out.2.2.2.1, hA_out.2.2.2.2.1, hA_out.2.2.2.2.2.1,
    hA_out.2.2.2.2.2.2.1, hA_out.2.2.2.2.2.2.2.1, hA_out.2.2.2.2.2.2.2.2.1,
    hA_out.2.2.2.2.2.2.2.2.2.1, hA_out.2.2.2.2.2.2.2.2.2.2.1, hA_out.2.2.2.2.2.2.2.2.2.2.2⟩

end Headlines

end ThermoBlowup.Canon
