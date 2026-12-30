/-
Copyright (c) 2026. All rights reserved.

# Static Pinned Central Gain (`centralpinv4:theorem`)

Formalizes Theorem `centralpinv4:theorem` (`paper.txt` lines 17357–17528) for the actual central
eigenvectors `φ_s, φ_amp` of the constructed family (`hF : ColdFamily K K'`):

* For any fixed `ν ∈ [1/2, 1)`, `N₀ ≥ pocketN0`, `r ∈ (0, 1/4]`, any continuous pin test function
  `ω` vanishing on `|η| ≥ 1` with `∫ ω ϑ' ≠ 0`, and any fixed observation width `M > 0`, put
  `P_b = P_*(a)`, `F_a = R10.refCol a f' w'`, `c_i = R10.pinX ha ω P_b w' φ_i`, and
  `χ_i = R10.pinProj ha ω P_b w' F_a φ_i = φ_i - c_i • F_a` for `i ∈ {s, amp}`.
* Then `F_a ∈ pairFormDomain ha` with `ouRep ha F_a = (-x f', -x w' - 2)` on `[0, ∞)`,
  `pinNormDenom ω P_b w' ≠ 0`, `pinX ha ω P_b w' F_a = 1`, `pinX ha ω P_b w' χ_i = 0`, and
  `‖c_i‖ ≤ C_pin * (a + 1)^50 / P_b` and `R10.y0Norm ha Pr P_b M χ_i ≤ C_pin * (a + 1)^50 / P_b`
  for BOTH actual central eigenvectors `φ_s` and `φ_amp`.
-/
import ThermoBlowup.CentralSp7
import ThermoBlowup.R10Defs
import ThermoBlowup.AgmonScalar5
import ThermoBlowup.ProfileHyp
import ThermoBlowup.HighCoeffStated
import ThermoBlowup.CentralPinLimit
import ThermoBlowup.StripSteps

open MeasureTheory Set Filter Topology Metric Real
open scoped ComplexConjugate

namespace ThermoBlowup.CentralSp

section PinHelpers

/-! ### Section 1: Inner-profile Lipschitz/decay bounds and 1D reduction-of-order lemma -/

private lemma innerTheta_deriv_le_neg_half {η : ℝ} (hη : η ≤ 0) : fundY1 η ≤ -(1 / 2 : ℝ) := by
  have hθ1 : 1 ≤ innerTheta η := by
    have := innerTheta_strictAnti.antitone hη
    rwa [innerTheta_zero] at this
  have hF1 : innerF 1 ≤ innerF (innerTheta η) :=
    innerF_monotoneOn (by norm_num : (0 : ℝ) ≤ 1) (innerTheta_pos η).le hθ1
  have hF_lo : (1 / 4 : ℝ) ≤ innerF 1 := by
    unfold innerF
    have he1 : (8 / 3 : ℝ) ≤ exp 1 := by have := Real.exp_one_gt_d9; linarith only [this]
    have hinv : exp (-1) ≤ 3 / 8 := by
      rw [exp_neg, inv_le_comm₀ (exp_pos 1) (by norm_num)]
      linarith only [he1]
    linarith only [hinv]
  have hsq : (1 / 2 : ℝ) ≤ √(innerF (innerTheta η)) := by
    calc (1 / 2 : ℝ) = √((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ √(innerF (innerTheta η)) := Real.sqrt_le_sqrt (by linarith only [hF1, hF_lo])
  unfold fundY1; linarith only [hsq]

private lemma innerTheta_sub_ge_half {η₁ η₂ : ℝ} (h1 : η₁ ≤ 0) (h2 : η₂ ≤ 0) :
    (1 / 2 : ℝ) * |η₁ - η₂| ≤ |innerTheta η₁ - innerTheta η₂| := by
  have key : ∀ {s t : ℝ}, s ≤ t → t ≤ 0 → (1 / 2 : ℝ) * (t - s) ≤ innerTheta s - innerTheta t := by
    intro s t hst ht0
    have h := sub_le_sub_of_hasDerivAt_le (φ := innerTheta) (φ' := fundY1)
      (ψ := fun x => -(1 / 2 : ℝ) * x) (ψ' := fun _ => -(1 / 2 : ℝ)) hst
      (fun x _ => hasDerivAt_innerTheta x)
      (fun x _ => by simpa [mul_one] using (hasDerivAt_id' x).const_mul (-(1 / 2 : ℝ)))
      (fun x hx => innerTheta_deriv_le_neg_half (hx.2.trans ht0))
    linarith only [h]
  rcases le_total η₁ η₂ with h | h
  · have hk := key h h2
    rw [abs_of_nonpos (sub_nonpos.mpr h), abs_of_nonneg (by linarith only [hk, h])]
    linarith only [hk]
  · have hk := key h h1
    rw [abs_of_nonneg (sub_nonneg.mpr h), abs_sub_comm, abs_of_nonneg (by linarith only [hk, h])]
    linarith only [hk]

private lemma innerTheta_lip (η₁ η₂ : ℝ) : |innerTheta η₁ - innerTheta η₂| ≤ |η₁ - η₂| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := innerTheta) (f' := fundY1)
    (s := univ) (C := 1) (fun x _ => (hasDerivAt_innerTheta x).hasDerivWithinAt)
    (fun x _ => by rw [Real.norm_eq_abs]; exact abs_fundY1_le_one x) convex_univ (mem_univ η₂)
    (mem_univ η₁)
  simpa only [Real.norm_eq_abs, one_mul] using h

private lemma innerQ_lip (η₁ η₂ : ℝ) : |innerQ η₁ - innerQ η₂| ≤ |η₁ - η₂| := by
  have hd : ∀ x, HasDerivAt innerQ (-(exp (-innerTheta x) / 2) * fundY1 x) x := by
    intro x
    have h1 := ((hasDerivAt_innerTheta x).neg.exp).div_const 2
    refine h1.congr_deriv ?_
    change exp (-innerTheta x) * -fundY1 x / 2 = -(exp (-innerTheta x) / 2) * fundY1 x
    ring
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := innerQ)
    (f' := fun x => -(exp (-innerTheta x) / 2) * fundY1 x) (s := univ) (C := 1)
    (fun x _ => (hd x).hasDerivWithinAt)
    (fun x _ => by
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_div, abs_of_pos (exp_pos _), abs_two]
      have he : exp (-innerTheta x) ≤ 1 := exp_le_one_iff.mpr (by linarith only [innerTheta_pos x])
      have hf := abs_fundY1_le_one x
      nlinarith only [he, hf, exp_pos (-innerTheta x), abs_nonneg (fundY1 x)])
    convex_univ (mem_univ η₂) (mem_univ η₁)
  simpa only [Real.norm_eq_abs, one_mul] using h

private lemma fundY1'_le_half' (η : ℝ) : fundY1' η ≤ 1 / 2 := by
  unfold fundY1'
  have h1 := add_one_le_exp (innerTheta η)
  have h2 : exp (innerTheta η) * exp (-innerTheta η) = 1 := by rw [← exp_add]; simp
  have h3 := exp_pos (-innerTheta η)
  nlinarith only [h1, h2, h3, innerTheta_pos η]

private lemma fundY1_lip (η₁ η₂ : ℝ) : |fundY1 η₁ - fundY1 η₂| ≤ |η₁ - η₂| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fundY1) (f' := fundY1')
    (s := univ) (C := 1) (fun x _ => (hasDerivAt_fundY1 x).hasDerivWithinAt)
    (fun x _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (fundY1'_nonneg x)]
      linarith only [fundY1'_le_half' x])
    convex_univ (mem_univ η₂) (mem_univ η₁)
  simpa only [Real.norm_eq_abs, one_mul] using h

private lemma fundY1'_cold_bound {Z : ℝ} (hZ : 0 ≤ Z) :
    fundY1' (-Z) ≤ (6 + |innerC0|) * exp (-innerC0) * (1 + Z) * exp (-Z) := by
  unfold fundY1'
  have hnZ : -Z ≤ 0 := by linarith only [hZ]
  have h1 := two_add_innerTheta_le hnZ
  have h2 := exp_neg_innerTheta_le hnZ
  rw [abs_neg, abs_of_nonneg hZ] at h1
  have hθ : innerTheta (-Z) ≤ (6 + |innerC0|) * (1 + Z) := by
    have : 0 ≤ (5 + |innerC0|) * Z := by positivity
    linarith only [h1, this]
  have h3 : innerTheta (-Z) * exp (-innerTheta (-Z)) ≤
      (6 + |innerC0|) * (1 + Z) * (exp (-innerC0) * exp (-Z)) :=
    mul_le_mul hθ h2 (exp_pos _).le (by positivity)
  have h4 : 0 ≤ (6 + |innerC0|) * exp (-innerC0) * (1 + Z) * exp (-Z) := by positivity
  linarith only [h3, h4]

private lemma h_lower_pos {s : ℝ} (hs : 0 ≤ s) :
    exp (-(s / √2)) / √(2 * exp 1) ≤ -fundY1 s := by
  have hθ := innerTheta_pos s
  obtain ⟨hlo, -⟩ := innerTheta_bounds_pos hs
  have hF := innerF_ge_sq_div hθ.le (innerTheta_le_one hs)
  have hsq : (exp (-(s / √2)) / √(2 * exp 1)) ^ 2 ≤ innerF (innerTheta s) := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
    have : exp (-(s / √2)) ^ 2 ≤ innerTheta s ^ 2 := pow_le_pow_left₀ (exp_pos _).le hlo 2
    exact (div_le_div_of_nonneg_right this (by positivity)).trans hF
  have hle : exp (-(s / √2)) / √(2 * exp 1) ≤ √(innerF (innerTheta s)) := by
    calc exp (-(s / √2)) / √(2 * exp 1)
        = √((exp (-(s / √2)) / √(2 * exp 1)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ √(innerF (innerTheta s)) := Real.sqrt_le_sqrt hsq
  unfold fundY1; linarith only [hle]

set_option maxHeartbeats 1600000 in
/-- **1D inner-strip `d_*` bound and reduction-of-order profile approximation**
(`paper.txt` lines 17426–17486): given `u, u', u''` on `[-Z, Z]` solving
`u'' - q (1 - ϑ) u = q ϑ d_* + F` with `|F| ≤ ε_F` on `[-Z, Z]`, cold data
`|u(-Z)| ≤ M_u, |u'(-Z)| ≤ ε_end`, and hot data `|u(Z)| + |u'(Z)| ≤ ε_hot`, once `Z` satisfies
`(C₊ + 2 (6 + |c₀|) e^{-c₀}) e^{-Z/√2} ≤ 1/4`, we obtain BOTH the scalar bound on `|d_*|` AND
the uniform profile approximation `|u(η) - τ h(η)|` (`h = -ϑ'`, `τ = u(0) / h(0)`) on all of
`[-Z, Z]`. -/
theorem inner_d_star_and_profile_at {Z d_star ε_end ε_hot ε_F M_u : ℝ}
    (hZ1 : 1 ≤ Z) (hε_end : 0 ≤ ε_end) (hε_hot : 0 ≤ ε_hot) (hε_F : 0 ≤ ε_F) (hMu : 0 ≤ M_u)
    (hZV : (Cplus + 2 * (6 + |innerC0|) * exp (-innerC0)) * exp (-(Z / √2)) ≤ 1 / 4)
    {u u' u'' F : ℝ → ℝ}
    (huc : ContinuousOn u (Icc (-Z) Z)) (hu'c : ContinuousOn u' (Icc (-Z) Z))
    (hFc : ContinuousOn F (Icc (-Z) Z))
    (hd1 : ∀ η ∈ Ioo (-Z) Z, HasDerivAt u (u' η) η)
    (hd2 : ∀ η ∈ Ioo (-Z) Z, HasDerivAt u' (u'' η) η)
    (hode : ∀ η ∈ Ioo (-Z) Z,
      u'' η - innerQ η * (1 - innerTheta η) * u η = innerQ η * innerTheta η * d_star + F η)
    (hFbd : ∀ η ∈ Icc (-Z) Z, |F η| ≤ ε_F)
    (hucold : |u (-Z)| ≤ M_u) (hu'cold : |u' (-Z)| ≤ ε_end)
    (huhot : |u Z| + |u' Z| ≤ ε_hot) :
    let h := fun η => -fundY1 η
    let τ := u 0 / h 0
    let D_bd := 4 * (4 * ε_hot + ε_end + fundY1' (-Z) * M_u + 2 * Z * ε_F)
    let ε_tot := ε_F + D_bd / 2
    |d_star| ≤ D_bd ∧
    ∀ η ∈ Icc (-Z) Z,
      |u η - τ * h η| ≤
        4 * Z * (ε_end + fundY1' (-Z) * M_u + Z * ε_tot) + 32 * exp 1 * ε_hot + 64 * exp 1 * ε_tot := by
  have hZ0 : 0 ≤ Z := by linarith only [hZ1]
  have hZZ : -Z ≤ Z := by linarith only [hZ1]
  have hCplus2 : Cplus ≤ 2 := Cplus_lt_two.le
  set h : ℝ → ℝ := fun η => -fundY1 η
  set h' : ℝ → ℝ := fun η => -fundY1' η
  have hh_pos : ∀ η, 0 < h η := fun η => by simp only [h]; linarith only [fundY1_neg η]
  have hh_le1 : ∀ η, h η ≤ 1 := fun η => by simp only [h]; linarith only [(fundY1_bounds η).1]
  have hh_d1 : ∀ η, HasDerivAt h (h' η) η := fun η => (hasDerivAt_fundY1 η).neg
  have hh_d2 : ∀ η, HasDerivAt h' (innerQ η * (1 - innerTheta η) * h η) η := fun η => by
    refine (hasDerivAt_fundY1' η).neg.congr_deriv ?_; simp only [h]; ring
  have hhc : Continuous h := continuous_fundY1.neg
  have hh'c : Continuous h' := continuous_fundY1'.neg
  -- Step 1: Bound `|d_star|` via Wronskian with `fundY1 = ϑ'` on `[-Z, Z]`
  set J1 : ℝ → ℝ := fun η => fundY1 η * u' η - fundY1' η * u η
  have hJ1c : ContinuousOn J1 (Icc (-Z) Z) :=
    (continuous_fundY1.continuousOn.mul hu'c).sub (continuous_fundY1'.continuousOn.mul huc)
  have hJ1d : ∀ η ∈ Ioo (-Z) Z,
      HasDerivAt J1 (d_star * (fundY1' η * fundY1 η) + fundY1 η * F η) η := by
    intro η hη
    have h1 := ((hasDerivAt_fundY1 η).mul (hd2 η hη)).sub ((hasDerivAt_fundY1' η).mul (hd1 η hη))
    refine h1.congr_deriv ?_
    have ho := hode η hη
    have hqθ : innerQ η * innerTheta η = fundY1' η := by unfold innerQ fundY1'; ring
    linear_combination fundY1 η * ho + (d_star * fundY1 η) * hqθ
  have hI_q : IntervalIntegrable (fun η => fundY1' η * fundY1 η) volume (-Z) Z :=
    (continuous_fundY1'.mul continuous_fundY1).intervalIntegrable _ _
  have hI_F : IntervalIntegrable (fun η => fundY1 η * F η) volume (-Z) Z :=
    (continuous_fundY1.continuousOn.mul hFc).intervalIntegrable_of_Icc hZZ
  have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hZZ hJ1c hJ1d
    ((hI_q.const_mul d_star).add hI_F)
  rw [intervalIntegral.integral_add (hI_q.const_mul d_star) hI_F,
    intervalIntegral.integral_const_mul] at hftc1
  have hV_ge : (1 / 4 : ℝ) ≤ |∫ η in (-Z)..Z, fundY1' η * fundY1 η| := by
    have h1 := (strip_V_dtheta hZ0).trans hZV
    have h2 := (abs_le.mp h1).2
    rw [abs_of_neg (by linarith only [h2])]; linarith only [h2]
  have hJ1_Z : |J1 Z| ≤ 4 * ε_hot := by
    have hb := fundY1_bound_pos hZ0
    have he1 : exp (-(Z / √2)) ≤ 1 :=
      exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg hZ0 (Real.sqrt_nonneg 2)))
    have h4 : |fundY1 Z| + |fundY1' Z| ≤ 4 := by
      have h2C : 2 * Cplus * exp (-(Z / √2)) ≤ 4 := by nlinarith only [hCplus2, he1, exp_pos (-(Z / √2))]
      linarith only [hb, h2C]
    calc |J1 Z| ≤ |fundY1 Z * u' Z| + |fundY1' Z * u Z| := abs_sub _ _
      _ = |fundY1 Z| * |u' Z| + |fundY1' Z| * |u Z| := by rw [abs_mul, abs_mul]
      _ ≤ 4 * |u' Z| + 4 * |u Z| :=
          add_le_add (mul_le_mul_of_nonneg_right (by linarith only [h4, abs_nonneg (fundY1' Z)]) (abs_nonneg _))
            (mul_le_mul_of_nonneg_right (by linarith only [h4, abs_nonneg (fundY1 Z)]) (abs_nonneg _))
      _ ≤ 4 * ε_hot := by linarith only [huhot]
  have hJ1_mZ : |J1 (-Z)| ≤ ε_end + fundY1' (-Z) * M_u := by
    calc |J1 (-Z)| ≤ |fundY1 (-Z) * u' (-Z)| + |fundY1' (-Z) * u (-Z)| := abs_sub _ _
      _ = |fundY1 (-Z)| * |u' (-Z)| + fundY1' (-Z) * |u (-Z)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (fundY1'_nonneg _)]
      _ ≤ 1 * ε_end + fundY1' (-Z) * M_u :=
          add_le_add (mul_le_mul (abs_fundY1_le_one _) hu'cold (abs_nonneg _) zero_le_one)
            (mul_le_mul_of_nonneg_left hucold (fundY1'_nonneg _))
      _ = ε_end + fundY1' (-Z) * M_u := by ring
  have hIntF : |∫ η in (-Z)..Z, fundY1 η * F η| ≤ 2 * Z * ε_F := by
    rw [← Real.norm_eq_abs]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε_F)
      (f := fun η => fundY1 η * F η) (a := -Z) (b := Z) fun η hη => by
        rw [uIoc_of_le hZZ] at hη
        rw [Real.norm_eq_abs, abs_mul]
        calc |fundY1 η| * |F η| ≤ 1 * ε_F :=
              mul_le_mul (abs_fundY1_le_one _) (hFbd η ⟨hη.1.le, hη.2⟩) (abs_nonneg _) zero_le_one
          _ = ε_F := one_mul _
    rw [show Z - -Z = 2 * Z by ring, abs_of_nonneg (by positivity)] at h1
    linarith only [h1]
  set D_bd : ℝ := 4 * (4 * ε_hot + ε_end + fundY1' (-Z) * M_u + 2 * Z * ε_F)
  have hd_star_le : |d_star| ≤ D_bd := by
    have hmul : |d_star| * |∫ η in (-Z)..Z, fundY1' η * fundY1 η| ≤
        4 * ε_hot + ε_end + fundY1' (-Z) * M_u + 2 * Z * ε_F := by
      have he : d_star * (∫ η in (-Z)..Z, fundY1' η * fundY1 η) =
          (J1 Z - J1 (-Z)) - ∫ η in (-Z)..Z, fundY1 η * F η := by linarith only [hftc1]
      rw [← abs_mul, he]
      have h1 := abs_sub (J1 Z - J1 (-Z)) (∫ η in (-Z)..Z, fundY1 η * F η)
      have h2 := abs_sub (J1 Z) (J1 (-Z))
      linarith only [h1, h2, hJ1_Z, hJ1_mZ, hIntF]
    have hge : (1 / 4 : ℝ) * |d_star| ≤ |d_star| * |∫ η in (-Z)..Z, fundY1' η * fundY1 η| := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hV_ge (abs_nonneg _)
    simp only [D_bd]; linarith only [hmul, hge]
  refine ⟨hd_star_le, ?_⟩
  -- Step 2: Reduction of order with `h = -fundY1 > 0`, `J = h u' - h' u = -J1`
  set F_tot : ℝ → ℝ := fun η => innerQ η * innerTheta η * d_star + F η
  set ε_tot : ℝ := ε_F + D_bd / 2
  have hε_tot0 : 0 ≤ ε_tot := by
    have hD0 : 0 ≤ D_bd := le_trans (abs_nonneg d_star) hd_star_le
    positivity
  have hFtot_c : ContinuousOn F_tot (Icc (-Z) Z) :=
    ((continuous_fundY1'.congr (fun η => by unfold innerQ fundY1'; ring)).continuousOn.mul
      continuousOn_const).add hFc
  have hFtot_bd : ∀ η ∈ Icc (-Z) Z, |F_tot η| ≤ ε_tot := by
    intro η hη
    have hqθ : innerQ η * innerTheta η = fundY1' η := by unfold innerQ fundY1'; ring
    simp only [F_tot, hqθ]
    calc |fundY1' η * d_star + F η| ≤ |fundY1' η * d_star| + |F η| := abs_add_le _ _
      _ = fundY1' η * |d_star| + |F η| := by rw [abs_mul, abs_of_nonneg (fundY1'_nonneg _)]
      _ ≤ (1 / 2) * D_bd + ε_F :=
          add_le_add (mul_le_mul (fundY1'_le_half' η) hd_star_le (abs_nonneg _) (by norm_num))
            (hFbd η hη)
      _ = ε_tot := by simp only [ε_tot]; ring
  set J : ℝ → ℝ := fun η => h η * u' η - h' η * u η
  have hJ_eq : ∀ η, J η = -J1 η := fun η => by simp only [J, J1, h, h']; ring
  have hJc : ContinuousOn J (Icc (-Z) Z) :=
    (hhc.continuousOn.mul hu'c).sub (hh'c.continuousOn.mul huc)
  have hJd : ∀ η ∈ Ioo (-Z) Z, HasDerivAt J (h η * F_tot η) η := by
    intro η hη
    have h1 := ((hh_d1 η).mul (hd2 η hη)).sub ((hh_d2 η).mul (hd1 η hη))
    refine h1.congr_deriv ?_
    have ho := hode η hη
    simp only [F_tot]; linear_combination h η * ho
  have hI_hF : ∀ p q, p ∈ Icc (-Z) Z → q ∈ Icc (-Z) Z →
      IntervalIntegrable (fun t => h t * F_tot t) volume p q := fun p q hp hq =>
    ((hhc.continuousOn.mul hFtot_c).mono (uIcc_subset_Icc hp hq)).intervalIntegrable
  -- Representation `u η - τ h η = h η * ∫_0^η (J s / h s ^ 2) ds`
  set τ : ℝ := u 0 / h 0
  have hrepr : ∀ η ∈ Icc (-Z) Z, u η - τ * h η = h η * ∫ s in (0 : ℝ)..η, J s / h s ^ 2 := by
    intro η hη
    have h0m : (0 : ℝ) ∈ Icc (-Z) Z := ⟨by linarith only [hZ0], hZ0⟩
    have hq_c : ContinuousOn (fun s => u s / h s) (uIcc 0 η) :=
      (huc.mono (uIcc_subset_Icc h0m hη)).div (hhc.continuousOn.mono (uIcc_subset_Icc h0m hη))
        fun s _ => (hh_pos s).ne'
    have hJh_c : ContinuousOn (fun s => J s / h s ^ 2) (uIcc 0 η) :=
      (hJc.mono (uIcc_subset_Icc h0m hη)).div ((hhc.pow 2).continuousOn.mono (uIcc_subset_Icc h0m hη))
        fun s _ => pow_ne_zero 2 (hh_pos s).ne'
    have hq_d : ∀ s ∈ Ioo (min 0 η) (max 0 η), HasDerivAt (fun t => u t / h t) (J s / h s ^ 2) s := by
      intro s hs
      have hsm : s ∈ Ioo (-Z) Z := ⟨lt_of_le_of_lt (le_min h0m.1 hη.1) hs.1,
        lt_of_lt_of_le hs.2 (max_le h0m.2 hη.2)⟩
      refine ((hd1 s hsm).div (hh_d1 s) (hh_pos s).ne').congr_deriv ?_
      simp only [J]; ring
    have hftc : ∫ s in (0 : ℝ)..η, J s / h s ^ 2 = u η / h η - u 0 / h 0 := by
      rcases le_total 0 η with h0η | hη0
      · rw [min_eq_left h0η, max_eq_right h0η] at hq_d
        rw [uIcc_of_le h0η] at hq_c
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h0η hq_c hq_d
          hJh_c.intervalIntegrable
      · rw [min_eq_right hη0, max_eq_left hη0] at hq_d
        rw [uIcc_of_ge hη0] at hq_c
        rw [intervalIntegral.integral_symm]
        have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hη0 hq_c hq_d
          (by rwa [uIcc_comm] at hJh_c : ContinuousOn (fun s => J s / h s ^ 2) (uIcc η 0)).intervalIntegrable
        linarith only [h1]
    rw [hftc]; simp only [τ]; field_simp [(hh_pos η).ne']
  -- Split `η ∈ [-Z, 0]` vs `η ∈ [0, Z]`
  intro η hη
  rw [hrepr η hη]
  rcases le_total η 0 with hη0 | h0η
  · -- Cold half `η ∈ [-Z, 0]`: `h ∈ [1/2, 1]` and forward integration of `J'` from `-Z`
    have hJ_cold : ∀ s ∈ Icc (-Z) 0, |J s| ≤ ε_end + fundY1' (-Z) * M_u + Z * ε_tot := by
      intro s hs
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
        (hJc.mono (Icc_subset_Icc le_rfl (hs.2.trans hZ0)))
        (fun t ht => hJd t ⟨ht.1, lt_of_lt_of_le ht.2 (hs.2.trans hZ0)⟩)
        (hI_hF (-Z) s ⟨le_rfl, hZZ⟩ ⟨hs.1, hs.2.trans hZ0⟩)
      have hJs : J s = J (-Z) + ∫ t in (-Z)..s, h t * F_tot t := by linarith only [hftc]
      have hint : |∫ t in (-Z)..s, h t * F_tot t| ≤ Z * ε_tot := by
        rw [← Real.norm_eq_abs]
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε_tot)
          (f := fun t => h t * F_tot t) (a := -Z) (b := s) fun t ht => by
            rw [uIoc_of_le hs.1] at ht
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hh_pos t)]
            exact (mul_le_mul (hh_le1 t) (hFtot_bd t ⟨ht.1.le, ht.2.trans (hs.2.trans hZ0)⟩)
              (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        rw [abs_of_nonneg (sub_nonneg.mpr hs.1)] at h1
        exact h1.trans ((mul_le_mul_of_nonneg_left (by linarith only [hs.2] : s - -Z ≤ Z) hε_tot0).trans_eq
          (mul_comm _ _))
      rw [hJs]
      have hJmZ : |J (-Z)| ≤ ε_end + fundY1' (-Z) * M_u := by rw [hJ_eq, abs_neg]; exact hJ1_mZ
      exact (abs_add_le _ _).trans (by linarith only [hJmZ, hint])
    have hbound : |∫ s in (0 : ℝ)..η, J s / h s ^ 2| ≤
        4 * Z * (ε_end + fundY1' (-Z) * M_u + Z * ε_tot) := by
      rw [intervalIntegral.integral_symm, abs_neg, ← Real.norm_eq_abs]
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
        (C := 4 * (ε_end + fundY1' (-Z) * M_u + Z * ε_tot))
        (f := fun s => J s / h s ^ 2) (a := η) (b := 0) fun s hs => by
          rw [uIoc_of_le hη0] at hs
          rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (hh_pos s)]
          have hh_lo : (1 / 2 : ℝ) ≤ h s := by
            simp only [h]; linarith only [innerTheta_deriv_le_neg_half hs.2]
          have hsq : (1 / 4 : ℝ) ≤ h s ^ 2 := by nlinarith only [hh_lo]
          rw [div_le_iff₀ (sq_pos_of_pos (hh_pos s))]
          have hJs := hJ_cold s ⟨hη.1.trans hs.1.le, hs.2⟩
          have hB0 : 0 ≤ ε_end + fundY1' (-Z) * M_u + Z * ε_tot :=
            le_trans (abs_nonneg _) hJs
          nlinarith only [hJs, hsq, hB0]
      rw [zero_sub, abs_neg, abs_of_nonpos hη0] at h1
      have hlen : -η ≤ Z := by linarith only [hη.1]
      have hB0 : 0 ≤ ε_end + fundY1' (-Z) * M_u + Z * ε_tot := by
        have := fundY1'_nonneg (-Z); positivity
      calc ‖∫ s in η..0, J s / h s ^ 2‖
          ≤ 4 * (ε_end + fundY1' (-Z) * M_u + Z * ε_tot) * (-η) := h1
        _ ≤ 4 * (ε_end + fundY1' (-Z) * M_u + Z * ε_tot) * Z :=
            mul_le_mul_of_nonneg_left hlen (by positivity)
        _ = 4 * Z * (ε_end + fundY1' (-Z) * M_u + Z * ε_tot) := by ring
    rw [abs_mul, abs_of_pos (hh_pos η)]
    have h1 := (mul_le_mul (hh_le1 η) hbound (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have h2 : 0 ≤ 32 * exp 1 * ε_hot + 64 * exp 1 * ε_tot := by positivity
    linarith only [h1, h2]
  · -- Hot half `η ∈ [0, Z]`: backward integration of `J'` from `+Z`
    have hs2_pos : 0 < √2 := Real.sqrt_pos.mpr two_pos
    have hs2_sq : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
    have hh_up : ∀ t ≥ 0, h t ≤ 4 * exp (-(t / √2)) := fun t ht => by
      have hb := fundY1_bound_pos ht
      have h1 : h t = |fundY1 t| := by simp only [h, abs_of_neg (fundY1_neg t)]
      rw [h1]
      have h2C : 2 * Cplus * exp (-(t / √2)) ≤ 4 * exp (-(t / √2)) :=
        mul_le_mul_of_nonneg_right (by linarith only [hCplus2]) (exp_pos _).le
      linarith only [hb, h2C, abs_nonneg (fundY1' t)]
    have hJZ : |J Z| ≤ 4 * exp (-(Z / √2)) * ε_hot := by
      have hb := fundY1_bound_pos hZ0
      have h4 : |fundY1 Z| + |fundY1' Z| ≤ 4 * exp (-(Z / √2)) := by
        have h2C : 2 * Cplus * exp (-(Z / √2)) ≤ 4 * exp (-(Z / √2)) :=
          mul_le_mul_of_nonneg_right (by linarith only [hCplus2]) (exp_pos _).le
        linarith only [hb, h2C]
      rw [hJ_eq, abs_neg]
      calc |J1 Z| ≤ |fundY1 Z| * |u' Z| + |fundY1' Z| * |u Z| := by
            rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
        _ ≤ (4 * exp (-(Z / √2))) * |u' Z| + (4 * exp (-(Z / √2))) * |u Z| :=
            add_le_add (mul_le_mul_of_nonneg_right (by linarith only [h4, abs_nonneg (fundY1' Z)]) (abs_nonneg _))
              (mul_le_mul_of_nonneg_right (by linarith only [h4, abs_nonneg (fundY1 Z)]) (abs_nonneg _))
        _ = 4 * exp (-(Z / √2)) * (|u Z| + |u' Z|) := by ring
        _ ≤ 4 * exp (-(Z / √2)) * ε_hot := mul_le_mul_of_nonneg_left huhot (by positivity)
    have hJ_hot : ∀ s ∈ Icc 0 Z,
        |J s| ≤ 4 * exp (-(Z / √2)) * ε_hot + 4 * √2 * ε_tot * exp (-(s / √2)) := by
      intro s hs
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.2
        (hJc.mono (Icc_subset_Icc (by linarith only [hZ0, hs.1]) le_rfl))
        (fun t ht => hJd t ⟨by linarith only [hZ0, hs.1, ht.1], ht.2⟩)
        (hI_hF s Z ⟨by linarith only [hZ0, hs.1], hs.2⟩ ⟨hZZ, le_rfl⟩)
      have hJs : J s = J Z - ∫ t in s..Z, h t * F_tot t := by linarith only [hftc]
      have hint : |∫ t in s..Z, h t * F_tot t| ≤ 4 * √2 * ε_tot * exp (-(s / √2)) := by
        rw [← Real.norm_eq_abs]
        have hdom : ‖∫ t in s..Z, h t * F_tot t‖ ≤
            ∫ t in s..Z, (4 * ε_tot) * exp (-(t / √2)) := by
          refine intervalIntegral.norm_integral_le_of_norm_le hs.2 ?_
            ((continuous_const.mul (continuous_exp.comp (by fun_prop))).intervalIntegrable _ _)
          filter_upwards with t ht
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hh_pos t)]
          have ht0 : 0 ≤ t := hs.1.trans ht.1.le
          have htm : t ∈ Icc (-Z) Z := ⟨by linarith only [hZ0, ht0], ht.2⟩
          calc h t * |F_tot t| ≤ (4 * exp (-(t / √2))) * ε_tot :=
                mul_le_mul (hh_up t ht0) (hFtot_bd t htm) (abs_nonneg _) (by positivity)
            _ = (4 * ε_tot) * exp (-(t / √2)) := by ring
        have hd_e : ∀ t ∈ uIcc s Z,
            HasDerivAt (fun x => -(4 * √2 * ε_tot) * exp (-(x / √2)))
              ((4 * ε_tot) * exp (-(t / √2))) t := fun t _ => by
          have h1 := (((hasDerivAt_id' t).div_const √2).neg.exp).const_mul (-(4 * √2 * ε_tot))
          refine h1.congr_deriv ?_
          change -(4 * √2 * ε_tot) * (exp (-(t / √2)) * -(1 / √2)) = 4 * ε_tot * exp (-(t / √2))
          field_simp [hs2_pos.ne']
        have hftc_e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_e
          ((continuous_const.mul (continuous_exp.comp (by fun_prop))).intervalIntegrable _ _)
        rw [hftc_e] at hdom
        have hposZ : 0 ≤ 4 * √2 * ε_tot * exp (-(Z / √2)) := by positivity
        linarith only [hdom, hposZ]
      rw [hJs]
      exact (abs_sub _ _).trans (add_le_add hJZ hint)
    -- Integrate `|J s| / h s ^ 2` from `0` to `η` using `h(s)^{-2} ≤ 2 e · exp(√2 s)`
    have hI_dom : |∫ s in (0 : ℝ)..η, J s / h s ^ 2| ≤
        ∫ s in (0 : ℝ)..η,
          (8 * exp 1 * exp (-(Z / √2)) * ε_hot * exp (√2 * s) +
            8 * √2 * exp 1 * ε_tot * exp (s / √2)) := by
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le h0η ?_
        (((continuous_const.mul (continuous_exp.comp (by fun_prop))).add
          (continuous_const.mul (continuous_exp.comp (by fun_prop)))).intervalIntegrable _ _)
      filter_upwards with s hs
      have hs0 : 0 ≤ s := hs.1.le
      have hsm : s ∈ Icc 0 Z := ⟨hs0, hs.2.trans hη.2⟩
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (hh_pos s)]
      have hh2 : exp (-(√2 * s)) / (2 * exp 1) ≤ h s ^ 2 := by
        have hlo := h_lower_pos hs0
        have hsq := pow_le_pow_left₀ (by positivity) hlo 2
        rw [div_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul] at hsq
        have hex : ((2 : ℕ) : ℝ) * -(s / √2) = -(√2 * s) := by
          have h2 : ((2 : ℕ) : ℝ) = √2 * √2 := by push_cast; exact hs2_sq.symm
          rw [h2]; field_simp [hs2_pos.ne']
        rwa [hex] at hsq
      have hinv : (h s ^ 2)⁻¹ ≤ 2 * exp 1 * exp (√2 * s) := by
        rw [inv_le_comm₀ (sq_pos_of_pos (hh_pos s)) (by positivity)]
        have he : (2 * exp 1 * exp (√2 * s))⁻¹ = exp (-(√2 * s)) / (2 * exp 1) := by
          rw [mul_inv, ← exp_neg, div_eq_inv_mul, mul_comm]
        rwa [he]
      have hmul_exp : exp (-(s / √2)) * exp (√2 * s) = exp (s / √2) := by
        rw [← exp_add]; congr 1; field_simp [hs2_pos.ne']; linear_combination s * hs2_sq
      calc |J s| / h s ^ 2 = |J s| * (h s ^ 2)⁻¹ := div_eq_mul_inv _ _
        _ ≤ (4 * exp (-(Z / √2)) * ε_hot + 4 * √2 * ε_tot * exp (-(s / √2))) *
              (2 * exp 1 * exp (√2 * s)) :=
            mul_le_mul (hJ_hot s hsm) hinv (inv_nonneg.mpr (sq_nonneg _)) (by positivity)
        _ = 8 * exp 1 * exp (-(Z / √2)) * ε_hot * exp (√2 * s) +
              8 * √2 * exp 1 * ε_tot * (exp (-(s / √2)) * exp (√2 * s)) := by ring
        _ = 8 * exp 1 * exp (-(Z / √2)) * ε_hot * exp (√2 * s) +
              8 * √2 * exp 1 * ε_tot * exp (s / √2) := by rw [hmul_exp]
    have hd_ant : ∀ s ∈ uIcc 0 η,
        HasDerivAt (fun x => (8 * exp 1 * exp (-(Z / √2)) * ε_hot / √2) * exp (√2 * x) +
            (16 * exp 1 * ε_tot) * exp (x / √2))
          (8 * exp 1 * exp (-(Z / √2)) * ε_hot * exp (√2 * s) +
            8 * √2 * exp 1 * ε_tot * exp (s / √2)) s := fun s _ => by
      have h1 := (((hasDerivAt_id' s).const_mul √2).exp).const_mul
        (8 * exp 1 * exp (-(Z / √2)) * ε_hot / √2)
      have h2 := (((hasDerivAt_id' s).div_const √2).exp).const_mul (16 * exp 1 * ε_tot)
      refine (h1.add h2).congr_deriv ?_
      have h16 : (16 : ℝ) * ε_tot * (exp (s / √2) * (1 / √2)) =
          8 * √2 * ε_tot * exp (s / √2) := by
        have h2 : (16 : ℝ) = 8 * (√2 * √2) := by linear_combination -8 * hs2_sq
        rw [h2]; field_simp [hs2_pos.ne']
      have h8 : 8 * exp 1 * exp (-(Z / √2)) * ε_hot / √2 * (exp (√2 * s) * (√2 * 1)) =
          8 * exp 1 * exp (-(Z / √2)) * ε_hot * exp (√2 * s) := by
        field_simp [hs2_pos.ne']
      calc 8 * exp 1 * exp (-(Z / √2)) * ε_hot / √2 * (exp (√2 * s) * (√2 * 1)) +
            16 * exp 1 * ε_tot * (exp (s / √2) * (1 / √2))
          = 8 * exp 1 * exp (-(Z / √2)) * ε_hot * exp (√2 * s) +
              exp 1 * (16 * ε_tot * (exp (s / √2) * (1 / √2))) := by rw [h8]; ring
        _ = 8 * exp 1 * exp (-(Z / √2)) * ε_hot * exp (√2 * s) +
              exp 1 * (8 * √2 * ε_tot * exp (s / √2)) := by rw [h16]
        _ = 8 * exp 1 * exp (-(Z / √2)) * ε_hot * exp (√2 * s) +
              8 * √2 * exp 1 * ε_tot * exp (s / √2) := by ring
    have hftc_dom := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_ant
      (((continuous_const.mul (continuous_exp.comp (by fun_prop))).add
        (continuous_const.mul (continuous_exp.comp (by fun_prop)))).intervalIntegrable _ _)
    rw [hftc_dom] at hI_dom
    have hI_le : |∫ s in (0 : ℝ)..η, J s / h s ^ 2| ≤
        8 * exp 1 * exp (-(Z / √2)) * ε_hot * exp (√2 * η) +
          16 * exp 1 * ε_tot * exp (η / √2) := by
      have h0pos : 0 ≤ 8 * exp 1 * exp (-(Z / √2)) * ε_hot / √2 * exp (√2 * 0) +
          16 * exp 1 * ε_tot * exp (0 / √2) := by positivity
      have hdiv1 : 8 * exp 1 * exp (-(Z / √2)) * ε_hot / √2 ≤
          8 * exp 1 * exp (-(Z / √2)) * ε_hot :=
        div_le_self (by positivity) Real.one_lt_sqrt_two.le
      have h1 := mul_le_mul_of_nonneg_right hdiv1 (exp_pos (√2 * η)).le
      linarith only [hI_dom, h0pos, h1]
    rw [abs_mul, abs_of_pos (hh_pos η)]
    have he1 : exp (-(η / √2)) * exp (-(Z / √2)) * exp (√2 * η) = exp ((η - Z) / √2) := by
      rw [← exp_add, ← exp_add]; congr 1; field_simp [hs2_pos.ne']; linear_combination η * hs2_sq
    have he2 : exp (-(η / √2)) * exp (η / √2) = 1 := by rw [← exp_add]; simp
    have he3 : exp ((η - Z) / √2) ≤ 1 := exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith only [hη.2]) hs2_pos.le)
    have hfin : h η * |∫ s in (0 : ℝ)..η, J s / h s ^ 2| ≤
        32 * exp 1 * ε_hot + 64 * exp 1 * ε_tot := by
      calc h η * |∫ s in (0 : ℝ)..η, J s / h s ^ 2|
          ≤ (4 * exp (-(η / √2))) *
              (8 * exp 1 * exp (-(Z / √2)) * ε_hot * exp (√2 * η) +
                16 * exp 1 * ε_tot * exp (η / √2)) :=
            mul_le_mul (hh_up η h0η) hI_le (abs_nonneg _) (by positivity)
        _ = 32 * exp 1 * ε_hot * (exp (-(η / √2)) * exp (-(Z / √2)) * exp (√2 * η)) +
              64 * exp 1 * ε_tot * (exp (-(η / √2)) * exp (η / √2)) := by ring
        _ = 32 * exp 1 * ε_hot * exp ((η - Z) / √2) + 64 * exp 1 * ε_tot := by rw [he1, he2, mul_one]
        _ ≤ 32 * exp 1 * ε_hot * 1 + 64 * exp 1 * ε_tot :=
            add_le_add (mul_le_mul_of_nonneg_left he3 (by positivity)) le_rfl
        _ = 32 * exp 1 * ε_hot + 64 * exp 1 * ε_tot := by ring
    have hnonneg : 0 ≤ 4 * Z * (ε_end + fundY1' (-Z) * M_u + Z * ε_tot) := by
      have := fundY1'_nonneg (-Z); positivity
    linarith only [hfin, hnonneg]

end PinHelpers

section RefColProperties

/-! ### Section 2: `F_a ∈ pairFormDomain`, `pinX F_a = 1`, and strip approximation `F_a/P_b ≈ (h, -h)` -/

/-- Any continuous function `g : ℝ → ℂ` on `[0, ∞)` with polynomial growth `‖g x‖ ≤ C (1 + x)^k`
lies in `L²(ouMeasure a)` whenever `a > 0`. -/
lemma memLp_of_poly_bound {a C : ℝ} {k : ℕ} (ha : 0 < a) (_hC : 0 ≤ C) {g : ℝ → ℂ}
    (hgc : ContinuousOn g (Ici 0)) (hgb : ∀ x ≥ 0, ‖g x‖ ≤ C * (1 + x) ^ k) :
    MemLp g 2 (ouMeasure a) := by
  have haesm : AEStronglyMeasurable g (ouMeasure a) := by
    unfold ouMeasure
    exact (hgc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi |>.mono_ac
      (withDensity_absolutelyContinuous _ _)
  rw [memLp_two_iff_integrable_sq_norm haesm]
  unfold ouMeasure
  rw [integrable_withDensity_iff (measurable_ouDensity a)
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  -- Pick `R ≥ 1` large enough that `2 * (2 * k) ≤ a * R * (1 + R)` for `gw_poly_tail_le`
  set R : ℝ := max 1 ((4 * (k : ℝ)) / a + 1)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR0 : 0 < R := by linarith only [hR1]
  have haR : 2 * (2 * (k : ℝ)) ≤ a * R * (1 + R) := by
    have h1 : 4 * (k : ℝ) / a ≤ R := by linarith only [le_max_right 1 ((4 * (k : ℝ)) / a + 1)]
    have h2 : 4 * (k : ℝ) ≤ a * R := by rwa [div_le_iff₀ ha, mul_comm R a] at h1
    nlinarith only [h2, hR1, ha]
  have htail := (gw_poly_tail_le (d := a) (x := R) (q := 2 * (k : ℝ)) ha hR0 haR).1
  have hcont_f : ContinuousOn (fun x => ‖g x‖ ^ 2 * (ENNReal.ofReal (ouW a x)).toReal) (Ici 0) := by
    have h1 : ContinuousOn (fun x => (ENNReal.ofReal (ouW a x)).toReal) (Ici 0) :=
      (continuous_ouW a).continuousOn.congr fun x _ => ENNReal.toReal_ofReal (ouW_pos a x).le
    exact (hgc.norm.pow 2).mul h1
  have hI1 : IntegrableOn (fun x => ‖g x‖ ^ 2 * (ENNReal.ofReal (ouW a x)).toReal) (Ioc 0 R) :=
    (hcont_f.mono (t := Icc 0 R) fun _ hx => hx.1).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hI2 : IntegrableOn (fun x => ‖g x‖ ^ 2 * (ENNReal.ofReal (ouW a x)).toReal) (Ioi R) := by
    refine (htail.const_mul (C ^ 2)).mono'
      ((hcont_f.mono (t := Ioi R) fun _ hx =>
        mem_Ici.mpr (by linarith only [hR0, mem_Ioi.mp hx])).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_))
    have hx0 : 0 < x := lt_trans hR0 (mem_Ioi.mp hx)
    rw [ENNReal.toReal_ofReal (ouW_pos a x).le, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (sq_nonneg _) (ouW_pos a x).le)]
    have h1 : ouW a x = gw a x := by unfold ouW gw; congr 1; ring
    rw [h1]
    have h2 : ‖g x‖ ^ 2 ≤ C ^ 2 * (1 + x) ^ (2 * (k : ℝ)) := by
      have hs := pow_le_pow_left₀ (norm_nonneg _) (hgb x hx0.le) 2
      rw [mul_pow, ← pow_mul, ← Real.rpow_natCast (1 + x) (k * 2)] at hs
      refine hs.trans_eq ?_; congr 2; push_cast; ring
    calc ‖g x‖ ^ 2 * gw a x ≤ (C ^ 2 * (1 + x) ^ (2 * (k : ℝ))) * gw a x :=
          mul_le_mul_of_nonneg_right h2 (gw_pos a x).le
      _ = C ^ 2 * (gw a x * (1 + x) ^ (2 * (k : ℝ))) := by ring
  have hu : Ioc 0 R ∪ Ioi R = Ioi 0 := Ioc_union_Ioi_eq_Ioi hR0.le
  rw [← hu]
  exact hI1.union hI2

set_option maxHeartbeats 1200000 in
/-- **Reference column `F_a = R10.refCol a f' w'` lies in `pairFormDomain ha`**, has continuous
representative `ouRep ha F_a = (-x f', -x w' - 2)` on `[0, ∞)`, and satisfies `pinX F_a = 1`. -/
theorem refCol_nice_and_pin_at {a ν μ P_b C_Ef : ℝ} (ha : 0 < a) (hν : 0 < ν) (hP : 0 < P_b)
    (hCEf : 0 ≤ C_Ef)
    {f f' w w' : ℝ → ℝ}
    (hode : ∀ x ≥ 0, PhysODE a μ ν f f' w w' x)
    (hxf : ∀ x ≥ 0, |x * f' x| ≤ 30 * P_b * (1 + x))
    (hxw : ∀ x ≥ 0, |x * w' x + 2| ≤ 30 * P_b * (1 + x))
    (hEf : ∀ x ≥ 0, exp (w x) * f x ≤ C_Ef * P_b ^ 2)
    (hf0 : ∀ x ≥ 0, 0 ≤ f x ∧ f x ≤ P_b * (1 + x))
    (hμ0 : 0 ≤ μ) (hμP : μ ≤ P_b ^ 2) :
    let Fa := R10.refCol a f' w'
    R10.pairFormDomain ha Fa ∧
    (∀ x ≥ 0, ouRep ha Fa.1 x = ((-(x * f' x) : ℝ) : ℂ) ∧
      ouRep ha Fa.2 x = ((-(x * w' x) - 2 : ℝ) : ℂ)) ∧
    ∀ {ω : ℝ → ℝ}, R10.pinNormDenom ω P_b w' ≠ 0 →
      R10.pinX ha ω P_b w' Fa = 1 := by
  -- Continuity of `f, f', w, w'` on `[0, ∞)`
  have hfc : ContinuousOn f (Ici 0) := fun x hx => (hode x hx).1.continuousAt.continuousWithinAt
  have hf'c : ContinuousOn f' (Ici 0) := fun x hx => (hode x hx).2.1.continuousAt.continuousWithinAt
  have hwc : ContinuousOn w (Ici 0) := fun x hx => (hode x hx).2.2.1.continuousAt.continuousWithinAt
  have hw'c : ContinuousOn w' (Ici 0) := fun x hx => (hode x hx).2.2.2.continuousAt.continuousWithinAt
  -- Bound `|f'|` and `|w'|` on `[0, 1]` by compactness
  obtain ⟨Mf, hMf⟩ : ∃ Mf : ℝ, 0 ≤ Mf ∧ ∀ x ∈ Icc (0 : ℝ) 1, |f' x| ≤ Mf := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hf'c.mono (t := Icc 0 1) fun _ hx => hx.1)
    exact ⟨max B 0, le_max_right _ _, fun x hx => by
      have := hB x hx; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)⟩
  obtain ⟨Mw, hMw⟩ : ∃ Mw : ℝ, 0 ≤ Mw ∧ ∀ x ∈ Icc (0 : ℝ) 1, |w' x| ≤ Mw := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hw'c.mono (t := Icc 0 1) fun _ hx => hx.1)
    exact ⟨max B 0, le_max_right _ _, fun x hx => by
      have := hB x hx; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)⟩
  have hf'_poly : ∀ x ≥ 0, |f' x| ≤ (Mf + 30 * P_b) * (1 + x) := by
    intro x hx
    rcases le_or_gt x 1 with hx1 | hx1
    · exact (hMf.2 x ⟨hx, hx1⟩).trans (by nlinarith only [hMf.1, hP, hx])
    · have h1 : |f' x| ≤ |x * f' x| := by
        rw [abs_mul, abs_of_pos (by linarith only [hx1] : 0 < x)]
        exact le_mul_of_one_le_left (abs_nonneg (f' x)) hx1.le
      exact h1.trans ((hxf x hx).trans (by nlinarith only [hMf.1, hx]))
  have hw'_poly : ∀ x ≥ 0, |w' x| ≤ (Mw + 30 * P_b + 2) * (1 + x) := by
    intro x hx
    rcases le_or_gt x 1 with hx1 | hx1
    · exact (hMw.2 x ⟨hx, hx1⟩).trans (by nlinarith only [hMw.1, hP, hx])
    · have h1 : |w' x| ≤ |x * w' x| := by
        rw [abs_mul, abs_of_pos (by linarith only [hx1] : 0 < x)]
        exact le_mul_of_one_le_left (abs_nonneg (w' x)) hx1.le
      have h2 : |x * w' x| ≤ |x * w' x + 2| + 2 := by
        have := abs_sub (x * w' x + 2) 2; simp only [add_sub_cancel_right, abs_two] at this; exact this
      have h3 := hxw x hx
      nlinarith only [h1, h2, h3, hMw.1, hx]
  -- Check `AgmonScalar.Nice a` for `g₁(x) = -(x * f' x)` and `g₂(x) = -(x * w' x) - 2`
  set g1 : ℝ → ℂ := fun x => ((-(x * f' x) : ℝ) : ℂ)
  set g1' : ℝ → ℂ := fun x => ((-(f' x + x * ((a * x * f' x - (μ - exp (w x)) * f x) / ν)) : ℝ) : ℂ)
  set g2 : ℝ → ℂ := fun x => ((-(x * w' x) - 2 : ℝ) : ℂ)
  set g2' : ℝ → ℂ := fun x => ((-(w' x + x * (a * x * w' x - 1 / ν * exp (w x) * f x + 2 * a)) : ℝ) : ℂ)
  have hg1_cont : ContinuousOn g1 (Ici 0) :=
    Complex.continuous_ofReal.comp_continuousOn ((continuousOn_id.mul hf'c).neg)
  have hg1'_cont : ContinuousOn g1' (Ici 0) := by
    have hinner : ContinuousOn (fun x => -(f' x + x * ((a * x * f' x - (μ - exp (w x)) * f x) / ν))) (Ici 0) :=
      (hf'c.add (continuousOn_id.mul
        ((((continuousOn_const.mul continuousOn_id).mul hf'c).sub
          ((continuousOn_const.sub (continuous_exp.comp_continuousOn hwc)).mul hfc)).div_const ν))).neg
    exact Complex.continuous_ofReal.comp_continuousOn hinner
  have hg2_cont : ContinuousOn g2 (Ici 0) :=
    Complex.continuous_ofReal.comp_continuousOn ((continuousOn_id.mul hw'c).neg.sub continuousOn_const)
  have hg2'_cont : ContinuousOn g2' (Ici 0) := by
    have hinner : ContinuousOn (fun x => -(w' x + x * (a * x * w' x - 1 / ν * exp (w x) * f x + 2 * a))) (Ici 0) :=
      (hw'c.add (continuousOn_id.mul
        ((((continuousOn_const.mul continuousOn_id).mul hw'c).sub
          ((continuousOn_const.mul (continuous_exp.comp_continuousOn hwc)).mul hfc)).add
          continuousOn_const))).neg
    exact Complex.continuous_ofReal.comp_continuousOn hinner
  have hN1 : AgmonScalar.Nice a g1 g1' := by
    refine ⟨hg1_cont, hg1'_cont, fun x hx => ?_, ?_, ?_, ?_⟩
    · have hd : HasDerivAt (fun t => -(t * f' t))
          (-(f' x + x * ((a * x * f' x - (μ - exp (w x)) * f x) / ν))) x := by
        refine (((hasDerivAt_id' x).mul (hode x hx.le).2.1).neg).congr_deriv ?_
        ring
      exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hd
    · refine memLp_of_poly_bound (k := 1) ha (by positivity : 0 ≤ 30 * P_b) hg1_cont fun x hx => ?_
      simp only [g1, Complex.norm_real, Real.norm_eq_abs, abs_neg, pow_one]; exact hxf x hx
    · set C1 : ℝ := (Mf + 30 * P_b) + (a * (30 * P_b) + P_b ^ 3 + C_Ef * P_b ^ 2) / ν
      refine memLp_of_poly_bound (C := C1) (k := 2) ha (by linarith only [hMf.1, hP, ha, hν, div_nonneg (show 0 ≤ a * (30 * P_b) + P_b ^ 3 + C_Ef * P_b ^ 2 by positivity) hν.le]) hg1'_cont fun x hx => ?_
      simp only [g1', Complex.norm_real, Real.norm_eq_abs, abs_neg]
      have h1 := hf'_poly x hx
      have h2 := hxf x hx
      have h3 := hEf x hx
      have h4 := hf0 x hx
      have h1x : 1 ≤ 1 + x := by linarith only [hx]
      have hx1 : x ≤ 1 + x := by linarith only [hx]
      have h1x2 : 1 + x ≤ (1 + x) ^ 2 := by nlinarith only [h1x]
      have hnum : |a * x * f' x - (μ - exp (w x)) * f x| ≤
          (a * (30 * P_b) + P_b ^ 3 + C_Ef * P_b ^ 2) * (1 + x) := by
        have he : a * x * f' x - (μ - exp (w x)) * f x =
            a * (x * f' x) - μ * f x + exp (w x) * f x := by ring
        rw [he]
        have a1 := abs_add_le (a * (x * f' x) - μ * f x) (exp (w x) * f x)
        have a2 := abs_sub (a * (x * f' x)) (μ * f x)
        have haxf : |a * (x * f' x)| = a * |x * f' x| := by rw [abs_mul, abs_of_pos ha]
        have hμfa : |μ * f x| = μ * f x := abs_of_nonneg (mul_nonneg hμ0 h4.1)
        have hEfa : |exp (w x) * f x| = exp (w x) * f x := abs_of_nonneg (mul_nonneg (exp_pos _).le h4.1)
        rw [haxf, hμfa] at a2; rw [hEfa] at a1
        have hμf : μ * f x ≤ P_b ^ 3 * (1 + x) := by
          calc μ * f x ≤ P_b ^ 2 * (P_b * (1 + x)) := mul_le_mul hμP h4.2 h4.1 (by positivity)
            _ = P_b ^ 3 * (1 + x) := by ring
        have hEf' : exp (w x) * f x ≤ C_Ef * P_b ^ 2 * (1 + x) :=
          h3.trans (le_mul_of_one_le_right (by positivity) h1x)
        have ha' : a * |x * f' x| ≤ a * (30 * P_b) * (1 + x) :=
          (mul_le_mul_of_nonneg_left h2 ha.le).trans_eq (by ring)
        linarith only [a1, a2, ha', hμf, hEf']
      have hterm2 : |x * ((a * x * f' x - (μ - exp (w x)) * f x) / ν)| ≤
          ((a * (30 * P_b) + P_b ^ 3 + C_Ef * P_b ^ 2) / ν) * (1 + x) ^ 2 := by
        rw [abs_mul, abs_of_nonneg hx, abs_div, abs_of_pos hν]
        calc x * (|a * x * f' x - (μ - exp (w x)) * f x| / ν)
            ≤ (1 + x) * ((a * (30 * P_b) + P_b ^ 3 + C_Ef * P_b ^ 2) * (1 + x) / ν) :=
              mul_le_mul hx1 (div_le_div_of_nonneg_right hnum hν.le) (by positivity) (by linarith only [hx])
          _ = ((a * (30 * P_b) + P_b ^ 3 + C_Ef * P_b ^ 2) / ν) * (1 + x) ^ 2 := by ring
      have hterm1 : |f' x| ≤ (Mf + 30 * P_b) * (1 + x) ^ 2 :=
        h1.trans (mul_le_mul_of_nonneg_left h1x2 (by linarith only [hMf.1, hP]))
      have hC1eq : (Mf + 30 * P_b) * (1 + x) ^ 2 +
          (a * (30 * P_b) + P_b ^ 3 + C_Ef * P_b ^ 2) / ν * (1 + x) ^ 2 = C1 * (1 + x) ^ 2 := by
        simp only [C1]; ring
      exact (abs_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq hC1eq)
    · refine memLp_of_poly_bound (k := 2) ha (by positivity : 0 ≤ 30 * P_b)
        ((Complex.continuous_ofReal.continuousOn).mul hg1_cont) fun x hx => ?_
      simp only [g1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hx]
      have hx1 : x ≤ 1 + x := by linarith only [hx]
      calc x * |x * f' x| ≤ (1 + x) * (30 * P_b * (1 + x)) :=
            mul_le_mul hx1 (hxf x hx) (abs_nonneg _) (by linarith only [hx])
        _ = 30 * P_b * (1 + x) ^ 2 := by ring
  have hN2 : AgmonScalar.Nice a g2 g2' := by
    refine ⟨hg2_cont, hg2'_cont, fun x hx => ?_, ?_, ?_, ?_⟩
    · have hd : HasDerivAt (fun t => -(t * w' t) - 2)
          (-(w' x + x * (a * x * w' x - 1 / ν * exp (w x) * f x + 2 * a))) x := by
        refine ((((hasDerivAt_id' x).mul (hode x hx.le).2.2.2).neg).sub (hasDerivAt_const x 2)).congr_deriv ?_
        ring
      exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hd
    · refine memLp_of_poly_bound (k := 1) ha (by positivity : 0 ≤ 30 * P_b) hg2_cont fun x hx => ?_
      simp only [g2, Complex.norm_real, Real.norm_eq_abs, pow_one]
      have he : -(x * w' x) - 2 = -(x * w' x + 2) := by ring
      rw [he, abs_neg]; exact hxw x hx
    · set C2 : ℝ := (Mw + 30 * P_b + 2) + (a * (30 * P_b + 2) + C_Ef * P_b ^ 2 / ν + 2 * a)
      refine memLp_of_poly_bound (C := C2) (k := 2) ha (by linarith only [hMw.1, hP, ha, hν, div_nonneg (show 0 ≤ C_Ef * P_b ^ 2 by positivity) hν.le, mul_nonneg ha.le (show 0 ≤ 30 * P_b + 2 by positivity)]) hg2'_cont fun x hx => ?_
      simp only [g2', Complex.norm_real, Real.norm_eq_abs, abs_neg]
      have h1 := hw'_poly x hx
      have h2 := hxw x hx
      have h3 := hEf x hx
      have h4 := hf0 x hx
      have h1x : 1 ≤ 1 + x := by linarith only [hx]
      have hx1 : x ≤ 1 + x := by linarith only [hx]
      have h1x2 : 1 + x ≤ (1 + x) ^ 2 := by nlinarith only [h1x]
      have hxw_abs : |x * w' x| ≤ (30 * P_b + 2) * (1 + x) := by
        have h := abs_sub (x * w' x + 2) 2
        simp only [add_sub_cancel_right, abs_two] at h
        linarith only [h, h2, h1x]
      have hnum : |a * x * w' x - 1 / ν * exp (w x) * f x + 2 * a| ≤
          (a * (30 * P_b + 2) + C_Ef * P_b ^ 2 / ν + 2 * a) * (1 + x) := by
        have a1 := abs_add_le (a * (x * w' x) - (1 / ν) * (exp (w x) * f x)) (2 * a)
        have a2 := abs_sub (a * (x * w' x)) ((1 / ν) * (exp (w x) * f x))
        have haxw : |a * (x * w' x)| = a * |x * w' x| := by rw [abs_mul, abs_of_pos ha]
        have hνEf : |(1 / ν) * (exp (w x) * f x)| = (1 / ν) * (exp (w x) * f x) :=
          abs_of_nonneg (mul_nonneg (one_div_pos.mpr hν).le (mul_nonneg (exp_pos _).le h4.1))
        have h2a_abs : |2 * a| = 2 * a := abs_of_pos (by linarith only [ha])
        rw [haxw, hνEf] at a2; rw [h2a_abs] at a1
        have hEf' : 1 / ν * (exp (w x) * f x) ≤ C_Ef * P_b ^ 2 / ν * (1 + x) := by
          calc 1 / ν * (exp (w x) * f x) ≤ 1 / ν * (C_Ef * P_b ^ 2) :=
                mul_le_mul_of_nonneg_left h3 (by positivity)
            _ = C_Ef * P_b ^ 2 / ν := by ring
            _ ≤ C_Ef * P_b ^ 2 / ν * (1 + x) := le_mul_of_one_le_right (by positivity) h1x
        have h2a' : 2 * a ≤ 2 * a * (1 + x) := le_mul_of_one_le_right (by positivity) h1x
        have ha' : a * |x * w' x| ≤ a * (30 * P_b + 2) * (1 + x) :=
          (mul_le_mul_of_nonneg_left hxw_abs ha.le).trans_eq (by ring)
        have he : a * x * w' x - 1 / ν * exp (w x) * f x + 2 * a =
            a * (x * w' x) - 1 / ν * (exp (w x) * f x) + 2 * a := by ring
        rw [he]; linarith only [a1, a2, ha', hEf', h2a']
      have hterm2 : |x * (a * x * w' x - 1 / ν * exp (w x) * f x + 2 * a)| ≤
          (a * (30 * P_b + 2) + C_Ef * P_b ^ 2 / ν + 2 * a) * (1 + x) ^ 2 := by
        rw [abs_mul, abs_of_nonneg hx]
        calc x * |a * x * w' x - 1 / ν * exp (w x) * f x + 2 * a|
            ≤ (1 + x) * ((a * (30 * P_b + 2) + C_Ef * P_b ^ 2 / ν + 2 * a) * (1 + x)) :=
              mul_le_mul hx1 hnum (abs_nonneg _) (by linarith only [hx])
          _ = (a * (30 * P_b + 2) + C_Ef * P_b ^ 2 / ν + 2 * a) * (1 + x) ^ 2 := by ring
      have hterm1 : |w' x| ≤ (Mw + 30 * P_b + 2) * (1 + x) ^ 2 :=
        h1.trans (mul_le_mul_of_nonneg_left h1x2 (by linarith only [hMw.1, hP]))
      have hC2eq : (Mw + 30 * P_b + 2) * (1 + x) ^ 2 +
          (a * (30 * P_b + 2) + C_Ef * P_b ^ 2 / ν + 2 * a) * (1 + x) ^ 2 = C2 * (1 + x) ^ 2 := by
        simp only [C2]; ring
      exact (abs_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq hC2eq)
    · refine memLp_of_poly_bound (k := 2) ha (by positivity : 0 ≤ 30 * P_b)
        ((Complex.continuous_ofReal.continuousOn).mul hg2_cont) fun x hx => ?_
      simp only [g2, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]
      have he : -(x * w' x) - 2 = -(x * w' x + 2) := by ring
      rw [he, abs_neg]
      have hx1 : x ≤ 1 + x := by linarith only [hx]
      calc x * |x * w' x + 2| ≤ (1 + x) * (30 * P_b * (1 + x)) :=
            mul_le_mul hx1 (hxw x hx) (abs_nonneg _) (by linarith only [hx])
        _ = 30 * P_b * (1 + x) ^ 2 := by ring
  -- Connect `R10.refCol` with `hN1.memL.toLp g1`, `hN2.memL.toLp g2`
  have hF1 : (R10.refCol a f' w').1 = hN1.memL.toLp g1 := R10.toLpOU_eq_of_memLp hN1.memL
  have hF2 : (R10.refCol a f' w').2 = hN2.memL.toLp g2 := R10.toLpOU_eq_of_memLp hN2.memL
  have hdom : R10.pairFormDomain ha (R10.refCol a f' w') :=
    ⟨by rw [hF1]; exact (hN1.mem_formDomain ha).1, by rw [hF2]; exact (hN2.mem_formDomain ha).1⟩
  have hrep : ∀ x ≥ 0, ouRep ha (R10.refCol a f' w').1 x = g1 x ∧
      ouRep ha (R10.refCol a f' w').2 x = g2 x := fun x hx =>
    ⟨by rw [hF1]; exact hN1.ouRep_eq ha hx, by rw [hF2]; exact hN2.ouRep_eq ha hx⟩
  refine ⟨hdom, hrep, fun {ω} hden => ?_⟩
  unfold R10.pinX R10.pinRawX R10.pinNormDenom
  have hcongr : R10.pinRawC ω P_b (ouRep ha (R10.refCol a f' w').2) =
      (pinRaw ω P_b (fun x => -(x * w' x) - 2) : ℂ) := by
    rw [← R10.pinRawC_ofReal]
    unfold R10.pinRawC
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [(hrep x (mem_Ioi.mp hx).le).2]
  rw [hcongr]
  exact div_self (Complex.ofReal_ne_zero.mpr hden)

set_option maxHeartbeats 1200000 in
/-- **Strip derivative approximation of `F_a / P_b`** (`paper.txt` lines 17488–17492):
on `[-Z, Z]` (`x = xof P_b innerC0 η`), using `StripSteps.deriv_bound_unit` on `f(x(η)) - ϑ(η)` and
integrating `(w + f)_{ηη}` from `η = 0`, we obtain
`|-(x f'(x)) / P_b - (-fundY1 η)| + |(-(x w'(x)) - 2) / P_b - fundY1 η| ≤ B_Fa / P_b`. -/
theorem refCol_strip_approx_at {a ν μ P_b Z δ δ0 : ℝ}
    (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hP1 : 1 ≤ P_b) (hZ0 : 0 ≤ Z) (hδ0 : 0 ≤ δ) (_hδ00 : 0 ≤ δ0)
    (hZP : Z + 3 ≤ P_b / 2)
    {f f' w w' : ℝ → ℝ}
    (hode : ∀ x ≥ 0, PhysODE a μ ν f f' w w' x)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hprof : ∀ η, |η| ≤ Z + 1 →
      |exp (w (xof P_b innerC0 η)) / (ν * P_b ^ 2) - innerQ η| +
        |f (xof P_b innerC0 η) - innerTheta η| ≤ δ)
    (hslope_bd : ∀ η, |η| ≤ Z + 1 →
      |f' (xof P_b innerC0 η)| ≤ 200 * P_b ∧ |w' (xof P_b innerC0 η)| ≤ 200 * P_b)
    (hsum0 : |w' (xof P_b innerC0 0) / P_b + f' (xof P_b innerC0 0) / P_b| ≤ δ0) :
    let M₂ := 800 * a / P_b + (3 / 2 + Z + 2 + δ) * δ + 2 * (Z + 2 + δ) / P_b ^ 2
    let M_sum := 1200 * a / P_b + 2 * a / P_b ^ 2 + 2 * (Z + 2 + δ) / P_b ^ 2
    ∀ η ∈ Icc (-Z) Z,
      let x := xof P_b innerC0 η
      |(-(x * f' x)) / P_b - (-fundY1 η)| ≤
        (2 * δ + M₂) + 200 * (Z + 2) / P_b ∧
      |(-(x * w' x) - 2) / P_b - fundY1 η| ≤
        (2 * δ + M₂) + (δ0 + Z * M_sum) + 200 * (Z + 2) / P_b + 2 / P_b := by
  have hν0 : 0 < ν := by linarith only [hν1]
  have hP0 : 0 < P_b := by linarith only [hP1]
  have hνi : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith only [hν1]
  have hc0 : -5 / 4 ≤ innerC0 ∧ innerC0 ≤ 1 := innerC0_bounds
  have hx_bounds : ∀ η, |η| ≤ Z + 1 →
      1 / 2 ≤ xof P_b innerC0 η ∧ xof P_b innerC0 η ≤ 2 ∧
        |xof P_b innerC0 η - 1| ≤ (|η| + 2) / P_b := by
    intro η hη
    have hdiff : xof P_b innerC0 η - 1 = (η - innerC0) / P_b := by unfold xof; ring
    have habs : |xof P_b innerC0 η - 1| ≤ (|η| + 2) / P_b := by
      rw [hdiff, abs_div, abs_of_pos hP0]
      apply div_le_div_of_nonneg_right _ hP0.le
      have := abs_sub η innerC0
      have hc2 : |innerC0| ≤ 2 := abs_le.mpr ⟨by linarith only [hc0.1], by linarith only [hc0.2]⟩
      linarith only [this, hc2]
    have hhalf : (|η| + 2) / P_b ≤ 1 / 2 := by
      rw [div_le_iff₀ hP0]; linarith only [hη, hZP]
    have h1 := (abs_le.mp (habs.trans hhalf))
    exact ⟨by linarith only [h1.1], by linarith only [h1.2], habs⟩
  have hxd : ∀ η, HasDerivAt (fun t => xof P_b innerC0 t) P_b⁻¹ η := fun η => by
    unfold xof
    have h1 := (((hasDerivAt_id' η).sub_const innerC0).div_const P_b).const_add 1
    refine h1.congr_deriv ?_; rw [one_div]
  -- Define `g(η) = f(x(η)) - ϑ(η)` and bound `|g''|` on `[-(Z+1), Z+1]`
  set g : ℝ → ℝ := fun η => f (xof P_b innerC0 η) - innerTheta η
  set g' : ℝ → ℝ := fun η => f' (xof P_b innerC0 η) / P_b - fundY1 η
  set g'' : ℝ → ℝ := fun η =>
    (a * xof P_b innerC0 η * f' (xof P_b innerC0 η) -
      (μ - exp (w (xof P_b innerC0 η))) * f (xof P_b innerC0 η)) / (ν * P_b ^ 2) - fundY1' η
  have hgd1 : ∀ η, |η| ≤ Z + 1 → HasDerivAt g (g' η) η := fun η hη => by
    have hx0 : 0 ≤ xof P_b innerC0 η := by linarith only [(hx_bounds η hη).1]
    have h1 : HasDerivAt g (f' (xof P_b innerC0 η) * P_b⁻¹ - fundY1 η) η :=
      ((hode _ hx0).1.comp η (hxd η)).sub (hasDerivAt_innerTheta η)
    refine h1.congr_deriv ?_; simp only [g']; ring
  have hgd2 : ∀ η, |η| ≤ Z + 1 → HasDerivAt g' (g'' η) η := fun η hη => by
    have hx0 : 0 ≤ xof P_b innerC0 η := by linarith only [(hx_bounds η hη).1]
    have h1 := (((hode _ hx0).2.1.comp η (hxd η)).div_const P_b).sub (hasDerivAt_fundY1 η)
    refine h1.congr_deriv ?_; simp only [g'']; field_simp [hν0.ne', hP0.ne']
  set M₂ : ℝ := 800 * a / P_b + (3 / 2 + Z + 2 + δ) * δ + 2 * (Z + 2 + δ) / P_b ^ 2
  have hg''_bd : ∀ η, |η| ≤ Z + 1 → |g'' η| ≤ M₂ := by
    intro η hη
    obtain ⟨hx_lo, hx_hi, _⟩ := hx_bounds η hη
    have hx0 : 0 ≤ xof P_b innerC0 η := by linarith only [hx_lo]
    have hpr := hprof η hη
    have hq_d : |exp (w (xof P_b innerC0 η)) / (ν * P_b ^ 2) - innerQ η| ≤ δ :=
      le_trans (le_add_of_nonneg_right (abs_nonneg _)) hpr
    have hf_d : |f (xof P_b innerC0 η) - innerTheta η| ≤ δ :=
      le_trans (le_add_of_nonneg_left (abs_nonneg _)) hpr
    have hθ_bd : innerTheta η ≤ Z + 2 := by
      have h1 := innerTheta_le_one_add_abs η; linarith only [h1, hη]
    have hf_bd : |f (xof P_b innerC0 η)| ≤ Z + 2 + δ := by
      have h1 : f (xof P_b innerC0 η) = innerTheta η + (f (xof P_b innerC0 η) - innerTheta η) := by ring
      rw [h1]
      exact (abs_add_le _ _).trans (by
        rw [abs_of_pos (innerTheta_pos η)]; linarith only [hθ_bd, hf_d])
    have hq_le : innerQ η ≤ 1 / 2 := by
      unfold innerQ
      have : exp (-innerTheta η) ≤ 1 := exp_le_one_iff.mpr (by linarith only [innerTheta_pos η])
      linarith only [this]
    have hq_pos : 0 < innerQ η := by unfold innerQ; positivity
    have hqθ : innerQ η * innerTheta η = fundY1' η := by unfold innerQ fundY1'; ring
    have he : g'' η =
        a * xof P_b innerC0 η * f' (xof P_b innerC0 η) / (ν * P_b ^ 2) +
          ((exp (w (xof P_b innerC0 η)) / (ν * P_b ^ 2) - innerQ η) * f (xof P_b innerC0 η) +
            innerQ η * (f (xof P_b innerC0 η) - innerTheta η)) -
          μ / (ν * P_b ^ 2) * f (xof P_b innerC0 η) := by
      simp only [g'', ← hqθ]; field_simp [hν0.ne', hP0.ne']; ring
    rw [he]
    have t1 : |a * xof P_b innerC0 η * f' (xof P_b innerC0 η) / (ν * P_b ^ 2)| ≤ 800 * a / P_b := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos ha, abs_of_nonneg hx0, abs_of_pos (by positivity : 0 < ν * P_b ^ 2)]
      have hf' := (hslope_bd η hη).1
      calc a * xof P_b innerC0 η * |f' (xof P_b innerC0 η)| / (ν * P_b ^ 2)
          ≤ a * 2 * (200 * P_b) / (ν * P_b ^ 2) :=
            div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hx_hi ha.le) hf'
              (abs_nonneg _) (by positivity)) (by positivity)
        _ = 400 * ν⁻¹ * (a / P_b) := by field_simp [hν0.ne', hP0.ne']; ring
        _ ≤ 400 * 2 * (a / P_b) := mul_le_mul_of_nonneg_right (by linarith only [hνi]) (by positivity)
        _ = 800 * a / P_b := by ring
    have t2 : |(exp (w (xof P_b innerC0 η)) / (ν * P_b ^ 2) - innerQ η) * f (xof P_b innerC0 η) +
        innerQ η * (f (xof P_b innerC0 η) - innerTheta η)| ≤ (3 / 2 + Z + 2 + δ) * δ := by
      calc _ ≤ |exp (w (xof P_b innerC0 η)) / (ν * P_b ^ 2) - innerQ η| * |f (xof P_b innerC0 η)| +
            innerQ η * |f (xof P_b innerC0 η) - innerTheta η| := by
            have := abs_add_le
              ((exp (w (xof P_b innerC0 η)) / (ν * P_b ^ 2) - innerQ η) * f (xof P_b innerC0 η))
              (innerQ η * (f (xof P_b innerC0 η) - innerTheta η))
            rwa [abs_mul, abs_mul, abs_of_pos hq_pos] at this
        _ ≤ δ * (Z + 2 + δ) + (1 / 2) * δ :=
            add_le_add (mul_le_mul hq_d hf_bd (abs_nonneg _) hδ0)
              (mul_le_mul hq_le hf_d (abs_nonneg _) (by norm_num))
        _ ≤ (3 / 2 + Z + 2 + δ) * δ := by nlinarith only [hδ0]
    have t3 : |μ / (ν * P_b ^ 2) * f (xof P_b innerC0 η)| ≤ 2 * (Z + 2 + δ) / P_b ^ 2 := by
      rw [abs_mul, abs_div, abs_of_nonneg hμ0, abs_of_pos (by positivity)]
      calc μ / (ν * P_b ^ 2) * |f (xof P_b innerC0 η)|
          ≤ 1 / (ν * P_b ^ 2) * (Z + 2 + δ) :=
            mul_le_mul (div_le_div_of_nonneg_right hμ1 (by positivity)) hf_bd (abs_nonneg _)
              (by positivity)
        _ = ν⁻¹ * ((Z + 2 + δ) / P_b ^ 2) := by field_simp [hν0.ne', hP0.ne']
        _ ≤ 2 * ((Z + 2 + δ) / P_b ^ 2) := mul_le_mul_of_nonneg_right hνi (by positivity)
        _ = 2 * (Z + 2 + δ) / P_b ^ 2 := by ring
    have h12 := (abs_add_le _ _).trans (add_le_add t1 t2)
    have h123 := (abs_sub _ _).trans (add_le_add h12 t3)
    simp only [M₂]; linarith only [h123]
  -- Interpolate `|g' η| ≤ 2 * δ + M₂` on `[-Z, Z]` using `deriv_bound_unit`
  have hg'_bd : ∀ η ∈ Icc (-Z) Z, |g' η| ≤ 2 * δ + M₂ := by
    intro η hη
    have hg0 : ∀ t, |t| ≤ Z + 1 → |g t| ≤ δ := fun t ht =>
      le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hprof t ht)
    rcases le_total η 0 with hη0 | h0η
    · have hsub : ∀ t ∈ Icc η (η + 1), |t| ≤ Z + 1 := fun t ht =>
        abs_le.mpr ⟨by linarith only [hη.1, ht.1], by linarith only [hη0, ht.2, hZ0]⟩
      exact deriv_bound_unit (a := η) (M₀ := δ) (M₂ := M₂)
        (fun t ht => hgd1 t (hsub t ht)) (fun t ht => hgd2 t (hsub t ht))
        (fun t ht => hg0 t (hsub t ht)) (fun t ht => hg''_bd t (hsub t ht))
        η ⟨le_rfl, by linarith⟩
    · have hsub : ∀ t ∈ Icc (η - 1) ((η - 1) + 1), |t| ≤ Z + 1 := fun t ht =>
        abs_le.mpr ⟨by linarith only [h0η, ht.1, hZ0], by linarith only [hη.2, ht.2]⟩
      exact deriv_bound_unit (a := η - 1) (M₀ := δ) (M₂ := M₂)
        (fun t ht => hgd1 t (hsub t ht)) (fun t ht => hgd2 t (hsub t ht))
        (fun t ht => hg0 t (hsub t ht)) (fun t ht => hg''_bd t (hsub t ht))
        η ⟨by linarith, by linarith⟩
  -- Integrate `s(η) = (w'(x(η)) + f'(x(η))) / P_b` from `0` to `η`
  set s : ℝ → ℝ := fun η => (w' (xof P_b innerC0 η) + f' (xof P_b innerC0 η)) / P_b
  set s' : ℝ → ℝ := fun η =>
    (a * xof P_b innerC0 η * w' (xof P_b innerC0 η) +
      a / ν * xof P_b innerC0 η * f' (xof P_b innerC0 η) +
      2 * a - μ / ν * f (xof P_b innerC0 η)) / P_b ^ 2
  set M_sum : ℝ := 1200 * a / P_b + 2 * a / P_b ^ 2 + 2 * (Z + 2 + δ) / P_b ^ 2
  have hsd : ∀ η ∈ Icc (-Z) Z, HasDerivAt s (s' η) η := by
    intro η hη
    have hη1 : |η| ≤ Z + 1 := abs_le.mpr ⟨by linarith only [hη.1], by linarith only [hη.2]⟩
    have hx0 : 0 ≤ xof P_b innerC0 η := by linarith only [(hx_bounds η hη1).1]
    have h1 := (((hode _ hx0).2.2.2.comp η (hxd η)).add ((hode _ hx0).2.1.comp η (hxd η))).div_const P_b
    refine h1.congr_deriv ?_
    simp only [s']; field_simp [hν0.ne', hP0.ne']; ring
  have hs'_bd : ∀ η ∈ Icc (-Z) Z, |s' η| ≤ M_sum := by
    intro η hη
    have hη1 : |η| ≤ Z + 1 := abs_le.mpr ⟨by linarith only [hη.1], by linarith only [hη.2]⟩
    obtain ⟨hx_lo, hx_hi, _⟩ := hx_bounds η hη1
    have hx0 : 0 ≤ xof P_b innerC0 η := by linarith only [hx_lo]
    have hθ_bd : innerTheta η ≤ Z + 2 := by
      have h1 := innerTheta_le_one_add_abs η; linarith only [h1, hη1]
    have hf_d : |f (xof P_b innerC0 η) - innerTheta η| ≤ δ :=
      le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hprof η hη1)
    have hf_bd : |f (xof P_b innerC0 η)| ≤ Z + 2 + δ := by
      have h1 : f (xof P_b innerC0 η) = innerTheta η + (f (xof P_b innerC0 η) - innerTheta η) := by ring
      rw [h1]
      exact (abs_add_le _ _).trans (by rw [abs_of_pos (innerTheta_pos η)]; linarith only [hθ_bd, hf_d])
    obtain ⟨hf', hw'⟩ := hslope_bd η hη1
    have he : s' η =
        a * xof P_b innerC0 η * w' (xof P_b innerC0 η) / P_b ^ 2 +
        a * xof P_b innerC0 η * f' (xof P_b innerC0 η) / (ν * P_b ^ 2) +
        2 * a / P_b ^ 2 - μ / (ν * P_b ^ 2) * f (xof P_b innerC0 η) := by
      simp only [s']; field_simp [hν0.ne', hP0.ne']
    rw [he]
    have u1 : |a * xof P_b innerC0 η * w' (xof P_b innerC0 η) / P_b ^ 2| ≤ 400 * a / P_b := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos ha, abs_of_nonneg hx0, abs_of_pos (sq_pos_of_pos hP0)]
      calc a * xof P_b innerC0 η * |w' (xof P_b innerC0 η)| / P_b ^ 2
          ≤ a * 2 * (200 * P_b) / P_b ^ 2 :=
            div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hx_hi ha.le) hw'
              (abs_nonneg _) (by positivity)) (sq_nonneg _)
        _ = 400 * a / P_b := by field_simp [hP0.ne']; ring
    have u2 : |a * xof P_b innerC0 η * f' (xof P_b innerC0 η) / (ν * P_b ^ 2)| ≤ 800 * a / P_b := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos ha, abs_of_nonneg hx0, abs_of_pos (by positivity : 0 < ν * P_b ^ 2)]
      calc a * xof P_b innerC0 η * |f' (xof P_b innerC0 η)| / (ν * P_b ^ 2)
          ≤ a * 2 * (200 * P_b) / (ν * P_b ^ 2) :=
            div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hx_hi ha.le) hf'
              (abs_nonneg _) (by positivity)) (by positivity)
        _ = 400 * ν⁻¹ * (a / P_b) := by field_simp [hν0.ne', hP0.ne']; ring
        _ ≤ 400 * 2 * (a / P_b) := mul_le_mul_of_nonneg_right (by linarith only [hνi]) (by positivity)
        _ = 800 * a / P_b := by ring
    have u3 : |2 * a / P_b ^ 2| = 2 * a / P_b ^ 2 := abs_of_pos (by positivity)
    have u4 : |μ / (ν * P_b ^ 2) * f (xof P_b innerC0 η)| ≤ 2 * (Z + 2 + δ) / P_b ^ 2 := by
      rw [abs_mul, abs_div, abs_of_nonneg hμ0, abs_of_pos (by positivity)]
      calc μ / (ν * P_b ^ 2) * |f (xof P_b innerC0 η)|
          ≤ 1 / (ν * P_b ^ 2) * (Z + 2 + δ) :=
            mul_le_mul (div_le_div_of_nonneg_right hμ1 (by positivity)) hf_bd (abs_nonneg _)
              (by positivity)
        _ = ν⁻¹ * ((Z + 2 + δ) / P_b ^ 2) := by field_simp [hν0.ne', hP0.ne']
        _ ≤ 2 * ((Z + 2 + δ) / P_b ^ 2) := mul_le_mul_of_nonneg_right hνi (by positivity)
        _ = 2 * (Z + 2 + δ) / P_b ^ 2 := by ring
    have h12 := (abs_add_le _ _).trans (add_le_add u1 u2)
    have h123 := (abs_add_le _ _).trans (add_le_add h12 u3.le)
    have h1234 := (abs_sub _ _).trans (add_le_add h123 u4)
    have h400_800 : 400 * a / P_b + 800 * a / P_b = 1200 * a / P_b := by ring
    simp only [M_sum]; linarith only [h1234, h400_800]
  have hs_bd : ∀ η ∈ Icc (-Z) Z, |s η| ≤ δ0 + Z * M_sum := by
    intro η hη
    have h0m : (0 : ℝ) ∈ Icc (-Z) Z := ⟨by linarith only [hZ0], hZ0⟩
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := s) (f' := s')
      (s := Icc (-Z) Z) (C := M_sum) (fun t ht => (hsd t ht).hasDerivWithinAt)
      (fun t ht => by rw [Real.norm_eq_abs]; exact hs'_bd t ht) (convex_Icc (-Z) Z) h0m hη
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at hmv
    have hηZ : |η| ≤ Z := abs_le.mpr hη
    have hs0 : |s 0| ≤ δ0 := by
      have he : s 0 = w' (xof P_b innerC0 0) / P_b + f' (xof P_b innerC0 0) / P_b := by
        simp only [s]; ring
      rwa [he]
    have hM0 : 0 ≤ M_sum := by simp only [M_sum]; positivity
    have hdiff : |s η - s 0| ≤ Z * M_sum := by
      calc |s η - s 0| ≤ M_sum * |η| := hmv
        _ ≤ M_sum * Z := mul_le_mul_of_nonneg_left hηZ hM0
        _ = Z * M_sum := mul_comm _ _
    have htri : |s η| - |s 0| ≤ |s η - s 0| := abs_sub_abs_le_abs_sub (s η) (s 0)
    linarith only [htri, hs0, hdiff]
  -- Combine `|g' η|`, `|s η|`, and `|x - 1| ≤ (Z + 2) / P_b`
  dsimp only
  intro η hη
  have hηZ : |η| ≤ Z := abs_le.mpr hη
  have hη1 : |η| ≤ Z + 1 := by linarith only [hηZ]
  obtain ⟨_, _, hxm1⟩ := hx_bounds η hη1
  obtain ⟨hf', hw'⟩ := hslope_bd η hη1
  have hxm1Z : |xof P_b innerC0 η - 1| ≤ (Z + 2) / P_b :=
    hxm1.trans (div_le_div_of_nonneg_right (by linarith only [hηZ]) hP0.le)
  have hxf_err : |(xof P_b innerC0 η - 1) * (f' (xof P_b innerC0 η) / P_b)| ≤ 200 * (Z + 2) / P_b := by
    rw [abs_mul, abs_div, abs_of_pos hP0]
    have hfp : |f' (xof P_b innerC0 η)| / P_b ≤ 200 := by
      rw [div_le_iff₀ hP0]; linarith only [hf']
    calc |xof P_b innerC0 η - 1| * (|f' (xof P_b innerC0 η)| / P_b)
        ≤ ((Z + 2) / P_b) * 200 := mul_le_mul hxm1Z hfp (by positivity) (by positivity)
      _ = 200 * (Z + 2) / P_b := by ring
  have hxw_err : |(xof P_b innerC0 η - 1) * (w' (xof P_b innerC0 η) / P_b)| ≤ 200 * (Z + 2) / P_b := by
    rw [abs_mul, abs_div, abs_of_pos hP0]
    have hwp : |w' (xof P_b innerC0 η)| / P_b ≤ 200 := by
      rw [div_le_iff₀ hP0]; linarith only [hw']
    calc |xof P_b innerC0 η - 1| * (|w' (xof P_b innerC0 η)| / P_b)
        ≤ ((Z + 2) / P_b) * 200 := mul_le_mul hxm1Z hwp (by positivity) (by positivity)
      _ = 200 * (Z + 2) / P_b := by ring
  constructor
  · have he : -(xof P_b innerC0 η * f' (xof P_b innerC0 η)) / P_b - (-fundY1 η) =
        -g' η - (xof P_b innerC0 η - 1) * (f' (xof P_b innerC0 η) / P_b) := by
      simp only [g']; ring
    rw [he]
    have h1 := abs_sub (-g' η) ((xof P_b innerC0 η - 1) * (f' (xof P_b innerC0 η) / P_b))
    rw [abs_neg] at h1
    linarith only [h1, hg'_bd η hη, hxf_err]
  · have he : (-(xof P_b innerC0 η * w' (xof P_b innerC0 η)) - 2) / P_b - fundY1 η =
        (g' η - s η) - (xof P_b innerC0 η - 1) * (w' (xof P_b innerC0 η) / P_b) - 2 / P_b := by
      simp only [g', s]; ring
    rw [he]
    have h1 := abs_sub ((g' η - s η) - (xof P_b innerC0 η - 1) * (w' (xof P_b innerC0 η) / P_b)) (2 / P_b)
    have h2 := abs_sub (g' η - s η) ((xof P_b innerC0 η - 1) * (w' (xof P_b innerC0 η) / P_b))
    have h3 := abs_sub (g' η) (s η)
    rw [abs_of_pos (by positivity : 0 < 2 / P_b)] at h1
    linarith only [h1, h2, h3, hg'_bd η hη, hs_bd η hη, hxw_err]

end RefColProperties

section PinColumnAt

/-! ### Section 3: Scale alignment, cold thermal derivative bound, 3-region `SE` norm, and opaque-`a` pinned column theorem -/

private lemma ouW_eq_gw' (a x : ℝ) : ouW a x = gw a x := by
  unfold ouW gw; congr 1; ring

private lemma integral_gw_Ioi_le_three {a : ℝ} (ha1 : 1 ≤ a) :
    IntegrableOn (gw a) (Ioi (0 : ℝ)) ∧ ∫ x in Ioi (0 : ℝ), gw a x ≤ 3 := by
  have ha0 : 0 < a := by linarith only [ha1]
  have htail := gw_poly_tail_le (d := a) (x := 1) (q := 0) ha0 one_pos (by nlinarith only [ha1])
  have h1 : IntegrableOn (gw a) (Ioc (0 : ℝ) 1) :=
    (continuous_gw a).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h2 : IntegrableOn (gw a) (Ioi (1 : ℝ)) := by
    refine htail.1.congr_fun (fun x hx => ?_) measurableSet_Ioi
    simp only [rpow_zero, mul_one]
  have hu : Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) = Ioi (0 : ℝ) := Ioc_union_Ioi_eq_Ioi zero_le_one
  have hI : IntegrableOn (gw a) (Ioi (0 : ℝ)) := by rw [← hu]; exact h1.union h2
  refine ⟨hI, ?_⟩
  rw [← hu, setIntegral_union (Ioc_disjoint_Ioi_same) measurableSet_Ioi h1 h2]
  have hI1 : ∫ x in Ioc (0 : ℝ) 1, gw a x ≤ 1 := by
    have hle : ∫ x in Ioc (0 : ℝ) 1, gw a x ≤ ∫ _ in Ioc (0 : ℝ) 1, (1 : ℝ) :=
      setIntegral_mono_on h1 (integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
        measurableSet_Ioc fun x _ => by
        unfold gw; exact exp_le_one_iff.mpr (by nlinarith only [ha0, sq_nonneg x])
    simpa using hle
  have hI2 : ∫ x in Ioi (1 : ℝ), gw a x ≤ 2 := by
    have hcongr : ∫ x in Ioi (1 : ℝ), gw a x = ∫ x in Ioi (1 : ℝ), gw a x * (1 + x) ^ (0 : ℝ) :=
      setIntegral_congr_fun measurableSet_Ioi fun x _ => by simp only [rpow_zero, mul_one]
    rw [hcongr]
    refine htail.2.trans ?_
    rw [rpow_zero, mul_one, mul_one]
    have hg1 : gw a 1 ≤ 1 := by unfold gw; exact exp_le_one_iff.mpr (by linarith only [ha0])
    have ha2 : 2 / a ≤ 2 := by rw [div_le_iff₀ ha0]; linarith only [ha1]
    nlinarith only [hg1, ha2, gw_pos a 1]
  linarith only [hI1, hI2]

set_option maxHeartbeats 1200000 in
/-- **Scale alignment `|Ps - P_an| ≤ 9 (Cq + C_an) a^6`**: aligns the `DirectHyp` scale `Ps`
with the analytic maximum scale `P_an = √(2 exp (w ξm) / ν)` by comparing `hDir.hH2` and
`profile_hyp_H`'s `(H2)` at `η_s = -50 log Ps`. -/
theorem scale_align_Ps_Pan_at {a ν μ Ps Cq C_an ξm : ℝ}
    {E F f f' w : ℝ → ℝ}
    (hDir : DirectHyp a ν μ Ps innerC0 Cq E F f f')
    (hCq0 : 0 ≤ Cq) (hCan0 : 0 ≤ C_an)
    (hξm : 0 ≤ ξm) (hmax : ∀ x ≥ 0, w x ≤ w ξm) (hEw : ∀ x ≥ 0, E x = exp (w x))
    (hPan1000 : 1000 ≤ √(2 * exp (w ξm) / ν))
    (hCq_small : Cq * a ^ 6 / Ps ≤ 1 / 12)
    (hH2_an : ∀ η, |η| ≤ 100 * log (√(2 * exp (w ξm) / ν)) →
      |exp (w (1 + (η - innerC0) / √(2 * exp (w ξm) / ν))) /
          (ν * √(2 * exp (w ξm) / ν) ^ 2) - innerQ η| +
        |f (1 + (η - innerC0) / √(2 * exp (w ξm) / ν)) - innerTheta η| ≤
        C_an * a ^ 6 / √(2 * exp (w ξm) / ν) * (1 + |η|)) :
    let P_an := √(2 * exp (w ξm) / ν)
    P_an ≤ Ps ∧ Ps ≤ 3 * P_an ∧ |Ps - P_an| ≤ 9 * (Cq + C_an) * a ^ 6 := by
  let P_an : ℝ := √(2 * exp (w ξm) / ν)
  have ha0 : 0 < a := by linarith only [hDir.ha]
  have hν0 : 0 < ν := by linarith only [hDir.hν1]
  have hPs_big : 160801 ≤ Ps := P_large hDir.ha hDir.hPa.1
  have hPs0 : 0 < Ps := by linarith only [hPs_big]
  have hPan0 : 0 < P_an := by linarith only [hPan1000]
  have hPan_sq : P_an ^ 2 = 2 * exp (w ξm) / ν := Real.sq_sqrt (by positivity)
  have hEw_max : exp (w ξm) = ν * P_an ^ 2 / 2 := by
    have := hPan_sq; field_simp [hν0.ne'] at this ⊢; linarith only [this]
  -- Step 1: `P_an ≤ Ps`
  have hPan_le_Ps : P_an ≤ Ps := by
    have h1 : exp (w ξm) ≤ ν * Ps ^ 2 / 2 := by rw [← hEw ξm hξm]; exact (hDir.hE ξm hξm).2
    have h2 : P_an ^ 2 ≤ Ps ^ 2 := by
      rw [hPan_sq, div_le_iff₀ hν0]; linarith only [h1]
    nlinarith only [h2, hPan0, hPs0]
  -- Step 2: `Ps ≤ 3 * P_an` via `η = 0`
  have hc0 := innerC0_bounds
  have hlogPs10 : 10 ≤ log Ps := by
    rw [Real.le_log_iff_exp_le hPs0]
    have he1 : exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith only [this]
    calc exp (10 : ℝ) = exp 1 ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 3 ^ 10 := pow_le_pow_left₀ (exp_pos 1).le he1 10
      _ ≤ Ps := by norm_num; linarith only [hPs_big]
  have hPs_le_3Pan : Ps ≤ 3 * P_an := by
    set x₀ := 1 + (0 - innerC0) / Ps
    have hx₀0 : 0 ≤ x₀ := by
      have : -innerC0 / Ps ≥ -(1 : ℝ) := by rw [ge_iff_le, le_div_iff₀ hPs0]; linarith only [hc0.2, hPs_big]
      simp only [x₀, zero_sub]; linarith only [this]
    have h0 := hDir.hH2 0 (by rw [abs_zero]; positivity)
    rw [abs_zero, add_zero, mul_one] at h0
    have hq0_err : |E x₀ / (ν * Ps ^ 2) - innerQ 0| ≤ 1 / 12 :=
      (le_trans (le_add_of_nonneg_right (abs_nonneg _)) h0).trans hCq_small
    have hq0_lo : (1 / 6 : ℝ) ≤ innerQ 0 := by
      unfold innerQ; rw [innerTheta_zero, exp_neg]
      have he1 : exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith only [this]
      have hinv : (1 / 3 : ℝ) ≤ (exp 1)⁻¹ := by
        rw [one_div]; exact inv_anti₀ (exp_pos 1) he1
      linarith only [hinv]
    have hEx0_lo : (1 / 12 : ℝ) ≤ E x₀ / (ν * Ps ^ 2) := by
      have := (abs_le.mp hq0_err).1; linarith only [this, hq0_lo]
    have hEx0_hi : E x₀ ≤ ν * P_an ^ 2 / 2 := by
      rw [hEw x₀ hx₀0, ← hEw_max]; exact exp_le_exp.mpr (hmax x₀ hx₀0)
    have hrat : (1 / 12 : ℝ) ≤ P_an ^ 2 / (2 * Ps ^ 2) := by
      calc (1 / 12 : ℝ) ≤ E x₀ / (ν * Ps ^ 2) := hEx0_lo
        _ ≤ (ν * P_an ^ 2 / 2) / (ν * Ps ^ 2) := div_le_div_of_nonneg_right hEx0_hi (by positivity)
        _ = P_an ^ 2 / (2 * Ps ^ 2) := by field_simp [hν0.ne', hPs0.ne']
    rw [le_div_iff₀ (by positivity)] at hrat
    nlinarith only [hrat, hPs0, hPan0]
  -- Step 3: Compare `f x` at `ηs = -50 log Ps`
  refine ⟨hPan_le_Ps, hPs_le_3Pan, ?_⟩
  set ηs : ℝ := -(50 * log Ps)
  set x : ℝ := 1 + (ηs - innerC0) / Ps
  set ηa : ℝ := innerC0 + (P_an / Ps) * (ηs - innerC0)
  have hx_eq : 1 + (ηa - innerC0) / P_an = x := by
    simp only [x, ηa]; field_simp [hPan0.ne', hPs0.ne']; ring
  have hrat_lo : (1 / 3 : ℝ) ≤ P_an / Ps := by
    rw [le_div_iff₀ hPs0]; linarith only [hPs_le_3Pan]
  have hrat_hi : P_an / Ps ≤ 1 := (div_le_one hPs0).mpr hPan_le_Ps
  have hηs_le0 : ηs ≤ 0 := by simp only [ηs]; linarith only [hlogPs10]
  have hηa_le0 : ηa ≤ 0 := by
    have h1 : ηs - innerC0 ≤ -48 * log Ps := by simp only [ηs]; linarith only [hc0.1, hlogPs10]
    have h2 : (P_an / Ps) * (ηs - innerC0) ≤ (1 / 3) * (-48 * log Ps) := by
      nlinarith only [h1, hrat_lo, hlogPs10]
    simp only [ηa]; linarith only [h2, hc0.2, hlogPs10]
  have hηa_abs : |ηa| ≤ 50 * log Ps + 3 := by
    rw [abs_of_nonpos hηa_le0]
    have h1 : 0 ≤ -(ηs - innerC0) := by simp only [ηs]; linarith only [hc0.1, hlogPs10]
    have h2 : (P_an / Ps) * (-(ηs - innerC0)) ≤ 1 * (-(ηs - innerC0)) :=
      mul_le_mul_of_nonneg_right hrat_hi h1
    simp only [ηa, ηs] at h2 ⊢; linarith only [h2, hc0.1, hc0.2]
  have hlogPan6 : 6 ≤ log P_an := by
    rw [Real.le_log_iff_exp_le hPan0]
    have he1 : exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith only [this]
    calc exp (6 : ℝ) = exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 3 ^ 6 := pow_le_pow_left₀ (exp_pos 1).le he1 6
      _ ≤ P_an := by norm_num; linarith only [hPan1000]
  have hlogPs_le : log Ps ≤ log P_an + 2 := by
    have h1 : log Ps ≤ log (3 * P_an) := Real.log_le_log hPs0 hPs_le_3Pan
    rw [Real.log_mul (by norm_num) hPan0.ne'] at h1
    have h3 : log 3 ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have he1 : 2 ≤ exp 1 := by have := Real.exp_one_gt_d9; linarith only [this]
      calc (3 : ℝ) ≤ 2 ^ 2 := by norm_num
        _ ≤ exp 1 ^ 2 := pow_le_pow_left₀ (by norm_num) he1 2
        _ = exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    linarith only [h1, h3]
  have hηa_mem : |ηa| ≤ 100 * log P_an := by linarith only [hηa_abs, hlogPs_le, hlogPan6]
  have hηs_mem : |ηs| ≤ 100 * log Ps := by
    simp only [ηs, abs_neg, abs_of_pos (by linarith only [hlogPs10] : 0 < 50 * log Ps)]
    linarith only [hlogPs10]
  have hf_s : |f x - innerTheta ηs| ≤ Cq * a ^ 6 / P_an * (51 * log Ps) := by
    have h1 := le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hDir.hH2 ηs hηs_mem)
    have h2 : |ηs| = 50 * log Ps := by
      simp only [ηs, abs_neg, abs_of_pos (by linarith only [hlogPs10] : 0 < 50 * log Ps)]
    rw [h2] at h1
    refine h1.trans (mul_le_mul (div_le_div_of_nonneg_left (by positivity) hPan0 hPan_le_Ps)
      (by linarith only [hlogPs10]) (by positivity) (by positivity))
  have hf_a : |f x - innerTheta ηa| ≤ C_an * a ^ 6 / P_an * (51 * log Ps) := by
    have h1 := le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hH2_an ηa hηa_mem)
    rw [hx_eq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith only [hηa_abs, hlogPs10]) (by positivity))
  have hθ_diff : (1 / 2 : ℝ) * |ηs - ηa| ≤ (Cq + C_an) * a ^ 6 / P_an * (51 * log Ps) := by
    have h1 := innerTheta_sub_ge_half hηs_le0 hηa_le0
    have h2 : |innerTheta ηs - innerTheta ηa| ≤ |f x - innerTheta ηs| + |f x - innerTheta ηa| := by
      have he : innerTheta ηs - innerTheta ηa = -(f x - innerTheta ηs) + (f x - innerTheta ηa) := by ring
      rw [he]; exact (abs_add_le _ _).trans (by rw [abs_neg])
    have hsum_eq : Cq * a ^ 6 / P_an * (51 * log Ps) + C_an * a ^ 6 / P_an * (51 * log Ps) =
        (Cq + C_an) * a ^ 6 / P_an * (51 * log Ps) := by ring
    linarith only [h1, h2, hf_s, hf_a, hsum_eq]
  have hη_diff : ((Ps - P_an) / Ps) * (49 * log Ps) ≤ |ηs - ηa| := by
    have he : ηa - ηs = ((Ps - P_an) / Ps) * (50 * log Ps + innerC0) := by
      simp only [ηa, ηs]; field_simp [hPs0.ne']; ring
    have hnn : 0 ≤ ηa - ηs := by
      rw [he]; exact mul_nonneg (div_nonneg (by linarith only [hPan_le_Ps]) hPs0.le)
        (by linarith only [hc0.1, hlogPs10])
    rw [abs_sub_comm, abs_of_nonneg hnn, he]
    exact mul_le_mul_of_nonneg_left (by linarith only [hc0.1, hlogPs10])
      (div_nonneg (by linarith only [hPan_le_Ps]) hPs0.le)
  have hlog0 : 0 < log Ps := by linarith only [hlogPs10]
  have hdiv : (Ps - P_an) / Ps ≤ 3 * (Cq + C_an) * a ^ 6 / P_an := by
    have h1 : (49 / 2) * ((Ps - P_an) / Ps) * log Ps ≤ 51 * ((Cq + C_an) * a ^ 6 / P_an) * log Ps := by
      linarith only [hθ_diff, hη_diff]
    have h2 : (49 / 2) * ((Ps - P_an) / Ps) ≤ 51 * ((Cq + C_an) * a ^ 6 / P_an) :=
      le_of_mul_le_mul_right h1 hlog0
    have hnn : 0 ≤ (Cq + C_an) * a ^ 6 / P_an := by positivity
    have h3eq : 3 * ((Cq + C_an) * a ^ 6 / P_an) = 3 * (Cq + C_an) * a ^ 6 / P_an := by ring
    linarith only [h2, hnn, h3eq]
  rw [abs_of_nonneg (by linarith only [hPan_le_Ps])]
  calc Ps - P_an = ((Ps - P_an) / Ps) * Ps := by field_simp [hPs0.ne']
    _ ≤ (3 * (Cq + C_an) * a ^ 6 / P_an) * (3 * P_an) :=
        mul_le_mul hdiv hPs_le_3Pan hPs0.le (by positivity)
    _ = 9 * (Cq + C_an) * a ^ 6 := by field_simp [hPan0.ne']; ring

set_option maxHeartbeats 1200000 in
/-- **Cold thermal derivative bound** on `[0, x_c]` (`x_c = stripX Ps (-100 log Ps)`):
integrating `(gw a t * v'(t))' = gw a t * ((lam - ν⁻¹ F) v - ν⁻¹ E u)` from `0` using AM-GM
`gw a t * |g t| ≤ (N_col / 2) gw a t + (1 / (2 N_col)) gw a t * |g t|^2` gives
`|v'(x)| ≤ 120 * (4 * C_lam + 2) * N_col` on `[0, x_c]`. -/
lemma cold_temp_deriv_bound_at {a ν μ Ps Cq lam N_col C_lam : ℝ}
    {Pr : CoupledProfile} {f f' : ℝ → ℝ}
    (ha : 0 < a) (ha800 : 800 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hDir : DirectHyp a ν μ Ps innerC0 Cq Pr.E Pr.F f f')
    (_hPr_μ : Pr.μ = μ) (hPEc : Continuous Pr.E) (hPFc : Continuous Pr.F)
    (hCq0 : 0 ≤ Cq) (hNcol0 : 0 < N_col) (hClam0 : 0 ≤ C_lam)
    (hlamP : |lam| ≤ C_lam / Ps) (hCq_small : 6 * Cq * Ps ^ (-(96 : ℝ)) ≤ 1)
    (φ : (ouDomain ha).prod (ouDomain ha))
    (heig : coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
      (Pr.Rm (ν := ν) (by linarith)) φ = (lam : ℂ) • (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (hstar : star (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = φ)
    (hφ_norm : ‖(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ ≤ N_col) :
    ∀ x ∈ Icc (0 : ℝ) (stripX Ps (-(100 * log Ps))),
      ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤
        120 * (4 * C_lam + 2) * N_col := by
  have ha1 : 1 ≤ a := by linarith only [ha800]
  have hν0 : 0 < ν := by linarith only [hν1]
  have hνi : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith only [hν1]
  have hPs_big : 160801 ≤ Ps := P_large hDir.ha hDir.hPa.1
  have hPs0 : 0 < Ps := by linarith only [hPs_big]
  have hP1 : 1 ≤ Ps := by linarith only [hPs_big]
  set x_c : ℝ := stripX Ps (-(100 * log Ps))
  have hxc0 : 0 ≤ x_c := (xi_minus_facts hDir).1
  have hxc1 : x_c ≤ 1 := (xi_minus_le_one hDir).1
  set w1 : ouDomain ha := ⟨(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1, (Submodule.mem_prod.mp φ.2).1⟩
  set w2 : ouDomain ha := ⟨(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2, (Submodule.mem_prod.mp φ.2).2⟩
  have hst1 : star (w1 : Lp ℂ 2 (ouMeasure a)) = (w1 : Lp ℂ 2 (ouMeasure a)) := congrArg Prod.fst hstar
  have hst2 : star (w2 : Lp ℂ 2 (ouMeasure a)) = (w2 : Lp ℂ 2 (ouMeasure a)) := congrArg Prod.snd hstar
  obtain ⟨h1_0, h1_d⟩ := ouRep_re_of_star ha w1 hst1
  obtain ⟨h2_0, h2_d⟩ := ouRep_re_of_star ha w2 hst2
  obtain ⟨-, hode_v⟩ := real_coupled_ode Pr ha hν1 hν2.le hPEc hPFc φ hstar heig
  set u : ℝ → ℝ := fun x => (ouRep ha (w1 : Lp ℂ 2 (ouMeasure a)) x).re
  set v : ℝ → ℝ := fun x => (ouRep ha (w2 : Lp ℂ 2 (ouMeasure a)) x).re
  set v' : ℝ → ℝ := fun x => (ouRepD ha (w2 : Lp ℂ 2 (ouMeasure a)) x).re
  have huc : ContinuousOn u (Ici 0) :=
    Complex.continuous_re.comp_continuousOn (ouRep_spec ha (mem_formDomain_of_ouDomain ha w1)).1
  have hvc : ContinuousOn v (Ici 0) :=
    Complex.continuous_re.comp_continuousOn (ouRep_spec ha (mem_formDomain_of_ouDomain ha w2)).1
  have hv'c : ContinuousOn v' (Ici 0) :=
    Complex.continuous_re.comp_continuousOn (ouRep_domain ha w2).1
  have hv'0 : v' 0 = 0 := by
    have h0 := (ouRep_domain ha w2).2.1
    simp only [v', h0, Complex.zero_re]
  -- L¹(gw a) bound on `|u|` and `|v|` via AM-GM + `integral_gw_Ioi_le_three`
  obtain ⟨hgw_I, hgw_3⟩ := integral_gw_Ioi_le_three ha1
  have hL1_comp : ∀ (g : ouDomain ha) (hst : star (g : Lp ℂ 2 (ouMeasure a)) = g)
      (hgn : ‖(g : Lp ℂ 2 (ouMeasure a))‖ ≤ N_col),
      ∀ x ∈ Icc 0 x_c,
        ∫ t in (0 : ℝ)..x, gw a t * |(ouRep ha (g : Lp ℂ 2 (ouMeasure a)) t).re| ≤ 2 * N_col := by
    intro g hst hgn x hx
    have hre := (ouRep_re_of_star ha g hst).1
    have hgc : ContinuousOn (fun t => (ouRep ha (g : Lp ℂ 2 (ouMeasure a)) t).re) (Ici 0) :=
      Complex.continuous_re.comp_continuousOn (ouRep_spec ha (mem_formDomain_of_ouDomain ha g)).1
    have hg_sq_eq : IntegrableOn (fun t => gw a t * |(ouRep ha (g : Lp ℂ 2 (ouMeasure a)) t).re| ^ 2) (Ioi 0) ∧
        ∫ t in Ioi (0 : ℝ), gw a t * |(ouRep ha (g : Lp ℂ 2 (ouMeasure a)) t).re| ^ 2 =
          ‖(g : Lp ℂ 2 (ouMeasure a))‖ ^ 2 := by
      have hm := Lp.memLp (g : Lp ℂ 2 (ouMeasure a))
      have hsq_I := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
      have hae : (fun t => ‖((g : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) t‖ ^ 2) =ᵐ[ouMeasure a]
          fun t => |(ouRep ha (g : Lp ℂ 2 (ouMeasure a)) t).re| ^ 2 := by
        have hpos_ae : ∀ᵐ t ∂(ouMeasure a), 0 < t := by
          unfold ouMeasure; exact (withDensity_absolutelyContinuous _ _) (ae_restrict_mem measurableSet_Ioi)
        filter_upwards [(ouRep_spec ha (mem_formDomain_of_ouDomain ha g)).2.1, hpos_ae] with t ht h0
        rw [ht, (hre t h0.le).2]
      have hI' : Integrable (fun t => |(ouRep ha (g : Lp ℂ 2 (ouMeasure a)) t).re| ^ 2) (ouMeasure a) :=
        hsq_I.congr hae
      have hI_gw : IntegrableOn (fun t => gw a t * |(ouRep ha (g : Lp ℂ 2 (ouMeasure a)) t).re| ^ 2) (Ioi 0) := by
        unfold ouMeasure at hI'
        rw [integrable_withDensity_iff (measurable_ouDensity a)
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hI'
        refine IntegrableOn.congr_fun hI' (fun t _ => ?_) measurableSet_Ioi
        rw [ENNReal.toReal_ofReal (ouW_pos a t).le, ouW_eq_gw', mul_comm]
      refine ⟨hI_gw, ?_⟩
      rw [norm_sq_eq_integral, integral_congr_ae hae, integral_ouMeasure a]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      rw [ouW_eq_gw', smul_eq_mul]
    rw [intervalIntegral.integral_of_le hx.1]
    have hdom_I : IntegrableOn (fun t => (N_col / 2) * gw a t +
        (1 / (2 * N_col)) * (gw a t * |(ouRep ha (g : Lp ℂ 2 (ouMeasure a)) t).re| ^ 2)) (Ioi 0) :=
      (hgw_I.const_mul _).add (hg_sq_eq.1.const_mul _)
    have hpt : ∀ t ∈ Ioc 0 x, gw a t * |(ouRep ha (g : Lp ℂ 2 (ouMeasure a)) t).re| ≤
        (N_col / 2) * gw a t +
          (1 / (2 * N_col)) * (gw a t * |(ouRep ha (g : Lp ℂ 2 (ouMeasure a)) t).re| ^ 2) := fun t _ => by
      have hsq : 0 ≤ (N_col - |(ouRep ha (g : Lp ℂ 2 (ouMeasure a)) t).re|) ^ 2 := sq_nonneg _
      have h2 : |(ouRep ha (g : Lp ℂ 2 (ouMeasure a)) t).re| ≤
          N_col / 2 + |(ouRep ha (g : Lp ℂ 2 (ouMeasure a)) t).re| ^ 2 / (2 * N_col) := by
        have h3 := mul_le_mul_of_nonneg_right (by linarith only [hsq] :
            2 * N_col * |(ouRep ha (g : Lp ℂ 2 (ouMeasure a)) t).re| ≤
              N_col ^ 2 + |(ouRep ha (g : Lp ℂ 2 (ouMeasure a)) t).re| ^ 2)
          (by positivity : 0 ≤ (2 * N_col)⁻¹)
        field_simp [hNcol0.ne'] at h3 ⊢; linarith only [h3]
      calc gw a t * |(ouRep ha (g : Lp ℂ 2 (ouMeasure a)) t).re|
          ≤ gw a t * (N_col / 2 + |(ouRep ha (g : Lp ℂ 2 (ouMeasure a)) t).re| ^ 2 / (2 * N_col)) :=
            mul_le_mul_of_nonneg_left h2 (gw_pos a t).le
        _ = (N_col / 2) * gw a t +
              (1 / (2 * N_col)) * (gw a t * |(ouRep ha (g : Lp ℂ 2 (ouMeasure a)) t).re| ^ 2) := by ring
    have hI_lhs : IntegrableOn (fun t => gw a t * |(ouRep ha (g : Lp ℂ 2 (ouMeasure a)) t).re|) (Ioc 0 x) :=
      (((continuous_gw a).continuousOn.mul hgc.abs).mono (t := Icc 0 x) fun _ ht => ht.1).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    calc ∫ t in Ioc 0 x, gw a t * |(ouRep ha (g : Lp ℂ 2 (ouMeasure a)) t).re|
        ≤ ∫ t in Ioc 0 x, ((N_col / 2) * gw a t +
            (1 / (2 * N_col)) * (gw a t * |(ouRep ha (g : Lp ℂ 2 (ouMeasure a)) t).re| ^ 2)) :=
          setIntegral_mono_on hI_lhs (hdom_I.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc hpt
      _ ≤ ∫ t in Ioi 0, ((N_col / 2) * gw a t +
            (1 / (2 * N_col)) * (gw a t * |(ouRep ha (g : Lp ℂ 2 (ouMeasure a)) t).re| ^ 2)) :=
          setIntegral_mono_set hdom_I (Eventually.of_forall fun t => by
            have := gw_pos a t; positivity) (ae_of_all _ Ioc_subset_Ioi_self)
      _ = (N_col / 2) * (∫ t in Ioi 0, gw a t) +
            (1 / (2 * N_col)) * (∫ t in Ioi 0, gw a t * |(ouRep ha (g : Lp ℂ 2 (ouMeasure a)) t).re| ^ 2) := by
          rw [integral_add (hgw_I.const_mul _) (hg_sq_eq.1.const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ (N_col / 2) * 3 + (1 / (2 * N_col)) * N_col ^ 2 := by
          rw [hg_sq_eq.2]
          exact add_le_add (mul_le_mul_of_nonneg_left hgw_3 (by positivity))
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hgn 2) (by positivity))
      _ = 2 * N_col := by field_simp [hNcol0.ne']; ring
  -- Integrate `(gw a t * v' t)' = gw a t * ((lam - ν⁻¹ F t) v t - ν⁻¹ E t u t)` on `[0, x]`
  have hfn_norm1 : ‖(w1 : Lp ℂ 2 (ouMeasure a))‖ ≤ N_col := (norm_fst_le _).trans hφ_norm
  have hfn_norm2 : ‖(w2 : Lp ℂ 2 (ouMeasure a))‖ ≤ N_col := (norm_snd_le _).trans hφ_norm
  have hE_cold : ∀ t ∈ Icc 0 x_c, Pr.E t ≤ Cq * Ps ^ (-(98 : ℝ)) := fun t ht => by
    have h1 := hDir.hH4 t ht
    rw [exp_neg_mul_log_eq_rpow hPs0] at h1
    have hP98 : Ps ^ 2 * Ps ^ (-(100 : ℝ)) = Ps ^ (-(98 : ℝ)) := by
      rw [← rpow_natCast Ps 2, ← rpow_add hPs0]; congr 1; push_cast; ring
    exact h1.trans_eq (by rw [mul_assoc, hP98])
  have hF_cold : ∀ t ∈ Icc 0 x_c, Pr.F t ≤ Cq * Ps ^ (-(97 : ℝ)) := fun t ht => by
    have hE0 := (hDir.hE t ht.1).1
    have hf_le : f t ≤ Ps := (hDir.hfcold t ht).trans hDir.hf0
    have hP97 : Ps ^ (-(98 : ℝ)) * Ps = Ps ^ (-(97 : ℝ)) := by
      conv_lhs => arg 2; rw [← rpow_one Ps]
      rw [← rpow_add hPs0]; congr 1; ring
    rw [hDir.hF t ht.1]
    calc Pr.E t * f t ≤ (Cq * Ps ^ (-(98 : ℝ))) * Ps :=
          mul_le_mul (hE_cold t ht) hf_le (hDir.henv t ht.1).1.le (by positivity)
      _ = Cq * Ps ^ (-(97 : ℝ)) := by rw [mul_assoc, hP97]
  intro x hx
  have hgv_c : ContinuousOn (fun t => gw a t * v' t) (Icc 0 x) :=
    ((continuous_gw a).continuousOn.mul hv'c).mono (t := Icc 0 x) fun _ ht => ht.1
  set rhs : ℝ → ℝ := fun t => gw a t * ((lam - ν⁻¹ * Pr.F t) * v t - ν⁻¹ * Pr.E t * u t)
  have hrhs_c : ContinuousOn rhs (Icc 0 x) :=
    ((continuous_gw a).continuousOn.mul
      (((continuousOn_const.sub (continuousOn_const.mul hPFc.continuousOn)).mul hvc).sub
        ((continuousOn_const.mul hPEc.continuousOn).mul huc))).mono (t := Icc 0 x) fun _ ht => ht.1
  have hgv_d : ∀ t ∈ Ioo 0 x, HasDerivAt (fun s => gw a s * v' s) (rhs t) t := by
    intro t ht
    have h1 := (hasDerivAt_gw a t).mul (hode_v t ht.1).2
    refine h1.congr_deriv ?_; simp only [rhs]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 hgv_c hgv_d
    (hrhs_c.intervalIntegrable_of_Icc hx.1)
  rw [hv'0, mul_zero, sub_zero] at hftc
  have hflux_le : gw a x * |v' x| ≤ (|lam| + 4 * Cq * Ps ^ (-(97 : ℝ))) * (2 * N_col) := by
    rw [← abs_of_pos (gw_pos a x), ← abs_mul, ← hftc, ← Real.norm_eq_abs]
    have hP98_97 : Ps ^ (-(98 : ℝ)) ≤ Ps ^ (-(97 : ℝ)) :=
      rpow_le_rpow_of_exponent_le hP1 (by norm_num)
    have hdom_c : ContinuousOn (fun t => (|lam| + 2 * Cq * Ps ^ (-(97 : ℝ))) * (gw a t * |v t|) +
        (2 * Cq * Ps ^ (-(97 : ℝ))) * (gw a t * |u t|)) (Icc 0 x) :=
      ((continuousOn_const.mul ((continuous_gw a).continuousOn.mul hvc.abs)).add
        (continuousOn_const.mul ((continuous_gw a).continuousOn.mul huc.abs))).mono
        (t := Icc 0 x) fun _ ht => ht.1
    have hdom := intervalIntegral.norm_integral_le_of_norm_le hx.1
      (f := rhs)
      (g := fun t => (|lam| + 2 * Cq * Ps ^ (-(97 : ℝ))) * (gw a t * |v t|) +
        (2 * Cq * Ps ^ (-(97 : ℝ))) * (gw a t * |u t|))
      (Eventually.of_forall fun t ht => by
        have htm : t ∈ Icc 0 x_c := ⟨ht.1.le, ht.2.trans hx.2⟩
        have hE0 := (hDir.hE t htm.1).1
        have hF0 : 0 ≤ Pr.F t := by rw [hDir.hF t htm.1]; exact mul_nonneg hE0 (hDir.henv t htm.1).1.le
        rw [Real.norm_eq_abs]; simp only [rhs]
        rw [abs_mul, abs_of_pos (gw_pos a t)]
        have h1 := abs_sub ((lam - ν⁻¹ * Pr.F t) * v t) (ν⁻¹ * Pr.E t * u t)
        have h2 : |(lam - ν⁻¹ * Pr.F t) * v t| ≤ (|lam| + 2 * Cq * Ps ^ (-(97 : ℝ))) * |v t| := by
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          have hsub := abs_sub lam (ν⁻¹ * Pr.F t)
          rw [abs_mul, abs_of_pos (inv_pos.mpr hν0), abs_of_nonneg hF0] at hsub
          have hνF : ν⁻¹ * Pr.F t ≤ 2 * Cq * Ps ^ (-(97 : ℝ)) := by
            calc ν⁻¹ * Pr.F t ≤ 2 * (Cq * Ps ^ (-(97 : ℝ))) :=
                  mul_le_mul hνi (hF_cold t htm) hF0 (by norm_num)
              _ = 2 * Cq * Ps ^ (-(97 : ℝ)) := by ring
          linarith only [hsub, hνF]
        have h3 : |ν⁻¹ * Pr.E t * u t| ≤ (2 * Cq * Ps ^ (-(97 : ℝ))) * |u t| := by
          rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hν0), abs_of_nonneg hE0]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          calc ν⁻¹ * Pr.E t ≤ 2 * (Cq * Ps ^ (-(98 : ℝ))) :=
                mul_le_mul hνi (hE_cold t htm) hE0 (by norm_num)
            _ ≤ 2 * (Cq * Ps ^ (-(97 : ℝ))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP98_97 hCq0) (by norm_num)
            _ = 2 * Cq * Ps ^ (-(97 : ℝ)) := by ring
        calc gw a t * |(lam - ν⁻¹ * Pr.F t) * v t - ν⁻¹ * Pr.E t * u t|
            ≤ gw a t * ((|lam| + 2 * Cq * Ps ^ (-(97 : ℝ))) * |v t| +
                (2 * Cq * Ps ^ (-(97 : ℝ))) * |u t|) :=
              mul_le_mul_of_nonneg_left (h1.trans (add_le_add h2 h3)) (gw_pos a t).le
          _ = (|lam| + 2 * Cq * Ps ^ (-(97 : ℝ))) * (gw a t * |v t|) +
                (2 * Cq * Ps ^ (-(97 : ℝ))) * (gw a t * |u t|) := by ring)
      (hdom_c.intervalIntegrable_of_Icc (μ := volume) hx.1)
    have hIv : IntervalIntegrable (fun t => gw a t * |v t|) volume 0 x :=
      (((continuous_gw a).continuousOn.mul hvc.abs).mono (t := Icc 0 x) fun _ ht => ht.1).intervalIntegrable_of_Icc hx.1
    have hIu : IntervalIntegrable (fun t => gw a t * |u t|) volume 0 x :=
      (((continuous_gw a).continuousOn.mul huc.abs).mono (t := Icc 0 x) fun _ ht => ht.1).intervalIntegrable_of_Icc hx.1
    rw [intervalIntegral.integral_add (hIv.const_mul _) (hIu.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hdom
    have hL1v := hL1_comp w2 hst2 hfn_norm2 x hx
    have hL1u := hL1_comp w1 hst1 hfn_norm1 x hx
    calc ‖∫ t in (0 : ℝ)..x, rhs t‖
        ≤ (|lam| + 2 * Cq * Ps ^ (-(97 : ℝ))) * (2 * N_col) +
            (2 * Cq * Ps ^ (-(97 : ℝ))) * (2 * N_col) :=
          hdom.trans (add_le_add
            (mul_le_mul_of_nonneg_left hL1v (by positivity))
            (mul_le_mul_of_nonneg_left hL1u (by positivity)))
      _ = (|lam| + 4 * Cq * Ps ^ (-(97 : ℝ))) * (2 * N_col) := by ring
  -- Divide by `gw a x ≥ exp (-a / 2) ≥ 1 / (120 * Ps)`
  have hgw_lo : (120 * Ps)⁻¹ ≤ gw a x := by
    have hx1 : x ≤ 1 := hx.2.trans hxc1
    have h1 : exp (-(a / 2)) ≤ gw a x := by
      unfold gw; apply exp_le_exp.mpr
      have : x ^ 2 ≤ 1 := pow_le_one₀ hx.1 hx1
      nlinarith only [ha, this]
    have h2 : (120 * Ps)⁻¹ ≤ exp (-(a / 2)) := by
      have h3 := hDir.hm1.1
      have h4 : exp (a / 2) ≤ 120 * Ps := by
        have := mul_le_mul_of_nonneg_right h3 (exp_pos (a / 2)).le
        have e : Ps * exp (-(a / 2)) * exp (a / 2) = Ps := by rw [mul_assoc, ← exp_add]; simp
        rw [e] at this; linarith only [this]
      rw [exp_neg]; exact inv_anti₀ (exp_pos _) h4
    exact h2.trans h1
  have hnorm_v' : ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ = |v' x| := by
    rcases eq_or_lt_of_le hx.1 with rfl | hxpos
    · have h0 := (ouRep_domain ha w2).2.1
      change ‖ouRepD ha (w2 : Lp ℂ 2 (ouMeasure a)) 0‖ = |v' 0|
      rw [h0, hv'0, norm_zero, abs_zero]
    · change ‖ouRepD ha (w2 : Lp ℂ 2 (ouMeasure a)) x‖ = _
      rw [(h2_d x hxpos).2.1, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_v']
  have hPs_97 : 4 * Cq * Ps ^ (-(97 : ℝ)) * Ps ≤ 1 := by
    have hP96 : Ps ^ (-(97 : ℝ)) * Ps = Ps ^ (-(96 : ℝ)) := by
      conv_lhs => arg 2; rw [← rpow_one Ps]
      rw [← rpow_add hPs0]; congr 1; ring
    rw [mul_assoc, hP96]
    have : 0 ≤ 2 * Cq * Ps ^ (-(96 : ℝ)) := by positivity
    linarith only [hCq_small, this]
  have hmul : (120 * Ps)⁻¹ * |v' x| ≤ (|lam| + 4 * Cq * Ps ^ (-(97 : ℝ))) * (2 * N_col) :=
    (mul_le_mul_of_nonneg_right hgw_lo (abs_nonneg _)).trans hflux_le
  have hmul2 := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 120 * Ps)
  rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at hmul2
  calc |v' x| ≤ 120 * Ps * ((|lam| + 4 * Cq * Ps ^ (-(97 : ℝ))) * (2 * N_col)) := hmul2
    _ = 120 * (2 * (|lam| * Ps) + 2 * (4 * Cq * Ps ^ (-(97 : ℝ)) * Ps)) * N_col := by ring
    _ ≤ 120 * (2 * C_lam + 2 * 1) * N_col := by
        have hlp : |lam| * Ps ≤ C_lam := (le_div_iff₀ hPs0).mp hlamP
        nlinarith only [hlp, hPs_97, hNcol0]
    _ ≤ 120 * (4 * C_lam + 2) * N_col := by nlinarith only [hClam0, hNcol0]

set_option maxHeartbeats 800000 in
/-- **3-region `SE` norm bound**: for `g ∈ formDomain ha` (`a ≥ 1`) and `0 < x_m ≤ x_p`,
splitting `(0, ∞) = (0, x_m] ∪ (x_m, x_p] ∪ (x_p, ∞)` gives
`‖Pr.SE.op g‖ ≤ √B_c * ‖g‖ + √(B_s * (x_p - x_m)) + √(3 * B_h)`. -/
lemma se_norm_le_of_three_regions {a x_m x_p B_c B_s B_h : ℝ} {Pr : CoupledProfile}
    (ha : 0 < a) (ha1 : 1 ≤ a) (hxm : 0 < x_m) (hxmp : x_m ≤ x_p)
    (hBc : 0 ≤ B_c) (hBs : 0 ≤ B_s) (hBh : 0 ≤ B_h)
    (hE0 : ∀ x ≥ 0, 0 ≤ Pr.E x)
    {g : Lp ℂ 2 (ouMeasure a)} (hg : g ∈ formDomain ha)
    (hcold : ∀ x ∈ Ioc 0 x_m, Pr.E x ≤ B_c)
    (hstrip : ∀ x ∈ Ioc x_m x_p, gw a x * (Pr.E x * ‖ouRep ha g x‖ ^ 2) ≤ B_s)
    (hhot : ∀ x > x_p, Pr.E x * ‖ouRep ha g x‖ ^ 2 ≤ B_h) :
    ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) g‖ ≤
      √B_c * ‖g‖ + √(B_s * (x_p - x_m)) + √(3 * B_h) := by
  have hm_se := Lp.memLp ((Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) g)
  have hsq_se := (memLp_two_iff_integrable_sq_norm hm_se.aestronglyMeasurable).mp hm_se
  have hae_se : (fun x => ‖((Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) g : ℝ → ℂ) x‖ ^ 2)
      =ᵐ[ouMeasure a] fun x => Pr.E x * ‖ouRep ha g x‖ ^ 2 := by
    filter_upwards [(Pr.SE).op_ae g, (ouRep_spec ha hg).2.1,
      (withDensity_absolutelyContinuous _ _) (ae_restrict_mem measurableSet_Ioi)] with x h1 h2 h0
    rw [h1, h2, norm_mul, mul_pow]
    change ‖((√(Pr.E x) : ℝ) : ℂ)‖ ^ 2 * ‖ouRep ha g x‖ ^ 2 = _
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hE0 x (mem_Ioi.mp h0).le)]
  have hI_se : IntegrableOn (fun x => gw a x * (Pr.E x * ‖ouRep ha g x‖ ^ 2)) (Ioi 0) := by
    have h1 : Integrable (fun x => Pr.E x * ‖ouRep ha g x‖ ^ 2) (ouMeasure a) := hsq_se.congr hae_se
    unfold ouMeasure at h1
    rw [integrable_withDensity_iff (measurable_ouDensity a)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h1
    refine IntegrableOn.congr_fun h1 (fun x _ => ?_) measurableSet_Ioi
    rw [ENNReal.toReal_ofReal (ouW_pos a x).le, ouW_eq_gw', mul_comm]
  have hnorm_se : ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) g‖ ^ 2 =
      ∫ x in Ioi (0 : ℝ), gw a x * (Pr.E x * ‖ouRep ha g x‖ ^ 2) := by
    rw [norm_sq_eq_integral, integral_congr_ae hae_se, integral_ouMeasure a]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    rw [ouW_eq_gw', smul_eq_mul]
  -- Similarly `‖g‖ ^ 2 = ∫ x in Ioi 0, gw a x * ‖ouRep ha g x‖ ^ 2`
  have hm_g := Lp.memLp g
  have hsq_g := (memLp_two_iff_integrable_sq_norm hm_g.aestronglyMeasurable).mp hm_g
  have hae_g : (fun x => ‖(g : ℝ → ℂ) x‖ ^ 2) =ᵐ[ouMeasure a] fun x => ‖ouRep ha g x‖ ^ 2 := by
    filter_upwards [(ouRep_spec ha hg).2.1] with x hx; rw [hx]
  have hI_g : IntegrableOn (fun x => gw a x * ‖ouRep ha g x‖ ^ 2) (Ioi 0) := by
    have h1 : Integrable (fun x => ‖ouRep ha g x‖ ^ 2) (ouMeasure a) := hsq_g.congr hae_g
    unfold ouMeasure at h1
    rw [integrable_withDensity_iff (measurable_ouDensity a)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h1
    refine IntegrableOn.congr_fun h1 (fun x _ => ?_) measurableSet_Ioi
    rw [ENNReal.toReal_ofReal (ouW_pos a x).le, ouW_eq_gw', mul_comm]
  have hnorm_g : ‖g‖ ^ 2 = ∫ x in Ioi (0 : ℝ), gw a x * ‖ouRep ha g x‖ ^ 2 := by
    rw [norm_sq_eq_integral, integral_congr_ae hae_g, integral_ouMeasure a]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    rw [ouW_eq_gw', smul_eq_mul]
  -- Split `Ioi 0 = (Ioc 0 x_m ∪ Ioc x_m x_p) ∪ Ioi x_p`
  have hu1 : Ioc (0 : ℝ) x_m ∪ Ioc x_m x_p = Ioc 0 x_p := Ioc_union_Ioc_eq_Ioc hxm.le hxmp
  have hu2 : Ioc (0 : ℝ) x_p ∪ Ioi x_p = Ioi 0 := Ioc_union_Ioi_eq_Ioi (hxm.le.trans hxmp)
  have hdisj1 : Disjoint (Ioc (0 : ℝ) x_m) (Ioc x_m x_p) := Ioc_disjoint_Ioc_of_le le_rfl
  have hdisj2 : Disjoint (Ioc (0 : ℝ) x_p) (Ioi x_p) := Ioc_disjoint_Ioi_same
  have hsplit : ∫ x in Ioi (0 : ℝ), gw a x * (Pr.E x * ‖ouRep ha g x‖ ^ 2) =
      (∫ x in Ioc (0 : ℝ) x_m, gw a x * (Pr.E x * ‖ouRep ha g x‖ ^ 2)) +
      (∫ x in Ioc x_m x_p, gw a x * (Pr.E x * ‖ouRep ha g x‖ ^ 2)) +
      (∫ x in Ioi x_p, gw a x * (Pr.E x * ‖ouRep ha g x‖ ^ 2)) := by
    rw [← hu2, setIntegral_union hdisj2 measurableSet_Ioi
      (hI_se.mono_set Ioc_subset_Ioi_self) (hI_se.mono_set (Ioi_subset_Ioi (hxm.le.trans hxmp))),
      ← hu1, setIntegral_union hdisj1 measurableSet_Ioc
      (hI_se.mono_set Ioc_subset_Ioi_self) (hI_se.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hxm.le)))]
  -- Bound each of the 3 pieces
  have hb1 : ∫ x in Ioc (0 : ℝ) x_m, gw a x * (Pr.E x * ‖ouRep ha g x‖ ^ 2) ≤ B_c * ‖g‖ ^ 2 := by
    have hI_Bc : IntegrableOn (fun x => B_c * (gw a x * ‖ouRep ha g x‖ ^ 2)) (Ioi 0) :=
      hI_g.const_mul B_c
    calc ∫ x in Ioc (0 : ℝ) x_m, gw a x * (Pr.E x * ‖ouRep ha g x‖ ^ 2)
        ≤ ∫ x in Ioc (0 : ℝ) x_m, B_c * (gw a x * ‖ouRep ha g x‖ ^ 2) :=
          setIntegral_mono_on (hI_se.mono_set Ioc_subset_Ioi_self)
            (hI_Bc.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun x hx => by
            calc gw a x * (Pr.E x * ‖ouRep ha g x‖ ^ 2)
                ≤ gw a x * (B_c * ‖ouRep ha g x‖ ^ 2) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hcold x hx) (sq_nonneg _)) (gw_pos a x).le
              _ = B_c * (gw a x * ‖ouRep ha g x‖ ^ 2) := by ring
      _ ≤ ∫ x in Ioi (0 : ℝ), B_c * (gw a x * ‖ouRep ha g x‖ ^ 2) :=
          setIntegral_mono_set hI_Bc
            (Eventually.of_forall fun x => mul_nonneg hBc (mul_nonneg (gw_pos a x).le (sq_nonneg _)))
            (ae_of_all _ Ioc_subset_Ioi_self)
      _ = B_c * ‖g‖ ^ 2 := by rw [integral_const_mul, ← hnorm_g]
  have hb2 : ∫ x in Ioc x_m x_p, gw a x * (Pr.E x * ‖ouRep ha g x‖ ^ 2) ≤ B_s * (x_p - x_m) := by
    have hle := setIntegral_mono_on
      (hI_se.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hxm.le)))
      (integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) measurableSet_Ioc hstrip
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hxmp), mul_comm] at hle
    exact hle
  obtain ⟨hgw_I, hgw_3⟩ := integral_gw_Ioi_le_three ha1
  have hb3 : ∫ x in Ioi x_p, gw a x * (Pr.E x * ‖ouRep ha g x‖ ^ 2) ≤ 3 * B_h := by
    have hsub : Ioi x_p ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi (hxm.le.trans hxmp)
    have hI_Bh : IntegrableOn (fun x => B_h * gw a x) (Ioi 0) := hgw_I.const_mul B_h
    calc ∫ x in Ioi x_p, gw a x * (Pr.E x * ‖ouRep ha g x‖ ^ 2)
        ≤ ∫ x in Ioi x_p, B_h * gw a x :=
          setIntegral_mono_on (hI_se.mono_set hsub) (hI_Bh.mono_set hsub)
            measurableSet_Ioi fun x hx => by
            calc gw a x * (Pr.E x * ‖ouRep ha g x‖ ^ 2)
                ≤ gw a x * B_h := mul_le_mul_of_nonneg_left (hhot x hx) (gw_pos a x).le
              _ = B_h * gw a x := mul_comm _ _
      _ ≤ ∫ x in Ioi (0 : ℝ), B_h * gw a x :=
          setIntegral_mono_set hI_Bh
            (Eventually.of_forall fun x => mul_nonneg hBh (gw_pos a x).le) (ae_of_all _ hsub)
      _ = B_h * ∫ x in Ioi (0 : ℝ), gw a x := integral_const_mul _ _
      _ ≤ B_h * 3 := mul_le_mul_of_nonneg_left hgw_3 hBh
      _ = 3 * B_h := mul_comm _ _
  have hsq : ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) g‖ ^ 2 ≤
      (√B_c * ‖g‖ + √(B_s * (x_p - x_m)) + √(3 * B_h)) ^ 2 := by
    have h1 : ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) g‖ ^ 2 ≤
        B_c * ‖g‖ ^ 2 + B_s * (x_p - x_m) + 3 * B_h := by
      rw [hnorm_se, hsplit]; linarith only [hb1, hb2, hb3]
    have h2 : B_c * ‖g‖ ^ 2 + B_s * (x_p - x_m) + 3 * B_h =
        (√B_c * ‖g‖) ^ 2 + √(B_s * (x_p - x_m)) ^ 2 + √(3 * B_h) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hBc, Real.sq_sqrt (mul_nonneg hBs (sub_nonneg.mpr hxmp)),
        Real.sq_sqrt (by positivity)]
    have h3 : 0 ≤ √B_c * ‖g‖ := by positivity
    have h4 : 0 ≤ √(B_s * (x_p - x_m)) := Real.sqrt_nonneg _
    have h5 : 0 ≤ √(3 * B_h) := Real.sqrt_nonneg _
    nlinarith only [h1, h2, h3, h4, h5]
  have hnn : 0 ≤ √B_c * ‖g‖ + √(B_s * (x_p - x_m)) + √(3 * B_h) := by positivity
  nlinarith only [hsq, hnn, norm_nonneg ((Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) g)]

set_option maxHeartbeats 1600000 in
/-- **Step A of `centralpinv4:theorem` (strip profile approximation)**: for a real central
eigenvector `φ` on `[-Z, Z]` (`x = xof P_b innerC0 η`), there exists a real scalar `τ`
(`|τ| ≤ 2 * N_strip`) such that `u(x(η)) ≈ τ (-fundY1 η)` and `v(x(η)) ≈ τ (fundY1 η)`
uniformly on `[-Z, Z]` with errors `B_u` and `B_u + B_d + B_dstar`. -/
theorem centralpin_strip_approx_at
    {a ν μ Ps P_b Cq lam Z N_col N_strip N_h N_nat C_lam δ_b B_d B_F B_u : ℝ}
    {Pr : CoupledProfile} {f f' : ℝ → ℝ}
    (ha : 0 < a) (ha800 : 800 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hDir : DirectHyp a ν μ Ps innerC0 Cq Pr.E Pr.F f f')
    (hPr_μ : Pr.μ = μ) (hPEc : Continuous Pr.E) (hPFc : Continuous Pr.F)
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hCq0 : 0 ≤ Cq)
    (hPb : 160801 ≤ P_b) (hPs_hi : Ps ≤ 2 * P_b)
    (hZ100 : 100 ≤ Z) (hZP : Z + 3 ≤ P_b / 2)
    (hZV : (Cplus + 2 * (6 + |innerC0|) * exp (-innerC0)) * exp (-(Z / √2)) ≤ 1 / 4)
    (hZ_cold : xof P_b innerC0 (-Z) ≤ stripX Ps (-(100 * log Ps)))
    (hNcol0 : 0 < N_col) (hNstrip0 : 0 ≤ N_strip) (hNh0 : 0 ≤ N_h) (hNnat0 : 0 ≤ N_nat)
    (hClam0 : 0 ≤ C_lam) (hδb0 : 0 ≤ δ_b) (hδb1 : δ_b ≤ 1)
    (hlam1 : |lam| ≤ 1) (hlamP : |lam| ≤ C_lam / Ps) (hCq_small : 6 * Cq * Ps ^ (-(96 : ℝ)) ≤ 1)
    (hBd_le : 2 * Z * ((14400 * 10 ^ 5 * a ^ 6 * N_nat / P_b + 120 * (4 * C_lam + 2) * N_col / P_b) +
      2 * Z * (24 * a * N_strip / P_b)) ≤ B_d)
    (hBF_le : (16 * a * N_strip + 4 * N_strip) / P_b + 4 * (Z + 3) * B_d +
      (2 * Z + 7) * δ_b * N_strip ≤ B_F)
    (hBu_le : 4 * Z * (14400 * 10 ^ 5 * a ^ 6 * N_nat / P_b + fundY1' (-Z) * N_strip +
        Z * (B_F + 2 * (4 * (2 * N_h * Ps ^ (-(4 : ℝ))) + 14400 * 10 ^ 5 * a ^ 6 * N_nat / P_b +
          fundY1' (-Z) * N_strip + 2 * Z * B_F))) +
      32 * exp 1 * (2 * N_h * Ps ^ (-(4 : ℝ))) +
      64 * exp 1 * (B_F + 2 * (4 * (2 * N_h * Ps ^ (-(4 : ℝ))) + 14400 * 10 ^ 5 * a ^ 6 * N_nat / P_b +
        fundY1' (-Z) * N_strip + 2 * Z * B_F)) ≤ B_u)
    (φ : (ouDomain ha).prod (ouDomain ha))
    (heig : coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
      (Pr.Rm (ν := ν) (by linarith)) φ = (lam : ℂ) • (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (hstar : star (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = φ)
    (hφ_norm : ‖(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ ≤ N_col)
    (hnat_m : gw (a / ν) (xof P_b innerC0 (-Z)) *
      ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (xof P_b innerC0 (-Z))‖ ≤ N_nat * μ)
    (hstrip_bd : ∀ η ∈ Icc (-Z) Z,
      ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (xof P_b innerC0 η)‖ +
      ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 (xof P_b innerC0 η)‖ +
      ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (xof P_b innerC0 η) / (Ps : ℂ)‖ +
      ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 (xof P_b innerC0 η) / (Ps : ℂ)‖ ≤
        N_strip)
    (hhot_u : ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (xof P_b innerC0 Z)‖ ≤
        N_h * Ps ^ (-(4 : ℝ)) ∧
      ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (xof P_b innerC0 Z)‖ ≤
        N_h * Ps ^ (-(4 : ℝ)))
    (hprof_b : ∀ η ∈ Icc (-Z) Z,
      |Pr.E (xof P_b innerC0 η) / (ν * P_b ^ 2) - innerQ η| +
        |f (xof P_b innerC0 η) - innerTheta η| ≤ δ_b) :
    ∃ τ : ℝ, |τ| ≤ 2 * N_strip ∧
      ∀ η ∈ Icc (-Z) Z,
        |(ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (xof P_b innerC0 η)).re -
          τ * (-fundY1 η)| ≤ B_u ∧
        |(ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 (xof P_b innerC0 η)).re -
          τ * fundY1 η| ≤ 2 * B_u + B_d := by
  have hν0 : 0 < ν := by linarith only [hν1]
  have hνi : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith only [hν1]
  have hPb0 : 0 < P_b := by linarith only [hPb]
  have hPb1 : 1 ≤ P_b := by linarith only [hPb]
  have hPs_big : 160801 ≤ Ps := P_large hDir.ha hDir.hPa.1
  have hPs0 : 0 < Ps := by linarith only [hPs_big]
  have hZ0 : 0 ≤ Z := by linarith only [hZ100]
  have hZ1 : 1 ≤ Z := by linarith only [hZ100]
  have hc0 := innerC0_bounds
  set φX : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a) := φ.1
  -- Strip coordinate bounds: `x(η) ∈ [1/2, 2]` on `[-Z, Z]`
  have hx_bd : ∀ η ∈ Icc (-Z) Z, 1 / 2 ≤ xof P_b innerC0 η ∧ xof P_b innerC0 η ≤ 2 := by
    intro η hη
    have hdiff : xof P_b innerC0 η - 1 = (η - innerC0) / P_b := by unfold xof; ring
    have habs : |xof P_b innerC0 η - 1| ≤ 1 / 2 := by
      rw [hdiff, abs_div, abs_of_pos hPb0, div_le_iff₀ hPb0]
      have h1 := abs_sub η innerC0
      have h2 : |η| ≤ Z := abs_le.mpr hη
      have h3 : |innerC0| ≤ 2 := abs_le.mpr ⟨by linarith only [hc0.1], by linarith only [hc0.2]⟩
      linarith only [h1, h2, h3, hZP]
    have h4 := abs_le.mp habs
    exact ⟨by linarith only [h4.1], by linarith only [h4.2]⟩
  have hxm_pos : 0 < xof P_b innerC0 (-Z) := by
    linarith only [(hx_bd (-Z) ⟨le_rfl, by linarith only [hZ0]⟩).1]
  have hxm_le_xp : xof P_b innerC0 (-Z) ≤ xof P_b innerC0 Z := by
    unfold xof; linarith only [div_le_div_of_nonneg_right (by linarith only [hZ0] : -Z - innerC0 ≤ Z - innerC0) hPb0.le]
  have hxm_le1 : xof P_b innerC0 (-Z) ≤ 1 := hZ_cold.trans (xi_minus_le_one hDir).1
  have hxd : ∀ η, HasDerivAt (fun t => xof P_b innerC0 t) P_b⁻¹ η := fun η => by
    unfold xof
    refine ((((hasDerivAt_id' η).sub_const innerC0).div_const P_b).const_add 1).congr_deriv ?_
    rw [one_div]
  -- Extract real representatives `(u, u', v, v')` and their coupled ODE on `(0, ∞)`
  set w1 : ouDomain ha := ⟨φX.1, (Submodule.mem_prod.mp φ.2).1⟩
  set w2 : ouDomain ha := ⟨φX.2, (Submodule.mem_prod.mp φ.2).2⟩
  have hst1 : star (w1 : Lp ℂ 2 (ouMeasure a)) = (w1 : Lp ℂ 2 (ouMeasure a)) := congrArg Prod.fst hstar
  have hst2 : star (w2 : Lp ℂ 2 (ouMeasure a)) = (w2 : Lp ℂ 2 (ouMeasure a)) := congrArg Prod.snd hstar
  obtain ⟨h1_0, h1_d⟩ := ouRep_re_of_star ha w1 hst1
  obtain ⟨h2_0, h2_d⟩ := ouRep_re_of_star ha w2 hst2
  obtain ⟨hode_u, hode_v⟩ := real_coupled_ode Pr ha hν1 hν2.le hPEc hPFc φ hstar heig
  set u : ℝ → ℝ := fun x => (ouRep ha φX.1 x).re
  set u' : ℝ → ℝ := fun x => (ouRepD ha φX.1 x).re
  set v : ℝ → ℝ := fun x => (ouRep ha φX.2 x).re
  set v' : ℝ → ℝ := fun x => (ouRepD ha φX.2 x).re
  have hu_norm : ∀ x ≥ 0, |u x| = ‖ouRep ha φX.1 x‖ := fun x hx => (h1_0 x hx).2.symm
  have hv_norm : ∀ x ≥ 0, |v x| = ‖ouRep ha φX.2 x‖ := fun x hx => (h2_0 x hx).2.symm
  have hu'_norm : ∀ x > 0, |u' x| = ‖ouRepD ha φX.1 x‖ := fun x hx => (h1_d x hx).2.2.symm
  have hv'_norm : ∀ x > 0, |v' x| = ‖ouRepD ha φX.2 x‖ := fun x hx => (h2_d x hx).2.2.symm
  -- Rescaled strip functions `us(η) = u(x(η))`, `vs(η) = v(x(η))`, `d(η) = us(η) + vs(η)`
  set us : ℝ → ℝ := fun η => u (xof P_b innerC0 η)
  set us' : ℝ → ℝ := fun η => u' (xof P_b innerC0 η) / P_b
  set us'' : ℝ → ℝ := fun η =>
    (a * xof P_b innerC0 η * u' (xof P_b innerC0 η) +
      (Pr.E (xof P_b innerC0 η) + lam - Pr.μ) * u (xof P_b innerC0 η) +
      Pr.F (xof P_b innerC0 η) * v (xof P_b innerC0 η)) / (ν * P_b ^ 2)
  set d : ℝ → ℝ := fun η => u (xof P_b innerC0 η) + v (xof P_b innerC0 η)
  set d' : ℝ → ℝ := fun η => (u' (xof P_b innerC0 η) + v' (xof P_b innerC0 η)) / P_b
  set d'' : ℝ → ℝ := fun η =>
    ((a / ν) * xof P_b innerC0 η * u' (xof P_b innerC0 η) +
      a * xof P_b innerC0 η * v' (xof P_b innerC0 η) +
      ((lam - Pr.μ) / ν) * u (xof P_b innerC0 η) +
      lam * v (xof P_b innerC0 η)) / P_b ^ 2
  have hus_d1 : ∀ η ∈ Icc (-Z) Z, HasDerivAt us (us' η) η := fun η hη => by
    have hxpos : 0 < xof P_b innerC0 η := by linarith only [(hx_bd η hη).1]
    exact ((hode_u _ hxpos).1.comp η (hxd η)).congr_deriv (by simp only [us']; ring)
  have hus_d2 : ∀ η ∈ Icc (-Z) Z, HasDerivAt us' (us'' η) η := fun η hη => by
    have hxpos : 0 < xof P_b innerC0 η := by linarith only [(hx_bd η hη).1]
    exact (((hode_u _ hxpos).2.comp η (hxd η)).div_const P_b).congr_deriv
      (by simp only [us'']; field_simp [hν0.ne', hPb0.ne'])
  have hd_d1 : ∀ η ∈ Icc (-Z) Z, HasDerivAt d (d' η) η := fun η hη => by
    have hxpos : 0 < xof P_b innerC0 η := by linarith only [(hx_bd η hη).1]
    exact (((hode_u _ hxpos).1.comp η (hxd η)).add ((hode_v _ hxpos).1.comp η (hxd η))).congr_deriv
      (by simp only [d']; ring)
  have hd_d2 : ∀ η ∈ Icc (-Z) Z, HasDerivAt d' (d'' η) η := fun η hη => by
    have hxpos : 0 < xof P_b innerC0 η := by linarith only [(hx_bd η hη).1]
    have h1 := ((((hode_u _ hxpos).2.comp η (hxd η)).add ((hode_v _ hxpos).2.comp η (hxd η))).div_const P_b)
    refine h1.congr_deriv ?_
    simp only [d'']; field_simp [hν0.ne', hPb0.ne']; ring
  -- Step 1: Cold endpoint derivatives `|us' (-Z)| ≤ ε_end` and `|v'(x_-) / P_b|`
  set ε_end : ℝ := 14400 * 10 ^ 5 * a ^ 6 * N_nat / P_b
  have hε_end0 : 0 ≤ ε_end := by positivity
  have hus'_cold : |us' (-Z)| ≤ ε_end := by
    have hgw_lo : (14400 : ℝ)⁻¹ * Ps ^ (-(1 / ν)) ≤ gw (a / ν) (xof P_b innerC0 (-Z)) := by
      have h1 : exp (-(a / (2 * ν))) ≤ gw (a / ν) (xof P_b innerC0 (-Z)) := by
        unfold gw; apply exp_le_exp.mpr
        have hsq : xof P_b innerC0 (-Z) ^ 2 ≤ 1 := pow_le_one₀ hxm_pos.le hxm_le1
        have heq : -(a / ν * xof P_b innerC0 (-Z) ^ 2) / 2 = -(a / (2 * ν)) * xof P_b innerC0 (-Z) ^ 2 := by ring
        rw [heq]; nlinarith only [hsq, div_pos ha (by positivity : 0 < 2 * ν)]
      have hL2 : 1 / ν ≤ 2 := by rw [div_le_iff₀ hν0]; linarith only [hν1]
      have hL0 : 0 ≤ 1 / ν := by positivity
      have hea : (120 * Ps)⁻¹ ≤ exp (-(a / 2)) := by
        have h3 := hDir.hm1.1
        have h4 : exp (a / 2) ≤ 120 * Ps := by
          have := mul_le_mul_of_nonneg_right h3 (exp_pos (a / 2)).le
          have e : Ps * exp (-(a / 2)) * exp (a / 2) = Ps := by rw [mul_assoc, ← exp_add]; simp
          rw [e] at this; linarith only [this]
        rw [exp_neg, inv_le_inv₀ (by positivity) (exp_pos _)]; exact h4
      have hrp : (120 * Ps) ^ (-(1 / ν)) ≤ exp (-(a / (2 * ν))) := by
        rw [rpow_neg (by positivity), ← inv_rpow (by positivity)]
        have heq : exp (-(a / (2 * ν))) = exp (-(a / 2)) ^ (1 / ν) := by
          rw [← Real.exp_mul]; congr 1; ring
        rw [heq]; exact rpow_le_rpow (by positivity) hea hL0
      have h120 : (14400 : ℝ)⁻¹ * Ps ^ (-(1 / ν)) ≤ (120 * Ps) ^ (-(1 / ν)) := by
        rw [mul_rpow (by norm_num) hPs0.le]
        refine mul_le_mul_of_nonneg_right ?_ (rpow_nonneg hPs0.le _)
        rw [rpow_neg (by norm_num), inv_le_inv₀ (by norm_num) (rpow_pos_of_pos (by norm_num) _)]
        calc (120 : ℝ) ^ (1 / ν) ≤ 120 ^ (2 : ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) hL2
          _ = 14400 := by rw [Real.rpow_two]; norm_num
      exact (h120.trans hrp).trans h1
    have hu'_m : |u' (xof P_b innerC0 (-Z))| ≤ 14400 * 10 ^ 5 * a ^ 6 * N_nat := by
      have h1 : (14400 : ℝ)⁻¹ * Ps ^ (-(1 / ν)) * |u' (xof P_b innerC0 (-Z))| ≤ N_nat * μ := by
        rw [hu'_norm _ hxm_pos]
        exact (mul_le_mul_of_nonneg_right hgw_lo (norm_nonneg _)).trans hnat_m
      have h2 : N_nat * μ ≤ N_nat * (10 ^ 5 * a ^ 6 * Ps ^ (-(1 / ν))) :=
        mul_le_mul_of_nonneg_left hDir.hμ.2 hNnat0
      have h3 := h1.trans h2
      have hPinv : 0 < Ps ^ (-(1 / ν)) := rpow_pos_of_pos hPs0 _
      have h4 : (14400 : ℝ)⁻¹ * |u' (xof P_b innerC0 (-Z))| ≤ N_nat * (10 ^ 5 * a ^ 6) :=
        le_of_mul_le_mul_right (by linarith only [h3] :
          (14400 : ℝ)⁻¹ * |u' (xof P_b innerC0 (-Z))| * Ps ^ (-(1 / ν)) ≤
            N_nat * (10 ^ 5 * a ^ 6) * Ps ^ (-(1 / ν))) hPinv
      linarith only [h4]
    simp only [us', ε_end]; rw [abs_div, abs_of_pos hPb0]
    exact div_le_div_of_nonneg_right hu'_m hPb0.le
  have hv'_cold : |v' (xof P_b innerC0 (-Z)) / P_b| ≤ 120 * (4 * C_lam + 2) * N_col / P_b := by
    have hv'b := cold_temp_deriv_bound_at ha ha800 hν1 hν2 hDir hPr_μ hPEc hPFc hCq0 hNcol0 hClam0
      hlamP hCq_small φ heig hstar hφ_norm (xof P_b innerC0 (-Z)) ⟨hxm_pos.le, hZ_cold⟩
    rw [abs_div, abs_of_pos hPb0, hv'_norm _ hxm_pos]
    exact div_le_div_of_nonneg_right hv'b hPb0.le
  -- Step 2: Strip bounds on `|d''|`, `|d'|`, `|d(η) - d_star|`, and `|d_star|`
  have hstrip_comp : ∀ η ∈ Icc (-Z) Z,
      |u (xof P_b innerC0 η)| ≤ N_strip ∧ |v (xof P_b innerC0 η)| ≤ N_strip ∧
      |u' (xof P_b innerC0 η)| ≤ 2 * P_b * N_strip ∧ |v' (xof P_b innerC0 η)| ≤ 2 * P_b * N_strip := by
    intro η hη
    have hxpos : 0 < xof P_b innerC0 η := by linarith only [(hx_bd η hη).1]
    have hsb := hstrip_bd η hη
    have h1 : |u (xof P_b innerC0 η)| ≤ N_strip := by
      rw [hu_norm _ hxpos.le]; linarith only [hsb, norm_nonneg (ouRep ha φX.2 (xof P_b innerC0 η)),
        norm_nonneg (ouRepD ha φX.1 (xof P_b innerC0 η) / (Ps : ℂ)),
        norm_nonneg (ouRepD ha φX.2 (xof P_b innerC0 η) / (Ps : ℂ))]
    have h2 : |v (xof P_b innerC0 η)| ≤ N_strip := by
      rw [hv_norm _ hxpos.le]; linarith only [hsb, norm_nonneg (ouRep ha φX.1 (xof P_b innerC0 η)),
        norm_nonneg (ouRepD ha φX.1 (xof P_b innerC0 η) / (Ps : ℂ)),
        norm_nonneg (ouRepD ha φX.2 (xof P_b innerC0 η) / (Ps : ℂ))]
    have h3 : |u' (xof P_b innerC0 η)| ≤ 2 * P_b * N_strip := by
      have ha' : ‖ouRepD ha φX.1 (xof P_b innerC0 η) / (Ps : ℂ)‖ ≤ N_strip := by
        linarith only [hsb, norm_nonneg (ouRep ha φX.1 (xof P_b innerC0 η)),
          norm_nonneg (ouRep ha φX.2 (xof P_b innerC0 η)),
          norm_nonneg (ouRepD ha φX.2 (xof P_b innerC0 η) / (Ps : ℂ))]
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hPs0, div_le_iff₀ hPs0,
        ← hu'_norm _ hxpos] at ha'
      exact ha'.trans (mul_le_mul_of_nonneg_left hPs_hi hNstrip0 |>.trans_eq (mul_comm _ _))
    have h4 : |v' (xof P_b innerC0 η)| ≤ 2 * P_b * N_strip := by
      have ha' : ‖ouRepD ha φX.2 (xof P_b innerC0 η) / (Ps : ℂ)‖ ≤ N_strip := by
        linarith only [hsb, norm_nonneg (ouRep ha φX.1 (xof P_b innerC0 η)),
          norm_nonneg (ouRep ha φX.2 (xof P_b innerC0 η)),
          norm_nonneg (ouRepD ha φX.1 (xof P_b innerC0 η) / (Ps : ℂ))]
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hPs0, div_le_iff₀ hPs0,
        ← hv'_norm _ hxpos] at ha'
      exact ha'.trans (mul_le_mul_of_nonneg_left hPs_hi hNstrip0 |>.trans_eq (mul_comm _ _))
    exact ⟨h1, h2, h3, h4⟩
  have hd''_bd : ∀ η ∈ Icc (-Z) Z, |d'' η| ≤ 24 * a * N_strip / P_b := by
    intro η hη
    obtain ⟨hx_lo, hx_hi⟩ := hx_bd η hη
    obtain ⟨hu_b, hv_b, hu'_b, hv'_b⟩ := hstrip_comp η hη
    simp only [d'']; rw [abs_div, abs_of_pos (sq_pos_of_pos hPb0), div_le_div_iff₀ (sq_pos_of_pos hPb0) hPb0]
    have t1 : |(a / ν) * xof P_b innerC0 η * u' (xof P_b innerC0 η)| ≤ 8 * a * P_b * N_strip := by
      rw [abs_mul, abs_mul, abs_of_pos (div_pos ha hν0), abs_of_nonneg (by linarith only [hx_lo])]
      have hav : a / ν ≤ 2 * a := by rw [div_eq_mul_inv]; linarith only [mul_le_mul_of_nonneg_left hνi ha.le]
      calc (a / ν) * xof P_b innerC0 η * |u' (xof P_b innerC0 η)|
          ≤ (2 * a) * 2 * (2 * P_b * N_strip) :=
            mul_le_mul (mul_le_mul hav hx_hi (by linarith only [hx_lo]) (by positivity)) hu'_b
              (abs_nonneg _) (by positivity)
        _ = 8 * a * P_b * N_strip := by ring
    have t2 : |a * xof P_b innerC0 η * v' (xof P_b innerC0 η)| ≤ 4 * a * P_b * N_strip := by
      rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_nonneg (by linarith only [hx_lo])]
      calc a * xof P_b innerC0 η * |v' (xof P_b innerC0 η)|
          ≤ a * 2 * (2 * P_b * N_strip) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hx_hi ha.le) hv'_b (abs_nonneg _) (by positivity)
        _ = 4 * a * P_b * N_strip := by ring
    have t3 : |((lam - Pr.μ) / ν) * u (xof P_b innerC0 η)| ≤ 4 * N_strip := by
      rw [abs_mul, abs_div, abs_of_pos hν0]
      have hlm : |lam - Pr.μ| ≤ 2 := by
        rw [hPr_μ]; exact (abs_sub lam μ).trans (by rw [abs_of_pos hμ0]; linarith only [hlam1, hμ1])
      have hq : |lam - Pr.μ| / ν ≤ 4 := by
        rw [div_eq_mul_inv]; exact (mul_le_mul hlm hνi (inv_nonneg.mpr hν0.le) (by norm_num)).trans_eq (by norm_num)
      exact mul_le_mul hq hu_b (abs_nonneg _) (by norm_num)
    have t4 : |lam * v (xof P_b innerC0 η)| ≤ N_strip := by
      rw [abs_mul]; exact (mul_le_mul hlam1 hv_b (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hsum : |(a / ν) * xof P_b innerC0 η * u' (xof P_b innerC0 η) +
        a * xof P_b innerC0 η * v' (xof P_b innerC0 η) +
        ((lam - Pr.μ) / ν) * u (xof P_b innerC0 η) +
        lam * v (xof P_b innerC0 η)| ≤ 12 * a * P_b * N_strip + 5 * N_strip := by
      have a1 := abs_add_le ((a / ν) * xof P_b innerC0 η * u' (xof P_b innerC0 η) +
        a * xof P_b innerC0 η * v' (xof P_b innerC0 η) + ((lam - Pr.μ) / ν) * u (xof P_b innerC0 η))
        (lam * v (xof P_b innerC0 η))
      have a2 := abs_add_le ((a / ν) * xof P_b innerC0 η * u' (xof P_b innerC0 η) +
        a * xof P_b innerC0 η * v' (xof P_b innerC0 η)) (((lam - Pr.μ) / ν) * u (xof P_b innerC0 η))
      have a3 := abs_add_le ((a / ν) * xof P_b innerC0 η * u' (xof P_b innerC0 η))
        (a * xof P_b innerC0 η * v' (xof P_b innerC0 η))
      linarith only [a1, a2, a3, t1, t2, t3, t4]
    have h5 : 5 * N_strip ≤ 12 * a * P_b * N_strip := by
      have h12 : 5 ≤ 12 * a * P_b := by nlinarith only [ha800, hPb]
      exact mul_le_mul_of_nonneg_right h12 hNstrip0
    calc _ ≤ (24 * a * P_b * N_strip) * P_b := mul_le_mul_of_nonneg_right (by linarith only [hsum, h5]) hPb0.le
      _ = 24 * a * N_strip * P_b ^ 2 := by ring
  set B_d_step : ℝ := (ε_end + 120 * (4 * C_lam + 2) * N_col / P_b) + 2 * Z * (24 * a * N_strip / P_b)
  have hBd_step0 : 0 ≤ B_d_step := by positivity
  have hd'_bd : ∀ η ∈ Icc (-Z) Z, |d' η| ≤ B_d_step := by
    intro η hη
    have hmZ : -Z ∈ Icc (-Z) Z := ⟨le_rfl, by linarith only [hZ0]⟩
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := d') (f' := d'')
      (s := Icc (-Z) Z) (C := 24 * a * N_strip / P_b)
      (fun t ht => (hd_d2 t ht).hasDerivWithinAt)
      (fun t ht => by rw [Real.norm_eq_abs]; exact hd''_bd t ht)
      (convex_Icc (-Z) Z) hmZ hη
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
    have hlen : |η - -Z| ≤ 2 * Z := by
      rw [show η - -Z = η + Z by ring, abs_of_nonneg (by linarith only [hη.1])]
      linarith only [hη.2]
    have hd'_mZ : |d' (-Z)| ≤ ε_end + 120 * (4 * C_lam + 2) * N_col / P_b := by
      have he : d' (-Z) = us' (-Z) + v' (xof P_b innerC0 (-Z)) / P_b := by simp only [d', us']; ring
      rw [he]; exact (abs_add_le _ _).trans (add_le_add hus'_cold hv'_cold)
    have htri := abs_sub_abs_le_abs_sub (d' η) (d' (-Z))
    have hmul : (24 * a * N_strip / P_b) * |η - -Z| ≤ 2 * Z * (24 * a * N_strip / P_b) := by
      rw [mul_comm (2 * Z)]; exact mul_le_mul_of_nonneg_left hlen (by positivity)
    simp only [B_d_step]; linarith only [htri, hd'_mZ, hmv, hmul]
  set d_star : ℝ := d Z
  have hBd0 : 0 ≤ B_d := le_trans (by positivity) hBd_le
  have hd_diff : ∀ η ∈ Icc (-Z) Z, |d η - d_star| ≤ B_d := by
    intro η hη
    have hZm : Z ∈ Icc (-Z) Z := ⟨by linarith only [hZ0], le_rfl⟩
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := d) (f' := d')
      (s := Icc (-Z) Z) (C := B_d_step)
      (fun t ht => (hd_d1 t ht).hasDerivWithinAt)
      (fun t ht => by rw [Real.norm_eq_abs]; exact hd'_bd t ht)
      (convex_Icc (-Z) Z) hZm hη
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
    have hlen : |η - Z| ≤ 2 * Z := by
      rw [abs_of_nonpos (by linarith only [hη.2])]; linarith only [hη.1]
    calc |d η - d_star| ≤ B_d_step * |η - Z| := hmv
      _ ≤ B_d_step * (2 * Z) := mul_le_mul_of_nonneg_left hlen hBd_step0
      _ = 2 * Z * B_d_step := mul_comm _ _
      _ ≤ B_d := hBd_le
  have hd_star_crude : |d_star| ≤ N_strip := by
    have hxp0 : 0 ≤ xof P_b innerC0 Z := by linarith only [hxm_pos, hxm_le_xp]
    have hZm : Z ∈ Icc (-Z) Z := ⟨by linarith only [hZ0], le_rfl⟩
    have hsb := hstrip_bd Z hZm
    simp only [d_star, d]
    calc |u (xof P_b innerC0 Z) + v (xof P_b innerC0 Z)|
        ≤ |u (xof P_b innerC0 Z)| + |v (xof P_b innerC0 Z)| := abs_add_le _ _
      _ ≤ N_strip := by
          rw [hu_norm _ hxp0, hv_norm _ hxp0]
          linarith only [hsb,
            norm_nonneg (ouRepD ha φX.1 (xof P_b innerC0 Z) / (Ps : ℂ)),
            norm_nonneg (ouRepD ha φX.2 (xof P_b innerC0 Z) / (Ps : ℂ))]
  -- Step 3: Rewrite `us''` as `innerQ * (1 - innerTheta) * us + innerQ * innerTheta * d_star + F_err`
  set F_err : ℝ → ℝ := fun η =>
    us'' η - innerQ η * (1 - innerTheta η) * us η - innerQ η * innerTheta η * d_star
  have hBF0 : 0 ≤ B_F := le_trans
    (add_nonneg (add_nonneg (div_nonneg (by positivity) hPb0.le)
      (mul_nonneg (by linarith only [hZ0]) hBd0))
      (mul_nonneg (mul_nonneg (by linarith only [hZ0]) hδb0) hNstrip0)) hBF_le
  have hFerr_c : ContinuousOn F_err (Icc (-Z) Z) := by
    have hx_c : ContinuousOn (fun η => xof P_b innerC0 η) (Icc (-Z) Z) := by unfold xof; fun_prop
    have hus''_c : ContinuousOn us'' (Icc (-Z) Z) := by
      have hu_c : ContinuousOn (fun η => u (xof P_b innerC0 η)) (Icc (-Z) Z) :=
        fun η hη => (hus_d1 η hη).continuousAt.continuousWithinAt
      have hv_c : ContinuousOn (fun η => v (xof P_b innerC0 η)) (Icc (-Z) Z) :=
        ((Complex.continuous_re.comp_continuousOn
          (ouRep_spec ha (mem_formDomain_of_ouDomain ha w2)).1).comp hx_c fun η hη =>
          mem_Ici.mpr (by linarith only [(hx_bd η hη).1]))
      have hu'_c : ContinuousOn (fun η => u' (xof P_b innerC0 η)) (Icc (-Z) Z) :=
        ((Complex.continuous_re.comp_continuousOn (ouRep_domain ha w1).1).comp hx_c fun η hη =>
          mem_Ici.mpr (by linarith only [(hx_bd η hη).1]))
      exact (((((continuousOn_const.mul hx_c).mul hu'_c).add
        (((hPEc.continuousOn.comp hx_c (mapsTo_univ _ _)).add continuousOn_const |>.sub
          continuousOn_const).mul hu_c)).add
        ((hPFc.continuousOn.comp hx_c (mapsTo_univ _ _)).mul hv_c)).div_const (ν * P_b ^ 2))
    have hus_c : ContinuousOn us (Icc (-Z) Z) := fun η hη => (hus_d1 η hη).continuousAt.continuousWithinAt
    have hq_c : Continuous innerQ := (continuous_exp.comp continuous_innerTheta.neg).div_const 2
    exact (hus''_c.sub ((hq_c.continuousOn.mul (continuousOn_const.sub continuous_innerTheta.continuousOn)).mul
      hus_c)).sub ((hq_c.continuousOn.mul continuous_innerTheta.continuousOn).mul continuousOn_const)
  have hFerr_bd : ∀ η ∈ Icc (-Z) Z, |F_err η| ≤ B_F := by
    intro η hη
    obtain ⟨hx_lo, hx_hi⟩ := hx_bd η hη
    have hx0 : 0 ≤ xof P_b innerC0 η := by linarith only [hx_lo]
    obtain ⟨hu_b, -, hu'_b, -⟩ := hstrip_comp η hη
    have hpr := hprof_b η hη
    have hq_d : |Pr.E (xof P_b innerC0 η) / (ν * P_b ^ 2) - innerQ η| ≤ δ_b :=
      le_trans (le_add_of_nonneg_right (abs_nonneg _)) hpr
    have hf_d : |f (xof P_b innerC0 η) - innerTheta η| ≤ δ_b :=
      le_trans (le_add_of_nonneg_left (abs_nonneg _)) hpr
    have hθ_bd : innerTheta η ≤ Z + 1 := by
      have h1 := innerTheta_le_one_add_abs η; have h2 : |η| ≤ Z := abs_le.mpr hη; linarith only [h1, h2]
    have hq_le : innerQ η ≤ 1 / 2 := by
      unfold innerQ; have : exp (-innerTheta η) ≤ 1 := exp_le_one_iff.mpr (by linarith only [innerTheta_pos η])
      linarith only [this]
    have hq_pos : 0 < innerQ η := by unfold innerQ; positivity
    have hqb_le : Pr.E (xof P_b innerC0 η) / (ν * P_b ^ 2) ≤ 2 := by
      have := (abs_le.mp hq_d).2; linarith only [this, hq_le, hδb1]
    have hqb_nn : 0 ≤ Pr.E (xof P_b innerC0 η) / (ν * P_b ^ 2) :=
      div_nonneg (hDir.hE _ hx0).1 (by positivity)
    have hf_bd : |f (xof P_b innerC0 η)| ≤ Z + 2 := by
      have h1 := (abs_le.mp hf_d).2
      rw [abs_of_pos (hDir.henv _ hx0).1]; linarith only [h1, hθ_bd, hδb1]
    have h1mf_bd : |1 - f (xof P_b innerC0 η)| ≤ Z + 3 :=
      (abs_sub 1 _).trans (by rw [abs_one]; linarith only [hf_bd])
    have he_F : Pr.F (xof P_b innerC0 η) = Pr.E (xof P_b innerC0 η) * f (xof P_b innerC0 η) :=
      hDir.hF _ hx0
    have he_v : v (xof P_b innerC0 η) = d_star + (d η - d_star) - us η := by
      simp only [d, us]; ring
    have hsplit_F : F_err η =
        (a * xof P_b innerC0 η * u' (xof P_b innerC0 η) + (lam - Pr.μ) * us η) / (ν * P_b ^ 2) +
        (Pr.E (xof P_b innerC0 η) / (ν * P_b ^ 2)) * f (xof P_b innerC0 η) * (d η - d_star) +
        ((Pr.E (xof P_b innerC0 η) / (ν * P_b ^ 2) - innerQ η) * (1 - f (xof P_b innerC0 η)) -
          innerQ η * (f (xof P_b innerC0 η) - innerTheta η)) * us η +
        ((Pr.E (xof P_b innerC0 η) / (ν * P_b ^ 2) - innerQ η) * f (xof P_b innerC0 η) +
          innerQ η * (f (xof P_b innerC0 η) - innerTheta η)) * d_star := by
      simp only [F_err, us'', he_F, he_v, us]; field_simp [hν0.ne', hPb0.ne']; ring
    rw [hsplit_F]
    have r1 : |(a * xof P_b innerC0 η * u' (xof P_b innerC0 η) + (lam - Pr.μ) * us η) / (ν * P_b ^ 2)| ≤
        (16 * a * N_strip + 4 * N_strip) / P_b := by
      rw [abs_div, abs_of_pos (by positivity : 0 < ν * P_b ^ 2)]
      have h1 : |a * xof P_b innerC0 η * u' (xof P_b innerC0 η)| ≤ 4 * a * P_b * N_strip := by
        rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_nonneg hx0]
        calc a * xof P_b innerC0 η * |u' (xof P_b innerC0 η)|
            ≤ a * 2 * (2 * P_b * N_strip) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hx_hi ha.le) hu'_b (abs_nonneg _) (by positivity)
          _ = 4 * a * P_b * N_strip := by ring
      have h2 : |(lam - Pr.μ) * us η| ≤ 2 * P_b * N_strip := by
        rw [abs_mul]
        have hlm : |lam - Pr.μ| ≤ 2 := by
          rw [hPr_μ]; exact (abs_sub lam μ).trans (by rw [abs_of_pos hμ0]; linarith only [hlam1, hμ1])
        calc |lam - Pr.μ| * |us η| ≤ 2 * N_strip := mul_le_mul hlm hu_b (abs_nonneg _) (by norm_num)
          _ ≤ 2 * P_b * N_strip := by nlinarith only [hPb1, hNstrip0]
      calc |a * xof P_b innerC0 η * u' (xof P_b innerC0 η) + (lam - Pr.μ) * us η| / (ν * P_b ^ 2)
          ≤ (4 * a * P_b * N_strip + 2 * P_b * N_strip) / (ν * P_b ^ 2) :=
            div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add h1 h2)) (by positivity)
        _ = ν⁻¹ * ((4 * a * N_strip + 2 * N_strip) / P_b) := by field_simp [hν0.ne', hPb0.ne']
        _ ≤ 2 * ((4 * a * N_strip + 2 * N_strip) / P_b) := mul_le_mul_of_nonneg_right hνi (by positivity)
        _ ≤ (16 * a * N_strip + 4 * N_strip) / P_b := by
            have h1 : 0 ≤ 8 * a * N_strip / P_b := by positivity
            have h2 : 2 * ((4 * a * N_strip + 2 * N_strip) / P_b) + 8 * a * N_strip / P_b =
                (16 * a * N_strip + 4 * N_strip) / P_b := by ring
            linarith only [h1, h2]
    have r2 : |(Pr.E (xof P_b innerC0 η) / (ν * P_b ^ 2)) * f (xof P_b innerC0 η) * (d η - d_star)| ≤
        4 * (Z + 3) * B_d := by
      rw [abs_mul, abs_mul, abs_of_nonneg hqb_nn]
      calc (Pr.E (xof P_b innerC0 η) / (ν * P_b ^ 2)) * |f (xof P_b innerC0 η)| * |d η - d_star|
          ≤ 2 * (Z + 2) * B_d :=
            mul_le_mul (mul_le_mul hqb_le hf_bd (abs_nonneg _) (by norm_num)) (hd_diff η hη)
              (abs_nonneg _) (by positivity)
        _ ≤ 4 * (Z + 3) * B_d := by nlinarith only [hZ0, hBd0]
    have r3 : |((Pr.E (xof P_b innerC0 η) / (ν * P_b ^ 2) - innerQ η) * (1 - f (xof P_b innerC0 η)) -
        innerQ η * (f (xof P_b innerC0 η) - innerTheta η)) * us η| ≤ (Z + 4) * δ_b * N_strip := by
      rw [abs_mul]
      refine mul_le_mul ?_ hu_b (abs_nonneg _) (by positivity)
      have h1 := abs_sub ((Pr.E (xof P_b innerC0 η) / (ν * P_b ^ 2) - innerQ η) * (1 - f (xof P_b innerC0 η)))
        (innerQ η * (f (xof P_b innerC0 η) - innerTheta η))
      rw [abs_mul, abs_mul, abs_of_pos hq_pos] at h1
      have h2 := mul_le_mul hq_d h1mf_bd (abs_nonneg _) hδb0
      have h3 := mul_le_mul hq_le hf_d (abs_nonneg _) (by norm_num)
      linarith only [h1, h2, h3, hδb0]
    have r4 : |((Pr.E (xof P_b innerC0 η) / (ν * P_b ^ 2) - innerQ η) * f (xof P_b innerC0 η) +
        innerQ η * (f (xof P_b innerC0 η) - innerTheta η)) * d_star| ≤ (Z + 3) * δ_b * N_strip := by
      rw [abs_mul]
      refine mul_le_mul ?_ hd_star_crude (abs_nonneg _) (by positivity)
      have h1 := abs_add_le ((Pr.E (xof P_b innerC0 η) / (ν * P_b ^ 2) - innerQ η) * f (xof P_b innerC0 η))
        (innerQ η * (f (xof P_b innerC0 η) - innerTheta η))
      rw [abs_mul, abs_mul, abs_of_pos hq_pos] at h1
      have h2 := mul_le_mul hq_d hf_bd (abs_nonneg _) hδb0
      have h3 := mul_le_mul hq_le hf_d (abs_nonneg _) (by norm_num)
      linarith only [h1, h2, h3, hδb0]
    have a1 := abs_add_le
      ((a * xof P_b innerC0 η * u' (xof P_b innerC0 η) + (lam - Pr.μ) * us η) / (ν * P_b ^ 2) +
        (Pr.E (xof P_b innerC0 η) / (ν * P_b ^ 2)) * f (xof P_b innerC0 η) * (d η - d_star) +
        ((Pr.E (xof P_b innerC0 η) / (ν * P_b ^ 2) - innerQ η) * (1 - f (xof P_b innerC0 η)) -
          innerQ η * (f (xof P_b innerC0 η) - innerTheta η)) * us η)
      (((Pr.E (xof P_b innerC0 η) / (ν * P_b ^ 2) - innerQ η) * f (xof P_b innerC0 η) +
        innerQ η * (f (xof P_b innerC0 η) - innerTheta η)) * d_star)
    have a2 := abs_add_le
      ((a * xof P_b innerC0 η * u' (xof P_b innerC0 η) + (lam - Pr.μ) * us η) / (ν * P_b ^ 2) +
        (Pr.E (xof P_b innerC0 η) / (ν * P_b ^ 2)) * f (xof P_b innerC0 η) * (d η - d_star))
      (((Pr.E (xof P_b innerC0 η) / (ν * P_b ^ 2) - innerQ η) * (1 - f (xof P_b innerC0 η)) -
        innerQ η * (f (xof P_b innerC0 η) - innerTheta η)) * us η)
    have a3 := abs_add_le
      ((a * xof P_b innerC0 η * u' (xof P_b innerC0 η) + (lam - Pr.μ) * us η) / (ν * P_b ^ 2))
      ((Pr.E (xof P_b innerC0 η) / (ν * P_b ^ 2)) * f (xof P_b innerC0 η) * (d η - d_star))
    have hsum_z : (Z + 4) * δ_b * N_strip + (Z + 3) * δ_b * N_strip = (2 * Z + 7) * δ_b * N_strip := by ring
    linarith only [a1, a2, a3, r1, r2, r3, r4, hsum_z, hBF_le]
  -- Step 4: Apply `inner_d_star_and_profile_at` on `[-Z, Z]`!
  set ε_hot : ℝ := 2 * N_h * Ps ^ (-(4 : ℝ))
  have hε_hot0 : 0 ≤ ε_hot := by positivity
  have huhot : |us Z| + |us' Z| ≤ ε_hot := by
    have hxp0 : 0 < xof P_b innerC0 Z := lt_of_lt_of_le hxm_pos hxm_le_xp
    obtain ⟨hu1, hu2⟩ := hhot_u
    have h1 : |us Z| ≤ N_h * Ps ^ (-(4 : ℝ)) := by simp only [us, hu_norm _ hxp0.le]; exact hu1
    have h2 : |us' Z| ≤ N_h * Ps ^ (-(4 : ℝ)) := by
      simp only [us']; rw [abs_div, abs_of_pos hPb0, hu'_norm _ hxp0]
      exact (div_le_self (norm_nonneg _) hPb1).trans hu2
    simp only [ε_hot]; linarith only [h1, h2]
  have hucold : |us (-Z)| ≤ N_strip := (hstrip_comp (-Z) ⟨le_rfl, by linarith only [hZ0]⟩).1
  obtain ⟨hd_star_sharp, hu_prof⟩ := inner_d_star_and_profile_at (d_star := d_star)
    hZ1 hε_end0 hε_hot0 hBF0 hNstrip0 hZV
    (fun η hη => (hus_d1 η hη).continuousAt.continuousWithinAt)
    (fun η hη => (hus_d2 η hη).continuousAt.continuousWithinAt)
    hFerr_c
    (fun η hη => hus_d1 η ⟨hη.1.le, hη.2.le⟩)
    (fun η hη => hus_d2 η ⟨hη.1.le, hη.2.le⟩)
    (fun η _ => by simp only [F_err]; ring)
    hFerr_bd hucold hus'_cold huhot
  have hd_star_le_Bu : |d_star| ≤ B_u := by
    set S_d : ℝ := 4 * ε_hot + ε_end + fundY1' (-Z) * N_strip + 2 * Z * B_F
    have hSd0 : 0 ≤ S_d := by
      have hf'0 : 0 ≤ fundY1' (-Z) := fundY1'_nonneg (-Z)
      exact add_nonneg (add_nonneg (add_nonneg (by positivity) hε_end0) (mul_nonneg hf'0 hNstrip0))
        (mul_nonneg (by linarith only [hZ0]) hBF0)
    have he1 : (1 : ℝ) ≤ exp 1 := by have := Real.exp_one_gt_d9; linarith only [this]
    have h1 : 4 * S_d ≤ 64 * exp 1 * (B_F + 2 * S_d) := by nlinarith only [hSd0, hBF0, he1]
    have hnn1 : 0 ≤ 4 * Z * (ε_end + fundY1' (-Z) * N_strip + Z * (B_F + 2 * S_d)) := by
      have hf'0 : 0 ≤ fundY1' (-Z) := fundY1'_nonneg (-Z)
      exact mul_nonneg (by linarith only [hZ0])
        (add_nonneg (add_nonneg hε_end0 (mul_nonneg hf'0 hNstrip0))
          (mul_nonneg hZ0 (add_nonneg hBF0 (by linarith only [hSd0]))))
    have hnn2 : 0 ≤ 32 * exp 1 * ε_hot := by positivity
    exact hd_star_sharp.trans ((h1.trans (by linarith only [hnn1, hnn2])).trans hBu_le)
  set τ : ℝ := us 0 / (-fundY1 0)
  have hτ_bd : |τ| ≤ 2 * N_strip := by
    have hh0 : (1 / 2 : ℝ) ≤ -fundY1 0 := by linarith only [innerTheta_deriv_le_neg_half (le_refl (0 : ℝ))]
    have h0m : (0 : ℝ) ∈ Icc (-Z) Z := ⟨by linarith only [hZ0], hZ0⟩
    have hu0 : |us 0| ≤ N_strip := (hstrip_comp 0 h0m).1
    simp only [τ]; rw [abs_div, abs_of_pos (by linarith only [hh0] : 0 < -fundY1 0),
      div_le_iff₀ (by linarith only [hh0] : 0 < -fundY1 0)]
    nlinarith only [hu0, hh0, hNstrip0]
  refine ⟨τ, hτ_bd, fun η hη => ?_⟩
  have hup : |us η - τ * (-fundY1 η)| ≤ B_u := by
    refine (hu_prof η hη).trans ?_
    have heq : 4 * (4 * ε_hot + ε_end + fundY1' (-Z) * N_strip + 2 * Z * B_F) / 2 =
        2 * (4 * ε_hot + ε_end + fundY1' (-Z) * N_strip + 2 * Z * B_F) := by ring
    rw [heq]; exact hBu_le
  refine ⟨hup, ?_⟩
  have he : v (xof P_b innerC0 η) - τ * fundY1 η =
      (d η - d_star) + d_star - (us η - τ * (-fundY1 η)) := by simp only [d, us]; ring
  change |v (xof P_b innerC0 η) - τ * fundY1 η| ≤ _
  rw [he]
  have a2 := abs_sub ((d η - d_star) + d_star) (us η - τ * (-fundY1 η))
  have a3 := abs_add_le (d η - d_star) d_star
  linarith only [a2, a3, hup, hd_diff η hη, hd_star_le_Bu]

set_option maxHeartbeats 1200000 in
/-- **Step B of `centralpinv4:theorem` (pin coefficient + full `Y₀`-norm bound from strip
approximation)**: given `τ` (`|τ| ≤ 2 * N_strip`) and an opaque uniform strip error `B_χ0` for
`φ - (τ / P_b) • F_a` on `[-Z, Z]`, proves `pinX (pinProj F_a φ) = 0`,
`‖pinX φ‖ ≤ (2 * N_strip + C_pin_ω * B_χ0) / P_b`, and the 3-region `y0Norm` bound. -/
theorem centralpin_from_strip_at
    {a ν μ Ps P_b Cq M Z N_col N_strip N_h C_Fa C_hc C_pin_ω δ_Fa B_u B_v B_χ0 τ : ℝ}
    {Pr : CoupledProfile} {f f' w' ω : ℝ → ℝ}
    (ha : 0 < a) (ha800 : 800 ≤ a) (hν2 : ν < 1)
    (hDir : DirectHyp a ν μ Ps innerC0 Cq Pr.E Pr.F f f')
    (hCq0 : 0 ≤ Cq) (hPb : 160801 ≤ P_b) (hPs_hi : Ps ≤ 2 * P_b)
    (hZ100 : 100 ≤ Z) (hZM : M * log P_b ≤ Z)
    (hZP : Z + 3 ≤ P_b / 2) (hZa_P : a * (Z + 2) ≤ P_b)
    (hZ_cold : xof P_b innerC0 (-Z) ≤ stripX Ps (-(100 * log Ps)))
    (_hNcol0 : 0 ≤ N_col) (hNstrip0 : 0 ≤ N_strip) (hNh0 : 0 ≤ N_h)
    (hCFa0 : 0 ≤ C_Fa) (_hChc0 : 0 ≤ C_hc) (hCpin0 : 0 ≤ C_pin_ω)
    (hδFa0 : 0 ≤ δ_Fa) (hBu0 : 0 ≤ B_u) (_hBv0 : 0 ≤ B_v)
    (hBχ0_u : B_u + 2 * N_strip * δ_Fa ≤ B_χ0) (hBχ0_v : B_v + 2 * N_strip * δ_Fa ≤ B_χ0)
    (hτ_bd : |τ| ≤ 2 * N_strip)
    (φ : (ouDomain ha).prod (ouDomain ha))
    (hstar : star (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = φ)
    (hφ_norm : ‖(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ ≤ N_col)
    (hstrip_approx : ∀ η ∈ Icc (-Z) Z,
      |(ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (xof P_b innerC0 η)).re -
        τ * (-fundY1 η)| ≤ B_u ∧
      |(ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 (xof P_b innerC0 η)).re -
        τ * fundY1 η| ≤ B_v)
    (hhot_Eu : ∀ x ≥ xof P_b innerC0 Z,
      Pr.E x * ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ^ 2 ≤
        N_h ^ 2 * Ps ^ (-(6 : ℝ)))
    (hFa_dom : R10.pairFormDomain ha (R10.refCol a f' w'))
    (hFa_rep : ∀ x ≥ 0, ouRep ha (R10.refCol a f' w').1 x = ((-(x * f' x) : ℝ) : ℂ) ∧
      ouRep ha (R10.refCol a f' w').2 x = ((-(x * w' x) - 2 : ℝ) : ℂ))
    (hFa_X : ‖(R10.refCol a f' w').1‖ ≤ C_Fa * P_b)
    (hFa_strip : ∀ x ∈ R10.obsStrip P_b M,
      ‖ouRep ha (R10.refCol a f' w').1 x‖ ≤ C_Fa * P_b ∧
      ‖ouRep ha (R10.refCol a f' w').2 x‖ ≤ C_Fa * P_b)
    (hFa_se : a ^ (-(1 / 4 : ℝ)) *
      ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) (R10.refCol a f' w').1‖ ≤ C_hc * P_b)
    (hFa_approx : ∀ η ∈ Icc (-Z) Z,
      |(-(xof P_b innerC0 η * f' (xof P_b innerC0 η))) / P_b - (-fundY1 η)| ≤ δ_Fa ∧
      |(-(xof P_b innerC0 η * w' (xof P_b innerC0 η)) - 2) / P_b - fundY1 η| ≤ δ_Fa)
    (hFa_hot : ∀ x ≥ xof P_b innerC0 Z, Pr.E x * (x * f' x) ^ 2 ≤ 1)
    (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hpin_pos : ∀ x, |innerC0 + P_b * (x - 1)| ≤ 1 → 0 < x)
    (hpin_mem : ∀ x, |innerC0 + P_b * (x - 1)| ≤ 1 → x ∈ R10.obsStrip P_b M)
    (hpin_C : |R10.pinNormDenom ω P_b w'|⁻¹ * |∫ η, ω η * deriv innerTheta η|⁻¹ * (∫ η, |ω η|) ≤ C_pin_ω)
    (hpin_Fa : R10.pinX ha ω P_b w' (R10.refCol a f' w') = 1) :
    let Fa := R10.refCol a f' w'
    R10.pinX ha ω P_b w' (R10.pinProj ha ω P_b w' Fa (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))) = 0 ∧
    ‖R10.pinX ha ω P_b w' (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ ≤
      (2 * N_strip + C_pin_ω * B_χ0) / P_b ∧
    R10.y0Norm ha Pr P_b M (R10.pinProj ha ω P_b w' Fa (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))) ≤
      (1 + C_pin_ω * C_Fa + C_pin_ω * C_hc) * B_χ0 +
        √Cq * Ps ^ (-(49 : ℝ)) * (N_col + 2 * N_strip * C_Fa) +
        60 * a * √(Z * 2) * B_χ0 +
        (6 * N_h * Ps ^ (-(3 : ℝ)) + 8 * N_strip / P_b) := by
  have ha1 : 1 ≤ a := by linarith only [ha800]
  have hPb0 : 0 < P_b := by linarith only [hPb]
  have hPs_big : 160801 ≤ Ps := P_large hDir.ha hDir.hPa.1
  have hPs0 : 0 < Ps := by linarith only [hPs_big]
  have hZ0 : 0 ≤ Z := by linarith only [hZ100]
  have hc0 := innerC0_bounds
  have hBχ0_0 : 0 ≤ B_χ0 := le_trans (by positivity) hBχ0_u
  set Fa := R10.refCol a f' w'
  set φX : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a) := φ.1
  have hφ_dom : R10.pairFormDomain ha φX := R10.pairFormDomain.of_ouDomain φ.2
  have hpin_zero : R10.pinX ha ω P_b w' (R10.pinProj ha ω P_b w' Fa φX) = 0 := by
    unfold R10.pinProj
    rw [sub_eq_add_neg, ← neg_one_smul ℂ,
      R10.pinX_add hPb0 hω hωs hφ_dom.2 ((hFa_dom.smul _).smul (-1 : ℂ)).2,
      R10.pinX_smul hPb0 hω hωs (-1) (hFa_dom.smul _).2,
      R10.pinX_smul hPb0 hω hωs _ hFa_dom.2, hpin_Fa]
    ring
  have hx_bd : ∀ η ∈ Icc (-Z) Z, 1 / 2 ≤ xof P_b innerC0 η ∧ xof P_b innerC0 η ≤ 2 := by
    intro η hη
    have hdiff : xof P_b innerC0 η - 1 = (η - innerC0) / P_b := by unfold xof; ring
    have habs : |xof P_b innerC0 η - 1| ≤ 1 / 2 := by
      rw [hdiff, abs_div, abs_of_pos hPb0, div_le_iff₀ hPb0]
      have h1 := abs_sub η innerC0
      have h2 : |η| ≤ Z := abs_le.mpr hη
      have h3 : |innerC0| ≤ 2 := abs_le.mpr ⟨by linarith only [hc0.1], by linarith only [hc0.2]⟩
      linarith only [h1, h2, h3, hZP]
    have h4 := abs_le.mp habs
    exact ⟨by linarith only [h4.1], by linarith only [h4.2]⟩
  have hxm_pos : 0 < xof P_b innerC0 (-Z) := by
    linarith only [(hx_bd (-Z) ⟨le_rfl, by linarith only [hZ0]⟩).1]
  have hxm_le_xp : xof P_b innerC0 (-Z) ≤ xof P_b innerC0 Z := by
    unfold xof; linarith only [div_le_div_of_nonneg_right (by linarith only [hZ0] : -Z - innerC0 ≤ Z - innerC0) hPb0.le]
  have hxm_le1 : xof P_b innerC0 (-Z) ≤ 1 := hZ_cold.trans (xi_minus_le_one hDir).1
  set w1 : ouDomain ha := ⟨φX.1, (Submodule.mem_prod.mp φ.2).1⟩
  set w2 : ouDomain ha := ⟨φX.2, (Submodule.mem_prod.mp φ.2).2⟩
  have h1_0 := (ouRep_re_of_star ha w1 (congrArg Prod.fst hstar)).1
  have h2_0 := (ouRep_re_of_star ha w2 (congrArg Prod.snd hstar)).1
  set u : ℝ → ℝ := fun x => (ouRep ha φX.1 x).re
  set v : ℝ → ℝ := fun x => (ouRep ha φX.2 x).re
  have hu_norm : ∀ x ≥ 0, |u x| = ‖ouRep ha φX.1 x‖ := fun x hx => (h1_0 x hx).2.symm
  set c0 : ℂ := ((τ / P_b : ℝ) : ℂ)
  set χ0 : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a) := φX - c0 • Fa
  have hχ0_dom : R10.pairFormDomain ha χ0 := hφ_dom.sub (hFa_dom.smul c0)
  have hχ0_rep : ∀ x ≥ 0,
      ouRep ha χ0.1 x = (((u x - τ * (-(x * f' x) / P_b)) : ℝ) : ℂ) ∧
      ouRep ha χ0.2 x = (((v x - τ * ((-(x * w' x) - 2) / P_b)) : ℝ) : ℂ) := by
    intro x hx
    have h1 := ouRep_sub_of_mem ha hφ_dom.1 (hFa_dom.smul c0).1 hχ0_dom.1 hx
    have h2 := ouRep_sub_of_mem ha hφ_dom.2 (hFa_dom.smul c0).2 hχ0_dom.2 hx
    have hs1 := ouRep_smul_of_mem ha c0 hFa_dom.1 (hFa_dom.smul c0).1 hx
    have hs2 := ouRep_smul_of_mem ha c0 hFa_dom.2 (hFa_dom.smul c0).2 hx
    have hφ1 : ouRep ha φX.1 x = ((u x : ℝ) : ℂ) := (h1_0 x hx).1
    have hφ2 : ouRep ha φX.2 x = ((v x : ℝ) : ℂ) := (h2_0 x hx).1
    obtain ⟨hFa1, hFa2⟩ := hFa_rep x hx
    constructor
    · change ouRep ha (φX.1 - (c0 • Fa).1) x = _
      rw [h1, Prod.smul_fst, hs1, hφ1, hFa1]; simp only [c0]; push_cast; ring
    · change ouRep ha (φX.2 - (c0 • Fa).2) x = _
      rw [h2, Prod.smul_snd, hs2, hφ2, hFa2]; simp only [c0]; push_cast; ring
  have hχ0_strip_Z : ∀ η ∈ Icc (-Z) Z,
      ‖ouRep ha χ0.1 (xof P_b innerC0 η)‖ ≤ B_χ0 ∧ ‖ouRep ha χ0.2 (xof P_b innerC0 η)‖ ≤ B_χ0 := by
    intro η hη
    have hx0 : 0 ≤ xof P_b innerC0 η := by linarith only [(hx_bd η hη).1]
    obtain ⟨hr1, hr2⟩ := hχ0_rep _ hx0
    obtain ⟨hF1, hF2⟩ := hFa_approx η hη
    obtain ⟨hup, hvp⟩ := hstrip_approx η hη
    rw [hr1, hr2, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    constructor
    · have he : u (xof P_b innerC0 η) - τ * (-(xof P_b innerC0 η * f' (xof P_b innerC0 η)) / P_b) =
          (u (xof P_b innerC0 η) - τ * (-fundY1 η)) -
            τ * ((-(xof P_b innerC0 η * f' (xof P_b innerC0 η))) / P_b - (-fundY1 η)) := by ring
      rw [he]
      have h1 := abs_sub (u (xof P_b innerC0 η) - τ * (-fundY1 η))
        (τ * ((-(xof P_b innerC0 η * f' (xof P_b innerC0 η))) / P_b - (-fundY1 η)))
      rw [abs_mul] at h1
      have h2 := mul_le_mul hτ_bd hF1 (abs_nonneg _) (by positivity)
      linarith only [h1, h2, hup, hBχ0_u]
    · have he : v (xof P_b innerC0 η) - τ * ((-(xof P_b innerC0 η * w' (xof P_b innerC0 η)) - 2) / P_b) =
          (v (xof P_b innerC0 η) - τ * fundY1 η) -
            τ * ((-(xof P_b innerC0 η * w' (xof P_b innerC0 η)) - 2) / P_b - fundY1 η) := by ring
      rw [he]
      have h1 := abs_sub (v (xof P_b innerC0 η) - τ * fundY1 η)
        (τ * ((-(xof P_b innerC0 η * w' (xof P_b innerC0 η)) - 2) / P_b - fundY1 η))
      rw [abs_mul] at h1
      have h2 := mul_le_mul hτ_bd hF2 (abs_nonneg _) (by positivity)
      linarith only [h1, h2, hvp, hBχ0_v]
  -- Hence `stripSup ha P_b M χ0 ≤ B_χ0` (since `obsStrip P_b M ⊆ xof [-Z, Z]`)
  have hχ0_sup : R10.stripSup ha P_b M χ0 ≤ B_χ0 := by
    refine R10.stripSup_le hBχ0_0 fun x hx => ?_
    obtain ⟨_, η, hηM, rfl⟩ := (R10.mem_obsStrip_iff_eta hPb0).mp hx
    exact hχ0_strip_Z η (abs_le.mp (hηM.trans hZM))
  -- Step 6: Compare `c = pinX φX` with `c0 = τ / P_b` via `c - c0 = pinX χ0`!
  set c : ℂ := R10.pinX ha ω P_b w' φX
  have hpin_diff : c - c0 = R10.pinX ha ω P_b w' χ0 := by
    change c - c0 = R10.pinX ha ω P_b w' (φX - c0 • Fa)
    conv_rhs =>
      rw [sub_eq_add_neg, ← neg_one_smul ℂ,
        R10.pinX_add hPb0 hω hωs hφ_dom.2 ((hFa_dom.smul c0).smul (-1 : ℂ)).2,
        R10.pinX_smul hPb0 hω hωs (-1) (hFa_dom.smul c0).2,
        R10.pinX_smul hPb0 hω hωs c0 hFa_dom.2, hpin_Fa]
    simp only [c]; ring
  have hc_diff_bd : ‖c - c0‖ ≤ C_pin_ω * B_χ0 / P_b := by
    rw [hpin_diff]
    have h1 := R10.pinX_bound_of_stripSup (w' := w') (M := M) hPb0 hω hωs hpin_pos hpin_mem hχ0_dom
    calc ‖R10.pinX ha ω P_b w' χ0‖
        ≤ (|R10.pinNormDenom ω P_b w'|⁻¹ * |∫ η, ω η * deriv innerTheta η|⁻¹ * (∫ η, |ω η|)) / P_b *
            R10.stripSup ha P_b M χ0 := h1
      _ ≤ (C_pin_ω / P_b) * B_χ0 :=
          mul_le_mul (div_le_div_of_nonneg_right hpin_C hPb0.le) hχ0_sup
            (R10.stripSup_nonneg _ _ _ _) (by positivity)
      _ = C_pin_ω * B_χ0 / P_b := by generalize B_χ0 = B; ring
  have hc_bd : ‖c‖ ≤ (2 * N_strip + C_pin_ω * B_χ0) / P_b := by
    have htri : ‖c‖ ≤ ‖c0‖ + ‖c - c0‖ := by
      have he : c = c0 + (c - c0) := by ring
      conv_lhs => rw [he]
      exact norm_add_le _ _
    have hc0_n : ‖c0‖ ≤ 2 * N_strip / P_b := by
      simp only [c0, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hPb0]
      exact div_le_div_of_nonneg_right hτ_bd hPb0.le
    calc ‖c‖ ≤ 2 * N_strip / P_b + C_pin_ω * B_χ0 / P_b := htri.trans (add_le_add hc0_n hc_diff_bd)
      _ = (2 * N_strip + C_pin_ω * B_χ0) / P_b := by generalize B_χ0 = B; ring
  -- Step 7: `y0Norm ha Pr P_b M (pinProj Fa φX)` via `χ = χ0 - (c - c0) • Fa` and 3-region `SE` bound on `χ0.1`
  set χ := R10.pinProj ha ω P_b w' Fa φX
  have hχ_eq : χ = χ0 - (c - c0) • Fa := by
    change φX - c • Fa = (φX - c0 • Fa) - (c - c0) • Fa
    rw [sub_smul]; abel
  have hχ_sup : R10.stripSup ha P_b M χ ≤ (1 + C_pin_ω * C_Fa) * B_χ0 := by
    rw [hχ_eq]
    have h1 := R10.stripSup_sub_le (M := M) hPb0 hχ0_dom (hFa_dom.smul (c - c0))
    have h2 := R10.stripSup_smul_le (M := M) hPb0 (c - c0) hFa_dom
    have hFa_s : R10.stripSup ha P_b M Fa ≤ C_Fa * P_b :=
      R10.stripSup_le (by positivity) hFa_strip
    have h3 : ‖c - c0‖ * R10.stripSup ha P_b M Fa ≤ C_pin_ω * C_Fa * B_χ0 := by
      calc ‖c - c0‖ * R10.stripSup ha P_b M Fa
          ≤ (C_pin_ω * B_χ0 / P_b) * (C_Fa * P_b) :=
            mul_le_mul hc_diff_bd hFa_s (R10.stripSup_nonneg _ _ _ _)
              (div_nonneg (mul_nonneg hCpin0 hBχ0_0) hPb0.le)
        _ = C_pin_ω * C_Fa * B_χ0 := by generalize B_χ0 = B; field_simp [hPb0.ne']
    exact (h1.trans (add_le_add hχ0_sup (h2.trans h3))).trans_eq (by generalize B_χ0 = B; ring)
  -- 3-region `SE` bound on `χ0.1`
  have hχ0_se : a ^ (-(1 / 4 : ℝ)) *
      ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) χ0.1‖ ≤
      √Cq * Ps ^ (-(49 : ℝ)) * (N_col + 2 * N_strip * C_Fa) +
      60 * a * √(Z * 2) * B_χ0 +
      (6 * N_h * Ps ^ (-(3 : ℝ)) + 8 * N_strip / P_b) := by
    have ha4_le1 : a ^ (-(1 / 4 : ℝ)) ≤ 1 := by
      have := rpow_le_rpow_of_exponent_le ha1 (by norm_num : -(1 / 4 : ℝ) ≤ 0)
      rwa [rpow_zero] at this
    -- Region 1 bound: `Pr.E x ≤ Cq * Ps ^ (-(98 : ℝ))` on `(0, x_-]`
    have hreg1 : ∀ x ∈ Ioc 0 (xof P_b innerC0 (-Z)), Pr.E x ≤ Cq * Ps ^ (-(98 : ℝ)) := fun x hx => by
      have h1 := hDir.hH4 x ⟨hx.1.le, hx.2.trans hZ_cold⟩
      rw [exp_neg_mul_log_eq_rpow hPs0] at h1
      have hP98 : Ps ^ 2 * Ps ^ (-(100 : ℝ)) = Ps ^ (-(98 : ℝ)) := by
        rw [← rpow_natCast Ps 2, ← rpow_add hPs0]; congr 1; push_cast; ring
      exact h1.trans_eq (by rw [mul_assoc, hP98])
    -- Region 2 bound: `gw a x * (Pr.E x * ‖ouRep ha χ0.1 x‖^2) ≤ 360 * a^2 * Ps * B_χ0^2` on `(x_-, x_+]`
    have hgw_xm : gw a (xof P_b innerC0 (-Z)) ≤ 360 * a ^ 2 / Ps := by
      have h1mx : 1 - xof P_b innerC0 (-Z) ≤ (Z + 2) / P_b := by
        have he : 1 - xof P_b innerC0 (-Z) = (Z + innerC0) / P_b := by unfold xof; ring
        rw [he]; exact div_le_div_of_nonneg_right (by linarith only [hc0.2]) hPb0.le
      have hdiff : a / 2 - a * xof P_b innerC0 (-Z) ^ 2 / 2 ≤ 1 := by
        have he : a / 2 - a * xof P_b innerC0 (-Z) ^ 2 / 2 =
            a * (1 + xof P_b innerC0 (-Z)) * (1 - xof P_b innerC0 (-Z)) / 2 := by ring
        rw [he, div_le_one two_pos]
        calc a * (1 + xof P_b innerC0 (-Z)) * (1 - xof P_b innerC0 (-Z))
            ≤ a * 2 * ((Z + 2) / P_b) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hxm_le1]) ha.le) h1mx
                (by linarith only [hxm_le1]) (by positivity)
          _ = 2 * (a * (Z + 2) / P_b) := by ring
          _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left ((div_le_one hPb0).mpr hZa_P) two_pos.le
          _ = 2 := by ring
      have he1 : exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith only [this]
      have hgw_e : gw a (xof P_b innerC0 (-Z)) ≤ 3 * exp (-(a / 2)) := by
        unfold gw
        have h1 : -(a * xof P_b innerC0 (-Z) ^ 2) / 2 ≤ 1 + -(a / 2) := by linarith only [hdiff]
        calc exp (-(a * xof P_b innerC0 (-Z) ^ 2) / 2) ≤ exp (1 + -(a / 2)) := exp_le_exp.mpr h1
          _ = exp 1 * exp (-(a / 2)) := exp_add _ _
          _ ≤ 3 * exp (-(a / 2)) := mul_le_mul_of_nonneg_right he1 (exp_pos _).le
      have hea : exp (-(a / 2)) ≤ 120 * a ^ 2 / Ps := by
        rw [le_div_iff₀ hPs0, mul_comm]; exact hDir.hm1.2
      calc gw a (xof P_b innerC0 (-Z)) ≤ 3 * (120 * a ^ 2 / Ps) :=
            hgw_e.trans (mul_le_mul_of_nonneg_left hea (by norm_num))
        _ = 360 * a ^ 2 / Ps := by ring
    have hreg2 : ∀ x ∈ Ioc (xof P_b innerC0 (-Z)) (xof P_b innerC0 Z),
        gw a x * (Pr.E x * ‖ouRep ha χ0.1 x‖ ^ 2) ≤ 360 * a ^ 2 * Ps * B_χ0 ^ 2 := by
      intro x hx
      have hgw_x : gw a x ≤ 360 * a ^ 2 / Ps := by
        refine (by
          unfold gw; apply exp_le_exp.mpr
          have hsq : xof P_b innerC0 (-Z) ^ 2 ≤ x ^ 2 := by nlinarith only [hxm_pos, hx.1]
          nlinarith only [ha, hsq] :
          gw a x ≤ gw a (xof P_b innerC0 (-Z))).trans hgw_xm
      have hEx : Pr.E x ≤ Ps ^ 2 := by
        have h1 := (hDir.hE x (hxm_pos.trans hx.1).le).2; nlinarith only [h1, hν2, sq_nonneg Ps]
      set η := innerC0 + P_b * (x - 1)
      have hxη : x = xof P_b innerC0 η := by simp only [η, xof]; field_simp [hPb0.ne']; ring
      have hη_mem : η ∈ Icc (-Z) Z := by
        have h1 : xof P_b innerC0 (-Z) ≤ x := hx.1.le
        have h2 : x ≤ xof P_b innerC0 Z := hx.2
        unfold xof at h1 h2
        constructor
        · have : (-Z - innerC0) / P_b ≤ x - 1 := by linarith only [h1]
          rw [div_le_iff₀ hPb0] at this; simp only [η]; linarith only [this]
        · have : x - 1 ≤ (Z - innerC0) / P_b := by linarith only [h2]
          rw [le_div_iff₀ hPb0] at this; simp only [η]; linarith only [this]
      have hχn : ‖ouRep ha χ0.1 x‖ ≤ B_χ0 := by rw [hxη]; exact (hχ0_strip_Z η hη_mem).1
      calc gw a x * (Pr.E x * ‖ouRep ha χ0.1 x‖ ^ 2)
          ≤ (360 * a ^ 2 / Ps) * (Ps ^ 2 * B_χ0 ^ 2) :=
            mul_le_mul hgw_x (mul_le_mul hEx (pow_le_pow_left₀ (norm_nonneg _) hχn 2)
              (sq_nonneg _) (sq_nonneg _)) (mul_nonneg (hDir.hE x (hxm_pos.trans hx.1).le).1 (sq_nonneg _))
              (by positivity)
        _ = 360 * a ^ 2 * Ps * B_χ0 ^ 2 := by generalize B_χ0 = B; field_simp [hPs0.ne']
    -- Region 3 bound: `Pr.E x * ‖ouRep ha χ0.1 x‖^2 ≤ 2 * N_h^2 * Ps^{-6} + 8 * N_strip^2 / P_b^2` on `(x_+, ∞)`
    have hreg3 : ∀ x > xof P_b innerC0 Z,
        Pr.E x * ‖ouRep ha χ0.1 x‖ ^ 2 ≤ 2 * N_h ^ 2 * Ps ^ (-(6 : ℝ)) + 8 * N_strip ^ 2 / P_b ^ 2 := by
      intro x hx
      have hx0 : 0 ≤ x := (hxm_pos.le.trans hxm_le_xp).trans hx.le
      have hEx0 : 0 ≤ Pr.E x := (hDir.hE x hx0).1
      rw [(hχ0_rep x hx0).1, Complex.norm_real, Real.norm_eq_abs]
      have hsq2 : |u x - τ * (-(x * f' x) / P_b)| ^ 2 ≤
          2 * |u x| ^ 2 + 2 * (|τ| / P_b) ^ 2 * (x * f' x) ^ 2 := by
        rw [sq_abs, sq_abs]
        have h1 : (u x - τ * (-(x * f' x) / P_b)) ^ 2 ≤
            2 * (u x) ^ 2 + 2 * (τ * (-(x * f' x) / P_b)) ^ 2 := by
          nlinarith only [sq_nonneg (u x + τ * (-(x * f' x) / P_b))]
        have h2 : (τ * (-(x * f' x) / P_b)) ^ 2 = (|τ| / P_b) ^ 2 * (x * f' x) ^ 2 := by
          rw [div_pow, sq_abs]; ring
        rw [h2] at h1
        linarith only [h1, show 2 * ((|τ| / P_b) ^ 2 * (x * f' x) ^ 2) =
          2 * (|τ| / P_b) ^ 2 * (x * f' x) ^ 2 by ring]
      have h1 : Pr.E x * (2 * |u x| ^ 2) ≤ 2 * N_h ^ 2 * Ps ^ (-(6 : ℝ)) := by
        rw [hu_norm x hx0]
        calc Pr.E x * (2 * ‖ouRep ha φX.1 x‖ ^ 2)
            = 2 * (Pr.E x * ‖ouRep ha φX.1 x‖ ^ 2) := by ring
          _ ≤ 2 * (N_h ^ 2 * Ps ^ (-(6 : ℝ))) := mul_le_mul_of_nonneg_left (hhot_Eu x hx.le) two_pos.le
          _ = 2 * N_h ^ 2 * Ps ^ (-(6 : ℝ)) := by ring
      have h2 : Pr.E x * (2 * (|τ| / P_b) ^ 2 * (x * f' x) ^ 2) ≤ 8 * N_strip ^ 2 / P_b ^ 2 := by
        have hτ2 : (|τ| / P_b) ^ 2 ≤ 4 * N_strip ^ 2 / P_b ^ 2 := by
          rw [div_pow]
          exact div_le_div_of_nonneg_right
            ((pow_le_pow_left₀ (abs_nonneg _) hτ_bd 2).trans_eq (by ring)) (sq_nonneg _)
        calc Pr.E x * (2 * (|τ| / P_b) ^ 2 * (x * f' x) ^ 2)
            = 2 * (|τ| / P_b) ^ 2 * (Pr.E x * (x * f' x) ^ 2) := by ring
          _ ≤ 2 * (4 * N_strip ^ 2 / P_b ^ 2) * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hτ2 two_pos.le) (hFa_hot x hx.le)
                (mul_nonneg hEx0 (sq_nonneg _)) (by positivity)
          _ = 8 * N_strip ^ 2 / P_b ^ 2 := by ring
      calc Pr.E x * |u x - τ * (-(x * f' x) / P_b)| ^ 2
          ≤ Pr.E x * (2 * |u x| ^ 2 + 2 * (|τ| / P_b) ^ 2 * (x * f' x) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq2 hEx0
        _ = Pr.E x * (2 * |u x| ^ 2) + Pr.E x * (2 * (|τ| / P_b) ^ 2 * (x * f' x) ^ 2) := by ring
        _ ≤ 2 * N_h ^ 2 * Ps ^ (-(6 : ℝ)) + 8 * N_strip ^ 2 / P_b ^ 2 := add_le_add h1 h2
    -- Apply `se_norm_le_of_three_regions`!
    have hse_raw := se_norm_le_of_three_regions ha ha1 hxm_pos hxm_le_xp
      (mul_nonneg hCq0 (rpow_nonneg hPs0.le _))
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg a)) hPs0.le) (sq_nonneg B_χ0))
      (add_nonneg (mul_nonneg (mul_nonneg two_pos.le (sq_nonneg N_h)) (rpow_nonneg hPs0.le _))
        (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg N_strip)) (sq_nonneg P_b)))
      (fun x hx => (hDir.hE x hx).1) hχ0_dom.1 hreg1 hreg2 hreg3
    have ht1 : √(Cq * Ps ^ (-(98 : ℝ))) * ‖χ0.1‖ ≤
        √Cq * Ps ^ (-(49 : ℝ)) * (N_col + 2 * N_strip * C_Fa) := by
      have hsq98 : √(Cq * Ps ^ (-(98 : ℝ))) = √Cq * Ps ^ (-(49 : ℝ)) := by
        rw [Real.sqrt_mul hCq0]
        congr 1
        have he : Ps ^ (-(98 : ℝ)) = (Ps ^ (-(49 : ℝ))) ^ 2 := by
          rw [← rpow_natCast _ 2, ← rpow_mul hPs0.le]; congr 1; push_cast; ring
        rw [he, Real.sqrt_sq (rpow_nonneg hPs0.le _)]
      have hχ0n : ‖χ0.1‖ ≤ N_col + 2 * N_strip * C_Fa := by
        change ‖φX.1 - c0 • Fa.1‖ ≤ _
        calc ‖φX.1 - c0 • Fa.1‖ ≤ ‖φX.1‖ + ‖c0‖ * ‖Fa.1‖ := by
              rw [← norm_smul]; exact norm_sub_le _ _
          _ ≤ N_col + (2 * N_strip / P_b) * (C_Fa * P_b) := by
              refine add_le_add ((norm_fst_le _).trans hφ_norm) ?_
              have hc0n : ‖c0‖ ≤ 2 * N_strip / P_b := by
                simp only [c0, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hPb0]
                exact div_le_div_of_nonneg_right hτ_bd hPb0.le
              exact mul_le_mul hc0n hFa_X (norm_nonneg _) (by positivity)
          _ = N_col + 2 * N_strip * C_Fa := by field_simp [hPb0.ne']
      rw [hsq98]; exact mul_le_mul_of_nonneg_left hχ0n (by positivity)
    have ht2 : √(360 * a ^ 2 * Ps * B_χ0 ^ 2 * (xof P_b innerC0 Z - xof P_b innerC0 (-Z))) ≤
        60 * a * √(Z * 2) * B_χ0 := by
      have hlen : xof P_b innerC0 Z - xof P_b innerC0 (-Z) = 2 * Z / P_b := by unfold xof; ring
      rw [hlen]
      have hrat : Ps / P_b ≤ 2 := (div_le_iff₀ hPb0).mpr hPs_hi
      have hle : 360 * a ^ 2 * Ps * B_χ0 ^ 2 * (2 * Z / P_b) ≤ (60 * a * √(Z * 2) * B_χ0) ^ 2 := by
        have hsqZ : √(Z * 2) ^ 2 = Z * 2 := Real.sq_sqrt (by positivity)
        have h1 : 360 * a ^ 2 * Ps * B_χ0 ^ 2 * (2 * Z / P_b) =
            360 * a ^ 2 * B_χ0 ^ 2 * (Z * 2) * (Ps / P_b) := by generalize B_χ0 = B; ring
        rw [h1]
        have hpos_m : 0 ≤ 360 * a ^ 2 * B_χ0 ^ 2 * (Z * 2) :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg a)) (sq_nonneg B_χ0)) (by positivity)
        calc 360 * a ^ 2 * B_χ0 ^ 2 * (Z * 2) * (Ps / P_b)
            ≤ 360 * a ^ 2 * B_χ0 ^ 2 * (Z * 2) * 2 := mul_le_mul_of_nonneg_left hrat hpos_m
          _ ≤ 3600 * a ^ 2 * B_χ0 ^ 2 * (Z * 2) := by
              have hnn : 0 ≤ a ^ 2 * B_χ0 ^ 2 * (Z * 2) :=
                mul_nonneg (mul_nonneg (sq_nonneg a) (sq_nonneg B_χ0)) (by positivity)
              have h720 : 360 * a ^ 2 * B_χ0 ^ 2 * (Z * 2) * 2 = 720 * (a ^ 2 * B_χ0 ^ 2 * (Z * 2)) := by
                generalize B_χ0 = B; ring
              have h3600 : 3600 * a ^ 2 * B_χ0 ^ 2 * (Z * 2) = 3600 * (a ^ 2 * B_χ0 ^ 2 * (Z * 2)) := by
                generalize B_χ0 = B; ring
              rw [h720, h3600]; linarith only [hnn]
          _ = (60 * a * √(Z * 2) * B_χ0) ^ 2 := by
              rw [mul_pow, mul_pow, mul_pow, hsqZ]; generalize B_χ0 = B; ring
      exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (mul_nonneg (by positivity) hBχ0_0))
    have ht3 : √(3 * (2 * N_h ^ 2 * Ps ^ (-(6 : ℝ)) + 8 * N_strip ^ 2 / P_b ^ 2)) ≤
        6 * N_h * Ps ^ (-(3 : ℝ)) + 8 * N_strip / P_b := by
      have hle : 3 * (2 * N_h ^ 2 * Ps ^ (-(6 : ℝ)) + 8 * N_strip ^ 2 / P_b ^ 2) ≤
          (6 * N_h * Ps ^ (-(3 : ℝ)) + 8 * N_strip / P_b) ^ 2 := by
        have hP6 : (Ps ^ (-(3 : ℝ))) ^ 2 = Ps ^ (-(6 : ℝ)) := by
          rw [← rpow_natCast _ 2, ← rpow_mul hPs0.le]; congr 1; push_cast; ring
        have hnn1 : 0 ≤ 6 * N_h * Ps ^ (-(3 : ℝ)) := by positivity
        have hnn2 : 0 ≤ 8 * N_strip / P_b := by positivity
        have hsq1 : (6 * N_h * Ps ^ (-(3 : ℝ))) ^ 2 = 36 * N_h ^ 2 * Ps ^ (-(6 : ℝ)) := by
          rw [mul_pow, mul_pow, hP6]; ring
        have hsq2 : (8 * N_strip / P_b) ^ 2 = 64 * N_strip ^ 2 / P_b ^ 2 := by rw [div_pow, mul_pow]; ring
        have hexp : (6 * N_h * Ps ^ (-(3 : ℝ)) + 8 * N_strip / P_b) ^ 2 =
            (6 * N_h * Ps ^ (-(3 : ℝ))) ^ 2 +
              2 * (6 * N_h * Ps ^ (-(3 : ℝ))) * (8 * N_strip / P_b) +
              (8 * N_strip / P_b) ^ 2 := by ring
        rw [hexp, hsq1, hsq2]
        have hcross : 0 ≤ 2 * (6 * N_h * Ps ^ (-(3 : ℝ))) * (8 * N_strip / P_b) := by positivity
        have h1 : 0 ≤ N_h ^ 2 * Ps ^ (-(6 : ℝ)) := by positivity
        have h2 : 0 ≤ N_strip ^ 2 / P_b ^ 2 := by positivity
        have h64 : 64 * N_strip ^ 2 / P_b ^ 2 = 64 * (N_strip ^ 2 / P_b ^ 2) := by ring
        have h8 : 8 * N_strip ^ 2 / P_b ^ 2 = 8 * (N_strip ^ 2 / P_b ^ 2) := by ring
        rw [h64, h8]; linarith only [hcross, h1, h2]
      exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by positivity))
    have hmul := mul_le_of_le_one_left
      (norm_nonneg ((Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) χ0.1)) ha4_le1
    exact hmul.trans (hse_raw.trans (add_le_add (add_le_add ht1 ht2) ht3))
  -- Combine `χ0.1` and `-(c - c0) • Fa.1` for `y0Norm ha Pr P_b M χ`
  have hχ_se : a ^ (-(1 / 4 : ℝ)) *
      ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) χ.1‖ ≤
      C_pin_ω * C_hc * B_χ0 +
      √Cq * Ps ^ (-(49 : ℝ)) * (N_col + 2 * N_strip * C_Fa) +
      60 * a * √(Z * 2) * B_χ0 +
      (6 * N_h * Ps ^ (-(3 : ℝ)) + 8 * N_strip / P_b) := by
    have h1 : ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) χ.1‖ ≤
        ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) χ0.1‖ +
          ‖c - c0‖ * ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Fa.1‖ := by
      rw [hχ_eq, Prod.fst_sub, Prod.smul_fst, map_sub, map_smul]
      exact (norm_sub_le _ _).trans_eq (by rw [norm_smul])
    have ha4_0 : 0 ≤ a ^ (-(1 / 4 : ℝ)) := rpow_nonneg ha.le _
    have h2 : a ^ (-(1 / 4 : ℝ)) * (‖c - c0‖ *
        ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Fa.1‖) ≤
        C_pin_ω * C_hc * B_χ0 := by
      calc a ^ (-(1 / 4 : ℝ)) * (‖c - c0‖ *
            ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Fa.1‖)
          = ‖c - c0‖ * (a ^ (-(1 / 4 : ℝ)) *
              ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Fa.1‖) := by ring
        _ ≤ (C_pin_ω * B_χ0 / P_b) * (C_hc * P_b) :=
            mul_le_mul hc_diff_bd hFa_se (by positivity) (div_nonneg (mul_nonneg hCpin0 hBχ0_0) hPb0.le)
        _ = C_pin_ω * C_hc * B_χ0 := by generalize B_χ0 = B; field_simp [hPb0.ne']
    have h3 := mul_le_mul_of_nonneg_left h1 ha4_0
    rw [mul_add] at h3
    exact (h3.trans (add_le_add hχ0_se h2)).trans_eq (by generalize B_χ0 = B; ring)
  refine ⟨hpin_zero, hc_bd, ?_⟩
  unfold R10.y0Norm
  have hadd := add_le_add hχ_sup hχ_se
  refine hadd.trans_eq ?_
  generalize B_χ0 = B; ring

end PinColumnAt

section PinFamily

/-! ### Section 4: Thresholds, `P_an → P_b` shift, strip extension, and `centralpinv4:theorem` -/

/-- All large-`a` scale thresholds needed for `centralpinv4_theorem_family`, proved once for
opaque `a, P`. -/
lemma pin_scale_thresholds {K_h C_sc Cq C_big : ℝ}
    (hKh : 100 ≤ K_h) (hCsc : 0 ≤ C_sc) (hCq : 0 ≤ Cq) (hCbig : 0 ≤ C_big) :
    ∃ A₀ : ℝ, 800 ≤ A₀ ∧ ∀ a ≥ A₀, ∀ P : ℝ, exp (a / 3) ≤ P → P ≤ exp a →
      C_sc * (a + 1) ^ 6 * (10 * (K_h * (a + 1) + 10)) ≤ P ∧
      Cq * a ^ 6 / P ≤ 1 / 12 ∧
      6 * Cq * P ^ (-(96 : ℝ)) ≤ 1 ∧
      a * (K_h * (a + 1) + 10) ≤ P / 4 ∧
      C_big * (a + 1) ^ 45 ≤ P ∧
      25 * (2 * P) ^ 2 * P * exp (-(P / 50)) ≤ 1 ∧
      (6 + |innerC0|) * exp (-innerC0) * (1 + (K_h * (a + 1) + 10)) *
        exp (-(K_h * log P)) * (a + 1) ^ 22 ≤ 1 / P ∧
      (Cplus + 2 * (6 + |innerC0|) * exp (-innerC0)) * exp (-(1000 / √2)) ≤ 1 / 4 := by
  have ht := fun (n : ℕ) => Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n
  have hev_pow : ∀ (C : ℝ) (n : ℕ), 0 ≤ C → ∃ A : ℝ, ∀ a ≥ A, C * (a + 1) ^ n ≤ exp (a / 3) := by
    intro C n hC
    obtain ⟨A, hA⟩ := eventually_atTop.mp ((tendsto_order.1 (ht n)).2
      ((3 ^ n * 2 ^ n * (C + 1))⁻¹) (by positivity))
    refine ⟨max (3 * A) 3, fun a ha => ?_⟩
    have ha3 : 3 ≤ a := (le_max_right _ _).trans ha
    have haA : A ≤ a / 3 := by linarith only [(le_max_left (3 * A) 3).trans ha]
    have h1 := (hA (a / 3) haA).le
    have h2 : a + 1 ≤ 6 * (a / 3) := by linarith only [ha3]
    have h3 : (a + 1) ^ n ≤ (6 * (a / 3)) ^ n := pow_le_pow_left₀ (by linarith only [ha3]) h2 n
    have h4 : (6 * (a / 3)) ^ n = 3 ^ n * 2 ^ n * (a / 3) ^ n := by rw [mul_pow, show (6 : ℝ) = 3 * 2 by norm_num, mul_pow]
    rw [h4] at h3
    have h5 : C * (a + 1) ^ n * exp (-(a / 3)) ≤ 1 := by
      calc C * (a + 1) ^ n * exp (-(a / 3))
          ≤ (C + 1) * (3 ^ n * 2 ^ n * (a / 3) ^ n) * exp (-(a / 3)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul (by linarith only [hC]) h3 (by positivity) (by positivity))
              (exp_pos _).le
        _ = (3 ^ n * 2 ^ n * (C + 1)) * ((a / 3) ^ n * exp (-(a / 3))) := by ring
        _ ≤ (3 ^ n * 2 ^ n * (C + 1)) * (3 ^ n * 2 ^ n * (C + 1))⁻¹ :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 1 := mul_inv_cancel₀ (by positivity)
    have := mul_le_mul_of_nonneg_right h5 (exp_pos (a / 3)).le
    rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one, one_mul] at this
    exact this
  obtain ⟨A1, hA1⟩ := hev_pow (C_sc * (10 * (K_h + 10)) + 12 * Cq + 4 * (K_h + 10) + C_big + 100) 45
    (by positivity)
  obtain ⟨A2, hA2⟩ := hev_pow (6 * Cq + 1) 0 (by positivity)
  obtain ⟨A3, hA3⟩ := eventually_atTop.mp ((tendsto_order.1 (ht 3)).2 ((100 * 50 ^ 3)⁻¹) (by positivity))
  obtain ⟨A4, hA4⟩ := hev_pow ((6 + |innerC0|) * exp (-innerC0) * (K_h + 11)) 23 (by positivity)
  -- Pure numeric bound for `exp (-(1000 / √2))`
  have hZV_num : (Cplus + 2 * (6 + |innerC0|) * exp (-innerC0)) * exp (-(1000 / √2)) ≤ 1 / 4 := by
    have hCplus : Cplus ≤ 2 := Cplus_lt_two.le
    have hc0 := innerC0_bounds
    have hc_abs : |innerC0| ≤ 2 := abs_le.mpr ⟨by linarith only [hc0.1], by linarith only [hc0.2]⟩
    have hec : exp (-innerC0) ≤ 4 := by
      have he1 : exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith only [this]
      calc exp (-innerC0) ≤ exp (5 / 4 : ℝ) := exp_le_exp.mpr (by linarith only [hc0.1])
        _ ≤ exp (1 + 1 / 4 : ℝ) := by norm_num
        _ = exp 1 * exp (1 / 4 : ℝ) := exp_add _ _
        _ ≤ 3 * (4 / 3 : ℝ) := by
            have hq : exp (1 / 4 : ℝ) ≤ 4 / 3 := by
              have hb := Real.exp_bound (x := (1 / 4 : ℝ)) (n := 2) (by norm_num) (by norm_num)
              simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero,
                Nat.factorial, pow_one, Nat.cast_one, div_one, zero_add] at hb
              norm_num at hb; linarith only [(abs_le.mp hb).2]
            exact mul_le_mul he1 hq (exp_pos _).le (by norm_num)
        _ = 4 := by norm_num
    have hpref : Cplus + 2 * (6 + |innerC0|) * exp (-innerC0) ≤ 66 := by
      nlinarith only [hCplus, hc_abs, hec, abs_nonneg innerC0, exp_pos (-innerC0)]
    have h500 : (500 : ℝ) ≤ 1000 / √2 := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr two_pos)]
      have hs2 : √2 ≤ 2 := by rw [Real.sqrt_le_left zero_le_two]; norm_num
      linarith only [hs2]
    have hexp : exp (-(1000 / √2)) ≤ 1 / 500 := by
      rw [exp_neg, one_div]
      refine inv_anti₀ (by norm_num : (0 : ℝ) < 500) ?_
      have h1 := Real.add_one_le_exp (1000 / √2)
      linarith only [h1, h500]
    have hnn : 0 ≤ Cplus + 2 * (6 + |innerC0|) * exp (-innerC0) := by
      have := Cplus_pos; positivity
    calc (Cplus + 2 * (6 + |innerC0|) * exp (-innerC0)) * exp (-(1000 / √2))
        ≤ 66 * (1 / 500) := mul_le_mul hpref hexp (exp_pos _).le (by norm_num)
      _ ≤ 1 / 4 := by norm_num
  refine ⟨max (max (max A1 A2) (max (3 * log (max (50 * A3) 100)) A4)) 800,
    le_max_right _ _, fun a ha P hPlo _hPhi => ?_⟩
  have ha800 : 800 ≤ a := (le_max_right _ _).trans ha
  have ha1 : 1 ≤ a + 1 := by linarith only [ha800]
  have hP_big : 160801 ≤ P := P_large (by linarith only [ha800]) hPlo
  have hP0 : 0 < P := by linarith only [hP_big]
  have hP1 : 1 ≤ P := by linarith only [hP_big]
  have hA1a := hA1 a (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) ha)
  have hA2a := hA2 a (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) ha)
  have hA3_ge : max (50 * A3) 100 ≤ P := by
    have h1 : 3 * log (max (50 * A3) 100) ≤ a :=
      le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) ha
    have h2 : log (max (50 * A3) 100) ≤ a / 3 := by linarith only [h1]
    have h3 := exp_le_exp.mpr h2
    rw [Real.exp_log (lt_of_lt_of_le (by norm_num) (le_max_right _ _))] at h3
    exact h3.trans hPlo
  have hA4a := hA4 a (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) ha)
  have hboundP : (C_sc * (10 * (K_h + 10)) + 12 * Cq + 4 * (K_h + 10) + C_big + 100) * (a + 1) ^ 45 ≤ P :=
    hA1a.trans hPlo
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hZV_num⟩
  · have h1 : 10 * (K_h * (a + 1) + 10) ≤ 10 * (K_h + 10) * (a + 1) := by nlinarith only [hKh, ha1]
    have h2 : (a + 1) ^ 6 * (a + 1) ≤ (a + 1) ^ 45 := by
      rw [← pow_succ]; exact pow_le_pow_right₀ ha1 (by norm_num)
    calc C_sc * (a + 1) ^ 6 * (10 * (K_h * (a + 1) + 10))
        ≤ C_sc * (a + 1) ^ 6 * (10 * (K_h + 10) * (a + 1)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = C_sc * (10 * (K_h + 10)) * ((a + 1) ^ 6 * (a + 1)) := by ring
      _ ≤ (C_sc * (10 * (K_h + 10)) + 12 * Cq + 4 * (K_h + 10) + C_big + 100) * (a + 1) ^ 45 :=
          mul_le_mul (by linarith only [hCq, hKh, hCbig]) h2 (by positivity) (by positivity)
      _ ≤ P := hboundP
  · rw [div_le_iff₀ hP0]
    have h1 : a ^ 6 ≤ (a + 1) ^ 45 :=
      (pow_le_pow_left₀ (by linarith only [ha800]) (by linarith only [ha800]) 6).trans
        (pow_le_pow_right₀ ha1 (by norm_num))
    have h2 : 12 * Cq * a ^ 6 ≤ P := by
      calc 12 * Cq * a ^ 6 ≤ (C_sc * (10 * (K_h + 10)) + 12 * Cq + 4 * (K_h + 10) + C_big + 100) * (a + 1) ^ 45 :=
            mul_le_mul (by linarith only [hCsc, hKh, hCbig, mul_nonneg hCsc (show 0 ≤ 10 * (K_h + 10) by positivity)])
              h1 (by positivity) (by positivity)
        _ ≤ P := hboundP
    linarith only [h2]
  · have hP96 : P ^ (-(96 : ℝ)) ≤ P⁻¹ := by
      rw [← rpow_neg_one]; exact rpow_le_rpow_of_exponent_le hP1 (by norm_num)
    have h6P : 6 * Cq ≤ P := by
      have h0 : (a + 1) ^ 0 = 1 := pow_zero _
      rw [h0, mul_one] at hA2a; linarith only [hA2a, hPlo]
    calc 6 * Cq * P ^ (-(96 : ℝ)) ≤ 6 * Cq * P⁻¹ := mul_le_mul_of_nonneg_left hP96 (by positivity)
      _ ≤ P * P⁻¹ := mul_le_mul_of_nonneg_right h6P (inv_nonneg.mpr hP0.le)
      _ = 1 := mul_inv_cancel₀ hP0.ne'
  · have h1 : K_h * (a + 1) + 10 ≤ (K_h + 10) * (a + 1) := by nlinarith only [hKh, ha1]
    have h2 : a * (a + 1) ≤ (a + 1) ^ 45 := by
      have hsq : a * (a + 1) ≤ (a + 1) ^ 2 := by nlinarith only [ha800]
      exact hsq.trans (pow_le_pow_right₀ ha1 (by norm_num))
    have h4 : 4 * (a * (K_h * (a + 1) + 10)) ≤ P := by
      calc 4 * (a * (K_h * (a + 1) + 10))
          ≤ 4 * (a * ((K_h + 10) * (a + 1))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by linarith only [ha800])) (by norm_num)
        _ = 4 * (K_h + 10) * (a * (a + 1)) := by ring
        _ ≤ (C_sc * (10 * (K_h + 10)) + 12 * Cq + 4 * (K_h + 10) + C_big + 100) * (a + 1) ^ 45 :=
            mul_le_mul (by linarith only [hCsc, hCq, hCbig, mul_nonneg hCsc (show 0 ≤ 10 * (K_h + 10) by positivity)])
              h2 (by positivity) (by positivity)
        _ ≤ P := hboundP
    linarith only [h4]
  · calc C_big * (a + 1) ^ 45
        ≤ (C_sc * (10 * (K_h + 10)) + 12 * Cq + 4 * (K_h + 10) + C_big + 100) * (a + 1) ^ 45 :=
          mul_le_mul_of_nonneg_right
            (by linarith only [hCsc, hCq, hKh, mul_nonneg hCsc (show 0 ≤ 10 * (K_h + 10) by positivity)])
            (by positivity)
      _ ≤ P := hboundP
  · have hP50 : A3 ≤ P / 50 := by linarith only [(le_max_left (50 * A3) 100).trans hA3_ge]
    have h3 := (hA3 (P / 50) hP50).le
    calc 25 * (2 * P) ^ 2 * P * exp (-(P / 50))
        = (100 * 50 ^ 3) * ((P / 50) ^ 3 * exp (-(P / 50))) := by ring
      _ ≤ (100 * 50 ^ 3) * (100 * 50 ^ 3)⁻¹ := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
  · rw [exp_neg_mul_log_eq_rpow hP0]
    have h1 : 1 + (K_h * (a + 1) + 10) ≤ (K_h + 11) * (a + 1) := by nlinarith only [hKh, ha1]
    have hP2 : P ^ (-K_h) ≤ P ^ (-(2 : ℝ)) := rpow_le_rpow_of_exponent_le hP1 (by linarith only [hKh])
    have hP2eq : P ^ (-(2 : ℝ)) = P⁻¹ * P⁻¹ := by
      rw [rpow_neg hP0.le, rpow_two, sq, mul_inv]
    have h2 : (6 + |innerC0|) * exp (-innerC0) * (1 + (K_h * (a + 1) + 10)) * (a + 1) ^ 22 ≤ P := by
      calc (6 + |innerC0|) * exp (-innerC0) * (1 + (K_h * (a + 1) + 10)) * (a + 1) ^ 22
          ≤ (6 + |innerC0|) * exp (-innerC0) * ((K_h + 11) * (a + 1)) * (a + 1) ^ 22 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
        _ = (6 + |innerC0|) * exp (-innerC0) * (K_h + 11) * (a + 1) ^ 23 := by
            rw [show (a + 1) ^ 23 = (a + 1) * (a + 1) ^ 22 by ring]; ring
        _ ≤ exp (a / 3) := hA4a
        _ ≤ P := hPlo
    calc (6 + |innerC0|) * exp (-innerC0) * (1 + (K_h * (a + 1) + 10)) * P ^ (-K_h) * (a + 1) ^ 22
        = ((6 + |innerC0|) * exp (-innerC0) * (1 + (K_h * (a + 1) + 10)) * (a + 1) ^ 22) * P ^ (-K_h) := by ring
      _ ≤ P * (P⁻¹ * P⁻¹) := mul_le_mul h2 (hP2.trans_eq hP2eq) (rpow_nonneg hP0.le _) hP0.le
      _ = 1 / P := by rw [← mul_assoc, mul_inv_cancel₀ hP0.ne', one_mul, one_div]

set_option maxHeartbeats 1200000 in
/-- **Shift `(H2)` from `P_an` to `P_b`** on `|η| ≤ Z + 1`: given `|P_an - P_b| ≤ C_ab * a ^ 3`
and `(H2)` at `P_an` on `|η_an| ≤ (K_h + 20) * log P_an`, yields `(H2)` at `P_b` on `|η| ≤ Z + 1`
with error `δ_b`. -/
lemma profile_shift_to_Pb_at {a ν P_an P_b Z K_h C_an C_ab : ℝ} {E f : ℝ → ℝ}
    (ha : 1 ≤ a) (hν0 : 0 < ν) (hPan : 160801 ≤ P_an) (hPb : 160801 ≤ P_b)
    (_hZ0 : 0 ≤ Z) (hKh : 100 ≤ K_h) (hCan0 : 0 ≤ C_an) (hCab0 : 0 ≤ C_ab)
    (hZ_le : Z + 1 ≤ K_h * log P_b + 6)
    (hdiff : |P_an - P_b| ≤ C_ab * a ^ 3)
    (hdiff_sm : |P_an - P_b| * (K_h * log P_b + 10) ≤ P_b / 2)
    (hE0 : ∀ x ≥ 0, 0 ≤ E x ∧ E x ≤ ν * P_an ^ 2 / 2)
    (hZP : Z + 3 ≤ P_b / 2)
    (hH2_an : ∀ η, |η| ≤ (K_h + 20) * log P_an →
      |E (xof P_an innerC0 η) / (ν * P_an ^ 2) - innerQ η| +
        |f (xof P_an innerC0 η) - innerTheta η| ≤ C_an * a ^ 6 / P_an * (1 + |η|)) :
    ∀ η, |η| ≤ Z + 1 →
      |E (xof P_b innerC0 η) / (ν * P_b ^ 2) - innerQ η| +
        |f (xof P_b innerC0 η) - innerTheta η| ≤
        (2 * C_an * a ^ 6 * (Z + 4) + 2 * C_ab * a ^ 3 * (Z + 6)) / P_b := by
  have hPan0 : 0 < P_an := by linarith only [hPan]
  have hPb0 : 0 < P_b := by linarith only [hPb]
  have hlogPb10 : 10 ≤ log P_b := by
    rw [Real.le_log_iff_exp_le hPb0]
    have he1 : exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith only [this]
    calc exp (10 : ℝ) = exp 1 ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 3 ^ 10 := pow_le_pow_left₀ (exp_pos 1).le he1 10
      _ ≤ P_b := by norm_num; linarith only [hPb]
  have hP_half : |P_an - P_b| ≤ P_b / 2 := by
    have h1 : 1 ≤ K_h * log P_b + 10 := by nlinarith only [hKh, hlogPb10]
    nlinarith only [hdiff_sm, h1, abs_nonneg (P_an - P_b)]
  have hPan_lo : P_b / 2 ≤ P_an := by linarith only [(abs_le.mp hP_half).1]
  have hPan_hi : P_an ≤ 2 * P_b := by linarith only [(abs_le.mp hP_half).2, hPb0]
  have hlog_close : log P_b ≤ log P_an + 1 := by
    have h1 : P_b ≤ 2 * P_an := by linarith only [hPan_lo]
    have h2 : log P_b ≤ log (2 * P_an) := Real.log_le_log hPb0 h1
    rw [Real.log_mul two_pos.ne' hPan0.ne'] at h2
    have h3 : log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp two_pos]; have := Real.exp_one_gt_d9; linarith only [this]
    linarith only [h2, h3]
  have hlogPan9 : 9 ≤ log P_an := by linarith only [hlogPb10, hlog_close]
  have hc0 := innerC0_bounds
  have hc_abs : |innerC0| ≤ 2 := abs_le.mpr ⟨by linarith only [hc0.1], by linarith only [hc0.2]⟩
  intro η hη
  set x : ℝ := xof P_b innerC0 η
  set η_an : ℝ := innerC0 + P_an * (x - 1)
  have hx_eq : xof P_an innerC0 η_an = x := by simp only [η_an, xof]; field_simp [hPan0.ne']; ring
  have hη_diff : |η_an - η| ≤ C_ab * a ^ 3 * (Z + 3) / P_b := by
    have he : η_an - η = (P_an - P_b) / P_b * (η - innerC0) := by
      simp only [η_an, x, xof]; field_simp [hPb0.ne']; ring
    rw [he, abs_mul, abs_div, abs_of_pos hPb0]
    have h1 : |η - innerC0| ≤ Z + 3 := by
      have := abs_sub η innerC0; linarith only [this, hη, hc_abs]
    calc |P_an - P_b| / P_b * |η - innerC0| ≤ (C_ab * a ^ 3 / P_b) * (Z + 3) :=
          mul_le_mul (div_le_div_of_nonneg_right hdiff hPb0.le) h1 (abs_nonneg _) (by positivity)
      _ = C_ab * a ^ 3 * (Z + 3) / P_b := by ring
  have hη_diff1 : |η_an - η| ≤ 1 := by
    have he : η_an - η = (P_an - P_b) * (η - innerC0) / P_b := by
      simp only [η_an, x, xof]; field_simp [hPb0.ne']; ring
    rw [he, abs_div, abs_mul, abs_of_pos hPb0, div_le_one hPb0]
    have h1 : |η - innerC0| ≤ K_h * log P_b + 10 := by
      have := abs_sub η innerC0; linarith only [this, hη, hc_abs, hZ_le]
    calc |P_an - P_b| * |η - innerC0| ≤ |P_an - P_b| * (K_h * log P_b + 10) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ ≤ P_b / 2 := hdiff_sm
      _ ≤ P_b := by linarith only [hPb0]
  have hη_an_abs : |η_an| ≤ Z + 2 := by
    have := abs_sub_abs_le_abs_sub η_an η; linarith only [this, hη_diff1, hη]
  have hη_an_mem : |η_an| ≤ (K_h + 20) * log P_an := by
    have hlog_tight : log P_b - log P_an ≤ 2 * |P_an - P_b| / P_b := by
      rcases le_total P_b P_an with hle | hlt
      · have : log P_b ≤ log P_an := Real.log_le_log hPb0 hle
        have : 0 ≤ 2 * |P_an - P_b| / P_b := by positivity
        linarith only [this, ‹log P_b ≤ log P_an›]
      · have h1 := Real.log_le_sub_one_of_pos (div_pos hPb0 hPan0)
        rw [Real.log_div hPb0.ne' hPan0.ne'] at h1
        have h2 : P_b / P_an - 1 = (P_b - P_an) / P_an := by field_simp [hPan0.ne']
        rw [h2] at h1
        have h3 : (P_b - P_an) / P_an ≤ 2 * |P_an - P_b| / P_b := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlt), div_le_div_iff₀ hPan0 hPb0]
          nlinarith only [hPan_lo, sub_nonneg.mpr hlt]
        linarith only [h1, h3]
    have hK_log : K_h * (log P_b - log P_an) ≤ 1 := by
      calc K_h * (log P_b - log P_an) ≤ K_h * (2 * |P_an - P_b| / P_b) :=
            mul_le_mul_of_nonneg_left hlog_tight (by linarith only [hKh])
        _ = 2 * (|P_an - P_b| * K_h) / P_b := by ring
        _ ≤ 2 * (|P_an - P_b| * (K_h * log P_b + 10)) / P_b :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (by nlinarith only [hKh, hlogPb10]) (abs_nonneg _)) two_pos.le) hPb0.le
        _ ≤ 2 * (P_b / 2) / P_b := div_le_div_of_nonneg_right (by linarith only [hdiff_sm]) hPb0.le
        _ = 1 := by field_simp [hPb0.ne']
    nlinarith only [hη_an_abs, hZ_le, hK_log, hlogPan9]
  have hH2 := hH2_an η_an hη_an_mem
  rw [hx_eq] at hH2
  have hH2_bd : C_an * a ^ 6 / P_an * (1 + |η_an|) ≤ 2 * C_an * a ^ 6 * (Z + 4) / P_b := by
    have h1 : C_an * a ^ 6 / P_an ≤ 2 * C_an * a ^ 6 / P_b := by
      rw [div_le_div_iff₀ hPan0 hPb0]
      nlinarith only [hPan_lo, show 0 ≤ C_an * a ^ 6 by positivity]
    calc C_an * a ^ 6 / P_an * (1 + |η_an|)
        ≤ (2 * C_an * a ^ 6 / P_b) * (Z + 4) :=
          mul_le_mul h1 (by linarith only [hη_an_abs]) (by positivity) (by positivity)
      _ = 2 * C_an * a ^ 6 * (Z + 4) / P_b := by ring
  -- Compare `E x / (ν * P_b ^ 2)` with `E x / (ν * P_an ^ 2)`
  have hx0 : 0 ≤ x := by
    have hdiff_x : x - 1 = (η - innerC0) / P_b := by simp only [x, xof]; ring
    have h1 : |x - 1| ≤ 1 / 2 := by
      rw [hdiff_x, abs_div, abs_of_pos hPb0, div_le_iff₀ hPb0]
      have := abs_sub η innerC0; linarith only [this, hη, hc_abs, hZP]
    linarith only [(abs_le.mp h1).1]
  have hq_scale : |E x / (ν * P_b ^ 2) - E x / (ν * P_an ^ 2)| ≤ 2 * C_ab * a ^ 3 / P_b := by
    have he : E x / (ν * P_b ^ 2) - E x / (ν * P_an ^ 2) =
        (E x / (ν * P_an ^ 2)) * ((P_an - P_b) * (P_an + P_b) / P_b ^ 2) := by
      field_simp [hν0.ne', hPb0.ne', hPan0.ne']; ring
    rw [he, abs_mul, abs_div ((P_an - P_b) * (P_an + P_b)), abs_mul (P_an - P_b),
      abs_of_pos (sq_pos_of_pos hPb0),
      abs_of_pos (by linarith only [hPan0, hPb0] : 0 < P_an + P_b)]
    have hEa : |E x / (ν * P_an ^ 2)| ≤ 1 / 2 := by
      rw [abs_of_nonneg (div_nonneg (hE0 x hx0).1 (by positivity)), div_le_iff₀ (by positivity)]
      linarith only [(hE0 x hx0).2]
    have hsumP : P_an + P_b ≤ 3 * P_b := by linarith only [hPan_hi]
    calc |E x / (ν * P_an ^ 2)| * (|P_an - P_b| * (P_an + P_b) / P_b ^ 2)
        ≤ (1 / 2) * ((C_ab * a ^ 3) * (3 * P_b) / P_b ^ 2) :=
          mul_le_mul hEa (div_le_div_of_nonneg_right
            (mul_le_mul hdiff hsumP (by linarith only [hPan0, hPb0]) (by positivity)) (sq_nonneg _))
            (by positivity) (by norm_num)
      _ = (3 / 2) * (C_ab * a ^ 3 / P_b) := by field_simp [hPb0.ne']
      _ ≤ 2 * C_ab * a ^ 3 / P_b := by
          have : 0 ≤ C_ab * a ^ 3 / P_b := by positivity
          linarith only [this, show (3 / 2) * (C_ab * a ^ 3 / P_b) = 3 / 2 * (C_ab * a ^ 3 / P_b) by ring,
            show 2 * C_ab * a ^ 3 / P_b = 2 * (C_ab * a ^ 3 / P_b) by ring]
  -- Combine via triangle inequality + 1-Lipschitz `innerQ_lip`, `innerTheta_lip`
  have h1 : |E x / (ν * P_b ^ 2) - innerQ η| ≤
      |E x / (ν * P_b ^ 2) - E x / (ν * P_an ^ 2)| +
      |E x / (ν * P_an ^ 2) - innerQ η_an| + |innerQ η_an - innerQ η| := by
    have he : E x / (ν * P_b ^ 2) - innerQ η =
        (E x / (ν * P_b ^ 2) - E x / (ν * P_an ^ 2)) +
        (E x / (ν * P_an ^ 2) - innerQ η_an) + (innerQ η_an - innerQ η) := by ring
    rw [he]
    have a1 := abs_add_le ((E x / (ν * P_b ^ 2) - E x / (ν * P_an ^ 2)) +
      (E x / (ν * P_an ^ 2) - innerQ η_an)) (innerQ η_an - innerQ η)
    have a2 := abs_add_le (E x / (ν * P_b ^ 2) - E x / (ν * P_an ^ 2))
      (E x / (ν * P_an ^ 2) - innerQ η_an)
    linarith only [a1, a2]
  have h2 : |f x - innerTheta η| ≤ |f x - innerTheta η_an| + |innerTheta η_an - innerTheta η| := by
    have he : f x - innerTheta η = (f x - innerTheta η_an) + (innerTheta η_an - innerTheta η) := by ring
    rw [he]; exact abs_add_le _ _
  have hlip1 := (innerQ_lip η_an η).trans hη_diff
  have hlip2 := (innerTheta_lip η_an η).trans hη_diff
  have hrhs : 2 * C_an * a ^ 6 * (Z + 4) / P_b + 2 * C_ab * a ^ 3 / P_b +
      C_ab * a ^ 3 * (Z + 3) / P_b + C_ab * a ^ 3 * (Z + 3) / P_b ≤
      (2 * C_an * a ^ 6 * (Z + 4) + 2 * C_ab * a ^ 3 * (Z + 6)) / P_b := by
    have he : 2 * C_an * a ^ 6 * (Z + 4) / P_b + 2 * C_ab * a ^ 3 / P_b +
        C_ab * a ^ 3 * (Z + 3) / P_b + C_ab * a ^ 3 * (Z + 3) / P_b =
        (2 * C_an * a ^ 6 * (Z + 4) + 2 * C_ab * a ^ 3 * (Z + 4)) / P_b := by ring
    rw [he]
    exact div_le_div_of_nonneg_right (by nlinarith only [hCab0, pow_nonneg (show 0 ≤ a by linarith only [ha]) 3]) hPb0.le
  linarith only [h1, h2, hH2, hH2_bd, hq_scale, hlip1, hlip2, hrhs]

set_option maxHeartbeats 1200000 in
/-- **Strip extension across the `O(1)` buffer** between `[-K_h log Ps, K_h log Ps]` and
`[-Z, Z]` (`Z = K_h log P_b + 5`): extends the `P_s`-strip mode bound to all of `η ∈ [-Z, Z]`
at `P_b`, using hot decay on `[x_h, ∞)` and `naturalfuel` + `cold_temp_deriv_bound_at` on the
cold buffer `[x_-, x_{c,K_h}]`. -/
lemma centralpin_strip_extend_at
    {a ν μ Ps P_b Cq lam K_h N_col N_mode C_h N_nat C_lam : ℝ}
    {Pr : CoupledProfile} {f f' : ℝ → ℝ}
    (ha : 0 < a) (ha800 : 800 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hDir : DirectHyp a ν μ Ps innerC0 Cq Pr.E Pr.F f f')
    (hPr_μ : Pr.μ = μ) (hPEc : Continuous Pr.E) (hPFc : Continuous Pr.F)
    (hCq0 : 0 ≤ Cq) (hPb : 160801 ≤ P_b) (hKh : 100 ≤ K_h)
    (hNcol0 : 0 < N_col) (hNmode0 : 0 ≤ N_mode) (hCh0 : 0 ≤ C_h) (hNnat0 : 0 ≤ N_nat)
    (hClam0 : 0 ≤ C_lam) (hlam1 : |lam| ≤ 1) (hlamP : |lam| ≤ C_lam / Ps)
    (hCq_small : 6 * Cq * Ps ^ (-(96 : ℝ)) ≤ 1)
    (hdiff_sm : |Ps - P_b| * (K_h * log P_b + 10) ≤ P_b / 4)
    (hZP : K_h * log P_b + 8 ≤ P_b / 2)
    (hbuf_sm : 10 * (14400 * 10 ^ 5 * a ^ 6 * N_nat + 120 * (4 * C_lam + 2) * N_col) ≤ Ps)
    (φ : (ouDomain ha).prod (ouDomain ha))
    (heig : coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
      (Pr.Rm (ν := ν) (by linarith)) φ = (lam : ℂ) • (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (hstar : star (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = φ)
    (hφ_norm : ‖(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ ≤ N_col)
    (hmodes : ∀ η, |η| ≤ K_h * log Ps →
      ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (xof Ps innerC0 η)‖ +
      ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 (xof Ps innerC0 η)‖ +
      ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (xof Ps innerC0 η) / (Ps : ℂ)‖ +
      ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 (xof Ps innerC0 η) / (Ps : ℂ)‖ ≤
        N_mode)
    (hhot : ∀ x ≥ xof Ps innerC0 (K_h * log Ps),
      ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤
        C_h * Ps ^ (-(4 : ℝ)) * (1 + x) ^ (1 / 2 : ℝ) ∧
      ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤ C_h * (1 + x) ^ (1 / 4 : ℝ) ∧
      ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤
        C_h * Ps ^ (-(4 : ℝ)) * (1 + x) ^ (-(1 / 2 : ℝ)) ∧
      ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤
        C_h * (|lam| + Ps ^ (-(4 : ℝ))) * (1 + x) ^ (-(1 / 2 : ℝ)))
    (hnat : ∀ x ∈ Icc (0 : ℝ) (stripX Ps (-(100 * log Ps))),
      gw (a / ν) x * ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤ N_nat * μ) :
    let Z := K_h * log P_b + 5
    xof Ps innerC0 (K_h * log Ps) ≤ xof P_b innerC0 Z ∧
    xof P_b innerC0 (-Z) ≤ stripX Ps (-(100 * log Ps)) ∧
    ∀ η ∈ Icc (-Z) Z,
      ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (xof P_b innerC0 η)‖ +
      ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 (xof P_b innerC0 η)‖ +
      ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (xof P_b innerC0 η) / (Ps : ℂ)‖ +
      ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 (xof P_b innerC0 η) / (Ps : ℂ)‖ ≤
        2 * N_mode + 7 * C_h + 4 := by
  have hν0 : 0 < ν := by linarith only [hν1]
  have hPb0 : 0 < P_b := by linarith only [hPb]
  have hPs_big : 160801 ≤ Ps := P_large hDir.ha hDir.hPa.1
  have hPs0 : 0 < Ps := by linarith only [hPs_big]
  have hPs1 : 1 ≤ Ps := by linarith only [hPs_big]
  have hlogPb10 : 10 ≤ log P_b := by
    rw [Real.le_log_iff_exp_le hPb0]
    have he1 : exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith only [this]
    calc exp (10 : ℝ) = exp 1 ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 3 ^ 10 := pow_le_pow_left₀ (exp_pos 1).le he1 10
      _ ≤ P_b := by norm_num; linarith only [hPb]
  have hlogPs10 : 10 ≤ log Ps := by
    rw [Real.le_log_iff_exp_le hPs0]
    have he1 : exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith only [this]
    calc exp (10 : ℝ) = exp 1 ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 3 ^ 10 := pow_le_pow_left₀ (exp_pos 1).le he1 10
      _ ≤ Ps := by norm_num; linarith only [hPs_big]
  have hc0 := innerC0_bounds
  have hc_abs : |innerC0| ≤ 2 := abs_le.mpr ⟨by linarith only [hc0.1], by linarith only [hc0.2]⟩
  let Z : ℝ := K_h * log P_b + 5
  have hZ0 : 0 ≤ Z := by nlinarith only [hKh, hlogPb10]
  have hP_half : |Ps - P_b| ≤ P_b / 2 := by
    have h1 : 1 ≤ K_h * log P_b + 10 := by nlinarith only [hKh, hlogPb10]
    nlinarith only [hdiff_sm, h1, abs_nonneg (Ps - P_b)]
  have hPs_lo : P_b / 2 ≤ Ps := by linarith only [(abs_le.mp hP_half).1]
  -- `K_h * |log Ps - log P_b| ≤ 1`
  have hK_log : K_h * |log Ps - log P_b| ≤ 1 := by
    have hlog_bd : |log Ps - log P_b| ≤ 2 * |Ps - P_b| / P_b := by
      rcases le_total Ps P_b with hle | hge
      · rw [abs_sub_comm (log Ps), abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hPs0 hle))]
        have h1 := Real.log_le_sub_one_of_pos (div_pos hPb0 hPs0)
        rw [Real.log_div hPb0.ne' hPs0.ne'] at h1
        have h2 : P_b / Ps - 1 = (P_b - Ps) / Ps := by field_simp [hPs0.ne']
        rw [h2] at h1
        refine h1.trans ?_
        rw [abs_sub_comm Ps, abs_of_nonneg (sub_nonneg.mpr hle), div_le_div_iff₀ hPs0 hPb0]
        nlinarith only [hPs_lo, sub_nonneg.mpr hle]
      · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hPb0 hge))]
        have h1 := Real.log_le_sub_one_of_pos (div_pos hPs0 hPb0)
        rw [Real.log_div hPs0.ne' hPb0.ne'] at h1
        have h2 : Ps / P_b - 1 = (Ps - P_b) / P_b := by field_simp [hPb0.ne']
        rw [h2] at h1
        refine h1.trans ?_
        rw [abs_of_nonneg (sub_nonneg.mpr hge)]
        have : 0 ≤ (Ps - P_b) / P_b := div_nonneg (sub_nonneg.mpr hge) hPb0.le
        linarith only [this, show 2 * (Ps - P_b) / P_b = 2 * ((Ps - P_b) / P_b) by ring]
    calc K_h * |log Ps - log P_b| ≤ K_h * (2 * |Ps - P_b| / P_b) :=
          mul_le_mul_of_nonneg_left hlog_bd (by linarith only [hKh])
      _ = 2 * (|Ps - P_b| * K_h) / P_b := by ring
      _ ≤ 2 * (|Ps - P_b| * (K_h * log P_b + 10)) / P_b :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (by nlinarith only [hKh, hlogPb10]) (abs_nonneg _)) two_pos.le) hPb0.le
      _ ≤ 2 * (P_b / 4) / P_b := div_le_div_of_nonneg_right (by linarith only [hdiff_sm]) hPb0.le
      _ ≤ 1 := by rw [div_le_one hPb0]; linarith only [hPb0]
  -- For every `η ∈ [-Z, Z]`, `|η_s(x(η)) - η| ≤ 1`!
  have hηs_close : ∀ η ∈ Icc (-Z) Z, |innerC0 + Ps * (xof P_b innerC0 η - 1) - η| ≤ 1 := by
    intro η hη
    have he : innerC0 + Ps * (xof P_b innerC0 η - 1) - η = (Ps - P_b) * (η - innerC0) / P_b := by
      unfold xof; field_simp [hPb0.ne']; ring
    rw [he, abs_div, abs_mul, abs_of_pos hPb0, div_le_one hPb0]
    have h1 : |η - innerC0| ≤ K_h * log P_b + 10 := by
      have := abs_sub η innerC0; have h2 : |η| ≤ Z := abs_le.mpr hη; linarith only [this, h2, hc_abs]
    calc |Ps - P_b| * |η - innerC0| ≤ |Ps - P_b| * (K_h * log P_b + 10) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ ≤ P_b / 4 := hdiff_sm
      _ ≤ P_b := by linarith only [hPb0]
  have hx_hot_le : xof Ps innerC0 (K_h * log Ps) ≤ xof P_b innerC0 Z := by
    have h1 := (abs_le.mp (hηs_close Z ⟨by linarith only [hZ0], le_rfl⟩)).1
    have h3 : K_h * log Ps ≤ innerC0 + Ps * (xof P_b innerC0 Z - 1) := by
      have he : K_h * log Ps - K_h * log P_b = K_h * (log Ps - log P_b) := by ring
      have hK_ub : K_h * (log Ps - log P_b) ≤ 1 :=
        (mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith only [hKh])).trans hK_log
      simp only [Z] at h1
      linarith only [h1, hK_ub, he]
    have h4 : (K_h * log Ps - innerC0) / Ps ≤ xof P_b innerC0 Z - 1 := by
      rw [div_le_iff₀ hPs0]; linarith only [h3]
    unfold xof at h4 ⊢; linarith only [h4]
  have hx_cold_le : xof P_b innerC0 (-Z) ≤ stripX Ps (-(100 * log Ps)) := by
    have h1 := (abs_le.mp (hηs_close (-Z) ⟨le_rfl, by linarith only [hZ0]⟩)).2
    have hK_ub : K_h * (log Ps - log P_b) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith only [hKh])).trans hK_log
    have h3 : innerC0 + Ps * (xof P_b innerC0 (-Z) - 1) ≤ -(100 * log Ps) := by
      have hK100 : 100 * log Ps ≤ K_h * log Ps := by nlinarith only [hKh, hlogPs10]
      have hZ_eq : Z = K_h * log P_b + 5 := rfl
      have he : K_h * (log Ps - log P_b) = K_h * log Ps - K_h * log P_b := by ring
      linarith only [h1, hK_ub, hK100, hZ_eq, he]
    unfold stripX
    have h4 : xof P_b innerC0 (-Z) - 1 ≤ (-(100 * log Ps) - innerC0) / Ps := by
      rw [le_div_iff₀ hPs0]; linarith only [h3]
    linarith only [h4]
  refine ⟨hx_hot_le, hx_cold_le, fun η hη => ?_⟩
  set x : ℝ := xof P_b innerC0 η
  set ηs : ℝ := innerC0 + Ps * (x - 1)
  have hx_s : x = xof Ps innerC0 ηs := by simp only [ηs, xof]; field_simp [hPs0.ne']; ring
  have hx_bd : 1 / 2 ≤ x ∧ x ≤ 2 := by
    have hdiff_x : x - 1 = (η - innerC0) / P_b := by simp only [x, xof]; ring
    have habs : |x - 1| ≤ 1 / 2 := by
      rw [hdiff_x, abs_div, abs_of_pos hPb0, div_le_iff₀ hPb0]
      have := abs_sub η innerC0; have h2 : |η| ≤ Z := abs_le.mpr hη; linarith only [this, h2, hc_abs, hZP]
    exact ⟨by linarith only [(abs_le.mp habs).1], by linarith only [(abs_le.mp habs).2]⟩
  by_cases hmid : |ηs| ≤ K_h * log Ps
  · rw [hx_s]
    exact (hmodes ηs hmid).trans (by linarith only [hNmode0, hCh0])
  · push Not at hmid
    rcases lt_or_gt_of_ne (ne_of_gt hmid) with _ | hgt
    · linarith only [‹|ηs| < K_h * log Ps›, hmid]
    · rcases le_or_gt 0 ηs with hpos | hneg
      · -- Hot buffer `ηs > K_h * log Ps` -> `x ≥ xof Ps innerC0 (K_h * log Ps)`
        have hxh : xof Ps innerC0 (K_h * log Ps) ≤ x := by
          rw [abs_of_nonneg hpos] at hmid
          rw [hx_s]; unfold xof
          linarith only [div_le_div_of_nonneg_right (by linarith only [hmid] : K_h * log Ps - innerC0 ≤ ηs - innerC0) hPs0.le]
        obtain ⟨hu, hv, hu', hv'⟩ := hhot x hxh
        have hP4 : Ps ^ (-(4 : ℝ)) ≤ 1 := by
          have := rpow_le_rpow_of_exponent_le hPs1 (by norm_num : -(4 : ℝ) ≤ 0); rwa [rpow_zero] at this
        have h1x_4 : (1 + x) ^ (1 / 4 : ℝ) ≤ 2 := by
          have h1 : (1 + x) ^ (1 / 4 : ℝ) ≤ 16 ^ (1 / 4 : ℝ) :=
            rpow_le_rpow (by linarith only [hx_bd.1]) (by linarith only [hx_bd.2]) (by norm_num)
          have h2 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
            rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← rpow_mul zero_le_two]; norm_num
          linarith only [h1, h2]
        have h1x_m : (1 + x) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
          have := rpow_le_rpow_of_exponent_le (by linarith only [hx_bd.1] : (1 : ℝ) ≤ 1 + x)
            (by norm_num : -(1 / 2 : ℝ) ≤ 0)
          rwa [rpow_zero] at this
        have h1x_2 : (1 + x) ^ (1 / 2 : ℝ) ≤ 2 := by
          have h1 : (1 + x) ^ (1 / 2 : ℝ) ≤ 4 ^ (1 / 2 : ℝ) :=
            rpow_le_rpow (by linarith only [hx_bd.1]) (by linarith only [hx_bd.2]) (by norm_num)
          have h2 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
            rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← rpow_mul zero_le_two]; norm_num
          linarith only [h1, h2]
        have h1 : ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤ 2 * C_h :=
          hu.trans ((mul_le_mul_of_nonneg_left h1x_2 (by positivity)).trans
            ((mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hCh0 hP4) two_pos.le).trans_eq (mul_comm _ _)))
        have h2 : ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤ 2 * C_h :=
          hv.trans ((mul_le_mul_of_nonneg_left h1x_4 hCh0).trans_eq (mul_comm _ _))
        have h3 : ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x / (Ps : ℂ)‖ ≤ C_h := by
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hPs0]
          exact (div_le_self (norm_nonneg _) hPs1).trans
            (hu'.trans ((mul_le_of_le_one_right (by positivity) h1x_m).trans (mul_le_of_le_one_right hCh0 hP4)))
        have h4 : ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x / (Ps : ℂ)‖ ≤ 2 * C_h := by
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hPs0]
          exact (div_le_self (norm_nonneg _) hPs1).trans
            (hv'.trans ((mul_le_of_le_one_right (by positivity) h1x_m).trans
              ((mul_le_mul_of_nonneg_left (by linarith only [hlam1, hP4] : |lam| + Ps ^ (-(4 : ℝ)) ≤ 2) hCh0).trans_eq
                (mul_comm _ _))))
        linarith only [h1, h2, h3, h4, hNmode0]
      · -- Cold buffer `ηs < -(K_h * log Ps)` -> `x < x_cKh ≤ stripX Ps (-100 log Ps)` with `x_cKh - x ≤ 10 / Ps`
        rw [abs_of_neg hneg] at hmid
        set x_cKh : ℝ := xof Ps innerC0 (-(K_h * log Ps))
        have hx_lt : x < x_cKh := by
          rw [hx_s]; unfold x_cKh xof
          linarith only [div_lt_div_of_pos_right (by linarith only [hmid] : ηs - innerC0 < -(K_h * log Ps) - innerC0) hPs0]
        have hx_cKh_le : x_cKh ≤ stripX Ps (-(100 * log Ps)) := by
          unfold x_cKh xof stripX
          have hK100 : 100 * log Ps ≤ K_h * log Ps := by nlinarith only [hKh, hlogPs10]
          linarith only [div_le_div_of_nonneg_right (by linarith only [hK100] : -(K_h * log Ps) - innerC0 ≤ -(100 * log Ps) - innerC0) hPs0.le]
        have hlen : x_cKh - x ≤ 10 / Ps := by
          have he : x_cKh - x = (-(K_h * log Ps) - ηs) / Ps := by
            rw [hx_s]; simp only [x_cKh, xof]; ring
          rw [he]
          have h1 := (abs_le.mp (hηs_close η hη)).1
          have h2 : K_h * (log P_b - log Ps) ≤ 1 := by
            have := le_abs_self (log P_b - log Ps)
            rw [abs_sub_comm] at this
            have := mul_le_mul_of_nonneg_left this (by linarith only [hKh])
            linarith only [this, hK_log]
          exact div_le_div_of_nonneg_right (by linarith only [h1, h2, hη.1]) hPs0.le
        -- Derivative bounds on `[x, x_cKh] ⊆ [0, stripX Ps (-100 log Ps)]`
        have hu'_bd : ∀ t ∈ Icc x x_cKh,
            ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 t‖ ≤
              14400 * 10 ^ 5 * a ^ 6 * N_nat := by
          intro t ht
          have htm : t ∈ Icc (0 : ℝ) (stripX Ps (-(100 * log Ps))) :=
            ⟨by linarith only [hx_bd.1, ht.1], ht.2.trans hx_cKh_le⟩
          have ht1 : t ≤ 1 := htm.2.trans (xi_minus_le_one hDir).1
          have hgw_lo : (14400 : ℝ)⁻¹ * Ps ^ (-(1 / ν)) ≤ gw (a / ν) t := by
            have h1 : exp (-(a / (2 * ν))) ≤ gw (a / ν) t := by
              unfold gw; apply exp_le_exp.mpr
              have hsq : t ^ 2 ≤ 1 := pow_le_one₀ htm.1 ht1
              have heq : -(a / ν * t ^ 2) / 2 = -(a / (2 * ν)) * t ^ 2 := by ring
              rw [heq]; nlinarith only [hsq, div_pos ha (by positivity : 0 < 2 * ν)]
            have hL2 : 1 / ν ≤ 2 := by rw [div_le_iff₀ hν0]; linarith only [hν1]
            have hea : (120 * Ps)⁻¹ ≤ exp (-(a / 2)) := by
              have h3 := hDir.hm1.1
              have h4 : exp (a / 2) ≤ 120 * Ps := by
                have := mul_le_mul_of_nonneg_right h3 (exp_pos (a / 2)).le
                have e : Ps * exp (-(a / 2)) * exp (a / 2) = Ps := by rw [mul_assoc, ← exp_add]; simp
                rw [e] at this; linarith only [this]
              rw [exp_neg]; exact inv_anti₀ (exp_pos _) h4
            have hrp : (120 * Ps) ^ (-(1 / ν)) ≤ exp (-(a / (2 * ν))) := by
              rw [rpow_neg (by positivity), ← inv_rpow (by positivity)]
              have heq : exp (-(a / (2 * ν))) = exp (-(a / 2)) ^ (1 / ν) := by rw [← Real.exp_mul]; congr 1; ring
              rw [heq]; exact rpow_le_rpow (by positivity) hea (by positivity)
            have h120 : (14400 : ℝ)⁻¹ * Ps ^ (-(1 / ν)) ≤ (120 * Ps) ^ (-(1 / ν)) := by
              rw [mul_rpow (by norm_num) hPs0.le]
              refine mul_le_mul_of_nonneg_right ?_ (rpow_nonneg hPs0.le _)
              rw [rpow_neg (by norm_num), inv_le_inv₀ (by norm_num) (rpow_pos_of_pos (by norm_num) _)]
              calc (120 : ℝ) ^ (1 / ν) ≤ 120 ^ (2 : ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) hL2
                _ = 14400 := by rw [Real.rpow_two]; norm_num
            exact (h120.trans hrp).trans h1
          have h1 := (mul_le_mul_of_nonneg_right hgw_lo (norm_nonneg _)).trans (hnat t htm)
          have h2 := h1.trans (mul_le_mul_of_nonneg_left hDir.hμ.2 hNnat0)
          have h3 : (14400 : ℝ)⁻¹ * ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 t‖ ≤
              N_nat * (10 ^ 5 * a ^ 6) :=
            le_of_mul_le_mul_right (by linarith only [h2] :
              (14400 : ℝ)⁻¹ * ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 t‖ * Ps ^ (-(1 / ν)) ≤
                N_nat * (10 ^ 5 * a ^ 6) * Ps ^ (-(1 / ν))) (rpow_pos_of_pos hPs0 _)
          linarith only [h3]
        have hv'_bd : ∀ t ∈ Icc x x_cKh,
            ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 t‖ ≤
              120 * (4 * C_lam + 2) * N_col := fun t ht =>
          cold_temp_deriv_bound_at ha ha800 hν1 hν2 hDir hPr_μ hPEc hPFc hCq0 hNcol0 hClam0
            hlamP hCq_small φ heig hstar hφ_norm t
            ⟨by linarith only [hx_bd.1, ht.1], ht.2.trans hx_cKh_le⟩
        -- MVT from `x_cKh` to `x` for `ouRep ha φ.1` and `ouRep ha φ.2`
        set w1 : ouDomain ha := ⟨(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1, (Submodule.mem_prod.mp φ.2).1⟩
        set w2 : ouDomain ha := ⟨(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2, (Submodule.mem_prod.mp φ.2).2⟩
        have hmv1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := ouRep ha (w1 : Lp ℂ 2 (ouMeasure a))) (f' := ouRepD ha (w1 : Lp ℂ 2 (ouMeasure a)))
          (s := Icc x x_cKh) (C := 14400 * 10 ^ 5 * a ^ 6 * N_nat)
          (fun t ht => ((ouRep_domain ha w1).2.2.1 t (by linarith only [hx_bd.1, ht.1])).hasDerivWithinAt)
          hu'_bd (convex_Icc x x_cKh) ⟨hx_lt.le, le_rfl⟩ ⟨le_rfl, hx_lt.le⟩
        have hmv2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := ouRep ha (w2 : Lp ℂ 2 (ouMeasure a))) (f' := ouRepD ha (w2 : Lp ℂ 2 (ouMeasure a)))
          (s := Icc x x_cKh) (C := 120 * (4 * C_lam + 2) * N_col)
          (fun t ht => ((ouRep_domain ha w2).2.2.1 t (by linarith only [hx_bd.1, ht.1])).hasDerivWithinAt)
          hv'_bd (convex_Icc x x_cKh) ⟨hx_lt.le, le_rfl⟩ ⟨le_rfl, hx_lt.le⟩
        rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hx_lt.le), neg_sub] at hmv1 hmv2
        have hm_end := hmodes (-(K_h * log Ps)) (by rw [abs_neg, abs_of_pos (by nlinarith only [hKh, hlogPs10])])
        have hu_end : ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x_cKh‖ ≤ N_mode := by
          linarith only [hm_end, norm_nonneg (ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x_cKh),
            norm_nonneg (ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x_cKh / (Ps : ℂ)),
            norm_nonneg (ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x_cKh / (Ps : ℂ))]
        have hv_end : ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x_cKh‖ ≤ N_mode := by
          linarith only [hm_end, norm_nonneg (ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x_cKh),
            norm_nonneg (ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x_cKh / (Ps : ℂ)),
            norm_nonneg (ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x_cKh / (Ps : ℂ))]
        have hd1 : 14400 * 10 ^ 5 * a ^ 6 * N_nat * (x_cKh - x) ≤ 1 := by
          calc 14400 * 10 ^ 5 * a ^ 6 * N_nat * (x_cKh - x)
              ≤ 14400 * 10 ^ 5 * a ^ 6 * N_nat * (10 / Ps) :=
                mul_le_mul_of_nonneg_left hlen (by positivity)
            _ ≤ 1 := by rw [mul_div_assoc', div_le_one hPs0]; linarith only [hbuf_sm, show 0 ≤ 120 * (4 * C_lam + 2) * N_col by positivity]
        have hd2 : 120 * (4 * C_lam + 2) * N_col * (x_cKh - x) ≤ 1 := by
          calc 120 * (4 * C_lam + 2) * N_col * (x_cKh - x)
              ≤ 120 * (4 * C_lam + 2) * N_col * (10 / Ps) :=
                mul_le_mul_of_nonneg_left hlen (by positivity)
            _ ≤ 1 := by rw [mul_div_assoc', div_le_one hPs0]; linarith only [hbuf_sm, show 0 ≤ 14400 * 10 ^ 5 * a ^ 6 * N_nat by positivity]
        have hu_x : ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤ N_mode + 1 := by
          have := norm_sub_norm_le (ouRep ha (w1 : Lp ℂ 2 (ouMeasure a)) x) (ouRep ha (w1 : Lp ℂ 2 (ouMeasure a)) x_cKh)
          linarith only [this, hmv1, hd1, hu_end]
        have hv_x : ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤ N_mode + 1 := by
          have := norm_sub_norm_le (ouRep ha (w2 : Lp ℂ 2 (ouMeasure a)) x) (ouRep ha (w2 : Lp ℂ 2 (ouMeasure a)) x_cKh)
          linarith only [this, hmv2, hd2, hv_end]
        have hu'_x : ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x / (Ps : ℂ)‖ ≤ 1 := by
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hPs0, div_le_one hPs0]
          exact (hu'_bd x ⟨le_rfl, hx_lt.le⟩).trans (by
            have hnn : 0 ≤ 120 * (4 * C_lam + 2) * N_col := by positivity
            have hnn2 : 0 ≤ 14400 * 10 ^ 5 * a ^ 6 * N_nat := by positivity
            linarith only [hbuf_sm, hnn, hnn2])
        have hv'_x : ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x / (Ps : ℂ)‖ ≤ 1 := by
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hPs0, div_le_one hPs0]
          exact (hv'_bd x ⟨le_rfl, hx_lt.le⟩).trans (by
            have hnn : 0 ≤ 120 * (4 * C_lam + 2) * N_col := by positivity
            have hnn2 : 0 ≤ 14400 * 10 ^ 5 * a ^ 6 * N_nat := by positivity
            linarith only [hbuf_sm, hnn, hnn2])
        linarith only [hu_x, hv_x, hu'_x, hv'_x, hCh0]

set_option maxHeartbeats 1600000 in
/-- **Per-column assembly step** for `centralpinv4_theorem_family` with opaque `a, T, P_b, Ps` and
opaque polynomial constants `C_*`. -/
private lemma pin_family_col_step
    {a T ν Ps P_b Cq M K_h Z N_col N_mode C_h C_lam_c C_nat C_strip C_Fa C_hc C_pin_ω C_Z
      C_δb C_δFa C_Bd C_BF C_εtot C_Bu C_χ0 C_pin C_big lam : ℝ}
    {Pr : CoupledProfile} {f f' w' ω : ℝ → ℝ}
    (ha : 0 < a) (ha800 : 800 ≤ a) (ha1 : 1 ≤ T) (haT : a ≤ T)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hDir : DirectHyp a ν Pr.μ Ps innerC0 Cq Pr.E Pr.F f f')
    (hPEc : Continuous Pr.E) (hPFc : Continuous Pr.F)
    (hμ0 : 0 < Pr.μ) (hμ1 : Pr.μ ≤ 1) (hCq0 : 0 ≤ Cq)
    (hPb_big : 160801 ≤ P_b) (hPb_le_2Ps : P_b ≤ 2 * Ps) (hPs_le_2Pb : Ps ≤ 2 * P_b)
    (hKh_3000 : 3000 ≤ K_h) (hZ_eq : Z = K_h * log P_b + 5) (hlogPb10 : 10 ≤ log P_b)
    (hlogPb_le_T : log P_b ≤ T) (hZ_le_CZ : Z + 6 ≤ C_Z * T) (hZM : M * log P_b ≤ Z)
    (hZP : Z + 3 ≤ P_b / 2) (hZa_P : a * (Z + 2) ≤ P_b)
    (hZV : (Cplus + 2 * (6 + |innerC0|) * exp (-innerC0)) * exp (-(Z / √2)) ≤ 1 / 4)
    (hPs_Pb_sm : |Ps - P_b| * (K_h * log P_b + 10) ≤ P_b / 4)
    (hP_Cq96 : 6 * Cq * Ps ^ (-(96 : ℝ)) ≤ 1)
    (hP_Big : C_big * T ^ 45 ≤ Ps)
    (hP_Kh_exp : (6 + |innerC0|) * exp (-innerC0) * (1 + (K_h * T + 10)) *
      exp (-(K_h * log Ps)) * T ^ 22 ≤ 1 / Ps)
    (hNcol0 : 0 < N_col) (hNmode0 : 0 ≤ N_mode) (hCh0 : 0 ≤ C_h) (hClamc0 : 0 ≤ C_lam_c)
    (hCnat0 : 0 ≤ C_nat) (hCstrip0 : 0 ≤ C_strip) (hCFa0 : 0 ≤ C_Fa) (hChc0 : 0 ≤ C_hc)
    (hCpin0 : 0 ≤ C_pin_ω) (hCZ_eq : C_Z = K_h + 12) (hCδb0 : 0 ≤ C_δb) (hCδFa0 : 0 ≤ C_δFa)
    (hCBd_eq : C_Bd = 2 * C_Z * ((14400 * 10 ^ 5 * C_nat + 120 * (4 * C_lam_c + 2) * N_col) +
      48 * C_Z * C_strip)) (hCBd0 : 0 ≤ C_Bd)
    (hCBF_eq : C_BF = 20 * C_strip + 4 * C_Z * C_Bd + 2 * C_Z * C_δb * C_strip) (hCBF0 : 0 ≤ C_BF)
    (hCεtot_eq : C_εtot = C_BF + 2 * (32 * C_h + 14400 * 10 ^ 5 * C_nat + 2 * C_strip + 2 * C_Z * C_BF))
    (hCεtot0 : 0 ≤ C_εtot)
    (hCBu_eq : C_Bu = 4 * C_Z * (14400 * 10 ^ 5 * C_nat + 2 * C_strip + C_Z * C_εtot) +
      32 * exp 1 * (8 * C_h) + 64 * exp 1 * C_εtot) (hCBu0 : 0 ≤ C_Bu)
    (hCχ0_eq : C_χ0 = 2 * C_Bu + C_Bd + 2 * C_strip * C_δFa) (hCχ0_0 : 0 ≤ C_χ0)
    (hCpin_eq : C_pin = max (2 * C_strip + C_pin_ω * C_χ0)
      ((1 + C_pin_ω * C_Fa + C_pin_ω * C_hc) * C_χ0 +
        2 * √Cq * (N_col + 2 * C_strip * C_Fa) +
        120 * C_Z * C_χ0 + (84 * C_h + 8 * C_strip)))
    (hCbig_eq : C_big = 20 * (14400 * 10 ^ 5 * C_nat + 120 * (4 * C_lam_c + 2) * N_col) +
      2 * C_δb + 10 ^ 5)
    (hCstrip_eq : C_strip = 2 * N_mode + 7 * C_h + 4)
    (hδb1 : C_δb * T ^ 7 / P_b ≤ 1)
    (hprof_b : ∀ η ∈ Icc (-Z) Z,
      |Pr.E (xof P_b innerC0 η) / (ν * P_b ^ 2) - innerQ η| +
        |f (xof P_b innerC0 η) - innerTheta η| ≤ C_δb * T ^ 7 / P_b)
    (hEx_hot : ∀ x ≥ xof P_b innerC0 Z, 0 ≤ x ∧ Pr.E x * (1 + x) ≤ 48 * Ps ^ 2)
    (hFa_dom : R10.pairFormDomain ha (R10.refCol a f' w'))
    (hFa_rep : ∀ x ≥ 0, ouRep ha (R10.refCol a f' w').1 x = ((-(x * f' x) : ℝ) : ℂ) ∧
      ouRep ha (R10.refCol a f' w').2 x = ((-(x * w' x) - 2 : ℝ) : ℂ))
    (hFa_X : ‖(R10.refCol a f' w').1‖ ≤ C_Fa * P_b)
    (hFa_strip : ∀ x ∈ R10.obsStrip P_b M,
      ‖ouRep ha (R10.refCol a f' w').1 x‖ ≤ C_Fa * P_b ∧
      ‖ouRep ha (R10.refCol a f' w').2 x‖ ≤ C_Fa * P_b)
    (hFa_se : a ^ (-(1 / 4 : ℝ)) *
      ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) (R10.refCol a f' w').1‖ ≤ C_hc * P_b)
    (hFa_approx : ∀ η ∈ Icc (-Z) Z,
      |(-(xof P_b innerC0 η * f' (xof P_b innerC0 η))) / P_b - (-fundY1 η)| ≤ C_δFa * T ^ 8 / P_b ∧
      |(-(xof P_b innerC0 η * w' (xof P_b innerC0 η)) - 2) / P_b - fundY1 η| ≤ C_δFa * T ^ 8 / P_b)
    (hFa_hot : ∀ x ≥ xof P_b innerC0 Z, Pr.E x * (x * f' x) ^ 2 ≤ 1)
    (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hpin_pos : ∀ x, |innerC0 + P_b * (x - 1)| ≤ 1 → 0 < x)
    (hpin_mem : ∀ x, |innerC0 + P_b * (x - 1)| ≤ 1 → x ∈ R10.obsStrip P_b M)
    (hpin_C : |R10.pinNormDenom ω P_b w'|⁻¹ * |∫ η, ω η * deriv innerTheta η|⁻¹ * (∫ η, |ω η|) ≤ C_pin_ω)
    (hpin_Fa : R10.pinX ha ω P_b w' (R10.refCol a f' w') = 1)
    (φ : (ouDomain ha).prod (ouDomain ha))
    (heig : coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
      (Pr.Rm (ν := ν) (by linarith)) φ = (lam : ℂ) • (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (hstar : star (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = φ)
    (hφn : ‖(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ ≤ N_col * T ^ 2)
    (hlam1 : |lam| ≤ 1) (hlamP : |lam| ≤ (C_lam_c * T ^ 4) / Ps)
    (hmodes : ∀ η, |η| ≤ K_h * log Ps →
      ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (xof Ps innerC0 η)‖ +
      ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 (xof Ps innerC0 η)‖ +
      ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (xof Ps innerC0 η) / (Ps : ℂ)‖ +
      ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 (xof Ps innerC0 η) / (Ps : ℂ)‖ ≤
        N_mode * T ^ 22)
    (hpt : ∀ x ≥ xof Ps innerC0 (K_h * log Ps),
      ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤ C_h * T ^ 22 * (1 + x) ^ (1 / 4 : ℝ) ∧
      ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤
        C_h * T ^ 22 * Ps ^ (-(4 : ℝ)) * (1 + x) ^ (1 / 2 : ℝ) ∧
      ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤
        C_h * T ^ 22 * Ps ^ (-(4 : ℝ)) * (1 + x) ^ (-(1 / 2 : ℝ)) ∧
      ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ +
        ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤
        2 * C_h * T ^ 22 * Ps ^ (-(4 : ℝ)) * (1 + x) ^ (1 / 2 : ℝ) ∧
      ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤
        C_h * T ^ 22 * (|lam| + Ps ^ (-(4 : ℝ))) * (1 + x) ^ (-(1 / 2 : ℝ)))
    (hnat : ∀ x ∈ Icc (0 : ℝ) (stripX Ps (-(100 * log Ps))),
      gw (a / ν) x * ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤
        (C_nat * T ^ 35) * Pr.μ) :
    let Fa := R10.refCol a f' w'
    R10.pinX ha ω P_b w' (R10.pinProj ha ω P_b w' Fa φ.1) = 0 ∧
    ‖R10.pinX ha ω P_b w' φ.1‖ ≤ C_pin * T ^ 50 / P_b ∧
    R10.y0Norm ha Pr P_b M (R10.pinProj ha ω P_b w' Fa φ.1) ≤ C_pin * T ^ 50 / P_b := by
  have hT0 : 0 < T := by linarith only [ha1]
  have hPb0 : 0 < P_b := by linarith only [hPb_big]
  have hPb1 : 1 ≤ P_b := by linarith only [hPb_big]
  have hP_big : 160801 ≤ Ps := P_large hDir.ha hDir.hPa.1
  have hPs0 : 0 < Ps := by linarith only [hP_big]
  have hP1 : 1 ≤ Ps := by linarith only [hP_big]
  have hCZ0 : 0 ≤ C_Z := by linarith only [hCZ_eq, hKh_3000]
  have hZ100 : 100 ≤ Z := by rw [hZ_eq]; nlinarith only [hKh_3000, hlogPb10]
  have hZ0 : 0 ≤ Z := by linarith only [hZ100]
  have hδb0 : 0 ≤ C_δb * T ^ 7 / P_b := by positivity
  have hδFa0 : 0 ≤ C_δFa * T ^ 8 / P_b := by positivity
  have hbuf_sm : 10 * (14400 * 10 ^ 5 * a ^ 6 * (C_nat * T ^ 35) +
      120 * (4 * (C_lam_c * T ^ 4) + 2) * (N_col * T ^ 2)) ≤ Ps := by
    have ht1 : 14400 * 10 ^ 5 * a ^ 6 * (C_nat * T ^ 35) ≤ 14400 * 10 ^ 5 * C_nat * T ^ 45 := by
      have hp : a ^ 6 * T ^ 35 ≤ T ^ 45 := by
        calc a ^ 6 * T ^ 35 ≤ T ^ 6 * T ^ 35 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le haT 6) (by positivity)
          _ = T ^ 41 := by rw [← pow_add]
          _ ≤ T ^ 45 := pow_le_pow_right₀ ha1 (by norm_num)
      have he : 14400 * 10 ^ 5 * a ^ 6 * (C_nat * T ^ 35) = 14400 * 10 ^ 5 * C_nat * (a ^ 6 * T ^ 35) := by ring
      rw [he]; exact mul_le_mul_of_nonneg_left hp (by positivity)
    have ht2 : 120 * (4 * (C_lam_c * T ^ 4) + 2) * (N_col * T ^ 2) ≤
        120 * (4 * C_lam_c + 2) * N_col * T ^ 45 := by
      have h4 : 4 * (C_lam_c * T ^ 4) + 2 ≤ (4 * C_lam_c + 2) * T ^ 4 := by
        have := one_le_pow₀ ha1 (n := 4); nlinarith only [this, hClamc0]
      have hp6 : T ^ 4 * T ^ 2 ≤ T ^ 45 := by rw [← pow_add]; exact pow_le_pow_right₀ ha1 (by norm_num)
      calc 120 * (4 * (C_lam_c * T ^ 4) + 2) * (N_col * T ^ 2)
          ≤ 120 * ((4 * C_lam_c + 2) * T ^ 4) * (N_col * T ^ 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by norm_num)) (by positivity)
        _ = 120 * (4 * C_lam_c + 2) * N_col * (T ^ 4 * T ^ 2) := by ring
        _ ≤ 120 * (4 * C_lam_c + 2) * N_col * T ^ 45 := mul_le_mul_of_nonneg_left hp6 (by positivity)
    have hCbig_lo : 10 * (14400 * 10 ^ 5 * C_nat + 120 * (4 * C_lam_c + 2) * N_col) ≤ C_big := by
      rw [hCbig_eq]
      have hnn : 0 ≤ 14400 * 10 ^ 5 * C_nat + 120 * (4 * C_lam_c + 2) * N_col := by positivity
      linarith only [hnn, hCδb0]
    calc 10 * (14400 * 10 ^ 5 * a ^ 6 * (C_nat * T ^ 35) +
          120 * (4 * (C_lam_c * T ^ 4) + 2) * (N_col * T ^ 2))
        ≤ 10 * (14400 * 10 ^ 5 * C_nat + 120 * (4 * C_lam_c + 2) * N_col) * T ^ 45 := by
          have := mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) (by norm_num : (0 : ℝ) ≤ 10)
          exact this.trans_eq (by ring)
      _ ≤ C_big * T ^ 45 := mul_le_mul_of_nonneg_right hCbig_lo (by positivity)
      _ ≤ Ps := hP_Big
  obtain ⟨hx_hot_le, hx_cold_le, hstrip_raw⟩ := centralpin_strip_extend_at ha ha800 hν1 hν2
    hDir rfl hPEc hPFc hCq0 hPb_big (by linarith only [hKh_3000])
    (by positivity : 0 < N_col * T ^ 2) (by positivity) (by positivity) (by positivity) (by positivity)
    hlam1 hlamP hP_Cq96 hPs_Pb_sm (by rw [hZ_eq] at hZP; linarith only [hZP]) hbuf_sm
    φ heig hstar hφn hmodes (fun x hx => let h := hpt x hx; ⟨h.2.1, h.1, h.2.2.1, h.2.2.2.2⟩) hnat
  rw [← hZ_eq] at hx_hot_le hx_cold_le hstrip_raw
  set N_strip : ℝ := C_strip * T ^ 22
  have hstrip_bd : ∀ η ∈ Icc (-Z) Z,
      ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (xof P_b innerC0 η)‖ +
      ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 (xof P_b innerC0 η)‖ +
      ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (xof P_b innerC0 η) / (Ps : ℂ)‖ +
      ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 (xof P_b innerC0 η) / (Ps : ℂ)‖ ≤
        N_strip := fun η hη => (hstrip_raw η hη).trans (by
    have h1_22 : (1 : ℝ) ≤ T ^ 22 := one_le_pow₀ ha1
    simp only [N_strip]; rw [hCstrip_eq]; nlinarith only [h1_22, hNmode0, hCh0])
  set B_d : ℝ := C_Bd * T ^ 42 / P_b
  set B_F : ℝ := C_BF * T ^ 43 / P_b
  set B_u : ℝ := C_Bu * T ^ 46 / P_b
  set B_χ0 : ℝ := C_χ0 * T ^ 46 / P_b
  have hZ_le_CZT : Z ≤ C_Z * T := by linarith only [hZ_le_CZ]
  have hBd_le : 2 * Z * ((14400 * 10 ^ 5 * a ^ 6 * (C_nat * T ^ 35) / P_b +
      120 * (4 * (C_lam_c * T ^ 4) + 2) * (N_col * T ^ 2) / P_b) +
      2 * Z * (24 * a * N_strip / P_b)) ≤ B_d := by
    have hp1 : a ^ 6 * T ^ 35 ≤ T ^ 41 := by
      calc a ^ 6 * T ^ 35 ≤ T ^ 6 * T ^ 35 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le haT 6) (by positivity)
        _ = T ^ 41 := by rw [← pow_add]
    have ht1 : 14400 * 10 ^ 5 * a ^ 6 * (C_nat * T ^ 35) / P_b ≤ 14400 * 10 ^ 5 * C_nat * T ^ 41 / P_b := by
      rw [show 14400 * 10 ^ 5 * a ^ 6 * (C_nat * T ^ 35) = 14400 * 10 ^ 5 * C_nat * (a ^ 6 * T ^ 35) by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp1 (by positivity)) hPb0.le
    have ht2 : 120 * (4 * (C_lam_c * T ^ 4) + 2) * (N_col * T ^ 2) / P_b ≤
        120 * (4 * C_lam_c + 2) * N_col * T ^ 41 / P_b := by
      have h4 : 4 * (C_lam_c * T ^ 4) + 2 ≤ (4 * C_lam_c + 2) * T ^ 4 := by
        have := one_le_pow₀ ha1 (n := 4); nlinarith only [this, hClamc0]
      have hp6 : T ^ 4 * T ^ 2 ≤ T ^ 41 := by rw [← pow_add]; exact pow_le_pow_right₀ ha1 (by norm_num)
      refine div_le_div_of_nonneg_right ?_ hPb0.le
      calc 120 * (4 * (C_lam_c * T ^ 4) + 2) * (N_col * T ^ 2)
          ≤ 120 * ((4 * C_lam_c + 2) * T ^ 4) * (N_col * T ^ 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by norm_num)) (by positivity)
        _ = 120 * (4 * C_lam_c + 2) * N_col * (T ^ 4 * T ^ 2) := by ring
        _ ≤ 120 * (4 * C_lam_c + 2) * N_col * T ^ 41 := mul_le_mul_of_nonneg_left hp6 (by positivity)
    have ht3 : 2 * Z * (24 * a * N_strip / P_b) ≤ 48 * C_Z * C_strip * T ^ 41 / P_b := by
      have hp24 : T * (T * T ^ 22) ≤ T ^ 41 := by
        have he : T * (T * T ^ 22) = T ^ 24 := by ring
        rw [he]; exact pow_le_pow_right₀ ha1 (by norm_num)
      calc 2 * Z * (24 * a * (C_strip * T ^ 22) / P_b)
          ≤ 2 * (C_Z * T) * (24 * T * (C_strip * T ^ 22) / P_b) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hZ_le_CZT two_pos.le)
              (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left haT (by norm_num)) (by positivity)) hPb0.le)
              (by positivity) (by positivity)
        _ = 48 * C_Z * C_strip * (T * (T * T ^ 22)) / P_b := by ring
        _ ≤ 48 * C_Z * C_strip * T ^ 41 / P_b :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp24 (by positivity)) hPb0.le
    have hinner := add_le_add (add_le_add ht1 ht2) ht3
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hZ_le_CZT two_pos.le) hinner (by positivity) (by positivity)
    refine hmul.trans_eq ?_
    simp only [B_d]; rw [hCBd_eq]
    have hT42 : T * T ^ 41 = T ^ 42 := by rw [← pow_succ']
    generalize T ^ 41 = U at hT42 ⊢
    have he : 2 * (C_Z * T) *
        (14400 * 10 ^ 5 * C_nat * U / P_b + 120 * (4 * C_lam_c + 2) * N_col * U / P_b +
          48 * C_Z * C_strip * U / P_b) =
        2 * C_Z * (14400 * 10 ^ 5 * C_nat + 120 * (4 * C_lam_c + 2) * N_col +
          48 * C_Z * C_strip) * (T * U) / P_b := by ring
    rw [he, hT42]
  have hBF_le : (16 * a * N_strip + 4 * N_strip) / P_b + 4 * (Z + 3) * B_d +
      (2 * Z + 7) * (C_δb * T ^ 7 / P_b) * N_strip ≤ B_F := by
    have ht1 : (16 * a * N_strip + 4 * N_strip) / P_b ≤ 20 * C_strip * T ^ 43 / P_b := by
      have hp23 : T * T ^ 22 ≤ T ^ 43 := by rw [← pow_succ']; exact pow_le_pow_right₀ ha1 (by norm_num)
      have h16 : 16 * a * (C_strip * T ^ 22) + 4 * (C_strip * T ^ 22) ≤ 20 * C_strip * (T * T ^ 22) := by
        have : 4 * (C_strip * T ^ 22) ≤ 4 * T * (C_strip * T ^ 22) :=
          mul_le_mul_of_nonneg_right (by linarith only [ha1]) (by positivity)
        have h2 : 16 * a * (C_strip * T ^ 22) ≤ 16 * T * (C_strip * T ^ 22) :=
          mul_le_mul_of_nonneg_right (by linarith only [haT]) (by positivity)
        linarith only [this, h2, show 16 * T * (C_strip * T ^ 22) + 4 * T * (C_strip * T ^ 22) = 20 * C_strip * (T * T ^ 22) by ring]
      exact div_le_div_of_nonneg_right (h16.trans (mul_le_mul_of_nonneg_left hp23 (by positivity))) hPb0.le
    have ht2 : 4 * (Z + 3) * B_d ≤ 4 * C_Z * C_Bd * T ^ 43 / P_b := by
      have hT43 : T * T ^ 42 = T ^ 43 := by rw [← pow_succ']
      calc 4 * (Z + 3) * (C_Bd * T ^ 42 / P_b)
          ≤ 4 * (C_Z * T) * (C_Bd * T ^ 42 / P_b) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [hZ_le_CZ]) (by norm_num)) (by positivity)
        _ = 4 * C_Z * C_Bd * (T * T ^ 42) / P_b := by generalize T ^ 42 = U; ring
        _ = 4 * C_Z * C_Bd * T ^ 43 / P_b := by rw [hT43]
    have ht3 : (2 * Z + 7) * (C_δb * T ^ 7 / P_b) * N_strip ≤ 2 * C_Z * C_δb * C_strip * T ^ 43 / P_b := by
      have h2Z : 2 * Z + 7 ≤ 2 * C_Z * T := by linarith only [hZ_le_CZ]
      have hp30 : T * T ^ 7 * T ^ 22 ≤ T ^ 43 := by
        have he : T * T ^ 7 * T ^ 22 = T ^ 30 := by ring
        rw [he]; exact pow_le_pow_right₀ ha1 (by norm_num)
      calc (2 * Z + 7) * (C_δb * T ^ 7 / P_b) * (C_strip * T ^ 22)
          ≤ (2 * C_Z * T) * (C_δb * T ^ 7 / P_b) * (C_strip * T ^ 22) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2Z (by positivity)) (by positivity)
        _ = 2 * C_Z * C_δb * C_strip * (T * T ^ 7 * T ^ 22) / P_b := by ring
        _ ≤ 2 * C_Z * C_δb * C_strip * T ^ 43 / P_b :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp30 (by positivity)) hPb0.le
    exact (add_le_add (add_le_add ht1 ht2) ht3).trans_eq (by
      simp only [B_F]; rw [hCBF_eq]; generalize T ^ 43 = U; ring)
  have hfy_cold : fundY1' (-Z) * N_strip ≤ 2 * C_strip / P_b := by
    have h1 := fundY1'_cold_bound hZ0
    have hlog_close : K_h * (log Ps - log P_b) ≤ 1 := by
      rcases le_total Ps P_b with hle | hge
      · have hlb : log Ps ≤ log P_b := Real.log_le_log hPs0 hle
        nlinarith only [hlb, hKh_3000]
      · have h1' := Real.log_le_sub_one_of_pos (div_pos hPs0 hPb0)
        rw [Real.log_div hPs0.ne' hPb0.ne'] at h1'
        have h2' : Ps / P_b - 1 = (Ps - P_b) / P_b := by field_simp [hPb0.ne']
        rw [h2'] at h1'
        have h3' : K_h * (Ps - P_b) ≤ P_b / 4 := by
          have hK : K_h ≤ K_h * log P_b + 10 := by nlinarith only [hKh_3000, hlogPb10]
          calc K_h * (Ps - P_b) ≤ (K_h * log P_b + 10) * |Ps - P_b| := by
                rw [abs_of_nonneg (sub_nonneg.mpr hge)]
                exact mul_le_mul_of_nonneg_right hK (sub_nonneg.mpr hge)
            _ = |Ps - P_b| * (K_h * log P_b + 10) := mul_comm _ _
            _ ≤ P_b / 4 := hPs_Pb_sm
        calc K_h * (log Ps - log P_b) ≤ K_h * ((Ps - P_b) / P_b) :=
              mul_le_mul_of_nonneg_left h1' (by linarith only [hKh_3000])
          _ = K_h * (Ps - P_b) / P_b := by ring
          _ ≤ (P_b / 4) / P_b := div_le_div_of_nonneg_right h3' hPb0.le
          _ ≤ 1 := by rw [div_le_one hPb0]; linarith only [hPb0]
    have hexpZ : exp (-Z) ≤ exp (-(K_h * log Ps)) := by
      apply exp_le_exp.mpr
      rw [hZ_eq]
      have he : K_h * (log Ps - log P_b) = K_h * log Ps - K_h * log P_b := by ring
      linarith only [hlog_close, he]
    have h1Z : 1 + Z ≤ 1 + (K_h * T + 10) := by rw [hZ_eq]; nlinarith only [hKh_3000, hlogPb_le_T]
    have h2 : fundY1' (-Z) * T ^ 22 ≤ 1 / Ps := by
      calc fundY1' (-Z) * T ^ 22
          ≤ (6 + |innerC0|) * exp (-innerC0) * (1 + Z) * exp (-Z) * T ^ 22 :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ ≤ (6 + |innerC0|) * exp (-innerC0) * (1 + (K_h * T + 10)) * exp (-(K_h * log Ps)) * T ^ 22 :=
            mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left h1Z (by positivity)) hexpZ
              (exp_pos _).le (by positivity)) (by positivity)
        _ ≤ 1 / Ps := hP_Kh_exp
    have hPs_Pb : 1 / Ps ≤ 2 / P_b := by
      rw [div_le_div_iff₀ hPs0 hPb0]; linarith only [hPb_le_2Ps]
    calc fundY1' (-Z) * (C_strip * T ^ 22) = C_strip * (fundY1' (-Z) * T ^ 22) := by ring
      _ ≤ C_strip * (2 / P_b) := mul_le_mul_of_nonneg_left (h2.trans hPs_Pb) hCstrip0
      _ = 2 * C_strip / P_b := by ring
  have hPs4_Pb : Ps ^ (-(4 : ℝ)) ≤ 2 / P_b := by
    have h1 : Ps ^ (-(4 : ℝ)) ≤ Ps⁻¹ := by
      rw [← rpow_neg_one]; exact rpow_le_rpow_of_exponent_le hP1 (by norm_num)
    have h2 : Ps⁻¹ ≤ 2 / P_b := by rw [inv_eq_one_div, div_le_div_iff₀ hPs0 hPb0]; linarith only [hPb_le_2Ps]
    exact h1.trans h2
  set N_h_end : ℝ := 2 * C_h * T ^ 22
  have hBu_le : 4 * Z * (14400 * 10 ^ 5 * a ^ 6 * (C_nat * T ^ 35) / P_b + fundY1' (-Z) * N_strip +
      Z * (B_F + 2 * (4 * (2 * N_h_end * Ps ^ (-(4 : ℝ))) +
        14400 * 10 ^ 5 * a ^ 6 * (C_nat * T ^ 35) / P_b + fundY1' (-Z) * N_strip + 2 * Z * B_F))) +
    32 * exp 1 * (2 * N_h_end * Ps ^ (-(4 : ℝ))) +
    64 * exp 1 * (B_F + 2 * (4 * (2 * N_h_end * Ps ^ (-(4 : ℝ))) +
      14400 * 10 ^ 5 * a ^ 6 * (C_nat * T ^ 35) / P_b + fundY1' (-Z) * N_strip + 2 * Z * B_F)) ≤ B_u := by
    have he_hot : 2 * N_h_end * Ps ^ (-(4 : ℝ)) ≤ 8 * C_h * T ^ 44 / P_b := by
      calc 2 * (2 * C_h * T ^ 22) * Ps ^ (-(4 : ℝ))
          ≤ 2 * (2 * C_h * T ^ 22) * (2 / P_b) := mul_le_mul_of_nonneg_left hPs4_Pb (by positivity)
        _ = 8 * C_h * T ^ 22 / P_b := by ring
        _ ≤ 8 * C_h * T ^ 44 / P_b :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha1 (by norm_num)) (by positivity)) hPb0.le
    have he_hot_46 : 2 * N_h_end * Ps ^ (-(4 : ℝ)) ≤ 8 * C_h * T ^ 46 / P_b :=
      he_hot.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha1 (by norm_num)) (by positivity)) hPb0.le)
    have he_end41 : 14400 * 10 ^ 5 * a ^ 6 * (C_nat * T ^ 35) / P_b ≤ 14400 * 10 ^ 5 * C_nat * T ^ 44 / P_b := by
      have hp : a ^ 6 * T ^ 35 ≤ T ^ 44 := by
        calc a ^ 6 * T ^ 35 ≤ T ^ 6 * T ^ 35 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le haT 6) (by positivity)
          _ = T ^ 41 := by rw [← pow_add]
          _ ≤ T ^ 44 := pow_le_pow_right₀ ha1 (by norm_num)
      rw [show 14400 * 10 ^ 5 * a ^ 6 * (C_nat * T ^ 35) = 14400 * 10 ^ 5 * C_nat * (a ^ 6 * T ^ 35) by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) hPb0.le
    have he_end45 : 14400 * 10 ^ 5 * a ^ 6 * (C_nat * T ^ 35) / P_b ≤ 14400 * 10 ^ 5 * C_nat * T ^ 45 / P_b :=
      he_end41.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha1 (by norm_num)) (by positivity)) hPb0.le)
    have hfy44 : fundY1' (-Z) * N_strip ≤ 2 * C_strip * T ^ 44 / P_b :=
      hfy_cold.trans (div_le_div_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ha1)) hPb0.le)
    have hfy45 : fundY1' (-Z) * N_strip ≤ 2 * C_strip * T ^ 45 / P_b :=
      hfy_cold.trans (div_le_div_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ha1)) hPb0.le)
    have hBF44 : B_F ≤ C_BF * T ^ 44 / P_b :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha1 (by norm_num)) hCBF0) hPb0.le
    have h2ZBF : 2 * Z * B_F ≤ 2 * C_Z * C_BF * T ^ 44 / P_b := by
      have hT44 : T * T ^ 43 = T ^ 44 := by rw [← pow_succ']
      calc 2 * Z * (C_BF * T ^ 43 / P_b)
          ≤ 2 * (C_Z * T) * (C_BF * T ^ 43 / P_b) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZ_le_CZT two_pos.le) (by positivity)
        _ = 2 * C_Z * C_BF * (T * T ^ 43) / P_b := by generalize T ^ 43 = U; ring
        _ = 2 * C_Z * C_BF * T ^ 44 / P_b := by rw [hT44]
    set ε_tot_expr := B_F + 2 * (4 * (2 * N_h_end * Ps ^ (-(4 : ℝ))) +
      14400 * 10 ^ 5 * a ^ 6 * (C_nat * T ^ 35) / P_b + fundY1' (-Z) * N_strip + 2 * Z * B_F)
    have hε_tot : ε_tot_expr ≤ C_εtot * T ^ 44 / P_b := by
      have h4h : 4 * (2 * N_h_end * Ps ^ (-(4 : ℝ))) ≤ 32 * C_h * T ^ 44 / P_b :=
        (mul_le_mul_of_nonneg_left he_hot (by norm_num)).trans_eq (by generalize T ^ 44 = U; ring)
      have hin := add_le_add (add_le_add (add_le_add h4h he_end41) hfy44) h2ZBF
      exact (add_le_add hBF44 (mul_le_mul_of_nonneg_left hin two_pos.le)).trans_eq (by
        rw [hCεtot_eq]; generalize T ^ 44 = U; ring)
    have hε_tot_46 : ε_tot_expr ≤ C_εtot * T ^ 46 / P_b :=
      hε_tot.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha1 (by norm_num)) hCεtot0) hPb0.le)
    have hZ_εtot : Z * ε_tot_expr ≤ C_Z * C_εtot * T ^ 45 / P_b := by
      have hT45 : T * T ^ 44 = T ^ 45 := by rw [← pow_succ']
      calc Z * ε_tot_expr ≤ (C_Z * T) * (C_εtot * T ^ 44 / P_b) :=
            mul_le_mul hZ_le_CZT hε_tot (by
              simp only [ε_tot_expr]
              have hf'0 : 0 ≤ fundY1' (-Z) := fundY1'_nonneg (-Z)
              positivity) (by positivity)
        _ = C_Z * C_εtot * (T * T ^ 44) / P_b := by generalize T ^ 44 = U; ring
        _ = C_Z * C_εtot * T ^ 45 / P_b := by rw [hT45]
    have hterm1 : 4 * Z * (14400 * 10 ^ 5 * a ^ 6 * (C_nat * T ^ 35) / P_b +
        fundY1' (-Z) * N_strip + Z * ε_tot_expr) ≤
        4 * C_Z * (14400 * 10 ^ 5 * C_nat + 2 * C_strip + C_Z * C_εtot) * T ^ 46 / P_b := by
      have hT46 : T * T ^ 45 = T ^ 46 := by rw [← pow_succ']
      have hin := add_le_add (add_le_add he_end45 hfy45) hZ_εtot
      have hnn : 0 ≤ 14400 * 10 ^ 5 * a ^ 6 * (C_nat * T ^ 35) / P_b +
          fundY1' (-Z) * N_strip + Z * ε_tot_expr := by
        have hf'0 : 0 ≤ fundY1' (-Z) := fundY1'_nonneg (-Z)
        simp only [ε_tot_expr]; positivity
      calc 4 * Z * (14400 * 10 ^ 5 * a ^ 6 * (C_nat * T ^ 35) / P_b +
            fundY1' (-Z) * N_strip + Z * ε_tot_expr)
          ≤ 4 * (C_Z * T) * (14400 * 10 ^ 5 * C_nat * T ^ 45 / P_b +
            2 * C_strip * T ^ 45 / P_b + C_Z * C_εtot * T ^ 45 / P_b) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hZ_le_CZT (by norm_num)) hin hnn (by positivity)
        _ = 4 * C_Z * (14400 * 10 ^ 5 * C_nat + 2 * C_strip + C_Z * C_εtot) * (T * T ^ 45) / P_b := by
            generalize T ^ 45 = U; ring
        _ = 4 * C_Z * (14400 * 10 ^ 5 * C_nat + 2 * C_strip + C_Z * C_εtot) * T ^ 46 / P_b := by rw [hT46]
    have hterm2 : 32 * exp 1 * (2 * N_h_end * Ps ^ (-(4 : ℝ))) ≤
        32 * exp 1 * (8 * C_h) * T ^ 46 / P_b :=
      (mul_le_mul_of_nonneg_left he_hot_46 (by positivity)).trans_eq (by generalize T ^ 46 = U; ring)
    have hterm3 : 64 * exp 1 * ε_tot_expr ≤ 64 * exp 1 * C_εtot * T ^ 46 / P_b :=
      (mul_le_mul_of_nonneg_left hε_tot_46 (by positivity)).trans_eq (by generalize T ^ 46 = U; ring)
    exact (add_le_add (add_le_add hterm1 hterm2) hterm3).trans_eq (by
      simp only [B_u]; rw [hCBu_eq]; generalize T ^ 46 = U; ring)
  have hhot_end : ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (xof P_b innerC0 Z)‖ ≤
      N_h_end * Ps ^ (-(4 : ℝ)) ∧
      ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (xof P_b innerC0 Z)‖ ≤
      N_h_end * Ps ^ (-(4 : ℝ)) := by
    obtain ⟨_, hu, hu', _, _⟩ := hpt (xof P_b innerC0 Z) hx_hot_le
    have hxp_le2 : xof P_b innerC0 Z ≤ 2 := by
      have hc0 := innerC0_bounds
      have hc2 : |innerC0| ≤ 2 := abs_le.mpr ⟨by linarith only [hc0.1], by linarith only [hc0.2]⟩
      have he : xof P_b innerC0 Z - 1 = (Z - innerC0) / P_b := by unfold xof; ring
      have h1 : (Z - innerC0) / P_b ≤ 1 := by
        rw [div_le_one hPb0]; linarith only [hZP, (abs_le.mp hc2).1, hPb0]
      linarith only [he, h1]
    have hxp0 : 0 ≤ xof P_b innerC0 Z := (hEx_hot _ le_rfl).1
    have h1x2 : (1 + xof P_b innerC0 Z) ^ (1 / 2 : ℝ) ≤ 2 := by
      have h1 : (1 + xof P_b innerC0 Z) ^ (1 / 2 : ℝ) ≤ 4 ^ (1 / 2 : ℝ) :=
        rpow_le_rpow (by linarith only [hxp0]) (by linarith only [hxp_le2]) (by norm_num)
      have h2 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← rpow_mul zero_le_two]; norm_num
      linarith only [h1, h2]
    have h1xm : (1 + xof P_b innerC0 Z) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
      have := rpow_le_rpow_of_exponent_le (by linarith only [hxp0] : (1 : ℝ) ≤ 1 + xof P_b innerC0 Z)
        (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      rwa [rpow_zero] at this
    constructor
    · exact hu.trans ((mul_le_mul_of_nonneg_left h1x2 (by positivity)).trans_eq (by simp only [N_h_end]; ring))
    · exact hu'.trans ((mul_le_of_le_one_right (by positivity) h1xm).trans (by
        simp only [N_h_end]
        have hnn : 0 ≤ C_h * T ^ 22 * Ps ^ (-(4 : ℝ)) := by positivity
        linarith only [hnn, show 2 * C_h * T ^ 22 * Ps ^ (-(4 : ℝ)) = 2 * (C_h * T ^ 22 * Ps ^ (-(4 : ℝ))) by ring]))
  have hxm0 : 0 ≤ xof P_b innerC0 (-Z) := by
    have hc0 := innerC0_bounds
    have hc2 : |innerC0| ≤ 2 := abs_le.mpr ⟨by linarith only [hc0.1], by linarith only [hc0.2]⟩
    have he : xof P_b innerC0 (-Z) - 1 = (-Z - innerC0) / P_b := by unfold xof; ring
    have h1 : -(1 : ℝ) ≤ (-Z - innerC0) / P_b := by
      rw [le_div_iff₀ hPb0]; linarith only [hZP, (abs_le.mp hc2).2, hPb0]
    linarith only [he, h1]
  obtain ⟨τ, hτ_bd, hstrip_approx⟩ := centralpin_strip_approx_at ha ha800 hν1 hν2 hDir rfl hPEc hPFc
    hμ0 hμ1 hCq0 hPb_big hPs_le_2Pb hZ100 hZP hZV hx_cold_le
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) hδb0 hδb1
    hlam1 hlamP hP_Cq96 hBd_le hBF_le hBu_le φ heig hstar hφn
    (hnat _ ⟨hxm0, hx_cold_le⟩) hstrip_bd hhot_end hprof_b
  have hBχ0_v : (2 * B_u + B_d) + 2 * N_strip * (C_δFa * T ^ 8 / P_b) ≤ B_χ0 := by
    have hBd46 : B_d ≤ C_Bd * T ^ 46 / P_b :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha1 (by norm_num)) hCBd0) hPb0.le
    have hNδ : 2 * N_strip * (C_δFa * T ^ 8 / P_b) ≤ 2 * C_strip * C_δFa * T ^ 46 / P_b := by
      have hp30 : T ^ 22 * T ^ 8 ≤ T ^ 46 := by rw [← pow_add]; exact pow_le_pow_right₀ ha1 (by norm_num)
      calc 2 * (C_strip * T ^ 22) * (C_δFa * T ^ 8 / P_b)
          = 2 * C_strip * C_δFa * (T ^ 22 * T ^ 8) / P_b := by ring
        _ ≤ 2 * C_strip * C_δFa * T ^ 46 / P_b :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp30 (by positivity)) hPb0.le
    exact (add_le_add (add_le_add (le_refl (2 * B_u)) hBd46) hNδ).trans_eq (by
      simp only [B_u, B_χ0]; rw [hCχ0_eq]; generalize T ^ 46 = U; ring)
  have hBχ0_u : B_u + 2 * N_strip * (C_δFa * T ^ 8 / P_b) ≤ B_χ0 := by
    have hnn1 : 0 ≤ B_u := by positivity
    have hnn2 : 0 ≤ B_d := by positivity
    linarith only [hBχ0_v, hnn1, hnn2]
  set N_h_se : ℝ := 7 * C_h * T ^ 22
  have hhot_Eu : ∀ x ≥ xof P_b innerC0 Z,
      Pr.E x * ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ^ 2 ≤
        N_h_se ^ 2 * Ps ^ (-(6 : ℝ)) := by
    intro x hx
    obtain ⟨hx0, hEx⟩ := hEx_hot x hx
    have hu := (hpt x (hx_hot_le.trans hx)).2.1
    have hu2 : ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ^ 2 ≤
        (C_h * T ^ 22) ^ 2 * Ps ^ (-(8 : ℝ)) * (1 + x) := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hu 2
      refine h1.trans_eq ?_
      have hp8 : (Ps ^ (-(4 : ℝ))) ^ 2 = Ps ^ (-(8 : ℝ)) := by
        rw [← rpow_natCast _ 2, ← rpow_mul hPs0.le]; congr 1; push_cast; ring
      have h1x : ((1 + x) ^ (1 / 2 : ℝ)) ^ 2 = 1 + x := by
        rw [← rpow_natCast _ 2, ← rpow_mul (by linarith only [hx0])]; norm_num
      rw [mul_pow, mul_pow, hp8, h1x]
    have hP6 : Ps ^ 2 * Ps ^ (-(8 : ℝ)) = Ps ^ (-(6 : ℝ)) := by
      rw [← rpow_natCast Ps 2, ← rpow_add hPs0]; congr 1; push_cast; ring
    calc Pr.E x * ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ^ 2
        ≤ Pr.E x * ((C_h * T ^ 22) ^ 2 * Ps ^ (-(8 : ℝ)) * (1 + x)) :=
          mul_le_mul_of_nonneg_left hu2 (hDir.hE x hx0).1
      _ = (Pr.E x * (1 + x)) * ((C_h * T ^ 22) ^ 2 * Ps ^ (-(8 : ℝ))) := by ring
      _ ≤ (48 * Ps ^ 2) * ((C_h * T ^ 22) ^ 2 * Ps ^ (-(8 : ℝ))) :=
          mul_le_mul_of_nonneg_right hEx (by positivity)
      _ = 48 * (C_h * T ^ 22) ^ 2 * (Ps ^ 2 * Ps ^ (-(8 : ℝ))) := by ring
      _ ≤ 49 * (C_h * T ^ 22) ^ 2 * Ps ^ (-(6 : ℝ)) := by
          rw [hP6]; have hnn : 0 ≤ (C_h * T ^ 22) ^ 2 * Ps ^ (-(6 : ℝ)) := by positivity
          linarith only [hnn, show 48 * (C_h * T ^ 22) ^ 2 * Ps ^ (-(6 : ℝ)) = 48 * ((C_h * T ^ 22) ^ 2 * Ps ^ (-(6 : ℝ))) by ring,
            show 49 * (C_h * T ^ 22) ^ 2 * Ps ^ (-(6 : ℝ)) = 49 * ((C_h * T ^ 22) ^ 2 * Ps ^ (-(6 : ℝ))) by ring]
      _ = N_h_se ^ 2 * Ps ^ (-(6 : ℝ)) := by simp only [N_h_se]; ring
  obtain ⟨hpin_z, hpin_bd, hy0_bd⟩ := centralpin_from_strip_at ha ha800 hν2 hDir hCq0
    hPb_big hPs_le_2Pb hZ100 hZM hZP hZa_P hx_cold_le
    (by positivity) (by positivity) (by positivity) hCFa0 hChc0 hCpin0 hδFa0
    (by positivity) (by positivity) hBχ0_u hBχ0_v hτ_bd φ hstar hφn hstrip_approx
    hhot_Eu hFa_dom hFa_rep hFa_X hFa_strip hFa_se hFa_approx hFa_hot
    hω hωs hpin_pos hpin_mem hpin_C hpin_Fa
  refine ⟨hpin_z, ?_, ?_⟩
  · have hBχ0_le : B_χ0 ≤ C_χ0 * T ^ 50 := by
      simp only [B_χ0]
      exact (div_le_self (by positivity) hPb1).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha1 (by norm_num)) hCχ0_0)
    have hNs50 : N_strip ≤ C_strip * T ^ 50 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha1 (by norm_num)) hCstrip0
    have hnum : 2 * N_strip + C_pin_ω * B_χ0 ≤ C_pin * T ^ 50 := by
      have h1 := add_le_add (mul_le_mul_of_nonneg_left hNs50 two_pos.le)
        (mul_le_mul_of_nonneg_left hBχ0_le hCpin0)
      exact h1.trans ((by generalize T ^ 50 = U; ring :
        2 * (C_strip * T ^ 50) + C_pin_ω * (C_χ0 * T ^ 50) = (2 * C_strip + C_pin_ω * C_χ0) * T ^ 50).trans_le
        (mul_le_mul_of_nonneg_right (by rw [hCpin_eq]; exact le_max_left _ _) (by positivity)))
    exact hpin_bd.trans (div_le_div_of_nonneg_right hnum hPb0.le)
  · have hBχ0_50 : B_χ0 ≤ C_χ0 * T ^ 50 / P_b :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha1 (by norm_num)) hCχ0_0) hPb0.le
    have ht1 : (1 + C_pin_ω * C_Fa + C_pin_ω * C_hc) * B_χ0 ≤
        (1 + C_pin_ω * C_Fa + C_pin_ω * C_hc) * C_χ0 * T ^ 50 / P_b :=
      (mul_le_mul_of_nonneg_left hBχ0_50 (by positivity)).trans_eq (by generalize T ^ 50 = U; ring)
    have ht2 : √Cq * Ps ^ (-(49 : ℝ)) * (N_col * T ^ 2 + 2 * N_strip * C_Fa) ≤
        2 * √Cq * (N_col + 2 * C_strip * C_Fa) * T ^ 50 / P_b := by
      have hP49 : Ps ^ (-(49 : ℝ)) ≤ 2 / P_b :=
        (rpow_le_rpow_of_exponent_le hP1 (by norm_num : -(49 : ℝ) ≤ -(4 : ℝ))).trans hPs4_Pb
      have hsum : N_col * T ^ 2 + 2 * N_strip * C_Fa ≤ (N_col + 2 * C_strip * C_Fa) * T ^ 50 := by
        have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha1 (by norm_num) : T ^ 2 ≤ T ^ 50) hNcol0.le
        have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha1 (by norm_num) : T ^ 22 ≤ T ^ 50)
          (show 0 ≤ 2 * C_strip * C_Fa by positivity)
        have he : 2 * N_strip * C_Fa = (2 * C_strip * C_Fa) * T ^ 22 := by simp only [N_strip]; ring
        rw [he]; exact (add_le_add h1 h2).trans_eq (by generalize T ^ 50 = U; ring)
      calc √Cq * Ps ^ (-(49 : ℝ)) * (N_col * T ^ 2 + 2 * N_strip * C_Fa)
          ≤ √Cq * (2 / P_b) * ((N_col + 2 * C_strip * C_Fa) * T ^ 50) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hP49 (Real.sqrt_nonneg _)) hsum (by positivity) (by positivity)
        _ = 2 * √Cq * (N_col + 2 * C_strip * C_Fa) * T ^ 50 / P_b := by generalize T ^ 50 = U; ring
    have ht3 : 60 * a * √(Z * 2) * B_χ0 ≤ 120 * C_Z * C_χ0 * T ^ 50 / P_b := by
      have hsq : √(Z * 2) ≤ 2 * C_Z * T := by
        rw [Real.sqrt_le_left (by positivity)]
        have h2Z : Z * 2 ≤ 2 * C_Z * T := by linarith only [hZ_le_CZT]
        have hge1 : 1 ≤ 2 * C_Z * T := by nlinarith only [hKh_3000, ha1, hCZ_eq]
        nlinarith only [h2Z, hge1]
      have hp48 : T * T * T ^ 46 ≤ T ^ 50 := by
        have he : T * T * T ^ 46 = T ^ 48 := by ring
        rw [he]; exact pow_le_pow_right₀ ha1 (by norm_num)
      calc 60 * a * √(Z * 2) * (C_χ0 * T ^ 46 / P_b)
          ≤ 60 * T * (2 * C_Z * T) * (C_χ0 * T ^ 46 / P_b) :=
            mul_le_mul_of_nonneg_right (mul_le_mul (by linarith only [haT]) hsq (Real.sqrt_nonneg _) (by positivity))
              (by positivity)
        _ = 120 * C_Z * C_χ0 * (T * T * T ^ 46) / P_b := by ring
        _ ≤ 120 * C_Z * C_χ0 * T ^ 50 / P_b :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp48 (by positivity)) hPb0.le
    have ht4 : 6 * N_h_se * Ps ^ (-(3 : ℝ)) + 8 * N_strip / P_b ≤
        (84 * C_h + 8 * C_strip) * T ^ 50 / P_b := by
      have hP3 : Ps ^ (-(3 : ℝ)) ≤ 2 / P_b := by
        have h1 : Ps ^ (-(3 : ℝ)) ≤ Ps⁻¹ := by
          rw [← rpow_neg_one]; exact rpow_le_rpow_of_exponent_le hP1 (by norm_num)
        have h2 : Ps⁻¹ ≤ 2 / P_b := by rw [inv_eq_one_div, div_le_div_iff₀ hPs0 hPb0]; linarith only [hPb_le_2Ps]
        exact h1.trans h2
      have h1 : 6 * N_h_se * Ps ^ (-(3 : ℝ)) ≤ 84 * C_h * T ^ 50 / P_b := by
        calc 6 * (7 * C_h * T ^ 22) * Ps ^ (-(3 : ℝ))
            ≤ 6 * (7 * C_h * T ^ 22) * (2 / P_b) := mul_le_mul_of_nonneg_left hP3 (by positivity)
          _ = 84 * C_h * T ^ 22 / P_b := by ring
          _ ≤ 84 * C_h * T ^ 50 / P_b :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ ha1 (by norm_num)) (by positivity)) hPb0.le
      have h2 : 8 * N_strip / P_b ≤ 8 * C_strip * T ^ 50 / P_b := by
        simp only [N_strip]
        rw [show 8 * (C_strip * T ^ 22) = 8 * C_strip * T ^ 22 by ring]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha1 (by norm_num)) (by positivity)) hPb0.le
      exact (add_le_add h1 h2).trans_eq (by generalize T ^ 50 = U; ring)
    have hsum := add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4
    refine hy0_bd.trans (hsum.trans ?_)
    have hrew : (1 + C_pin_ω * C_Fa + C_pin_ω * C_hc) * C_χ0 * T ^ 50 / P_b +
        2 * √Cq * (N_col + 2 * C_strip * C_Fa) * T ^ 50 / P_b +
        120 * C_Z * C_χ0 * T ^ 50 / P_b + (84 * C_h + 8 * C_strip) * T ^ 50 / P_b =
        ((1 + C_pin_ω * C_Fa + C_pin_ω * C_hc) * C_χ0 +
          2 * √Cq * (N_col + 2 * C_strip * C_Fa) +
          120 * C_Z * C_χ0 + (84 * C_h + 8 * C_strip)) * T ^ 50 / P_b := by
      generalize T ^ 50 = U; ring
    rw [hrew]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by rw [hCpin_eq]; exact le_max_right _ _) (by positivity)) hPb0.le

set_option maxHeartbeats 2400000 in
/-- **Theorem `centralpinv4:theorem` (Static Pinned Central Gain) for the constructed family
(`paper.txt` lines 17357–17528)**: for any fixed `ν ∈ [1/2, 1)`, `N₀ ≥ pocketN0`, `r ∈ (0, 1/4]`,
observation width `M > 0`, and continuous compactly supported pin test `ω` vanishing on `|η| ≥ 1`
with `∫ ω ϑ' ≠ 0`, there exist `C_pin ≥ 0` and `β₀` such that for all `β ≥ β₀`, at `P_b = P_*(a)`
and `F_a = R10.refCol a f' w'`, BOTH actual central eigenvectors `φS, φA` satisfy
`F_a ∈ pairFormDomain ha`, `pinNormDenom ω P_b w' ≠ 0`, `pinX F_a = 1`, `pinX χ_i = 0`, and
`|c_i| ≤ C_pin * (a + 1)^50 / P_b`, `‖χ_i‖_{Y₀} ≤ C_pin * (a + 1)^50 / P_b` (`i ∈ {s, amp}`). -/
theorem centralpinv4_theorem_family {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') {ν N₀ r M : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4) (hM : 0 < M)
    {ω : ℝ → ℝ} (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ (C_pin : ℝ), 0 ≤ C_pin ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (Pr : CoupledProfile)
        (R : ℂ → ((Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ]
          (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))))
        (Ps lamS lamA : ℝ)
        (φS φA : (ouDomain ha).prod (ouDomain ha))
        (ψA : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ),
        let a := (mZero K K' β ν).2.2.2.1
        let P_b := Pstar a
        let Fa := R10.refCol a (asmF' K K' β ν (mZero K K' β ν)) (asmW' K K' β ν (mZero K K' β ν))
        let w' := asmW' K K' β ν (mZero K K' β ν)
        Pr.E = profE K K' β ν (mZero K K' β ν) ∧
        Pr.μ = mMu K ν a (mZero K K' β ν).2.2.1 ∧
        (∀ x, Pr.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
          (Pr.Rm (ν := ν) (by linarith)) φS =
          (lamS : ℂ) • (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) ∧
        ‖(φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ = 1 ∧
        star (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = φS ∧
        coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
          (Pr.Rm (ν := ν) (by linarith)) φA =
          (lamA : ℂ) • (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) ∧
        ouRep ha (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 0 = 1 ∧
        star (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = φA ∧
        R10.pairFormDomain ha Fa ∧
        R10.pinNormDenom ω P_b w' ≠ 0 ∧
        R10.pinX ha ω P_b w' Fa = 1 ∧
        R10.pinX ha ω P_b w' (R10.pinProj ha ω P_b w' Fa φS.1) = 0 ∧
        R10.pinX ha ω P_b w' (R10.pinProj ha ω P_b w' Fa φA.1) = 0 ∧
        ‖R10.pinX ha ω P_b w' φS.1‖ ≤ C_pin * (a + 1) ^ 50 / P_b ∧
        R10.y0Norm ha Pr P_b M (R10.pinProj ha ω P_b w' Fa φS.1) ≤ C_pin * (a + 1) ^ 50 / P_b ∧
        ‖R10.pinX ha ω P_b w' φA.1‖ ≤ C_pin * (a + 1) ^ 50 / P_b ∧
        R10.y0Norm ha Pr P_b M (R10.pinProj ha ω P_b w' Fa φA.1) ≤ C_pin * (a + 1) ^ 50 / P_b := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith only [hν1]
  have h1mν : 0 < 1 - ν := by linarith only [hν2]
  set K_strip : ℝ := max (M + 20) 3000
  have hKstrip0 : 0 ≤ K_strip := by positivity
  obtain ⟨K_h, C_h, N_mode, N_D, KA, KN, Cq, hKh_strip, _hKh_20, hCh0, hNmode0, hND0, hKA0, _hKN0,
    hCq0, β₁, hhot⟩ := centralspacev4_hot_family hF hν1 hν2 hN₀ hr0 hr hKstrip0 (Hexp := 4)
    (by norm_num) (q := 0) le_rfl
  have hKh_3000 : 3000 ≤ K_h := (le_max_right (M + 20) 3000).trans hKh_strip
  have hKh_M20 : M + 20 ≤ K_h := (le_max_left (M + 20) 3000).trans hKh_strip
  obtain ⟨C_an, hCan0, β₂, hprof_an⟩ := profile_hyp_H hF (M := K_h + 20) (by linarith only [hKh_3000])
  obtain ⟨C_hc, hChc0, hhc_eps⟩ := highv4_coefficients_family hF hω hωs hd₀ hM
  obtain ⟨β₃, hhc⟩ := hhc_eps (1 / 2) (by norm_num)
  obtain ⟨C_Fa_X, hCFaX0, β₄, hFa_fam⟩ := Fa_family hF
  obtain ⟨β₅, hrel⟩ := rel_facts hF
  obtain ⟨β₆, hscales⟩ := assembled_scales hF
  obtain ⟨β₇, hZ_spec⟩ := mZero_spec hF
  obtain ⟨β₈, hcore⟩ := core_facts hF
  -- Fixed polynomial amplitude constants (independent of `β`, `a`)
  set N_col : ℝ := max KN 1
  have hNcol1 : 1 ≤ N_col := le_max_right _ _
  have hNcol0 : 0 < N_col := by linarith only [hNcol1]
  set C_lam_c : ℝ := 2 / (1 - ν) + 12 * max N₀ 0
  have hClamc0 : 0 ≤ C_lam_c := by positivity
  set B_cb : ℝ := KA + 1
  have hBcb0 : 0 ≤ B_cb := by positivity
  set C_nat : ℝ := 60 * (B_cb + 24 * 10 ^ 13 * (N_mode + 1) + 1)
  have hCnat0 : 0 ≤ C_nat := by positivity
  set C_strip : ℝ := 2 * N_mode + 7 * C_h + 4
  have hCstrip0 : 0 ≤ C_strip := by positivity
  set C_Fa : ℝ := max C_Fa_X C_hc
  have hCFa0 : 0 ≤ C_Fa := le_trans hCFaX0 (le_max_left _ _)
  set C_pin_ω : ℝ := 2 * |∫ η, ω η * deriv innerTheta η|⁻¹ * (∫ η, |ω η|)
  have hCpin0 : 0 ≤ C_pin_ω :=
    mul_nonneg (mul_nonneg two_pos.le (inv_nonneg.mpr (abs_nonneg _)))
      (integral_nonneg fun _ => abs_nonneg _)
  set C_ab : ℝ := 64 * 10 ^ 28
  set C_sc : ℝ := 9 * (Cq + C_an) + C_ab
  have hCsc0 : 0 ≤ C_sc := by positivity
  set C_Z : ℝ := K_h + 12
  have hCZ0 : 0 ≤ C_Z := by linarith only [hKh_3000]
  -- Chain of explicit polynomial-in-`(a+1)` coefficients kept opaque to prevent `positivity`/`linarith` blowup
  obtain ⟨C_δb, hCδb_eq, hCδb0⟩ : ∃ C : ℝ, C = 2 * (C_an + C_ab) * C_Z ∧ 0 ≤ C :=
    ⟨_, rfl, by positivity⟩
  obtain ⟨C_δFa, hCδFa_eq, hCδFa0⟩ : ∃ C : ℝ, C = 2 * C_δb + (800 + (3 / 2 + C_Z) * C_δb + 2 * C_Z) +
      (512 * (3 * 10 ^ 9 + 13) + C_Z * (1200 + 2 + 2 * C_Z)) + 200 * C_Z + 2 ∧ 0 ≤ C :=
    ⟨_, rfl, by positivity⟩
  obtain ⟨C_Bd, hCBd_eq, hCBd0⟩ : ∃ C : ℝ, C = 2 * C_Z * ((14400 * 10 ^ 5 * C_nat + 120 * (4 * C_lam_c + 2) * N_col) +
      48 * C_Z * C_strip) ∧ 0 ≤ C :=
    ⟨_, rfl, by positivity⟩
  obtain ⟨C_BF, hCBF_eq, hCBF0⟩ : ∃ C : ℝ, C = 20 * C_strip + 4 * C_Z * C_Bd + 2 * C_Z * C_δb * C_strip ∧ 0 ≤ C :=
    ⟨_, rfl, by positivity⟩
  obtain ⟨C_εtot, hCεtot_eq, hCεtot0⟩ : ∃ C : ℝ, C = C_BF + 2 * (32 * C_h + 14400 * 10 ^ 5 * C_nat + 2 * C_strip + 2 * C_Z * C_BF) ∧ 0 ≤ C :=
    ⟨_, rfl, by positivity⟩
  obtain ⟨C_Bu, hCBu_eq, hCBu0⟩ : ∃ C : ℝ, C = 4 * C_Z * (14400 * 10 ^ 5 * C_nat + 2 * C_strip + C_Z * C_εtot) +
      32 * exp 1 * (8 * C_h) + 64 * exp 1 * C_εtot ∧ 0 ≤ C :=
    ⟨_, rfl, by positivity⟩
  obtain ⟨C_χ0, hCχ0_eq, hCχ0_0⟩ : ∃ C : ℝ, C = 2 * C_Bu + C_Bd + 2 * C_strip * C_δFa ∧ 0 ≤ C :=
    ⟨_, rfl, by positivity⟩
  obtain ⟨C_pin, hCpin_eq, hCpin_ge0⟩ : ∃ C : ℝ, C = max (2 * C_strip + C_pin_ω * C_χ0)
      ((1 + C_pin_ω * C_Fa + C_pin_ω * C_hc) * C_χ0 +
        2 * √Cq * (N_col + 2 * C_strip * C_Fa) +
        120 * C_Z * C_χ0 + (84 * C_h + 8 * C_strip)) ∧ 0 ≤ C :=
    ⟨_, rfl, by positivity⟩
  -- Variation thresholds (for `cold_fuel_variation_at`) + pin thresholds
  set C₁_thr : ℝ := max (8 * 10 ^ 5 * Cq * (2 * N_col + 2 * N_D)) (4 * Cq)
  set C₂_thr : ℝ := 5 * (C_lam_c + 10 ^ 5)
  set C₃_thr : ℝ := 16 * 10 ^ 17
  obtain ⟨A₁, hA₁⟩ := variation_scale_thresholds hν1 hν2 (C₁ := C₁_thr) (C₂ := C₂_thr) (C₃ := C₃_thr)
    (by positivity) (by positivity) (by positivity)
  obtain ⟨C_big, hCbig_eq, hCbig0⟩ : ∃ C : ℝ, C = 20 * (14400 * 10 ^ 5 * C_nat + 120 * (4 * C_lam_c + 2) * N_col) +
      2 * C_δb + 10 ^ 5 ∧ 0 ≤ C :=
    ⟨_, rfl, by positivity⟩
  obtain ⟨A₂, _hA₂_800, hA₂⟩ := pin_scale_thresholds (K_h := K_h) (C_sc := C_sc) (Cq := Cq) (C_big := C_big)
    (by linarith only [hKh_3000]) hCsc0 hCq0.le hCbig0
  set A_need : ℝ := max (max A₁ A₂) 800
  refine ⟨C_pin, hCpin_ge0,
    max (max (max (max β₁ β₂) (max β₃ β₄)) (max (max β₅ β₆) (max β₇ β₈))) (exp A_need),
    fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨⟨hβ₁, hβ₂⟩, hβ₃, hβ₄⟩, ⟨hβ₅, hβ₆⟩, hβ₇, hβ₈⟩, hβe⟩ := hβ
  have hβ0 : 0 < β := lt_of_lt_of_le (exp_pos _) hβe
  obtain ⟨ha, Pr, R, Ps, lamS, lamA, φS, φA, ψA, hPE, hPμ, hPF, hPEc, hPFc, ha800, hPs0, hDir, _HR,
    hlamS_neg, hlamS_le1, hlamS_asymp, hφS_eig, hφS_norm, hφS_star, _hφS_rp, hlamA_μ, hlamA_lt, hra_Ps,
    hlamA_le1, hφA_eig, hφA0, _hφA_lo, hφA_hi, hφA_star, _hψA1, _hψAP, _hψA_n, hφS_modes, hφA_modes,
    hφS_f1, hφS_f2, hφA_f1, hφA_f2, _hxh1, _hxh2, hS_pt, hA_pt, _, _, _, _, _, _, _, _⟩ :=
    hhot β hβ₁
  obtain ⟨hy, hG⟩ := hZ_spec β hβ₇ ν hνI
  obtain ⟨hAsm, hRel⟩ := hrel β hβ₅ ν hνI _ hy hG
  obtain ⟨hFa_pt, hFa_I, hFa_L2⟩ := hFa_fam β hβ₄ ν hνI
  obtain ⟨hhc_bd, _, hhc_pin_mem, hhc_den_ne, hhc_den_eps, _, hhc_Fa_strip, _hhc_se_I, hhc_se⟩ :=
    hhc β hβ₃ ν hνI
  obtain ⟨_, _, ξm, hξm0, hξm_max, hξm_sc⟩ := hscales β hβ₆ ν hνI _ hy hG
  obtain ⟨ξm', hξm'0, hξm'_max, _hH1_an, hH2_an, _, _⟩ := hprof_an β hβ₂ ν hνI _ hy hG
  obtain ⟨-, hla, -, -, -, -, hμpos, -, -⟩ := hcore β hβ₈ ν hνI
  -- Local abbreviations for the matched zero parameters (`let`, not `set`, to avoid `kabstract`/`whnf` blowup!)
  let a : ℝ := (mZero K K' β ν).2.2.2.1
  obtain ⟨T, hT_eq⟩ : ∃ T : ℝ, T = a + 1 := ⟨a + 1, rfl⟩
  let P_b : ℝ := Pstar a
  let f : ℝ → ℝ := asmF K K' β ν (mZero K K' β ν)
  let f' : ℝ → ℝ := asmF' K K' β ν (mZero K K' β ν)
  let w : ℝ → ℝ := asmW K K' β ν (mZero K K' β ν)
  let w' : ℝ → ℝ := asmW' K K' β ν (mZero K K' β ν)
  let Fa := R10.refCol a f' w'
  have ha_need : A_need ≤ a := ((Real.le_log_iff_exp_le hβ0).mpr hβe).trans hla
  have hA1_a : A₁ ≤ a := (le_max_left _ _).trans ((le_max_left _ _).trans ha_need)
  have hA2_a : A₂ ≤ a := (le_max_right _ _).trans ((le_max_left _ _).trans ha_need)
  have ha1 : 1 ≤ T := by rw [hT_eq]; linarith only [ha800]
  have ha_ge1 : 1 ≤ a := by linarith only [ha800]
  have haT : a ≤ T := by rw [hT_eq]; linarith only [ha800]
  have hT0 : 0 < T := by linarith only [ha1]
  have hP_big : 160801 ≤ Ps := P_large hDir.ha hDir.hPa.1
  have hP1 : 1 ≤ Ps := by linarith only [hP_big]
  have hPb8 : 10 ^ 8 ≤ P_b := hAsm.hPb
  have hPb_big : 160801 ≤ P_b := by linarith only [hPb8]
  have hPb0 : 0 < P_b := by linarith only [hPb8]
  have hPb1 : 1 ≤ P_b := by linarith only [hPb8]
  have hμ0 : 0 < Pr.μ := by rw [hPμ]; exact hμpos
  obtain ⟨hP_sc_thr, hP_Cq_thr, hP_Cq96, hP_aZ, hP_Big, _hP_exp50, hP_Kh_exp, hZV_num⟩ :=
    hA₂ a hA2_a Ps hDir.hPa.1 hDir.hPa.2
  rw [← hT_eq] at hP_sc_thr hP_aZ hP_Big hP_Kh_exp
  rw [← hT_eq] at hlamA_μ hφA_hi hφS_modes hφA_modes hφS_f1 hφS_f2 hφA_f1 hφA_f2 hS_pt hA_pt
  have hμ1 : Pr.μ ≤ 1 := by
    have h1 := hDir.hμ.2
    have hL1 : 1 ≤ 1 / ν := by rw [le_div_iff₀ hν0]; linarith only [hν2]
    have hPinv : Ps ^ (-(1 / ν)) ≤ Ps⁻¹ := by
      rw [← rpow_neg_one]; exact rpow_le_rpow_of_exponent_le hP1 (by linarith only [hL1])
    have ha6 : a ^ 6 ≤ T ^ 45 :=
      (pow_le_pow_left₀ ha.le haT 6).trans (pow_le_pow_right₀ ha1 (by norm_num))
    have h105_le : (10 : ℝ) ^ 5 ≤ C_big := by
      rw [hCbig_eq]
      have hnn1 : 0 ≤ 20 * (14400 * 10 ^ 5 * C_nat + 120 * (4 * C_lam_c + 2) * N_col) := by positivity
      linarith only [hnn1, hCδb0]
    have h2 : 10 ^ 5 * a ^ 6 ≤ Ps := by
      calc (10 : ℝ) ^ 5 * a ^ 6 ≤ C_big * T ^ 45 :=
            mul_le_mul h105_le ha6 (pow_nonneg ha.le 6) (by positivity)
        _ ≤ Ps := hP_Big
    calc Pr.μ ≤ 10 ^ 5 * a ^ 6 * Ps ^ (-(1 / ν)) := h1
      _ ≤ 10 ^ 5 * a ^ 6 * Ps⁻¹ := mul_le_mul_of_nonneg_left hPinv (by positivity)
      _ ≤ Ps * Ps⁻¹ := mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr hPs0.le)
      _ = 1 := mul_inv_cancel₀ hPs0.ne'
  -- Step 1: Scale alignment `P_b ↔ P_an ↔ Ps`
  have hEw : ∀ x ≥ 0, Pr.E x = exp (w x) := fun x hx => by
    rw [hPE]; unfold profE; rw [max_eq_left hx]
  have hw_max_eq : w ξm = w ξm' :=
    le_antisymm (hξm'_max ξm hξm0) (hξm_max ξm' hξm'0)
  let P_an : ℝ := √(2 * exp (w ξm) / ν)
  have hcutZ_le_4a : cutZ β ≤ 4 * a := by
    have hlogb : 10 ^ 6 ≤ log β := hAsm.hlog
    have hlog4 : log (log β) ≤ log β / 4 + 2 := by
      have hpos : 0 < log β / 4 := by linarith only [hlogb]
      have h1 := Real.log_le_sub_one_of_pos hpos
      rw [Real.log_div (by linarith only [hlogb]) (by norm_num)] at h1
      have h2 : log 4 ≤ 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
        have hl2 : log 2 ≤ 1 := by
          rw [Real.log_le_iff_le_exp two_pos]; have := Real.exp_one_gt_d9; linarith only [this]
        push_cast; linarith only [hl2]
      linarith only [h1, h2]
    have ha_lo : 3 / 2 * log β ≤ a := by
      have h1 := (abs_le.mp hAsm.haβ).1
      linarith only [h1, hlog4, hlogb]
    unfold cutZ; linarith only [ha_lo]
  have hPb_le_2βa : P_b ≤ 2 * β * a := by
    have h1 := (abs_le.mp hAsm.hPβ).2
    nlinarith only [h1, hβ0, ha800]
  have hβ_le_Pb : β ≤ P_b := by
    have h1 := (abs_le.mp hAsm.hPβ).1
    nlinarith only [h1, hβ0, ha800]
  have hPb_eps : P_b * asmEps K K' β ν ≤ 64 * a ^ 3 := by
    calc P_b * asmEps K K' β ν
        ≤ (2 * β * a) * (2 * cutZ β ^ 2 / β) :=
          mul_le_mul hPb_le_2βa hAsm.hεβ hAsm.hε0.le (by positivity)
      _ = 4 * a * cutZ β ^ 2 := by field_simp [hβ0.ne']; ring
      _ ≤ 4 * a * (4 * a) ^ 2 := by
          have hcz0 : 0 ≤ cutZ β := by unfold cutZ; linarith only [hAsm.hlog]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hcz0 hcutZ_le_4a 2) (by positivity)
      _ = 64 * a ^ 3 := by ring
  have hw_diff_half : |w ξm - log (ν * P_b ^ 2 / 2)| ≤ 1 / 2 := by
    have hcz2 : 2 ≤ cutZ β := by unfold cutZ; linarith only [hAsm.hlog]
    have hcz5 : 32 ≤ cutZ β ^ 5 := by
      calc (32 : ℝ) = 2 ^ 5 := by norm_num
        _ ≤ cutZ β ^ 5 := pow_le_pow_left₀ zero_le_two hcz2 5
    have h1 : 10 ^ 28 * asmEps K K' β ν ≤ 2 * 10 ^ 28 * cutZ β ^ 2 / β := by
      calc 10 ^ 28 * asmEps K K' β ν ≤ 10 ^ 28 * (2 * cutZ β ^ 2 / β) :=
            mul_le_mul_of_nonneg_left hAsm.hεβ (by positivity)
        _ = 2 * 10 ^ 28 * cutZ β ^ 2 / β := by ring
    have h2 : 2 * 10 ^ 28 * cutZ β ^ 2 / β ≤ 1 / 32 := by
      rw [div_le_iff₀ hβ0]
      have h7 : 2 * 10 ^ 28 * cutZ β ^ 2 * 32 ≤ 2 * 10 ^ 28 * cutZ β ^ 7 := by
        calc 2 * 10 ^ 28 * cutZ β ^ 2 * 32
            ≤ 2 * 10 ^ 28 * cutZ β ^ 2 * cutZ β ^ 5 :=
              mul_le_mul_of_nonneg_left hcz5 (by positivity)
          _ = 2 * 10 ^ 28 * cutZ β ^ 7 := by ring
      linarith only [h7, hAsm.hbig]
    exact hξm_sc.trans (h1.trans (h2.trans (by norm_num)))
  have hPan_eq_exp : P_an = P_b * exp ((w ξm - log (ν * P_b ^ 2 / 2)) / 2) := by
    have hpos : 0 < ν * P_b ^ 2 / 2 := by positivity
    have hsq : (P_b * exp ((w ξm - log (ν * P_b ^ 2 / 2)) / 2)) ^ 2 = 2 * exp (w ξm) / ν := by
      rw [mul_pow, ← Real.exp_nat_mul]
      have he : (2 : ℕ) * ((w ξm - log (ν * P_b ^ 2 / 2)) / 2) = w ξm - log (ν * P_b ^ 2 / 2) := by
        push_cast; ring
      rw [he, Real.exp_sub, Real.exp_log hpos]
      field_simp [hν0.ne', hPb0.ne']
    rw [← Real.sqrt_sq (by positivity : 0 ≤ P_b * exp ((w ξm - log (ν * P_b ^ 2 / 2)) / 2)), hsq]
  have hPan_diff_Pb : |P_an - P_b| ≤ C_ab * a ^ 3 := by
    let u := (w ξm - log (ν * P_b ^ 2 / 2)) / 2
    have hu14 : |u| ≤ 1 / 4 := by
      simp only [u]; rw [abs_div, abs_two]; linarith only [hw_diff_half]
    have hexp_u : |exp u - 1| ≤ 2 * |u| := by
      refine abs_le.mpr ⟨?_, ?_⟩
      · have h1 := Real.add_one_le_exp u
        have h2 := neg_abs_le u
        linarith only [h1, h2, abs_nonneg u]
      · have h1m : 1 / 2 ≤ 1 - u := by linarith only [(abs_le.mp hu14).2]
        have h1mp : 0 < 1 - u := by linarith only [h1m]
        have h2 := Real.add_one_le_exp (-u)
        have h3 : exp u ≤ (1 - u)⁻¹ := by
          rw [← inv_inv (exp u), ← exp_neg]
          exact inv_anti₀ h1mp (by linarith only [h2])
        have h4 : (1 - u)⁻¹ - 1 ≤ 2 * |u| := by
          have he : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp [h1mp.ne']; ring
          rw [he, div_le_iff₀ h1mp]
          have := le_abs_self u; nlinarith only [this, h1m, abs_nonneg u]
        linarith only [h3, h4]
    have hfac : P_an - P_b = P_b * (exp u - 1) := by rw [hPan_eq_exp]; ring
    rw [hfac, abs_mul, abs_of_pos hPb0]
    have h2u : 2 * |u| = |w ξm - log (ν * P_b ^ 2 / 2)| := by simp only [u, abs_div, abs_two]; ring
    calc P_b * |exp u - 1| ≤ P_b * (2 * |u|) := mul_le_mul_of_nonneg_left hexp_u hPb0.le
      _ = P_b * |w ξm - log (ν * P_b ^ 2 / 2)| := by rw [h2u]
      _ ≤ P_b * (10 ^ 28 * asmEps K K' β ν) := mul_le_mul_of_nonneg_left hξm_sc hPb0.le
      _ = 10 ^ 28 * (P_b * asmEps K K' β ν) := by ring
      _ ≤ 10 ^ 28 * (64 * a ^ 3) := mul_le_mul_of_nonneg_left hPb_eps (by positivity)
      _ = C_ab * a ^ 3 := by simp only [C_ab]; ring
  have hPan_half : P_b / 2 ≤ P_an ∧ P_an ≤ 2 * P_b := by
    have hu : |exp ((w ξm - log (ν * P_b ^ 2 / 2)) / 2) - 1| ≤ 1 / 2 := by
      let u := (w ξm - log (ν * P_b ^ 2 / 2)) / 2
      have hu14 : |u| ≤ 1 / 4 := by simp only [u, abs_div, abs_two]; linarith only [hw_diff_half]
      refine abs_le.mpr ⟨by linarith only [Real.add_one_le_exp u, (abs_le.mp hu14).1], ?_⟩
      have h1m : 1 / 2 ≤ 1 - u := by linarith only [(abs_le.mp hu14).2]
      have h2 := Real.add_one_le_exp (-u)
      have h3 : exp u ≤ (1 - u)⁻¹ := by
        rw [← inv_inv (exp u), ← exp_neg]; exact inv_anti₀ (by linarith only [h1m]) (by linarith only [h2])
      have h4 : (1 - u)⁻¹ ≤ 3 / 2 := by
        rw [inv_le_comm₀ (by linarith only [h1m]) (by norm_num)]; linarith only [(abs_le.mp hu14).2]
      linarith only [h3, h4]
    have hfac : P_an - P_b = P_b * (exp ((w ξm - log (ν * P_b ^ 2 / 2)) / 2) - 1) := by
      rw [hPan_eq_exp]; ring
    have hbd : |P_an - P_b| ≤ P_b / 2 := by
      rw [hfac, abs_mul, abs_of_pos hPb0]; nlinarith only [hu, hPb0]
    exact ⟨by linarith only [(abs_le.mp hbd).1], by linarith only [(abs_le.mp hbd).2, hPb0]⟩
  have hPan_big : 160801 ≤ P_an := by linarith only [hPan_half.1, hPb8]
  have hPan0 : 0 < P_an := by linarith only [hPan_big]
  have hH2_an_xof : ∀ η, |η| ≤ (K_h + 20) * log P_an →
      |Pr.E (xof P_an innerC0 η) / (ν * P_an ^ 2) - innerQ η| +
        |f (xof P_an innerC0 η) - innerTheta η| ≤ C_an * a ^ 6 / P_an * (1 + |η|) := by
    intro η hη
    have hP_eq : asmP K K' β ν (mZero K K' β ν) ξm' = P_an := by
      unfold asmP; simp only [P_an, w] at *; rw [← hw_max_eq]
    have h1 := hH2_an η (by rwa [hP_eq])
    rw [hP_eq] at h1
    have hxo0 : 0 ≤ xof P_an innerC0 η := by
      have hlog : log P_an ≤ a + 1 := by
        have hPa_hi : P_an ≤ 2 * Ps := by
          have h1 : exp (w ξm) ≤ ν * Ps ^ 2 / 2 := by rw [← hEw ξm hξm0]; exact (hDir.hE ξm hξm0).2
          have h2 : P_an ^ 2 ≤ Ps ^ 2 := by
            simp only [P_an]; rw [Real.sq_sqrt (by positivity), div_le_iff₀ hν0]; linarith only [h1]
          nlinarith only [h2, hPan0, hPs0]
        have hle : P_an ≤ exp (a + 1) := by
          calc P_an ≤ 2 * Ps := hPa_hi
            _ ≤ 2 * exp a := mul_le_mul_of_nonneg_left hDir.hPa.2 two_pos.le
            _ ≤ exp 1 * exp a := mul_le_mul_of_nonneg_right (by have := Real.exp_one_gt_d9; linarith only [this]) (exp_pos _).le
            _ = exp (a + 1) := by rw [← exp_add, add_comm]
        exact (Real.log_le_iff_le_exp hPan0).mpr hle
      have hc0 := innerC0_bounds
      have hc2 : |innerC0| ≤ 2 := abs_le.mpr ⟨by linarith only [hc0.1], by linarith only [hc0.2]⟩
      have hsub : |η - innerC0| ≤ P_an / 2 := by
        have ha1' : |η - innerC0| ≤ (K_h + 20) * (a + 1) + 2 := by
          have := abs_sub η innerC0
          have hm : (K_h + 20) * log P_an ≤ (K_h + 20) * (a + 1) :=
            mul_le_mul_of_nonneg_left hlog (by linarith only [hKh_3000])
          linarith only [this, hη, hc2, hm]
        have h2 : (K_h + 20) * (a + 1) + 2 ≤ P_an / 2 := by
          have ha800' : 800 ≤ a := ha800
          have h3 : (K_h + 20) * (a + 1) + 2 ≤ a * (K_h * (a + 1) + 10) := by
            have hK1 : 2 * (K_h * (a + 1)) ≤ a * (K_h * (a + 1)) :=
              mul_le_mul_of_nonneg_right (by linarith only [ha800']) (by nlinarith only [ha800', hKh_3000])
            have h20 : 20 * (a + 1) + 2 ≤ K_h * (a + 1) := by nlinarith only [ha800', hKh_3000]
            nlinarith only [hK1, h20, ha800']
          have hPa_lo : exp (a / 3) ≤ P_an := by rw [← hP_eq]; exact _hH1_an.1
          have hPa_hi' : P_an ≤ exp a := by rw [← hP_eq]; exact _hH1_an.2.1
          obtain ⟨_, _, _, haZ_an, _, _, _, _⟩ := hA₂ a hA2_a P_an hPa_lo hPa_hi'
          linarith only [h3, haZ_an, hPan0]
        linarith only [ha1', h2]
      unfold xof
      have hdiv : -(1 : ℝ) ≤ (η - innerC0) / P_an := by
        rw [le_div_iff₀ hPan0]; linarith only [(abs_le.mp hsub).1, hPan0]
      linarith only [hdiv]
    rw [hEw _ hxo0]; exact h1
  obtain ⟨hPan_le_Ps, _hPs_le_3Pan, hPs_diff_Pan⟩ := scale_align_Ps_Pan_at hDir hCq0.le hCan0.le
    hξm0 hξm_max hEw (by linarith only [hPan_big]) hP_Cq_thr (fun η hη => by
      have hlog0 : 0 ≤ log P_an := Real.log_nonneg (by linarith only [hPan_big])
      have h1 := hH2_an_xof η (hη.trans (mul_le_mul_of_nonneg_right (by linarith only [hKh_3000]) hlog0))
      rw [hEw _ (by
        have hP_eq : asmP K K' β ν (mZero K K' β ν) ξm' = P_an := by
          unfold asmP; simp only [P_an, w] at *; rw [← hw_max_eq]
        have hPa_lo : exp (a / 3) ≤ P_an := by rw [← hP_eq]; exact _hH1_an.1
        have hPa_hi' : P_an ≤ exp a := by rw [← hP_eq]; exact _hH1_an.2.1
        have hlog_a : log P_an ≤ a := (Real.log_le_iff_le_exp hPan0).mpr hPa_hi'
        obtain ⟨_, _, _, haZ_an, _, _, _, _⟩ := hA₂ a hA2_a P_an hPa_lo hPa_hi'
        have hc0 := innerC0_bounds
        have hc2 : |innerC0| ≤ 2 := abs_le.mpr ⟨by linarith only [hc0.1], by linarith only [hc0.2]⟩
        have hsub : |η - innerC0| ≤ P_an := by
          have := abs_sub η innerC0
          have ha800' : 800 ≤ a := ha800
          have h2 : 100 * log P_an + 2 ≤ a * (K_h * (a + 1) + 10) := by
            have hKa : 101 ≤ K_h * (a + 1) + 10 := by nlinarith only [ha800', hKh_3000]
            nlinarith only [hlog_a, ha800', hKa]
          linarith only [this, hη, hc2, h2, haZ_an, hPan0]
        unfold xof
        have hdiv : -(1 : ℝ) ≤ (η - innerC0) / P_an := by
          rw [le_div_iff₀ hPan0]; linarith only [(abs_le.mp hsub).1, hPan0]
        linarith only [hdiv])] at h1
      exact h1)
  have hPs_diff_Pb : |Ps - P_b| ≤ C_sc * T ^ 6 := by
    have h1 := abs_add_le (Ps - P_an) (P_an - P_b)
    have he : (Ps - P_an) + (P_an - P_b) = Ps - P_b := by ring
    rw [he] at h1
    have ha6 : a ^ 6 ≤ T ^ 6 := pow_le_pow_left₀ ha.le haT 6
    have ha3 : a ^ 3 ≤ T ^ 6 :=
      (pow_le_pow_left₀ ha.le haT 3).trans (pow_le_pow_right₀ ha1 (by norm_num))
    calc |Ps - P_b| ≤ 9 * (Cq + C_an) * a ^ 6 + C_ab * a ^ 3 :=
          h1.trans (add_le_add hPs_diff_Pan hPan_diff_Pb)
      _ ≤ 9 * (Cq + C_an) * T ^ 6 + C_ab * T ^ 6 :=
          add_le_add (mul_le_mul_of_nonneg_left ha6 (by positivity))
            (mul_le_mul_of_nonneg_left ha3 (by positivity))
      _ = C_sc * T ^ 6 := by simp only [C_sc]; ring
  have hPb_le_2Ps : P_b ≤ 2 * Ps := by linarith only [hPan_half.1, hPan_le_Ps]
  have hlogPb_le_T : log P_b ≤ T := by
    have h1 : P_b ≤ exp T := by
      calc P_b ≤ 2 * Ps := hPb_le_2Ps
        _ ≤ 2 * exp a := mul_le_mul_of_nonneg_left hDir.hPa.2 two_pos.le
        _ ≤ exp 1 * exp a := mul_le_mul_of_nonneg_right
            (by have := Real.exp_one_gt_d9; linarith only [this]) (exp_pos _).le
        _ = exp T := by rw [hT_eq, ← exp_add, add_comm]
    exact (Real.log_le_iff_le_exp hPb0).mpr h1
  have hlogPb10 : 10 ≤ log P_b := by
    rw [Real.le_log_iff_exp_le hPb0]
    have he1 : exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith only [this]
    calc exp (10 : ℝ) = exp 1 ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 3 ^ 10 := pow_le_pow_left₀ (exp_pos 1).le he1 10
      _ ≤ P_b := by norm_num; linarith only [hPb8]
  have hPs_Pb_sm : |Ps - P_b| * (K_h * log P_b + 10) ≤ P_b / 4 := by
    have h1 : |Ps - P_b| * (K_h * log P_b + 10) ≤ Ps / 10 := by
      have hK : K_h * log P_b + 10 ≤ K_h * T + 10 := by nlinarith only [hKh_3000, hlogPb_le_T]
      have h10 : 10 * (|Ps - P_b| * (K_h * log P_b + 10)) ≤ Ps := by
        calc 10 * (|Ps - P_b| * (K_h * log P_b + 10))
            ≤ 10 * (C_sc * T ^ 6 * (K_h * T + 10)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hPs_diff_Pb hK (by nlinarith only [hKh_3000, hlogPb10]) (by positivity))
                (by norm_num)
          _ = C_sc * T ^ 6 * (10 * (K_h * T + 10)) := by ring
          _ ≤ Ps := hP_sc_thr
      linarith only [h10]
    have hPs_Pb_half : |Ps - P_b| ≤ Ps / 2 := by
      have hK1 : 1 ≤ K_h * log P_b + 10 := by nlinarith only [hKh_3000, hlogPb10]
      nlinarith only [h1, hK1, abs_nonneg (Ps - P_b), hPs0]
    have hPs_le_2Pb : Ps ≤ 2 * P_b := by linarith only [(abs_le.mp hPs_Pb_half).2]
    linarith only [h1, hPs_le_2Pb, hPb0]
  have hPs_le_2Pb : Ps ≤ 2 * P_b := by
    have h1 : 1 ≤ K_h * log P_b + 10 := by nlinarith only [hKh_3000, hlogPb10]
    have h2 : |Ps - P_b| ≤ P_b / 4 := by nlinarith only [hPs_Pb_sm, h1, abs_nonneg (Ps - P_b)]
    linarith only [(abs_le.mp h2).2, hPb0]
  have hPan_Pb_sm : |P_an - P_b| * (K_h * log P_b + 10) ≤ P_b / 2 := by
    have hCab_le : C_ab ≤ C_sc := by simp only [C_sc]; linarith only [hCq0, hCan0]
    have ha3 : a ^ 3 ≤ T ^ 6 :=
      (pow_le_pow_left₀ ha.le haT 3).trans (pow_le_pow_right₀ ha1 (by norm_num))
    have hK : K_h * log P_b + 10 ≤ K_h * T + 10 := by nlinarith only [hKh_3000, hlogPb_le_T]
    have h10 : 10 * (|P_an - P_b| * (K_h * log P_b + 10)) ≤ Ps := by
      calc 10 * (|P_an - P_b| * (K_h * log P_b + 10))
          ≤ 10 * (C_sc * T ^ 6 * (K_h * T + 10)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (hPan_diff_Pb.trans (mul_le_mul hCab_le ha3 (pow_nonneg ha.le 3) hCsc0))
              hK (by nlinarith only [hKh_3000, hlogPb10]) (by positivity)) (by norm_num)
        _ = C_sc * T ^ 6 * (10 * (K_h * T + 10)) := by ring
        _ ≤ Ps := hP_sc_thr
    linarith only [h10, hPs_le_2Pb, hPb0]
  -- Strip half-width `Z := K_h * log P_b + 5` and its bounds
  let Z : ℝ := K_h * log P_b + 5
  have hZ1000 : 1000 ≤ Z := by simp only [Z]; nlinarith only [hKh_3000, hlogPb10]
  have hZ100 : 100 ≤ Z := by linarith only [hZ1000]
  have hZ0 : 0 ≤ Z := by linarith only [hZ100]
  have hZ_le_CZ : Z + 6 ≤ C_Z * T := by
    simp only [Z, C_Z]; nlinarith only [hKh_3000, hlogPb_le_T, ha1]
  have hZM : M * log P_b ≤ Z := by
    simp only [Z]; nlinarith only [hKh_M20, hlogPb10]
  have hZa_P : a * (Z + 2) ≤ P_b := by
    have h1 : Z + 2 ≤ K_h * T + 10 := by simp only [Z]; nlinarith only [hKh_3000, hlogPb_le_T]
    have h2 : a * (Z + 2) ≤ Ps / 4 := (mul_le_mul_of_nonneg_left h1 ha.le).trans hP_aZ
    linarith only [h2, hPs_le_2Pb, hPb0]
  have hZP : Z + 3 ≤ P_b / 2 := by
    have ha800' : 800 ≤ a := ha800
    nlinarith only [hZa_P, ha800', hZ0]
  have hZV : (Cplus + 2 * (6 + |innerC0|) * exp (-innerC0)) * exp (-(Z / √2)) ≤ 1 / 4 := by
    have hexp : exp (-(Z / √2)) ≤ exp (-(1000 / √2)) :=
      exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right hZ1000 (Real.sqrt_pos.mpr two_pos).le))
    have hnn : 0 ≤ Cplus + 2 * (6 + |innerC0|) * exp (-innerC0) := by
      have := Cplus_pos; positivity
    exact (mul_le_mul_of_nonneg_left hexp hnn).trans hZV_num
  -- Step 2: Shifted profile bound `(H2)` at `P_b` on `|η| ≤ Z + 1`
  let δ_b : ℝ := C_δb * T ^ 7 / P_b
  have hδb0 : 0 ≤ δ_b := by positivity
  have hδb1 : δ_b ≤ 1 := by
    simp only [δ_b]; rw [div_le_one hPb0]
    have h1 : 2 * C_δb ≤ C_big := by
      rw [hCbig_eq]
      have hnn : 0 ≤ 20 * (14400 * 10 ^ 5 * C_nat + 120 * (4 * C_lam_c + 2) * N_col) := by positivity
      linarith only [hnn]
    have hT7 : T ^ 7 ≤ T ^ 45 := pow_le_pow_right₀ ha1 (by norm_num)
    have h2 : 2 * C_δb * T ^ 7 ≤ Ps := (mul_le_mul h1 hT7 (by positivity) (by positivity)).trans hP_Big
    linarith only [h2, hPs_le_2Pb]
  have hprof_b_full : ∀ η, |η| ≤ Z + 1 →
      |exp (w (xof P_b innerC0 η)) / (ν * P_b ^ 2) - innerQ η| +
        |f (xof P_b innerC0 η) - innerTheta η| ≤ δ_b := by
    intro η hη
    have hE0_an : ∀ x ≥ 0, 0 ≤ Pr.E x ∧ Pr.E x ≤ ν * P_an ^ 2 / 2 := fun x hx => by
      refine ⟨(hDir.hE x hx).1, ?_⟩
      rw [hEw x hx]
      have hsq : ν * P_an ^ 2 / 2 = exp (w ξm) := by
        simp only [P_an]; rw [Real.sq_sqrt (by positivity)]; field_simp [hν0.ne']
      rw [hsq]; exact exp_le_exp.mpr (hξm_max x hx)
    have h1 := profile_shift_to_Pb_at ha_ge1 hν0 hPan_big hPb_big hZ0 (by linarith only [hKh_3000])
      hCan0.le (by positivity) (by simp only [Z]; linarith only) hPan_diff_Pb hPan_Pb_sm hE0_an hZP
      hH2_an_xof η hη
    have hx0 : 0 ≤ xof P_b innerC0 η := by
      have hc0 := innerC0_bounds
      have hc2 : |innerC0| ≤ 2 := abs_le.mpr ⟨by linarith only [hc0.1], by linarith only [hc0.2]⟩
      have := abs_sub η innerC0
      have hsub : |η - innerC0| ≤ P_b / 2 := by linarith only [this, hη, hc2, hZP]
      unfold xof; rw [show (0 : ℝ) ≤ 1 + (η - innerC0) / P_b ↔ -(1 : ℝ) ≤ (η - innerC0) / P_b by constructor <;> intro h <;> linarith only [h], le_div_iff₀ hPb0]
      linarith only [(abs_le.mp hsub).1, hPb0]
    rw [hEw _ hx0] at h1
    refine h1.trans (div_le_div_of_nonneg_right ?_ hPb0.le)
    have ha6 : a ^ 6 ≤ T ^ 6 := pow_le_pow_left₀ ha.le haT 6
    have ha3 : a ^ 3 ≤ T ^ 6 :=
      (pow_le_pow_left₀ ha.le haT 3).trans (pow_le_pow_right₀ ha1 (by norm_num))
    have hZ4 : Z + 4 ≤ C_Z * T := by linarith only [hZ_le_CZ]
    have ht1 : 2 * C_an * a ^ 6 * (Z + 4) ≤ 2 * C_an * C_Z * T ^ 7 := by
      calc 2 * C_an * a ^ 6 * (Z + 4) ≤ (2 * C_an * T ^ 6) * (C_Z * T) :=
            mul_le_mul (mul_le_mul_of_nonneg_left ha6 (by positivity)) hZ4 (by linarith only [hZ0]) (by positivity)
        _ = 2 * C_an * C_Z * T ^ 7 := by ring
    have ht2 : 2 * C_ab * a ^ 3 * (Z + 6) ≤ 2 * C_ab * C_Z * T ^ 7 := by
      calc 2 * C_ab * a ^ 3 * (Z + 6) ≤ (2 * C_ab * T ^ 6) * (C_Z * T) :=
            mul_le_mul (mul_le_mul_of_nonneg_left ha3 (by positivity)) hZ_le_CZ (by linarith only [hZ0]) (by positivity)
        _ = 2 * C_ab * C_Z * T ^ 7 := by ring
    exact (add_le_add ht1 ht2).trans_eq (by rw [hCδb_eq]; ring)
  -- Step 3: Reference column `Fa`: domain, rep, `pinX Fa = 1`, `L^2`/`SE`/strip/hot bounds
  have hEf_hc : ∀ x ≥ 0, exp (w x) * f x ≤ C_hc * P_b ^ 2 := fun x hx => by
    have h1 : |exp (w x)| + |exp (w x) * f x| + mMu K ν a (mZero K K' β ν).2.2.1 ≤ C_hc * P_b ^ 2 :=
      hhc_bd x x hx hx
    have h2 : |exp (w x) * f x| = exp (w x) * f x :=
      abs_of_nonneg (mul_nonneg (exp_pos _).le (hAsm.fpos x hx).le)
    rw [h2, ← hPμ] at h1
    linarith only [h1, abs_nonneg (exp (w x)), hμ0]
  have hf0_poly : ∀ x ≥ 0, 0 ≤ f x ∧ f x ≤ P_b * (1 + x) := fun x hx => by
    refine ⟨(hAsm.fpos x hx).le, ?_⟩
    rcases le_or_gt x (aEll β (mZero K K' β ν)) with hx1 | hx1
    · obtain ⟨hf_eq, _, hc1, hc2, _⟩ := hAsm.cold x ⟨hx, hx1⟩
      have h1 : f x ≤ 2 * β := by
        change asmF K K' β ν (mZero K K' β ν) x ≤ 2 * β
        rw [hf_eq]
        have hνc : ν * (cPiece K K' β ν (mZero K K' β ν)).1 x ≤ 2 := by nlinarith only [hc1, hc2, hν2]
        nlinarith only [hνc, hβ0]
      have h2β : 2 * β ≤ P_b := by
        have h' := (abs_le.mp hAsm.hPβ).1
        have ha800' : 800 ≤ a := ha800
        change -(4 * β) ≤ P_b - β * a at h'
        nlinarith only [h', hβ0, ha800']
      nlinarith only [h1, h2β, hPb0, hx]
    · rcases le_or_gt x (aR β (mZero K K' β ν)) with hx2 | hx2
      · have h1 := hAsm.mid_f_le hx1 hx2
        have hPZ : 4 * cutZ β + 4 ≤ P_b := hAsm.hPZ
        have hcz0 : 0 ≤ cutZ β := by unfold cutZ; linarith only [hAsm.hlog]
        have h2 : cutZ β + 2 ≤ P_b := by linarith only [hPZ, hcz0]
        change asmF K K' β ν (mZero K K' β ν) x ≤ _
        nlinarith only [h1, h2, hPb0, hx]
      · rcases le_or_gt x 2 with hx3 | hx3
        · have h1 := hAsm.hotf12 x ⟨hx2, hx3⟩
          have he1 : exp (-(P_b * (x - aR β (mZero K K' β ν)) / 20)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith only [hPb0, hx2])
          have hA1 : hotA β (mZero K K' β ν).1 (mZero K K' β ν).2.1 ≤ 1 := by
            have hβ2 : 2 ≤ β := by
              have := Real.add_one_le_exp (10 ^ 6 : ℝ)
              have hle : exp (10 ^ 6 : ℝ) ≤ β := (Real.le_log_iff_exp_le hβ0).mp hAsm.hlog
              linarith only [this, hle]
            have h3 : (6 : ℝ) / β ^ 3 ≤ 1 := by
              rw [div_le_one (pow_pos hβ0 3)]
              calc (6 : ℝ) ≤ 2 ^ 3 := by norm_num
                _ ≤ β ^ 3 := pow_le_pow_left₀ zero_le_two hβ2 3
            exact hAsm.hA.2.trans h3
          have h2 : f x ≤ 1 := h1.trans ((mul_le_of_le_one_right hAsm.hA.1.le he1).trans hA1)
          nlinarith only [h2, hPb1, hx]
        · have h1 := hAsm.hotf2 x hx3.le
          have he1 : exp (-(P_b / 25)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hPb0])
          have hA1 : hotA β (mZero K K' β ν).1 (mZero K K' β ν).2.1 ≤ 1 := by
            have hβ2 : 2 ≤ β := by
              have := Real.add_one_le_exp (10 ^ 6 : ℝ)
              have hle : exp (10 ^ 6 : ℝ) ≤ β := (Real.le_log_iff_exp_le hβ0).mp hAsm.hlog
              linarith only [this, hle]
            have h3 : (6 : ℝ) / β ^ 3 ≤ 1 := by
              rw [div_le_one (pow_pos hβ0 3)]
              calc (6 : ℝ) ≤ 2 ^ 3 := by norm_num
                _ ≤ β ^ 3 := pow_le_pow_left₀ zero_le_two hβ2 3
            exact hAsm.hA.2.trans h3
          have hxp : (x / 2) ^ (mMu K ν a (mZero K K' β ν).2.2.1 / a) ≤ x / 2 := by
            have hex : mMu K ν a (mZero K K' β ν).2.2.1 / a ≤ 1 := by
              rw [div_le_one ha]; linarith only [hAsm.hμ.2, hAsm.hμ.1]
            simpa only [rpow_one] using rpow_le_rpow_of_exponent_le (by linarith only [hx3] : 1 ≤ x / 2) hex
          have h2 : f x ≤ x / 2 := by
            calc f x ≤ hotA β (mZero K K' β ν).1 (mZero K K' β ν).2.1 * exp (-(P_b / 25)) *
                  (x / 2) ^ (mMu K ν a (mZero K K' β ν).2.2.1 / a) := h1
              _ ≤ 1 * 1 * (x / 2) := mul_le_mul (mul_le_mul hA1 he1 (exp_pos _).le zero_le_one) hxp
                  (rpow_nonneg (by linarith only [hx3]) _) (by norm_num)
              _ = x / 2 := by ring
          nlinarith only [h2, hPb1, hx]
  obtain ⟨hFa_dom, hFa_rep, hFa_pin_of⟩ := refCol_nice_and_pin_at ha hν0 hPb0 hChc0
    hAsm.ode (fun x hx => (hFa_pt x hx).1) (fun x hx => (hFa_pt x hx).2) hEf_hc hf0_poly
    hμpos.le (by rw [← hPμ]; nlinarith only [hμ1, hPb1])
  have hpin_Fa : R10.pinX ha ω P_b w' Fa = 1 := hFa_pin_of hhc_den_ne
  -- Strip derivative approximation `hFa_approx` with `δ_Fa := C_δFa * T^8 / P_b`
  let δ_Fa : ℝ := C_δFa * T ^ 8 / P_b
  have hδFa0 : 0 ≤ δ_Fa := by positivity
  have hFa_approx : ∀ η ∈ Icc (-Z) Z,
      |(-(xof P_b innerC0 η * f' (xof P_b innerC0 η))) / P_b - (-fundY1 η)| ≤ δ_Fa ∧
      |(-(xof P_b innerC0 η * w' (xof P_b innerC0 η)) - 2) / P_b - fundY1 η| ≤ δ_Fa := by
    have hslope_bd : ∀ η, |η| ≤ Z + 1 →
        |f' (xof P_b innerC0 η)| ≤ 200 * P_b ∧ |w' (xof P_b innerC0 η)| ≤ 200 * P_b := by
      intro η hη
      have hc0 := innerC0_bounds
      have hc2 : |innerC0| ≤ 2 := abs_le.mpr ⟨by linarith only [hc0.1], by linarith only [hc0.2]⟩
      have hx_ab : |xof P_b innerC0 η - 1| ≤ 1 / 2 := by
        have he : xof P_b innerC0 η - 1 = (η - innerC0) / P_b := by unfold xof; ring
        rw [he, abs_div, abs_of_pos hPb0, div_le_iff₀ hPb0]
        have := abs_sub η innerC0; linarith only [this, hη, hc2, hZP]
      have hx_lo : 1 / 2 ≤ xof P_b innerC0 η := by linarith only [(abs_le.mp hx_ab).1]
      have hx_hi : xof P_b innerC0 η ≤ 2 := by linarith only [(abs_le.mp hx_ab).2]
      obtain ⟨hxf1, hxw1⟩ := hFa_pt (xof P_b innerC0 η) (by linarith only [hx_lo])
      constructor
      · have h1 : (1 / 2) * |f' (xof P_b innerC0 η)| ≤ |xof P_b innerC0 η * f' (xof P_b innerC0 η)| := by
          rw [abs_mul, abs_of_pos (by linarith only [hx_lo] : 0 < xof P_b innerC0 η)]
          exact mul_le_mul_of_nonneg_right hx_lo (abs_nonneg _)
        nlinarith only [h1, hxf1, hx_hi, hPb0]
      · have h1 : (1 / 2) * |w' (xof P_b innerC0 η)| ≤ |xof P_b innerC0 η * w' (xof P_b innerC0 η)| := by
          rw [abs_mul, abs_of_pos (by linarith only [hx_lo] : 0 < xof P_b innerC0 η)]
          exact mul_le_mul_of_nonneg_right hx_lo (abs_nonneg _)
        have h2 := abs_sub (xof P_b innerC0 η * w' (xof P_b innerC0 η) + 2) 2
        simp only [add_sub_cancel_right, abs_two] at h2
        nlinarith only [h1, h2, hxw1, hx_hi, hPb1]
    let δ0 : ℝ := 512 * (3 * 10 ^ 9 + 13) * T ^ 2 / P_b
    have hsum0 : |w' (xof P_b innerC0 0) / P_b + f' (xof P_b innerC0 0) / P_b| ≤ δ0 := by
      have hx0_lo : aEll β (mZero K K' β ν) < xof P_b innerC0 0 := by
        have h1 : innerC0 + P_b * (xof P_b innerC0 0 - 1) = 0 := by unfold xof; field_simp [hPb0.ne']; ring
        have h2 : innerC0 + P_b * (aEll β (mZero K K' β ν) - 1) < innerC0 + P_b * (xof P_b innerC0 0 - 1) := by
          rw [h1, hAsm.hηℓ]; unfold cutZ; linarith only [hAsm.hlog]
        nlinarith only [h2, hPb0]
      have hx0_hi : xof P_b innerC0 0 ≤ aR β (mZero K K' β ν) := by
        have h1 : innerC0 + P_b * (xof P_b innerC0 0 - 1) = 0 := by unfold xof; field_simp [hPb0.ne']; ring
        have h2 : innerC0 + P_b * (xof P_b innerC0 0 - 1) ≤ innerC0 + P_b * (aR β (mZero K K' β ν) - 1) := by
          rw [h1, hAsm.hηR]; unfold cutZ; linarith only [hAsm.hlog]
        nlinarith only [h2, hPb0]
      have hmD := hRel.midD' (xof P_b innerC0 0) hx0_lo hx0_hi
      have hcz0 : 0 < cutZ β := by unfold cutZ; linarith only [hAsm.hlog]
      rw [← add_div, abs_div, abs_of_pos hPb0, div_le_iff₀ hPb0]
      calc |w' (xof P_b innerC0 0) + f' (xof P_b innerC0 0)|
          ≤ P_b * ((3 * 10 ^ 9 + 13) * zEps a P_b (cutZ β) / cutZ β) := hmD
        _ ≤ P_b * ((3 * 10 ^ 9 + 13) * (32 * (2 * cutZ β ^ 2 / β)) / cutZ β) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
              (hAsm.hzEps.trans (mul_le_mul_of_nonneg_left hAsm.hεβ (by norm_num))) (by positivity)) hcz0.le) hPb0.le
        _ = (3 * 10 ^ 9 + 13) * 64 * (P_b / β) * cutZ β := by field_simp [hcz0.ne', hβ0.ne']; ring
        _ ≤ (3 * 10 ^ 9 + 13) * 64 * (2 * a) * (4 * a) := by
            have hPβ2 : P_b / β ≤ 2 * a := (div_le_iff₀ hβ0).mpr (by linarith only [hPb_le_2βa])
            exact mul_le_mul (mul_le_mul_of_nonneg_left hPβ2 (by positivity)) hcutZ_le_4a hcz0.le (by positivity)
        _ = 512 * (3 * 10 ^ 9 + 13) * a ^ 2 := by ring
        _ ≤ 512 * (3 * 10 ^ 9 + 13) * T ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le haT 2) (by positivity)
        _ = δ0 * P_b := by simp only [δ0]; field_simp [hPb0.ne']
    have hraw := refCol_strip_approx_at ha hν1 hPb1 hZ0 hδb0 (by positivity) hZP
      hAsm.ode hμpos.le (by rw [← hPμ]; exact hμ1) hprof_b_full hslope_bd hsum0
    intro η hη
    obtain ⟨hr1, hr2⟩ := hraw η hη
    have h1P2 : (1 : ℝ) / P_b ^ 2 ≤ 1 / P_b :=
      div_le_div_of_nonneg_left zero_le_one hPb0 (by nlinarith only [hPb1])
    have hZ2d : Z + 2 + δ_b ≤ C_Z * T := by linarith only [hZ_le_CZ, hδb1]
    have hM2_le : 800 * a / P_b + (3 / 2 + Z + 2 + δ_b) * δ_b + 2 * (Z + 2 + δ_b) / P_b ^ 2 ≤
        (800 + (3 / 2 + C_Z) * C_δb + 2 * C_Z) * T ^ 8 / P_b := by
      have t1 : 800 * a / P_b ≤ 800 * T ^ 8 / P_b :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (haT.trans (le_self_pow₀ ha1 (by norm_num))) (by norm_num)) hPb0.le
      have t2 : (3 / 2 + Z + 2 + δ_b) * δ_b ≤ (3 / 2 + C_Z) * C_δb * T ^ 8 / P_b := by
        have hcoef : 3 / 2 + Z + 2 + δ_b ≤ (3 / 2 + C_Z) * T := by
          have : 3 / 2 + Z + 2 + δ_b ≤ 3 / 2 * T + C_Z * T := by nlinarith only [hZ2d, ha1]
          linarith only [this]
        calc (3 / 2 + Z + 2 + δ_b) * (C_δb * T ^ 7 / P_b)
            ≤ ((3 / 2 + C_Z) * T) * (C_δb * T ^ 7 / P_b) :=
              mul_le_mul_of_nonneg_right hcoef hδb0
          _ = (3 / 2 + C_Z) * C_δb * T ^ 8 / P_b := by ring
      have t3 : 2 * (Z + 2 + δ_b) / P_b ^ 2 ≤ 2 * C_Z * T ^ 8 / P_b := by
        have hT1 : T ≤ T ^ 8 := le_self_pow₀ ha1 (by norm_num)
        calc 2 * (Z + 2 + δ_b) / P_b ^ 2 = (2 * (Z + 2 + δ_b)) * (1 / P_b ^ 2) := by ring
          _ ≤ (2 * C_Z * T) * (1 / P_b) := mul_le_mul (by linarith only [hZ2d]) h1P2 (by positivity) (by positivity)
          _ ≤ (2 * C_Z * T ^ 8) * (1 / P_b) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT1 (by positivity)) (by positivity)
          _ = 2 * C_Z * T ^ 8 / P_b := by ring
      exact (add_le_add (add_le_add t1 t2) t3).trans_eq (by ring)
    have hMsum_le : Z * (1200 * a / P_b + 2 * a / P_b ^ 2 + 2 * (Z + 2 + δ_b) / P_b ^ 2) ≤
        C_Z * (1200 + 2 + 2 * C_Z) * T ^ 8 / P_b := by
      have hs : 1200 * a / P_b + 2 * a / P_b ^ 2 + 2 * (Z + 2 + δ_b) / P_b ^ 2 ≤
          (1200 + 2 + 2 * C_Z) * T / P_b := by
        have s1 : 1200 * a / P_b ≤ 1200 * T / P_b :=
          div_le_div_of_nonneg_right (by linarith only [haT]) hPb0.le
        have s2 : 2 * a / P_b ^ 2 ≤ 2 * T / P_b := by
          calc 2 * a / P_b ^ 2 = (2 * a) * (1 / P_b ^ 2) := by ring
            _ ≤ (2 * T) * (1 / P_b) := mul_le_mul (by linarith only [haT]) h1P2 (by positivity) (by positivity)
            _ = 2 * T / P_b := by ring
        have s3 : 2 * (Z + 2 + δ_b) / P_b ^ 2 ≤ 2 * C_Z * T / P_b := by
          calc 2 * (Z + 2 + δ_b) / P_b ^ 2 = (2 * (Z + 2 + δ_b)) * (1 / P_b ^ 2) := by ring
            _ ≤ (2 * (C_Z * T)) * (1 / P_b) := mul_le_mul (by linarith only [hZ2d]) h1P2 (by positivity) (by positivity)
            _ = 2 * C_Z * T / P_b := by ring
        exact (add_le_add (add_le_add s1 s2) s3).trans_eq (by ring)
      have hT2 : T ^ 2 ≤ T ^ 8 := pow_le_pow_right₀ ha1 (by norm_num)
      calc Z * (1200 * a / P_b + 2 * a / P_b ^ 2 + 2 * (Z + 2 + δ_b) / P_b ^ 2)
          ≤ (C_Z * T) * ((1200 + 2 + 2 * C_Z) * T / P_b) :=
            mul_le_mul (by linarith only [hZ_le_CZ]) hs (by positivity) (by positivity)
        _ = C_Z * (1200 + 2 + 2 * C_Z) * T ^ 2 / P_b := by ring
        _ ≤ C_Z * (1200 + 2 + 2 * C_Z) * T ^ 8 / P_b :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hT2 (by positivity)) hPb0.le
    have htot : (2 * δ_b + (800 * a / P_b + (3 / 2 + Z + 2 + δ_b) * δ_b + 2 * (Z + 2 + δ_b) / P_b ^ 2)) +
        (δ0 + Z * (1200 * a / P_b + 2 * a / P_b ^ 2 + 2 * (Z + 2 + δ_b) / P_b ^ 2)) +
        200 * (Z + 2) / P_b + 2 / P_b ≤ δ_Fa := by
      have p1 : 2 * δ_b ≤ 2 * C_δb * T ^ 8 / P_b := by
        have hT78 : T ^ 7 ≤ T ^ 8 := pow_le_pow_right₀ ha1 (by norm_num)
        simp only [δ_b]; rw [show 2 * (C_δb * T ^ 7 / P_b) = 2 * C_δb * T ^ 7 / P_b by ring]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hT78 (by positivity)) hPb0.le
      have p2 : δ0 ≤ 512 * (3 * 10 ^ 9 + 13) * T ^ 8 / P_b := by
        simp only [δ0]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ ha1 (by norm_num)) (by positivity)) hPb0.le
      have p3 : 200 * (Z + 2) / P_b ≤ 200 * C_Z * T ^ 8 / P_b := by
        refine div_le_div_of_nonneg_right ?_ hPb0.le
        calc 200 * (Z + 2) ≤ 200 * (C_Z * T) := by linarith only [hZ_le_CZ]
          _ = 200 * C_Z * T := by ring
          _ ≤ 200 * C_Z * T ^ 8 := mul_le_mul_of_nonneg_left (le_self_pow₀ ha1 (by norm_num)) (by positivity)
      have p4 : 2 / P_b ≤ 2 * T ^ 8 / P_b :=
        div_le_div_of_nonneg_right (by have := one_le_pow₀ ha1 (n := 8); linarith only [this]) hPb0.le
      have hsum := add_le_add (add_le_add (add_le_add (add_le_add p1 hM2_le) (add_le_add p2 hMsum_le)) p3) p4
      exact hsum.trans_eq (by simp only [δ_Fa]; rw [hCδFa_eq]; ring)
    exact ⟨hr1.trans (by
      have hnn : 0 ≤ δ0 + Z * (1200 * a / P_b + 2 * a / P_b ^ 2 + 2 * (Z + 2 + δ_b) / P_b ^ 2) := by positivity
      have hnn2 : 0 ≤ 2 / P_b := by positivity
      linarith only [htot, hnn, hnn2]), hr2.trans htot⟩
  -- `‖Fa.1‖ ≤ C_Fa * P_b`, `hFa_strip`, `hFa_se`, `hFa_hot`
  have hFa_X : ‖Fa.1‖ ≤ C_Fa * P_b := by
    have hae_g : (fun x => ‖(Fa.1 : ℝ → ℂ) x‖ ^ 2) =ᵐ[ouMeasure a] fun x => (x * f' x) ^ 2 := by
      filter_upwards [(ouRep_spec ha hFa_dom.1).2.1,
        (withDensity_absolutelyContinuous _ _) (ae_restrict_mem measurableSet_Ioi)] with x hx h0
      rw [hx, (hFa_rep x (mem_Ioi.mp h0).le).1, Complex.norm_real, Real.norm_eq_abs, abs_neg, sq_abs]
    have hnorm_eq : ‖Fa.1‖ ^ 2 = ∫ x in Ioi (0 : ℝ), (x * f' x) ^ 2 * gw a x := by
      rw [norm_sq_eq_integral, integral_congr_ae hae_g, integral_ouMeasure a]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      rw [ouW_eq_gw', smul_eq_mul, mul_comm]
    have hI_1 : IntegrableOn (fun x => (x * f' x) ^ 2 * gw a x) (Ioi 0) := by
      have hm := Lp.memLp Fa.1
      have hsq := ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm).congr hae_g
      unfold ouMeasure at hsq
      rw [integrable_withDensity_iff (measurable_ouDensity a)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hsq
      refine IntegrableOn.congr_fun hsq (fun x _ => ?_) measurableSet_Ioi
      rw [ENNReal.toReal_ofReal (ouW_pos a x).le, ouW_eq_gw', mul_comm]
    have hmono : ∫ x in Ioi (0 : ℝ), (x * f' x) ^ 2 * gw a x ≤
        ∫ x in Ioi (0 : ℝ), ((x * f' x) ^ 2 + (x * w' x + 2) ^ 2) * gw a x :=
      setIntegral_mono_on hI_1 hFa_I measurableSet_Ioi fun x _ =>
        mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg (x * w' x + 2)]) (gw_pos a x).le
    calc ‖Fa.1‖ = √(‖Fa.1‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ √(∫ x in Ioi (0 : ℝ), ((x * f' x) ^ 2 + (x * w' x + 2) ^ 2) * gw a x) := by
          rw [hnorm_eq]; exact Real.sqrt_le_sqrt hmono
      _ ≤ C_Fa_X * P_b := hFa_L2
      _ ≤ C_Fa * P_b := mul_le_mul_of_nonneg_right (le_max_left _ _) hPb0.le
  have hFa_strip : ∀ x ∈ R10.obsStrip P_b M,
      ‖ouRep ha Fa.1 x‖ ≤ C_Fa * P_b ∧ ‖ouRep ha Fa.2 x‖ ≤ C_Fa * P_b := fun x hx => by
    obtain ⟨h1, h2⟩ := hhc_Fa_strip x hx.1 hx.2
    rw [(hFa_rep x hx.1).1, (hFa_rep x hx.1).2, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    exact ⟨h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hPb0.le),
      h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hPb0.le)⟩
  have hFa_se : a ^ (-(1 / 4 : ℝ)) *
      ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Fa.1‖ ≤ C_hc * P_b := by
    have hae_se : (fun x => ‖((Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Fa.1 : ℝ → ℂ) x‖ ^ 2)
        =ᵐ[ouMeasure a] fun x => (√(exp (w x)) * -(x * f' x)) ^ 2 := by
      filter_upwards [(Pr.SE).op_ae Fa.1, (ouRep_spec ha hFa_dom.1).2.1,
        (withDensity_absolutelyContinuous _ _) (ae_restrict_mem measurableSet_Ioi)] with x h1 h2 h0
      have hx0 : 0 ≤ x := (mem_Ioi.mp h0).le
      rw [h1, h2, (hFa_rep x hx0).1, norm_mul, mul_pow]
      change ‖((√(Pr.E x) : ℝ) : ℂ)‖ ^ 2 * ‖((-(x * f' x) : ℝ) : ℂ)‖ ^ 2 = _
      rw [hEw x hx0, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs, mul_pow]
    have hnorm_eq : ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Fa.1‖ ^ 2 =
        ∫ x in Ioi (0 : ℝ), (√(exp (w x)) * -(x * f' x)) ^ 2 * gw a x := by
      rw [norm_sq_eq_integral, integral_congr_ae hae_se, integral_ouMeasure a]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      rw [ouW_eq_gw', smul_eq_mul, mul_comm]
    rw [← Real.sqrt_sq (norm_nonneg _), hnorm_eq]
    exact hhc_se
  have haR_lt_xp : aR β (mZero K K' β ν) < xof P_b innerC0 Z := by
    have h1 : innerC0 + P_b * (xof P_b innerC0 Z - 1) = Z := by unfold xof; field_simp [hPb0.ne']; ring
    have hcz : cutZ β < Z := by
      have hlb : log β ≤ log P_b := Real.log_le_log hβ0 hβ_le_Pb
      unfold cutZ; simp only [Z]; nlinarith only [hlb, hKh_3000, hlogPb10]
    have h2 : innerC0 + P_b * (aR β (mZero K K' β ν) - 1) < innerC0 + P_b * (xof P_b innerC0 Z - 1) := by
      rw [hAsm.hηR, h1]; exact hcz
    nlinarith only [h2, hPb0]
  have hFa_hot : ∀ x ≥ xof P_b innerC0 Z, Pr.E x * (x * f' x) ^ 2 ≤ 1 := by
    intro x hx
    have hxR : aR β (mZero K K' β ν) < x := lt_of_lt_of_le haR_lt_xp hx
    have hx1 : 1 ≤ x := hAsm.hR1.trans hxR.le
    have hx0 : 0 ≤ x := by linarith only [hx1]
    have hxf := (hAsm.hot_deriv hRel hxR).1
    have hE_hi : exp (w x) ≤ 6 * P_b ^ 2 / x ^ 2 := (hAsm.hotE x hxR.le).2
    have hA1 : hotA β (mZero K K' β ν).1 (mZero K K' β ν).2.1 ≤ 1 := by
      have hβ2 : 2 ≤ β := by
        have := Real.add_one_le_exp (10 ^ 6 : ℝ)
        have hle : exp (10 ^ 6 : ℝ) ≤ β := (Real.le_log_iff_exp_le hβ0).mp hAsm.hlog
        linarith only [this, hle]
      have h3 : (6 : ℝ) / β ^ 3 ≤ 1 := by
        rw [div_le_one (pow_pos hβ0 3)]
        calc (6 : ℝ) ≤ 2 ^ 3 := by norm_num
          _ ≤ β ^ 3 := pow_le_pow_left₀ zero_le_two hβ2 3
      exact hAsm.hA.2.trans h3
    rw [hEw x hx0]
    rcases le_or_gt x 2 with hx2 | hx2
    · have h1 := hAsm.hotf12 x ⟨hxR, hx2⟩
      have hdx : (Z - cutZ β) / P_b ≤ x - aR β (mZero K K' β ν) := by
        have hxa : xof P_b innerC0 Z - aR β (mZero K K' β ν) = (Z - cutZ β) / P_b := by
          have h1' : aR β (mZero K K' β ν) - 1 = (cutZ β - innerC0) / P_b := by
            have := hAsm.hηR; field_simp [hPb0.ne']; linarith only [this]
          have h2' : xof P_b innerC0 Z - aR β (mZero K K' β ν) =
              (Z - innerC0) / P_b - (aR β (mZero K K' β ν) - 1) := by unfold xof; ring
          rw [h2', h1']; ring
        linarith only [hxa, hx]
      have hZ_cz : 2000 * log P_b ≤ Z - cutZ β := by
        have hlb : log β ≤ log P_b := Real.log_le_log hβ0 hβ_le_Pb
        unfold cutZ; simp only [Z]; nlinarith only [hlb, hKh_3000, hlogPb10]
      have hexp : exp (-(P_b * (x - aR β (mZero K K' β ν)) / 20)) ≤ P_b ^ (-(100 : ℝ)) := by
        rw [← exp_neg_mul_log_eq_rpow hPb0]
        apply exp_le_exp.mpr
        have h2 : 2000 * log P_b ≤ P_b * (x - aR β (mZero K K' β ν)) := by
          have := mul_le_mul_of_nonneg_left hdx hPb0.le
          rw [mul_div_cancel₀ _ hPb0.ne'] at this; exact hZ_cz.trans this
        linarith only [h2]
      have hfx : f x ≤ P_b ^ (-(100 : ℝ)) :=
        h1.trans ((mul_le_mul_of_nonneg_right hA1 (exp_pos _).le).trans (by rw [one_mul]; exact hexp))
      have hxf2 : (x * f' x) ^ 2 ≤ 25 * P_b ^ 2 * P_b ^ (-(200 : ℝ)) := by
        have h2 : |x * f' x| ≤ 5 * P_b * P_b ^ (-(100 : ℝ)) :=
          hxf.trans (mul_le_mul_of_nonneg_left hfx (by positivity))
        have h3 : (x * f' x) ^ 2 ≤ (5 * P_b * P_b ^ (-(100 : ℝ))) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
        refine h3.trans_eq ?_
        have hp : (P_b ^ (-(100 : ℝ))) ^ 2 = P_b ^ (-(200 : ℝ)) := by
          rw [← rpow_natCast _ 2, ← rpow_mul hPb0.le]; congr 1; push_cast; ring
        rw [mul_pow, mul_pow, hp]; ring
      have hE_hi1 : exp (w x) ≤ 6 * P_b ^ 2 :=
        hE_hi.trans (div_le_self (by positivity) (one_le_pow₀ hx1))
      have hP4 : P_b ^ 4 * P_b ^ (-(200 : ℝ)) ≤ P_b ^ (-(1 : ℝ)) := by
        rw [← rpow_natCast P_b 4, ← rpow_add hPb0]
        exact rpow_le_rpow_of_exponent_le hPb1 (by norm_num)
      calc exp (w x) * (x * f' x) ^ 2
          ≤ (6 * P_b ^ 2) * (25 * P_b ^ 2 * P_b ^ (-(200 : ℝ))) :=
            mul_le_mul hE_hi1 hxf2 (sq_nonneg _) (by positivity)
        _ = 150 * (P_b ^ 4 * P_b ^ (-(200 : ℝ))) := by ring
        _ ≤ 150 * P_b ^ (-(1 : ℝ)) := mul_le_mul_of_nonneg_left hP4 (by norm_num)
        _ ≤ 1 := by
            rw [rpow_neg_one, ← div_eq_mul_inv, div_le_one hPb0]; linarith only [hPb8]
    · have h1 := hAsm.hotf2 x hx2.le
      have hxp : (x / 2) ^ (mMu K ν a (mZero K K' β ν).2.2.1 / a) ≤ x / 2 := by
        have hex : mMu K ν a (mZero K K' β ν).2.2.1 / a ≤ 1 := by
          rw [div_le_one ha]; linarith only [hAsm.hμ.2, hAsm.hμ.1]
        simpa only [rpow_one] using rpow_le_rpow_of_exponent_le (by linarith only [hx2] : 1 ≤ x / 2) hex
      have hfx : f x ≤ exp (-(P_b / 25)) * (x / 2) :=
        h1.trans (mul_le_mul (mul_le_mul_of_nonneg_right hA1 (exp_pos _).le |>.trans_eq (one_mul _)) hxp
          (rpow_nonneg (by linarith only [hx2]) _) (exp_pos _).le)
      have hxf2 : (x * f' x) ^ 2 ≤ 25 * P_b ^ 2 * exp (-(2 * P_b / 25)) * (x ^ 2 / 4) := by
        have h2 : |x * f' x| ≤ 5 * P_b * (exp (-(P_b / 25)) * (x / 2)) :=
          hxf.trans (mul_le_mul_of_nonneg_left hfx (by positivity))
        have h3 : (x * f' x) ^ 2 ≤ (5 * P_b * (exp (-(P_b / 25)) * (x / 2))) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
        refine h3.trans_eq ?_
        have he2 : exp (-(P_b / 25)) ^ 2 = exp (-(2 * P_b / 25)) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        rw [mul_pow, mul_pow, mul_pow, he2]; ring
      have hexp_inv : 150 * P_b ^ 4 * exp (-(2 * P_b / 25)) ≤ 1 := by
        have h6 := Real.pow_div_factorial_le_exp (2 * P_b / 25) (by positivity) 6
        have hfac6 : (Nat.factorial 6 : ℝ) = 720 := by norm_num [Nat.factorial]
        rw [hfac6] at h6
        have hge : 150 * P_b ^ 4 ≤ exp (2 * P_b / 25) := by
          refine le_trans ?_ h6
          have hP2 : (10 : ℝ) ^ 16 ≤ P_b ^ 2 := by
            calc (10 : ℝ) ^ 16 = (10 ^ 8) ^ 2 := by norm_num
              _ ≤ P_b ^ 2 := pow_le_pow_left₀ (by positivity) hPb8 2
          have hrew : (2 * P_b / 25) ^ 6 / 720 = (64 / (720 * 25 ^ 6)) * P_b ^ 2 * P_b ^ 4 := by ring
          rw [hrew]
          have hc : (150 : ℝ) ≤ (64 / (720 * 25 ^ 6)) * P_b ^ 2 := by nlinarith only [hP2]
          exact mul_le_mul_of_nonneg_right hc (pow_nonneg hPb0.le 4)
        rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]; exact hge
      calc exp (w x) * (x * f' x) ^ 2
          ≤ (6 * P_b ^ 2 / x ^ 2) * (25 * P_b ^ 2 * exp (-(2 * P_b / 25)) * (x ^ 2 / 4)) :=
            mul_le_mul hE_hi hxf2 (sq_nonneg _) (by positivity)
        _ = (150 * P_b ^ 4 * exp (-(2 * P_b / 25))) / 4 := by field_simp [show x ≠ 0 by linarith only [hx1]]; ring
        _ ≤ 1 := by linarith only [hexp_inv]
  -- Step 4: `cold_fuel_variation_at` for both `φS` and `φA` (exact `CentralSp7` setup)
  obtain ⟨hP_xc_diff, hP_C1, hP_C2, hP_C3⟩ := hA₁ a hA1_a Ps hDir.hPa.1 hDir.hPa.2
  rw [← hT_eq] at hP_C1 hP_C2 hP_C3
  have hlamS_P : |lamS| ≤ (C_lam_c * T ^ 4) / Ps := by
    have h1 := (abs_le.mp hlamS_asymp).1
    have h2 : -(lamS * ((1 - ν) * Ps / a ^ 4)) ≤ 3 / 2 := by linarith only [h1]
    have h3 : (-lamS) * ((1 - ν) * Ps / a ^ 4) ≤ 3 / 2 := by linarith only [h2]
    rw [abs_of_neg hlamS_neg, le_div_iff₀ hPs0]
    have h4 : (-lamS) * Ps ≤ 2 / (1 - ν) * a ^ 4 := by
      have hm := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ a ^ 4 / (1 - ν))
      have he : (-lamS) * ((1 - ν) * Ps / a ^ 4) * (a ^ 4 / (1 - ν)) = (-lamS) * Ps := by
        field_simp [h1mν.ne', ha.ne']
      rw [he] at hm
      have hr : 3 / 2 * (a ^ 4 / (1 - ν)) ≤ 2 / (1 - ν) * a ^ 4 := by
        rw [show 3 / 2 * (a ^ 4 / (1 - ν)) = (3 / 2) * (a ^ 4 / (1 - ν)) by ring,
          show 2 / (1 - ν) * a ^ 4 = 2 * (a ^ 4 / (1 - ν)) by ring]
        nlinarith only [div_pos (pow_pos ha 4) h1mν]
      exact hm.trans hr
    have ha4 : a ^ 4 ≤ T ^ 4 := pow_le_pow_left₀ ha.le haT 4
    have hC : 2 / (1 - ν) ≤ C_lam_c := by simp only [C_lam_c]; linarith only [le_max_right N₀ 0]
    exact h4.trans (mul_le_mul hC ha4 (pow_nonneg ha.le 4) hClamc0)
  have hlamA_P : |lamA| ≤ (C_lam_c * T ^ 4) / Ps := by
    have h1 : |lamA| ≤ 12 * max N₀ 0 * a ^ 2 / Ps :=
      hlamA_lt.le.trans (hra_Ps.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left N₀ 0) (by norm_num)) (sq_nonneg a)) hPs0.le))
    have ha2 : a ^ 2 ≤ T ^ 4 :=
      (pow_le_pow_left₀ ha.le haT 2).trans (pow_le_pow_right₀ ha1 (by norm_num))
    have hC : 12 * max N₀ 0 ≤ C_lam_c := by simp only [C_lam_c]; linarith only [div_pos two_pos h1mν]
    exact h1.trans (div_le_div_of_nonneg_right (mul_le_mul hC ha2 (sq_nonneg a) hClamc0) hPs0.le)
  have hP_W_err : 8 * 14400 * Cq * ((2 * N_col + 2 * N_D) * T ^ 17) * Ps ^ (-(95 : ℝ)) ≤ 1 := by
    have hp17 : T ^ 17 ≤ T ^ 22 := pow_le_pow_right₀ ha1 (by norm_num)
    have hc : 8 * 14400 * Cq * (2 * N_col + 2 * N_D) ≤ C₁_thr := by
      have : 8 * 14400 * Cq * (2 * N_col + 2 * N_D) ≤ 8 * 10 ^ 5 * Cq * (2 * N_col + 2 * N_D) := by
        have hnn : 0 ≤ Cq * (2 * N_col + 2 * N_D) := by positivity
        linarith only [hnn]
      exact this.trans (le_max_left _ _)
    calc 8 * 14400 * Cq * ((2 * N_col + 2 * N_D) * T ^ 17) * Ps ^ (-(95 : ℝ))
        = (8 * 14400 * Cq * (2 * N_col + 2 * N_D)) * T ^ 17 * Ps ^ (-(95 : ℝ)) := by ring
      _ ≤ C₁_thr * T ^ 22 * Ps ^ (-(95 : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hc hp17 (by positivity) (by positivity))
            (rpow_nonneg hPs0.le _)
      _ ≤ 1 := hP_C1
  have hP_W_nat : 8 * 10 ^ 5 * Cq * ((2 * N_col + 2 * N_D) * T ^ 17) * Ps ^ (-(95 : ℝ)) ≤ 1 := by
    have hp17 : T ^ 17 ≤ T ^ 22 := pow_le_pow_right₀ ha1 (by norm_num)
    calc 8 * 10 ^ 5 * Cq * ((2 * N_col + 2 * N_D) * T ^ 17) * Ps ^ (-(95 : ℝ))
        = (8 * 10 ^ 5 * Cq * (2 * N_col + 2 * N_D)) * T ^ 17 * Ps ^ (-(95 : ℝ)) := by ring
      _ ≤ C₁_thr * T ^ 22 * Ps ^ (-(95 : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left _ _) hp17 (by positivity) (by positivity))
            (rpow_nonneg hPs0.le _)
      _ ≤ 1 := hP_C1
  have hP_b_small_aux : ∀ {lam : ℝ}, |lam| ≤ (C_lam_c * T ^ 4) / Ps →
      (|lam| + Pr.μ) / (2 * a) * (4 * a + 3) ≤ 1 / 24 := by
    intro lam hlamP
    have hμP : Pr.μ ≤ 10 ^ 5 * T ^ 6 / Ps := by
      have h1 := hDir.hμ.2
      have hL1 : 1 ≤ 1 / ν := by rw [le_div_iff₀ hν0]; linarith only [hν2]
      have hP1v : Ps ^ (-(1 / ν)) ≤ Ps⁻¹ := by
        rw [← rpow_neg_one]; exact rpow_le_rpow_of_exponent_le hP1 (by linarith only [hL1])
      have ha6 : a ^ 6 ≤ T ^ 6 := pow_le_pow_left₀ ha.le haT 6
      calc Pr.μ ≤ 10 ^ 5 * a ^ 6 * Ps⁻¹ := h1.trans (mul_le_mul_of_nonneg_left hP1v (by positivity))
        _ ≤ 10 ^ 5 * T ^ 6 / Ps := by
            rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha6 (by norm_num))
              (inv_nonneg.mpr hPs0.le)
    have h4a : (4 * a + 3) / (2 * a) ≤ 5 := by rw [div_le_iff₀ (by positivity)]; linarith only [ha800]
    have hsum : |lam| + Pr.μ ≤ (C_lam_c + 10 ^ 5) * T ^ 22 / Ps := by
      have h1 := hlamP.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha1 (by norm_num : 4 ≤ 22)) hClamc0) hPs0.le)
      have h2 := hμP.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha1 (by norm_num : 6 ≤ 22)) (by norm_num)) hPs0.le)
      exact (add_le_add h1 h2).trans_eq (by ring)
    calc (|lam| + Pr.μ) / (2 * a) * (4 * a + 3) = (|lam| + Pr.μ) * ((4 * a + 3) / (2 * a)) := by ring
      _ ≤ ((C_lam_c + 10 ^ 5) * T ^ 22 / Ps) * 5 := mul_le_mul hsum h4a (by positivity) (by positivity)
      _ = C₂_thr * T ^ 22 / Ps := by simp only [C₂_thr]; ring
      _ ≤ 1 / 24 := hP_C2
  have hmode_S : 4 ≤ |(lamS - Pr.μ) / (2 * a)| * kumG (a * stripX Ps (-(100 * log Ps)) ^ 2 / (2 * ν)) := by
    have hxc0 : 0 ≤ stripX Ps (-(100 * log Ps)) := (xi_minus_facts hDir).1
    have hxc1 : stripX Ps (-(100 * log Ps)) ≤ 1 := (xi_minus_le_one hDir).1
    have hdiff_sc : a / (2 * ν) - a * stripX Ps (-(100 * log Ps)) ^ 2 / (2 * ν) ≤ 1 := by
      have hc0 := innerC0_bounds
      have h1mx : 1 - stripX Ps (-(100 * log Ps)) ≤ (100 * log Ps + 2) / Ps := by
        have hxeq : 1 - stripX Ps (-(100 * log Ps)) = (100 * log Ps + innerC0) / Ps := by unfold stripX; ring
        rw [hxeq]; exact div_le_div_of_nonneg_right (by linarith only [hc0.2]) hPs0.le
      have h1mx2 : 1 - stripX Ps (-(100 * log Ps)) ^ 2 ≤ (200 * log Ps + 4) / Ps := by
        have : 1 - stripX Ps (-(100 * log Ps)) ^ 2 =
            (1 + stripX Ps (-(100 * log Ps))) * (1 - stripX Ps (-(100 * log Ps))) := by ring
        rw [this]
        calc (1 + stripX Ps (-(100 * log Ps))) * (1 - stripX Ps (-(100 * log Ps)))
            ≤ 2 * ((100 * log Ps + 2) / Ps) :=
              mul_le_mul (by linarith only [hxc1]) h1mx (by linarith only [hxc1]) (by norm_num)
          _ = (200 * log Ps + 4) / Ps := by ring
      have heq : a / (2 * ν) - a * stripX Ps (-(100 * log Ps)) ^ 2 / (2 * ν) =
          a * (1 - stripX Ps (-(100 * log Ps)) ^ 2) / (2 * ν) := by ring
      rw [heq, div_le_one (by positivity)]
      calc a * (1 - stripX Ps (-(100 * log Ps)) ^ 2)
          ≤ a * ((200 * log Ps + 4) / Ps) := mul_le_mul_of_nonneg_left h1mx2 ha.le
        _ = a * (200 * log Ps + 4) / Ps := by ring
        _ ≤ ν := by rw [div_le_iff₀ hPs0]; exact hP_xc_diff
        _ ≤ 2 * ν := by linarith only [hν0]
    obtain ⟨hμG_lo, _⟩ := kumG_sc_bounds ha800 hν1 hν2 hP1 hxc0 hxc1 hDir.hm1.1 hDir.hm1.2
      hDir.hμ.1 hDir.hμ.2 hdiff_sc
    have hlamS_lo : a ^ 4 / (2 * Ps) ≤ |lamS| := by
      have h1 := (abs_le.mp hlamS_asymp).2
      have h2 : (1 / 2 : ℝ) ≤ -lamS * ((1 - ν) * Ps / a ^ 4) := by linarith only [h1]
      rw [abs_of_neg hlamS_neg]
      have h4 : -lamS * ((1 - ν) * Ps / a ^ 4) ≤ (-lamS) * (Ps / a ^ 4) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by nlinarith only [hν0, hPs0]) (by positivity))
          (by linarith only [hlamS_neg])
      have h5 : 1 / 2 ≤ (-lamS) * (Ps / a ^ 4) := h2.trans h4
      rw [div_le_iff₀ (by positivity)]
      have hm := mul_le_mul_of_nonneg_right h5 (by positivity : 0 ≤ 2 * a ^ 4)
      have he : (-lamS) * (Ps / a ^ 4) * (2 * a ^ 4) = (-lamS) * (2 * Ps) := by field_simp [ha.ne']
      rw [he] at hm; linarith only [hm]
    have hb_lo : a ^ 3 / (4 * Ps) ≤ |(lamS - Pr.μ) / (2 * a)| := by
      rw [abs_div, abs_of_pos (by linarith only [ha] : 0 < 2 * a), abs_of_neg (by linarith only [hlamS_neg, hμ0])]
      have h1 : |lamS| ≤ -(lamS - Pr.μ) := by rw [abs_of_neg hlamS_neg]; linarith only [hμ0]
      calc a ^ 3 / (4 * Ps) = (a ^ 4 / (2 * Ps)) / (2 * a) := by field_simp [ha.ne', hPs0.ne']; ring
        _ ≤ -(lamS - Pr.μ) / (2 * a) := div_le_div_of_nonneg_right (hlamS_lo.trans h1) (by positivity)
    have hG_lo : Ps ^ (1 / ν) / (10 ^ 17 * a ^ 11) ≤ kumG (a * stripX Ps (-(100 * log Ps)) ^ 2 / (2 * ν)) := by
      have h1 : 1 / (10 ^ 12 * a ^ 5) / Pr.μ ≤ kumG (a * stripX Ps (-(100 * log Ps)) ^ 2 / (2 * ν)) := by
        rw [div_le_iff₀ hμ0, mul_comm (kumG _)]; exact hμG_lo
      have h2 : Ps ^ (1 / ν) / (10 ^ 17 * a ^ 11) ≤ 1 / (10 ^ 12 * a ^ 5) / Pr.μ := by
        rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have hPinv : Ps ^ (1 / ν) * Ps ^ (-(1 / ν)) = 1 := by
          rw [rpow_neg hPs0.le, mul_inv_cancel₀ (rpow_pos_of_pos hPs0 _).ne']
        calc Ps ^ (1 / ν) * (10 ^ 12 * a ^ 5 * Pr.μ)
            ≤ Ps ^ (1 / ν) * (10 ^ 12 * a ^ 5 * (10 ^ 5 * a ^ 6 * Ps ^ (-(1 / ν)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDir.hμ.2 (by positivity))
                (rpow_nonneg hPs0.le _)
          _ = 1 * (10 ^ 17 * a ^ 11) * (Ps ^ (1 / ν) * Ps ^ (-(1 / ν))) := by ring
          _ = 1 * (10 ^ 17 * a ^ 11) := by rw [hPinv, mul_one]
      exact h2.trans h1
    have hPsub : Ps ^ (1 / ν) / Ps = Ps ^ (1 / ν - 1) := by rw [rpow_sub hPs0, rpow_one]
    have ha8 : a ^ 8 ≤ T ^ 15 := (pow_le_pow_left₀ ha.le haT 8).trans (pow_le_pow_right₀ ha1 (by norm_num))
    calc (4 : ℝ) ≤ Ps ^ (1 / ν - 1) / (4 * 10 ^ 17 * a ^ 8) := by
          rw [le_div_iff₀ (by positivity)]
          calc 4 * (4 * 10 ^ 17 * a ^ 8) = C₃_thr * a ^ 8 := by simp only [C₃_thr]; ring
            _ ≤ C₃_thr * T ^ 15 := mul_le_mul_of_nonneg_left ha8 (by positivity)
            _ ≤ Ps ^ (1 / ν - 1) := hP_C3.1
      _ = (a ^ 3 / (4 * Ps)) * (Ps ^ (1 / ν) / (10 ^ 17 * a ^ 11)) := by
          rw [← hPsub]; field_simp [ha.ne', hPs0.ne']
      _ ≤ |(lamS - Pr.μ) / (2 * a)| * kumG (a * stripX Ps (-(100 * log Ps)) ^ 2 / (2 * ν)) :=
          mul_le_mul hb_lo hG_lo (by positivity) (abs_nonneg _)
  have hmode_A : |(ouRep ha (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 0).re *
      ((lamA - Pr.μ) / (2 * a))| ≤ B_cb * T ^ 22 * Pr.μ := by
    rw [hφA0, Complex.one_re, one_mul, abs_div, abs_of_pos (by linarith only [ha] : 0 < 2 * a)]
    have h2a : 1 ≤ 2 * a := by linarith only [ha800]
    have hp21 : T ^ 21 ≤ T ^ 22 := pow_le_pow_right₀ ha1 (by norm_num)
    have hp0 : (1 : ℝ) ≤ T ^ 22 := one_le_pow₀ ha1
    calc |lamA - Pr.μ| / (2 * a) ≤ |lamA - Pr.μ| := div_le_self (abs_nonneg _) h2a
      _ ≤ |lamA| + Pr.μ := (abs_sub _ _).trans_eq (by rw [abs_of_pos hμ0])
      _ ≤ KA * T ^ 22 * Pr.μ + T ^ 22 * Pr.μ :=
          add_le_add (hlamA_μ.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp21 hKA0) hμ0.le))
            (le_mul_of_one_le_left hμ0.le hp0)
      _ = B_cb * T ^ 22 * Pr.μ := by simp only [B_cb]; ring
  have hφS_nle : ‖(φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ ≤ N_col * T ^ 2 := by
    rw [hφS_norm]; have h2 : (1 : ℝ) ≤ T ^ 2 := one_le_pow₀ ha1; nlinarith only [hNcol1, h2]
  have hφA_nle : ‖(φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ ≤ N_col * T ^ 2 :=
    hφA_hi.trans (mul_le_mul_of_nonneg_right (le_max_left KN 1) (sq_nonneg _))
  have hηc_mem : |-(100 * log Ps)| ≤ K_h * log Ps := by
    have hlogP0 : 0 ≤ log Ps := Real.log_nonneg hP1
    rw [abs_neg, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (by linarith only [hKh_3000]) hlogP0
  have hφS_xc : ‖ouRep ha (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (stripX Ps (-(100 * log Ps)))‖ ≤
      N_mode * T ^ 22 := by
    have h := hφS_modes (-(100 * log Ps)) hηc_mem
    change ‖ouRep ha (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (xof Ps innerC0 (-(100 * log Ps)))‖ ≤ _
    linarith only [h, norm_nonneg (ouRep ha (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 (xof Ps innerC0 (-(100 * log Ps)))),
      norm_nonneg (ouRepD ha (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (xof Ps innerC0 (-(100 * log Ps))) / (Ps : ℂ)),
      norm_nonneg (ouRepD ha (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 (xof Ps innerC0 (-(100 * log Ps))) / (Ps : ℂ))]
  have hφA_xc : ‖ouRep ha (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (stripX Ps (-(100 * log Ps)))‖ ≤
      N_mode * T ^ 22 := by
    have h := hφA_modes (-(100 * log Ps)) hηc_mem
    change ‖ouRep ha (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (xof Ps innerC0 (-(100 * log Ps)))‖ ≤ _
    linarith only [h, norm_nonneg (ouRep ha (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 (xof Ps innerC0 (-(100 * log Ps)))),
      norm_nonneg (ouRepD ha (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (xof Ps innerC0 (-(100 * log Ps))) / (Ps : ℂ)),
      norm_nonneg (ouRepD ha (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 (xof Ps innerC0 (-(100 * log Ps))) / (Ps : ℂ))]
  obtain ⟨hS_nat_raw, _⟩ := cold_fuel_variation_at ha ha800 hν1 hν2 hDir rfl hPEc hPFc
    hμ0 hμ1 hlamS_le1 hCq0.le hNcol0.le hND0 hNmode0 hBcb0 hP_xc_diff (hP_b_small_aux hlamS_P)
    (by rwa [← hT_eq]) (by rwa [← hT_eq]) φS hφS_eig hφS_star
    (by rwa [← hT_eq]) (by rwa [← hT_eq]) (by rwa [← hT_eq]) (by rwa [← hT_eq]) (Or.inr hmode_S)
  obtain ⟨hA_nat_raw, _⟩ := cold_fuel_variation_at ha ha800 hν1 hν2 hDir rfl hPEc hPFc
    hμ0 hμ1 hlamA_le1 hCq0.le hNcol0.le hND0 hNmode0 hBcb0 hP_xc_diff (hP_b_small_aux hlamA_P)
    (by rwa [← hT_eq]) (by rwa [← hT_eq]) φA hφA_eig hφA_star
    (by rwa [← hT_eq]) (by rwa [← hT_eq]) (by rwa [← hT_eq]) (by rwa [← hT_eq]) (Or.inl (by rwa [← hT_eq]))
  rw [← hT_eq] at hS_nat_raw hA_nat_raw
  have hnat_simp : (24 * (4 * (N_mode + 1) * 10 ^ 12 + B_cb) + 1) * T ^ 35 ≤ C_nat * T ^ 35 := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simp only [C_nat]; linarith only [hNmode0, hBcb0]
  -- Step 5: Shared column pin-and-`Y₀` assembly for `φ ∈ {φS, φA}`
  have hpin_C : |R10.pinNormDenom ω P_b w'|⁻¹ * |∫ η, ω η * deriv innerTheta η|⁻¹ * (∫ η, |ω η|) ≤ C_pin_ω := by
    have hden_lo : 1 / 2 ≤ |R10.pinNormDenom ω P_b w'| := by
      have h1 := (abs_le.mp hhc_den_eps).1
      have h2 : 1 / 2 ≤ R10.pinNormDenom ω P_b w' := by change 1 / 2 ≤ pinRaw ω P_b _; linarith only [h1]
      exact h2.trans (le_abs_self _)
    have hinv : |R10.pinNormDenom ω P_b w'|⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith only [hden_lo]) two_pos]; linarith only [hden_lo]
    simp only [C_pin_ω]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hinv (inv_nonneg.mpr (abs_nonneg _)))
      (integral_nonneg fun _ => abs_nonneg _)
  have hprof_b_Z : ∀ η ∈ Icc (-Z) Z,
      |Pr.E (xof P_b innerC0 η) / (ν * P_b ^ 2) - innerQ η| +
        |f (xof P_b innerC0 η) - innerTheta η| ≤ C_δb * T ^ 7 / P_b := fun η hη => by
    have h1 := hprof_b_full η ((abs_le.mpr hη).trans (by linarith only))
    have hx0' : 0 ≤ xof P_b innerC0 η := by
      have hc0 := innerC0_bounds
      have hc2 : |innerC0| ≤ 2 := abs_le.mpr ⟨by linarith only [hc0.1], by linarith only [hc0.2]⟩
      have := abs_sub η innerC0
      have hsub : |η - innerC0| ≤ P_b / 2 := by linarith only [this, abs_le.mpr hη, hc2, hZP]
      unfold xof
      have hdiv : -(1 : ℝ) ≤ (η - innerC0) / P_b := by
        rw [le_div_iff₀ hPb0]; linarith only [(abs_le.mp hsub).1, hPb0]
      linarith only [hdiv]
    rwa [hEw _ hx0']
  have hEx_hot : ∀ x ≥ xof P_b innerC0 Z, 0 ≤ x ∧ Pr.E x * (1 + x) ≤ 48 * Ps ^ 2 := by
    intro x hx
    have hxR : aR β (mZero K K' β ν) < x := lt_of_lt_of_le haR_lt_xp hx
    have hx1 : 1 ≤ x := hAsm.hR1.trans hxR.le
    have hx0 : 0 ≤ x := by linarith only [hx1]
    refine ⟨hx0, ?_⟩
    rw [hEw x hx0]
    have hE1 := (hAsm.hotE x hxR.le).2
    have h1x : 1 + x ≤ 2 * x ^ 2 := by nlinarith only [hx1]
    have hPb2 : P_b ^ 2 ≤ 4 * Ps ^ 2 := by nlinarith only [hPb_le_2Ps, hPb0, hPs0]
    calc exp (w x) * (1 + x) ≤ (6 * P_b ^ 2 / x ^ 2) * (2 * x ^ 2) :=
          mul_le_mul hE1 h1x (by linarith only [hx1]) (by positivity)
      _ = 12 * P_b ^ 2 := by field_simp [show x ≠ 0 by linarith only [hx1]]; ring
      _ ≤ 48 * Ps ^ 2 := by linarith only [hPb2]
  obtain ⟨hS_pz, hS_pin, hS_y0⟩ := pin_family_col_step ha ha800 ha1 haT hν1 hν2 hDir hPEc hPFc
    hμ0 hμ1 hCq0.le hPb_big hPb_le_2Ps hPs_le_2Pb hKh_3000 rfl hlogPb10 hlogPb_le_T hZ_le_CZ hZM
    hZP hZa_P hZV hPs_Pb_sm hP_Cq96 hP_Big hP_Kh_exp hNcol0 hNmode0 hCh0 hClamc0 hCnat0 hCstrip0
    hCFa0 hChc0 hCpin0 rfl hCδb0 hCδFa0 hCBd_eq hCBd0 hCBF_eq hCBF0 hCεtot_eq hCεtot0 hCBu_eq hCBu0
    hCχ0_eq hCχ0_0 hCpin_eq hCbig_eq rfl hδb1 hprof_b_Z hEx_hot hFa_dom hFa_rep hFa_X hFa_strip
    hFa_se hFa_approx hFa_hot hω hωs (fun x hx => (hhc_pin_mem x hx).1)
    (fun x hx => ⟨(hhc_pin_mem x hx).1.le, (hhc_pin_mem x hx).2⟩) hpin_C hpin_Fa
    φS hφS_eig hφS_star hφS_nle hlamS_le1 hlamS_P hφS_modes hS_pt
    (fun x hx => (hS_nat_raw x hx).trans (mul_le_mul_of_nonneg_right hnat_simp hμ0.le))
  obtain ⟨hA_pz, hA_pin, hA_y0⟩ := pin_family_col_step ha ha800 ha1 haT hν1 hν2 hDir hPEc hPFc
    hμ0 hμ1 hCq0.le hPb_big hPb_le_2Ps hPs_le_2Pb hKh_3000 rfl hlogPb10 hlogPb_le_T hZ_le_CZ hZM
    hZP hZa_P hZV hPs_Pb_sm hP_Cq96 hP_Big hP_Kh_exp hNcol0 hNmode0 hCh0 hClamc0 hCnat0 hCstrip0
    hCFa0 hChc0 hCpin0 rfl hCδb0 hCδFa0 hCBd_eq hCBd0 hCBF_eq hCBF0 hCεtot_eq hCεtot0 hCBu_eq hCBu0
    hCχ0_eq hCχ0_0 hCpin_eq hCbig_eq rfl hδb1 hprof_b_Z hEx_hot hFa_dom hFa_rep hFa_X hFa_strip
    hFa_se hFa_approx hFa_hot hω hωs (fun x hx => (hhc_pin_mem x hx).1)
    (fun x hx => ⟨(hhc_pin_mem x hx).1.le, (hhc_pin_mem x hx).2⟩) hpin_C hpin_Fa
    φA hφA_eig hφA_star hφA_nle hlamA_le1 hlamA_P hφA_modes hA_pt
    (fun x hx => (hA_nat_raw x hx).trans (mul_le_mul_of_nonneg_right hnat_simp hμ0.le))
  rw [hT_eq] at hS_pin hS_y0 hA_pin hA_y0
  exact ⟨ha, Pr, R, Ps, lamS, lamA, φS, φA, ψA, hPE, hPμ, hPF,
    hφS_eig, hφS_norm, hφS_star, hφA_eig, hφA0, hφA_star,
    hFa_dom, hhc_den_ne, hpin_Fa, hS_pz, hA_pz, hS_pin, hS_y0, hA_pin, hA_y0⟩

end PinFamily

end ThermoBlowup.CentralSp
