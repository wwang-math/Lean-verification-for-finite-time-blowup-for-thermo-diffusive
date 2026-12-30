/-
Copyright (c) 2026. All rights reserved.

# Lemma `uc8:fastcol`: the norms of the fast column, for the constructed family

* `tail_moment`, `dilation_bound`: `∫x²|w|²m ≤ (D + 4·10⁶C₀²)a²P³` from the energy bound on `[0, 1]`,
  the bound `C₀P²` on `[1, 3]` and the global bound `C₀P³(1 + x)` beyond `3`;
* `fastcol_norms_family`: `‖Dφ‖_𝒢 ≤ CaP²`, `‖φ‖_{Y₀} ≤ CP`, `|ℓφ| ≤ C`, `|Pℓφ/(λ + P)| ≤ C/P` for
  the eigenvectors of the realized `𝓛_β` with `c_LP² ≤ λ ≤ C_ΛP²` (paper lines 28293–28310).
-/
import ThermoBlowup.FastColumn
import ThermoBlowup.F0FixedSpace
import ThermoBlowup.GaussianTransferPoly

open MeasureTheory Set Filter Topology
open scoped Real

namespace ThermoBlowup.FastCol

open ThermoBlowup.Dyn

/-! ### Gaussian tails of polynomials -/

open scoped Nat in
/-- `∫_r^∞ (1 + x)^{2J}e^{−ax²/2} ≤ e^{−(a−1)r²/2}·3n!e²`, `n = ⌈2J⌉`, for `a ≥ 1`. -/
lemma tail_moment {a r J : ℝ} (ha : 1 ≤ a) (hr : 0 ≤ r) (hJ : 0 ≤ J) :
    IntegrableOn (fun x => ouW a x * (1 + x) ^ (2 * J)) (Ioi r) ∧
      ∫ x in Ioi r, ouW a x * (1 + x) ^ (2 * J) ≤
        Real.exp (-((a - 1) * r ^ 2 / 2)) *
          (3 * ((Nat.ceil (2 * J))! : ℝ) * Real.exp 2) := by
  obtain ⟨i1, -⟩ := BurnRows.integrableOn_poly_ouW (a := a) ha hJ
  obtain ⟨j1, j2⟩ := BurnRows.integrableOn_poly_ouW (a := 1) le_rfl hJ
  have hsub : Ioi r ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hr
  refine ⟨i1.mono_set hsub, ?_⟩
  have hpt : ∀ x ∈ Ioi r, ouW a x * (1 + x) ^ (2 * J) ≤
      Real.exp (-((a - 1) * r ^ 2 / 2)) * (ouW 1 x * (1 + x) ^ (2 * J)) := by
    intro x hx
    have hx' : r < x := hx
    have h1 : 0 ≤ (1 + x) ^ (2 * J) := Real.rpow_nonneg (by linarith) _
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ h1
    unfold ouW
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h2 : r ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hr hx'.le 2
    have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ a - 1)
    linarith
  calc ∫ x in Ioi r, ouW a x * (1 + x) ^ (2 * J) ≤
      ∫ x in Ioi r, Real.exp (-((a - 1) * r ^ 2 / 2)) * (ouW 1 x * (1 + x) ^ (2 * J)) :=
        setIntegral_mono_on (i1.mono_set hsub) ((j1.mono_set hsub).const_mul _) measurableSet_Ioi
          hpt
    _ = Real.exp (-((a - 1) * r ^ 2 / 2)) * ∫ x in Ioi r, ouW 1 x * (1 + x) ^ (2 * J) :=
        integral_const_mul _ _
    _ ≤ Real.exp (-((a - 1) * r ^ 2 / 2)) * ∫ x in Ioi 0, ouW 1 x * (1 + x) ^ (2 * J) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        refine setIntegral_mono_set j1 ?_ (Eventually.of_forall hsub)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx0 : (0 : ℝ) < x := hx
        exact mul_nonneg (ouW_pos _ _).le (Real.rpow_nonneg (by linarith) _)
    _ ≤ _ := mul_le_mul_of_nonneg_left j2 (Real.exp_pos _).le

open scoped Nat in
/-- **The dilation bound**: from `∫|w|²m ≤ DP²`, `|w| ≤ C₀P²` on `[0, 3]`, `|w| ≤ C₀P³(1 + x)`:
`∫x²|w|²m ≤ (D + 4·10⁶C₀²)a²P³`, for `4 ≤ a`, `P ≤ 4(1 + a)²e^{a/2}`. -/
lemma dilation_bound {a P C₀ D : ℝ} (ha : 4 ≤ a) (hP : 1 ≤ P)
    (hPa : P ≤ 4 * (1 + a) ^ 2 * Real.exp (a / 2)) (hD : 0 ≤ D) {w : ℝ → ℂ}
    (hc : ContinuousOn w (Ici 0)) (hL2 : MemLp w 2 (ouMeasure a))
    (hint : ∫ x, ‖w x‖ ^ 2 ∂(ouMeasure a) ≤ D * P ^ 2)
    (h3 : ∀ x ∈ Icc (0 : ℝ) 3, ‖w x‖ ≤ C₀ * P ^ 2)
    (hg : ∀ x, 0 ≤ x → ‖w x‖ ≤ C₀ * P ^ 3 * (1 + x)) :
    MemLp (fun x : ℝ => -((x : ℂ) * w x)) 2 (ouMeasure a) ∧
      ∫ x : ℝ, ‖-((x : ℂ) * w x)‖ ^ 2 ∂(ouMeasure a) ≤
        (D + 4 * 10 ^ 6 * C₀ ^ 2) * a ^ 2 * P ^ 3 := by
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hP0 : 0 < P := by linarith
  have hC₀ : 0 ≤ C₀ := by
    have h1 := (norm_nonneg _).trans (h3 0 ⟨le_rfl, by norm_num⟩)
    by_contra h
    rw [not_le] at h
    have : C₀ * P ^ 2 < 0 := mul_neg_of_neg_of_pos h (by positivity)
    linarith
  obtain ⟨i1, m1⟩ := tail_moment (a := a) (r := 1) (J := 0) ha1 zero_le_one le_rfl
  obtain ⟨i3, m3⟩ := tail_moment (a := a) (r := 3) (J := 2) ha1 (by norm_num) (by norm_num)
  -- the majorant
  have hw2 : IntegrableOn (fun x => ouW a x * ‖w x‖ ^ 2) (Ioi 0) :=
    integrableOn_ouW_mul (g := fun x => ‖w x‖ ^ 2) ha0
      ((memLp_two_iff_integrable_sq_norm hL2.aestronglyMeasurable).mp hL2)
  have hsub : ∀ {r : ℝ}, 0 ≤ r → Ioi r ⊆ Ioi (0 : ℝ) := fun hr => Ioi_subset_Ioi hr
  have hind : ∀ {r : ℝ} {g : ℝ → ℝ}, 0 ≤ r → IntegrableOn g (Ioi r) →
      IntegrableOn ((Ioi r).indicator g) (Ioi 0) ∧
        ∫ x in Ioi 0, (Ioi r).indicator g x = ∫ x in Ioi r, g x := by
    intro r g hr hgi
    constructor
    · exact ((integrable_indicator_iff measurableSet_Ioi).mpr hgi).integrableOn
    · rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (hsub hr)]
  obtain ⟨k1, l1⟩ := hind zero_le_one i1
  obtain ⟨k3, l3⟩ := hind (by norm_num : (0 : ℝ) ≤ 3) i3
  obtain ⟨g₁, hg₁⟩ : ∃ g₁ : ℝ → ℝ, g₁ = (Ioi (1 : ℝ)).indicator
    (fun x => ouW a x * (1 + x) ^ (2 * (0 : ℝ))) := ⟨_, rfl⟩
  obtain ⟨g₃, hg₃⟩ : ∃ g₃ : ℝ → ℝ, g₃ = (Ioi (3 : ℝ)).indicator
    (fun x => ouW a x * (1 + x) ^ (2 * (2 : ℝ))) := ⟨_, rfl⟩
  rw [← hg₁] at k1 l1
  rw [← hg₃] at k3 l3
  have hpt : ∀ x ∈ Ioi (0 : ℝ), ouW a x * ‖-((x : ℂ) * w x)‖ ^ 2 ≤
      ouW a x * ‖w x‖ ^ 2 + 9 * (C₀ * P ^ 2) ^ 2 * g₁ x + (C₀ * P ^ 3) ^ 2 * g₃ x := by
    intro x hx
    have hx0 : (0 : ℝ) < x := hx
    have hm := ouW_pos a x
    have hg1 : 0 ≤ g₁ x := by
      rw [hg₁]
      exact indicator_nonneg (fun t ht => by
        have : (1 : ℝ) < t := ht
        exact mul_nonneg (ouW_pos _ _).le (Real.rpow_nonneg (by linarith) _)) x
    have hg3 : 0 ≤ g₃ x := by
      rw [hg₃]
      exact indicator_nonneg (fun t ht => by
        have : (3 : ℝ) < t := ht
        exact mul_nonneg (ouW_pos _ _).le (Real.rpow_nonneg (by linarith) _)) x
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0, mul_pow]
    rcases le_or_gt x 1 with h1 | h1
    · have e1 : x ^ 2 * ‖w x‖ ^ 2 ≤ ‖w x‖ ^ 2 :=
        mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hx0.le h1)
      have e2 := mul_le_mul_of_nonneg_left e1 hm.le
      have e3 : 0 ≤ 9 * (C₀ * P ^ 2) ^ 2 * g₁ x := by positivity
      have e4 : 0 ≤ (C₀ * P ^ 3) ^ 2 * g₃ x := by positivity
      linarith
    · rcases le_or_gt x 3 with h2 | h2
      · have e0 : g₁ x = ouW a x := by
          rw [hg₁, indicator_of_mem (show x ∈ Ioi (1 : ℝ) from h1)]
          simp
        have e1 : x ^ 2 ≤ 9 := by nlinarith
        have e2 : ‖w x‖ ^ 2 ≤ (C₀ * P ^ 2) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (h3 x ⟨hx0.le, h2⟩) 2
        have e3 : x ^ 2 * ‖w x‖ ^ 2 ≤ 9 * (C₀ * P ^ 2) ^ 2 :=
          mul_le_mul e1 e2 (sq_nonneg _) (by norm_num)
        have e4 := mul_le_mul_of_nonneg_left e3 hm.le
        have e5 : 0 ≤ (C₀ * P ^ 3) ^ 2 * g₃ x := by positivity
        have e6 : 0 ≤ ouW a x * ‖w x‖ ^ 2 := by positivity
        rw [e0]
        linarith
      · have e0 : g₃ x = ouW a x * (1 + x) ^ 4 := by
          rw [hg₃, indicator_of_mem (show x ∈ Ioi (3 : ℝ) from h2)]
          have e : (1 + x) ^ (2 * (2 : ℝ)) = (1 + x) ^ (4 : ℕ) := by
            rw [← Real.rpow_natCast]; norm_num
          rw [e]
        have e1 : x ^ 2 ≤ (1 + x) ^ 2 := pow_le_pow_left₀ hx0.le (by linarith) 2
        have e2 : ‖w x‖ ^ 2 ≤ (C₀ * P ^ 3 * (1 + x)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hg x hx0.le) 2
        have e3 : x ^ 2 * ‖w x‖ ^ 2 ≤ (1 + x) ^ 2 * (C₀ * P ^ 3 * (1 + x)) ^ 2 :=
          mul_le_mul e1 e2 (sq_nonneg _) (sq_nonneg _)
        have e4 := mul_le_mul_of_nonneg_left e3 hm.le
        have e5 : 0 ≤ 9 * (C₀ * P ^ 2) ^ 2 * g₁ x := by positivity
        have e6 : 0 ≤ ouW a x * ‖w x‖ ^ 2 := by positivity
        have e7 : ouW a x * ((1 + x) ^ 2 * (C₀ * P ^ 3 * (1 + x)) ^ 2) =
            (C₀ * P ^ 3) ^ 2 * (ouW a x * (1 + x) ^ 4) := by ring
        rw [e0]
        linarith
  have hmaj : IntegrableOn (fun x => ouW a x * ‖w x‖ ^ 2 + 9 * (C₀ * P ^ 2) ^ 2 * g₁ x +
      (C₀ * P ^ 3) ^ 2 * g₃ x) (Ioi 0) := (hw2.add (k1.const_mul _)).add (k3.const_mul _)
  have hcont : ContinuousOn (fun x : ℝ => -((x : ℂ) * w x)) (Ici 0) :=
    (Complex.continuous_ofReal.continuousOn.mul hc).neg
  have hmeas : AEStronglyMeasurable (fun x : ℝ => -((x : ℂ) * w x)) (ouMeasure a) :=
    ((hcont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi).mono_ac
      (ouMeasure_ac' a)
  have hi : IntegrableOn (fun x : ℝ => ouW a x * ‖-((x : ℂ) * w x)‖ ^ 2) (Ioi 0) := by
    refine Integrable.mono' hmaj ?_ ?_
    · exact ((continuous_ouW a).continuousOn.mul ((hcont.mono Ioi_subset_Ici_self).norm.pow
        2)).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Real.norm_of_nonneg (mul_nonneg (ouW_pos _ _).le (sq_nonneg _))]
      exact hpt x hx
  refine ⟨(memLp_two_iff_integrable_sq_norm hmeas).mpr
    (integrable_ouMeasure_of_integrableOn hi), ?_⟩
  rw [integral_ouMeasure_real]
  rw [integral_ouMeasure_real] at hint
  have hle := setIntegral_mono_on hi hmaj measurableSet_Ioi hpt
  have hsplit : ∫ x in Ioi 0, (ouW a x * ‖w x‖ ^ 2 + 9 * (C₀ * P ^ 2) ^ 2 * g₁ x +
      (C₀ * P ^ 3) ^ 2 * g₃ x) = (∫ x in Ioi 0, ouW a x * ‖w x‖ ^ 2) +
        9 * (C₀ * P ^ 2) ^ 2 * (∫ x in Ioi 0, g₁ x) + (C₀ * P ^ 3) ^ 2 * ∫ x in Ioi 0, g₃ x := by
    have s1 : ∫ x in Ioi 0, (ouW a x * ‖w x‖ ^ 2 + 9 * (C₀ * P ^ 2) ^ 2 * g₁ x +
        (C₀ * P ^ 3) ^ 2 * g₃ x) = (∫ x in Ioi 0, (ouW a x * ‖w x‖ ^ 2 +
          9 * (C₀ * P ^ 2) ^ 2 * g₁ x)) + ∫ x in Ioi 0, (C₀ * P ^ 3) ^ 2 * g₃ x :=
      integral_add (hw2.add (k1.const_mul _)) (k3.const_mul _)
    have s2 : ∫ x in Ioi 0, (ouW a x * ‖w x‖ ^ 2 + 9 * (C₀ * P ^ 2) ^ 2 * g₁ x) =
        (∫ x in Ioi 0, ouW a x * ‖w x‖ ^ 2) + ∫ x in Ioi 0, 9 * (C₀ * P ^ 2) ^ 2 * g₁ x :=
      integral_add hw2 (k1.const_mul _)
    rw [s1, s2, integral_const_mul, integral_const_mul]
  rw [hsplit, l1, l3] at hle
  refine hle.trans ?_
  -- the Gaussian factors against `P`
  have hea : 0 < Real.exp (a / 2) := Real.exp_pos _
  have h4a : 4 * (1 + a) ^ 2 ≤ 16 * a ^ 2 := by nlinarith
  have hPE : P * Real.exp (-(a / 2)) ≤ 16 * a ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hPa (Real.exp_pos (-(a / 2))).le
    have h2 : 4 * (1 + a) ^ 2 * Real.exp (a / 2) * Real.exp (-(a / 2)) = 4 * (1 + a) ^ 2 := by
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    linarith
  have he1 : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
  have he2 : Real.exp 2 ≤ 7.4 := by
    have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [e]
    have := mul_le_mul he1 he1 (Real.exp_pos 1).le (by norm_num)
    linarith
  have heh : Real.exp (1 / 2) ≤ 1.65 := by
    have h1 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by norm_num) ?_
    rw [h1]; linarith
  -- first tail
  have T1 : 9 * (C₀ * P ^ 2) ^ 2 * (∫ x in Ioi 1, ouW a x * (1 + x) ^ (2 * (0 : ℝ))) ≤
      5400 * C₀ ^ 2 * a ^ 2 * P ^ 3 := by
    have h1 : (∫ x in Ioi 1, ouW a x * (1 + x) ^ (2 * (0 : ℝ))) ≤
        37 * Real.exp (-(a / 2)) := by
      refine m1.trans ?_
      have e : Real.exp (-((a - 1) * 1 ^ 2 / 2)) = Real.exp (1 / 2) * Real.exp (-(a / 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [e]
      have h2 : (3 * ((Nat.ceil (2 * (0 : ℝ)))! : ℝ) * Real.exp 2) ≤ 22.2 := by
        have h3 : Nat.ceil (2 * (0 : ℝ)) = 0 := by norm_num
        rw [h3, Nat.factorial_zero]
        push_cast
        linarith
      have h3 : Real.exp (1 / 2) * (3 * ((Nat.ceil (2 * (0 : ℝ)))! : ℝ) * Real.exp 2) ≤
          1.65 * 22.2 := mul_le_mul heh h2 (by positivity) (by norm_num)
      have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-(a / 2))).le
      have h5 := Real.exp_pos (-(a / 2))
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 9 * (C₀ * P ^ 2) ^ 2)
    have h3 := mul_le_mul_of_nonneg_left hPE (by positivity : 0 ≤ 333 * C₀ ^ 2 * P ^ 3)
    have h4 : 0 ≤ C₀ ^ 2 * a ^ 2 * P ^ 3 := by positivity
    calc 9 * (C₀ * P ^ 2) ^ 2 * (∫ x in Ioi 1, ouW a x * (1 + x) ^ (2 * (0 : ℝ))) ≤
        9 * (C₀ * P ^ 2) ^ 2 * (37 * Real.exp (-(a / 2))) := h2
      _ = 333 * C₀ ^ 2 * P ^ 3 * (P * Real.exp (-(a / 2))) := by ring
      _ ≤ 333 * C₀ ^ 2 * P ^ 3 * (16 * a ^ 2) := h3
      _ ≤ 5400 * C₀ ^ 2 * a ^ 2 * P ^ 3 := by linarith
  -- second tail
  have T3 : (C₀ * P ^ 3) ^ 2 * (∫ x in Ioi 3, ouW a x * (1 + x) ^ (2 * (2 : ℝ))) ≤
      31 * 10 ^ 5 * C₀ ^ 2 * a ^ 2 * P ^ 3 := by
    have h1a : 1 + a ≤ Real.exp (a / 2) := by
      have := Real.quadratic_le_exp_of_nonneg (by linarith : 0 ≤ a / 2)
      nlinarith
    have h1 : (∫ x in Ioi 3, ouW a x * (1 + x) ^ (2 * (2 : ℝ))) ≤
        Real.exp (9 / 2) * 532.8 * Real.exp (-(a / 2)) ^ 9 := by
      refine m3.trans ?_
      have e : Real.exp (-((a - 1) * 3 ^ 2 / 2)) = Real.exp (9 / 2) * Real.exp (-(a / 2)) ^ 9 := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
      rw [e]
      have h2 : (3 * ((Nat.ceil (2 * (2 : ℝ)))! : ℝ) * Real.exp 2) ≤ 532.8 := by
        have h3 : Nat.ceil (2 * (2 : ℝ)) = 4 := by
          rw [show (2 * (2 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast]
        rw [h3]
        have h4 : ((4 : ℕ)! : ℝ) = 24 := by norm_num [Nat.factorial]
        rw [h4]
        linarith
      calc Real.exp (9 / 2) * Real.exp (-(a / 2)) ^ 9 *
          (3 * ((Nat.ceil (2 * (2 : ℝ)))! : ℝ) * Real.exp 2) ≤
          Real.exp (9 / 2) * Real.exp (-(a / 2)) ^ 9 * 532.8 :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by ring
    -- `P³e^{−9a/2} ≤ 64`
    have h2 : (P * Real.exp (-(a / 2)) ^ 3) ^ 3 ≤ 4 ^ 3 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 3
      have k1 : (1 + a) * Real.exp (-(a / 2)) ≤ 1 := by
        have := mul_le_mul_of_nonneg_right h1a (Real.exp_pos (-(a / 2))).le
        rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
      have k2 : P * Real.exp (-(a / 2)) ≤ 4 * (1 + a) ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_right hPa (Real.exp_pos (-(a / 2))).le
        rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h1
      calc P * Real.exp (-(a / 2)) ^ 3 = P * Real.exp (-(a / 2)) * Real.exp (-(a / 2)) ^ 2 := by
            ring
        _ ≤ 4 * (1 + a) ^ 2 * Real.exp (-(a / 2)) ^ 2 :=
            mul_le_mul_of_nonneg_right k2 (by positivity)
        _ = 4 * ((1 + a) * Real.exp (-(a / 2))) ^ 2 := by ring
        _ ≤ 4 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) k1) (by norm_num)
        _ = 4 := by norm_num
    have he9 : Real.exp (9 / 2) ≤ 90.2 := by
      have e : Real.exp (9 / 2) = Real.exp 2 * Real.exp 2 * Real.exp (1 / 2) := by
        rw [← Real.exp_add, ← Real.exp_add]; norm_num
      rw [e]
      have h3 : Real.exp 2 ≤ 7.39 := by
        have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        have h4 : Real.exp 1 ≤ 2.7183 := by linarith [Real.exp_one_lt_d9]
        rw [e]
        have := mul_le_mul h4 h4 (Real.exp_pos 1).le (by norm_num)
        linarith
      have h4 := mul_le_mul h3 h3 (Real.exp_pos 2).le (by norm_num)
      have h5 := mul_le_mul h4 heh (Real.exp_pos (1 / 2)).le (by norm_num)
      have h6 : (7.39 : ℝ) * 7.39 * 1.65 ≤ 90.2 := by norm_num
      linarith
    have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (C₀ * P ^ 3))
    have h4 : 1 ≤ a ^ 2 := one_le_pow₀ ha1
    have h5 : 0 ≤ C₀ ^ 2 * P ^ 3 := by positivity
    calc (C₀ * P ^ 3) ^ 2 * (∫ x in Ioi 3, ouW a x * (1 + x) ^ (2 * (2 : ℝ))) ≤
        (C₀ * P ^ 3) ^ 2 * (Real.exp (9 / 2) * 532.8 * Real.exp (-(a / 2)) ^ 9) := h3
      _ = Real.exp (9 / 2) * 532.8 * (C₀ ^ 2 * P ^ 3) * (P * Real.exp (-(a / 2)) ^ 3) ^ 3 := by
          ring
      _ ≤ 90.2 * 532.8 * (C₀ ^ 2 * P ^ 3) * 4 ^ 3 := by
          refine mul_le_mul ?_ h2 (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right he9 (by norm_num)) h5
      _ ≤ 31 * 10 ^ 5 * (C₀ ^ 2 * P ^ 3) := by
          have : (90.2 : ℝ) * 532.8 * 4 ^ 3 ≤ 31 * 10 ^ 5 := by norm_num
          linarith [mul_le_mul_of_nonneg_right this h5]
      _ ≤ 31 * 10 ^ 5 * (a ^ 2 * (C₀ ^ 2 * P ^ 3)) := by
          have := le_mul_of_one_le_left h5 h4
          linarith
      _ = 31 * 10 ^ 5 * C₀ ^ 2 * a ^ 2 * P ^ 3 := by ring
  have h5 : D * P ^ 2 ≤ D * a ^ 2 * P ^ 3 := by
    have h6 : P ^ 2 ≤ P ^ 3 := pow_le_pow_right₀ hP (by norm_num)
    have h7 : P ^ 3 ≤ a ^ 2 * P ^ 3 :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ ha1)
    have := mul_le_mul_of_nonneg_left (h6.trans h7) hD
    linarith
  have h8 : 0 ≤ C₀ ^ 2 * a ^ 2 * P ^ 3 := by positivity
  linarith

lemma norm_toLpOU_sq {a : ℝ} {f : ℝ → ℂ} (h : MemLp f 2 (ouMeasure a)) :
    ‖R10.toLpOU a f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂(ouMeasure a) := by
  rw [norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [R10.toLpOU_coeFn_of_memLp h] with x hx
  rw [hx]

/-- `x ∈ I_M` lies in `[0, 2]` once `M log P + 2 ≤ P`. -/
lemma obsStrip_le_two {P M x : ℝ} (hP : 0 < P) (h : M * Real.log P + 2 ≤ P)
    (hx : x ∈ R10.obsStrip P M) : 0 ≤ x ∧ x ≤ 2 := by
  obtain ⟨h0, h1⟩ := hx
  refine ⟨h0, ?_⟩
  have h2 := (abs_le.mp h1).2
  have h3 := innerC0_bounds.1
  by_contra h4
  rw [not_le] at h4
  have h5 : P * 1 < P * (x - 1) := mul_lt_mul_of_pos_left (by linarith) hP
  linarith

set_option maxHeartbeats 1000000 in
/-- **Lemma `uc8:fastcol`, the consequences, for the constructed family.** With a constant `C` that
depends on `c_L, C_Λ` and the pin weight only: `‖Dφ‖_𝒢 ≤ C a P²` for the prepared norm
`𝒢^{H,J,K}` (`J ≥ 2`, every cut `K ≥ K₀(H)`), `‖φ‖_{Y₀} ≤ CP`, `|ℓφ| ≤ C` and
`|Pℓφ/(λ + P)| ≤ C/P`, `D = −x∂_x`. -/
theorem fastcol_norms_family {cL CΛ : ℝ} (hcL0 : 0 < cL) (hcL1 : cL ≤ 1) (hCΛ : 100 ≤ CΛ)
    {ω : ℝ → ℝ} (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ H J M : ℝ, 0 ≤ H → 2 ≤ J → 0 ≤ M → ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ K ≥ K₀,
      ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν, 1 / 2 ≤ ν → ν < 1 → ∀ D : ProfileCoupledData ν β (refA ν β),
      ∀ (φ : (ouDomain D.ha).prod (ouDomain D.ha)) (lam : ℝ),
        D.linOp φ = (lam : ℂ) • (φ : H2Space (refA ν β)) →
        cL * Dyn.refP ν β ^ 2 ≤ lam → lam ≤ CΛ * Dyn.refP ν β ^ 2 →
        ‖(φ : H2Space (refA ν β)).1‖ ≤ 1 → ‖(φ : H2Space (refA ν β)).2‖ ≤ 1 →
        ∀ (P : ℝ) (Du Dv : ℝ → ℂ), P = Dyn.refP ν β →
          Du = (fun x : ℝ => -((x : ℂ) * ouRepD D.ha (φ : H2Space (refA ν β)).1 x)) →
          Dv = (fun x : ℝ => -((x : ℂ) * ouRepD D.ha (φ : H2Space (refA ν β)).2 x)) →
          MemLp Du 2 (ouMeasure (refA ν β)) ∧ MemLp Dv 2 (ouMeasure (refA ν β)) ∧
          R10.PreparedLow P H J K (C * refA ν β * P ^ 2)
            (R10.toLpOU (refA ν β) Du, R10.toLpOU (refA ν β) Dv) ∧
          R10.y0Norm D.ha D.prof P M (φ : H2Space (refA ν β)) ≤ C * P ∧
          ‖R10.pinX D.ha ω P (profW' ν β) (φ : H2Space (refA ν β))‖ ≤ C ∧
          ‖(P : ℂ) / ((lam : ℂ) + (P : ℂ)) *
            R10.pinX D.ha ω P (profW' ν β) (φ : H2Space (refA ν β))‖ ≤ C / P := by
  obtain ⟨C₀, hC₀1, hB⟩ := fastcol_bounds_family hcL0 hcL1 hCΛ
  obtain ⟨d, hd⟩ : ∃ d, d = |∫ η, ω η * deriv innerTheta η|⁻¹ * ∫ η, |ω η| := ⟨_, rfl⟩
  have hd0 : 0 ≤ d := by
    rw [hd]
    exact mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (integral_nonneg fun _ => abs_nonneg _)
  obtain ⟨C, hC⟩ : ∃ C, C = 5 * CΛ + 2000 * C₀ + 6 * d * C₀ / cL := ⟨_, rfl⟩
  have hdc : 0 ≤ 6 * d * C₀ / cL := by positivity
  have hdc' : 6 * d * C₀ ≤ 6 * d * C₀ / cL := by
    rw [le_div_iff₀ hcL0]
    exact mul_le_of_le_one_right (by positivity) hcL1
  refine ⟨C, by rw [hC]; linarith, fun H J M hH hJ hM => ?_⟩
  obtain ⟨K₀, hK₀, hB'⟩ := hB H hH
  refine ⟨K₀, hK₀, fun K hK => ?_⟩
  obtain ⟨β₁, h₁⟩ := hB' K hK
  obtain ⟨βF, hF⟩ := fastProfile_family (H₁ := 0) (Kc := 300) le_rfl (by norm_num)
  obtain ⟨βC, hCF⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨Ch, -, hHC⟩ := highv4_coefficients_family canonColdFamily hω hωs hd₀ (M := 1) one_pos
  obtain ⟨βh, hh⟩ := hHC (1 / 2) (by norm_num)
  obtain ⟨P₀, hP₀1, hP₀⟩ := exists_log_pow_le (M + 2) 1
  refine ⟨max (max β₁ βF) (max βC (max βh (max P₀ 16))), fun β hβ ν hν1 hν2 D φ lam hφ hl1 hl2
    hn1 hn2 P Du Dv hP hDu hDv => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨hβ1, hβF⟩, hβC, hβh, hβP, hβ16⟩ := hβ
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith
  have F0 := hCF β hβC ν hνI
  have FP := hF β hβF ν hν1 hν2
  obtain ⟨u, hu⟩ : ∃ u, u = ouRep D.ha (φ : H2Space (refA ν β)).1 := ⟨_, rfl⟩
  obtain ⟨u', hu'⟩ : ∃ u', u' = ouRepD D.ha (φ : H2Space (refA ν β)).1 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = ouRep D.ha (φ : H2Space (refA ν β)).2 := ⟨_, rfl⟩
  obtain ⟨v', hv'⟩ : ∃ v', v' = ouRepD D.ha (φ : H2Space (refA ν β)).2 := ⟨_, rfl⟩
  obtain ⟨b1, b2, b3, b4, -, -⟩ := h₁ β hβ1 ν hν1 hν2 D φ lam hφ hl1 hl2 hn1 hn2 P u u' v v' hP
    hu hu' hv hv'
  have hPβ : β ≤ P := by rw [hP]; exact F0.hPβ
  have ha : 50000 ≤ refA ν β := F0.ha
  have hP16 : 16 ≤ P := hβ16.trans hPβ
  have hP0 : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  have hlog1 : 1 ≤ Real.log P := by
    have h1 : Real.exp 1 ≤ P := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have hMP : M * Real.log P + 2 ≤ P := by
    have := hP₀ P (hβP.trans hPβ)
    rw [pow_one] at this
    linarith
  have hPa : P ≤ 4 * (1 + refA ν β) ^ 2 * Real.exp (refA ν β / 2) := by
    have := (Pstar_le_poly (a := refA ν β) (by linarith)).2
    rw [Real.rpow_two] at this
    rw [hP]; exact this
  rw [← hP] at FP hl1 hl2
  have hP2 : 0 ≤ P ^ 2 := sq_nonneg P
  -- the profile of `D`
  have hEb : ∀ x, 0 < x → D.prof.E x ≤ CΛ * P ^ 2 := fun x hx => by
    rw [D.hE_eq]
    exact (FP.hE x hx.le).2.trans (mul_le_mul_of_nonneg_right (by linarith) hP2)
  have hFb : ∀ x, 0 < x → D.prof.F x ≤ CΛ * P ^ 2 := fun x hx => by
    rw [D.hF_eq]
    exact (FP.hF x hx.le).2.trans (mul_le_mul_of_nonneg_right hCΛ hP2)
  have hμ1 : D.prof.μ ≤ 1 := by rw [D.hμ_eq]; exact FP.hμ1
  have hlam0 : 0 < lam := lt_of_lt_of_le (by positivity) hl1
  have hU : coupledOp D.ha hν1 hν2.le D.prof.Vm D.prof.Bm (D.prof.Cm hν0) (D.prof.Rm hν0) φ =
      (lam : ℂ) • (φ : H2Space (refA ν β)) := hφ
  obtain ⟨e1, e2⟩ := fast_energy D.prof D.ha hν1 hν2.le hν0 hμ1 (P := P) (CM := CΛ) (lam := lam)
    FP.haP (by linarith) (by linarith) hEb hFb hlam0.le hl2 φ hU hn1 hn2
  -- the two dilation bounds
  obtain ⟨U1, hU1⟩ : ∃ U1 : ouDomain D.ha, (U1 : Lp ℂ 2 (ouMeasure (refA ν β))) =
      (φ : H2Space (refA ν β)).1 := ⟨⟨_, (Submodule.mem_prod.mp φ.2).1⟩, rfl⟩
  obtain ⟨U2, hU2⟩ : ∃ U2 : ouDomain D.ha, (U2 : Lp ℂ 2 (ouMeasure (refA ν β))) =
      (φ : H2Space (refA ν β)).2 := ⟨⟨_, (Submodule.mem_prod.mp φ.2).2⟩, rfl⟩
  have dil : ∀ (V : ouDomain D.ha) (w Dw : ℝ → ℂ), w = ouRepD D.ha
      (V : Lp ℂ 2 (ouMeasure (refA ν β))) →
      Dw = (fun x : ℝ => -((x : ℂ) * w x)) →
      formNormSq D.ha (V : Lp ℂ 2 (ouMeasure (refA ν β))) ≤ 5 * (CΛ * P ^ 2) →
      (∀ x ∈ Icc (0 : ℝ) 3, ‖w x‖ ≤ C₀ * P ^ 2) →
      (∀ x, 0 ≤ x → ‖w x‖ ≤ C₀ * P ^ 3 * (1 + x)) →
      ContinuousOn Dw (Ici 0) ∧ MemLp Dw 2 (ouMeasure (refA ν β)) ∧
        ‖R10.toLpOU (refA ν β) Dw‖ ≤ C * refA ν β * P ^ 2 / √P := by
    intro V w Dw hw hDw hform h3 hg
    have hwc : ContinuousOn w (Ici 0) := by rw [hw]; exact (ouRep_domain D.ha V).1
    obtain ⟨hL2, hLi⟩ := ouRepD_L2 D.ha V
    rw [← hw] at hL2 hLi
    obtain ⟨m1, m2⟩ := dilation_bound (a := refA ν β) (P := P) (C₀ := C₀) (D := 5 * CΛ)
      (by linarith) hP1 hPa (by linarith) hwc hL2 (by rw [hLi]; linarith) h3 hg
    rw [← hDw] at m1
    refine ⟨by rw [hDw]; exact (Complex.continuous_ofReal.continuousOn.mul hwc).neg, m1, ?_⟩
    have hs0 : 0 < √P := Real.sqrt_pos.mpr hP0
    have hN0 : 0 ≤ C * refA ν β * P ^ 2 / √P := by
      have : 0 ≤ C := by rw [hC]; linarith
      positivity
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) hN0 ?_
    rw [norm_toLpOU_sq m1]
    have m2' : ∫ x, ‖Dw x‖ ^ 2 ∂(ouMeasure (refA ν β)) ≤
        (5 * CΛ + 4 * 10 ^ 6 * C₀ ^ 2) * refA ν β ^ 2 * P ^ 3 := by rw [hDw]; exact m2
    refine m2'.trans ?_
    have hsq : (C * refA ν β * P ^ 2 / √P) ^ 2 = C ^ 2 * (refA ν β ^ 2 * P ^ 3) := by
      rw [div_pow, Real.sq_sqrt hP0.le]
      field_simp
    rw [hsq, mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h5 : (5 * CΛ + 2000 * C₀) ^ 2 ≤ C ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by rw [hC]; linarith) 2
    have h6 : 5 * CΛ ≤ 25 * CΛ ^ 2 := by nlinarith
    have h7 : 0 ≤ CΛ * C₀ := by positivity
    have h8 : (5 * CΛ + 2000 * C₀) ^ 2 = 25 * CΛ ^ 2 + 20000 * (CΛ * C₀) + 4 * 10 ^ 6 * C₀ ^ 2 := by
      ring
    linarith
  obtain ⟨cu, mu, nu⟩ := dil U1 u' Du (by rw [hU1, hu']) (by rw [hDu, hu']) (by rw [hU1]; exact e1)
    (fun x hx => le_trans (le_add_of_nonneg_right (norm_nonneg _)) (b2 x hx))
    (fun x hx => le_trans (le_add_of_nonneg_right (norm_nonneg _)) (b3 x hx))
  obtain ⟨cv, mv, nv⟩ := dil U2 v' Dv (by rw [hU2, hv']) (by rw [hDv, hv']) (by rw [hU2]; exact e2)
    (fun x hx => le_trans (le_add_of_nonneg_left (norm_nonneg _)) (b2 x hx))
    (fun x hx => le_trans (le_add_of_nonneg_left (norm_nonneg _)) (b3 x hx))
  have hCpos : 1 ≤ C := by rw [hC]; linarith
  have hCa : 3 * C₀ ≤ C * refA ν β := by
    have h1 : 3 * C₀ ≤ C := by rw [hC]; linarith
    exact h1.trans (le_mul_of_one_le_right (by linarith) (by linarith))
  have hform : R10.pairFormDomain D.ha (φ : H2Space (refA ν β)) :=
    R10.pairFormDomain.of_ouDomain φ.2
  -- the strip
  have hstrip : ∀ M' : ℝ, M' * Real.log P + 2 ≤ P → ∀ x ∈ R10.obsStrip P M',
      ‖ouRep D.ha (φ : H2Space (refA ν β)).1 x‖ ≤ 3 * C₀ * P ∧
        ‖ouRep D.ha (φ : H2Space (refA ν β)).2 x‖ ≤ 3 * C₀ * P := by
    intro M' hM' x hx
    obtain ⟨hx0, hx2⟩ := obsStrip_le_two hP0 hM' hx
    have h1 := b1 x hx0
    have h2 : C₀ * P * (1 + x) ≤ C₀ * P * 3 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [← hu, ← hv]
    constructor
    · linarith [norm_nonneg (v x)]
    · linarith [norm_nonneg (u x)]
  -- the pin
  have hpin : ‖R10.pinX D.ha ω P (profW' ν β) (φ : H2Space (refA ν β))‖ ≤ 6 * d * C₀ := by
    have hin : ∀ x, |innerC0 + P * (x - 1)| ≤ 1 → 0 < x := by
      intro x hx
      have h1 := (abs_le.mp hx).1
      have h2 := innerC0_bounds.2
      by_contra h3
      rw [not_lt] at h3
      have h4 : P * (x - 1) ≤ P * (-1) := mul_le_mul_of_nonneg_left (by linarith) hP0.le
      linarith
    have hb := R10.pinX_bound_of_stripSup (ha := D.ha) (ω := ω) (w' := profW' ν β) (P := P)
      (M := 1) hP0 hω hωs hin (fun x hx => ⟨(hin x hx).le, by rw [one_mul]; exact hx.trans hlog1⟩)
      hform
    have hss : R10.stripSup D.ha P 1 (φ : H2Space (refA ν β)) ≤ 3 * C₀ * P := by
      refine R10.stripSup_le (by positivity) (hstrip 1 ?_)
      have h1 := hP₀ P (hβP.trans hPβ)
      rw [pow_one] at h1
      have h2 := mul_le_mul_of_nonneg_right (by linarith : 1 ≤ M + 1)
        (by linarith : 0 ≤ Real.log P)
      linarith
    have hden : |R10.pinNormDenom ω P (profW' ν β)|⁻¹ ≤ 2 := by
      obtain ⟨-, -, -, -, h1, -⟩ := hh β hβh ν hνI
      have e : R10.pinNormDenom ω P (profW' ν β) =
          pinRaw ω (Pstar (mZero canonK canonK' β ν).2.2.2.1)
            (fun x => -(x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x) - 2) := by
        rw [hP]
        unfold R10.pinNormDenom pinRaw
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
        have hx0 : (0 : ℝ) ≤ x := le_of_lt hx
        have hw' : profW' ν β x = asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x := by
          unfold profW'; simp only [hx0, ↓reduceIte]
        show ω (innerC0 + Dyn.refP ν β * (x - 1)) * (-(x * profW' ν β x) - 2) = _
        rw [hw']
        rfl
      rw [← e] at h1
      have h2 : 1 / 2 ≤ R10.pinNormDenom ω P (profW' ν β) := by linarith [(abs_le.mp h1).1]
      rw [abs_of_pos (by linarith), inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    refine hb.trans ?_
    have h1 : |R10.pinNormDenom ω P (profW' ν β)|⁻¹ * |∫ η, ω η * deriv innerTheta η|⁻¹ *
        (∫ η, |ω η|) ≤ 2 * d := by
      rw [mul_assoc, ← hd]
      exact mul_le_mul_of_nonneg_right hden hd0
    calc |R10.pinNormDenom ω P (profW' ν β)|⁻¹ * |∫ η, ω η * deriv innerTheta η|⁻¹ *
          (∫ η, |ω η|) / P * R10.stripSup D.ha P 1 (φ : H2Space (refA ν β)) ≤
          2 * d / P * (3 * C₀ * P) :=
            mul_le_mul (div_le_div_of_nonneg_right h1 hP0.le) hss (R10.stripSup_nonneg _ _ _ _)
              (by positivity)
      _ = 6 * d * C₀ := by field_simp; ring
  refine ⟨mu, mv, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨Du, Dv, cu, cv, R10.toLpOU_coeFn_of_memLp mu, R10.toLpOU_coeFn_of_memLp mv,
      fun x hx => ?_, fun x hx0 hx => ?_⟩, nu, nv⟩
    · have h1 := b2 x hx
      have h2 : ∀ z : ℂ, ‖z‖ ≤ C₀ * P ^ 2 → ‖-((x : ℂ) * z)‖ ≤ C * refA ν β * P ^ 2 := by
        intro z hz
        rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1]
        have h3 := mul_le_mul hx.2 hz (norm_nonneg _) (by norm_num)
        have h4 := mul_le_mul_of_nonneg_right hCa hP2
        linarith
      rw [hDu, hDv]
      constructor
      · refine h2 _ ?_
        rw [← hu']; linarith [norm_nonneg (v' x)]
      · refine h2 _ ?_
        rw [← hv']; linarith [norm_nonneg (u' x)]
    · have h1 := b4 x hx
      have h2 : ‖u' x‖ ≤ P ^ (-H) * (1 + x) := by linarith [norm_nonneg (u x)]
      have hPH : 0 < P ^ (-H) := Real.rpow_pos_of_pos hP0 _
      rw [hDu]
      show ‖-((x : ℂ) * ouRepD D.ha (φ : H2Space (refA ν β)).1 x)‖ ≤ _
      rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0, ← hu']
      have h3 : x * ‖u' x‖ ≤ (1 + x) * (P ^ (-H) * (1 + x)) :=
        mul_le_mul (by linarith) h2 (norm_nonneg _) (by linarith)
      have h4 : (1 + x) ^ 2 ≤ (1 + x) ^ J := by
        rw [← Real.rpow_two]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) hJ
      have h5 : 1 ≤ C * refA ν β * P ^ 2 := by
        have h6 : 1 ≤ C * refA ν β := by linarith
        exact h6.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hP1))
      have h6 : P ^ (-H) * (1 + x) ^ 2 ≤ P ^ (-H) * (1 + x) ^ J :=
        mul_le_mul_of_nonneg_left h4 hPH.le
      have h7 : 0 ≤ P ^ (-H) * (1 + x) ^ J :=
        mul_nonneg hPH.le (Real.rpow_nonneg (by linarith) _)
      have h8 : P ^ (-H) * (1 + x) ^ J ≤ C * refA ν β * P ^ 2 * (P ^ (-H) * (1 + x) ^ J) :=
        le_mul_of_one_le_left h7 h5
      linarith
  · have h1 : refA ν β ^ (-(1 / 4 : ℝ)) *
        ‖(D.prof.SE.op : Lp ℂ 2 (ouMeasure (refA ν β)) →L[ℂ] Lp ℂ 2 (ouMeasure (refA ν β)))
          (φ : H2Space (refA ν β)).1‖ ≤ CΛ * P := by
      have h2 : refA ν β ^ (-(1 / 4 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
      have h3 : ‖(D.prof.SE.op : Lp ℂ 2 (ouMeasure (refA ν β)) →L[ℂ]
          Lp ℂ 2 (ouMeasure (refA ν β))) (φ : H2Space (refA ν β)).1‖ ≤ CΛ * P := by
        refine (BurnRows.norm_mult_op_le_of_bound (B := CΛ * P) (by positivity) D.prof.SE
          (fun x hx => ?_) _).trans (mul_le_of_le_one_right (by positivity) hn1)
        show |√(D.prof.E x)| ≤ _
        rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_left (by positivity)]
        refine (hEb x hx).trans ?_
        have h4 : CΛ ≤ CΛ ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
        have := mul_le_mul_of_nonneg_right h4 hP2
        linarith
      calc refA ν β ^ (-(1 / 4 : ℝ)) * _ ≤ 1 * (CΛ * P) :=
            mul_le_mul h2 h3 (norm_nonneg _) zero_le_one
        _ = CΛ * P := one_mul _
    refine (R10.y0Norm_le (by positivity : 0 ≤ 3 * C₀ * P) (hstrip M hMP) h1).trans ?_
    have h2 : 3 * C₀ + CΛ ≤ C := by rw [hC]; linarith
    have := mul_le_mul_of_nonneg_right h2 hP0.le
    linarith
  · refine hpin.trans ?_
    rw [hC]; linarith
  · rw [norm_mul]
    have h1 : ‖(P : ℂ) / ((lam : ℂ) + (P : ℂ))‖ ≤ 1 / (cL * P) := by
      rw [show (P : ℂ) / ((lam : ℂ) + (P : ℂ)) = ((P / (lam + P) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    calc ‖(P : ℂ) / ((lam : ℂ) + (P : ℂ))‖ *
          ‖R10.pinX D.ha ω P (profW' ν β) (φ : H2Space (refA ν β))‖ ≤
          1 / (cL * P) * (6 * d * C₀) := mul_le_mul h1 hpin (norm_nonneg _) (by positivity)
      _ = 6 * d * C₀ / cL / P := by field_simp
      _ ≤ C / P := div_le_div_of_nonneg_right (by rw [hC]; linarith) hP0.le

end ThermoBlowup.FastCol
