/-
# Weighted `C^{1,1}` calculus and exponential-kernel integral operators into `BCF([0, ∞))`

Provides the two abstract integral-operator regularity theorems behind Lemma `hotregv4:Frechet`:
1. `WDeriv`: weighted pointwise `C^{1,1}` calculus on `ball p₀ r` with closure under sums,
   products, reciprocals with lower bounds, square roots with lower bounds, bounded exponentials,
   and composition with scalar `C^{1,1}` functions.
2. `isC1LipAt_back_integral`: for `k` with `WDeriv` of weight `1 + t` and lower bound
   `c_k (1 + t) ≤ k`, and `g` with `WDeriv` of weight `(1 + t)⁻²`, the weighted backward integral
   `Φ(p)(y) = (1 + y) ∫_y^∞ exp(-∫_y^t k(p, u) du) g(p, t) dt`
   is `IsC1LipAt` into `Ici (0 : ℝ) →ᵇ ℝ`.
3. `isC1LipAt_gauss_integral`: for `a, R` `IsC1LipAt` with `a ≥ aStar > 0`, `R ≥ 1`, and a
   reaction family `r` with `WDeriv` of weight `(1 + t)^{-2 + p_*} (1 + log (1 + t))²` (`p_* < 1`),
   the weighted Gaussian temperature integral
   `Ψ(p)(y) = (1 + y)² ∫_0^∞ exp(-a(p) ((R(p) + y) u + u² / 2)) r(p, y + u) du`
   is `IsC1LipAt` into `Ici (0 : ℝ) →ᵇ ℝ`.
-/
import ThermoBlowup.ProfileC1_2
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

open Real Set Filter Topology Metric MeasureTheory intervalIntegral BoundedContinuousFunction
open scoped ContDiff

namespace ThermoBlowup.ProfileC1

/-! ### Elementary scalar inequalities -/

/-- `(1 + u)² e^{-u} ≤ 4` for all `u ≥ 0`. -/
lemma one_add_sq_mul_exp_neg_le_four {u : ℝ} (hu : 0 ≤ u) :
    (1 + u) ^ 2 * exp (-u) ≤ 4 := by
  have h1 : 1 + u + u ^ 2 / 2 ≤ exp u := Real.quadratic_le_exp_of_nonneg hu
  have h2 : (1 + u) ^ 2 ≤ 4 * exp u := by nlinarith
  have h3 := mul_le_mul_of_nonneg_right h2 (exp_pos (-u)).le
  rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one] at h3
  exact h3

/-- `(1 + u) e^{-u} ≤ 2` for all `u ≥ 0`. -/
lemma one_add_mul_exp_neg_le_two {u : ℝ} (_hu : 0 ≤ u) :
    (1 + u) * exp (-u) ≤ 2 := by
  have h1 : 1 + u ≤ exp u := by linarith [add_one_le_exp u]
  have h2 := mul_le_mul_of_nonneg_right h1 (exp_pos (-u)).le
  rw [← exp_add, add_neg_cancel, exp_zero] at h2
  linarith

/-- `|e^{-A} - e^{-B}| ≤ e^{-min A B} |A - B|`. -/
lemma abs_exp_neg_sub_exp_neg_le (A B : ℝ) :
    |exp (-A) - exp (-B)| ≤ exp (-min A B) * |A - B| := by
  have h : ∀ x y : ℝ, x ≤ y → |exp (-x) - exp (-y)| ≤ exp (-x) * |x - y| := by
    intro x y hxy
    have hle : exp (-y) ≤ exp (-x) := exp_le_exp.mpr (by linarith)
    rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
    have h1 : 1 - exp (-(y - x)) ≤ y - x := by
      have := add_one_le_exp (-(y - x))
      linarith
    have h2 : exp (-x) - exp (-y) = exp (-x) * (1 - exp (-(y - x))) := by
      rw [mul_sub, mul_one, ← exp_add]; congr 2; ring
    rw [h2]
    exact mul_le_mul_of_nonneg_left h1 (exp_pos _).le
  rcases le_total A B with hab | hba
  · rw [min_eq_left hab]; exact h A B hab
  · rw [min_eq_right hba, abs_sub_comm (exp (-A)), abs_sub_comm A B]; exact h B A hba

/-- `∫_{t ∈ Ioi y} (1 + t)⁻² dt = (1 + y)⁻¹` for `y ≥ 0`. -/
lemma integrableOn_inv_one_add_sq {y : ℝ} (hy : 0 ≤ y) :
    IntegrableOn (fun t : ℝ => (1 + t) ^ (-2 : ℝ)) (Ioi y) := by
  have h1 : IntegrableOn (fun u : ℝ => u ^ (-2 : ℝ)) (Ioi (1 + y)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) (by linarith)
  have h2 : Integrable ((Ioi (1 + y)).indicator (fun u : ℝ => u ^ (-2 : ℝ))) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr h1
  have h3 := h2.comp_add_left (1 : ℝ)
  have h4 : (fun t : ℝ => (Ioi (1 + y)).indicator (fun u : ℝ => u ^ (-2 : ℝ)) (1 + t)) =
      (Ioi y).indicator (fun t : ℝ => (1 + t) ^ (-2 : ℝ)) := by
    ext t
    by_cases ht : t ∈ Ioi y
    · have ht' : 1 + t ∈ Ioi (1 + y) := by simp only [mem_Ioi] at ht ⊢; linarith
      simp [Set.indicator_of_mem ht, Set.indicator_of_mem ht']
    · have ht' : 1 + t ∉ Ioi (1 + y) := by simp only [mem_Ioi] at ht ⊢; linarith
      simp [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht']
  rw [h4] at h3
  exact (integrable_indicator_iff measurableSet_Ioi).mp h3

lemma integral_inv_one_add_sq {y : ℝ} (hy : 0 ≤ y) :
    ∫ t in Ioi y, 1 / (1 + t) ^ 2 = 1 / (1 + y) := by
  have h1 : IntegrableOn (fun t : ℝ => 1 / (1 + t) ^ 2) (Ioi y) := by
    refine (integrableOn_inv_one_add_sq hy).congr_fun (fun t ht => ?_) measurableSet_Ioi
    have ht0 : 0 < 1 + t := by have : y < t := ht; linarith
    dsimp only
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_natCast,
      one_div]
  have hderiv : ∀ t ∈ Ici y, HasDerivAt (fun s : ℝ => -(1 / (1 + s))) (1 / (1 + t) ^ 2) t := by
    intro t ht
    have ht0 : 0 < 1 + t := by have : y ≤ t := ht; linarith
    have h1' : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add 1
    have h2' : HasDerivAt (fun s : ℝ => (1 + s)⁻¹) (-(1 / (1 + t) ^ 2)) t := by
      convert h1'.inv ht0.ne' using 1; field_simp
    have h3' : HasDerivAt (fun s : ℝ => -(1 / (1 + s))) (1 / (1 + t) ^ 2) t :=
      (h2'.neg.congr_deriv (by ring)).congr_of_eventuallyEq
        (Eventually.of_forall fun s => by simp [one_div])
    exact h3'
  have htend : Tendsto (fun s : ℝ => -(1 / (1 + s))) atTop (𝓝 0) := by
    have hinv : Tendsto (fun s : ℝ => (1 + s)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)
    simpa [one_div] using hinv.neg
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv h1 htend
  simpa using hftc

/-- Continuity of `y ↦ ∫_{t ∈ Ioi y} f t` for `f` integrable on `Ioi 0`. -/
lemma continuousOn_integral_Ioi_of_integrableOn {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi (0 : ℝ))) :
    ContinuousOn (fun y : ℝ => ∫ t in Ioi y, f t) (Ici 0) := by
  have heq : ∀ y ∈ Ici (0 : ℝ),
      (∫ t in Ioi y, f t) = (∫ t in Ioi (0 : ℝ), f t) - ∫ t in (0 : ℝ)..y, f t := by
    intro y hy
    have hhy : 0 ≤ y := hy
    have hunion : Ioi (0 : ℝ) = Ioc 0 y ∪ Ioi y := (Set.Ioc_union_Ioi_eq_Ioi hhy).symm
    have h0y : IntegrableOn f (Ioc 0 y) := hf.mono_set Ioc_subset_Ioi_self
    have hyinf : IntegrableOn f (Ioi y) := hf.mono_set (Ioi_subset_Ioi hhy)
    have hadd : ∫ t in Ioi (0 : ℝ), f t = (∫ t in Ioc 0 y, f t) + ∫ t in Ioi y, f t := by
      rw [hunion]
      exact MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi h0y hyinf
    rw [intervalIntegral.integral_of_le hhy]
    linarith
  refine ContinuousOn.congr (f := fun y => (∫ t in Ioi (0 : ℝ), f t) - ∫ t in (0 : ℝ)..y, f t)
    ?_ heq
  refine continuousOn_const.sub ?_
  intro y₀ hy₀
  have hint : IntegrableOn f (uIcc (0 : ℝ) (y₀ + 1)) := by
    rw [uIcc_of_le (by linarith [mem_Ici.mp hy₀]), IntegrableOn,
      Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    exact hf.mono_set Ioc_subset_Ioi_self
  have hc := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := (0 : ℝ))
    (b := y₀ + 1) hint
  rw [uIcc_of_le (by linarith [mem_Ici.mp hy₀])] at hc
  have hnhds : Icc (0 : ℝ) (y₀ + 1) ∈ 𝓝[Ici (0 : ℝ)] y₀ := by
    rw [mem_nhdsWithin_iff]
    refine ⟨1, one_pos, fun y hy => ⟨hy.2, ?_⟩⟩
    have h1 := hy.1
    rw [mem_ball, Real.dist_eq] at h1
    linarith [(abs_lt.mp h1).2]
  exact (hc y₀ ⟨hy₀, by linarith⟩).mono_of_mem_nhdsWithin hnhds

/-- Moment identity `∫_{u > 0} u^k e^{-c u} du = k! / c^{k+1}` for `c > 0`. -/
lemma integrableOn_pow_mul_exp_neg_mul {c : ℝ} (hc : 0 < c) (k : ℕ) :
    IntegrableOn (fun u : ℝ => u ^ k * exp (-(c * u))) (Ioi (0 : ℝ)) := by
  have h1 := Real.GammaIntegral_convergent (s := (k : ℝ) + 1) (by positivity)
  have h2 : IntegrableOn (fun v : ℝ => v ^ k * exp (-v)) (Ioi (0 : ℝ)) :=
    h1.congr_fun (fun v _ => by simp [Real.rpow_natCast]; ring) measurableSet_Ioi
  have h3 : Integrable ((Ioi (0 : ℝ)).indicator (fun v : ℝ => v ^ k * exp (-v))) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr h2
  have hcomp := h3.comp_mul_left' hc.ne'
  have h4 : (fun u : ℝ => (Ioi (0 : ℝ)).indicator (fun v : ℝ => v ^ k * exp (-v)) (c * u)) =
      (Ioi (0 : ℝ)).indicator (fun u : ℝ => (c * u) ^ k * exp (-(c * u))) := by
    ext u
    by_cases hu : u ∈ Ioi (0 : ℝ)
    · have hu' : c * u ∈ Ioi (0 : ℝ) := mul_pos hc hu
      simp [Set.indicator_of_mem hu, Set.indicator_of_mem hu']
    · have hu' : c * u ∉ Ioi (0 : ℝ) := by
        simp only [mem_Ioi] at hu ⊢; nlinarith
      simp [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu']
  rw [h4] at hcomp
  have h5 : IntegrableOn (fun u : ℝ => (c * u) ^ k * exp (-(c * u))) (Ioi (0 : ℝ)) :=
    (integrable_indicator_iff measurableSet_Ioi).mp hcomp
  have hconst : IntegrableOn (fun u : ℝ => (c ^ k)⁻¹ * ((c * u) ^ k * exp (-(c * u)))) (Ioi (0 : ℝ)) :=
    h5.const_mul (c ^ k)⁻¹
  refine hconst.congr_fun (fun u _ => ?_) measurableSet_Ioi
  dsimp only
  rw [mul_pow]
  field_simp [hc.ne']

lemma integral_pow_mul_exp_neg_mul {c : ℝ} (hc : 0 < c) (k : ℕ) :
    ∫ u in Ioi (0 : ℝ), u ^ k * exp (-(c * u)) = (k.factorial : ℝ) / c ^ (k + 1) := by
  have hgam : ∫ v in Ioi (0 : ℝ), v ^ k * exp (-v) = (k.factorial : ℝ) := by
    have h := Real.Gamma_eq_integral (s := (k : ℝ) + 1) (by positivity)
    rw [Real.Gamma_nat_eq_factorial] at h
    rw [h]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    simp [Real.rpow_natCast]; ring
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi (fun v : ℝ => v ^ k * exp (-v)) 0 hc
  simp only [mul_zero] at hsub
  rw [hgam] at hsub
  have heq : (fun u : ℝ => (c * u) ^ k * exp (-(c * u))) =
      fun u => c ^ k * (u ^ k * exp (-(c * u))) := by
    ext u; rw [mul_pow]; ring
  rw [heq, MeasureTheory.integral_const_mul] at hsub
  have hc0 : c ^ k ≠ 0 := pow_ne_zero k hc.ne'
  rw [eq_div_iff (pow_ne_zero (k + 1) hc.ne'), pow_succ]
  have hmul : c * (c ^ k * ∫ u in Ioi (0 : ℝ), u ^ k * exp (-(c * u))) = (k.factorial : ℝ) := by
    have := congrArg (fun z => c * z) hsub
    have hne : c ≠ 0 := hc.ne'
    simpa [mul_assoc, hne] using this
  linarith

/-! ### Weighted `C^{1,1}` calculus `WDeriv` -/

section WDeriv

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Weighted pointwise `C^{1,1}` regularity of a family `φ : X → ℝ → ℝ` on `ball p₀ r` with
nonnegative weight `W : ℝ → ℝ` on `[0, ∞)`. -/
structure WDeriv (p₀ : X) (r : ℝ) (φ : X → ℝ → ℝ) (Dφ : X → X → ℝ → ℝ) (W : ℝ → ℝ) : Prop where
  hr : 0 < r
  hW : ∀ t ≥ (0 : ℝ), 0 ≤ W t
  hlin : ∀ p ∈ ball p₀ r, ∀ t ≥ (0 : ℝ), IsLinearMap ℝ (fun h => Dφ p h t)
  hseg : ∀ p ∈ ball p₀ r, ∀ h : X, (∀ s ∈ Icc (0 : ℝ) 1, p + s • h ∈ ball p₀ r) →
    ∀ t ≥ (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun τ : ℝ => φ (p + τ • h) t) (Dφ (p + s • h) h t) s
  hbd : ∃ M₀ M₁ M₂ : ℝ, 0 ≤ M₀ ∧ 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
    (∀ p ∈ ball p₀ r, ∀ t ≥ (0 : ℝ), |φ p t| ≤ M₀ * W t) ∧
    (∀ p ∈ ball p₀ r, ∀ h : X, ∀ t ≥ (0 : ℝ), |Dφ p h t| ≤ M₁ * W t * ‖h‖) ∧
    (∀ p₁ ∈ ball p₀ r, ∀ p₂ ∈ ball p₀ r, ∀ h : X, ∀ t ≥ (0 : ℝ),
      |Dφ p₁ h t - Dφ p₂ h t| ≤ M₂ * W t * ‖p₁ - p₂‖ * ‖h‖)

/-- Lipschitz bound on `φ` itself along segments in `ball p₀ r` (from `WDeriv`). -/
lemma WDeriv.lip {p₀ : X} {r : ℝ} {φ : X → ℝ → ℝ} {Dφ : X → X → ℝ → ℝ} {W : ℝ → ℝ}
    (h : WDeriv p₀ r φ Dφ W) :
    ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ p₁ ∈ ball p₀ r, ∀ p₂ ∈ ball p₀ r, ∀ t ≥ (0 : ℝ),
      |φ p₁ t - φ p₂ t| ≤ M₁ * W t * ‖p₁ - p₂‖ := by
  obtain ⟨_, M₁, _, _, hM₁, _, _, hD1, _⟩ := h.hbd
  refine ⟨M₁, hM₁, fun p₁ hp₁ p₂ hp₂ t ht => ?_⟩
  let v : X := p₁ - p₂
  have hseg_mem : ∀ s ∈ Icc (0 : ℝ) 1, p₂ + s • v ∈ ball p₀ r := by
    intro s hs
    have hconv := (convex_ball p₀ r) hp₂ hp₁ (sub_nonneg.mpr hs.2) hs.1 (by ring)
    have heq : (1 - s) • p₂ + s • p₁ = p₂ + s • v := by
      simp only [v, sub_smul, one_smul, smul_sub]; abel
    rwa [heq] at hconv
  have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => φ (p₂ + s • v) t) (f' := fun s => Dφ (p₂ + s • v) v t)
    (C := M₁ * W t * ‖v‖)
    (fun s hs => (h.hseg p₂ hp₂ v hseg_mem t ht s hs).hasDerivWithinAt)
    (fun s hs => by
      rw [Real.norm_eq_abs]; exact hD1 (p₂ + s • v) (hseg_mem s hs) v t ht)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simp only [one_smul, zero_smul, add_zero, sub_zero, Real.norm_eq_abs, abs_one, mul_one, v,
    add_sub_cancel] at hmv
  exact hmv

lemma WDeriv.shrink {p₀ : X} {r r' : ℝ} {φ : X → ℝ → ℝ} {Dφ : X → X → ℝ → ℝ} {W : ℝ → ℝ}
    (h : WDeriv p₀ r φ Dφ W) (hr' : 0 < r') (hle : r' ≤ r) : WDeriv p₀ r' φ Dφ W := by
  have hsub : ball p₀ r' ⊆ ball p₀ r := ball_subset_ball hle
  obtain ⟨M₀, M₁, M₂, h0, h1, h2, b0, b1, b2⟩ := h.hbd
  exact ⟨hr', h.hW, fun p hp => h.hlin p (hsub hp),
    fun p hp h' hs => h.hseg p (hsub hp) h' (fun s hsm => hsub (hs s hsm)),
    ⟨M₀, M₁, M₂, h0, h1, h2, fun p hp => b0 p (hsub hp), fun p hp => b1 p (hsub hp),
      fun p₁ hp₁ p₂ hp₂ => b2 p₁ (hsub hp₁) p₂ (hsub hp₂)⟩⟩

lemma WDeriv.mono_weight {p₀ : X} {r : ℝ} {φ : X → ℝ → ℝ} {Dφ : X → X → ℝ → ℝ} {W W' : ℝ → ℝ}
    (h : WDeriv p₀ r φ Dφ W) (hW' : ∀ t ≥ (0 : ℝ), 0 ≤ W' t) {C : ℝ} (hC : 0 ≤ C)
    (hWW' : ∀ t ≥ (0 : ℝ), W t ≤ C * W' t) : WDeriv p₀ r φ Dφ W' := by
  obtain ⟨M₀, M₁, M₂, h0, h1, h2, b0, b1, b2⟩ := h.hbd
  refine ⟨h.hr, hW', h.hlin, h.hseg, ⟨M₀ * C, M₁ * C, M₂ * C, by positivity, by positivity,
    by positivity, ?_, ?_, ?_⟩⟩
  · intro p hp t ht
    calc |φ p t| ≤ M₀ * W t := b0 p hp t ht
      _ ≤ M₀ * (C * W' t) := mul_le_mul_of_nonneg_left (hWW' t ht) h0
      _ = M₀ * C * W' t := by ring
  · intro p hp v t ht
    calc |Dφ p v t| ≤ M₁ * W t * ‖v‖ := b1 p hp v t ht
      _ ≤ M₁ * (C * W' t) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hWW' t ht) h1) (norm_nonneg _)
      _ = M₁ * C * W' t * ‖v‖ := by ring
  · intro p₁ hp₁ p₂ hp₂ v t ht
    calc |Dφ p₁ v t - Dφ p₂ v t| ≤ M₂ * W t * ‖p₁ - p₂‖ * ‖v‖ := b2 p₁ hp₁ p₂ hp₂ v t ht
      _ ≤ M₂ * (C * W' t) * ‖p₁ - p₂‖ * ‖v‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hWW' t ht) h2) (norm_nonneg _))
            (norm_nonneg _)
      _ = M₂ * C * W' t * ‖p₁ - p₂‖ * ‖v‖ := by ring

lemma WDeriv.const_t (p₀ : X) {r : ℝ} (hr : 0 < r) (g : ℝ → ℝ) (W : ℝ → ℝ)
    (hW : ∀ t ≥ (0 : ℝ), 0 ≤ W t) {C : ℝ} (hC : 0 ≤ C) (hg : ∀ t ≥ (0 : ℝ), |g t| ≤ C * W t) :
    WDeriv p₀ r (fun _ t => g t) (fun _ _ _ => 0) W :=
  ⟨hr, hW, fun _ _ _ _ => ⟨fun _ _ => by simp, fun _ _ => by simp⟩,
    fun _ _ _ _ t _ s _ => hasDerivAt_const s (g t),
    ⟨C, 0, 0, hC, le_rfl, le_rfl, fun _ _ t ht => hg t ht, fun _ _ _ _ _ => by simp,
      fun _ _ _ _ _ _ _ => by simp⟩⟩

lemma WDeriv.of_linear (p₀ : X) {r : ℝ} (hr : 0 < r) (L : X → ℝ → ℝ) (W : ℝ → ℝ)
    (hW : ∀ t ≥ (0 : ℝ), 0 ≤ W t)
    (hlin : ∀ t ≥ (0 : ℝ), IsLinearMap ℝ (fun x => L x t))
    {C : ℝ} (hC : 0 ≤ C) (hbd : ∀ x : X, ∀ t ≥ (0 : ℝ), |L x t| ≤ C * W t * ‖x‖) :
    WDeriv p₀ r L (fun _ h t => L h t) W := by
  refine ⟨hr, hW, fun _ _ t ht => hlin t ht, fun p _ h _ t ht s _ => ?_,
    ⟨C * (‖p₀‖ + r), C, 0, by positivity, hC, le_rfl, ?_, fun _ _ v t ht => hbd v t ht,
      fun _ _ _ _ _ _ _ => by simp⟩⟩
  · have hfun : (fun τ : ℝ => L (p + τ • h) t) = fun τ => L p t + τ * L h t := by
      ext τ; rw [(hlin t ht).map_add, (hlin t ht).map_smul]; simp
    rw [hfun]
    simpa using ((hasDerivAt_id s).mul_const (L h t)).const_add (L p t)
  · intro p hp t ht
    have hpn : ‖p‖ ≤ ‖p₀‖ + r := by
      have h1 : ‖p - p₀‖ < r := by rw [← dist_eq_norm]; exact mem_ball.mp hp
      have h2 : ‖p‖ ≤ ‖p - p₀‖ + ‖p₀‖ := by simpa [sub_add_cancel] using norm_add_le (p - p₀) p₀
      linarith
    calc |L p t| ≤ C * W t * ‖p‖ := hbd p t ht
      _ ≤ C * W t * (‖p₀‖ + r) := mul_le_mul_of_nonneg_left hpn (mul_nonneg hC (hW t ht))
      _ = C * (‖p₀‖ + r) * W t := by ring

lemma WDeriv.of_isC1LipAt {f : X → ℝ} {p₀ : X} (hf : IsC1LipAt f p₀) :
    ∃ r > 0, WDeriv p₀ r (fun p _ => f p) (fun p h _ => fderiv ℝ f p h) (fun _ => 1) := by
  obtain ⟨r, hr, L, hd, hlip⟩ := hf
  have hB : ∃ M₀ M₁ : ℝ, 0 ≤ M₀ ∧ 0 ≤ M₁ ∧
      (∀ p ∈ ball p₀ r, |f p| ≤ M₀) ∧ (∀ p ∈ ball p₀ r, ‖fderiv ℝ f p‖ ≤ M₁) := by
    set M₁ := ‖fderiv ℝ f p₀‖ + (L : ℝ) * r
    have hM₁ : 0 ≤ M₁ := by positivity
    have h1 : ∀ p ∈ ball p₀ r, ‖fderiv ℝ f p‖ ≤ M₁ := by
      intro p hp
      have hlt : ‖p - p₀‖ < r := by rw [← dist_eq_norm]; exact mem_ball.mp hp
      have hd' := hlip.dist_le_mul p hp p₀ (mem_ball_self hr)
      rw [dist_eq_norm, dist_eq_norm] at hd'
      have htri : ‖fderiv ℝ f p‖ ≤ ‖fderiv ℝ f p - fderiv ℝ f p₀‖ + ‖fderiv ℝ f p₀‖ := by
        simpa [sub_add_cancel] using norm_add_le (fderiv ℝ f p - fderiv ℝ f p₀) (fderiv ℝ f p₀)
      nlinarith [L.coe_nonneg]
    set M₀ := |f p₀| + M₁ * r
    have hM₀ : 0 ≤ M₀ := by positivity
    have h0 : ∀ p ∈ ball p₀ r, |f p| ≤ M₀ := by
      intro p hp
      have hmv := (convex_ball p₀ r).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun x hx => (hd x hx).hasFDerivAt.hasFDerivWithinAt) h1 (mem_ball_self hr) hp
      rw [Real.norm_eq_abs] at hmv
      have hlt : ‖p - p₀‖ < r := by rw [← dist_eq_norm]; exact mem_ball.mp hp
      have htri : |f p| ≤ |f p - f p₀| + |f p₀| := by
        simpa [sub_add_cancel] using abs_add_le (f p - f p₀) (f p₀)
      nlinarith
    exact ⟨M₀, M₁, hM₀, hM₁, h0, h1⟩
  obtain ⟨M₀, M₁, hM₀, hM₁, h0, h1⟩ := hB
  refine ⟨r, hr, hr, fun _ _ => zero_le_one,
    fun p _ _ _ => ⟨fun x y => map_add _ x y, fun c x => map_smul _ c x⟩, ?_,
    ⟨M₀, M₁, (L : ℝ), hM₀, hM₁, L.coe_nonneg, ?_, ?_, ?_⟩⟩
  · intro p _ h hs _ _ s hsm
    have hpath : HasDerivAt (fun τ : ℝ => p + τ • h) h s := by
      simpa using ((hasDerivAt_id s).smul_const h).const_add p
    exact ((hd (p + s • h) (hs s hsm)).hasFDerivAt.comp_hasDerivAt s hpath)
  · intro p hp _ _; simpa using h0 p hp
  · intro p hp v _ _
    simpa [Real.norm_eq_abs] using (ContinuousLinearMap.le_opNorm (fderiv ℝ f p) v).trans
      (mul_le_mul_of_nonneg_right (h1 p hp) (norm_nonneg v))
  · intro p₁ hp₁ p₂ hp₂ v _ _
    have hdl := hlip.dist_le_mul p₁ hp₁ p₂ hp₂
    rw [dist_eq_norm, dist_eq_norm] at hdl
    have hle := ContinuousLinearMap.le_opNorm (fderiv ℝ f p₁ - fderiv ℝ f p₂) v
    simp only [sub_apply, Real.norm_eq_abs] at hle
    simpa [mul_one] using hle.trans (mul_le_mul_of_nonneg_right hdl (norm_nonneg v))

lemma WDeriv.add {p₀ : X} {r : ℝ} {φ₁ φ₂ : X → ℝ → ℝ} {Dφ₁ Dφ₂ : X → X → ℝ → ℝ} {W : ℝ → ℝ}
    (h₁ : WDeriv p₀ r φ₁ Dφ₁ W) (h₂ : WDeriv p₀ r φ₂ Dφ₂ W) :
    WDeriv p₀ r (fun p t => φ₁ p t + φ₂ p t) (fun p h t => Dφ₁ p h t + Dφ₂ p h t) W := by
  obtain ⟨M₀, M₁, M₂, hM₀, hM₁, hM₂, b0, b1, b2⟩ := h₁.hbd
  obtain ⟨N₀, N₁, N₂, hN₀, hN₁, hN₂, c0, c1, c2⟩ := h₂.hbd
  refine ⟨h₁.hr, h₁.hW, fun p hp t ht =>
    ⟨fun x y => by rw [(h₁.hlin p hp t ht).map_add, (h₂.hlin p hp t ht).map_add]; ring,
     fun c x => by rw [(h₁.hlin p hp t ht).map_smul, (h₂.hlin p hp t ht).map_smul]; simp; ring⟩,
    fun p hp v hs t ht s hsm => (h₁.hseg p hp v hs t ht s hsm).add (h₂.hseg p hp v hs t ht s hsm),
    ⟨M₀ + N₀, M₁ + N₁, M₂ + N₂, by positivity, by positivity, by positivity, ?_, ?_, ?_⟩⟩
  · intro p hp t ht
    calc |φ₁ p t + φ₂ p t| ≤ |φ₁ p t| + |φ₂ p t| := abs_add_le _ _
      _ ≤ M₀ * W t + N₀ * W t := add_le_add (b0 p hp t ht) (c0 p hp t ht)
      _ = (M₀ + N₀) * W t := by ring
  · intro p hp v t ht
    calc |Dφ₁ p v t + Dφ₂ p v t| ≤ |Dφ₁ p v t| + |Dφ₂ p v t| := abs_add_le _ _
      _ ≤ M₁ * W t * ‖v‖ + N₁ * W t * ‖v‖ := add_le_add (b1 p hp v t ht) (c1 p hp v t ht)
      _ = (M₁ + N₁) * W t * ‖v‖ := by ring
  · intro p₁ hp₁ p₂ hp₂ v t ht
    have hsp : (Dφ₁ p₁ v t + Dφ₂ p₁ v t) - (Dφ₁ p₂ v t + Dφ₂ p₂ v t) =
        (Dφ₁ p₁ v t - Dφ₁ p₂ v t) + (Dφ₂ p₁ v t - Dφ₂ p₂ v t) := by ring
    rw [hsp]
    calc |(Dφ₁ p₁ v t - Dφ₁ p₂ v t) + (Dφ₂ p₁ v t - Dφ₂ p₂ v t)|
        ≤ |Dφ₁ p₁ v t - Dφ₁ p₂ v t| + |Dφ₂ p₁ v t - Dφ₂ p₂ v t| := abs_add_le _ _
      _ ≤ M₂ * W t * ‖p₁ - p₂‖ * ‖v‖ + N₂ * W t * ‖p₁ - p₂‖ * ‖v‖ :=
          add_le_add (b2 p₁ hp₁ p₂ hp₂ v t ht) (c2 p₁ hp₁ p₂ hp₂ v t ht)
      _ = (M₂ + N₂) * W t * ‖p₁ - p₂‖ * ‖v‖ := by ring

lemma WDeriv.const_mul {p₀ : X} {r : ℝ} {φ : X → ℝ → ℝ} {Dφ : X → X → ℝ → ℝ} {W : ℝ → ℝ}
    (c : ℝ) (h : WDeriv p₀ r φ Dφ W) :
    WDeriv p₀ r (fun p t => c * φ p t) (fun p h t => c * Dφ p h t) W := by
  obtain ⟨M₀, M₁, M₂, hM₀, hM₁, hM₂, b0, b1, b2⟩ := h.hbd
  refine ⟨h.hr, h.hW, fun p hp t ht =>
    ⟨fun x y => by rw [(h.hlin p hp t ht).map_add]; ring,
     fun a x => by rw [(h.hlin p hp t ht).map_smul]; simp; ring⟩,
    fun p hp v hs t ht s hsm => (h.hseg p hp v hs t ht s hsm).const_mul c,
    ⟨|c| * M₀, |c| * M₁, |c| * M₂, by positivity, by positivity, by positivity, ?_, ?_, ?_⟩⟩
  · intro p hp t ht
    rw [abs_mul]; calc |c| * |φ p t| ≤ |c| * (M₀ * W t) := mul_le_mul_of_nonneg_left (b0 p hp t ht) (abs_nonneg _)
      _ = |c| * M₀ * W t := by ring
  · intro p hp v t ht
    rw [abs_mul]; calc |c| * |Dφ p v t| ≤ |c| * (M₁ * W t * ‖v‖) :=
        mul_le_mul_of_nonneg_left (b1 p hp v t ht) (abs_nonneg _)
      _ = |c| * M₁ * W t * ‖v‖ := by ring
  · intro p₁ hp₁ p₂ hp₂ v t ht
    rw [← mul_sub, abs_mul]
    calc |c| * |Dφ p₁ v t - Dφ p₂ v t| ≤ |c| * (M₂ * W t * ‖p₁ - p₂‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (b2 p₁ hp₁ p₂ hp₂ v t ht) (abs_nonneg _)
      _ = |c| * M₂ * W t * ‖p₁ - p₂‖ * ‖v‖ := by ring

lemma WDeriv.neg {p₀ : X} {r : ℝ} {φ : X → ℝ → ℝ} {Dφ : X → X → ℝ → ℝ} {W : ℝ → ℝ}
    (h : WDeriv p₀ r φ Dφ W) :
    WDeriv p₀ r (fun p t => -φ p t) (fun p h t => -Dφ p h t) W := by
  simpa using h.const_mul (-1)

lemma WDeriv.sub {p₀ : X} {r : ℝ} {φ₁ φ₂ : X → ℝ → ℝ} {Dφ₁ Dφ₂ : X → X → ℝ → ℝ} {W : ℝ → ℝ}
    (h₁ : WDeriv p₀ r φ₁ Dφ₁ W) (h₂ : WDeriv p₀ r φ₂ Dφ₂ W) :
    WDeriv p₀ r (fun p t => φ₁ p t - φ₂ p t) (fun p h t => Dφ₁ p h t - Dφ₂ p h t) W := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

/-- Product rule for weighted `C^{1,1}` families: weight `W₁ * W₂`. -/
lemma WDeriv.mul {p₀ : X} {r : ℝ} {φ₁ φ₂ : X → ℝ → ℝ} {Dφ₁ Dφ₂ : X → X → ℝ → ℝ} {W₁ W₂ : ℝ → ℝ}
    (h₁ : WDeriv p₀ r φ₁ Dφ₁ W₁) (h₂ : WDeriv p₀ r φ₂ Dφ₂ W₂) :
    WDeriv p₀ r (fun p t => φ₁ p t * φ₂ p t)
      (fun p h t => Dφ₁ p h t * φ₂ p t + φ₁ p t * Dφ₂ p h t) (fun t => W₁ t * W₂ t) := by
  obtain ⟨M₀, M₁, M₂, hM₀, hM₁, hM₂, b0, b1, b2⟩ := h₁.hbd
  obtain ⟨N₀, N₁, N₂, hN₀, hN₁, hN₂, c0, c1, c2⟩ := h₂.hbd
  obtain ⟨L₁, hL₁, hlip₁⟩ := h₁.lip
  obtain ⟨L₂, hL₂, hlip₂⟩ := h₂.lip
  refine ⟨h₁.hr, fun t ht => mul_nonneg (h₁.hW t ht) (h₂.hW t ht),
    fun p hp t ht =>
      ⟨fun x y => by rw [(h₁.hlin p hp t ht).map_add, (h₂.hlin p hp t ht).map_add]; ring,
       fun a x => by rw [(h₁.hlin p hp t ht).map_smul, (h₂.hlin p hp t ht).map_smul]; simp; ring⟩,
    fun p hp v hs t ht s hsm =>
      (h₁.hseg p hp v hs t ht s hsm).mul (h₂.hseg p hp v hs t ht s hsm),
    ⟨M₀ * N₀, M₁ * N₀ + M₀ * N₁, M₂ * N₀ + M₁ * L₂ + L₁ * N₁ + M₀ * N₂,
      by positivity, by positivity, by positivity, ?_, ?_, ?_⟩⟩
  · intro p hp t ht
    rw [abs_mul]
    calc |φ₁ p t| * |φ₂ p t| ≤ (M₀ * W₁ t) * (N₀ * W₂ t) :=
          mul_le_mul (b0 p hp t ht) (c0 p hp t ht) (abs_nonneg _) (mul_nonneg hM₀ (h₁.hW t ht))
      _ = M₀ * N₀ * (W₁ t * W₂ t) := by ring
  · intro p hp v t ht
    have hW1 := h₁.hW t ht
    have hW2 := h₂.hW t ht
    have t1 : |Dφ₁ p v t * φ₂ p t| ≤ M₁ * N₀ * (W₁ t * W₂ t) * ‖v‖ := by
      rw [abs_mul]
      calc |Dφ₁ p v t| * |φ₂ p t| ≤ (M₁ * W₁ t * ‖v‖) * (N₀ * W₂ t) :=
            mul_le_mul (b1 p hp v t ht) (c0 p hp t ht) (abs_nonneg _) (by positivity)
        _ = M₁ * N₀ * (W₁ t * W₂ t) * ‖v‖ := by ring
    have t2 : |φ₁ p t * Dφ₂ p v t| ≤ M₀ * N₁ * (W₁ t * W₂ t) * ‖v‖ := by
      rw [abs_mul]
      calc |φ₁ p t| * |Dφ₂ p v t| ≤ (M₀ * W₁ t) * (N₁ * W₂ t * ‖v‖) :=
            mul_le_mul (b0 p hp t ht) (c1 p hp v t ht) (abs_nonneg _) (by positivity)
        _ = M₀ * N₁ * (W₁ t * W₂ t) * ‖v‖ := by ring
    calc |Dφ₁ p v t * φ₂ p t + φ₁ p t * Dφ₂ p v t|
        ≤ |Dφ₁ p v t * φ₂ p t| + |φ₁ p t * Dφ₂ p v t| := abs_add_le _ _
      _ ≤ M₁ * N₀ * (W₁ t * W₂ t) * ‖v‖ + M₀ * N₁ * (W₁ t * W₂ t) * ‖v‖ := add_le_add t1 t2
      _ = (M₁ * N₀ + M₀ * N₁) * (W₁ t * W₂ t) * ‖v‖ := by ring
  · intro p₁ hp₁ p₂ hp₂ v t ht
    have hW1 := h₁.hW t ht
    have hW2 := h₂.hW t ht
    have hsp : (Dφ₁ p₁ v t * φ₂ p₁ t + φ₁ p₁ t * Dφ₂ p₁ v t) -
        (Dφ₁ p₂ v t * φ₂ p₂ t + φ₁ p₂ t * Dφ₂ p₂ v t) =
        (Dφ₁ p₁ v t - Dφ₁ p₂ v t) * φ₂ p₁ t + Dφ₁ p₂ v t * (φ₂ p₁ t - φ₂ p₂ t) +
        (φ₁ p₁ t - φ₁ p₂ t) * Dφ₂ p₁ v t + φ₁ p₂ t * (Dφ₂ p₁ v t - Dφ₂ p₂ v t) := by ring
    rw [hsp]
    have t1 : |(Dφ₁ p₁ v t - Dφ₁ p₂ v t) * φ₂ p₁ t| ≤ M₂ * N₀ * (W₁ t * W₂ t) * ‖p₁ - p₂‖ * ‖v‖ := by
      rw [abs_mul]
      calc |Dφ₁ p₁ v t - Dφ₁ p₂ v t| * |φ₂ p₁ t|
          ≤ (M₂ * W₁ t * ‖p₁ - p₂‖ * ‖v‖) * (N₀ * W₂ t) :=
            mul_le_mul (b2 p₁ hp₁ p₂ hp₂ v t ht) (c0 p₁ hp₁ t ht) (abs_nonneg _) (by positivity)
        _ = M₂ * N₀ * (W₁ t * W₂ t) * ‖p₁ - p₂‖ * ‖v‖ := by ring
    have t2 : |Dφ₁ p₂ v t * (φ₂ p₁ t - φ₂ p₂ t)| ≤ M₁ * L₂ * (W₁ t * W₂ t) * ‖p₁ - p₂‖ * ‖v‖ := by
      rw [abs_mul]
      calc |Dφ₁ p₂ v t| * |φ₂ p₁ t - φ₂ p₂ t|
          ≤ (M₁ * W₁ t * ‖v‖) * (L₂ * W₂ t * ‖p₁ - p₂‖) :=
            mul_le_mul (b1 p₂ hp₂ v t ht) (hlip₂ p₁ hp₁ p₂ hp₂ t ht) (abs_nonneg _) (by positivity)
        _ = M₁ * L₂ * (W₁ t * W₂ t) * ‖p₁ - p₂‖ * ‖v‖ := by ring
    have t3 : |(φ₁ p₁ t - φ₁ p₂ t) * Dφ₂ p₁ v t| ≤ L₁ * N₁ * (W₁ t * W₂ t) * ‖p₁ - p₂‖ * ‖v‖ := by
      rw [abs_mul]
      calc |φ₁ p₁ t - φ₁ p₂ t| * |Dφ₂ p₁ v t|
          ≤ (L₁ * W₁ t * ‖p₁ - p₂‖) * (N₁ * W₂ t * ‖v‖) :=
            mul_le_mul (hlip₁ p₁ hp₁ p₂ hp₂ t ht) (c1 p₁ hp₁ v t ht) (abs_nonneg _) (by positivity)
        _ = L₁ * N₁ * (W₁ t * W₂ t) * ‖p₁ - p₂‖ * ‖v‖ := by ring
    have t4 : |φ₁ p₂ t * (Dφ₂ p₁ v t - Dφ₂ p₂ v t)| ≤ M₀ * N₂ * (W₁ t * W₂ t) * ‖p₁ - p₂‖ * ‖v‖ := by
      rw [abs_mul]
      calc |φ₁ p₂ t| * |Dφ₂ p₁ v t - Dφ₂ p₂ v t|
          ≤ (M₀ * W₁ t) * (N₂ * W₂ t * ‖p₁ - p₂‖ * ‖v‖) :=
            mul_le_mul (b0 p₂ hp₂ t ht) (c2 p₁ hp₁ p₂ hp₂ v t ht) (abs_nonneg _) (by positivity)
        _ = M₀ * N₂ * (W₁ t * W₂ t) * ‖p₁ - p₂‖ * ‖v‖ := by ring
    have htri := abs_add_le
      ((Dφ₁ p₁ v t - Dφ₁ p₂ v t) * φ₂ p₁ t + Dφ₁ p₂ v t * (φ₂ p₁ t - φ₂ p₂ t) +
        (φ₁ p₁ t - φ₁ p₂ t) * Dφ₂ p₁ v t)
      (φ₁ p₂ t * (Dφ₂ p₁ v t - Dφ₂ p₂ v t))
    have htri2 := abs_add_le
      ((Dφ₁ p₁ v t - Dφ₁ p₂ v t) * φ₂ p₁ t + Dφ₁ p₂ v t * (φ₂ p₁ t - φ₂ p₂ t))
      ((φ₁ p₁ t - φ₁ p₂ t) * Dφ₂ p₁ v t)
    have htri3 := abs_add_le
      ((Dφ₁ p₁ v t - Dφ₁ p₂ v t) * φ₂ p₁ t) (Dφ₁ p₂ v t * (φ₂ p₁ t - φ₂ p₂ t))
    linarith

/-- Reciprocal rule for a positive weighted `C^{1,1}` family with lower bound `c W t ≤ φ p t`. -/
lemma WDeriv.inv_of_lower {p₀ : X} {r : ℝ} {φ : X → ℝ → ℝ} {Dφ : X → X → ℝ → ℝ} {W : ℝ → ℝ}
    (h : WDeriv p₀ r φ Dφ W) (hWpos : ∀ t ≥ (0 : ℝ), 0 < W t)
    {c : ℝ} (hc : 0 < c) (hlow : ∀ p ∈ ball p₀ r, ∀ t ≥ (0 : ℝ), c * W t ≤ φ p t) :
    WDeriv p₀ r (fun p t => (φ p t)⁻¹) (fun p h t => -Dφ p h t / φ p t ^ 2) (fun t => (W t)⁻¹) := by
  obtain ⟨M₀, M₁, M₂, hM₀, hM₁, hM₂, b0, b1, b2⟩ := h.hbd
  obtain ⟨L, hL, hlip⟩ := h.lip
  have hpos : ∀ p ∈ ball p₀ r, ∀ t ≥ (0 : ℝ), 0 < φ p t := fun p hp t ht =>
    lt_of_lt_of_le (mul_pos hc (hWpos t ht)) (hlow p hp t ht)
  refine ⟨h.hr, fun t ht => inv_nonneg.mpr (hWpos t ht).le,
    fun p hp t ht =>
      ⟨fun x y => by rw [(h.hlin p hp t ht).map_add]; ring,
       fun a x => by rw [(h.hlin p hp t ht).map_smul]; simp; ring⟩,
    fun p hp v hs t ht s hsm =>
      ((h.hseg p hp v hs t ht s hsm).inv (hpos _ (hs s hsm) t ht).ne').congr_deriv (by ring),
    ⟨c⁻¹, M₁ / c ^ 2, M₂ / c ^ 2 + 2 * M₀ * M₁ * L / c ^ 4,
      by positivity, by positivity, by positivity, ?_, ?_, ?_⟩⟩
  · intro p hp t ht
    rw [abs_inv, abs_of_pos (hpos p hp t ht)]
    have := inv_anti₀ (mul_pos hc (hWpos t ht)) (hlow p hp t ht)
    rwa [mul_inv] at this
  · intro p hp v t ht
    have hWt := hWpos t ht
    have hφt := hpos p hp t ht
    rw [abs_div, abs_neg, abs_of_pos (pow_pos hφt 2)]
    have hsq : c ^ 2 * W t ^ 2 ≤ φ p t ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (hlow p hp t ht) 2
    calc |Dφ p v t| / φ p t ^ 2 ≤ (M₁ * W t * ‖v‖) / (c ^ 2 * W t ^ 2) :=
          div_le_div₀ (by positivity) (b1 p hp v t ht) (by positivity) hsq
      _ = M₁ / c ^ 2 * (W t)⁻¹ * ‖v‖ := by field_simp [hc.ne', hWt.ne']
  · intro p₁ hp₁ p₂ hp₂ v t ht
    have hWt := hWpos t ht
    have h1 := hpos p₁ hp₁ t ht
    have h2 := hpos p₂ hp₂ t ht
    have hsq1 : c ^ 2 * W t ^ 2 ≤ φ p₁ t ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (hlow p₁ hp₁ t ht) 2
    have hsq2 : c ^ 2 * W t ^ 2 ≤ φ p₂ t ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (hlow p₂ hp₂ t ht) 2
    have hsp : -Dφ p₁ v t / φ p₁ t ^ 2 - -Dφ p₂ v t / φ p₂ t ^ 2 =
        -(Dφ p₁ v t - Dφ p₂ v t) / φ p₁ t ^ 2 +
        Dφ p₂ v t * ((φ p₁ t - φ p₂ t) * (φ p₁ t + φ p₂ t)) / (φ p₁ t ^ 2 * φ p₂ t ^ 2) := by
      field_simp [h1.ne', h2.ne']; ring
    rw [hsp]
    have t1 : |-(Dφ p₁ v t - Dφ p₂ v t) / φ p₁ t ^ 2| ≤ M₂ / c ^ 2 * (W t)⁻¹ * ‖p₁ - p₂‖ * ‖v‖ := by
      rw [abs_div, abs_neg, abs_of_pos (pow_pos h1 2)]
      calc |Dφ p₁ v t - Dφ p₂ v t| / φ p₁ t ^ 2
          ≤ (M₂ * W t * ‖p₁ - p₂‖ * ‖v‖) / (c ^ 2 * W t ^ 2) :=
            div_le_div₀ (by positivity) (b2 p₁ hp₁ p₂ hp₂ v t ht) (by positivity) hsq1
        _ = M₂ / c ^ 2 * (W t)⁻¹ * ‖p₁ - p₂‖ * ‖v‖ := by field_simp [hc.ne', hWt.ne']
    have t2 : |Dφ p₂ v t * ((φ p₁ t - φ p₂ t) * (φ p₁ t + φ p₂ t)) / (φ p₁ t ^ 2 * φ p₂ t ^ 2)| ≤
        2 * M₀ * M₁ * L / c ^ 4 * (W t)⁻¹ * ‖p₁ - p₂‖ * ‖v‖ := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos (mul_pos (pow_pos h1 2) (pow_pos h2 2))]
      have hsum : |φ p₁ t + φ p₂ t| ≤ 2 * M₀ * W t := by
        have := abs_add_le (φ p₁ t) (φ p₂ t)
        linarith [b0 p₁ hp₁ t ht, b0 p₂ hp₂ t ht]
      have hnum : |Dφ p₂ v t| * (|φ p₁ t - φ p₂ t| * |φ p₁ t + φ p₂ t|) ≤
          (M₁ * W t * ‖v‖) * ((L * W t * ‖p₁ - p₂‖) * (2 * M₀ * W t)) :=
        mul_le_mul (b1 p₂ hp₂ v t ht)
          (mul_le_mul (hlip p₁ hp₁ p₂ hp₂ t ht) hsum (abs_nonneg _) (by positivity))
          (by positivity) (by positivity)
      have hden : c ^ 4 * W t ^ 4 ≤ φ p₁ t ^ 2 * φ p₂ t ^ 2 := by
        have := mul_le_mul hsq1 hsq2 (by positivity) (by positivity)
        linarith [show (c ^ 2 * W t ^ 2) * (c ^ 2 * W t ^ 2) = c ^ 4 * W t ^ 4 by ring]
      calc |Dφ p₂ v t| * (|φ p₁ t - φ p₂ t| * |φ p₁ t + φ p₂ t|) / (φ p₁ t ^ 2 * φ p₂ t ^ 2)
          ≤ (M₁ * W t * ‖v‖) * ((L * W t * ‖p₁ - p₂‖) * (2 * M₀ * W t)) / (c ^ 4 * W t ^ 4) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = 2 * M₀ * M₁ * L / c ^ 4 * (W t)⁻¹ * ‖p₁ - p₂‖ * ‖v‖ := by
            field_simp [hc.ne', hWt.ne']
    have htri := abs_add_le (-(Dφ p₁ v t - Dφ p₂ v t) / φ p₁ t ^ 2)
      (Dφ p₂ v t * ((φ p₁ t - φ p₂ t) * (φ p₁ t + φ p₂ t)) / (φ p₁ t ^ 2 * φ p₂ t ^ 2))
    linarith

/-- Square root rule for a positive weighted `C^{1,1}` family with weight `W²` and lower bound
`c W t ^ 2 ≤ φ p t`. -/
lemma WDeriv.sqrt_of_lower {p₀ : X} {r : ℝ} {φ : X → ℝ → ℝ} {Dφ : X → X → ℝ → ℝ} {W : ℝ → ℝ}
    (h : WDeriv p₀ r φ Dφ (fun t => W t ^ 2)) (hWpos : ∀ t ≥ (0 : ℝ), 0 < W t)
    {c : ℝ} (hc : 0 < c) (hlow : ∀ p ∈ ball p₀ r, ∀ t ≥ (0 : ℝ), c * W t ^ 2 ≤ φ p t) :
    WDeriv p₀ r (fun p t => √(φ p t)) (fun p h t => Dφ p h t / (2 * √(φ p t))) W := by
  obtain ⟨M₀, M₁, M₂, hM₀, hM₁, hM₂, b0, b1, b2⟩ := h.hbd
  obtain ⟨L, hL, hlip⟩ := h.lip
  have hpos : ∀ p ∈ ball p₀ r, ∀ t ≥ (0 : ℝ), 0 < φ p t := fun p hp t ht =>
    lt_of_lt_of_le (mul_pos hc (pow_pos (hWpos t ht) 2)) (hlow p hp t ht)
  have hsq_low : ∀ p ∈ ball p₀ r, ∀ t ≥ (0 : ℝ), √c * W t ≤ √(φ p t) := by
    intro p hp t ht
    have h1 := Real.sqrt_le_sqrt (hlow p hp t ht)
    rwa [Real.sqrt_mul hc.le, Real.sqrt_sq (hWpos t ht).le] at h1
  have hsc : 0 < √c := Real.sqrt_pos.mpr hc
  refine ⟨h.hr, fun t ht => (hWpos t ht).le,
    fun p hp t ht =>
      ⟨fun x y => by rw [(h.hlin p hp t ht).map_add]; ring,
       fun a x => by rw [(h.hlin p hp t ht).map_smul]; simp; ring⟩,
    fun p hp v hs t ht s hsm =>
      ((h.hseg p hp v hs t ht s hsm).sqrt (hpos _ (hs s hsm) t ht).ne').congr_deriv (by ring),
    ⟨√M₀, M₁ / (2 * √c), M₂ / (2 * √c) + M₁ * L / (4 * c * √c),
      by positivity, by positivity, by positivity, ?_, ?_, ?_⟩⟩
  · intro p hp t ht
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    have h1 : φ p t ≤ M₀ * W t ^ 2 := (le_abs_self _).trans (b0 p hp t ht)
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_mul hM₀, Real.sqrt_sq (hWpos t ht).le] at h2
  · intro p hp v t ht
    have hWt := hWpos t ht
    rw [abs_div, abs_of_pos (mul_pos two_pos (Real.sqrt_pos.mpr (hpos p hp t ht)))]
    calc |Dφ p v t| / (2 * √(φ p t)) ≤ (M₁ * W t ^ 2 * ‖v‖) / (2 * (√c * W t)) :=
          div_le_div₀ (by positivity) (b1 p hp v t ht) (by positivity)
            (mul_le_mul_of_nonneg_left (hsq_low p hp t ht) two_pos.le)
      _ = M₁ / (2 * √c) * W t * ‖v‖ := by field_simp [hsc.ne', hWt.ne']
  · intro p₁ hp₁ p₂ hp₂ v t ht
    have hWt := hWpos t ht
    have hs1 : 0 < √(φ p₁ t) := Real.sqrt_pos.mpr (hpos p₁ hp₁ t ht)
    have hs2 : 0 < √(φ p₂ t) := Real.sqrt_pos.mpr (hpos p₂ hp₂ t ht)
    have hsp : Dφ p₁ v t / (2 * √(φ p₁ t)) - Dφ p₂ v t / (2 * √(φ p₂ t)) =
        (Dφ p₁ v t - Dφ p₂ v t) / (2 * √(φ p₁ t)) -
        Dφ p₂ v t * (φ p₁ t - φ p₂ t) /
          (2 * √(φ p₁ t) * √(φ p₂ t) * (√(φ p₁ t) + √(φ p₂ t))) := by
      have hsum : √(φ p₁ t) + √(φ p₂ t) ≠ 0 := by positivity
      have hsq : (√(φ p₁ t) - √(φ p₂ t)) * (√(φ p₁ t) + √(φ p₂ t)) = φ p₁ t - φ p₂ t := by
        nlinarith [Real.sq_sqrt (hpos p₁ hp₁ t ht).le, Real.sq_sqrt (hpos p₂ hp₂ t ht).le]
      field_simp [hs1.ne', hs2.ne', hsum]
      linear_combination -Dφ p₂ v t * hsq
    rw [hsp]
    have t1 : |(Dφ p₁ v t - Dφ p₂ v t) / (2 * √(φ p₁ t))| ≤
        M₂ / (2 * √c) * W t * ‖p₁ - p₂‖ * ‖v‖ := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * √(φ p₁ t))]
      calc |Dφ p₁ v t - Dφ p₂ v t| / (2 * √(φ p₁ t))
          ≤ (M₂ * W t ^ 2 * ‖p₁ - p₂‖ * ‖v‖) / (2 * (√c * W t)) :=
            div_le_div₀ (by positivity) (b2 p₁ hp₁ p₂ hp₂ v t ht) (by positivity)
              (mul_le_mul_of_nonneg_left (hsq_low p₁ hp₁ t ht) two_pos.le)
        _ = M₂ / (2 * √c) * W t * ‖p₁ - p₂‖ * ‖v‖ := by field_simp [hsc.ne', hWt.ne']
    have t2 : |Dφ p₂ v t * (φ p₁ t - φ p₂ t) /
        (2 * √(φ p₁ t) * √(φ p₂ t) * (√(φ p₁ t) + √(φ p₂ t)))| ≤
        M₁ * L / (4 * c * √c) * W t * ‖p₁ - p₂‖ * ‖v‖ := by
      have hden_pos : 0 < 2 * √(φ p₁ t) * √(φ p₂ t) * (√(φ p₁ t) + √(φ p₂ t)) := by positivity
      rw [abs_div, abs_mul, abs_of_pos hden_pos]
      have hden : 4 * c * √c * W t ^ 3 ≤ 2 * √(φ p₁ t) * √(φ p₂ t) * (√(φ p₁ t) + √(φ p₂ t)) := by
        have ha := hsq_low p₁ hp₁ t ht
        have hb := hsq_low p₂ hp₂ t ht
        have hab : 2 * √c * W t ≤ √(φ p₁ t) + √(φ p₂ t) := by linarith
        have hp : √c * W t * (√c * W t) ≤ √(φ p₁ t) * √(φ p₂ t) :=
          mul_le_mul ha hb (by positivity) (by positivity)
        have h3 := mul_le_mul (mul_le_mul_of_nonneg_left hp two_pos.le) hab (by positivity) (by positivity)
        have hsc2 : √c * √c = c := Real.mul_self_sqrt hc.le
        have heq : 2 * (√c * W t * (√c * W t)) * (2 * √c * W t) = 4 * c * √c * W t ^ 3 := by
          calc 2 * (√c * W t * (√c * W t)) * (2 * √c * W t)
              = 4 * (√c * √c) * √c * W t ^ 3 := by ring
            _ = 4 * c * √c * W t ^ 3 := by rw [hsc2]
        linarith
      have hnum : |Dφ p₂ v t| * |φ p₁ t - φ p₂ t| ≤
          (M₁ * W t ^ 2 * ‖v‖) * (L * W t ^ 2 * ‖p₁ - p₂‖) :=
        mul_le_mul (b1 p₂ hp₂ v t ht) (hlip p₁ hp₁ p₂ hp₂ t ht) (abs_nonneg _) (by positivity)
      calc |Dφ p₂ v t| * |φ p₁ t - φ p₂ t| /
            (2 * √(φ p₁ t) * √(φ p₂ t) * (√(φ p₁ t) + √(φ p₂ t)))
          ≤ (M₁ * W t ^ 2 * ‖v‖) * (L * W t ^ 2 * ‖p₁ - p₂‖) / (4 * c * √c * W t ^ 3) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = M₁ * L / (4 * c * √c) * W t * ‖p₁ - p₂‖ * ‖v‖ := by
            field_simp [hc.ne', hsc.ne', hWt.ne']
    have htri := abs_sub ((Dφ p₁ v t - Dφ p₂ v t) / (2 * √(φ p₁ t)))
      (Dφ p₂ v t * (φ p₁ t - φ p₂ t) / (2 * √(φ p₁ t) * √(φ p₂ t) * (√(φ p₁ t) + √(φ p₂ t))))
    linarith

/-- Composition of a weighted `C^{1,1}` family (with weight `W ≤ 1`) with a scalar `C^{1,1}`
function `g` on a set `S` containing all values `φ p t`. -/
lemma WDeriv.comp_scalar {p₀ : X} {r : ℝ} {φ : X → ℝ → ℝ} {Dφ : X → X → ℝ → ℝ} {W : ℝ → ℝ}
    (h : WDeriv p₀ r φ Dφ W) (hW1 : ∀ t ≥ (0 : ℝ), W t ≤ 1)
    {g g' : ℝ → ℝ} {S : Set ℝ} {B₀ B₁ B₂ : ℝ} (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hmem : ∀ p ∈ ball p₀ r, ∀ t ≥ (0 : ℝ), φ p t ∈ S)
    (hgd : ∀ u ∈ S, HasDerivAt g (g' u) u)
    (hg0 : ∀ u ∈ S, |g u| ≤ B₀)
    (hg1 : ∀ u ∈ S, |g' u| ≤ B₁)
    (hg2 : ∀ u ∈ S, ∀ v ∈ S, |g' u - g' v| ≤ B₂ * |u - v|) :
    WDeriv p₀ r (fun p t => g (φ p t)) (fun p h t => g' (φ p t) * Dφ p h t) (fun _ => 1) := by
  obtain ⟨_, M₁, M₂, _, hM₁, hM₂, _, b1, b2⟩ := h.hbd
  obtain ⟨L, hL, hlip⟩ := h.lip
  refine ⟨h.hr, fun _ _ => zero_le_one,
    fun p hp t ht =>
      ⟨fun x y => by rw [(h.hlin p hp t ht).map_add]; ring,
       fun a x => by rw [(h.hlin p hp t ht).map_smul]; simp; ring⟩,
    fun p hp v hs t ht s hsm =>
      (hgd _ (hmem _ (hs s hsm) t ht)).comp s (h.hseg p hp v hs t ht s hsm),
    ⟨B₀, B₁ * M₁, B₂ * L * M₁ + B₁ * M₂, hB₀, by positivity, by positivity, ?_, ?_, ?_⟩⟩
  · intro p hp t ht; simpa using hg0 _ (hmem p hp t ht)
  · intro p hp v t ht
    rw [abs_mul]
    have hW := hW1 t ht
    calc |g' (φ p t)| * |Dφ p v t| ≤ B₁ * (M₁ * W t * ‖v‖) :=
          mul_le_mul (hg1 _ (hmem p hp t ht)) (b1 p hp v t ht) (abs_nonneg _) hB₁
      _ ≤ B₁ * (M₁ * 1 * ‖v‖) := by gcongr
      _ = B₁ * M₁ * 1 * ‖v‖ := by ring
  · intro p₁ hp₁ p₂ hp₂ v t ht
    have hW := hW1 t ht
    have hW0 := h.hW t ht
    have hsp : g' (φ p₁ t) * Dφ p₁ v t - g' (φ p₂ t) * Dφ p₂ v t =
        (g' (φ p₁ t) - g' (φ p₂ t)) * Dφ p₁ v t + g' (φ p₂ t) * (Dφ p₁ v t - Dφ p₂ v t) := by ring
    rw [hsp]
    have t1 : |(g' (φ p₁ t) - g' (φ p₂ t)) * Dφ p₁ v t| ≤ B₂ * L * M₁ * 1 * ‖p₁ - p₂‖ * ‖v‖ := by
      rw [abs_mul]
      have hg' := (hg2 _ (hmem p₁ hp₁ t ht) _ (hmem p₂ hp₂ t ht)).trans
        (mul_le_mul_of_nonneg_left (hlip p₁ hp₁ p₂ hp₂ t ht) hB₂)
      have hWsq : W t * W t ≤ 1 := by nlinarith
      calc |g' (φ p₁ t) - g' (φ p₂ t)| * |Dφ p₁ v t|
          ≤ (B₂ * (L * W t * ‖p₁ - p₂‖)) * (M₁ * W t * ‖v‖) :=
            mul_le_mul hg' (b1 p₁ hp₁ v t ht) (abs_nonneg _) (by positivity)
        _ = (B₂ * L * M₁ * ‖p₁ - p₂‖ * ‖v‖) * (W t * W t) := by ring
        _ ≤ (B₂ * L * M₁ * ‖p₁ - p₂‖ * ‖v‖) * 1 :=
            mul_le_mul_of_nonneg_left hWsq (by positivity)
        _ = B₂ * L * M₁ * 1 * ‖p₁ - p₂‖ * ‖v‖ := by ring
    have t2 : |g' (φ p₂ t) * (Dφ p₁ v t - Dφ p₂ v t)| ≤ B₁ * M₂ * 1 * ‖p₁ - p₂‖ * ‖v‖ := by
      rw [abs_mul]
      calc |g' (φ p₂ t)| * |Dφ p₁ v t - Dφ p₂ v t|
          ≤ B₁ * (M₂ * W t * ‖p₁ - p₂‖ * ‖v‖) :=
            mul_le_mul (hg1 _ (hmem p₂ hp₂ t ht)) (b2 p₁ hp₁ p₂ hp₂ v t ht) (abs_nonneg _) hB₁
        _ ≤ B₁ * (M₂ * 1 * ‖p₁ - p₂‖ * ‖v‖) := by gcongr
        _ = B₁ * M₂ * 1 * ‖p₁ - p₂‖ * ‖v‖ := by ring
    have htri := abs_add_le ((g' (φ p₁ t) - g' (φ p₂ t)) * Dφ p₁ v t)
      (g' (φ p₂ t) * (Dφ p₁ v t - Dφ p₂ v t))
    linarith

/-- Exponential of a bounded weighted `C^{1,1}` family (weight `1`). -/
lemma WDeriv.exp_of_weight_one {p₀ : X} {r : ℝ} {φ : X → ℝ → ℝ} {Dφ : X → X → ℝ → ℝ}
    (h : WDeriv p₀ r φ Dφ (fun _ => 1)) :
    WDeriv p₀ r (fun p t => exp (φ p t)) (fun p h t => exp (φ p t) * Dφ p h t) (fun _ => 1) := by
  obtain ⟨M₀, _, _, hM₀, _, _, b0, _, _⟩ := h.hbd
  refine h.comp_scalar (fun _ _ => le_rfl) (g := exp) (g' := exp) (S := Icc (-M₀) M₀)
    (B₀ := exp M₀) (B₁ := exp M₀) (B₂ := exp M₀) (exp_pos _).le (exp_pos _).le (exp_pos _).le
    (fun p hp t ht => abs_le.mp (by simpa using b0 p hp t ht))
    (fun u _ => Real.hasDerivAt_exp u)
    (fun u hu => by rw [abs_of_pos (exp_pos _)]; exact exp_le_exp.mpr hu.2)
    (fun u hu => by rw [abs_of_pos (exp_pos _)]; exact exp_le_exp.mpr hu.2)
    (fun u hu v hv => by
      have hmv := (convex_Icc (-M₀) M₀).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := exp) (f' := exp) (C := exp M₀)
        (fun z _ => (Real.hasDerivAt_exp z).hasDerivWithinAt)
        (fun z hz => by rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact exp_le_exp.mpr hz.2)
        hv hu
      simpa [Real.norm_eq_abs] using hmv)

/-- A weighted `C^{1,1}` family of weight `1` whose values agree with `Φ : X → (Ici 0 →ᵇ ℝ)` and
whose directional derivatives are continuous on `Ici 0` is `IsC1LipAt` into `Ici 0 →ᵇ ℝ`. -/
theorem WDeriv.to_bcf_isC1LipAt {p₀ : X} {r : ℝ} {φ : X → ℝ → ℝ} {Dφ : X → X → ℝ → ℝ}
    (h : WDeriv p₀ r φ Dφ (fun _ => 1))
    {Φ : X → (Ici (0 : ℝ) →ᵇ ℝ)}
    (hΦ : ∀ p ∈ ball p₀ r, ∀ y : Ici (0 : ℝ), Φ p y = φ p y)
    (hDcont : ∀ p ∈ ball p₀ r, ∀ v : X, ContinuousOn (Dφ p v) (Ici 0)) :
    IsC1LipAt Φ p₀ := by
  classical
  obtain ⟨_, M₁, M₂, _, hM₁, hM₂, _, b1, b2⟩ := h.hbd
  let DΦ : X → (X →L[ℝ] (Ici (0 : ℝ) →ᵇ ℝ)) := fun p =>
    if hp : p ∈ ball p₀ r then
      LinearMap.mkContinuous
        { toFun := fun v =>
            BoundedContinuousFunction.mkOfBound
              ⟨fun y => Dφ p v y, (hDcont p hp v).comp_continuous continuous_subtype_val (fun y => y.2)⟩
              (2 * M₁ * ‖v‖)
              (fun y₁ y₂ => by
                rw [Real.dist_eq]
                have h1 := b1 p hp v y₁ y₁.2
                have h2 := b1 p hp v y₂ y₂.2
                simp only [mul_one] at h1 h2
                calc |Dφ p v y₁ - Dφ p v y₂| ≤ |Dφ p v y₁| + |Dφ p v y₂| := abs_sub _ _
                  _ ≤ M₁ * ‖v‖ + M₁ * ‖v‖ := add_le_add h1 h2
                  _ = 2 * M₁ * ‖v‖ := by ring)
          map_add' := fun v₁ v₂ => by
            ext y; exact (h.hlin p hp y y.2).map_add v₁ v₂
          map_smul' := fun c v => by
            ext y; exact (h.hlin p hp y y.2).map_smul c v }
        M₁
        (fun v => by
          refine BoundedContinuousFunction.norm_le (by positivity) |>.mpr fun y => ?_
          simpa [Real.norm_eq_abs, mul_one] using b1 p hp v y y.2)
    else 0
  have hDΦ_apply : ∀ p (hp : p ∈ ball p₀ r) (v : X) (y : Ici (0 : ℝ)), DΦ p v y = Dφ p v y := by
    intro p hp v y
    dsimp only [DΦ]
    split_ifs
    rfl
  exact (isC1LipAt_bcf_of_segment_deriv h.hr hM₂
    (fun p hp v hs y s hsm => by
      have hcongr : (fun τ : ℝ => Φ (p + τ • v) y) =ᶠ[𝓝 s] fun τ => φ (p + τ • v) y := by
        have hopen : IsOpen {τ : ℝ | p + τ • v ∈ ball p₀ r} :=
          isOpen_ball.preimage (continuous_const.add (continuous_id.smul continuous_const))
        filter_upwards [hopen.mem_nhds (hs s hsm)] with τ hτ
        exact hΦ _ hτ y
      rw [hDΦ_apply _ (hs s hsm) v y]
      exact (h.hseg p hp v hs y y.2 s hsm).congr_of_eventuallyEq hcongr)
    (fun p₁ hp₁ p₂ hp₂ v y => by
      rw [hDΦ_apply p₁ hp₁ v y, hDΦ_apply p₂ hp₂ v y]
      simpa [mul_one] using b2 p₁ hp₁ p₂ hp₂ v y y.2)).2.2

end WDeriv

/-! ### Exponential-kernel backward integral operator (`isC1LipAt_back_integral`) -/

section BackIntegralC1Lip

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

set_option maxHeartbeats 600000 in
/-- Continuity and integrability helper for `∫ u in y..t, f u` differentiated in a scalar parameter. -/
lemma hasDerivAt_intervalIntegral_seg {p₀ : X} {r : ℝ} {k : X → ℝ → ℝ} {Dk : X → X → ℝ → ℝ}
    {W : ℝ → ℝ} (hk : WDeriv p₀ r k Dk W)
    (hkc : ∀ p ∈ ball p₀ r, ContinuousOn (k p) (Ici 0))
    (hDkc : ∀ p ∈ ball p₀ r, ∀ v : X, ContinuousOn (Dk p v) (Ici 0))
    (hWint : ∀ y t : ℝ, 0 ≤ y → y ≤ t → IntervalIntegrable W volume y t)
    {p h : X} (hs : ∀ s ∈ Icc (0 : ℝ) 1, p + s • h ∈ ball p₀ r)
    {y t s₀ : ℝ} (hy : 0 ≤ y) (hyt : y ≤ t) (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun τ : ℝ => ∫ u in y..t, k (p + τ • h) u)
      (∫ u in y..t, Dk (p + s₀ • h) h u) s₀ := by
  obtain ⟨_, M₁, _, _, hM₁, _, _, bk1, _⟩ := hk.hbd
  have hopen : IsOpen {τ : ℝ | p + τ • h ∈ ball p₀ r} :=
    isOpen_ball.preimage (continuous_const.add (continuous_id.smul continuous_const))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds (hs s₀ hs₀))
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioc y t)) (x₀ := s₀) (s := ball s₀ δ)
    (F := fun τ u => k (p + τ • h) u) (F' := fun τ u => Dk (p + τ • h) h u)
    (bound := fun u => M₁ * W u * ‖h‖)
    (ball_mem_nhds s₀ hδ)
    (by
      filter_upwards [ball_mem_nhds s₀ hδ] with τ hτ
      have hmem : p + τ • h ∈ ball p₀ r := hball hτ
      have hsub : Ioc y t ⊆ Ici 0 := fun u hu => le_trans hy hu.1.le
      exact ((hkc _ hmem).mono hsub).aestronglyMeasurable measurableSet_Ioc)
    (by
      have hsub : Icc y t ⊆ Ici 0 := fun u hu => le_trans hy hu.1
      exact (((hkc _ (hs s₀ hs₀)).mono hsub).integrableOn_Icc).mono_set Ioc_subset_Icc_self)
    (by
      have hsub : Ioc y t ⊆ Ici 0 := fun u hu => le_trans hy hu.1.le
      exact ((hDkc _ (hs s₀ hs₀) h).mono hsub).aestronglyMeasurable measurableSet_Ioc)
    (by
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun u hu τ hτ => ?_)
      rw [Real.norm_eq_abs]
      exact bk1 _ (hball hτ) h u (le_trans hy hu.1.le))
    (by
      have h1 : IntegrableOn W (Ioc y t) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hyt).mp (hWint y t hy hyt)
      exact (h1.const_mul (M₁ * ‖h‖)).congr (Eventually.of_forall fun u => by ring))
    (by
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun u hu τ hτ => ?_)
      have hmem : p + τ • h ∈ ball p₀ r := hball hτ
      have hopen2 : IsOpen {z : ℝ | p + (τ + z) • h ∈ ball p₀ r} :=
        isOpen_ball.preimage (continuous_const.add
          ((continuous_const.add continuous_id).smul continuous_const))
      have h0mem : (0 : ℝ) ∈ {z : ℝ | p + (τ + z) • h ∈ ball p₀ r} := by simpa using hmem
      obtain ⟨η, hη, hηsub⟩ := Metric.mem_nhds_iff.mp (hopen2.mem_nhds h0mem)
      have hseg2 : ∀ s ∈ Icc (0 : ℝ) 1, (p + τ • h) + s • ((η / 2) • h) ∈ ball p₀ r := by
        intro s hsm
        have hdist : dist (s * (η / 2)) 0 < η := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hsm.1 (by positivity))]
          nlinarith [hsm.2]
        have hmem' := hηsub hdist
        have heq : p + (τ + s * (η / 2)) • h = (p + τ • h) + s • ((η / 2) • h) := by
          rw [add_smul, mul_smul, add_assoc]
        rwa [← heq]
      have hderiv0 := hk.hseg (p + τ • h) hmem ((η / 2) • h) hseg2 u (le_trans hy hu.1.le) 0
        (left_mem_Icc.mpr zero_le_one)
      simp only [zero_smul, add_zero] at hderiv0
      have hlin := (hk.hlin (p + τ • h) hmem u (le_trans hy hu.1.le)).map_smul (η / 2) h
      rw [show (0 : ℝ) = (τ - τ) / (η / 2) by simp] at hderiv0
      have hcomp := hderiv0.comp τ (((hasDerivAt_id' τ).sub_const τ).div_const (η / 2))
      refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)).congr_deriv ?_
      · dsimp only [Function.comp_apply]; congr 1
        rw [smul_smul, div_mul_cancel₀ _ (by positivity), sub_smul]; abel
      · rw [hlin, smul_eq_mul]
        field_simp [hη.ne'])
  simpa only [intervalIntegral.integral_of_le hyt] using hd.2

set_option maxHeartbeats 1200000 in
/-- **Exponential-kernel backward integral operator is `C^{1,1}` into `Ici (0 : ℝ) →ᵇ ℝ`**:
for `k` of weight `1 + t` with `c_k (1 + t) ≤ k p t`, and `g` of weight `1 / (1 + t)²`,
`Φ(p)(y) = (1 + y) ∫_{t > y} exp(-∫_y^t k(p, u) du) g(p, t) dt` is `IsC1LipAt` at `p₀`. -/
theorem isC1LipAt_back_integral {p₀ : X} {r c_k : ℝ} (hc_k : 0 < c_k)
    {k : X → ℝ → ℝ} {Dk : X → X → ℝ → ℝ}
    {g : X → ℝ → ℝ} {Dg : X → X → ℝ → ℝ}
    (hk : WDeriv p₀ r k Dk (fun t => 1 + t))
    (hk_low : ∀ p ∈ ball p₀ r, ∀ t ≥ (0 : ℝ), c_k * (1 + t) ≤ k p t)
    (hkc : ∀ p ∈ ball p₀ r, ContinuousOn (k p) (Ici 0))
    (hDkc : ∀ p ∈ ball p₀ r, ∀ v : X, ContinuousOn (Dk p v) (Ici 0))
    (hg : WDeriv p₀ r g Dg (fun t => 1 / (1 + t) ^ 2))
    (hgc : ∀ p ∈ ball p₀ r, ContinuousOn (g p) (Ici 0))
    (hDgc : ∀ p ∈ ball p₀ r, ∀ v : X, ContinuousOn (Dg p v) (Ici 0))
    {Φ : X → (Ici (0 : ℝ) →ᵇ ℝ)}
    (hΦ : ∀ p ∈ ball p₀ r, ∀ y : Ici (0 : ℝ),
      Φ p y = (1 + (y : ℝ)) *
        ∫ t in Ioi (y : ℝ), exp (-(∫ u in (y : ℝ)..t, k p u)) * g p t) :
    IsC1LipAt Φ p₀ := by
  classical
  obtain ⟨Mk0, Mk1, Mk2, hMk0, hMk1, hMk2, bk0, bk1, bk2⟩ := hk.hbd
  obtain ⟨Lk, hLk, hlipk⟩ := hk.lip
  obtain ⟨Mg0, Mg1, Mg2, hMg0, hMg1, hMg2, bg0, bg1, bg2⟩ := hg.hbd
  obtain ⟨Lg, hLg, hlipg⟩ := hg.lip
  let K : X → ℝ → ℝ → ℝ := fun p y t => ∫ u in y..t, k p u
  let DK : X → X → ℝ → ℝ → ℝ := fun p v y t => ∫ u in y..t, Dk p v u
  let K₀ : ℝ → ℝ → ℝ := fun y t => c_k * ∫ u in y..t, (1 + u)
  -- Elementary bounds on `K` and `DK` in terms of `K₀`
  have hK0_nn : ∀ {y t : ℝ}, 0 ≤ y → y ≤ t → 0 ≤ K₀ y t := fun hy hyt =>
    mul_nonneg hc_k.le (intervalIntegral.integral_nonneg hyt fun u hu => by linarith [hu.1])
  have hK_ge : ∀ p ∈ ball p₀ r, ∀ {y t : ℝ}, 0 ≤ y → y ≤ t → K₀ y t ≤ K p y t := by
    intro p hp y t hy hyt
    dsimp only [K₀, K]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hyt
      ((by fun_prop : Continuous fun u : ℝ => c_k * (1 + u)).intervalIntegrable y t)
      (((hkc p hp).mono (by rw [uIcc_of_le hyt]; exact fun u hu => le_trans hy hu.1)).intervalIntegrable)
      fun u hu => hk_low p hp u (le_trans hy hu.1)
  have hK_lip : ∀ p₁ ∈ ball p₀ r, ∀ p₂ ∈ ball p₀ r, ∀ {y t : ℝ}, 0 ≤ y → y ≤ t →
      |K p₁ y t - K p₂ y t| ≤ (Lk / c_k) * K₀ y t * ‖p₁ - p₂‖ := by
    intro p₁ hp₁ p₂ hp₂ y t hy hyt
    have hi1 : IntervalIntegrable (k p₁) volume y t :=
      ((hkc p₁ hp₁).mono (by rw [uIcc_of_le hyt]; exact fun u hu => le_trans hy hu.1)).intervalIntegrable
    have hi2 : IntervalIntegrable (k p₂) volume y t :=
      ((hkc p₂ hp₂).mono (by rw [uIcc_of_le hyt]; exact fun u hu => le_trans hy hu.1)).intervalIntegrable
    have hsub : K p₁ y t - K p₂ y t = ∫ u in y..t, (k p₁ u - k p₂ u) :=
      (intervalIntegral.integral_sub hi1 hi2).symm
    rw [hsub]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hyt
      (f := fun u => k p₁ u - k p₂ u) (g := fun u => Lk * (1 + u) * ‖p₁ - p₂‖)
      (Eventually.of_forall fun u hu => by
        rw [Real.norm_eq_abs]; exact hlipk p₁ hp₁ p₂ hp₂ u (le_trans hy hu.1.le))
      ((by fun_prop : Continuous fun u : ℝ => Lk * (1 + u) * ‖p₁ - p₂‖).intervalIntegrable y t)
    rw [Real.norm_eq_abs] at hbd
    refine hbd.trans (le_of_eq ?_)
    have heq : (fun u : ℝ => Lk * (1 + u) * ‖p₁ - p₂‖) = fun u => (Lk * ‖p₁ - p₂‖) * (1 + u) := by
      ext u; ring
    rw [heq, intervalIntegral.integral_const_mul]
    dsimp only [K₀]
    field_simp [hc_k.ne']
  have hDK_bd : ∀ p ∈ ball p₀ r, ∀ v : X, ∀ {y t : ℝ}, 0 ≤ y → y ≤ t →
      |DK p v y t| ≤ (Mk1 / c_k) * K₀ y t * ‖v‖ := by
    intro p hp v y t hy hyt
    have hbd := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hyt
      (f := fun u => Dk p v u) (g := fun u => Mk1 * (1 + u) * ‖v‖)
      (Eventually.of_forall fun u hu => by
        rw [Real.norm_eq_abs]; exact bk1 p hp v u (le_trans hy hu.1.le))
      ((by fun_prop : Continuous fun u : ℝ => Mk1 * (1 + u) * ‖v‖).intervalIntegrable y t)
    rw [Real.norm_eq_abs] at hbd
    refine hbd.trans (le_of_eq ?_)
    have heq : (fun u : ℝ => Mk1 * (1 + u) * ‖v‖) = fun u => (Mk1 * ‖v‖) * (1 + u) := by
      ext u; ring
    rw [heq, intervalIntegral.integral_const_mul]
    dsimp only [K₀]
    field_simp [hc_k.ne']
  have hDK_lip : ∀ p₁ ∈ ball p₀ r, ∀ p₂ ∈ ball p₀ r, ∀ v : X, ∀ {y t : ℝ}, 0 ≤ y → y ≤ t →
      |DK p₁ v y t - DK p₂ v y t| ≤ (Mk2 / c_k) * K₀ y t * ‖p₁ - p₂‖ * ‖v‖ := by
    intro p₁ hp₁ p₂ hp₂ v y t hy hyt
    have hi1 : IntervalIntegrable (Dk p₁ v) volume y t :=
      ((hDkc p₁ hp₁ v).mono (by rw [uIcc_of_le hyt]; exact fun u hu => le_trans hy hu.1)).intervalIntegrable
    have hi2 : IntervalIntegrable (Dk p₂ v) volume y t :=
      ((hDkc p₂ hp₂ v).mono (by rw [uIcc_of_le hyt]; exact fun u hu => le_trans hy hu.1)).intervalIntegrable
    have hsub : DK p₁ v y t - DK p₂ v y t = ∫ u in y..t, (Dk p₁ v u - Dk p₂ v u) :=
      (intervalIntegral.integral_sub hi1 hi2).symm
    rw [hsub]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hyt
      (f := fun u => Dk p₁ v u - Dk p₂ v u) (g := fun u => Mk2 * (1 + u) * ‖p₁ - p₂‖ * ‖v‖)
      (Eventually.of_forall fun u hu => by
        rw [Real.norm_eq_abs]; exact bk2 p₁ hp₁ p₂ hp₂ v u (le_trans hy hu.1.le))
      ((by fun_prop : Continuous fun u : ℝ => Mk2 * (1 + u) * ‖p₁ - p₂‖ * ‖v‖).intervalIntegrable y t)
    rw [Real.norm_eq_abs] at hbd
    refine hbd.trans (le_of_eq ?_)
    have heq : (fun u : ℝ => Mk2 * (1 + u) * ‖p₁ - p₂‖ * ‖v‖) =
        fun u => (Mk2 * ‖p₁ - p₂‖ * ‖v‖) * (1 + u) := by ext u; ring
    rw [heq, intervalIntegral.integral_const_mul]
    dsimp only [K₀]
    field_simp [hc_k.ne']
  -- Integrand of the derivative and its pointwise bounds
  let J : X → X → ℝ → ℝ → ℝ := fun p v y t =>
    exp (-K p y t) * (-DK p v y t * g p t + Dg p v t)
  set C1 : ℝ := 2 * (Mk1 / c_k * Mg0 + Mg1) with hC1def
  have hC1 : 0 ≤ C1 := by rw [hC1def]; positivity
  have hJ_bd : ∀ p ∈ ball p₀ r, ∀ v : X, ∀ {y t : ℝ}, 0 ≤ y → y ≤ t →
      |J p v y t| ≤ C1 * ‖v‖ / (1 + t) ^ 2 := by
    intro p hp v y t hy hyt
    have ht : 0 ≤ t := le_trans hy hyt
    have hK0 := hK0_nn hy hyt
    have hexp : exp (-K p y t) ≤ exp (-K₀ y t) := exp_le_exp.mpr (by linarith [hK_ge p hp hy hyt])
    have hDK := hDK_bd p hp v hy hyt
    have hg0 := bg0 p hp t ht
    have hDg := bg1 p hp v t ht
    have h1 : |-DK p v y t * g p t + Dg p v t| ≤
        (Mk1 / c_k * Mg0 + Mg1) * (1 + K₀ y t) * ‖v‖ / (1 + t) ^ 2 := by
      have ha : |-DK p v y t * g p t| ≤ Mk1 / c_k * Mg0 * K₀ y t * ‖v‖ / (1 + t) ^ 2 := by
        rw [abs_mul, abs_neg]
        calc |DK p v y t| * |g p t| ≤ ((Mk1 / c_k) * K₀ y t * ‖v‖) * (Mg0 * (1 / (1 + t) ^ 2)) :=
              mul_le_mul hDK hg0 (abs_nonneg _) (by positivity)
          _ = Mk1 / c_k * Mg0 * K₀ y t * ‖v‖ / (1 + t) ^ 2 := by ring
      have hb : |Dg p v t| ≤ Mg1 * ‖v‖ / (1 + t) ^ 2 := by
        calc |Dg p v t| ≤ Mg1 * (1 / (1 + t) ^ 2) * ‖v‖ := hDg
          _ = Mg1 * ‖v‖ / (1 + t) ^ 2 := by ring
      have htri := abs_add_le (-DK p v y t * g p t) (Dg p v t)
      have hnn1 : 0 ≤ Mk1 / c_k * Mg0 * ‖v‖ / (1 + t) ^ 2 := by positivity
      have hnn2 : 0 ≤ Mg1 * K₀ y t * ‖v‖ / (1 + t) ^ 2 := by positivity
      have heq : (Mk1 / c_k * Mg0 + Mg1) * (1 + K₀ y t) * ‖v‖ / (1 + t) ^ 2 =
          Mk1 / c_k * Mg0 * K₀ y t * ‖v‖ / (1 + t) ^ 2 + Mg1 * ‖v‖ / (1 + t) ^ 2 +
          Mk1 / c_k * Mg0 * ‖v‖ / (1 + t) ^ 2 + Mg1 * K₀ y t * ‖v‖ / (1 + t) ^ 2 := by ring
      linarith
    dsimp only [J]
    rw [abs_mul, abs_of_pos (exp_pos _)]
    have h2 : exp (-K₀ y t) * (1 + K₀ y t) ≤ 2 := by
      rw [mul_comm]; exact one_add_mul_exp_neg_le_two hK0
    calc exp (-K p y t) * |-DK p v y t * g p t + Dg p v t|
        ≤ exp (-K₀ y t) * ((Mk1 / c_k * Mg0 + Mg1) * (1 + K₀ y t) * ‖v‖ / (1 + t) ^ 2) :=
          mul_le_mul hexp h1 (abs_nonneg _) (exp_pos _).le
      _ = (exp (-K₀ y t) * (1 + K₀ y t)) * ((Mk1 / c_k * Mg0 + Mg1) * ‖v‖ / (1 + t) ^ 2) := by ring
      _ ≤ 2 * ((Mk1 / c_k * Mg0 + Mg1) * ‖v‖ / (1 + t) ^ 2) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = C1 * ‖v‖ / (1 + t) ^ 2 := by rw [hC1def]; ring
  set C2 : ℝ := 4 * ((Lk / c_k) * (Mk1 / c_k * Mg0 + Mg1) + Mk2 / c_k * Mg0 +
      Mk1 / c_k * Lg + Mg2) with hC2def
  have hC2 : 0 ≤ C2 := by rw [hC2def]; positivity
  have hJ_lip : ∀ p₁ ∈ ball p₀ r, ∀ p₂ ∈ ball p₀ r, ∀ v : X, ∀ {y t : ℝ}, 0 ≤ y → y ≤ t →
      |J p₁ v y t - J p₂ v y t| ≤ C2 * ‖p₁ - p₂‖ * ‖v‖ / (1 + t) ^ 2 := by
    intro p₁ hp₁ p₂ hp₂ v y t hy hyt
    have ht : 0 ≤ t := le_trans hy hyt
    have hK0 := hK0_nn hy hyt
    have hKge1 := hK_ge p₁ hp₁ hy hyt
    have hKge2 := hK_ge p₂ hp₂ hy hyt
    have hmin : K₀ y t ≤ min (K p₁ y t) (K p₂ y t) := le_min hKge1 hKge2
    have hexp_diff : |exp (-K p₁ y t) - exp (-K p₂ y t)| ≤
        exp (-K₀ y t) * (Lk / c_k) * K₀ y t * ‖p₁ - p₂‖ := by
      have h1 := abs_exp_neg_sub_exp_neg_le (K p₁ y t) (K p₂ y t)
      have h2 : exp (-min (K p₁ y t) (K p₂ y t)) ≤ exp (-K₀ y t) := exp_le_exp.mpr (by linarith)
      have h3 := hK_lip p₁ hp₁ p₂ hp₂ hy hyt
      calc |exp (-K p₁ y t) - exp (-K p₂ y t)|
          ≤ exp (-min (K p₁ y t) (K p₂ y t)) * |K p₁ y t - K p₂ y t| := h1
        _ ≤ exp (-K₀ y t) * ((Lk / c_k) * K₀ y t * ‖p₁ - p₂‖) :=
            mul_le_mul h2 h3 (abs_nonneg _) (exp_pos _).le
        _ = exp (-K₀ y t) * (Lk / c_k) * K₀ y t * ‖p₁ - p₂‖ := by ring
    have hA1 : |-DK p₁ v y t * g p₁ t + Dg p₁ v t| ≤
        (Mk1 / c_k * Mg0 + Mg1) * (1 + K₀ y t) * ‖v‖ / (1 + t) ^ 2 := by
      have ha : |-DK p₁ v y t * g p₁ t| ≤ Mk1 / c_k * Mg0 * K₀ y t * ‖v‖ / (1 + t) ^ 2 := by
        rw [abs_mul, abs_neg]
        calc |DK p₁ v y t| * |g p₁ t|
            ≤ ((Mk1 / c_k) * K₀ y t * ‖v‖) * (Mg0 * (1 / (1 + t) ^ 2)) :=
              mul_le_mul (hDK_bd p₁ hp₁ v hy hyt) (bg0 p₁ hp₁ t ht) (abs_nonneg _) (by positivity)
          _ = Mk1 / c_k * Mg0 * K₀ y t * ‖v‖ / (1 + t) ^ 2 := by ring
      have hb : |Dg p₁ v t| ≤ Mg1 * ‖v‖ / (1 + t) ^ 2 := by
        calc |Dg p₁ v t| ≤ Mg1 * (1 / (1 + t) ^ 2) * ‖v‖ := bg1 p₁ hp₁ v t ht
          _ = Mg1 * ‖v‖ / (1 + t) ^ 2 := by ring
      have htri := abs_add_le (-DK p₁ v y t * g p₁ t) (Dg p₁ v t)
      have hnn1 : 0 ≤ Mk1 / c_k * Mg0 * ‖v‖ / (1 + t) ^ 2 := by positivity
      have hnn2 : 0 ≤ Mg1 * K₀ y t * ‖v‖ / (1 + t) ^ 2 := by positivity
      have heq : (Mk1 / c_k * Mg0 + Mg1) * (1 + K₀ y t) * ‖v‖ / (1 + t) ^ 2 =
          Mk1 / c_k * Mg0 * K₀ y t * ‖v‖ / (1 + t) ^ 2 + Mg1 * ‖v‖ / (1 + t) ^ 2 +
          Mk1 / c_k * Mg0 * ‖v‖ / (1 + t) ^ 2 + Mg1 * K₀ y t * ‖v‖ / (1 + t) ^ 2 := by ring
      linarith
    have hAdiff : |(-DK p₁ v y t * g p₁ t + Dg p₁ v t) - (-DK p₂ v y t * g p₂ t + Dg p₂ v t)| ≤
        (Mk2 / c_k * Mg0 + Mk1 / c_k * Lg + Mg2) * (1 + K₀ y t) * ‖p₁ - p₂‖ * ‖v‖ / (1 + t) ^ 2 := by
      have hsp : (-DK p₁ v y t * g p₁ t + Dg p₁ v t) - (-DK p₂ v y t * g p₂ t + Dg p₂ v t) =
          -(DK p₁ v y t - DK p₂ v y t) * g p₁ t - DK p₂ v y t * (g p₁ t - g p₂ t) +
          (Dg p₁ v t - Dg p₂ v t) := by ring
      rw [hsp]
      have t1 : |-(DK p₁ v y t - DK p₂ v y t) * g p₁ t| ≤
          Mk2 / c_k * Mg0 * K₀ y t * ‖p₁ - p₂‖ * ‖v‖ / (1 + t) ^ 2 := by
        rw [abs_mul, abs_neg]
        calc |DK p₁ v y t - DK p₂ v y t| * |g p₁ t|
            ≤ ((Mk2 / c_k) * K₀ y t * ‖p₁ - p₂‖ * ‖v‖) * (Mg0 * (1 / (1 + t) ^ 2)) :=
              mul_le_mul (hDK_lip p₁ hp₁ p₂ hp₂ v hy hyt) (bg0 p₁ hp₁ t ht) (abs_nonneg _)
                (by positivity)
          _ = Mk2 / c_k * Mg0 * K₀ y t * ‖p₁ - p₂‖ * ‖v‖ / (1 + t) ^ 2 := by ring
      have t2 : |DK p₂ v y t * (g p₁ t - g p₂ t)| ≤
          Mk1 / c_k * Lg * K₀ y t * ‖p₁ - p₂‖ * ‖v‖ / (1 + t) ^ 2 := by
        rw [abs_mul]
        calc |DK p₂ v y t| * |g p₁ t - g p₂ t|
            ≤ ((Mk1 / c_k) * K₀ y t * ‖v‖) * (Lg * (1 / (1 + t) ^ 2) * ‖p₁ - p₂‖) :=
              mul_le_mul (hDK_bd p₂ hp₂ v hy hyt) (hlipg p₁ hp₁ p₂ hp₂ t ht) (abs_nonneg _)
                (by positivity)
          _ = Mk1 / c_k * Lg * K₀ y t * ‖p₁ - p₂‖ * ‖v‖ / (1 + t) ^ 2 := by ring
      have t3 : |Dg p₁ v t - Dg p₂ v t| ≤ Mg2 * ‖p₁ - p₂‖ * ‖v‖ / (1 + t) ^ 2 := by
        have := bg2 p₁ hp₁ p₂ hp₂ v t ht
        linarith [show Mg2 * (1 / (1 + t) ^ 2) * ‖p₁ - p₂‖ * ‖v‖ =
          Mg2 * ‖p₁ - p₂‖ * ‖v‖ / (1 + t) ^ 2 by ring]
      have htri1 := abs_add_le (-(DK p₁ v y t - DK p₂ v y t) * g p₁ t -
        DK p₂ v y t * (g p₁ t - g p₂ t)) (Dg p₁ v t - Dg p₂ v t)
      have htri2 := abs_sub (-(DK p₁ v y t - DK p₂ v y t) * g p₁ t)
        (DK p₂ v y t * (g p₁ t - g p₂ t))
      have hnnA : 0 ≤ (Mk2 / c_k * Mg0 + Mk1 / c_k * Lg) * ‖p₁ - p₂‖ * ‖v‖ / (1 + t) ^ 2 := by
        positivity
      have hnnB : 0 ≤ Mg2 * K₀ y t * ‖p₁ - p₂‖ * ‖v‖ / (1 + t) ^ 2 := by positivity
      have heq : (Mk2 / c_k * Mg0 + Mk1 / c_k * Lg + Mg2) * (1 + K₀ y t) * ‖p₁ - p₂‖ * ‖v‖ /
          (1 + t) ^ 2 =
          Mk2 / c_k * Mg0 * K₀ y t * ‖p₁ - p₂‖ * ‖v‖ / (1 + t) ^ 2 +
          Mk1 / c_k * Lg * K₀ y t * ‖p₁ - p₂‖ * ‖v‖ / (1 + t) ^ 2 +
          Mg2 * ‖p₁ - p₂‖ * ‖v‖ / (1 + t) ^ 2 +
          (Mk2 / c_k * Mg0 + Mk1 / c_k * Lg) * ‖p₁ - p₂‖ * ‖v‖ / (1 + t) ^ 2 +
          Mg2 * K₀ y t * ‖p₁ - p₂‖ * ‖v‖ / (1 + t) ^ 2 := by ring
      linarith
    have hspJ : J p₁ v y t - J p₂ v y t =
        (exp (-K p₁ y t) - exp (-K p₂ y t)) * (-DK p₁ v y t * g p₁ t + Dg p₁ v t) +
        exp (-K p₂ y t) *
          ((-DK p₁ v y t * g p₁ t + Dg p₁ v t) - (-DK p₂ v y t * g p₂ t + Dg p₂ v t)) := by
      dsimp only [J]; ring
    rw [hspJ]
    have h4 : (1 + K₀ y t) ^ 2 * exp (-K₀ y t) ≤ 4 := one_add_sq_mul_exp_neg_le_four hK0
    have hK0le : K₀ y t ≤ 1 + K₀ y t := by linarith
    have h1le : (1 : ℝ) ≤ 1 + K₀ y t := by linarith
    have hexp2 : exp (-K p₂ y t) ≤ exp (-K₀ y t) := exp_le_exp.mpr (by linarith)
    have hpart1 : |(exp (-K p₁ y t) - exp (-K p₂ y t)) * (-DK p₁ v y t * g p₁ t + Dg p₁ v t)| ≤
        4 * ((Lk / c_k) * (Mk1 / c_k * Mg0 + Mg1)) * ‖p₁ - p₂‖ * ‖v‖ / (1 + t) ^ 2 := by
      rw [abs_mul]
      calc |exp (-K p₁ y t) - exp (-K p₂ y t)| * |-DK p₁ v y t * g p₁ t + Dg p₁ v t|
          ≤ (exp (-K₀ y t) * (Lk / c_k) * K₀ y t * ‖p₁ - p₂‖) *
              ((Mk1 / c_k * Mg0 + Mg1) * (1 + K₀ y t) * ‖v‖ / (1 + t) ^ 2) :=
            mul_le_mul hexp_diff hA1 (abs_nonneg _) (by positivity)
        _ ≤ (exp (-K₀ y t) * (Lk / c_k) * (1 + K₀ y t) * ‖p₁ - p₂‖) *
              ((Mk1 / c_k * Mg0 + Mg1) * (1 + K₀ y t) * ‖v‖ / (1 + t) ^ 2) := by gcongr
        _ = ((1 + K₀ y t) ^ 2 * exp (-K₀ y t)) *
              ((Lk / c_k) * (Mk1 / c_k * Mg0 + Mg1) * ‖p₁ - p₂‖ * ‖v‖ / (1 + t) ^ 2) := by ring
        _ ≤ 4 * ((Lk / c_k) * (Mk1 / c_k * Mg0 + Mg1) * ‖p₁ - p₂‖ * ‖v‖ / (1 + t) ^ 2) :=
            mul_le_mul_of_nonneg_right h4 (by positivity)
        _ = 4 * ((Lk / c_k) * (Mk1 / c_k * Mg0 + Mg1)) * ‖p₁ - p₂‖ * ‖v‖ / (1 + t) ^ 2 := by ring
    have hpart2 : |exp (-K p₂ y t) *
        ((-DK p₁ v y t * g p₁ t + Dg p₁ v t) - (-DK p₂ v y t * g p₂ t + Dg p₂ v t))| ≤
        4 * (Mk2 / c_k * Mg0 + Mk1 / c_k * Lg + Mg2) * ‖p₁ - p₂‖ * ‖v‖ / (1 + t) ^ 2 := by
      rw [abs_mul, abs_of_pos (exp_pos _)]
      calc exp (-K p₂ y t) *
            |(-DK p₁ v y t * g p₁ t + Dg p₁ v t) - (-DK p₂ v y t * g p₂ t + Dg p₂ v t)|
          ≤ exp (-K₀ y t) * ((Mk2 / c_k * Mg0 + Mk1 / c_k * Lg + Mg2) *
              (1 + K₀ y t) * ‖p₁ - p₂‖ * ‖v‖ / (1 + t) ^ 2) :=
            mul_le_mul hexp2 hAdiff (abs_nonneg _) (exp_pos _).le
        _ = ((1 + K₀ y t) * exp (-K₀ y t)) *
              ((Mk2 / c_k * Mg0 + Mk1 / c_k * Lg + Mg2) * ‖p₁ - p₂‖ * ‖v‖ / (1 + t) ^ 2) := by ring
        _ ≤ 4 * ((Mk2 / c_k * Mg0 + Mk1 / c_k * Lg + Mg2) * ‖p₁ - p₂‖ * ‖v‖ / (1 + t) ^ 2) :=
            mul_le_mul_of_nonneg_right ((one_add_mul_exp_neg_le_two hK0).trans (by norm_num))
              (by positivity)
        _ = 4 * (Mk2 / c_k * Mg0 + Mk1 / c_k * Lg + Mg2) * ‖p₁ - p₂‖ * ‖v‖ / (1 + t) ^ 2 := by ring
    have htri := abs_add_le
      ((exp (-K p₁ y t) - exp (-K p₂ y t)) * (-DK p₁ v y t * g p₁ t + Dg p₁ v t))
      (exp (-K p₂ y t) *
        ((-DK p₁ v y t * g p₁ t + Dg p₁ v t) - (-DK p₂ v y t * g p₂ t + Dg p₂ v t)))
    rw [hC2def]
    linarith [show 4 * (Lk / c_k * (Mk1 / c_k * Mg0 + Mg1) + Mk2 / c_k * Mg0 + Mk1 / c_k * Lg + Mg2) *
        ‖p₁ - p₂‖ * ‖v‖ / (1 + t) ^ 2 =
      4 * (Lk / c_k * (Mk1 / c_k * Mg0 + Mg1)) * ‖p₁ - p₂‖ * ‖v‖ / (1 + t) ^ 2 +
      4 * (Mk2 / c_k * Mg0 + Mk1 / c_k * Lg + Mg2) * ‖p₁ - p₂‖ * ‖v‖ / (1 + t) ^ 2 by ring]
  -- Continuity in `y` of the derivative `y ↦ (1 + y) ∫_{t > y} J p v y t`
  have hint_invsq : ∀ y : ℝ, 0 ≤ y → IntegrableOn (fun t : ℝ => 1 / (1 + t) ^ 2) (Ioi y) := by
    intro y hy
    refine (integrableOn_inv_one_add_sq hy).congr_fun (fun t ht => ?_) measurableSet_Ioi
    have ht0 : 0 < 1 + t := by have : y < t := ht; linarith
    dsimp only
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_natCast, one_div]
  have hJ_int : ∀ p ∈ ball p₀ r, ∀ v : X, ∀ y : ℝ, 0 ≤ y → IntegrableOn (J p v y) (Ioi y) := by
    intro p hp v y hy
    refine Integrable.mono' ((hint_invsq y hy).const_mul (C1 * ‖v‖)) ?_ ?_
    · have hcK : ContinuousOn (fun t => K p y t) (Ioi y) := by
        intro t₀ ht₀
        have hsub : uIcc y (t₀ + 1) ⊆ Ici 0 := by
          rw [uIcc_of_le (by linarith [mem_Ioi.mp ht₀])]; exact fun u hu => le_trans hy hu.1
        have hprim := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := y)
          (b := t₀ + 1) (((hkc p hp).mono hsub).integrableOn_Icc)
        rw [uIcc_of_le (by linarith [mem_Ioi.mp ht₀])] at hprim
        have hnhds : Icc y (t₀ + 1) ∈ 𝓝 t₀ := Icc_mem_nhds (mem_Ioi.mp ht₀) (by linarith)
        exact (hprim.continuousAt hnhds).continuousWithinAt
      have hcDK : ContinuousOn (fun t => DK p v y t) (Ioi y) := by
        intro t₀ ht₀
        have hsub : uIcc y (t₀ + 1) ⊆ Ici 0 := by
          rw [uIcc_of_le (by linarith [mem_Ioi.mp ht₀])]; exact fun u hu => le_trans hy hu.1
        have hprim := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := y)
          (b := t₀ + 1) (((hDkc p hp v).mono hsub).integrableOn_Icc)
        rw [uIcc_of_le (by linarith [mem_Ioi.mp ht₀])] at hprim
        have hnhds : Icc y (t₀ + 1) ∈ 𝓝 t₀ := Icc_mem_nhds (mem_Ioi.mp ht₀) (by linarith)
        exact (hprim.continuousAt hnhds).continuousWithinAt
      have hsub : Ioi y ⊆ Ici 0 := fun t ht => le_trans hy (mem_Ioi.mp ht).le
      have hcJ : ContinuousOn (J p v y) (Ioi y) :=
        (continuous_exp.comp_continuousOn hcK.neg).mul
          ((hcDK.neg.mul ((hgc p hp).mono hsub)).add ((hDgc p hp v).mono hsub))
      exact hcJ.aestronglyMeasurable measurableSet_Ioi
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
      rw [Real.norm_eq_abs]
      calc |J p v y t| ≤ C1 * ‖v‖ / (1 + t) ^ 2 := hJ_bd p hp v hy (mem_Ioi.mp ht).le
        _ = C1 * ‖v‖ * (1 / (1 + t) ^ 2) := by ring
  have hDcont : ∀ p ∈ ball p₀ r, ∀ v : X,
      ContinuousOn (fun y => (1 + y) * ∫ t in Ioi y, J p v y t) (Ici 0) := by
    intro p hp v
    let B : ℝ → ℝ := fun t => K p 0 t
    let A : ℝ → ℝ := fun t => DK p v 0 t
    have hBc : ContinuousOn B (Ici 0) := by
      intro y₀ hy₀
      have hsub : uIcc (0 : ℝ) (y₀ + 1) ⊆ Ici 0 := by
        rw [uIcc_of_le (by linarith [mem_Ici.mp hy₀])]; exact Icc_subset_Ici_self
      have hp' := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0)
        (b := y₀ + 1) (((hkc p hp).mono hsub).integrableOn_Icc)
      rw [uIcc_of_le (by linarith [mem_Ici.mp hy₀])] at hp'
      have hnhds : Icc (0 : ℝ) (y₀ + 1) ∈ 𝓝[Ici (0 : ℝ)] y₀ := by
        rw [mem_nhdsWithin_iff]
        refine ⟨1, one_pos, fun y hy => ⟨hy.2, by have h1 := hy.1; rw [mem_ball, Real.dist_eq] at h1; linarith [(abs_lt.mp h1).2]⟩⟩
      exact (hp' y₀ ⟨hy₀, by linarith⟩).mono_of_mem_nhdsWithin hnhds
    have hAc : ContinuousOn A (Ici 0) := by
      intro y₀ hy₀
      have hsub : uIcc (0 : ℝ) (y₀ + 1) ⊆ Ici 0 := by
        rw [uIcc_of_le (by linarith [mem_Ici.mp hy₀])]; exact Icc_subset_Ici_self
      have hp' := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0)
        (b := y₀ + 1) (((hDkc p hp v).mono hsub).integrableOn_Icc)
      rw [uIcc_of_le (by linarith [mem_Ici.mp hy₀])] at hp'
      have hnhds : Icc (0 : ℝ) (y₀ + 1) ∈ 𝓝[Ici (0 : ℝ)] y₀ := by
        rw [mem_nhdsWithin_iff]
        refine ⟨1, one_pos, fun y hy => ⟨hy.2, by have h1 := hy.1; rw [mem_ball, Real.dist_eq] at h1; linarith [(abs_lt.mp h1).2]⟩⟩
      exact (hp' y₀ ⟨hy₀, by linarith⟩).mono_of_mem_nhdsWithin hnhds
    -- Split `∫_{t > y} J p v y t = exp(B y) * (A y * ∫_{t > y} exp(-B t) g p t + ∫_{t > y} J p v 0 t)`
    have hint1 : IntegrableOn (fun t => exp (-B t) * g p t) (Ioi (0 : ℝ)) := by
      refine Integrable.mono' ((hint_invsq 0 le_rfl).const_mul Mg0) ?_ ?_
      · exact ((continuous_exp.comp_continuousOn (hBc.mono Ioi_subset_Ici_self).neg).mul
          ((hgc p hp).mono Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi
      · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
        have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
        have hBnn : 0 ≤ B t := le_trans (hK0_nn le_rfl ht0) (hK_ge p hp le_rfl ht0)
        have he1 : exp (-B t) ≤ 1 := exp_le_one_iff.mpr (by linarith)
        have hgb := bg0 p hp t ht0
        calc exp (-B t) * |g p t| ≤ 1 * (Mg0 * (1 / (1 + t) ^ 2)) :=
              mul_le_mul he1 hgb (abs_nonneg _) zero_le_one
          _ = Mg0 * (1 / (1 + t) ^ 2) := one_mul _
    have hint2 : IntegrableOn (J p v 0) (Ioi (0 : ℝ)) := hJ_int p hp v 0 le_rfl
    have heq_split : ∀ y ∈ Ici (0 : ℝ),
        (1 + y) * (∫ t in Ioi y, J p v y t) =
        (1 + y) * exp (B y) *
          (A y * (∫ t in Ioi y, exp (-B t) * g p t) + ∫ t in Ioi y, J p v 0 t) := by
      intro y hy
      have hyt_eq : ∀ t ∈ Ioi y, J p v y t =
          exp (B y) * (A y * (exp (-B t) * g p t) + J p v 0 t) := by
        intro t ht
        have ht0 : 0 ≤ t := le_trans hy (mem_Ioi.mp ht).le
        have hKsplit : B y + K p y t = B t :=
          intervalIntegral.integral_add_adjacent_intervals
            (((hkc p hp).mono (by rw [uIcc_of_le hy]; exact Icc_subset_Ici_self)).intervalIntegrable)
            (((hkc p hp).mono (by rw [uIcc_of_le (mem_Ioi.mp ht).le]; exact fun u hu => le_trans hy hu.1)).intervalIntegrable)
        have hDKsplit : A y + DK p v y t = A t :=
          intervalIntegral.integral_add_adjacent_intervals
            (((hDkc p hp v).mono (by rw [uIcc_of_le hy]; exact Icc_subset_Ici_self)).intervalIntegrable)
            (((hDkc p hp v).mono (by rw [uIcc_of_le (mem_Ioi.mp ht).le]; exact fun u hu => le_trans hy hu.1)).intervalIntegrable)
        have hexp : exp (-K p y t) = exp (B y) * exp (-B t) := by
          rw [← exp_add]; congr 1; linarith
        dsimp only [J]
        rw [hexp]
        have hDK : DK p v y t = A t - A y := by linarith
        rw [hDK]; ring
      rw [setIntegral_congr_fun measurableSet_Ioi hyt_eq, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_add ((hint1.mono_set (Ioi_subset_Ioi hy)).const_mul (A y))
          (hint2.mono_set (Ioi_subset_Ioi hy)),
        MeasureTheory.integral_const_mul]
      ring
    refine ContinuousOn.congr ?_ heq_split
    have h1 : ContinuousOn (fun y : ℝ => (1 + y) * exp (B y)) (Ici 0) :=
      (continuousOn_const.add continuousOn_id).mul (continuous_exp.comp_continuousOn hBc)
    have h2 : ContinuousOn (fun y : ℝ => A y * (∫ t in Ioi y, exp (-B t) * g p t) +
        ∫ t in Ioi y, J p v 0 t) (Ici 0) :=
      (hAc.mul (continuousOn_integral_Ioi_of_integrableOn hint1)).add
        (continuousOn_integral_Ioi_of_integrableOn hint2)
    exact h1.mul h2
  -- Build the candidate Fréchet derivative `DΦ` and apply `isC1LipAt_bcf_of_segment_deriv`
  have hD_norm_bd : ∀ p ∈ ball p₀ r, ∀ v : X, ∀ y : Ici (0 : ℝ),
      |(1 + (y : ℝ)) * ∫ t in Ioi (y : ℝ), J p v y t| ≤ C1 * ‖v‖ := by
    intro p hp v y
    have hy : 0 ≤ (y : ℝ) := y.2
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 1 + y)]
    have hmono : |∫ t in Ioi (y : ℝ), J p v y t| ≤ ∫ t in Ioi (y : ℝ), C1 * ‖v‖ / (1 + t) ^ 2 := by
      have h1 := MeasureTheory.norm_integral_le_integral_norm (f := J p v y)
        (μ := volume.restrict (Ioi (y : ℝ)))
      rw [Real.norm_eq_abs] at h1
      refine h1.trans (setIntegral_mono_on (hJ_int p hp v y hy).norm
        (((hint_invsq y hy).const_mul (C1 * ‖v‖)).congr (Eventually.of_forall fun t => by ring))
        measurableSet_Ioi fun t ht => ?_)
      rw [Real.norm_eq_abs]
      exact hJ_bd p hp v hy (mem_Ioi.mp ht).le
    have heq : (∫ t in Ioi (y : ℝ), C1 * ‖v‖ / (1 + t) ^ 2) = C1 * ‖v‖ * (1 / (1 + y)) := by
      have : (fun t : ℝ => C1 * ‖v‖ / (1 + t) ^ 2) = fun t => (C1 * ‖v‖) * (1 / (1 + t) ^ 2) := by
        ext t; ring
      rw [this, MeasureTheory.integral_const_mul, integral_inv_one_add_sq hy]
    rw [heq] at hmono
    calc (1 + (y : ℝ)) * |∫ t in Ioi (y : ℝ), J p v y t|
        ≤ (1 + (y : ℝ)) * (C1 * ‖v‖ * (1 / (1 + y))) :=
          mul_le_mul_of_nonneg_left hmono (by linarith)
      _ = C1 * ‖v‖ := by field_simp [show (1 + (y : ℝ)) ≠ 0 by linarith]
  let DΦ : X → (X →L[ℝ] (Ici (0 : ℝ) →ᵇ ℝ)) := fun p =>
    if hp : p ∈ ball p₀ r then
      LinearMap.mkContinuous
        { toFun := fun v =>
            BoundedContinuousFunction.mkOfBound
              ⟨fun y => (1 + (y : ℝ)) * ∫ t in Ioi (y : ℝ), J p v y t,
                (hDcont p hp v).comp_continuous continuous_subtype_val (fun y => y.2)⟩
              (2 * C1 * ‖v‖)
              (fun y₁ y₂ => by
                rw [Real.dist_eq]
                calc |(1 + (y₁ : ℝ)) * (∫ t in Ioi (y₁ : ℝ), J p v y₁ t) -
                        (1 + (y₂ : ℝ)) * (∫ t in Ioi (y₂ : ℝ), J p v y₂ t)|
                    ≤ |(1 + (y₁ : ℝ)) * ∫ t in Ioi (y₁ : ℝ), J p v y₁ t| +
                        |(1 + (y₂ : ℝ)) * ∫ t in Ioi (y₂ : ℝ), J p v y₂ t| := abs_sub _ _
                  _ ≤ C1 * ‖v‖ + C1 * ‖v‖ := add_le_add (hD_norm_bd p hp v y₁) (hD_norm_bd p hp v y₂)
                  _ = 2 * C1 * ‖v‖ := by ring)
          map_add' := fun v₁ v₂ => by
            ext y
            have hy : 0 ≤ (y : ℝ) := y.2
            have heq : ∀ t ∈ Ioi (y : ℝ), J p (v₁ + v₂) y t = J p v₁ y t + J p v₂ y t := by
              intro t ht
              have ht0 : 0 ≤ t := le_trans hy (mem_Ioi.mp ht).le
              have hDKadd : DK p (v₁ + v₂) y t = DK p v₁ y t + DK p v₂ y t := by
                dsimp only [DK]
                rw [← intervalIntegral.integral_add
                  (((hDkc p hp v₁).mono (by rw [uIcc_of_le (mem_Ioi.mp ht).le]; exact fun u hu => le_trans hy hu.1)).intervalIntegrable)
                  (((hDkc p hp v₂).mono (by rw [uIcc_of_le (mem_Ioi.mp ht).le]; exact fun u hu => le_trans hy hu.1)).intervalIntegrable)]
                refine intervalIntegral.integral_congr fun u hu => ?_
                rw [uIcc_of_le (mem_Ioi.mp ht).le] at hu
                exact (hk.hlin p hp u (le_trans hy hu.1)).map_add v₁ v₂
              have hDgadd : Dg p (v₁ + v₂) t = Dg p v₁ t + Dg p v₂ t :=
                (hg.hlin p hp t ht0).map_add v₁ v₂
              dsimp only [J]; rw [hDKadd, hDgadd]; ring
            change (1 + (y : ℝ)) * (∫ t in Ioi (y : ℝ), J p (v₁ + v₂) y t) =
              (1 + (y : ℝ)) * (∫ t in Ioi (y : ℝ), J p v₁ y t) +
              (1 + (y : ℝ)) * (∫ t in Ioi (y : ℝ), J p v₂ y t)
            rw [setIntegral_congr_fun measurableSet_Ioi heq,
              MeasureTheory.integral_add (hJ_int p hp v₁ y hy) (hJ_int p hp v₂ y hy), mul_add]
          map_smul' := fun c v => by
            ext y
            have hy : 0 ≤ (y : ℝ) := y.2
            have heq : ∀ t ∈ Ioi (y : ℝ), J p (c • v) y t = c * J p v y t := by
              intro t ht
              have ht0 : 0 ≤ t := le_trans hy (mem_Ioi.mp ht).le
              have hDKsmul : DK p (c • v) y t = c * DK p v y t := by
                dsimp only [DK]
                rw [← intervalIntegral.integral_const_mul]
                refine intervalIntegral.integral_congr fun u hu => ?_
                rw [uIcc_of_le (mem_Ioi.mp ht).le] at hu
                simpa using (hk.hlin p hp u (le_trans hy hu.1)).map_smul c v
              have hDgsmul : Dg p (c • v) t = c * Dg p v t := by
                simpa using (hg.hlin p hp t ht0).map_smul c v
              dsimp only [J]; rw [hDKsmul, hDgsmul]; ring
            change (1 + (y : ℝ)) * (∫ t in Ioi (y : ℝ), J p (c • v) y t) =
              c * ((1 + (y : ℝ)) * ∫ t in Ioi (y : ℝ), J p v y t)
            rw [setIntegral_congr_fun measurableSet_Ioi heq, MeasureTheory.integral_const_mul]
            ring }
        C1
        (fun v => BoundedContinuousFunction.norm_le (by positivity) |>.mpr fun y => by
          simpa [Real.norm_eq_abs] using hD_norm_bd p hp v y)
    else 0
  have hDΦ_apply : ∀ p (hp : p ∈ ball p₀ r) (v : X) (y : Ici (0 : ℝ)),
      DΦ p v y = (1 + (y : ℝ)) * ∫ t in Ioi (y : ℝ), J p v y t := by
    intro p hp v y; dsimp only [DΦ]; split_ifs; rfl
  -- Verify the two hypotheses of `isC1LipAt_bcf_of_segment_deriv`
  refine (isC1LipAt_bcf_of_segment_deriv (DΦ := DΦ) hk.hr hC2 ?_ ?_).2.2
  · -- Segment differentiation via dominated convergence on `Ioi y`
    intro p hp v hs y s₀ hs₀
    have hy : 0 ≤ (y : ℝ) := y.2
    have hopen : IsOpen {τ : ℝ | p + τ • v ∈ ball p₀ r} :=
      isOpen_ball.preimage (continuous_const.add (continuous_id.smul continuous_const))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds (hs s₀ hs₀))
    have hcongr : (fun τ : ℝ => Φ (p + τ • v) y) =ᶠ[𝓝 s₀]
        fun τ => (1 + (y : ℝ)) * ∫ t in Ioi (y : ℝ), exp (-K (p + τ • v) y t) * g (p + τ • v) t := by
      filter_upwards [ball_mem_nhds s₀ hδ] with τ hτ
      exact hΦ _ (hball hτ) y
    rw [hDΦ_apply _ (hs s₀ hs₀) v y]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hcongr
    have hderiv_int := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Ioi (y : ℝ))) (x₀ := s₀) (s := ball s₀ δ)
      (F := fun τ t => exp (-K (p + τ • v) y t) * g (p + τ • v) t)
      (F' := fun τ t => J (p + τ • v) v y t)
      (bound := fun t => C1 * ‖v‖ / (1 + t) ^ 2)
      (ball_mem_nhds s₀ hδ)
      (by
        filter_upwards [ball_mem_nhds s₀ hδ] with τ hτ
        have hmem := hball hτ
        have hcK : ContinuousOn (fun t => K (p + τ • v) y t) (Ioi y) := by
          intro t₀ ht₀
          have hsub : uIcc (y : ℝ) (t₀ + 1) ⊆ Ici 0 := by
            rw [uIcc_of_le (by linarith [mem_Ioi.mp ht₀])]; exact fun u hu => le_trans hy hu.1
          have hprim := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := y)
            (b := t₀ + 1) (((hkc _ hmem).mono hsub).integrableOn_Icc)
          rw [uIcc_of_le (by linarith [mem_Ioi.mp ht₀])] at hprim
          exact (hprim.continuousAt (Icc_mem_nhds (mem_Ioi.mp ht₀) (by linarith))).continuousWithinAt
        have hsub : Ioi (y : ℝ) ⊆ Ici 0 := fun t ht => le_trans hy (mem_Ioi.mp ht).le
        exact ((continuous_exp.comp_continuousOn hcK.neg).mul
          ((hgc _ hmem).mono hsub)).aestronglyMeasurable measurableSet_Ioi)
      (by
        refine Integrable.mono' ((hint_invsq y hy).const_mul Mg0) ?_ ?_
        · have hmem := hs s₀ hs₀
          have hcK : ContinuousOn (fun t => K (p + s₀ • v) y t) (Ioi y) := by
            intro t₀ ht₀
            have hsub : uIcc (y : ℝ) (t₀ + 1) ⊆ Ici 0 := by
              rw [uIcc_of_le (by linarith [mem_Ioi.mp ht₀])]; exact fun u hu => le_trans hy hu.1
            have hprim := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := y)
              (b := t₀ + 1) (((hkc _ hmem).mono hsub).integrableOn_Icc)
            rw [uIcc_of_le (by linarith [mem_Ioi.mp ht₀])] at hprim
            exact (hprim.continuousAt (Icc_mem_nhds (mem_Ioi.mp ht₀) (by linarith))).continuousWithinAt
          have hsub : Ioi (y : ℝ) ⊆ Ici 0 := fun t ht => le_trans hy (mem_Ioi.mp ht).le
          exact ((continuous_exp.comp_continuousOn hcK.neg).mul
            ((hgc _ hmem).mono hsub)).aestronglyMeasurable measurableSet_Ioi
        · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
          have hyt : (y : ℝ) ≤ t := (mem_Ioi.mp ht).le
          have hKnn : 0 ≤ K (p + s₀ • v) y t := le_trans (hK0_nn hy hyt) (hK_ge _ (hs s₀ hs₀) hy hyt)
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
          calc exp (-K (p + s₀ • v) y t) * |g (p + s₀ • v) t|
              ≤ 1 * (Mg0 * (1 / (1 + t) ^ 2)) :=
                mul_le_mul (exp_le_one_iff.mpr (by linarith)) (bg0 _ (hs s₀ hs₀) t (le_trans hy hyt))
                  (abs_nonneg _) zero_le_one
            _ = Mg0 * (1 / (1 + t) ^ 2) := one_mul _)
      (hJ_int _ (hs s₀ hs₀) v y hy).aestronglyMeasurable
      (by
        refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht τ hτ => ?_)
        rw [Real.norm_eq_abs]
        exact hJ_bd _ (hball hτ) v hy (mem_Ioi.mp ht).le)
      (((hint_invsq y hy).const_mul (C1 * ‖v‖)).congr (Eventually.of_forall fun t => by ring))
      (by
        refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht τ hτ => ?_)
        have hyt : (y : ℝ) ≤ t := (mem_Ioi.mp ht).le
        have hmem : p + τ • v ∈ ball p₀ r := hball hτ
        have hopen2 : IsOpen {z : ℝ | p + (τ + z) • v ∈ ball p₀ r} :=
          isOpen_ball.preimage (continuous_const.add
            ((continuous_const.add continuous_id).smul continuous_const))
        have h0mem : (0 : ℝ) ∈ {z : ℝ | p + (τ + z) • v ∈ ball p₀ r} := by simpa using hmem
        obtain ⟨η, hη, hηsub⟩ := Metric.mem_nhds_iff.mp (hopen2.mem_nhds h0mem)
        have hseg2 : ∀ s ∈ Icc (0 : ℝ) 1, (p + τ • v) + s • ((η / 2) • v) ∈ ball p₀ r := by
          intro s hsm
          have hdist : dist (s * (η / 2)) 0 < η := by
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hsm.1 (by positivity))]
            nlinarith [hsm.2]
          have hmem' := hηsub hdist
          have heq : p + (τ + s * (η / 2)) • v = (p + τ • v) + s • ((η / 2) • v) := by
            rw [add_smul, mul_smul, add_assoc]
          rwa [← heq]
        have hdK0 := hasDerivAt_intervalIntegral_seg hk hkc hDkc
          (fun a b _ _ => (by fun_prop : Continuous fun u : ℝ => 1 + u).intervalIntegrable a b)
          hseg2 hy hyt (left_mem_Icc.mpr zero_le_one)
        simp only [zero_smul, add_zero] at hdK0
        have hdK : HasDerivAt (fun z : ℝ => K (p + z • v) y t) (DK (p + τ • v) v y t) τ := by
          have hdK0' : HasDerivAt
              (fun τ₁ : ℝ => ∫ u in (y : ℝ)..t, k ((p + τ • v) + τ₁ • ((η / 2) • v)) u)
              (∫ u in (y : ℝ)..t, Dk (p + τ • v) ((η / 2) • v) u) ((τ - τ) / (η / 2)) := by
            simpa using hdK0
          have hcomp := hdK0'.comp τ (((hasDerivAt_id' τ).sub_const τ).div_const (η / 2))
          refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)).congr_deriv ?_
          · dsimp only [Function.comp_apply, K]; congr 1; ext u; congr 1
            rw [smul_smul, div_mul_cancel₀ _ (by positivity), sub_smul]; abel
          · have hDKsmul : (∫ u in (y : ℝ)..t, Dk (p + τ • v) ((η / 2) • v) u) =
                (η / 2) * DK (p + τ • v) v y t := by
              dsimp only [DK]
              rw [← intervalIntegral.integral_const_mul]
              refine intervalIntegral.integral_congr fun u hu => ?_
              rw [uIcc_of_le hyt] at hu
              simpa using (hk.hlin _ hmem u (le_trans hy hu.1)).map_smul (η / 2) v
            rw [hDKsmul]
            field_simp [hη.ne']
        have hdg0 := hg.hseg (p + τ • v) hmem ((η / 2) • v) hseg2 t (le_trans hy hyt) 0
          (left_mem_Icc.mpr zero_le_one)
        simp only [zero_smul, add_zero] at hdg0
        have hdg : HasDerivAt (fun z : ℝ => g (p + z • v) t) (Dg (p + τ • v) v t) τ := by
          have hdg0' : HasDerivAt
              (fun τ₁ : ℝ => g ((p + τ • v) + τ₁ • ((η / 2) • v)) t)
              (Dg (p + τ • v) ((η / 2) • v) t) ((τ - τ) / (η / 2)) := by
            simpa using hdg0
          have hcomp := hdg0'.comp τ (((hasDerivAt_id' τ).sub_const τ).div_const (η / 2))
          refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)).congr_deriv ?_
          · dsimp only [Function.comp_apply]; congr 1
            rw [smul_smul, div_mul_cancel₀ _ (by positivity), sub_smul]; abel
          · have hsmul := (hg.hlin _ hmem t (le_trans hy hyt)).map_smul (η / 2) v
            rw [hsmul, smul_eq_mul]
            field_simp [hη.ne']
        exact ((hdK.fun_neg.exp).mul hdg).congr_deriv (by dsimp only [J]; ring))
    exact hderiv_int.2.const_mul (1 + (y : ℝ))
  · -- Pointwise Lipschitz bound on `DΦ`
    intro p₁ hp₁ p₂ hp₂ v y
    have hy : 0 ≤ (y : ℝ) := y.2
    rw [hDΦ_apply p₁ hp₁ v y, hDΦ_apply p₂ hp₂ v y, ← mul_sub, abs_mul,
      abs_of_pos (by linarith : (0 : ℝ) < 1 + y),
      ← MeasureTheory.integral_sub (hJ_int p₁ hp₁ v y hy) (hJ_int p₂ hp₂ v y hy)]
    have hmono : |∫ t in Ioi (y : ℝ), (J p₁ v y t - J p₂ v y t)| ≤
        ∫ t in Ioi (y : ℝ), C2 * ‖p₁ - p₂‖ * ‖v‖ / (1 + t) ^ 2 := by
      have h1 := MeasureTheory.norm_integral_le_integral_norm
        (f := fun t => J p₁ v y t - J p₂ v y t) (μ := volume.restrict (Ioi (y : ℝ)))
      rw [Real.norm_eq_abs] at h1
      refine h1.trans (setIntegral_mono_on
        ((hJ_int p₁ hp₁ v y hy).sub (hJ_int p₂ hp₂ v y hy)).norm
        (((hint_invsq y hy).const_mul (C2 * ‖p₁ - p₂‖ * ‖v‖)).congr
          (Eventually.of_forall fun t => by ring))
        measurableSet_Ioi fun t ht => ?_)
      rw [Real.norm_eq_abs]
      exact hJ_lip p₁ hp₁ p₂ hp₂ v hy (mem_Ioi.mp ht).le
    have heq : (∫ t in Ioi (y : ℝ), C2 * ‖p₁ - p₂‖ * ‖v‖ / (1 + t) ^ 2) =
        C2 * ‖p₁ - p₂‖ * ‖v‖ * (1 / (1 + y)) := by
      have : (fun t : ℝ => C2 * ‖p₁ - p₂‖ * ‖v‖ / (1 + t) ^ 2) =
          fun t => (C2 * ‖p₁ - p₂‖ * ‖v‖) * (1 / (1 + t) ^ 2) := by ext t; ring
      rw [this, MeasureTheory.integral_const_mul, integral_inv_one_add_sq hy]
    rw [heq] at hmono
    calc (1 + (y : ℝ)) * |∫ t in Ioi (y : ℝ), (J p₁ v y t - J p₂ v y t)|
        ≤ (1 + (y : ℝ)) * (C2 * ‖p₁ - p₂‖ * ‖v‖ * (1 / (1 + y))) :=
          mul_le_mul_of_nonneg_left hmono (by linarith)
      _ = C2 * ‖p₁ - p₂‖ * ‖v‖ := by field_simp [show (1 + (y : ℝ)) ≠ 0 by linarith]

end BackIntegralC1Lip

/-! ### Gaussian-kernel temperature integral operator (`isC1LipAt_gauss_integral`) -/

section GaussIntegralC1Lip

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Helper bound on `∫_{u > 0} e^{-c u} ((1 + y) u + u²) ^ m du` for `c = aStar (1 + y)`. -/
lemma integral_gauss_poly_le {aStar y : ℝ} (ha : 0 < aStar) (hy : 0 ≤ y) :
    (∫ u in Ioi (0 : ℝ), exp (-(aStar * (1 + y) * u))) = 1 / (aStar * (1 + y)) ∧
    (∫ u in Ioi (0 : ℝ), ((1 + y) * u + u ^ 2) * exp (-(aStar * (1 + y) * u))) ≤
      (1 / aStar ^ 2 + 2 / aStar ^ 3) / (1 + y) ∧
    (∫ u in Ioi (0 : ℝ), ((1 + y) * u + u ^ 2) ^ 2 * exp (-(aStar * (1 + y) * u))) ≤
      (4 / aStar ^ 3 + 48 / aStar ^ 5) / (1 + y) := by
  set c : ℝ := aStar * (1 + y) with hcdef
  have h1y : 1 ≤ 1 + y := by linarith
  have h1y_pos : 0 < 1 + y := by linarith
  have hc : 0 < c := by positivity
  have h0 : ∫ u in Ioi (0 : ℝ), exp (-(c * u)) = 1 / c := by
    simpa [Nat.factorial] using integral_pow_mul_exp_neg_mul hc 0
  have h1 : ∫ u in Ioi (0 : ℝ), u ^ 1 * exp (-(c * u)) = 1 / c ^ 2 := by
    have := integral_pow_mul_exp_neg_mul hc 1
    simpa only [Nat.factorial, mul_one, Nat.cast_one, Nat.reduceAdd] using this
  have h2 : ∫ u in Ioi (0 : ℝ), u ^ 2 * exp (-(c * u)) = 2 / c ^ 3 := by
    have := integral_pow_mul_exp_neg_mul hc 2
    have hf2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [hf2] at this; exact this
  have h4 : ∫ u in Ioi (0 : ℝ), u ^ 4 * exp (-(c * u)) = 24 / c ^ 5 := by
    have := integral_pow_mul_exp_neg_mul hc 4
    have hf4 : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [hf4] at this; exact this
  refine ⟨h0, ?_, ?_⟩
  · have hi1 := (integrableOn_pow_mul_exp_neg_mul hc 1).const_mul (1 + y)
    have hi2 := integrableOn_pow_mul_exp_neg_mul hc 2
    have heq : (fun u : ℝ => ((1 + y) * u + u ^ 2) * exp (-(c * u))) =
        fun u => (1 + y) * (u ^ 1 * exp (-(c * u))) + u ^ 2 * exp (-(c * u)) := by
      ext u; ring
    rw [heq, MeasureTheory.integral_add hi1 hi2, MeasureTheory.integral_const_mul, h1, h2]
    have ht1 : (1 + y) * (1 / c ^ 2) = 1 / aStar ^ 2 / (1 + y) := by
      rw [hcdef]; field_simp [ha.ne', h1y_pos.ne']
    have ht2 : 2 / c ^ 3 ≤ 2 / aStar ^ 3 / (1 + y) := by
      rw [hcdef]
      have hpow : 1 + y ≤ (1 + y) ^ 3 := by
        have hsq : 1 ≤ (1 + y) ^ 2 := one_le_pow₀ h1y
        nlinarith
      calc 2 / (aStar * (1 + y)) ^ 3 = 2 / (aStar ^ 3 * (1 + y) ^ 3) := by ring
        _ ≤ 2 / (aStar ^ 3 * (1 + y)) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity)
              (mul_le_mul_of_nonneg_left hpow (by positivity))
        _ = 2 / aStar ^ 3 / (1 + y) := by rw [div_div]
    linarith [show (1 / aStar ^ 2 + 2 / aStar ^ 3) / (1 + y) =
      1 / aStar ^ 2 / (1 + y) + 2 / aStar ^ 3 / (1 + y) by ring]
  · have hi2 := (integrableOn_pow_mul_exp_neg_mul hc 2).const_mul (2 * (1 + y) ^ 2)
    have hi4 := (integrableOn_pow_mul_exp_neg_mul hc 4).const_mul 2
    have hle : ∀ u ∈ Ioi (0 : ℝ), ((1 + y) * u + u ^ 2) ^ 2 * exp (-(c * u)) ≤
        2 * (1 + y) ^ 2 * (u ^ 2 * exp (-(c * u))) + 2 * (u ^ 4 * exp (-(c * u))) := by
      intro u _
      have hsq : ((1 + y) * u + u ^ 2) ^ 2 ≤ 2 * ((1 + y) * u) ^ 2 + 2 * (u ^ 2) ^ 2 := by
        nlinarith [sq_nonneg ((1 + y) * u - u ^ 2)]
      have hm := mul_le_mul_of_nonneg_right hsq (exp_pos (-(c * u))).le
      linarith
    have hadd_int : IntegrableOn (fun u => 2 * (1 + y) ^ 2 * (u ^ 2 * exp (-(c * u))) +
        2 * (u ^ 4 * exp (-(c * u)))) (Ioi 0) := hi2.add hi4
    have hintL : IntegrableOn (fun u => ((1 + y) * u + u ^ 2) ^ 2 * exp (-(c * u))) (Ioi 0) := by
      refine Integrable.mono' hadd_int
        (by fun_prop : Continuous fun u : ℝ => ((1 + y) * u + u ^ 2) ^ 2 * exp (-(c * u))).aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hle u hu
    have hmono := setIntegral_mono_on hintL hadd_int measurableSet_Ioi hle
    rw [MeasureTheory.integral_add hi2 hi4, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, h2, h4] at hmono
    have ht1 : 2 * (1 + y) ^ 2 * (2 / c ^ 3) = 4 / aStar ^ 3 / (1 + y) := by
      rw [hcdef]; field_simp [ha.ne', h1y_pos.ne']; ring
    have ht2 : 2 * (24 / c ^ 5) ≤ 48 / aStar ^ 5 / (1 + y) := by
      rw [hcdef]
      have hpow : 1 + y ≤ (1 + y) ^ 5 := by
        have h2' : 1 ≤ (1 + y) ^ 4 := one_le_pow₀ h1y
        nlinarith
      calc 2 * (24 / (aStar * (1 + y)) ^ 5) = 48 / (aStar ^ 5 * (1 + y) ^ 5) := by ring
        _ ≤ 48 / (aStar ^ 5 * (1 + y)) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity)
              (mul_le_mul_of_nonneg_left hpow (by positivity))
        _ = 48 / aStar ^ 5 / (1 + y) := by rw [div_div]
    linarith [show (4 / aStar ^ 3 + 48 / aStar ^ 5) / (1 + y) =
      4 / aStar ^ 3 / (1 + y) + 48 / aStar ^ 5 / (1 + y) by ring]

set_option maxHeartbeats 1200000 in
/-- **Gaussian-kernel temperature integral operator is `C^{1,1}` into `Ici (0 : ℝ) →ᵇ ℝ`**:
for `a, R` with `WDeriv` of weight `1` (`a ≥ aStar > 0`, `R ≥ 1`) and `r_fun` with `WDeriv` of
weight `(1 + t) ^ (-5 / 4 : ℝ)`,
`Ψ(p)(y) = (1 + y)² ∫_{u > 0} exp(-a(p) ((R(p) + y) u + u² / 2)) r_fun(p, y + u) du`
is `IsC1LipAt` at `p₀`. -/
theorem isC1LipAt_gauss_integral {p₀ : X} {r aStar : ℝ} (haStar : 0 < aStar)
    {a R : X → ℝ} {Da DR : X → X → ℝ}
    (ha : WDeriv p₀ r (fun p _ => a p) (fun p v _ => Da p v) (fun _ => 1))
    (hR : WDeriv p₀ r (fun p _ => R p) (fun p v _ => DR p v) (fun _ => 1))
    (ha_low : ∀ p ∈ ball p₀ r, aStar ≤ a p)
    (hR_low : ∀ p ∈ ball p₀ r, 1 ≤ R p)
    {rf : X → ℝ → ℝ} {Drf : X → X → ℝ → ℝ}
    (hrf : WDeriv p₀ r rf Drf (fun t => (1 + t) ^ (-(5 / 4 : ℝ))))
    (hrfc : ∀ p ∈ ball p₀ r, ContinuousOn (rf p) (Ici 0))
    (hDrfc : ∀ p ∈ ball p₀ r, ∀ v : X, ContinuousOn (Drf p v) (Ici 0))
    {Ψ : X → (Ici (0 : ℝ) →ᵇ ℝ)}
    (hΨ : ∀ p ∈ ball p₀ r, ∀ y : Ici (0 : ℝ),
      Ψ p y = (1 + (y : ℝ)) ^ 2 *
        ∫ u in Ioi (0 : ℝ), exp (-a p * ((R p + y) * u + u ^ 2 / 2)) * rf p (y + u)) :
    IsC1LipAt Ψ p₀ := by
  classical
  obtain ⟨Ma0, Ma1, Ma2, hMa0, hMa1, hMa2, ba0, ba1, ba2⟩ := ha.hbd
  obtain ⟨La, hLa, hlipa⟩ := ha.lip
  obtain ⟨MR0, MR1, MR2, hMR0, hMR1, hMR2, bR0, bR1, bR2⟩ := hR.hbd
  obtain ⟨LR, hLR, hlipR⟩ := hR.lip
  obtain ⟨Mr0, Mr1, Mr2, hMr0, hMr1, hMr2, br0, br1, br2⟩ := hrf.hbd
  obtain ⟨Lr, hLr, hlipr⟩ := hrf.lip
  let Eg : X → ℝ → ℝ → ℝ := fun p y u => a p * ((R p + y) * u + u ^ 2 / 2)
  let DEg : X → X → ℝ → ℝ → ℝ := fun p v y u =>
    Da p v * ((R p + y) * u + u ^ 2 / 2) + a p * DR p v * u
  -- Exponent bounds in terms of `P(y, u) = (1 + y) u + u²`
  have hEg_ge : ∀ p ∈ ball p₀ r, ∀ {y u : ℝ}, 0 ≤ y → 0 ≤ u →
      aStar * (1 + y) * u ≤ Eg p y u := by
    intro p hp y u hy hu
    dsimp only [Eg]
    have h1 : 1 + y ≤ R p + y := by linarith [hR_low p hp]
    have h2 : (1 + y) * u ≤ (R p + y) * u + u ^ 2 / 2 := by nlinarith [sq_nonneg u]
    have h3 : aStar * ((1 + y) * u) ≤ a p * ((R p + y) * u + u ^ 2 / 2) :=
      mul_le_mul (ha_low p hp) h2 (by positivity) (le_trans haStar.le (ha_low p hp))
    linarith
  have hR_le : ∀ p ∈ ball p₀ r, R p ≤ MR0 := fun p hp => by
    have := bR0 p hp 0 le_rfl; simp only [mul_one] at this; exact (le_abs_self _).trans this
  have hR_poly : ∀ p ∈ ball p₀ r, ∀ {y u : ℝ}, 0 ≤ y → 0 ≤ u →
      (R p + y) * u + u ^ 2 / 2 ≤ (MR0 + 1) * ((1 + y) * u + u ^ 2) := by
    intro p hp y u hy hu
    have h1 : R p + y ≤ (MR0 + 1) * (1 + y) := by
      have := hR_le p hp; nlinarith
    nlinarith [sq_nonneg u]
  set CE1 : ℝ := Ma1 * (MR0 + 1) + Ma0 * MR1 with hCE1def
  have hCE1 : 0 ≤ CE1 := by rw [hCE1def]; positivity
  set CE_lip : ℝ := La * (MR0 + 1) + Ma0 * LR with hCElipdef
  have hCE_lip : 0 ≤ CE_lip := by rw [hCElipdef]; positivity
  set CE2 : ℝ := Ma2 * (MR0 + 1) + Ma1 * LR + La * MR1 + Ma0 * MR2 with hCE2def
  have hCE2 : 0 ≤ CE2 := by rw [hCE2def]; positivity
  have hDEg_bd : ∀ p ∈ ball p₀ r, ∀ v : X, ∀ {y u : ℝ}, 0 ≤ y → 0 ≤ u →
      |DEg p v y u| ≤ CE1 * ((1 + y) * u + u ^ 2) * ‖v‖ := by
    intro p hp v y u hy hu
    have hDa : |Da p v| ≤ Ma1 * ‖v‖ := by simpa using ba1 p hp v 0 le_rfl
    have hDR : |DR p v| ≤ MR1 * ‖v‖ := by simpa using bR1 p hp v 0 le_rfl
    have ha0 : |a p| ≤ Ma0 := by simpa using ba0 p hp 0 le_rfl
    have hRp : 0 ≤ (R p + y) * u + u ^ 2 / 2 := by have := hR_low p hp; positivity
    have hule : u ≤ (1 + y) * u + u ^ 2 := by nlinarith [sq_nonneg u]
    dsimp only [DEg]
    have t1 : |Da p v * ((R p + y) * u + u ^ 2 / 2)| ≤
        Ma1 * (MR0 + 1) * ((1 + y) * u + u ^ 2) * ‖v‖ := by
      rw [abs_mul, abs_of_nonneg hRp]
      calc |Da p v| * ((R p + y) * u + u ^ 2 / 2)
          ≤ (Ma1 * ‖v‖) * ((MR0 + 1) * ((1 + y) * u + u ^ 2)) :=
            mul_le_mul hDa (hR_poly p hp hy hu) hRp (by positivity)
        _ = Ma1 * (MR0 + 1) * ((1 + y) * u + u ^ 2) * ‖v‖ := by ring
    have t2 : |a p * DR p v * u| ≤ Ma0 * MR1 * ((1 + y) * u + u ^ 2) * ‖v‖ := by
      rw [abs_mul, abs_mul, abs_of_nonneg hu]
      calc |a p| * |DR p v| * u ≤ Ma0 * (MR1 * ‖v‖) * ((1 + y) * u + u ^ 2) :=
            mul_le_mul (mul_le_mul ha0 hDR (abs_nonneg _) hMa0) hule hu (by positivity)
        _ = Ma0 * MR1 * ((1 + y) * u + u ^ 2) * ‖v‖ := by ring
    have htri := abs_add_le (Da p v * ((R p + y) * u + u ^ 2 / 2)) (a p * DR p v * u)
    rw [hCE1def]; linarith
  have hEg_lip : ∀ p₁ ∈ ball p₀ r, ∀ p₂ ∈ ball p₀ r, ∀ {y u : ℝ}, 0 ≤ y → 0 ≤ u →
      |Eg p₁ y u - Eg p₂ y u| ≤ CE_lip * ((1 + y) * u + u ^ 2) * ‖p₁ - p₂‖ := by
    intro p₁ hp₁ p₂ hp₂ y u hy hu
    have hsp : Eg p₁ y u - Eg p₂ y u =
        (a p₁ - a p₂) * ((R p₁ + y) * u + u ^ 2 / 2) + a p₂ * (R p₁ - R p₂) * u := by
      dsimp only [Eg]; ring
    rw [hsp]
    have hRp : 0 ≤ (R p₁ + y) * u + u ^ 2 / 2 := by have := hR_low p₁ hp₁; positivity
    have hule : u ≤ (1 + y) * u + u ^ 2 := by nlinarith [sq_nonneg u]
    have t1 : |(a p₁ - a p₂) * ((R p₁ + y) * u + u ^ 2 / 2)| ≤
        La * (MR0 + 1) * ((1 + y) * u + u ^ 2) * ‖p₁ - p₂‖ := by
      rw [abs_mul, abs_of_nonneg hRp]
      have hla : |a p₁ - a p₂| ≤ La * ‖p₁ - p₂‖ := by simpa using hlipa p₁ hp₁ p₂ hp₂ 0 le_rfl
      calc |a p₁ - a p₂| * ((R p₁ + y) * u + u ^ 2 / 2)
          ≤ (La * ‖p₁ - p₂‖) * ((MR0 + 1) * ((1 + y) * u + u ^ 2)) :=
            mul_le_mul hla (hR_poly p₁ hp₁ hy hu) hRp (by positivity)
        _ = La * (MR0 + 1) * ((1 + y) * u + u ^ 2) * ‖p₁ - p₂‖ := by ring
    have t2 : |a p₂ * (R p₁ - R p₂) * u| ≤ Ma0 * LR * ((1 + y) * u + u ^ 2) * ‖p₁ - p₂‖ := by
      rw [abs_mul, abs_mul, abs_of_nonneg hu]
      have ha0 : |a p₂| ≤ Ma0 := by simpa using ba0 p₂ hp₂ 0 le_rfl
      have hlr : |R p₁ - R p₂| ≤ LR * ‖p₁ - p₂‖ := by simpa using hlipR p₁ hp₁ p₂ hp₂ 0 le_rfl
      calc |a p₂| * |R p₁ - R p₂| * u ≤ Ma0 * (LR * ‖p₁ - p₂‖) * ((1 + y) * u + u ^ 2) :=
            mul_le_mul (mul_le_mul ha0 hlr (abs_nonneg _) hMa0) hule hu (by positivity)
        _ = Ma0 * LR * ((1 + y) * u + u ^ 2) * ‖p₁ - p₂‖ := by ring
    have htri := abs_add_le ((a p₁ - a p₂) * ((R p₁ + y) * u + u ^ 2 / 2)) (a p₂ * (R p₁ - R p₂) * u)
    rw [hCElipdef]; linarith
  have hDEg_lip : ∀ p₁ ∈ ball p₀ r, ∀ p₂ ∈ ball p₀ r, ∀ v : X, ∀ {y u : ℝ}, 0 ≤ y → 0 ≤ u →
      |DEg p₁ v y u - DEg p₂ v y u| ≤ CE2 * ((1 + y) * u + u ^ 2) * ‖p₁ - p₂‖ * ‖v‖ := by
    intro p₁ hp₁ p₂ hp₂ v y u hy hu
    have hsp : DEg p₁ v y u - DEg p₂ v y u =
        (Da p₁ v - Da p₂ v) * ((R p₁ + y) * u + u ^ 2 / 2) +
        Da p₂ v * (R p₁ - R p₂) * u +
        (a p₁ - a p₂) * DR p₁ v * u +
        a p₂ * (DR p₁ v - DR p₂ v) * u := by
      dsimp only [DEg]; ring
    rw [hsp]
    have hRp : 0 ≤ (R p₁ + y) * u + u ^ 2 / 2 := by have := hR_low p₁ hp₁; positivity
    have hule : u ≤ (1 + y) * u + u ^ 2 := by nlinarith [sq_nonneg u]
    have hDa2 : |Da p₂ v| ≤ Ma1 * ‖v‖ := by simpa using ba1 p₂ hp₂ v 0 le_rfl
    have hDR1 : |DR p₁ v| ≤ MR1 * ‖v‖ := by simpa using bR1 p₁ hp₁ v 0 le_rfl
    have ha0 : |a p₂| ≤ Ma0 := by simpa using ba0 p₂ hp₂ 0 le_rfl
    have hDaD : |Da p₁ v - Da p₂ v| ≤ Ma2 * ‖p₁ - p₂‖ * ‖v‖ := by
      simpa using ba2 p₁ hp₁ p₂ hp₂ v 0 le_rfl
    have hDRD : |DR p₁ v - DR p₂ v| ≤ MR2 * ‖p₁ - p₂‖ * ‖v‖ := by
      simpa using bR2 p₁ hp₁ p₂ hp₂ v 0 le_rfl
    have hla : |a p₁ - a p₂| ≤ La * ‖p₁ - p₂‖ := by simpa using hlipa p₁ hp₁ p₂ hp₂ 0 le_rfl
    have hlr : |R p₁ - R p₂| ≤ LR * ‖p₁ - p₂‖ := by simpa using hlipR p₁ hp₁ p₂ hp₂ 0 le_rfl
    have t1 : |(Da p₁ v - Da p₂ v) * ((R p₁ + y) * u + u ^ 2 / 2)| ≤
        Ma2 * (MR0 + 1) * ((1 + y) * u + u ^ 2) * ‖p₁ - p₂‖ * ‖v‖ := by
      rw [abs_mul, abs_of_nonneg hRp]
      calc |Da p₁ v - Da p₂ v| * ((R p₁ + y) * u + u ^ 2 / 2)
          ≤ (Ma2 * ‖p₁ - p₂‖ * ‖v‖) * ((MR0 + 1) * ((1 + y) * u + u ^ 2)) :=
            mul_le_mul hDaD (hR_poly p₁ hp₁ hy hu) hRp (by positivity)
        _ = Ma2 * (MR0 + 1) * ((1 + y) * u + u ^ 2) * ‖p₁ - p₂‖ * ‖v‖ := by ring
    have t2 : |Da p₂ v * (R p₁ - R p₂) * u| ≤ Ma1 * LR * ((1 + y) * u + u ^ 2) * ‖p₁ - p₂‖ * ‖v‖ := by
      rw [abs_mul, abs_mul, abs_of_nonneg hu]
      calc |Da p₂ v| * |R p₁ - R p₂| * u ≤ (Ma1 * ‖v‖) * (LR * ‖p₁ - p₂‖) * ((1 + y) * u + u ^ 2) :=
            mul_le_mul (mul_le_mul hDa2 hlr (abs_nonneg _) (by positivity)) hule hu (by positivity)
        _ = Ma1 * LR * ((1 + y) * u + u ^ 2) * ‖p₁ - p₂‖ * ‖v‖ := by ring
    have t3 : |(a p₁ - a p₂) * DR p₁ v * u| ≤ La * MR1 * ((1 + y) * u + u ^ 2) * ‖p₁ - p₂‖ * ‖v‖ := by
      rw [abs_mul, abs_mul, abs_of_nonneg hu]
      calc |a p₁ - a p₂| * |DR p₁ v| * u ≤ (La * ‖p₁ - p₂‖) * (MR1 * ‖v‖) * ((1 + y) * u + u ^ 2) :=
            mul_le_mul (mul_le_mul hla hDR1 (abs_nonneg _) (by positivity)) hule hu (by positivity)
        _ = La * MR1 * ((1 + y) * u + u ^ 2) * ‖p₁ - p₂‖ * ‖v‖ := by ring
    have t4 : |a p₂ * (DR p₁ v - DR p₂ v) * u| ≤ Ma0 * MR2 * ((1 + y) * u + u ^ 2) * ‖p₁ - p₂‖ * ‖v‖ := by
      rw [abs_mul, abs_mul, abs_of_nonneg hu]
      calc |a p₂| * |DR p₁ v - DR p₂ v| * u ≤ Ma0 * (MR2 * ‖p₁ - p₂‖ * ‖v‖) * ((1 + y) * u + u ^ 2) :=
            mul_le_mul (mul_le_mul ha0 hDRD (abs_nonneg _) hMa0) hule hu (by positivity)
        _ = Ma0 * MR2 * ((1 + y) * u + u ^ 2) * ‖p₁ - p₂‖ * ‖v‖ := by ring
    have htri1 := abs_add_le ((Da p₁ v - Da p₂ v) * ((R p₁ + y) * u + u ^ 2 / 2) +
      Da p₂ v * (R p₁ - R p₂) * u + (a p₁ - a p₂) * DR p₁ v * u)
      (a p₂ * (DR p₁ v - DR p₂ v) * u)
    have htri2 := abs_add_le ((Da p₁ v - Da p₂ v) * ((R p₁ + y) * u + u ^ 2 / 2) +
      Da p₂ v * (R p₁ - R p₂) * u) ((a p₁ - a p₂) * DR p₁ v * u)
    have htri3 := abs_add_le ((Da p₁ v - Da p₂ v) * ((R p₁ + y) * u + u ^ 2 / 2))
      (Da p₂ v * (R p₁ - R p₂) * u)
    rw [hCE2def]; linarith
  -- Weight monotonicity `(1 + y + u)^{-5/4} ≤ (1 + y)^{-5/4}`
  have hw_mono : ∀ {y u : ℝ}, 0 ≤ y → 0 ≤ u →
      (1 + (y + u)) ^ (-(5 / 4 : ℝ)) ≤ (1 + y) ^ (-(5 / 4 : ℝ)) := by
    intro y u hy hu
    exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
  have hw_mul : ∀ {y : ℝ}, 0 ≤ y → (1 + y) ^ 2 * ((1 + y) ^ (-(5 / 4 : ℝ)) / (1 + y)) ≤ 1 := by
    intro y hy
    have h1y : 1 ≤ 1 + y := by linarith
    have h1y_pos : 0 < 1 + y := by linarith
    have heq : (1 + y) ^ 2 * ((1 + y) ^ (-(5 / 4 : ℝ)) / (1 + y)) = (1 + y) ^ (-(1 / 4 : ℝ)) := by
      calc (1 + y) ^ 2 * ((1 + y) ^ (-(5 / 4 : ℝ)) / (1 + y))
          = (1 + y) ^ (2 : ℝ) * ((1 + y) ^ (-(5 / 4 : ℝ)) / (1 + y) ^ (1 : ℝ)) := by
            rw [Real.rpow_two, Real.rpow_one]
        _ = (1 + y) ^ (2 : ℝ) * (1 + y) ^ (-(5 / 4 : ℝ) - 1) := by
            rw [← Real.rpow_sub h1y_pos]
        _ = (1 + y) ^ ((2 : ℝ) + (-(5 / 4 : ℝ) - 1)) := by
            rw [← Real.rpow_add h1y_pos]
        _ = (1 + y) ^ (-(1 / 4 : ℝ)) := by congr 1; norm_num
    rw [heq]
    exact Real.rpow_le_one_of_one_le_of_nonpos h1y (by norm_num)
  -- Derivative integrand `G(p, v, y, u)` and its bounds
  let G : X → X → ℝ → ℝ → ℝ := fun p v y u =>
    exp (-Eg p y u) * (-DEg p v y u * rf p (y + u) + Drf p v (y + u))
  have hG_bd : ∀ p ∈ ball p₀ r, ∀ v : X, ∀ {y u : ℝ}, 0 ≤ y → 0 ≤ u →
      |G p v y u| ≤ (1 + y) ^ (-(5 / 4 : ℝ)) * ‖v‖ *
        (CE1 * Mr0 * (((1 + y) * u + u ^ 2) * exp (-(aStar * (1 + y) * u))) +
          Mr1 * exp (-(aStar * (1 + y) * u))) := by
    intro p hp v y u hy hu
    have hwm := hw_mono hy hu
    have hexp : exp (-Eg p y u) ≤ exp (-(aStar * (1 + y) * u)) :=
      exp_le_exp.mpr (by linarith [hEg_ge p hp hy hu])
    have hr0 : |rf p (y + u)| ≤ Mr0 * (1 + y) ^ (-(5 / 4 : ℝ)) :=
      (br0 p hp (y + u) (by linarith)).trans (mul_le_mul_of_nonneg_left hwm hMr0)
    have hr1 : |Drf p v (y + u)| ≤ Mr1 * (1 + y) ^ (-(5 / 4 : ℝ)) * ‖v‖ :=
      (br1 p hp v (y + u) (by linarith)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwm hMr1) (norm_nonneg _))
    dsimp only [G]
    rw [abs_mul, abs_of_pos (exp_pos _)]
    have hsum : |-DEg p v y u * rf p (y + u) + Drf p v (y + u)| ≤
        (1 + y) ^ (-(5 / 4 : ℝ)) * ‖v‖ * (CE1 * Mr0 * ((1 + y) * u + u ^ 2) + Mr1) := by
      have t1 : |-DEg p v y u * rf p (y + u)| ≤
          (1 + y) ^ (-(5 / 4 : ℝ)) * ‖v‖ * (CE1 * Mr0 * ((1 + y) * u + u ^ 2)) := by
        rw [abs_mul, abs_neg]
        calc |DEg p v y u| * |rf p (y + u)|
            ≤ (CE1 * ((1 + y) * u + u ^ 2) * ‖v‖) * (Mr0 * (1 + y) ^ (-(5 / 4 : ℝ))) :=
              mul_le_mul (hDEg_bd p hp v hy hu) hr0 (abs_nonneg _) (by positivity)
          _ = (1 + y) ^ (-(5 / 4 : ℝ)) * ‖v‖ * (CE1 * Mr0 * ((1 + y) * u + u ^ 2)) := by ring
      have htri := abs_add_le (-DEg p v y u * rf p (y + u)) (Drf p v (y + u))
      linarith [show (1 + y) ^ (-(5 / 4 : ℝ)) * ‖v‖ * (CE1 * Mr0 * ((1 + y) * u + u ^ 2) + Mr1) =
        (1 + y) ^ (-(5 / 4 : ℝ)) * ‖v‖ * (CE1 * Mr0 * ((1 + y) * u + u ^ 2)) +
        Mr1 * (1 + y) ^ (-(5 / 4 : ℝ)) * ‖v‖ by ring]
    calc exp (-Eg p y u) * |-DEg p v y u * rf p (y + u) + Drf p v (y + u)|
        ≤ exp (-(aStar * (1 + y) * u)) *
            ((1 + y) ^ (-(5 / 4 : ℝ)) * ‖v‖ * (CE1 * Mr0 * ((1 + y) * u + u ^ 2) + Mr1)) :=
          mul_le_mul hexp hsum (abs_nonneg _) (exp_pos _).le
      _ = (1 + y) ^ (-(5 / 4 : ℝ)) * ‖v‖ *
            (CE1 * Mr0 * (((1 + y) * u + u ^ 2) * exp (-(aStar * (1 + y) * u))) +
              Mr1 * exp (-(aStar * (1 + y) * u))) := by ring
  have hG_lip : ∀ p₁ ∈ ball p₀ r, ∀ p₂ ∈ ball p₀ r, ∀ v : X, ∀ {y u : ℝ}, 0 ≤ y → 0 ≤ u →
      |G p₁ v y u - G p₂ v y u| ≤ (1 + y) ^ (-(5 / 4 : ℝ)) * ‖p₁ - p₂‖ * ‖v‖ *
        ((CE_lip * CE1 * Mr0) * (((1 + y) * u + u ^ 2) ^ 2 * exp (-(aStar * (1 + y) * u))) +
         (CE_lip * Mr1 + CE2 * Mr0 + CE1 * Lr) *
           (((1 + y) * u + u ^ 2) * exp (-(aStar * (1 + y) * u))) +
         Mr2 * exp (-(aStar * (1 + y) * u))) := by
    intro p₁ hp₁ p₂ hp₂ v y u hy hu
    have hwm := hw_mono hy hu
    have hmin : aStar * (1 + y) * u ≤ min (Eg p₁ y u) (Eg p₂ y u) :=
      le_min (hEg_ge p₁ hp₁ hy hu) (hEg_ge p₂ hp₂ hy hu)
    have hexp2 : exp (-Eg p₂ y u) ≤ exp (-(aStar * (1 + y) * u)) :=
      exp_le_exp.mpr (by linarith [hEg_ge p₂ hp₂ hy hu])
    have hexp_diff : |exp (-Eg p₁ y u) - exp (-Eg p₂ y u)| ≤
        exp (-(aStar * (1 + y) * u)) * (CE_lip * ((1 + y) * u + u ^ 2) * ‖p₁ - p₂‖) := by
      calc |exp (-Eg p₁ y u) - exp (-Eg p₂ y u)|
          ≤ exp (-min (Eg p₁ y u) (Eg p₂ y u)) * |Eg p₁ y u - Eg p₂ y u| :=
            abs_exp_neg_sub_exp_neg_le _ _
        _ ≤ exp (-(aStar * (1 + y) * u)) * (CE_lip * ((1 + y) * u + u ^ 2) * ‖p₁ - p₂‖) :=
            mul_le_mul (exp_le_exp.mpr (by linarith)) (hEg_lip p₁ hp₁ p₂ hp₂ hy hu)
              (abs_nonneg _) (exp_pos _).le
    have hr0 : |rf p₁ (y + u)| ≤ Mr0 * (1 + y) ^ (-(5 / 4 : ℝ)) :=
      (br0 p₁ hp₁ (y + u) (by linarith)).trans (mul_le_mul_of_nonneg_left hwm hMr0)
    have hr1 : |Drf p₁ v (y + u)| ≤ Mr1 * (1 + y) ^ (-(5 / 4 : ℝ)) * ‖v‖ :=
      (br1 p₁ hp₁ v (y + u) (by linarith)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwm hMr1) (norm_nonneg _))
    have hrlip : |rf p₁ (y + u) - rf p₂ (y + u)| ≤ Lr * (1 + y) ^ (-(5 / 4 : ℝ)) * ‖p₁ - p₂‖ :=
      (hlipr p₁ hp₁ p₂ hp₂ (y + u) (by linarith)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwm hLr) (norm_nonneg _))
    have hDr2 : |Drf p₁ v (y + u) - Drf p₂ v (y + u)| ≤
        Mr2 * (1 + y) ^ (-(5 / 4 : ℝ)) * ‖p₁ - p₂‖ * ‖v‖ :=
      (br2 p₁ hp₁ p₂ hp₂ v (y + u) (by linarith)).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwm hMr2) (norm_nonneg _))
          (norm_nonneg _))
    have hspG : G p₁ v y u - G p₂ v y u =
        (exp (-Eg p₁ y u) - exp (-Eg p₂ y u)) * (-DEg p₁ v y u * rf p₁ (y + u) + Drf p₁ v (y + u)) +
        exp (-Eg p₂ y u) * (-(DEg p₁ v y u - DEg p₂ v y u) * rf p₁ (y + u) -
          DEg p₂ v y u * (rf p₁ (y + u) - rf p₂ (y + u)) + (Drf p₁ v (y + u) - Drf p₂ v (y + u))) := by
      dsimp only [G]; ring
    rw [hspG]
    set P := (1 + y) * u + u ^ 2 with hPdef
    have hP0 : 0 ≤ P := by rw [hPdef]; positivity
    have hA1 : |-DEg p₁ v y u * rf p₁ (y + u) + Drf p₁ v (y + u)| ≤
        (1 + y) ^ (-(5 / 4 : ℝ)) * ‖v‖ * (CE1 * Mr0 * P + Mr1) := by
      have t1 : |-DEg p₁ v y u * rf p₁ (y + u)| ≤
          (1 + y) ^ (-(5 / 4 : ℝ)) * ‖v‖ * (CE1 * Mr0 * P) := by
        rw [abs_mul, abs_neg]
        calc |DEg p₁ v y u| * |rf p₁ (y + u)|
            ≤ (CE1 * P * ‖v‖) * (Mr0 * (1 + y) ^ (-(5 / 4 : ℝ))) :=
              mul_le_mul (hDEg_bd p₁ hp₁ v hy hu) hr0 (abs_nonneg _) (by positivity)
          _ = (1 + y) ^ (-(5 / 4 : ℝ)) * ‖v‖ * (CE1 * Mr0 * P) := by ring
      have htri := abs_add_le (-DEg p₁ v y u * rf p₁ (y + u)) (Drf p₁ v (y + u))
      linarith [show (1 + y) ^ (-(5 / 4 : ℝ)) * ‖v‖ * (CE1 * Mr0 * P + Mr1) =
        (1 + y) ^ (-(5 / 4 : ℝ)) * ‖v‖ * (CE1 * Mr0 * P) +
        Mr1 * (1 + y) ^ (-(5 / 4 : ℝ)) * ‖v‖ by ring]
    have hAdiff : |-(DEg p₁ v y u - DEg p₂ v y u) * rf p₁ (y + u) -
        DEg p₂ v y u * (rf p₁ (y + u) - rf p₂ (y + u)) + (Drf p₁ v (y + u) - Drf p₂ v (y + u))| ≤
        (1 + y) ^ (-(5 / 4 : ℝ)) * ‖p₁ - p₂‖ * ‖v‖ * ((CE2 * Mr0 + CE1 * Lr) * P + Mr2) := by
      have t1 : |-(DEg p₁ v y u - DEg p₂ v y u) * rf p₁ (y + u)| ≤
          (1 + y) ^ (-(5 / 4 : ℝ)) * ‖p₁ - p₂‖ * ‖v‖ * (CE2 * Mr0 * P) := by
        rw [abs_mul, abs_neg]
        calc |DEg p₁ v y u - DEg p₂ v y u| * |rf p₁ (y + u)|
            ≤ (CE2 * P * ‖p₁ - p₂‖ * ‖v‖) * (Mr0 * (1 + y) ^ (-(5 / 4 : ℝ))) :=
              mul_le_mul (hDEg_lip p₁ hp₁ p₂ hp₂ v hy hu) hr0 (abs_nonneg _) (by positivity)
          _ = (1 + y) ^ (-(5 / 4 : ℝ)) * ‖p₁ - p₂‖ * ‖v‖ * (CE2 * Mr0 * P) := by ring
      have t2 : |DEg p₂ v y u * (rf p₁ (y + u) - rf p₂ (y + u))| ≤
          (1 + y) ^ (-(5 / 4 : ℝ)) * ‖p₁ - p₂‖ * ‖v‖ * (CE1 * Lr * P) := by
        rw [abs_mul]
        calc |DEg p₂ v y u| * |rf p₁ (y + u) - rf p₂ (y + u)|
            ≤ (CE1 * P * ‖v‖) * (Lr * (1 + y) ^ (-(5 / 4 : ℝ)) * ‖p₁ - p₂‖) :=
              mul_le_mul (hDEg_bd p₂ hp₂ v hy hu) hrlip (abs_nonneg _) (by positivity)
          _ = (1 + y) ^ (-(5 / 4 : ℝ)) * ‖p₁ - p₂‖ * ‖v‖ * (CE1 * Lr * P) := by ring
      have htri1 := abs_add_le (-(DEg p₁ v y u - DEg p₂ v y u) * rf p₁ (y + u) -
        DEg p₂ v y u * (rf p₁ (y + u) - rf p₂ (y + u))) (Drf p₁ v (y + u) - Drf p₂ v (y + u))
      have htri2 := abs_sub (-(DEg p₁ v y u - DEg p₂ v y u) * rf p₁ (y + u))
        (DEg p₂ v y u * (rf p₁ (y + u) - rf p₂ (y + u)))
      linarith [show (1 + y) ^ (-(5 / 4 : ℝ)) * ‖p₁ - p₂‖ * ‖v‖ * ((CE2 * Mr0 + CE1 * Lr) * P + Mr2) =
        (1 + y) ^ (-(5 / 4 : ℝ)) * ‖p₁ - p₂‖ * ‖v‖ * (CE2 * Mr0 * P) +
        (1 + y) ^ (-(5 / 4 : ℝ)) * ‖p₁ - p₂‖ * ‖v‖ * (CE1 * Lr * P) +
        Mr2 * (1 + y) ^ (-(5 / 4 : ℝ)) * ‖p₁ - p₂‖ * ‖v‖ by ring]
    have htri := abs_add_le
      ((exp (-Eg p₁ y u) - exp (-Eg p₂ y u)) * (-DEg p₁ v y u * rf p₁ (y + u) + Drf p₁ v (y + u)))
      (exp (-Eg p₂ y u) * (-(DEg p₁ v y u - DEg p₂ v y u) * rf p₁ (y + u) -
        DEg p₂ v y u * (rf p₁ (y + u) - rf p₂ (y + u)) + (Drf p₁ v (y + u) - Drf p₂ v (y + u))))
    have hpart1 : |(exp (-Eg p₁ y u) - exp (-Eg p₂ y u)) *
        (-DEg p₁ v y u * rf p₁ (y + u) + Drf p₁ v (y + u))| ≤
        (1 + y) ^ (-(5 / 4 : ℝ)) * ‖p₁ - p₂‖ * ‖v‖ *
          (CE_lip * CE1 * Mr0 * (P ^ 2 * exp (-(aStar * (1 + y) * u))) +
            CE_lip * Mr1 * (P * exp (-(aStar * (1 + y) * u)))) := by
      rw [abs_mul]
      calc |exp (-Eg p₁ y u) - exp (-Eg p₂ y u)| *
            |-DEg p₁ v y u * rf p₁ (y + u) + Drf p₁ v (y + u)|
          ≤ (exp (-(aStar * (1 + y) * u)) * (CE_lip * P * ‖p₁ - p₂‖)) *
              ((1 + y) ^ (-(5 / 4 : ℝ)) * ‖v‖ * (CE1 * Mr0 * P + Mr1)) :=
            mul_le_mul hexp_diff hA1 (abs_nonneg _) (by positivity)
        _ = (1 + y) ^ (-(5 / 4 : ℝ)) * ‖p₁ - p₂‖ * ‖v‖ *
              (CE_lip * CE1 * Mr0 * (P ^ 2 * exp (-(aStar * (1 + y) * u))) +
                CE_lip * Mr1 * (P * exp (-(aStar * (1 + y) * u)))) := by ring
    have hpart2 : |exp (-Eg p₂ y u) * (-(DEg p₁ v y u - DEg p₂ v y u) * rf p₁ (y + u) -
        DEg p₂ v y u * (rf p₁ (y + u) - rf p₂ (y + u)) + (Drf p₁ v (y + u) - Drf p₂ v (y + u)))| ≤
        (1 + y) ^ (-(5 / 4 : ℝ)) * ‖p₁ - p₂‖ * ‖v‖ *
          ((CE2 * Mr0 + CE1 * Lr) * (P * exp (-(aStar * (1 + y) * u))) +
            Mr2 * exp (-(aStar * (1 + y) * u))) := by
      rw [abs_mul, abs_of_pos (exp_pos _)]
      calc exp (-Eg p₂ y u) * |-(DEg p₁ v y u - DEg p₂ v y u) * rf p₁ (y + u) -
              DEg p₂ v y u * (rf p₁ (y + u) - rf p₂ (y + u)) + (Drf p₁ v (y + u) - Drf p₂ v (y + u))|
          ≤ exp (-(aStar * (1 + y) * u)) *
              ((1 + y) ^ (-(5 / 4 : ℝ)) * ‖p₁ - p₂‖ * ‖v‖ * ((CE2 * Mr0 + CE1 * Lr) * P + Mr2)) :=
            mul_le_mul hexp2 hAdiff (abs_nonneg _) (exp_pos _).le
        _ = (1 + y) ^ (-(5 / 4 : ℝ)) * ‖p₁ - p₂‖ * ‖v‖ *
              ((CE2 * Mr0 + CE1 * Lr) * (P * exp (-(aStar * (1 + y) * u))) +
                Mr2 * exp (-(aStar * (1 + y) * u))) := by ring
    linarith
  -- Integrability of the dominating functions
  have hint_P1 : ∀ {y : ℝ}, 0 ≤ y →
      IntegrableOn (fun u : ℝ => ((1 + y) * u + u ^ 2) * exp (-(aStar * (1 + y) * u))) (Ioi 0) := by
    intro y hy
    have hc : 0 < aStar * (1 + y) := by positivity
    have h1 := (integrableOn_pow_mul_exp_neg_mul hc 1).const_mul (1 + y)
    have h2 := integrableOn_pow_mul_exp_neg_mul hc 2
    refine (h1.add h2).congr (Eventually.of_forall fun u => by dsimp only [Pi.add_apply]; ring)
  have hint_P0 : ∀ {y : ℝ}, 0 ≤ y →
      IntegrableOn (fun u : ℝ => exp (-(aStar * (1 + y) * u))) (Ioi 0) := by
    intro y hy
    simpa using integrableOn_pow_mul_exp_neg_mul (c := aStar * (1 + y)) (by positivity) 0
  have hint_P2 : ∀ {y : ℝ}, 0 ≤ y →
      IntegrableOn (fun u : ℝ => ((1 + y) * u + u ^ 2) ^ 2 * exp (-(aStar * (1 + y) * u))) (Ioi 0) := by
    intro y hy
    have hc : 0 < aStar * (1 + y) := by positivity
    have h1 := (integrableOn_pow_mul_exp_neg_mul hc 2).const_mul (2 * (1 + y) ^ 2)
    have h2 := (integrableOn_pow_mul_exp_neg_mul hc 4).const_mul 2
    refine Integrable.mono' (h1.add h2)
      (by fun_prop : Continuous fun u : ℝ => ((1 + y) * u + u ^ 2) ^ 2 *
        exp (-(aStar * (1 + y) * u))).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u _ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hsq : ((1 + y) * u + u ^ 2) ^ 2 ≤ 2 * ((1 + y) * u) ^ 2 + 2 * (u ^ 2) ^ 2 := by
      nlinarith [sq_nonneg ((1 + y) * u - u ^ 2)]
    have hm := mul_le_mul_of_nonneg_right hsq (exp_pos (-(aStar * (1 + y) * u))).le
    dsimp only [Pi.add_apply]
    linarith
  have hG_int : ∀ p ∈ ball p₀ r, ∀ v : X, ∀ y : ℝ, 0 ≤ y → IntegrableOn (G p v y) (Ioi 0) := by
    intro p hp v y hy
    have hdom : IntegrableOn (fun u => (1 + y) ^ (-(5 / 4 : ℝ)) * ‖v‖ *
        (CE1 * Mr0 * (((1 + y) * u + u ^ 2) * exp (-(aStar * (1 + y) * u))) +
          Mr1 * exp (-(aStar * (1 + y) * u)))) (Ioi 0) :=
      (((hint_P1 hy).const_mul (CE1 * Mr0)).add ((hint_P0 hy).const_mul Mr1)).const_mul _
    refine Integrable.mono' hdom ?_ ?_
    · have hcr : ContinuousOn (fun u => rf p (y + u)) (Ioi 0) :=
        (hrfc p hp).comp (continuous_const.add continuous_id).continuousOn fun u hu => by
          have : 0 < u := hu; exact Set.mem_Ici.mpr (by linarith)
      have hcDr : ContinuousOn (fun u => Drf p v (y + u)) (Ioi 0) :=
        (hDrfc p hp v).comp (continuous_const.add continuous_id).continuousOn fun u hu => by
          have : 0 < u := hu; exact Set.mem_Ici.mpr (by linarith)
      have hcG : ContinuousOn (G p v y) (Ioi 0) :=
        ((by fun_prop : Continuous fun u => exp (-Eg p y u)).continuousOn).mul
          ((((by fun_prop : Continuous fun u => -DEg p v y u).continuousOn).mul hcr).add hcDr)
      exact hcG.aestronglyMeasurable measurableSet_Ioi
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
      rw [Real.norm_eq_abs]
      exact hG_bd p hp v hy (mem_Ioi.mp hu).le
  -- Continuity in `y ≥ 0` via dominated convergence on `Ioi 0`
  have hDcont : ∀ p ∈ ball p₀ r, ∀ v : X,
      ContinuousOn (fun y => (1 + y) ^ 2 * ∫ u in Ioi (0 : ℝ), G p v y u) (Ici 0) := by
    intro p hp v
    refine ((continuousOn_const.add continuousOn_id).pow 2).mul ?_
    intro y₀ hy₀
    have hy0 : (0 : ℝ) ≤ y₀ := hy₀
    have hdom_bd : ∀ y ∈ Icc (0 : ℝ) (y₀ + 1), ∀ u > (0 : ℝ),
        ‖G p v y u‖ ≤ ‖v‖ *
          (CE1 * Mr0 * (((1 + (y₀ + 1)) * u + u ^ 2) * exp (-(aStar * u))) +
            Mr1 * exp (-(aStar * u))) := by
      intro y hy u hu
      have hy1 : 0 ≤ y := hy.1
      have hu1 : 0 ≤ u := hu.le
      rw [Real.norm_eq_abs]
      refine (hG_bd p hp v hy1 hu1).trans ?_
      have hw1 : (1 + y) ^ (-(5 / 4 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
      have hexp : exp (-(aStar * (1 + y) * u)) ≤ exp (-(aStar * u)) :=
        exp_le_exp.mpr (by nlinarith [mul_nonneg haStar.le hu1])
      have hP : (1 + y) * u + u ^ 2 ≤ (1 + (y₀ + 1)) * u + u ^ 2 := by nlinarith [hy.2]
      have h1 : (1 + y) ^ (-(5 / 4 : ℝ)) * ‖v‖ ≤ ‖v‖ := mul_le_of_le_one_left (norm_nonneg _) hw1
      have h2 : CE1 * Mr0 * (((1 + y) * u + u ^ 2) * exp (-(aStar * (1 + y) * u))) +
          Mr1 * exp (-(aStar * (1 + y) * u)) ≤
          CE1 * Mr0 * (((1 + (y₀ + 1)) * u + u ^ 2) * exp (-(aStar * u))) +
          Mr1 * exp (-(aStar * u)) :=
        add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul hP hexp (exp_pos _).le (by positivity))
          (by positivity)) (mul_le_mul_of_nonneg_left hexp hMr1)
      exact mul_le_mul h1 h2 (by positivity) (norm_nonneg _)
    have hdom_int : IntegrableOn (fun u => ‖v‖ *
        (CE1 * Mr0 * (((1 + (y₀ + 1)) * u + u ^ 2) * exp (-(aStar * u))) +
          Mr1 * exp (-(aStar * u)))) (Ioi 0) := by
      have h1 := (integrableOn_pow_mul_exp_neg_mul haStar 1).const_mul (1 + (y₀ + 1))
      have h2 := integrableOn_pow_mul_exp_neg_mul haStar 2
      have h0 : IntegrableOn (fun u => exp (-(aStar * u))) (Ioi 0) := by
        simpa using integrableOn_pow_mul_exp_neg_mul haStar 0
      exact ((((h1.add h2).congr (Eventually.of_forall fun u => by dsimp only [Pi.add_apply]; ring)).const_mul
        (CE1 * Mr0)).add (h0.const_mul Mr1)).const_mul ‖v‖
    have hnhds : Icc (0 : ℝ) (y₀ + 1) ∈ 𝓝[Ici (0 : ℝ)] y₀ := by
      rw [mem_nhdsWithin_iff]
      refine ⟨1, one_pos, fun y hy => ⟨hy.2, by have h1 := hy.1; rw [mem_ball, Real.dist_eq] at h1; linarith [(abs_lt.mp h1).2]⟩⟩
    refine continuousWithinAt_of_dominated (μ := volume.restrict (Ioi (0 : ℝ)))
      (F := fun y u => G p v y u)
      (bound := fun u => ‖v‖ *
        (CE1 * Mr0 * (((1 + (y₀ + 1)) * u + u ^ 2) * exp (-(aStar * u))) +
          Mr1 * exp (-(aStar * u)))) ?_ ?_ hdom_int ?_
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact (hG_int p hp v y hy).aestronglyMeasurable
    · filter_upwards [hnhds] with y hy
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
      exact hdom_bd y hy u hu
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
      have hcr : ContinuousWithinAt (fun y : ℝ => rf p (y + u)) (Ici 0) y₀ :=
        ContinuousWithinAt.comp (g := rf p) (f := fun y : ℝ => y + u) (s := Ici 0) (t := Ici 0)
          ((hrfc p hp) (y₀ + u) (Set.mem_Ici.mpr (by linarith [hy0, mem_Ioi.mp hu])))
          (by fun_prop : Continuous fun y : ℝ => y + u).continuousWithinAt
          (fun y hy => Set.mem_Ici.mpr (by linarith [mem_Ici.mp hy, mem_Ioi.mp hu]))
      have hcDr : ContinuousWithinAt (fun y : ℝ => Drf p v (y + u)) (Ici 0) y₀ :=
        ContinuousWithinAt.comp (g := Drf p v) (f := fun y : ℝ => y + u) (s := Ici 0) (t := Ici 0)
          ((hDrfc p hp v) (y₀ + u) (Set.mem_Ici.mpr (by linarith [hy0, mem_Ioi.mp hu])))
          (by fun_prop : Continuous fun y : ℝ => y + u).continuousWithinAt
          (fun y hy => Set.mem_Ici.mpr (by linarith [mem_Ici.mp hy, mem_Ioi.mp hu]))
      exact ((by fun_prop : Continuous fun y => exp (-Eg p y u)).continuousWithinAt).mul
        ((((by fun_prop : Continuous fun y => -DEg p v y u).continuousWithinAt).mul hcr).add hcDr)
  -- Norm bounds on `DΨ` and Lipschitz bound on `DΨ`
  set C1 : ℝ := CE1 * Mr0 * (1 / aStar ^ 2 + 2 / aStar ^ 3) + Mr1 * (1 / aStar) with hC1def
  have hC1 : 0 ≤ C1 := by rw [hC1def]; positivity
  have hD_norm_bd : ∀ p ∈ ball p₀ r, ∀ v : X, ∀ y : Ici (0 : ℝ),
      |(1 + (y : ℝ)) ^ 2 * ∫ u in Ioi (0 : ℝ), G p v y u| ≤ C1 * ‖v‖ := by
    intro p hp v y
    have hy : 0 ≤ (y : ℝ) := y.2
    obtain ⟨hm0, hm1, _⟩ := integral_gauss_poly_le haStar hy
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (1 + y) ^ 2)]
    have hdom : IntegrableOn (fun u => (1 + (y : ℝ)) ^ (-(5 / 4 : ℝ)) * ‖v‖ *
        (CE1 * Mr0 * (((1 + y) * u + u ^ 2) * exp (-(aStar * (1 + y) * u))) +
          Mr1 * exp (-(aStar * (1 + y) * u)))) (Ioi 0) :=
      (((hint_P1 hy).const_mul (CE1 * Mr0)).add ((hint_P0 hy).const_mul Mr1)).const_mul _
    have hmono : |∫ u in Ioi (0 : ℝ), G p v y u| ≤
        (1 + (y : ℝ)) ^ (-(5 / 4 : ℝ)) * ‖v‖ * (C1 / (1 + y)) := by
      have h1 := MeasureTheory.norm_integral_le_integral_norm (f := G p v y)
        (μ := volume.restrict (Ioi (0 : ℝ)))
      rw [Real.norm_eq_abs] at h1
      refine h1.trans ((setIntegral_mono_on (hG_int p hp v y hy).norm hdom measurableSet_Ioi
        fun u hu => by rw [Real.norm_eq_abs]; exact hG_bd p hp v hy (mem_Ioi.mp hu).le).trans ?_)
      rw [MeasureTheory.integral_const_mul,
        MeasureTheory.integral_add ((hint_P1 hy).const_mul (CE1 * Mr0))
          ((hint_P0 hy).const_mul Mr1),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hm0]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h1' := mul_le_mul_of_nonneg_left hm1 (by positivity : 0 ≤ CE1 * Mr0)
      have heq : C1 / (1 + (y : ℝ)) =
          CE1 * Mr0 * ((1 / aStar ^ 2 + 2 / aStar ^ 3) / (1 + y)) +
          Mr1 * (1 / (aStar * (1 + y))) := by
        rw [hC1def]; field_simp [haStar.ne', (by linarith : (1 + (y : ℝ)) ≠ 0)]
      linarith
    calc (1 + (y : ℝ)) ^ 2 * |∫ u in Ioi (0 : ℝ), G p v y u|
        ≤ (1 + (y : ℝ)) ^ 2 * ((1 + (y : ℝ)) ^ (-(5 / 4 : ℝ)) * ‖v‖ * (C1 / (1 + y))) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = ((1 + (y : ℝ)) ^ 2 * ((1 + (y : ℝ)) ^ (-(5 / 4 : ℝ)) / (1 + y))) * (C1 * ‖v‖) := by ring
      _ ≤ 1 * (C1 * ‖v‖) := mul_le_mul_of_nonneg_right (hw_mul hy) (by positivity)
      _ = C1 * ‖v‖ := one_mul _
  set C2 : ℝ := (CE_lip * CE1 * Mr0) * (4 / aStar ^ 3 + 48 / aStar ^ 5) +
      (CE_lip * Mr1 + CE2 * Mr0 + CE1 * Lr) * (1 / aStar ^ 2 + 2 / aStar ^ 3) +
      Mr2 * (1 / aStar) with hC2def
  have hC2 : 0 ≤ C2 := by rw [hC2def]; positivity
  let DΨ : X → (X →L[ℝ] (Ici (0 : ℝ) →ᵇ ℝ)) := fun p =>
    if hp : p ∈ ball p₀ r then
      LinearMap.mkContinuous
        { toFun := fun v =>
            BoundedContinuousFunction.mkOfBound
              ⟨fun y => (1 + (y : ℝ)) ^ 2 * ∫ u in Ioi (0 : ℝ), G p v y u,
                (hDcont p hp v).comp_continuous continuous_subtype_val (fun y => y.2)⟩
              (2 * C1 * ‖v‖)
              (fun y₁ y₂ => by
                rw [Real.dist_eq]
                calc |(1 + (y₁ : ℝ)) ^ 2 * (∫ u in Ioi (0 : ℝ), G p v y₁ u) -
                        (1 + (y₂ : ℝ)) ^ 2 * (∫ u in Ioi (0 : ℝ), G p v y₂ u)|
                    ≤ |(1 + (y₁ : ℝ)) ^ 2 * ∫ u in Ioi (0 : ℝ), G p v y₁ u| +
                        |(1 + (y₂ : ℝ)) ^ 2 * ∫ u in Ioi (0 : ℝ), G p v y₂ u| := abs_sub _ _
                  _ ≤ C1 * ‖v‖ + C1 * ‖v‖ := add_le_add (hD_norm_bd p hp v y₁) (hD_norm_bd p hp v y₂)
                  _ = 2 * C1 * ‖v‖ := by ring)
          map_add' := fun v₁ v₂ => by
            ext y
            have hy : 0 ≤ (y : ℝ) := y.2
            have heq : ∀ u ∈ Ioi (0 : ℝ), G p (v₁ + v₂) y u = G p v₁ y u + G p v₂ y u := by
              intro u hu
              have hDa : Da p (v₁ + v₂) = Da p v₁ + Da p v₂ := (ha.hlin p hp 0 le_rfl).map_add v₁ v₂
              have hDR : DR p (v₁ + v₂) = DR p v₁ + DR p v₂ := (hR.hlin p hp 0 le_rfl).map_add v₁ v₂
              have hDr : Drf p (v₁ + v₂) (y + u) = Drf p v₁ (y + u) + Drf p v₂ (y + u) :=
                (hrf.hlin p hp (y + u) (by linarith [mem_Ioi.mp hu])).map_add v₁ v₂
              dsimp only [G, DEg]; rw [hDa, hDR, hDr]; ring
            change (1 + (y : ℝ)) ^ 2 * (∫ u in Ioi (0 : ℝ), G p (v₁ + v₂) y u) =
              (1 + (y : ℝ)) ^ 2 * (∫ u in Ioi (0 : ℝ), G p v₁ y u) +
              (1 + (y : ℝ)) ^ 2 * (∫ u in Ioi (0 : ℝ), G p v₂ y u)
            rw [setIntegral_congr_fun measurableSet_Ioi heq,
              MeasureTheory.integral_add (hG_int p hp v₁ y hy) (hG_int p hp v₂ y hy), mul_add]
          map_smul' := fun c v => by
            ext y
            have hy : 0 ≤ (y : ℝ) := y.2
            have heq : ∀ u ∈ Ioi (0 : ℝ), G p (c • v) y u = c * G p v y u := by
              intro u hu
              have hDa : Da p (c • v) = c * Da p v := by simpa using (ha.hlin p hp 0 le_rfl).map_smul c v
              have hDR : DR p (c • v) = c * DR p v := by simpa using (hR.hlin p hp 0 le_rfl).map_smul c v
              have hDr : Drf p (c • v) (y + u) = c * Drf p v (y + u) := by
                simpa using (hrf.hlin p hp (y + u) (by linarith [mem_Ioi.mp hu])).map_smul c v
              dsimp only [G, DEg]; rw [hDa, hDR, hDr]; ring
            change (1 + (y : ℝ)) ^ 2 * (∫ u in Ioi (0 : ℝ), G p (c • v) y u) =
              c * ((1 + (y : ℝ)) ^ 2 * ∫ u in Ioi (0 : ℝ), G p v y u)
            rw [setIntegral_congr_fun measurableSet_Ioi heq, MeasureTheory.integral_const_mul]
            ring }
        C1
        (fun v => BoundedContinuousFunction.norm_le (by positivity) |>.mpr fun y => by
          simpa [Real.norm_eq_abs] using hD_norm_bd p hp v y)
    else 0
  have hDΨ_apply : ∀ p (hp : p ∈ ball p₀ r) (v : X) (y : Ici (0 : ℝ)),
      DΨ p v y = (1 + (y : ℝ)) ^ 2 * ∫ u in Ioi (0 : ℝ), G p v y u := by
    intro p hp v y; dsimp only [DΨ]; split_ifs; rfl
  refine (isC1LipAt_bcf_of_segment_deriv (DΦ := DΨ) ha.hr hC2 ?_ ?_).2.2
  · -- Segment differentiation via dominated convergence on `Ioi 0`
    intro p hp v hs y s₀ hs₀
    have hy : 0 ≤ (y : ℝ) := y.2
    have hopen : IsOpen {τ : ℝ | p + τ • v ∈ ball p₀ r} :=
      isOpen_ball.preimage (continuous_const.add (continuous_id.smul continuous_const))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds (hs s₀ hs₀))
    have hcongr : (fun τ : ℝ => Ψ (p + τ • v) y) =ᶠ[𝓝 s₀]
        fun τ => (1 + (y : ℝ)) ^ 2 * ∫ u in Ioi (0 : ℝ), exp (-Eg (p + τ • v) y u) * rf (p + τ • v) (y + u) := by
      filter_upwards [ball_mem_nhds s₀ hδ] with τ hτ
      simpa only [Eg, neg_mul] using hΨ _ (hball hτ) y
    rw [hDΨ_apply _ (hs s₀ hs₀) v y]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hcongr
    have hdom : IntegrableOn (fun u => (1 + (y : ℝ)) ^ (-(5 / 4 : ℝ)) * ‖v‖ *
        (CE1 * Mr0 * (((1 + y) * u + u ^ 2) * exp (-(aStar * (1 + y) * u))) +
          Mr1 * exp (-(aStar * (1 + y) * u)))) (Ioi 0) :=
      (((hint_P1 hy).const_mul (CE1 * Mr0)).add ((hint_P0 hy).const_mul Mr1)).const_mul _
    have hderiv_int := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Ioi (0 : ℝ))) (x₀ := s₀) (s := ball s₀ δ)
      (F := fun τ u => exp (-Eg (p + τ • v) y u) * rf (p + τ • v) (y + u))
      (F' := fun τ u => G (p + τ • v) v y u)
      (bound := fun u => (1 + (y : ℝ)) ^ (-(5 / 4 : ℝ)) * ‖v‖ *
        (CE1 * Mr0 * (((1 + y) * u + u ^ 2) * exp (-(aStar * (1 + y) * u))) +
          Mr1 * exp (-(aStar * (1 + y) * u))))
      (ball_mem_nhds s₀ hδ)
      (by
        filter_upwards [ball_mem_nhds s₀ hδ] with τ hτ
        have hcr : ContinuousOn (fun u => rf (p + τ • v) (y + u)) (Ioi 0) :=
          (hrfc _ (hball hτ)).comp (continuous_const.add continuous_id).continuousOn fun u hu =>
            Set.mem_Ici.mpr (by linarith [mem_Ioi.mp hu])
        exact ((by fun_prop : Continuous fun u => exp (-Eg (p + τ • v) y u)).continuousOn.mul
          hcr).aestronglyMeasurable measurableSet_Ioi)
      (by
        refine Integrable.mono' ((hint_P0 hy).const_mul (Mr0 * (1 + (y : ℝ)) ^ (-(5 / 4 : ℝ)))) ?_ ?_
        · have hcr : ContinuousOn (fun u => rf (p + s₀ • v) (y + u)) (Ioi 0) :=
            (hrfc _ (hs s₀ hs₀)).comp (continuous_const.add continuous_id).continuousOn fun u hu =>
              Set.mem_Ici.mpr (by linarith [mem_Ioi.mp hu])
          exact ((by fun_prop : Continuous fun u => exp (-Eg (p + s₀ • v) y u)).continuousOn.mul
            hcr).aestronglyMeasurable measurableSet_Ioi
        · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
          have hr0 : |rf (p + s₀ • v) (y + u)| ≤ Mr0 * (1 + (y : ℝ)) ^ (-(5 / 4 : ℝ)) :=
            (br0 _ (hs s₀ hs₀) (y + u) (by linarith [mem_Ioi.mp hu])).trans
              (mul_le_mul_of_nonneg_left (hw_mono hy (mem_Ioi.mp hu).le) hMr0)
          calc exp (-Eg (p + s₀ • v) y u) * |rf (p + s₀ • v) (y + u)|
              ≤ exp (-(aStar * (1 + y) * u)) * (Mr0 * (1 + y) ^ (-(5 / 4 : ℝ))) :=
                mul_le_mul (exp_le_exp.mpr (by linarith [hEg_ge _ (hs s₀ hs₀) hy (mem_Ioi.mp hu).le]))
                  hr0 (abs_nonneg _) (exp_pos _).le
            _ = Mr0 * (1 + y) ^ (-(5 / 4 : ℝ)) * exp (-(aStar * (1 + y) * u)) := by ring)
      (hG_int _ (hs s₀ hs₀) v y hy).aestronglyMeasurable
      (by
        refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu τ hτ => ?_)
        rw [Real.norm_eq_abs]
        exact hG_bd _ (hball hτ) v hy (mem_Ioi.mp hu).le)
      hdom
      (by
        refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu τ hτ => ?_)
        have hmem := hball hτ
        have hopen2 : IsOpen {z : ℝ | p + (τ + z) • v ∈ ball p₀ r} :=
          isOpen_ball.preimage (continuous_const.add
            ((continuous_const.add continuous_id).smul continuous_const))
        have h0mem : (0 : ℝ) ∈ {z : ℝ | p + (τ + z) • v ∈ ball p₀ r} := by simpa using hmem
        obtain ⟨η, hη, hηsub⟩ := Metric.mem_nhds_iff.mp (hopen2.mem_nhds h0mem)
        have hseg2 : ∀ s ∈ Icc (0 : ℝ) 1, (p + τ • v) + s • ((η / 2) • v) ∈ ball p₀ r := by
          intro s hsm
          have hdist : dist (s * (η / 2)) 0 < η := by
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hsm.1 (by positivity))]
            nlinarith [hsm.2]
          have hmem' := hηsub hdist
          have heq : p + (τ + s * (η / 2)) • v = (p + τ • v) + s • ((η / 2) • v) := by
            rw [add_smul, mul_smul, add_assoc]
          rwa [← heq]
        have lift : ∀ {φ : X → ℝ → ℝ} {Dφ : X → X → ℝ → ℝ} {W : ℝ → ℝ}
            (hW : WDeriv p₀ r φ Dφ W) (t : ℝ) (ht : 0 ≤ t),
            HasDerivAt (fun z : ℝ => φ (p + z • v) t) (Dφ (p + τ • v) v t) τ := by
          intro φ Dφ W hW t ht
          have hd0 := hW.hseg (p + τ • v) hmem ((η / 2) • v) hseg2 t ht 0
            (left_mem_Icc.mpr zero_le_one)
          simp only [zero_smul, add_zero] at hd0
          have hd0' : HasDerivAt
              (fun τ₁ : ℝ => φ ((p + τ • v) + τ₁ • ((η / 2) • v)) t)
              (Dφ (p + τ • v) ((η / 2) • v) t) ((τ - τ) / (η / 2)) := by
            simpa using hd0
          have hcomp := hd0'.comp τ (((hasDerivAt_id' τ).sub_const τ).div_const (η / 2))
          refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)).congr_deriv ?_
          · dsimp only [Function.comp_apply]; congr 1
            rw [smul_smul, div_mul_cancel₀ _ (by positivity), sub_smul]; abel
          · have hsmul := (hW.hlin _ hmem t ht).map_smul (η / 2) v
            rw [hsmul, smul_eq_mul]; field_simp [hη.ne']
        have hda := lift ha 0 le_rfl
        have hdR := lift hR 0 le_rfl
        have hdr := lift hrf (y + u) (by linarith [mem_Ioi.mp hu])
        have hdEg : HasDerivAt (fun z : ℝ => Eg (p + z • v) y u) (DEg (p + τ • v) v y u) τ := by
          dsimp only [Eg, DEg]
          exact (hda.mul (((hdR.add_const (y : ℝ)).mul_const u).add_const (u ^ 2 / 2))).congr_deriv
            (by ring)
        exact ((hdEg.fun_neg.exp).mul hdr).congr_deriv (by dsimp only [G]; ring))
    exact hderiv_int.2.const_mul ((1 + (y : ℝ)) ^ 2)
  · -- Pointwise Lipschitz bound on `DΨ`
    intro p₁ hp₁ p₂ hp₂ v y
    have hy : 0 ≤ (y : ℝ) := y.2
    obtain ⟨hm0, hm1, hm2⟩ := integral_gauss_poly_le haStar hy
    rw [hDΨ_apply p₁ hp₁ v y, hDΨ_apply p₂ hp₂ v y, ← mul_sub, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < (1 + y) ^ 2),
      ← MeasureTheory.integral_sub (hG_int p₁ hp₁ v y hy) (hG_int p₂ hp₂ v y hy)]
    have hdom : IntegrableOn (fun u => (1 + (y : ℝ)) ^ (-(5 / 4 : ℝ)) * ‖p₁ - p₂‖ * ‖v‖ *
        ((CE_lip * CE1 * Mr0) * (((1 + y) * u + u ^ 2) ^ 2 * exp (-(aStar * (1 + y) * u))) +
         (CE_lip * Mr1 + CE2 * Mr0 + CE1 * Lr) *
           (((1 + y) * u + u ^ 2) * exp (-(aStar * (1 + y) * u))) +
         Mr2 * exp (-(aStar * (1 + y) * u)))) (Ioi 0) :=
      ((((hint_P2 hy).const_mul _).add ((hint_P1 hy).const_mul _)).add
        ((hint_P0 hy).const_mul _)).const_mul _
    have hmono : |∫ u in Ioi (0 : ℝ), (G p₁ v y u - G p₂ v y u)| ≤
        (1 + (y : ℝ)) ^ (-(5 / 4 : ℝ)) * ‖p₁ - p₂‖ * ‖v‖ * (C2 / (1 + y)) := by
      have h1 := MeasureTheory.norm_integral_le_integral_norm
        (f := fun u => G p₁ v y u - G p₂ v y u) (μ := volume.restrict (Ioi (0 : ℝ)))
      rw [Real.norm_eq_abs] at h1
      refine h1.trans ((setIntegral_mono_on
        ((hG_int p₁ hp₁ v y hy).sub (hG_int p₂ hp₂ v y hy)).norm hdom measurableSet_Ioi
        fun u hu => by rw [Real.norm_eq_abs]; exact hG_lip p₁ hp₁ p₂ hp₂ v hy (mem_Ioi.mp hu).le).trans ?_)
      have hi21 : IntegrableOn (fun u =>
          (CE_lip * CE1 * Mr0) * (((1 + (y : ℝ)) * u + u ^ 2) ^ 2 * exp (-(aStar * (1 + y) * u))) +
          (CE_lip * Mr1 + CE2 * Mr0 + CE1 * Lr) *
            (((1 + y) * u + u ^ 2) * exp (-(aStar * (1 + y) * u)))) (Ioi 0) :=
        ((hint_P2 hy).const_mul _).add ((hint_P1 hy).const_mul _)
      rw [MeasureTheory.integral_const_mul,
        MeasureTheory.integral_add hi21 ((hint_P0 hy).const_mul _),
        MeasureTheory.integral_add ((hint_P2 hy).const_mul _) ((hint_P1 hy).const_mul _),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_const_mul, hm0]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have ha2 := mul_le_mul_of_nonneg_left hm2 (by positivity : 0 ≤ CE_lip * CE1 * Mr0)
      have ha1 := mul_le_mul_of_nonneg_left hm1
        (by positivity : 0 ≤ CE_lip * Mr1 + CE2 * Mr0 + CE1 * Lr)
      have heq : C2 / (1 + (y : ℝ)) =
          (CE_lip * CE1 * Mr0) * ((4 / aStar ^ 3 + 48 / aStar ^ 5) / (1 + y)) +
          (CE_lip * Mr1 + CE2 * Mr0 + CE1 * Lr) * ((1 / aStar ^ 2 + 2 / aStar ^ 3) / (1 + y)) +
          Mr2 * (1 / (aStar * (1 + y))) := by
        rw [hC2def]; field_simp [haStar.ne', (by linarith : (1 + (y : ℝ)) ≠ 0)]
      linarith
    calc (1 + (y : ℝ)) ^ 2 * |∫ u in Ioi (0 : ℝ), (G p₁ v y u - G p₂ v y u)|
        ≤ (1 + (y : ℝ)) ^ 2 * ((1 + (y : ℝ)) ^ (-(5 / 4 : ℝ)) * ‖p₁ - p₂‖ * ‖v‖ * (C2 / (1 + y))) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = ((1 + (y : ℝ)) ^ 2 * ((1 + (y : ℝ)) ^ (-(5 / 4 : ℝ)) / (1 + y))) *
            (C2 * ‖p₁ - p₂‖ * ‖v‖) := by ring
      _ ≤ 1 * (C2 * ‖p₁ - p₂‖ * ‖v‖) := mul_le_mul_of_nonneg_right (hw_mul hy) (by positivity)
      _ = C2 * ‖p₁ - p₂‖ * ‖v‖ := one_mul _

end GaussIntegralC1Lip

end ThermoBlowup.ProfileC1
