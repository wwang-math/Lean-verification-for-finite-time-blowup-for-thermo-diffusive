/-
Copyright (c) 2026. All rights reserved.

# Track EV, File 5: Corollary `coldgradv5:physical` (#5)

Proves `coldgradv5_physical_statement'` (`ThermoBlowup/DynStmtR2.lean`, paper line 21536):
1. `coldgradv5_of_classical_even`: even 2D smooth mollification bridge lifting the `coldSupNorm`
   conclusion of `coldgradv5_theorem_statement'` (#3) from `ContDiffOn ℝ ⊤` fields to `C^{1,2}`
   even classical fields with continuous spatial derivative up to `s₀`.
2. `cold_ref_bundle`: consolidated reference estimates on `[0, cutPoint (-Kc) P]` combining
   `ColdDepthFacts.cold_facts`, `ProfileHyp.profile_H1_scales`, `H8Dot.profile_H8_Dfdot`,
   and `FuelValueDeriv.profile_H8_fdot`.
3. `cold_reaction_error_of_depth`: proves `|rawReactRem| ≤ P^(-J)` directly from the depth bound
   `|rawZv| ≤ Ndep(a) Δ (1 + refDepth)` and fuel cap `0 ≤ ℱ ≤ Cf β` (so #12 `rawprepv5:theorem`
   needs no dependence on #1 `coldtrajv5:depth`!).
4. `cold_pointwise_to_mass`: derives all five `coldgradv5:physical` conclusions (`|Du|`, `|Dv|`,
   `L²(m₁)` of `(Du, Dv)`, `L¹(m_ν)` of `Du`, `L²(m_ν)` of `Du`) from the weighted `sup` bounds.
5. `coldgradv5_physical_of_depth_bound`: reusable core conditional ONLY on #3
   (`coldgradv5_theorem_statement'`), taking `|rawZv| ≤ Ndep(a) Δ (1 + refDepth)` as input.
6. `coldgradv5_physical_of`: full proof of `coldgradv5_physical_statement'` from #1
   (`coldtrajv5_depth_statement'`) and #3 (`coldgradv5_theorem_statement'`).
-/
import ThermoBlowup.DynV1
import ThermoBlowup.DynV3
import ThermoBlowup.DynV4
import ThermoBlowup.ColdDepthFacts
import ThermoBlowup.FuelValueDeriv
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod

open Real Set MeasureTheory Filter Topology Metric
open ThermoBlowup
open ThermoBlowup.Dyn

namespace ThermoBlowup.Dyn.V

private lemma gwNu_eq_exp (a ν x : ℝ) : gwNu a ν x = Real.exp (-(a * x ^ 2 / (2 * ν))) := by
  unfold gwNu; congr 1; ring

/-! ### Section 1: Even 2D smooth mollification bridge for `coldgradv5:theorem` -/

/-- Even 2D smooth mollifier kernel on `ℝ × ℝ` supported in `ball 0 η` with total mass `1`. -/
private noncomputable def evenMollifyKernel (η : ℝ) (hη : 0 < η) : ℝ × ℝ → ℝ :=
  let φ : ContDiffBump (0 : ℝ × ℝ) := ⟨η / 2, η, by positivity, by linarith⟩
  fun p => (φ.normed volume p + φ.normed volume (p.1, -p.2)) / 2

private noncomputable def flipSndEquiv : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
  ((Homeomorph.refl ℝ).prodCongr (Homeomorph.neg ℝ)).toMeasurableEquiv

private lemma flipSndEquiv_apply (p : ℝ × ℝ) : flipSndEquiv p = (p.1, -p.2) := rfl

private lemma measurePreserving_flipSnd :
    MeasurePreserving flipSndEquiv volume volume :=
  (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)

private lemma evenMollifyKernel_props {η : ℝ} (hη : 0 < η) :
    let K := evenMollifyKernel η hη
    ContDiff ℝ (⊤ : ℕ∞) K ∧
    HasCompactSupport K ∧
    (∀ p, 0 ≤ K p) ∧
    (∀ p, K (p.1, -p.2) = K p) ∧
    (∀ p, η ≤ |p.1| ∨ η ≤ |p.2| → K p = 0) ∧
    (∫ p : ℝ × ℝ, K p) = 1 ∧
    Integrable K volume := by
  let φ : ContDiffBump (0 : ℝ × ℝ) := ⟨η / 2, η, by positivity, by linarith⟩
  let f : ℝ × ℝ → ℝ := φ.normed volume
  let flip : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, -p.2)
  have hK_def : evenMollifyKernel η hη = fun p => (f p + f (flip p)) / 2 := rfl
  have hflip_cd : ContDiff ℝ (⊤ : ℕ∞) flip := contDiff_fst.prodMk contDiff_snd.neg
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f := φ.contDiff_normed
  have hK_cd : ContDiff ℝ (⊤ : ℕ∞) (evenMollifyKernel η hη) := by
    rw [hK_def]; exact (hf_cd.add (hf_cd.comp hflip_cd)).div_const 2
  have hf_supp : Function.support f = ball (0 : ℝ × ℝ) η := φ.support_normed_eq
  have hK_zero : ∀ p : ℝ × ℝ, η ≤ |p.1| ∨ η ≤ |p.2| → evenMollifyKernel η hη p = 0 := by
    intro p hp
    have hnorm : η ≤ ‖p‖ := by
      rcases hp with h1 | h2
      · exact h1.trans (by simpa [Real.norm_eq_abs] using norm_fst_le p)
      · exact h2.trans (by simpa [Real.norm_eq_abs] using norm_snd_le p)
    have hp1 : p ∉ Function.support f := by
      rw [hf_supp, mem_ball_zero_iff]; exact not_lt.mpr hnorm
    have hp2 : flip p ∉ Function.support f := by
      rw [hf_supp, mem_ball_zero_iff]
      have hfn : ‖flip p‖ = ‖p‖ := by
        simp [flip, Prod.norm_def, Real.norm_eq_abs]
      rw [hfn]; exact not_lt.mpr hnorm
    rw [Function.notMem_support] at hp1 hp2
    simp only [hK_def, hp1, hp2, add_zero, zero_div]
  have hK_cs : HasCompactSupport (evenMollifyKernel η hη) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ × ℝ) η) ?_
    intro p hp
    rw [mem_closedBall_zero_iff]
    by_contra hlt
    push Not at hlt
    have hmax : η < max |p.1| |p.2| := by simpa [Prod.norm_def, Real.norm_eq_abs] using hlt
    rcases lt_max_iff.mp hmax with h1 | h2
    · exact hp (hK_zero p (Or.inl h1.le))
    · exact hp (hK_zero p (Or.inr h2.le))
  have hK_nn : ∀ p, 0 ≤ evenMollifyKernel η hη p := fun p =>
    div_nonneg (add_nonneg (φ.nonneg_normed p) (φ.nonneg_normed _)) (by norm_num)
  have hK_even : ∀ p, evenMollifyKernel η hη (p.1, -p.2) = evenMollifyKernel η hη p := fun p => by
    simp only [hK_def, flip, neg_neg, add_comm]
  have hf_int : Integrable f volume := hf_cd.continuous.integrable_of_hasCompactSupport
    φ.hasCompactSupport_normed
  have hf_flip_int : Integrable (fun p => f (flip p)) volume :=
    (measurePreserving_flipSnd.integrable_comp_emb flipSndEquiv.measurableEmbedding).mpr hf_int
  have hK_int : Integrable (evenMollifyKernel η hη) volume := by
    rw [hK_def]; exact (hf_int.add hf_flip_int).div_const 2
  have hK_mass : (∫ p : ℝ × ℝ, evenMollifyKernel η hη p) = 1 := by
    rw [hK_def, integral_div, integral_add hf_int hf_flip_int]
    have h1 : (∫ p : ℝ × ℝ, f p) = 1 := φ.integral_normed
    have h2 : (∫ p : ℝ × ℝ, f (flip p)) = 1 := by
      have := measurePreserving_flipSnd.integral_comp' (g := f)
      simpa [flip, flipSndEquiv_apply] using this.trans h1
    rw [h1, h2]; norm_num
  exact ⟨hK_cd, hK_cs, hK_nn, hK_even, hK_zero, hK_mass, hK_int⟩

/-- Auxiliary differentiation under the integral against `evenMollifyKernel` in a scalar parameter. -/
private lemma hasDerivAt_mollify_param {η a b r₀ : ℝ} (hη : 0 < η) (hr₀ : r₀ ∈ Ioo a b)
    {F F' : ℝ → ℝ × ℝ → ℝ}
    (hF_cont : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => F q.1 q.2) (Icc a b ×ˢ closedBall 0 η))
    (hF'_cont : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => F' q.1 q.2) (Icc a b ×ˢ closedBall 0 η))
    (hdiff : ∀ r ∈ Ioo a b, ∀ p ∈ ball (0 : ℝ × ℝ) η, HasDerivAt (fun t => F t p) (F' r p) r) :
    HasDerivAt (fun r => ∫ p : ℝ × ℝ, evenMollifyKernel η hη p * F r p)
      (∫ p : ℝ × ℝ, evenMollifyKernel η hη p * F' r₀ p) r₀ := by
  classical
  obtain ⟨hK_cd, _, hK_nn, _, hK_zero, _, hK_int⟩ := evenMollifyKernel_props hη
  have hK_cont : Continuous (evenMollifyKernel η hη) := hK_cd.continuous
  have hIoo_mem : Ioo a b ∈ 𝓝 r₀ := Ioo_mem_nhds hr₀.1 hr₀.2
  have hcomp : IsCompact (Icc a b ×ˢ closedBall (0 : ℝ × ℝ) η) :=
    isCompact_Icc.prod (isCompact_closedBall 0 η)
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hF'_cont
  set B := max M 0
  have hB_nn : 0 ≤ B := le_max_right _ _
  have hmeas_F : ∀ r ∈ Ioo a b, AEStronglyMeasurable (fun p => evenMollifyKernel η hη p * F r p) volume := by
    intro r hr
    have h1 : ContinuousOn (fun p : ℝ × ℝ => evenMollifyKernel η hη p * F r p) (closedBall 0 η) :=
      hK_cont.continuousOn.mul (hF_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun p hp => ⟨Ioo_subset_Icc_self hr, hp⟩)
    have h2 : (fun p : ℝ × ℝ => evenMollifyKernel η hη p * F r p) =
        (closedBall (0 : ℝ × ℝ) η).piecewise (fun p => evenMollifyKernel η hη p * F r p) (fun _ => 0) := by
      funext p; by_cases hp : p ∈ closedBall (0 : ℝ × ℝ) η
      · simp [Set.piecewise, hp]
      · simp only [Set.piecewise, hp, ↓reduceIte]
        rw [mem_closedBall_zero_iff, not_le] at hp
        have hmax : η < max |p.1| |p.2| := by simpa [Prod.norm_def, Real.norm_eq_abs] using hp
        rcases lt_max_iff.mp hmax with h | h
        · rw [hK_zero p (Or.inl h.le), zero_mul]
        · rw [hK_zero p (Or.inr h.le), zero_mul]
    rw [h2]
    exact (h1.measurable_piecewise continuousOn_const measurableSet_closedBall).aestronglyMeasurable
  have hmeas_F' : AEStronglyMeasurable (fun p => evenMollifyKernel η hη p * F' r₀ p) volume := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ => evenMollifyKernel η hη p * F' r₀ p) (closedBall 0 η) :=
      hK_cont.continuousOn.mul (hF'_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun p hp => ⟨Ioo_subset_Icc_self hr₀, hp⟩)
    have h2 : (fun p : ℝ × ℝ => evenMollifyKernel η hη p * F' r₀ p) =
        (closedBall (0 : ℝ × ℝ) η).piecewise (fun p => evenMollifyKernel η hη p * F' r₀ p) (fun _ => 0) := by
      funext p; by_cases hp : p ∈ closedBall (0 : ℝ × ℝ) η
      · simp [Set.piecewise, hp]
      · simp only [Set.piecewise, hp, ↓reduceIte]
        rw [mem_closedBall_zero_iff, not_le] at hp
        have hmax : η < max |p.1| |p.2| := by simpa [Prod.norm_def, Real.norm_eq_abs] using hp
        rcases lt_max_iff.mp hmax with h | h
        · rw [hK_zero p (Or.inl h.le), zero_mul]
        · rw [hK_zero p (Or.inr h.le), zero_mul]
    rw [h2]
    exact (h1.measurable_piecewise continuousOn_const measurableSet_closedBall).aestronglyMeasurable
  obtain ⟨MF, hMF⟩ := hcomp.exists_bound_of_continuousOn hF_cont
  have hF_int : Integrable (fun p => evenMollifyKernel η hη p * F r₀ p) volume := by
    refine Integrable.mono' (hK_int.const_mul (max MF 0)) (hmeas_F r₀ hr₀) (ae_of_all _ fun p => ?_)
    by_cases hp : p ∈ closedBall (0 : ℝ × ℝ) η
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn p), mul_comm]
      have hle : |F r₀ p| ≤ max MF 0 :=
        (by simpa [Real.norm_eq_abs] using hMF (r₀, p) ⟨Ioo_subset_Icc_self hr₀, hp⟩ : |F r₀ p| ≤ MF).trans
          (le_max_left _ _)
      exact mul_le_mul_of_nonneg_right hle (hK_nn p)
    · rw [mem_closedBall_zero_iff, not_le] at hp
      have hmax : η < max |p.1| |p.2| := by simpa [Prod.norm_def, Real.norm_eq_abs] using hp
      have hKz : evenMollifyKernel η hη p = 0 := by
        rcases lt_max_iff.mp hmax with h | h
        · exact hK_zero p (Or.inl h.le)
        · exact hK_zero p (Or.inr h.le)
      rw [hKz, zero_mul, norm_zero, mul_zero]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun r p => evenMollifyKernel η hη p * F' r p)
    (bound := fun p => B * evenMollifyKernel η hη p)
    hIoo_mem (Filter.eventually_of_mem hIoo_mem hmeas_F) hF_int hmeas_F'
    (ae_of_all _ fun p r hr => ?_) (hK_int.const_mul B) (ae_of_all _ fun p r hr => ?_)).2
  · by_cases hp : p ∈ closedBall (0 : ℝ × ℝ) η
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn p), mul_comm]
      have hle : |F' r p| ≤ B :=
        (by simpa [Real.norm_eq_abs] using hM (r, p) ⟨Ioo_subset_Icc_self hr, hp⟩ : |F' r p| ≤ M).trans
          (le_max_left _ _)
      exact mul_le_mul_of_nonneg_right hle (hK_nn p)
    · rw [mem_closedBall_zero_iff, not_le] at hp
      have hmax : η < max |p.1| |p.2| := by simpa [Prod.norm_def, Real.norm_eq_abs] using hp
      have hKz : evenMollifyKernel η hη p = 0 := by
        rcases lt_max_iff.mp hmax with h | h
        · exact hK_zero p (Or.inl h.le)
        · exact hK_zero p (Or.inr h.le)
      rw [hKz, zero_mul, norm_zero, mul_zero]
  · by_cases hp : p ∈ ball (0 : ℝ × ℝ) η
    · exact (hdiff r hr p hp).const_mul (evenMollifyKernel η hη p)
    · rw [mem_ball_zero_iff, not_lt] at hp
      have hmax : η ≤ max |p.1| |p.2| := by simpa [Prod.norm_def, Real.norm_eq_abs] using hp
      have hKz : evenMollifyKernel η hη p = 0 := by
        rcases le_max_iff.mp hmax with h | h
        · exact hK_zero p (Or.inl h)
        · exact hK_zero p (Or.inr h)
      simp only [hKz, zero_mul]
      exact hasDerivAt_const r (0 : ℝ)

/-- Average against `evenMollifyKernel` deviates by at most `ε` if `|g(q - p) - c| ≤ ε` on `ball 0 η`. -/
private lemma abs_mollify_sub_le {η ε c : ℝ} (hη : 0 < η) (_hε : 0 ≤ ε) {f : ℝ × ℝ → ℝ}
    (hf_cont : ContinuousOn f (closedBall 0 η))
    (hbd : ∀ p ∈ ball (0 : ℝ × ℝ) η, |f p - c| ≤ ε) :
    |(∫ p : ℝ × ℝ, evenMollifyKernel η hη p * f p) - c| ≤ ε := by
  classical
  obtain ⟨hK_cd, _, hK_nn, _, hK_zero, hK_mass, hK_int⟩ := evenMollifyKernel_props hη
  have hK_cont : Continuous (evenMollifyKernel η hη) := hK_cd.continuous
  have h1 : (∫ p : ℝ × ℝ, evenMollifyKernel η hη p * f p) - c =
      ∫ p : ℝ × ℝ, evenMollifyKernel η hη p * (f p - c) := by
    have hf_int : Integrable (fun p => evenMollifyKernel η hη p * f p) volume := by
      obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℝ × ℝ) η).exists_bound_of_continuousOn hf_cont
      have hmeas : AEStronglyMeasurable (fun p => evenMollifyKernel η hη p * f p) volume := by
        have hpc : ContinuousOn (fun p => evenMollifyKernel η hη p * f p) (closedBall 0 η) :=
          hK_cont.continuousOn.mul hf_cont
        have heq : (fun p => evenMollifyKernel η hη p * f p) =
            (closedBall (0 : ℝ × ℝ) η).piecewise (fun p => evenMollifyKernel η hη p * f p) (fun _ => 0) := by
          funext p; by_cases hp : p ∈ closedBall (0 : ℝ × ℝ) η
          · simp [Set.piecewise, hp]
          · simp only [Set.piecewise, hp, ↓reduceIte]
            rw [mem_closedBall_zero_iff, not_le] at hp
            have hmax : η < max |p.1| |p.2| := by simpa [Prod.norm_def, Real.norm_eq_abs] using hp
            rcases lt_max_iff.mp hmax with h | h
            · rw [hK_zero p (Or.inl h.le), zero_mul]
            · rw [hK_zero p (Or.inr h.le), zero_mul]
        rw [heq]
        exact (hpc.measurable_piecewise continuousOn_const measurableSet_closedBall).aestronglyMeasurable
      refine Integrable.mono' (hK_int.const_mul (max M 0)) hmeas (ae_of_all _ fun p => ?_)
      by_cases hp : p ∈ closedBall (0 : ℝ × ℝ) η
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn p), mul_comm]
        exact mul_le_mul_of_nonneg_right
          ((by simpa [Real.norm_eq_abs] using hM p hp : |f p| ≤ M).trans (le_max_left _ _)) (hK_nn p)
      · rw [mem_closedBall_zero_iff, not_le] at hp
        have hmax : η < max |p.1| |p.2| := by simpa [Prod.norm_def, Real.norm_eq_abs] using hp
        rcases lt_max_iff.mp hmax with h | h
        · rw [hK_zero p (Or.inl h.le), zero_mul, norm_zero, mul_zero]
        · rw [hK_zero p (Or.inr h.le), zero_mul, norm_zero, mul_zero]
    have hKc_int : Integrable (fun p => evenMollifyKernel η hη p * c) volume := hK_int.mul_const c
    have heq : (fun p => evenMollifyKernel η hη p * (f p - c)) =
        fun p => evenMollifyKernel η hη p * f p - evenMollifyKernel η hη p * c := by
      funext p; ring
    rw [heq, integral_sub hf_int hKc_int, integral_mul_const, hK_mass, one_mul]
  rw [h1]
  have hnorm : |∫ p : ℝ × ℝ, evenMollifyKernel η hη p * (f p - c)| ≤
      ∫ p : ℝ × ℝ, evenMollifyKernel η hη p * ε := by
    calc |∫ p : ℝ × ℝ, evenMollifyKernel η hη p * (f p - c)|
        ≤ ∫ p : ℝ × ℝ, ‖evenMollifyKernel η hη p * (f p - c)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ p : ℝ × ℝ, evenMollifyKernel η hη p * ε := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hK_int.mul_const ε) (ae_of_all _ fun p => ?_)
          dsimp only
          by_cases hp : p ∈ ball (0 : ℝ × ℝ) η
          · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn p)]
            exact mul_le_mul_of_nonneg_left (hbd p hp) (hK_nn p)
          · rw [mem_ball_zero_iff, not_lt] at hp
            have hmax : η ≤ max |p.1| |p.2| := by simpa [Prod.norm_def, Real.norm_eq_abs] using hp
            rcases le_max_iff.mp hmax with h | h
            · rw [hK_zero p (Or.inl h), zero_mul, norm_zero, zero_mul]
            · rw [hK_zero p (Or.inr h), zero_mul, norm_zero, zero_mul]
  rw [integral_mul_const, hK_mass, one_mul] at hnorm
  exact hnorm

/-- Pointwise bound on `evenMollifyKernel` average when `|f p| ≤ g p` on `ball 0 η`. -/
private lemma abs_mollify_le_const {η M : ℝ} (hη : 0 < η) (_hM : 0 ≤ M) {f : ℝ × ℝ → ℝ}
    (hbd : ∀ p ∈ ball (0 : ℝ × ℝ) η, |f p| ≤ M) :
    |∫ p : ℝ × ℝ, evenMollifyKernel η hη p * f p| ≤ M := by
  obtain ⟨_, _, hK_nn, _, hK_zero, hK_mass, hK_int⟩ := evenMollifyKernel_props hη
  calc |∫ p : ℝ × ℝ, evenMollifyKernel η hη p * f p|
      ≤ ∫ p : ℝ × ℝ, ‖evenMollifyKernel η hη p * f p‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ p : ℝ × ℝ, evenMollifyKernel η hη p * M := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hK_int.mul_const M) (ae_of_all _ fun p => ?_)
        dsimp only
        by_cases hp : p ∈ ball (0 : ℝ × ℝ) η
        · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn p)]
          exact mul_le_mul_of_nonneg_left (hbd p hp) (hK_nn p)
        · rw [mem_ball_zero_iff, not_lt] at hp
          have hmax : η ≤ max |p.1| |p.2| := by simpa [Prod.norm_def, Real.norm_eq_abs] using hp
          rcases le_max_iff.mp hmax with h | h
          · rw [hK_zero p (Or.inl h), zero_mul, norm_zero, zero_mul]
          · rw [hK_zero p (Or.inr h), zero_mul, norm_zero, zero_mul]
    _ = M := by rw [integral_mul_const, hK_mass, one_mul]

private lemma hasDerivAt_sub_shift {f : ℝ → ℝ} {f' r c : ℝ} (h : HasDerivAt f f' (r - c)) :
    HasDerivAt (fun x : ℝ => f (x - c)) f' r := by
  have h1 : HasDerivAt (fun x : ℝ => x - c) 1 r := (hasDerivAt_id r).sub_const c
  simpa [Function.comp_def] using h.comp r h1

private lemma continuousOn_uncurry_comp {α : Type*} [TopologicalSpace α] {g : ℝ → ℝ → ℝ}
    {f₁ f₂ : α → ℝ} {s : Set α} {T : Set (ℝ × ℝ)}
    (hg : ContinuousOn (Function.uncurry g) T)
    (hf : ContinuousOn (fun a => (f₁ a, f₂ a)) s)
    (hmap : MapsTo (fun a => (f₁ a, f₂ a)) s T) :
    ContinuousOn (fun a => g (f₁ a) (f₂ a)) s :=
  hg.comp hf hmap

/-- Time derivative of the even 2D mollification `zη`. -/
private lemma mollify_deriv_t {s₀ s₁ t₀ t₁ δ η : ℝ} {z zη : ℝ → ℝ → ℝ}
    (_hδ_pos : 0 < δ) (hη : 0 < η) (hη_δ : η < δ / 4) (hη_32 : η < 1 / 32)
    (hQ_sub : Icc (t₀ - δ) (t₁ + δ) ×ˢ Icc (-(31 / 16 : ℝ)) (31 / 16) ⊆ Ioo s₀ s₁ ×ˢ Ioo (-2) 2)
    (hQ_subC : Icc (t₀ - δ) (t₁ + δ) ×ˢ Icc (-(31 / 16 : ℝ)) (31 / 16) ⊆ Icc s₀ s₁ ×ˢ Icc (-2) 2)
    (hz_cont : ContinuousOn (Function.uncurry z) (Icc s₀ s₁ ×ˢ Icc (-2) 2))
    (hdtz_cont : ContinuousOn (Function.uncurry (dTime z)) (Ioo s₀ s₁ ×ˢ Ioo (-2) 2))
    (hdtz_has : ∀ t ∈ Ioo s₀ s₁, ∀ x ∈ Ioo (-2) 2, HasDerivAt (fun r => z r x) (dTime z t x) t)
    (hzη_eq : ∀ q ∈ Ioo (t₀ - δ / 2) (t₁ + δ / 2) ×ˢ Ioo (-(7 / 4 : ℝ)) (7 / 4),
      zη q.1 q.2 = ∫ p : ℝ × ℝ, evenMollifyKernel η hη p * z (q.1 - p.1) (q.2 - p.2))
    {t y : ℝ} (ht : t ∈ Icc t₀ t₁) (hy : y ∈ Icc (0 : ℝ) (3 / 2)) :
    HasDerivAt (fun r => zη r y)
      (∫ p : ℝ × ℝ, evenMollifyKernel η hη p * dTime z (t - p.1) (y - p.2)) t := by
  set Q : Set (ℝ × ℝ) := Icc (t₀ - δ) (t₁ + δ) ×ˢ Icc (-(31 / 16 : ℝ)) (31 / 16)
  have hmap_t : MapsTo (fun q : ℝ × (ℝ × ℝ) => (q.1 - q.2.1, y - q.2.2))
      (Icc (t₀ - δ / 4) (t₁ + δ / 4) ×ˢ closedBall (0 : ℝ × ℝ) η) Q := by
    rintro ⟨r, p⟩ ⟨hr, hp⟩
    rw [mem_closedBall_zero_iff] at hp
    have hp1 : |p.1| ≤ η := (by simpa [Real.norm_eq_abs] using norm_fst_le p : |p.1| ≤ ‖p‖).trans hp
    have hp2 : |p.2| ≤ η := (by simpa [Real.norm_eq_abs] using norm_snd_le p : |p.2| ≤ ‖p‖).trans hp
    exact ⟨⟨by linarith [hr.1, (abs_le.mp hp1).2, hη_δ], by linarith [hr.2, (abs_le.mp hp1).1, hη_δ]⟩,
           ⟨by linarith [hy.1, (abs_le.mp hp2).2, hη_32], by linarith [hy.2, (abs_le.mp hp2).1, hη_32]⟩⟩
  have hsub_t_cont : Continuous (fun q : ℝ × (ℝ × ℝ) => (q.1 - q.2.1, y - q.2.2)) :=
    (continuous_fst.sub (continuous_fst.comp continuous_snd)).prodMk
      (continuous_const.sub (continuous_snd.comp continuous_snd))
  have hz_t_c : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => z (q.1 - q.2.1) (y - q.2.2))
      (Icc (t₀ - δ / 4) (t₁ + δ / 4) ×ˢ closedBall (0 : ℝ × ℝ) η) :=
    continuousOn_uncurry_comp (hz_cont.mono hQ_subC) hsub_t_cont.continuousOn hmap_t
  have hdtz_t_c : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => dTime z (q.1 - q.2.1) (y - q.2.2))
      (Icc (t₀ - δ / 4) (t₁ + δ / 4) ×ˢ closedBall (0 : ℝ × ℝ) η) :=
    continuousOn_uncurry_comp (hdtz_cont.mono hQ_sub) hsub_t_cont.continuousOn hmap_t
  have hdt_int : HasDerivAt (fun r => ∫ p : ℝ × ℝ, evenMollifyKernel η hη p * z (r - p.1) (y - p.2))
      (∫ p : ℝ × ℝ, evenMollifyKernel η hη p * dTime z (t - p.1) (y - p.2)) t :=
    hasDerivAt_mollify_param (a := t₀ - δ / 4) (b := t₁ + δ / 4)
      (F := fun r p => z (r - p.1) (y - p.2)) (F' := fun r p => dTime z (r - p.1) (y - p.2))
      hη ⟨by linarith [ht.1, hη, hη_δ], by linarith [ht.2, hη, hη_δ]⟩ hz_t_c hdtz_t_c
      fun r hr p hp => by
        have hmem := hQ_sub (hmap_t (x := (r, p)) ⟨Ioo_subset_Icc_self hr, ball_subset_closedBall hp⟩)
        exact hasDerivAt_sub_shift (hdtz_has (r - p.1) hmem.1 (y - p.2) hmem.2)
  exact hdt_int.congr_of_eventuallyEq (Filter.eventually_of_mem
    (Ioo_mem_nhds (by linarith [ht.1, hη, hη_δ] : t₀ - δ / 2 < t) (by linarith [ht.2, hη, hη_δ] : t < t₁ + δ / 2))
    fun r hr => hzη_eq (r, y) ⟨hr, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩)

/-- First spatial derivative of the even 2D mollification `zη`. -/
private lemma mollify_deriv_x {s₀ s₁ t₀ t₁ δ η : ℝ} {z zη : ℝ → ℝ → ℝ}
    (_hδ_pos : 0 < δ) (hη : 0 < η) (hη_δ : η < δ / 4) (hη_32 : η < 1 / 32)
    (hQ_sub : Icc (t₀ - δ) (t₁ + δ) ×ˢ Icc (-(31 / 16 : ℝ)) (31 / 16) ⊆ Ioo s₀ s₁ ×ˢ Ioo (-2) 2)
    (hQ_subC : Icc (t₀ - δ) (t₁ + δ) ×ˢ Icc (-(31 / 16 : ℝ)) (31 / 16) ⊆ Icc s₀ s₁ ×ˢ Icc (-2) 2)
    (hz_cont : ContinuousOn (Function.uncurry z) (Icc s₀ s₁ ×ˢ Icc (-2) 2))
    (hdz_cont : ContinuousOn (Function.uncurry (dSpace z)) (Icc s₀ s₁ ×ˢ Icc (-2) 2))
    (hdz_has : ∀ t ∈ Icc s₀ s₁, ∀ x ∈ Ioo (-2) 2, HasDerivAt (z t) (dSpace z t x) x)
    (hzη_eq : ∀ q ∈ Ioo (t₀ - δ / 2) (t₁ + δ / 2) ×ˢ Ioo (-(7 / 4 : ℝ)) (7 / 4),
      zη q.1 q.2 = ∫ p : ℝ × ℝ, evenMollifyKernel η hη p * z (q.1 - p.1) (q.2 - p.2))
    {t : ℝ} (ht : t ∈ Icc t₀ t₁) {w : ℝ} (hw : w ∈ Ioo (-(1 / 8 : ℝ)) (13 / 8)) :
    HasDerivAt (zη t)
      (∫ p : ℝ × ℝ, evenMollifyKernel η hη p * dSpace z (t - p.1) (w - p.2)) w := by
  set Q : Set (ℝ × ℝ) := Icc (t₀ - δ) (t₁ + δ) ×ˢ Icc (-(31 / 16 : ℝ)) (31 / 16)
  have hmap_x : MapsTo (fun q : ℝ × (ℝ × ℝ) => (t - q.2.1, q.1 - q.2.2))
      (Icc (-(1 / 8 : ℝ)) (13 / 8) ×ˢ closedBall (0 : ℝ × ℝ) η) Q := by
    rintro ⟨r, p⟩ ⟨hr, hp⟩
    rw [mem_closedBall_zero_iff] at hp
    have hp1 : |p.1| ≤ η := (by simpa [Real.norm_eq_abs] using norm_fst_le p : |p.1| ≤ ‖p‖).trans hp
    have hp2 : |p.2| ≤ η := (by simpa [Real.norm_eq_abs] using norm_snd_le p : |p.2| ≤ ‖p‖).trans hp
    exact ⟨⟨by linarith [ht.1, (abs_le.mp hp1).2, hη_δ], by linarith [ht.2, (abs_le.mp hp1).1, hη_δ]⟩,
           ⟨by linarith [hr.1, (abs_le.mp hp2).2, hη_32], by linarith [hr.2, (abs_le.mp hp2).1, hη_32]⟩⟩
  have hsub_x_cont : Continuous (fun q : ℝ × (ℝ × ℝ) => (t - q.2.1, q.1 - q.2.2)) :=
    (continuous_const.sub (continuous_fst.comp continuous_snd)).prodMk
      (continuous_fst.sub (continuous_snd.comp continuous_snd))
  have hz_x_c : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => z (t - q.2.1) (q.1 - q.2.2))
      (Icc (-(1 / 8 : ℝ)) (13 / 8) ×ˢ closedBall (0 : ℝ × ℝ) η) :=
    continuousOn_uncurry_comp (hz_cont.mono hQ_subC) hsub_x_cont.continuousOn hmap_x
  have hdz_x_c : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => dSpace z (t - q.2.1) (q.1 - q.2.2))
      (Icc (-(1 / 8 : ℝ)) (13 / 8) ×ˢ closedBall (0 : ℝ × ℝ) η) :=
    continuousOn_uncurry_comp (hdz_cont.mono hQ_subC) hsub_x_cont.continuousOn hmap_x
  have h1 : HasDerivAt (fun r => ∫ p : ℝ × ℝ, evenMollifyKernel η hη p * z (t - p.1) (r - p.2))
      (∫ p : ℝ × ℝ, evenMollifyKernel η hη p * dSpace z (t - p.1) (w - p.2)) w :=
    hasDerivAt_mollify_param (a := -(1 / 8 : ℝ)) (b := 13 / 8)
      (F := fun r p => z (t - p.1) (r - p.2)) (F' := fun r p => dSpace z (t - p.1) (r - p.2))
      hη hw hz_x_c hdz_x_c
      fun r hr p hp => by
        have hmem := hQ_sub (hmap_x (x := (r, p)) ⟨Ioo_subset_Icc_self hr, ball_subset_closedBall hp⟩)
        exact hasDerivAt_sub_shift (hdz_has (t - p.1) (Ioo_subset_Icc_self hmem.1) (r - p.2) hmem.2)
  exact h1.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioo_mem_nhds hw.1 hw.2) fun r hr =>
    hzη_eq (t, r) ⟨⟨by linarith [ht.1, hη, hη_δ], by linarith [ht.2, hη, hη_δ]⟩,
      ⟨by linarith [hr.1], by linarith [hr.2]⟩⟩)

/-- Second spatial derivative of the even 2D mollification `zη`. -/
private lemma mollify_deriv_x2 {s₀ s₁ t₀ t₁ δ η : ℝ} {z zη : ℝ → ℝ → ℝ}
    (hη : 0 < η) (hη_δ : η < δ / 4) (hη_32 : η < 1 / 32)
    (hQ_sub : Icc (t₀ - δ) (t₁ + δ) ×ˢ Icc (-(31 / 16 : ℝ)) (31 / 16) ⊆ Ioo s₀ s₁ ×ˢ Ioo (-2) 2)
    (hQ_subC : Icc (t₀ - δ) (t₁ + δ) ×ˢ Icc (-(31 / 16 : ℝ)) (31 / 16) ⊆ Icc s₀ s₁ ×ˢ Icc (-2) 2)
    (hdz_cont : ContinuousOn (Function.uncurry (dSpace z)) (Icc s₀ s₁ ×ˢ Icc (-2) 2))
    (hd2z_cont : ContinuousOn (Function.uncurry (dSpace2 z)) (Ioo s₀ s₁ ×ˢ Ioo (-2) 2))
    (hd2z_has : ∀ t ∈ Ioo s₀ s₁, ∀ x ∈ Ioo (-2) 2, HasDerivAt (dSpace z t) (dSpace2 z t x) x)
    {t y : ℝ} (ht : t ∈ Icc t₀ t₁) (hy : y ∈ Icc (0 : ℝ) (3 / 2))
    (hdx_all : ∀ w ∈ Ioo (-(1 / 8 : ℝ)) (13 / 8),
      HasDerivAt (zη t) (∫ p : ℝ × ℝ, evenMollifyKernel η hη p * dSpace z (t - p.1) (w - p.2)) w) :
    HasDerivAt (deriv (zη t))
      (∫ p : ℝ × ℝ, evenMollifyKernel η hη p * dSpace2 z (t - p.1) (y - p.2)) y := by
  set Q : Set (ℝ × ℝ) := Icc (t₀ - δ) (t₁ + δ) ×ˢ Icc (-(31 / 16 : ℝ)) (31 / 16)
  have hmap_x : MapsTo (fun q : ℝ × (ℝ × ℝ) => (t - q.2.1, q.1 - q.2.2))
      (Icc (-(1 / 8 : ℝ)) (13 / 8) ×ˢ closedBall (0 : ℝ × ℝ) η) Q := by
    rintro ⟨r, p⟩ ⟨hr, hp⟩
    rw [mem_closedBall_zero_iff] at hp
    have hp1 : |p.1| ≤ η := (by simpa [Real.norm_eq_abs] using norm_fst_le p : |p.1| ≤ ‖p‖).trans hp
    have hp2 : |p.2| ≤ η := (by simpa [Real.norm_eq_abs] using norm_snd_le p : |p.2| ≤ ‖p‖).trans hp
    exact ⟨⟨by linarith [ht.1, (abs_le.mp hp1).2, hη_δ], by linarith [ht.2, (abs_le.mp hp1).1, hη_δ]⟩,
           ⟨by linarith [hr.1, (abs_le.mp hp2).2, hη_32], by linarith [hr.2, (abs_le.mp hp2).1, hη_32]⟩⟩
  have hsub_x_cont : Continuous (fun q : ℝ × (ℝ × ℝ) => (t - q.2.1, q.1 - q.2.2)) :=
    (continuous_const.sub (continuous_fst.comp continuous_snd)).prodMk
      (continuous_fst.sub (continuous_snd.comp continuous_snd))
  have hdz_x_c : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => dSpace z (t - q.2.1) (q.1 - q.2.2))
      (Icc (-(1 / 8 : ℝ)) (13 / 8) ×ˢ closedBall (0 : ℝ × ℝ) η) :=
    continuousOn_uncurry_comp (hdz_cont.mono hQ_subC) hsub_x_cont.continuousOn hmap_x
  have hd2z_x_c : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => dSpace2 z (t - q.2.1) (q.1 - q.2.2))
      (Icc (-(1 / 8 : ℝ)) (13 / 8) ×ˢ closedBall (0 : ℝ × ℝ) η) :=
    continuousOn_uncurry_comp (hd2z_cont.mono hQ_sub) hsub_x_cont.continuousOn hmap_x
  have hd2x_int : HasDerivAt (fun r => ∫ p : ℝ × ℝ, evenMollifyKernel η hη p * dSpace z (t - p.1) (r - p.2))
      (∫ p : ℝ × ℝ, evenMollifyKernel η hη p * dSpace2 z (t - p.1) (y - p.2)) y :=
    hasDerivAt_mollify_param (a := -(1 / 8 : ℝ)) (b := 13 / 8)
      (F := fun r p => dSpace z (t - p.1) (r - p.2)) (F' := fun r p => dSpace2 z (t - p.1) (r - p.2))
      hη ⟨by linarith [hy.1], by linarith [hy.2]⟩ hdz_x_c hd2z_x_c
      fun r hr p hp => by
        have hmem := hQ_sub (hmap_x (x := (r, p)) ⟨Ioo_subset_Icc_self hr, ball_subset_closedBall hp⟩)
        exact hasDerivAt_sub_shift (hd2z_has (t - p.1) hmem.1 (r - p.2) hmem.2)
  exact hd2x_int.congr_of_eventuallyEq (Filter.eventually_of_mem
    (Ioo_mem_nhds (by linarith [hy.1] : -(1 / 8) < y) (by linarith [hy.2] : y < 13 / 8))
    fun r hr => (hdx_all r hr).deriv)

/-- Standalone wrapper computing `∂_t zη`, `∂_x zη`, `∂_{xx} zη` for the even 2D mollification. -/
private lemma mollify_derivs {s₀ s₁ t₀ t₁ δ η : ℝ} {z zη : ℝ → ℝ → ℝ}
    (hδ_pos : 0 < δ) (hη : 0 < η) (hη_δ : η < δ / 4) (hη_32 : η < 1 / 32)
    (hQ_sub : Icc (t₀ - δ) (t₁ + δ) ×ˢ Icc (-(31 / 16 : ℝ)) (31 / 16) ⊆ Ioo s₀ s₁ ×ˢ Ioo (-2) 2)
    (hQ_subC : Icc (t₀ - δ) (t₁ + δ) ×ˢ Icc (-(31 / 16 : ℝ)) (31 / 16) ⊆ Icc s₀ s₁ ×ˢ Icc (-2) 2)
    (hz_cont : ContinuousOn (Function.uncurry z) (Icc s₀ s₁ ×ˢ Icc (-2) 2))
    (hdz_cont : ContinuousOn (Function.uncurry (dSpace z)) (Icc s₀ s₁ ×ˢ Icc (-2) 2))
    (hd2z_cont : ContinuousOn (Function.uncurry (dSpace2 z)) (Ioo s₀ s₁ ×ˢ Ioo (-2) 2))
    (hdtz_cont : ContinuousOn (Function.uncurry (dTime z)) (Ioo s₀ s₁ ×ˢ Ioo (-2) 2))
    (hdz_has : ∀ t ∈ Icc s₀ s₁, ∀ x ∈ Ioo (-2) 2, HasDerivAt (z t) (dSpace z t x) x)
    (hd2z_has : ∀ t ∈ Ioo s₀ s₁, ∀ x ∈ Ioo (-2) 2, HasDerivAt (dSpace z t) (dSpace2 z t x) x)
    (hdtz_has : ∀ t ∈ Ioo s₀ s₁, ∀ x ∈ Ioo (-2) 2, HasDerivAt (fun r => z r x) (dTime z t x) t)
    (hzη_eq : ∀ q ∈ Ioo (t₀ - δ / 2) (t₁ + δ / 2) ×ˢ Ioo (-(7 / 4 : ℝ)) (7 / 4),
      zη q.1 q.2 = ∫ p : ℝ × ℝ, evenMollifyKernel η hη p * z (q.1 - p.1) (q.2 - p.2)) :
    ∀ t ∈ Icc t₀ t₁, ∀ y ∈ Icc (0 : ℝ) (3 / 2),
      HasDerivAt (fun r => zη r y) (∫ p : ℝ × ℝ, evenMollifyKernel η hη p * dTime z (t - p.1) (y - p.2)) t ∧
      HasDerivAt (zη t) (∫ p : ℝ × ℝ, evenMollifyKernel η hη p * dSpace z (t - p.1) (y - p.2)) y ∧
      HasDerivAt (deriv (zη t)) (∫ p : ℝ × ℝ, evenMollifyKernel η hη p * dSpace2 z (t - p.1) (y - p.2)) y := by
  intro t ht y hy
  have hdx_all : ∀ w ∈ Ioo (-(1 / 8 : ℝ)) (13 / 8),
      HasDerivAt (zη t) (∫ p : ℝ × ℝ, evenMollifyKernel η hη p * dSpace z (t - p.1) (w - p.2)) w :=
    fun w hw => mollify_deriv_x hδ_pos hη hη_δ hη_32 hQ_sub hQ_subC hz_cont hdz_cont hdz_has hzη_eq ht hw
  exact ⟨mollify_deriv_t hδ_pos hη hη_δ hη_32 hQ_sub hQ_subC hz_cont hdtz_cont hdtz_has hzη_eq ht hy,
    hdx_all y ⟨by linarith [hy.1], by linarith [hy.2]⟩,
    mollify_deriv_x2 hη hη_δ hη_32 hQ_sub hQ_subC hdz_cont hd2z_cont hd2z_has ht hy hdx_all⟩

private noncomputable def expTaylor (n : ℕ) (r : ℝ) : ℝ :=
  ∑ m ∈ Finset.range n, r ^ m / (m.factorial : ℝ)

private lemma hasDerivAt_expTaylor (n : ℕ) (r : ℝ) :
    HasDerivAt (expTaylor (n + 1)) (expTaylor n r) r := by
  have hrew : expTaylor (n + 1) = fun x => 1 + ∑ m ∈ Finset.range n, x ^ (m + 1) / ((m + 1).factorial : ℝ) := by
    funext x; unfold expTaylor; rw [Finset.sum_range_succ']; simp [add_comm]
  rw [hrew]
  have hsum : HasDerivAt (fun x => ∑ m ∈ Finset.range n, x ^ (m + 1) / ((m + 1).factorial : ℝ))
      (∑ m ∈ Finset.range n, r ^ m / (m.factorial : ℝ)) r := by
    refine HasDerivAt.fun_sum fun m _ => ?_
    have hd := (hasDerivAt_pow (m + 1) r).div_const ((m + 1).factorial : ℝ)
    refine hd.congr_deriv ?_
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp [hm1, hmf]
  exact hsum.const_add 1

private lemma abs_exp_sub_expTaylor_le {R r : ℝ} (hr : |r| ≤ R) (n : ℕ) :
    |Real.exp r - expTaylor n r| ≤ Real.exp R - expTaylor n R := by
  have hsr : HasSum (fun m : ℕ => r ^ m / (m.factorial : ℝ)) (Real.exp r) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp r
  have hsR : HasSum (fun m : ℕ => R ^ m / (m.factorial : ℝ)) (Real.exp R) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp R
  have htr : Real.exp r - expTaylor n r = ∑' m : ℕ, r ^ (m + n) / ((m + n).factorial : ℝ) := by
    have h := hsr.summable.sum_add_tsum_nat_add n
    rw [hsr.tsum_eq] at h; unfold expTaylor; linarith
  have htR : Real.exp R - expTaylor n R = ∑' m : ℕ, R ^ (m + n) / ((m + n).factorial : ℝ) := by
    have h := hsR.summable.sum_add_tsum_nat_add n
    rw [hsR.tsum_eq] at h; unfold expTaylor; linarith
  rw [htr, htR]
  have hsumR_shift : Summable (fun m : ℕ => R ^ (m + n) / ((m + n).factorial : ℝ)) :=
    (summable_nat_add_iff n).mpr hsR.summable
  have hle : ∀ m : ℕ, ‖r ^ (m + n) / ((m + n).factorial : ℝ)‖ ≤ R ^ (m + n) / ((m + n).factorial : ℝ) := fun m => by
    rw [Real.norm_eq_abs, abs_div, abs_pow,
      abs_of_pos (show (0 : ℝ) < ((m + n).factorial : ℝ) from Nat.cast_pos.mpr (Nat.factorial_pos (m + n)))]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg r) hr _) (Nat.cast_nonneg _)
  have hsum_norm : Summable (fun m : ℕ => ‖r ^ (m + n) / ((m + n).factorial : ℝ)‖) :=
    hsumR_shift.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  calc |∑' m : ℕ, r ^ (m + n) / ((m + n).factorial : ℝ)|
      = ‖∑' m : ℕ, r ^ (m + n) / ((m + n).factorial : ℝ)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' m : ℕ, ‖r ^ (m + n) / ((m + n).factorial : ℝ)‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' m : ℕ, R ^ (m + n) / ((m + n).factorial : ℝ) := hsum_norm.tsum_le_tsum hle hsumR_shift

private lemma tendsto_exp_sub_expTaylor (R : ℝ) :
    Tendsto (fun n => Real.exp R - expTaylor n R) atTop (𝓝 0) := by
  have hsR : HasSum (fun m : ℕ => R ^ m / (m.factorial : ℝ)) (Real.exp R) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp R
  have h := (tendsto_const_nhds (x := Real.exp R)).sub hsR.tendsto_sum_nat
  simpa only [sub_self, expTaylor] using h

private noncomputable def gauss1D (ε u : ℝ) : ℝ :=
  (1 / (√(2 * Real.pi) * ε)) * Real.exp (-(u ^ 2 / (2 * ε ^ 2)))

private noncomputable def gaussPoly (ε : ℝ) (N : ℕ) (u : ℝ) : ℝ :=
  (1 / (√(2 * Real.pi) * ε)) * expTaylor N (-(u ^ 2 / (2 * ε ^ 2)))

private lemma gauss1D_pos {ε : ℝ} (hε : 0 < ε) (u : ℝ) : 0 < gauss1D ε u := by
  unfold gauss1D; positivity

private lemma gaussPoly_even (ε : ℝ) (N : ℕ) (u : ℝ) : gaussPoly ε N (-u) = gaussPoly ε N u := by
  unfold gaussPoly; simp

private lemma gauss1D_integrable {ε : ℝ} (hε : 0 < ε) : Integrable (gauss1D ε) volume := by
  have h : (fun u : ℝ => Real.exp (-(1 / (2 * ε ^ 2)) * u ^ 2)) =
      fun u : ℝ => Real.exp (-(u ^ 2 / (2 * ε ^ 2))) := by
    funext u; congr 1; ring
  have hi : Integrable (fun u : ℝ => Real.exp (-(u ^ 2 / (2 * ε ^ 2)))) volume := by
    rw [← h]; exact integrable_exp_neg_mul_sq (by positivity)
  exact hi.const_mul _

private lemma integral_gauss1D {ε : ℝ} (hε : 0 < ε) : (∫ u : ℝ, gauss1D ε u) = 1 := by
  unfold gauss1D
  rw [integral_const_mul]
  have h : (fun u : ℝ => Real.exp (-(u ^ 2 / (2 * ε ^ 2)))) =
      fun u : ℝ => Real.exp (-(1 / (2 * ε ^ 2)) * u ^ 2) := by
    funext u; congr 1; ring
  rw [h, integral_gaussian]
  have hsq : √(Real.pi / (1 / (2 * ε ^ 2))) = √(2 * Real.pi) * ε := by
    rw [div_div_eq_mul_div, div_one, show Real.pi * (2 * ε ^ 2) = (2 * Real.pi) * ε ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hε.le]
  rw [hsq]
  have hden : √(2 * Real.pi) * ε ≠ 0 := by positivity
  field_simp [hden]

private lemma gauss1D_tail_le {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    (∫ u in {u : ℝ | δ ≤ |u|}, gauss1D ε u) ≤ √2 * Real.exp (-(δ ^ 2 / (4 * ε ^ 2))) := by
  have hmeas : MeasurableSet {u : ℝ | δ ≤ |u|} :=
    isClosed_le continuous_const continuous_abs |>.measurableSet
  have hε2 : 0 < √2 * ε := by positivity
  have hpt : ∀ u ∈ {u : ℝ | δ ≤ |u|},
      gauss1D ε u ≤ √2 * Real.exp (-(δ ^ 2 / (4 * ε ^ 2))) * gauss1D (√2 * ε) u := by
    intro u hu
    have hu2 : δ ^ 2 ≤ u ^ 2 := by
      rw [← sq_abs u]; exact pow_le_pow_left₀ hδ.le hu 2
    unfold gauss1D
    have hcoef : 1 / (√(2 * Real.pi) * ε) = √2 * (1 / (√(2 * Real.pi) * (√2 * ε))) := by
      have h1 : √2 ≠ 0 := by positivity
      have h2 : √(2 * Real.pi) ≠ 0 := by positivity
      field_simp [h1, h2, hε.ne']
    have hexp : Real.exp (-(u ^ 2 / (2 * ε ^ 2))) ≤
        Real.exp (-(δ ^ 2 / (4 * ε ^ 2))) * Real.exp (-(u ^ 2 / (2 * (√2 * ε) ^ 2))) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have h1 : δ ^ 2 / (4 * ε ^ 2) ≤ u ^ 2 / (4 * ε ^ 2) :=
        div_le_div_of_nonneg_right hu2 (by positivity)
      have h2 : -(u ^ 2 / (2 * ε ^ 2)) = -(u ^ 2 / (4 * ε ^ 2)) + -(u ^ 2 / (2 * (2 * ε ^ 2))) := by ring
      linarith
    calc 1 / (√(2 * Real.pi) * ε) * Real.exp (-(u ^ 2 / (2 * ε ^ 2)))
        ≤ (√2 * (1 / (√(2 * Real.pi) * (√2 * ε)))) *
            (Real.exp (-(δ ^ 2 / (4 * ε ^ 2))) * Real.exp (-(u ^ 2 / (2 * (√2 * ε) ^ 2)))) := by
          rw [← hcoef]; exact mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = _ := by ring
  calc ∫ u in {u : ℝ | δ ≤ |u|}, gauss1D ε u
      ≤ ∫ u in {u : ℝ | δ ≤ |u|}, √2 * Real.exp (-(δ ^ 2 / (4 * ε ^ 2))) * gauss1D (√2 * ε) u :=
        setIntegral_mono_on (gauss1D_integrable hε).integrableOn
          ((gauss1D_integrable hε2).const_mul _).integrableOn hmeas hpt
    _ ≤ ∫ u : ℝ, √2 * Real.exp (-(δ ^ 2 / (4 * ε ^ 2))) * gauss1D (√2 * ε) u :=
        setIntegral_le_integral ((gauss1D_integrable hε2).const_mul _)
          (ae_of_all _ fun u => mul_nonneg (by positivity) (gauss1D_pos hε2 u).le)
    _ = √2 * Real.exp (-(δ ^ 2 / (4 * ε ^ 2))) := by
        rw [integral_const_mul, integral_gauss1D hε2, mul_one]

private lemma hasDerivAt_gauss1D {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    HasDerivAt (gauss1D ε) (-(u / ε ^ 2) * gauss1D ε u) u := by
  unfold gauss1D
  have h1 : HasDerivAt (fun w : ℝ => -(w ^ 2 / (2 * ε ^ 2))) (-(u / ε ^ 2)) u := by
    have := ((hasDerivAt_pow 2 u).div_const (2 * ε ^ 2)).neg
    refine this.congr_deriv ?_; field_simp [hε.ne']; ring
  refine (h1.exp.const_mul _).congr_deriv ?_; ring

private lemma hasDerivAt_gauss1D_deriv {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    HasDerivAt (fun w => -(w / ε ^ 2) * gauss1D ε w)
      ((-(1 / ε ^ 2)) * gauss1D ε u + (u ^ 2 / ε ^ 4) * gauss1D ε u) u := by
  have h1 : HasDerivAt (fun w : ℝ => -(w / ε ^ 2)) (-(1 / ε ^ 2)) u := by
    have := ((hasDerivAt_id' u).div_const (ε ^ 2)).neg
    refine this.congr_deriv ?_; ring
  refine (h1.mul (hasDerivAt_gauss1D hε u)).congr_deriv ?_; ring

private lemma hasDerivAt_gaussPoly {ε : ℝ} (hε : 0 < ε) (N : ℕ) (u : ℝ) :
    HasDerivAt (gaussPoly ε (N + 1)) (-(u / ε ^ 2) * gaussPoly ε N u) u := by
  unfold gaussPoly
  have h1 : HasDerivAt (fun w : ℝ => -(w ^ 2 / (2 * ε ^ 2))) (-(u / ε ^ 2)) u := by
    have := ((hasDerivAt_pow 2 u).div_const (2 * ε ^ 2)).neg
    refine this.congr_deriv ?_; field_simp [hε.ne']; ring
  refine (((hasDerivAt_expTaylor N _).comp u h1).const_mul _).congr_deriv ?_; ring

private lemma hasDerivAt_gaussPoly_deriv {ε : ℝ} (hε : 0 < ε) (N : ℕ) (u : ℝ) :
    HasDerivAt (fun w => -(w / ε ^ 2) * gaussPoly ε (N + 1) w)
      ((-(1 / ε ^ 2)) * gaussPoly ε (N + 1) u + (u ^ 2 / ε ^ 4) * gaussPoly ε N u) u := by
  have h1 : HasDerivAt (fun w : ℝ => -(w / ε ^ 2)) (-(1 / ε ^ 2)) u := by
    have := ((hasDerivAt_id' u).div_const (ε ^ 2)).neg
    refine this.congr_deriv ?_; ring
  refine (h1.mul (hasDerivAt_gaussPoly hε N u)).congr_deriv ?_; ring

private lemma contDiff_top_integral_gaussPoly {ε : ℝ} (N : ℕ) {f : ℝ × ℝ → ℝ}
    (hf_cont : Continuous f) (hf_cs : HasCompactSupport f) :
    ContDiff ℝ (⊤ : WithTop ℕ∞)
      (fun q : ℝ × ℝ => ∫ p : ℝ × ℝ, gaussPoly ε N (q.1 - p.1) * gaussPoly ε N (q.2 - p.2) * f p) := by
  have hexpand : ∀ (a b : ℝ), gaussPoly ε N (a - b) =
      ∑ m ∈ Finset.range N, ∑ i ∈ Finset.range (2 * m + 1),
        ((1 / (√(2 * Real.pi) * ε)) * (-(1 / (2 * ε ^ 2))) ^ m / (m.factorial : ℝ) *
          ((2 * m).choose i : ℝ) * (-b) ^ (2 * m - i)) * a ^ i := by
    intro a b
    unfold gaussPoly expTaylor
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hpow : (-(a - b) ^ 2 / (2 * ε ^ 2)) ^ m = (-(1 / (2 * ε ^ 2))) ^ m * (a - b) ^ (2 * m) := by
      rw [show -(a - b) ^ 2 / (2 * ε ^ 2) = -(1 / (2 * ε ^ 2)) * (a - b) ^ 2 by ring, mul_pow, ← pow_mul]
    have hbin : (a - b) ^ (2 * m) = ∑ i ∈ Finset.range (2 * m + 1), a ^ i * (-b) ^ (2 * m - i) * ((2 * m).choose i : ℝ) := by
      rw [sub_eq_add_neg, add_pow]
    rw [show -((a - b) ^ 2 / (2 * ε ^ 2)) = -(a - b) ^ 2 / (2 * ε ^ 2) by ring, hpow, hbin,
      Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_; ring
  have hfun : (fun q : ℝ × ℝ => ∫ p : ℝ × ℝ, gaussPoly ε N (q.1 - p.1) * gaussPoly ε N (q.2 - p.2) * f p) =
      fun q : ℝ × ℝ => ∑ m₁ ∈ Finset.range N, ∑ i₁ ∈ Finset.range (2 * m₁ + 1),
        ∑ m₂ ∈ Finset.range N, ∑ i₂ ∈ Finset.range (2 * m₂ + 1),
          (∫ p : ℝ × ℝ,
            ((1 / (√(2 * Real.pi) * ε)) * (-(1 / (2 * ε ^ 2))) ^ m₁ / (m₁.factorial : ℝ) *
              ((2 * m₁).choose i₁ : ℝ) * (-p.1) ^ (2 * m₁ - i₁)) *
            ((1 / (√(2 * Real.pi) * ε)) * (-(1 / (2 * ε ^ 2))) ^ m₂ / (m₂.factorial : ℝ) *
              ((2 * m₂).choose i₂ : ℝ) * (-p.2) ^ (2 * m₂ - i₂)) * f p) * (q.1 ^ i₁ * q.2 ^ i₂) := by
    funext q
    have hint_term : ∀ m₁ i₁ m₂ i₂ : ℕ, Integrable (fun p : ℝ × ℝ =>
        (((1 / (√(2 * Real.pi) * ε)) * (-(1 / (2 * ε ^ 2))) ^ m₁ / (m₁.factorial : ℝ) *
          ((2 * m₁).choose i₁ : ℝ) * (-p.1) ^ (2 * m₁ - i₁)) *
        ((1 / (√(2 * Real.pi) * ε)) * (-(1 / (2 * ε ^ 2))) ^ m₂ / (m₂.factorial : ℝ) *
          ((2 * m₂).choose i₂ : ℝ) * (-p.2) ^ (2 * m₂ - i₂)) * f p) * (q.1 ^ i₁ * q.2 ^ i₂)) volume := by
      intro m₁ i₁ m₂ i₂
      have hc : Continuous (fun p : ℝ × ℝ =>
        (((1 / (√(2 * Real.pi) * ε)) * (-(1 / (2 * ε ^ 2))) ^ m₁ / (m₁.factorial : ℝ) *
          ((2 * m₁).choose i₁ : ℝ) * (-p.1) ^ (2 * m₁ - i₁)) *
        ((1 / (√(2 * Real.pi) * ε)) * (-(1 / (2 * ε ^ 2))) ^ m₂ / (m₂.factorial : ℝ) *
          ((2 * m₂).choose i₂ : ℝ) * (-p.2) ^ (2 * m₂ - i₂)) * f p) * (q.1 ^ i₁ * q.2 ^ i₂)) := by
        fun_prop
      have hcs : HasCompactSupport (fun p : ℝ × ℝ =>
        (((1 / (√(2 * Real.pi) * ε)) * (-(1 / (2 * ε ^ 2))) ^ m₁ / (m₁.factorial : ℝ) *
          ((2 * m₁).choose i₁ : ℝ) * (-p.1) ^ (2 * m₁ - i₁)) *
        ((1 / (√(2 * Real.pi) * ε)) * (-(1 / (2 * ε ^ 2))) ^ m₂ / (m₂.factorial : ℝ) *
          ((2 * m₂).choose i₂ : ℝ) * (-p.2) ^ (2 * m₂ - i₂)) * f p) * (q.1 ^ i₁ * q.2 ^ i₂)) :=
        (hf_cs.mul_left).mul_right
      exact hc.integrable_of_hasCompactSupport hcs
    have hpt : ∀ p : ℝ × ℝ, gaussPoly ε N (q.1 - p.1) * gaussPoly ε N (q.2 - p.2) * f p =
        ∑ m₁ ∈ Finset.range N, ∑ i₁ ∈ Finset.range (2 * m₁ + 1),
          ∑ m₂ ∈ Finset.range N, ∑ i₂ ∈ Finset.range (2 * m₂ + 1),
            (((1 / (√(2 * Real.pi) * ε)) * (-(1 / (2 * ε ^ 2))) ^ m₁ / (m₁.factorial : ℝ) *
              ((2 * m₁).choose i₁ : ℝ) * (-p.1) ^ (2 * m₁ - i₁)) *
            ((1 / (√(2 * Real.pi) * ε)) * (-(1 / (2 * ε ^ 2))) ^ m₂ / (m₂.factorial : ℝ) *
              ((2 * m₂).choose i₂ : ℝ) * (-p.2) ^ (2 * m₂ - i₂)) * f p) * (q.1 ^ i₁ * q.2 ^ i₂) := by
      intro p
      rw [hexpand q.1 p.1, hexpand q.2 p.2]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m₁ _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i₁ _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m₂ _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i₂ _ => ?_; ring
    simp_rw [hpt]
    have hint_finset : ∀ (s : Finset ℕ) (F : ℕ → ℝ × ℝ → ℝ),
        (∀ i ∈ s, Integrable (F i) volume) → Integrable (fun p => ∑ i ∈ s, F i p) volume := by
      intro s F hF
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hF a (Finset.mem_insert_self a s)).add (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))
    have hsum_int : ∀ (s : Finset ℕ) (F : ℕ → ℝ × ℝ → ℝ),
        (∀ i ∈ s, Integrable (F i) volume) →
        (∫ p : ℝ × ℝ, ∑ i ∈ s, F i p) = ∑ i ∈ s, ∫ p : ℝ × ℝ, F i p := by
      intro s F hF
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        have hIa : Integrable (F a) volume := hF a (Finset.mem_insert_self a s)
        have hIs : Integrable (fun p => ∑ i ∈ s, F i p) volume :=
          hint_finset s F fun i hi => hF i (Finset.mem_insert_of_mem hi)
        rw [integral_add hIa hIs, ih fun i hi => hF i (Finset.mem_insert_of_mem hi)]
    refine (hsum_int _ _ fun m₁ _ => hint_finset _ _ fun i₁ _ =>
      hint_finset _ _ fun m₂ _ => hint_finset _ _ fun i₂ _ => hint_term m₁ i₁ m₂ i₂).trans ?_
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    refine (hsum_int _ _ fun i₁ _ => hint_finset _ _ fun m₂ _ =>
      hint_finset _ _ fun i₂ _ => hint_term m₁ i₁ m₂ i₂).trans ?_
    refine Finset.sum_congr rfl fun i₁ _ => ?_
    refine (hsum_int _ _ fun m₂ _ => hint_finset _ _ fun i₂ _ => hint_term m₁ i₁ m₂ i₂).trans ?_
    refine Finset.sum_congr rfl fun m₂ _ => ?_
    refine (hsum_int _ _ fun i₂ _ => hint_term m₁ i₁ m₂ i₂).trans ?_
    refine Finset.sum_congr rfl fun i₂ _ => ?_
    exact integral_mul_const _ _
  rw [hfun]
  exact ContDiff.sum fun m₁ _ => ContDiff.sum fun i₁ _ => ContDiff.sum fun m₂ _ => ContDiff.sum fun i₂ _ =>
    contDiff_const.mul ((contDiff_fst.pow i₁).mul (contDiff_snd.pow i₂))

/-- Helper: Gaussian 2D convolution of a continuous bounded uniformly-continuous function `g`
approximates `g` uniformly as `ε → 0`. -/
private lemma abs_gauss2D_conv_sub_le {ε δ M τ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hM : 0 ≤ M) (hτ : 0 ≤ τ)
    {g : ℝ → ℝ → ℝ} (hg_cont : Continuous (Function.uncurry g))
    (hg_bd : ∀ q : ℝ × ℝ, |g q.1 q.2| ≤ M)
    (hg_unif : ∀ t y : ℝ, ∀ u : ℝ × ℝ, |u.1| < δ → |u.2| < δ → |g (t - u.1) (y - u.2) - g t y| ≤ τ)
    (t y : ℝ) :
    |(∫ u : ℝ × ℝ, gauss1D ε u.1 * gauss1D ε u.2 * g (t - u.1) (y - u.2)) - g t y| ≤
      τ + 4 * √2 * M * Real.exp (-(δ ^ 2 / (4 * ε ^ 2))) := by
  have hG_int : Integrable (fun u : ℝ × ℝ => gauss1D ε u.1 * gauss1D ε u.2) volume :=
    (gauss1D_integrable hε).mul_prod (gauss1D_integrable hε)
  have hG_mass : (∫ u : ℝ × ℝ, gauss1D ε u.1 * gauss1D ε u.2) = 1 := by
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, integral_prod_mul,
      integral_gauss1D hε, mul_one]
  have hG_nn : ∀ u : ℝ × ℝ, 0 ≤ gauss1D ε u.1 * gauss1D ε u.2 := fun u =>
    mul_nonneg (gauss1D_pos hε u.1).le (gauss1D_pos hε u.2).le
  have hsub_cont : Continuous (fun u : ℝ × ℝ => g (t - u.1) (y - u.2)) :=
    hg_cont.comp ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd))
  have hf_int : Integrable (fun u : ℝ × ℝ => gauss1D ε u.1 * gauss1D ε u.2 * g (t - u.1) (y - u.2)) volume :=
    Integrable.mono' (hG_int.const_mul M)
      (((by unfold gauss1D; fun_prop : Continuous fun u : ℝ × ℝ => gauss1D ε u.1 * gauss1D ε u.2).mul hsub_cont).aestronglyMeasurable)
      (ae_of_all _ fun u => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hG_nn u), mul_comm]
        exact mul_le_mul_of_nonneg_right (hg_bd (t - u.1, y - u.2)) (hG_nn u))
  have hdiff_eq : (∫ u : ℝ × ℝ, gauss1D ε u.1 * gauss1D ε u.2 * g (t - u.1) (y - u.2)) - g t y =
      ∫ u : ℝ × ℝ, gauss1D ε u.1 * gauss1D ε u.2 * (g (t - u.1) (y - u.2) - g t y) := by
    have hc : g t y = ∫ u : ℝ × ℝ, gauss1D ε u.1 * gauss1D ε u.2 * g t y := by
      rw [integral_mul_const, hG_mass, one_mul]
    conv_lhs => rw [hc]
    rw [← integral_sub hf_int (hG_int.mul_const (g t y))]
    refine integral_congr_ae (ae_of_all _ fun u => by ring)
  rw [hdiff_eq]
  set S₁ : Set (ℝ × ℝ) := {u : ℝ × ℝ | δ ≤ |u.1|}
  set S₂ : Set (ℝ × ℝ) := {u : ℝ × ℝ | δ ≤ |u.2|}
  have hS₁m : MeasurableSet S₁ := (isClosed_le continuous_const (continuous_abs.comp continuous_fst)).measurableSet
  have hS₂m : MeasurableSet S₂ := (isClosed_le continuous_const (continuous_abs.comp continuous_snd)).measurableSet
  let dom : ℝ × ℝ → ℝ := fun u =>
    τ * (gauss1D ε u.1 * gauss1D ε u.2) +
    2 * M * S₁.indicator (fun u => gauss1D ε u.1 * gauss1D ε u.2) u +
    2 * M * S₂.indicator (fun u => gauss1D ε u.1 * gauss1D ε u.2) u
  have hdom_int : Integrable dom volume :=
    ((hG_int.const_mul τ).add ((hG_int.indicator hS₁m).const_mul (2 * M))).add
      ((hG_int.indicator hS₂m).const_mul (2 * M))
  have hpt : ∀ u : ℝ × ℝ, ‖gauss1D ε u.1 * gauss1D ε u.2 * (g (t - u.1) (y - u.2) - g t y)‖ ≤ dom u := by
    intro u
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hG_nn u)]
    dsimp only [dom]
    have h1nn : 0 ≤ 2 * M * S₁.indicator (fun u => gauss1D ε u.1 * gauss1D ε u.2) u :=
      mul_nonneg (by positivity) (Set.indicator_nonneg (fun w _ => hG_nn w) u)
    have h2nn : 0 ≤ 2 * M * S₂.indicator (fun u => gauss1D ε u.1 * gauss1D ε u.2) u :=
      mul_nonneg (by positivity) (Set.indicator_nonneg (fun w _ => hG_nn w) u)
    have hτnn : 0 ≤ τ * (gauss1D ε u.1 * gauss1D ε u.2) := mul_nonneg hτ (hG_nn u)
    by_cases hu1 : δ ≤ |u.1|
    · have hmem : u ∈ S₁ := hu1
      rw [Set.indicator_of_mem hmem]
      have h2M : |g (t - u.1) (y - u.2) - g t y| ≤ 2 * M :=
        (abs_sub _ _).trans (by linarith [hg_bd (t - u.1, y - u.2), hg_bd (t, y)])
      have hmul := mul_le_mul_of_nonneg_left h2M (hG_nn u)
      linarith
    · by_cases hu2 : δ ≤ |u.2|
      · have hmem : u ∈ S₂ := hu2
        rw [Set.indicator_of_mem hmem]
        have h2M : |g (t - u.1) (y - u.2) - g t y| ≤ 2 * M :=
          (abs_sub _ _).trans (by linarith [hg_bd (t - u.1, y - u.2), hg_bd (t, y)])
        have hmul := mul_le_mul_of_nonneg_left h2M (hG_nn u)
        linarith
      · push Not at hu1 hu2
        have hmul := mul_le_mul_of_nonneg_left (hg_unif t y u hu1 hu2) (hG_nn u)
        linarith
  have hnorm_le : |∫ u : ℝ × ℝ, gauss1D ε u.1 * gauss1D ε u.2 * (g (t - u.1) (y - u.2) - g t y)| ≤
      ∫ u : ℝ × ℝ, dom u :=
    (norm_integral_le_integral_norm _).trans
      (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hdom_int (ae_of_all _ hpt))
  have hI1 : (∫ u : ℝ × ℝ, S₁.indicator (fun u => gauss1D ε u.1 * gauss1D ε u.2) u) ≤
      √2 * Real.exp (-(δ ^ 2 / (4 * ε ^ 2))) := by
    have heq : (fun u : ℝ × ℝ => S₁.indicator (fun u => gauss1D ε u.1 * gauss1D ε u.2) u) =
        fun u => ({x : ℝ | δ ≤ |x|}.indicator (gauss1D ε) u.1) * gauss1D ε u.2 := by
      funext u; by_cases h : δ ≤ |u.1|
      · simp [S₁, Set.indicator_of_mem, h]
      · simp [S₁, Set.indicator_of_notMem, h]
    rw [heq, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, integral_prod_mul,
      integral_gauss1D hε, mul_one, integral_indicator (isClosed_le continuous_const continuous_abs).measurableSet]
    exact gauss1D_tail_le hε hδ
  have hI2 : (∫ u : ℝ × ℝ, S₂.indicator (fun u => gauss1D ε u.1 * gauss1D ε u.2) u) ≤
      √2 * Real.exp (-(δ ^ 2 / (4 * ε ^ 2))) := by
    have heq : (fun u : ℝ × ℝ => S₂.indicator (fun u => gauss1D ε u.1 * gauss1D ε u.2) u) =
        fun u => gauss1D ε u.1 * ({x : ℝ | δ ≤ |x|}.indicator (gauss1D ε) u.2) := by
      funext u; by_cases h : δ ≤ |u.2|
      · simp [S₂, Set.indicator_of_mem, h]
      · simp [S₂, Set.indicator_of_notMem, h]
    rw [heq, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, integral_prod_mul,
      integral_gauss1D hε, one_mul, integral_indicator (isClosed_le continuous_const continuous_abs).measurableSet]
    exact gauss1D_tail_le hε hδ
  have hdom_eval : (∫ u : ℝ × ℝ, dom u) =
      τ + 2 * M * (∫ u : ℝ × ℝ, S₁.indicator (fun u => gauss1D ε u.1 * gauss1D ε u.2) u) +
      2 * M * (∫ u : ℝ × ℝ, S₂.indicator (fun u => gauss1D ε u.1 * gauss1D ε u.2) u) := by
    have hI0 : Integrable (fun u : ℝ × ℝ => τ * (gauss1D ε u.1 * gauss1D ε u.2)) volume := hG_int.const_mul τ
    have hI1' : Integrable (fun u : ℝ × ℝ => 2 * M * S₁.indicator (fun u => gauss1D ε u.1 * gauss1D ε u.2) u) volume :=
      (hG_int.indicator hS₁m).const_mul (2 * M)
    have hI2' : Integrable (fun u : ℝ × ℝ => 2 * M * S₂.indicator (fun u => gauss1D ε u.1 * gauss1D ε u.2) u) volume :=
      (hG_int.indicator hS₂m).const_mul (2 * M)
    have hI01 : Integrable (fun u : ℝ × ℝ => τ * (gauss1D ε u.1 * gauss1D ε u.2) +
        2 * M * S₁.indicator (fun u => gauss1D ε u.1 * gauss1D ε u.2) u) volume := hI0.add hI1'
    dsimp only [dom]
    rw [integral_add hI01 hI2', integral_add hI0 hI1',
      integral_const_mul, integral_const_mul, integral_const_mul, hG_mass, mul_one]
  refine hnorm_le.trans ?_
  rw [hdom_eval]
  have h1 := mul_le_mul_of_nonneg_left hI1 (by positivity : 0 ≤ 2 * M)
  have h2 := mul_le_mul_of_nonneg_left hI2 (by positivity : 0 ≤ 2 * M)
  linarith

/-- Helper: differentiate `r ↦ ∫ p, K(r, p) * f p` under the integral when `f` has compact support
inside `closedBall 0 R`. -/
private lemma hasDerivAt_integral_compact_param {r₀ R : ℝ} {K K' : ℝ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (hf_cont : Continuous f) (hsupp : ∀ p, R < ‖p‖ → f p = 0)
    (hK_cont : Continuous (fun q : ℝ × (ℝ × ℝ) => K q.1 q.2))
    (hK'_cont : Continuous (fun q : ℝ × (ℝ × ℝ) => K' q.1 q.2))
    (hdiff : ∀ r ∈ Ioo (r₀ - 1) (r₀ + 1), ∀ p, HasDerivAt (fun t => K t p) (K' r p) r) :
    HasDerivAt (fun r => ∫ p : ℝ × ℝ, K r p * f p) (∫ p : ℝ × ℝ, K' r₀ p * f p) r₀ := by
  have hcomp : IsCompact (Icc (r₀ - 1) (r₀ + 1) ×ˢ closedBall (0 : ℝ × ℝ) (max R 0)) :=
    isCompact_Icc.prod (isCompact_closedBall 0 _)
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hK'_cont.continuousOn
  set B := max M 0
  have hB_nn : 0 ≤ B := le_max_right _ _
  have hfsupp : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ × ℝ) (max R 0)) fun p hp => ?_
    rw [mem_closedBall_zero_iff]; by_contra hgt; push Not at hgt
    exact hp (hsupp p (lt_of_le_of_lt (le_max_left _ _) hgt))
  have hf_abs_int : Integrable (fun p : ℝ × ℝ => B * |f p|) volume :=
    (hf_cont.abs.integrable_of_hasCompactSupport hfsupp.abs).const_mul B
  have hmeas_F : ∀ r, AEStronglyMeasurable (fun p : ℝ × ℝ => K r p * f p) volume := fun r =>
    ((hK_cont.comp (continuous_const.prodMk continuous_id)).mul hf_cont).aestronglyMeasurable
  have hmeas_F' : AEStronglyMeasurable (fun p : ℝ × ℝ => K' r₀ p * f p) volume :=
    ((hK'_cont.comp (continuous_const.prodMk continuous_id)).mul hf_cont).aestronglyMeasurable
  have hF_int : Integrable (fun p : ℝ × ℝ => K r₀ p * f p) volume :=
    ((hK_cont.comp (continuous_const.prodMk continuous_id)).mul hf_cont).integrable_of_hasCompactSupport
      hfsupp.mul_left
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Ioo_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun r => hmeas_F r) hF_int hmeas_F'
    (ae_of_all _ fun p r hr => ?_) hf_abs_int
    (ae_of_all _ fun p r hr => (hdiff r hr p).mul_const (f p))).2
  by_cases hp : ‖p‖ ≤ max R 0
  · have hmem : (r, p) ∈ Icc (r₀ - 1) (r₀ + 1) ×ˢ closedBall (0 : ℝ × ℝ) (max R 0) :=
      ⟨Ioo_subset_Icc_self hr, by simpa [mem_closedBall_zero_iff] using hp⟩
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right
      ((by simpa [Real.norm_eq_abs] using hM (r, p) hmem : |K' r p| ≤ M).trans (le_max_left _ _))
      (abs_nonneg _)
  · push Not at hp
    rw [hsupp p (lt_of_le_of_lt (le_max_left _ _) hp), mul_zero, norm_zero, abs_zero, mul_zero]

set_option maxHeartbeats 1200000 in
/-- Smooth compactly supported even `f` can be approximated in `C^{1,2}` on `[t₀, t₁] × [-2, 2]`
by an even **real-analytic** (`ContDiff ℝ ⊤`) polynomial `p`! -/
private lemma approx_even_analytic {t₀ t₁ τ : ℝ} (hτ : 0 < τ)
    {f : ℝ → ℝ → ℝ}
    (hf_cd : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry f))
    (hf_cs : HasCompactSupport (Function.uncurry f))
    (hf_even : ∀ t y, f t (-y) = f t y) :
    ∃ p : ℝ → ℝ → ℝ,
      ContDiff ℝ (⊤ : WithTop ℕ∞) (Function.uncurry p) ∧
      (∀ t y, p t (-y) = p t y) ∧
      (∀ t ∈ Icc t₀ t₁, ∀ y ∈ Icc (-2 : ℝ) 2,
        |p t y - f t y| ≤ τ ∧
        |dTime p t y - dTime f t y| ≤ τ ∧
        |dSpace p t y - dSpace f t y| ≤ τ ∧
        |dSpace2 p t y - dSpace2 f t y| ≤ τ) := by
  -- 1. Extract support radius `R_f ≥ 1` and global continuity/compact support of `f, dTime f, dSpace f, dSpace2 f`
  obtain ⟨Rf0, hRf0⟩ := hf_cs.isBounded.subset_closedBall (0 : ℝ × ℝ)
  set Rf : ℝ := max Rf0 1
  have hRf_pos : 0 < Rf := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hsupp_f : ∀ q : ℝ × ℝ, Rf < ‖q‖ → Function.uncurry f q = 0 := fun q hq => by
    by_contra hne
    have hmem : q ∈ closedBall (0 : ℝ × ℝ) Rf0 := hRf0 (subset_tsupport _ (Function.mem_support.mpr hne))
    rw [mem_closedBall_zero_iff] at hmem
    linarith [le_max_left Rf0 1]
  have hf_cont : Continuous (Function.uncurry f) := hf_cd.continuous
  have hdt_cd : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (dTime f)) := by
    have h1 : Function.uncurry (dTime f) = fun q : ℝ × ℝ => fderiv ℝ (Function.uncurry f) q (1, 0) := by
      funext ⟨t, y⟩
      have hd := ((hf_cd.differentiable (by simp)).differentiableAt (x := (t, y))).hasFDerivAt.comp t
        ((hasDerivAt_id' t).prodMk (hasDerivAt_const t y)).hasFDerivAt
      have hd' : HasDerivAt (fun x => f x y) (fderiv ℝ (Function.uncurry f) (t, y) (1, 0)) t := by
        simpa [Function.comp_def, Function.uncurry] using hd.hasDerivAt
      exact hd'.deriv
    rw [h1]
    exact ((hf_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const)
  have hdx_cd : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (dSpace f)) := by
    have h1 : Function.uncurry (dSpace f) = fun q : ℝ × ℝ => fderiv ℝ (Function.uncurry f) q (0, 1) := by
      funext ⟨t, y⟩
      have hd := ((hf_cd.differentiable (by simp)).differentiableAt (x := (t, y))).hasFDerivAt.comp y
        ((hasDerivAt_const y t).prodMk (hasDerivAt_id' y)).hasFDerivAt
      have hd' : HasDerivAt (f t) (fderiv ℝ (Function.uncurry f) (t, y) (0, 1)) y := by
        simpa [Function.comp_def, Function.uncurry] using hd.hasDerivAt
      exact hd'.deriv
    rw [h1]
    exact ((hf_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const)
  have hd2x_cd : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (dSpace2 f)) := by
    have h1 : Function.uncurry (dSpace2 f) = fun q : ℝ × ℝ => fderiv ℝ (Function.uncurry (dSpace f)) q (0, 1) := by
      funext ⟨t, y⟩
      have hd := ((hdx_cd.differentiable (by simp)).differentiableAt (x := (t, y))).hasFDerivAt.comp y
        ((hasDerivAt_const y t).prodMk (hasDerivAt_id' y)).hasFDerivAt
      have hd' : HasDerivAt (dSpace f t) (fderiv ℝ (Function.uncurry (dSpace f)) (t, y) (0, 1)) y := by
        simpa [Function.comp_def, Function.uncurry] using hd.hasDerivAt
      exact hd'.deriv
    rw [h1]
    exact ((hdx_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const)
  have hdt_has : ∀ t y, HasDerivAt (fun r => f r y) (dTime f t y) t := fun t y =>
    (((hf_cd.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)) t).hasDerivAt
  have hdx_has : ∀ t y, HasDerivAt (f t) (dSpace f t y) y := fun t y =>
    (((hf_cd.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) y).hasDerivAt
  have hd2x_has : ∀ t y, HasDerivAt (dSpace f t) (dSpace2 f t y) y := fun t y =>
    (((hdx_cd.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) y).hasDerivAt
  have hsupp_zero_open : ∀ g : ℝ → ℝ → ℝ, (∀ q : ℝ × ℝ, Rf < ‖q‖ → g q.1 q.2 = 0) →
      HasCompactSupport (Function.uncurry g) := fun g hg =>
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ × ℝ) Rf) fun q hq => by
      rw [mem_closedBall_zero_iff]; by_contra hgt; push Not at hgt; exact hq (hg q hgt)
  have hdt_cs : HasCompactSupport (Function.uncurry (dTime f)) := hsupp_zero_open (dTime f) fun q hq => by
    have hev : (fun r => f r q.2) =ᶠ[𝓝 q.1] fun _ => 0 := by
      have hopen : IsOpen {p : ℝ × ℝ | Rf < ‖p‖} := isOpen_lt continuous_const continuous_norm
      have hmem : {r : ℝ | Rf < ‖(r, q.2)‖} ∈ 𝓝 q.1 :=
        (hopen.preimage (continuous_id.prodMk continuous_const)).mem_nhds hq
      exact Filter.eventually_of_mem hmem fun r hr => hsupp_f (r, q.2) hr
    unfold dTime; rw [hev.deriv_eq, deriv_const]
  have hdx_cs : HasCompactSupport (Function.uncurry (dSpace f)) := hsupp_zero_open (dSpace f) fun q hq => by
    have hev : f q.1 =ᶠ[𝓝 q.2] fun _ => 0 := by
      have hopen : IsOpen {p : ℝ × ℝ | Rf < ‖p‖} := isOpen_lt continuous_const continuous_norm
      have hmem : {r : ℝ | Rf < ‖(q.1, r)‖} ∈ 𝓝 q.2 :=
        (hopen.preimage (continuous_const.prodMk continuous_id)).mem_nhds hq
      exact Filter.eventually_of_mem hmem fun r hr => hsupp_f (q.1, r) hr
    unfold dSpace; rw [hev.deriv_eq, deriv_const]
  have hd2x_cs : HasCompactSupport (Function.uncurry (dSpace2 f)) := hsupp_zero_open (dSpace2 f) fun q hq => by
    have hev : dSpace f q.1 =ᶠ[𝓝 q.2] fun _ => 0 := by
      have hopen : IsOpen {p : ℝ × ℝ | Rf < ‖p‖} := isOpen_lt continuous_const continuous_norm
      have hmem : {r : ℝ | Rf < ‖(q.1, r)‖} ∈ 𝓝 q.2 :=
        (hopen.preimage (continuous_const.prodMk continuous_id)).mem_nhds hq
      refine Filter.eventually_of_mem hmem fun r hr => ?_
      have hev2 : f q.1 =ᶠ[𝓝 r] fun _ => 0 :=
        Filter.eventually_of_mem ((hopen.preimage (continuous_const.prodMk continuous_id)).mem_nhds hr)
          fun w hw => hsupp_f (q.1, w) hw
      unfold dSpace; rw [hev2.deriv_eq, deriv_const]
    change deriv (dSpace f q.1) q.2 = 0
    rw [hev.deriv_eq, deriv_const]
  -- Bounds and uniform continuity for all 4 compactly supported continuous functions
  have hbd_uc : ∀ g : ℝ → ℝ → ℝ, Continuous (Function.uncurry g) → HasCompactSupport (Function.uncurry g) →
      (∃ M ≥ 0, ∀ q : ℝ × ℝ, |g q.1 q.2| ≤ M) ∧
      (∃ δ > 0, ∀ t y : ℝ, ∀ u : ℝ × ℝ, |u.1| < δ → |u.2| < δ → |g (t - u.1) (y - u.2) - g t y| ≤ τ / 4) := by
    intro g hgc hgcs
    constructor
    · obtain ⟨M, hM⟩ := hgcs.exists_bound_of_continuous hgc
      exact ⟨max M 0, le_max_right _ _, fun q => (by simpa [Real.norm_eq_abs, Function.uncurry] using hM q : |g q.1 q.2| ≤ M).trans (le_max_left _ _)⟩
    · have huc := hgcs.uniformContinuous_of_continuous hgc
      obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuous_iff.mp huc (τ / 4) (by positivity)
      refine ⟨δ, hδ, fun t y u hu1 hu2 => ?_⟩
      have hd : dist (t - u.1, y - u.2) (t, y) < δ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_sub_cancel_left, sub_sub_cancel_left, abs_neg, abs_neg]
        exact max_lt hu1 hu2
      exact (by simpa [Real.dist_eq, Function.uncurry] using hmod hd : |g (t - u.1) (y - u.2) - g t y| < τ / 4).le
  obtain ⟨⟨M0, hM0, hb0⟩, ⟨δ0, hδ0, huc0⟩⟩ := hbd_uc f hf_cont hf_cs
  obtain ⟨⟨Mt, hMt, hbt⟩, ⟨δt, hδt, huct⟩⟩ := hbd_uc (dTime f) hdt_cd.continuous hdt_cs
  obtain ⟨⟨Mx, hMx, hbx⟩, ⟨δx, hδx, hucx⟩⟩ := hbd_uc (dSpace f) hdx_cd.continuous hdx_cs
  obtain ⟨⟨M2, hM2, hb2⟩, ⟨δ2, hδ2, huc2⟩⟩ := hbd_uc (dSpace2 f) hd2x_cd.continuous hd2x_cs
  set δ := min (min δ0 δt) (min δx δ2)
  have hδ : 0 < δ := lt_min (lt_min hδ0 hδt) (lt_min hδx hδ2)
  set M := max (max M0 Mt) (max Mx M2) + 1
  have hM : 0 < M := by positivity
  -- Choose `ε > 0` so `4 * √2 * M * exp(-(δ^2 / (4 * ε^2))) ≤ τ / 4`
  have hex_ε : ∃ ε : ℝ, 0 < ε ∧ 4 * √2 * M * Real.exp (-(δ ^ 2 / (4 * ε ^ 2))) ≤ τ / 4 := by
    set L := max (Real.log (16 * √2 * M / τ)) 1
    have hL : 0 < L := lt_of_lt_of_le one_pos (le_max_right _ _)
    set ε := δ / (2 * √L)
    refine ⟨ε, by positivity, ?_⟩
    have harg : δ ^ 2 / (4 * ε ^ 2) = L := by
      dsimp only [ε]; rw [div_pow, mul_pow, Real.sq_sqrt hL.le]
      field_simp [hδ.ne', hL.ne']; ring
    rw [harg, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos L)]
    have hexp_ge : 16 * √2 * M / τ ≤ Real.exp L := by
      rw [← Real.exp_log (by positivity : 0 < 16 * √2 * M / τ)]
      exact Real.exp_le_exp.mpr (le_max_left _ _)
    have hmul := mul_le_mul_of_nonneg_left hexp_ge (by positivity : 0 ≤ τ / 4)
    have heq : τ / 4 * (16 * √2 * M / τ) = 4 * √2 * M := by field_simp [hτ.ne']; ring
    linarith
  obtain ⟨ε, hε, hε_small⟩ := hex_ε
  -- Define Gaussian convolution `g(t, y) := ∫ p, gauss1D ε (t - p.1) * gauss1D ε (y - p.2) * f p.1 p.2`
  let g : ℝ → ℝ → ℝ := fun t y => ∫ p : ℝ × ℝ, gauss1D ε (t - p.1) * gauss1D ε (y - p.2) * f p.1 p.2
  have hg_uform : ∀ t y, g t y = ∫ u : ℝ × ℝ, gauss1D ε u.1 * gauss1D ε u.2 * f (t - u.1) (y - u.2) := fun t y => by
    have h := integral_sub_left_eq_self (fun p : ℝ × ℝ => gauss1D ε (t - p.1) * gauss1D ε (y - p.2) * f p.1 p.2)
      volume (t, y)
    simpa only [g, Prod.fst_sub, Prod.snd_sub, sub_sub_cancel] using h.symm
  -- Derivatives of `g` in BOTH `u`-form (for comparing with `f`) and `p`-form (for comparing with `P_N`)!
  have hG_int : Integrable (fun u : ℝ × ℝ => gauss1D ε u.1 * gauss1D ε u.2) volume :=
    (gauss1D_integrable hε).mul_prod (gauss1D_integrable hε)
  have hG_nn : ∀ u : ℝ × ℝ, 0 ≤ gauss1D ε u.1 * gauss1D ε u.2 := fun u =>
    mul_nonneg (gauss1D_pos hε u.1).le (gauss1D_pos hε u.2).le
  have hG_cont : Continuous (fun u : ℝ × ℝ => gauss1D ε u.1 * gauss1D ε u.2) := by unfold gauss1D; fun_prop
  have hdt_g_u : ∀ t y, HasDerivAt (fun r => g r y)
      (∫ u : ℝ × ℝ, gauss1D ε u.1 * gauss1D ε u.2 * dTime f (t - u.1) (y - u.2)) t := by
    intro t y
    have hfun : (fun r => g r y) = fun r => ∫ u : ℝ × ℝ, gauss1D ε u.1 * gauss1D ε u.2 * f (r - u.1) (y - u.2) :=
      funext fun r => hg_uform r y
    rw [hfun]
    have hF_m : ∀ r, AEStronglyMeasurable (fun u : ℝ × ℝ => gauss1D ε u.1 * gauss1D ε u.2 * f (r - u.1) (y - u.2)) volume :=
      fun r => (hG_cont.mul (hf_cont.comp ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd)))).aestronglyMeasurable
    have hF_i : Integrable (fun u : ℝ × ℝ => gauss1D ε u.1 * gauss1D ε u.2 * f (t - u.1) (y - u.2)) volume :=
      Integrable.mono' (hG_int.const_mul M0) (hF_m t) (ae_of_all _ fun u => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hG_nn u), mul_comm]
        exact mul_le_mul_of_nonneg_right (hb0 (t - u.1, y - u.2)) (hG_nn u))
    have hF'_m : AEStronglyMeasurable (fun u : ℝ × ℝ => gauss1D ε u.1 * gauss1D ε u.2 * dTime f (t - u.1) (y - u.2)) volume :=
      (hG_cont.mul (hdt_cd.continuous.comp ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd)))).aestronglyMeasurable
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F' := fun r (u : ℝ × ℝ) => gauss1D ε u.1 * gauss1D ε u.2 * dTime f (r - u.1) (y - u.2))
      (Ioo_mem_nhds (by linarith : t - 1 < t) (by linarith : t < t + 1))
      (Eventually.of_forall hF_m) hF_i hF'_m
      (ae_of_all _ fun u r _ => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hG_nn u), mul_comm]
        exact mul_le_mul_of_nonneg_right (hbt (r - u.1, y - u.2)) (hG_nn u))
      (hG_int.const_mul Mt)
      (ae_of_all _ fun u r _ => by
        have hd := (hdt_has (r - u.1) (y - u.2)).comp r ((hasDerivAt_id' r).sub_const u.1)
        simpa using hd.const_mul (gauss1D ε u.1 * gauss1D ε u.2))).2
  have hdx_g_u : ∀ t y, HasDerivAt (g t)
      (∫ u : ℝ × ℝ, gauss1D ε u.1 * gauss1D ε u.2 * dSpace f (t - u.1) (y - u.2)) y := by
    intro t y
    have hfun : g t = fun r => ∫ u : ℝ × ℝ, gauss1D ε u.1 * gauss1D ε u.2 * f (t - u.1) (r - u.2) :=
      funext fun r => hg_uform t r
    rw [hfun]
    have hF_m : ∀ r, AEStronglyMeasurable (fun u : ℝ × ℝ => gauss1D ε u.1 * gauss1D ε u.2 * f (t - u.1) (r - u.2)) volume :=
      fun r => (hG_cont.mul (hf_cont.comp ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd)))).aestronglyMeasurable
    have hF_i : Integrable (fun u : ℝ × ℝ => gauss1D ε u.1 * gauss1D ε u.2 * f (t - u.1) (y - u.2)) volume :=
      Integrable.mono' (hG_int.const_mul M0) (hF_m y) (ae_of_all _ fun u => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hG_nn u), mul_comm]
        exact mul_le_mul_of_nonneg_right (hb0 (t - u.1, y - u.2)) (hG_nn u))
    have hF'_m : AEStronglyMeasurable (fun u : ℝ × ℝ => gauss1D ε u.1 * gauss1D ε u.2 * dSpace f (t - u.1) (y - u.2)) volume :=
      (hG_cont.mul (hdx_cd.continuous.comp ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd)))).aestronglyMeasurable
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F' := fun r (u : ℝ × ℝ) => gauss1D ε u.1 * gauss1D ε u.2 * dSpace f (t - u.1) (r - u.2))
      (Ioo_mem_nhds (by linarith : y - 1 < y) (by linarith : y < y + 1))
      (Eventually.of_forall hF_m) hF_i hF'_m
      (ae_of_all _ fun u r _ => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hG_nn u), mul_comm]
        exact mul_le_mul_of_nonneg_right (hbx (t - u.1, r - u.2)) (hG_nn u))
      (hG_int.const_mul Mx)
      (ae_of_all _ fun u r _ => by
        have hd := (hdx_has (t - u.1) (r - u.2)).comp r ((hasDerivAt_id' r).sub_const u.2)
        simpa using hd.const_mul (gauss1D ε u.1 * gauss1D ε u.2))).2
  have hd2x_g_u : ∀ t y, HasDerivAt (dSpace g t)
      (∫ u : ℝ × ℝ, gauss1D ε u.1 * gauss1D ε u.2 * dSpace2 f (t - u.1) (y - u.2)) y := by
    intro t y
    have hfun : dSpace g t = fun r => ∫ u : ℝ × ℝ, gauss1D ε u.1 * gauss1D ε u.2 * dSpace f (t - u.1) (r - u.2) :=
      funext fun r => (hdx_g_u t r).deriv
    rw [hfun]
    have hF_m : ∀ r, AEStronglyMeasurable (fun u : ℝ × ℝ => gauss1D ε u.1 * gauss1D ε u.2 * dSpace f (t - u.1) (r - u.2)) volume :=
      fun r => (hG_cont.mul (hdx_cd.continuous.comp ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd)))).aestronglyMeasurable
    have hF_i : Integrable (fun u : ℝ × ℝ => gauss1D ε u.1 * gauss1D ε u.2 * dSpace f (t - u.1) (y - u.2)) volume :=
      Integrable.mono' (hG_int.const_mul Mx) (hF_m y) (ae_of_all _ fun u => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hG_nn u), mul_comm]
        exact mul_le_mul_of_nonneg_right (hbx (t - u.1, y - u.2)) (hG_nn u))
    have hF'_m : AEStronglyMeasurable (fun u : ℝ × ℝ => gauss1D ε u.1 * gauss1D ε u.2 * dSpace2 f (t - u.1) (y - u.2)) volume :=
      (hG_cont.mul (hd2x_cd.continuous.comp ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd)))).aestronglyMeasurable
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F' := fun r (u : ℝ × ℝ) => gauss1D ε u.1 * gauss1D ε u.2 * dSpace2 f (t - u.1) (r - u.2))
      (Ioo_mem_nhds (by linarith : y - 1 < y) (by linarith : y < y + 1))
      (Eventually.of_forall hF_m) hF_i hF'_m
      (ae_of_all _ fun u r _ => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hG_nn u), mul_comm]
        exact mul_le_mul_of_nonneg_right (hb2 (t - u.1, r - u.2)) (hG_nn u))
      (hG_int.const_mul M2)
      (ae_of_all _ fun u r _ => by
        have hd := (hd2x_has (t - u.1) (r - u.2)).comp r ((hasDerivAt_id' r).sub_const u.2)
        simpa using hd.const_mul (gauss1D ε u.1 * gauss1D ε u.2))).2
  -- Also `p`-form derivatives of `g`!
  have hdt_g_p : ∀ t y, dTime g t y =
      ∫ p : ℝ × ℝ, (-(t - p.1) / ε ^ 2 * gauss1D ε (t - p.1)) * gauss1D ε (y - p.2) * f p.1 p.2 := fun t y => by
    have hd := hasDerivAt_integral_compact_param (r₀ := t) (R := Rf) (f := Function.uncurry f)
      (K := fun r p => gauss1D ε (r - p.1) * gauss1D ε (y - p.2))
      (K' := fun r p => (-(r - p.1) / ε ^ 2 * gauss1D ε (r - p.1)) * gauss1D ε (y - p.2))
      hf_cont hsupp_f (by unfold gauss1D; fun_prop) (by unfold gauss1D; fun_prop)
      fun r _ p => by
        have h1 := (hasDerivAt_gauss1D hε (r - p.1)).comp r ((hasDerivAt_id' r).sub_const p.1)
        refine (h1.mul_const (gauss1D ε (y - p.2))).congr_deriv ?_; ring
    exact hd.deriv
  have hdx_g_p : ∀ t y, dSpace g t y =
      ∫ p : ℝ × ℝ, gauss1D ε (t - p.1) * (-(y - p.2) / ε ^ 2 * gauss1D ε (y - p.2)) * f p.1 p.2 := fun t y => by
    have hd := hasDerivAt_integral_compact_param (r₀ := y) (R := Rf) (f := Function.uncurry f)
      (K := fun r p => gauss1D ε (t - p.1) * gauss1D ε (r - p.2))
      (K' := fun r p => gauss1D ε (t - p.1) * (-(r - p.2) / ε ^ 2 * gauss1D ε (r - p.2)))
      hf_cont hsupp_f (by unfold gauss1D; fun_prop) (by unfold gauss1D; fun_prop)
      fun r _ p => by
        have h1 := (hasDerivAt_gauss1D hε (r - p.2)).comp r ((hasDerivAt_id' r).sub_const p.2)
        refine (h1.const_mul (gauss1D ε (t - p.1))).congr_deriv ?_; ring
    exact hd.deriv
  have hd2x_g_p : ∀ t y, dSpace2 g t y =
      ∫ p : ℝ × ℝ, gauss1D ε (t - p.1) *
        ((-(1 / ε ^ 2)) * gauss1D ε (y - p.2) + ((y - p.2) ^ 2 / ε ^ 4) * gauss1D ε (y - p.2)) * f p.1 p.2 := fun t y => by
    have hfun : dSpace g t = fun r =>
        ∫ p : ℝ × ℝ, gauss1D ε (t - p.1) * (-(r - p.2) / ε ^ 2 * gauss1D ε (r - p.2)) * f p.1 p.2 :=
      funext fun r => hdx_g_p t r
    change deriv (dSpace g t) y = _; rw [hfun]
    have hd := hasDerivAt_integral_compact_param (r₀ := y) (R := Rf) (f := Function.uncurry f)
      (K := fun r p => gauss1D ε (t - p.1) * (-(r - p.2) / ε ^ 2 * gauss1D ε (r - p.2)))
      (K' := fun r p => gauss1D ε (t - p.1) *
        ((-(1 / ε ^ 2)) * gauss1D ε (r - p.2) + ((r - p.2) ^ 2 / ε ^ 4) * gauss1D ε (r - p.2)))
      hf_cont hsupp_f (by unfold gauss1D; fun_prop) (by unfold gauss1D; fun_prop)
      fun r _ p => by
        have h1 := (hasDerivAt_gauss1D_deriv hε (r - p.2)).comp r ((hasDerivAt_id' r).sub_const p.2)
        have hrew : (fun w => -(w / ε ^ 2) * gauss1D ε w) ∘ (fun w => w - p.2) =
            fun w => -(w - p.2) / ε ^ 2 * gauss1D ε (w - p.2) := by
          funext w; simp only [Function.comp_apply]; ring
        rw [hrew] at h1
        simpa using h1.const_mul (gauss1D ε (t - p.1))
    exact hd.deriv
  -- Choose Taylor truncation order `N` for `P(t, y) := ∫ p, gaussPoly ε (N+2) (t - p.1) * gaussPoly ε (N+2) (y - p.2) * f p`
  set Rbox : ℝ := max |t₀| |t₁| + 2 + Rf + 1
  have hRbox_pos : 0 < Rbox := by positivity
  set Rexp : ℝ := Rbox ^ 2 / (2 * ε ^ 2)
  have hRexp_nn : 0 ≤ Rexp := by positivity
  set If : ℝ := ∫ p : ℝ × ℝ, |f p.1 p.2|
  have hIf_nn : 0 ≤ If := integral_nonneg fun _ => abs_nonneg _
  set Cε : ℝ := 1 / (√(2 * Real.pi) * ε)
  have hCε_pos : 0 < Cε := by positivity
  have hG1_le : ∀ u : ℝ, gauss1D ε u ≤ Cε := fun u => by
    unfold gauss1D; exact mul_le_of_le_one_right hCε_pos.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  set Cscale : ℝ := (2 * Cε + 1) * (1 + Rbox / ε ^ 2 + 1 / ε ^ 2 + Rbox ^ 2 / ε ^ 4) * Cε * (If + 1)
  have hCscale_pos : 0 < Cscale := by positivity
  have htend_N : Tendsto (fun N : ℕ => Real.exp Rexp - expTaylor N Rexp) atTop (𝓝 0) :=
    tendsto_exp_sub_expTaylor Rexp
  have hsmall_N : ∀ᶠ N : ℕ in atTop,
      Real.exp Rexp - expTaylor N Rexp < min (1 / (Cε + 1)) (τ / (8 * Cscale)) := by
    have hpos : 0 < min (1 / (Cε + 1)) (τ / (8 * Cscale)) := lt_min (by positivity) (by positivity)
    filter_upwards [(tendsto_order.mp htend_N).2 _ hpos] with N hN; exact hN
  obtain ⟨N, hN0, hN1, hN2⟩ : ∃ N : ℕ,
      Real.exp Rexp - expTaylor N Rexp ≤ min (1 / (Cε + 1)) (τ / (8 * Cscale)) ∧
      Real.exp Rexp - expTaylor (N + 1) Rexp ≤ min (1 / (Cε + 1)) (τ / (8 * Cscale)) ∧
      Real.exp Rexp - expTaylor (N + 2) Rexp ≤ min (1 / (Cε + 1)) (τ / (8 * Cscale)) := by
    rw [Filter.eventually_atTop] at hsmall_N
    obtain ⟨N, hN⟩ := hsmall_N
    exact ⟨N, (hN N le_rfl).le, (hN (N + 1) (by omega)).le, (hN (N + 2) (by omega)).le⟩
  let P : ℝ → ℝ → ℝ := fun t y =>
    ∫ p : ℝ × ℝ, gaussPoly ε (N + 2) (t - p.1) * gaussPoly ε (N + 2) (y - p.2) * f p.1 p.2
  have hP_cd : ContDiff ℝ (⊤ : WithTop ℕ∞) (Function.uncurry P) :=
    contDiff_top_integral_gaussPoly (N + 2) hf_cont hf_cs
  have hP_even : ∀ t y, P t (-y) = P t y := fun t y => by
    dsimp only [P]
    have hmp := measurePreserving_flipSnd.integral_comp'
      (g := fun p : ℝ × ℝ => gaussPoly ε (N + 2) (t - p.1) * gaussPoly ε (N + 2) (-y - p.2) * f p.1 p.2)
    rw [← hmp]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only [flipSndEquiv_apply]
    rw [show -y - -p.2 = -(y - p.2) by ring, gaussPoly_even, hf_even]
  -- Derivatives of `P` in `p`-form
  have hQP_cont : ∀ m : ℕ, Continuous (gaussPoly ε m) := fun m => by
    unfold gaussPoly expTaylor; fun_prop
  have hdt_P : ∀ t y, dTime P t y =
      ∫ p : ℝ × ℝ, (-(t - p.1) / ε ^ 2 * gaussPoly ε (N + 1) (t - p.1)) * gaussPoly ε (N + 2) (y - p.2) * f p.1 p.2 := fun t y => by
    have hd := hasDerivAt_integral_compact_param (r₀ := t) (R := Rf) (f := Function.uncurry f)
      (K := fun r p => gaussPoly ε (N + 2) (r - p.1) * gaussPoly ε (N + 2) (y - p.2))
      (K' := fun r p => (-(r - p.1) / ε ^ 2 * gaussPoly ε (N + 1) (r - p.1)) * gaussPoly ε (N + 2) (y - p.2))
      hf_cont hsupp_f
      (((hQP_cont _).comp (continuous_fst.sub (continuous_fst.comp continuous_snd))).mul
        ((hQP_cont _).comp (continuous_const.sub (continuous_snd.comp continuous_snd))))
      (((((continuous_fst.sub (continuous_fst.comp continuous_snd)).neg.div_const (ε ^ 2)).mul
        ((hQP_cont _).comp (continuous_fst.sub (continuous_fst.comp continuous_snd))))).mul
        ((hQP_cont _).comp (continuous_const.sub (continuous_snd.comp continuous_snd))))
      fun r _ p => by
        have h1 := (hasDerivAt_gaussPoly hε (N + 1) (r - p.1)).comp r ((hasDerivAt_id' r).sub_const p.1)
        refine (h1.mul_const (gaussPoly ε (N + 2) (y - p.2))).congr_deriv ?_; ring
    exact hd.deriv
  have hdx_P : ∀ t y, dSpace P t y =
      ∫ p : ℝ × ℝ, gaussPoly ε (N + 2) (t - p.1) * (-(y - p.2) / ε ^ 2 * gaussPoly ε (N + 1) (y - p.2)) * f p.1 p.2 := fun t y => by
    have hd := hasDerivAt_integral_compact_param (r₀ := y) (R := Rf) (f := Function.uncurry f)
      (K := fun r p => gaussPoly ε (N + 2) (t - p.1) * gaussPoly ε (N + 2) (r - p.2))
      (K' := fun r p => gaussPoly ε (N + 2) (t - p.1) * (-(r - p.2) / ε ^ 2 * gaussPoly ε (N + 1) (r - p.2)))
      hf_cont hsupp_f
      (((hQP_cont _).comp (continuous_const.sub (continuous_fst.comp continuous_snd))).mul
        ((hQP_cont _).comp (continuous_fst.sub (continuous_snd.comp continuous_snd))))
      (((hQP_cont _).comp (continuous_const.sub (continuous_fst.comp continuous_snd))).mul
        (((continuous_fst.sub (continuous_snd.comp continuous_snd)).neg.div_const (ε ^ 2)).mul
          ((hQP_cont _).comp (continuous_fst.sub (continuous_snd.comp continuous_snd)))))
      fun r _ p => by
        have h1 := (hasDerivAt_gaussPoly hε (N + 1) (r - p.2)).comp r ((hasDerivAt_id' r).sub_const p.2)
        refine (h1.const_mul (gaussPoly ε (N + 2) (t - p.1))).congr_deriv ?_; ring
    exact hd.deriv
  have hd2x_P : ∀ t y, dSpace2 P t y =
      ∫ p : ℝ × ℝ, gaussPoly ε (N + 2) (t - p.1) *
        ((-(1 / ε ^ 2)) * gaussPoly ε (N + 1) (y - p.2) + ((y - p.2) ^ 2 / ε ^ 4) * gaussPoly ε N (y - p.2)) * f p.1 p.2 := fun t y => by
    have hfun : dSpace P t = fun r =>
        ∫ p : ℝ × ℝ, gaussPoly ε (N + 2) (t - p.1) * (-(r - p.2) / ε ^ 2 * gaussPoly ε (N + 1) (r - p.2)) * f p.1 p.2 :=
      funext fun r => hdx_P t r
    change deriv (dSpace P t) y = _; rw [hfun]
    have hd := hasDerivAt_integral_compact_param (r₀ := y) (R := Rf) (f := Function.uncurry f)
      (K := fun r p => gaussPoly ε (N + 2) (t - p.1) * (-(r - p.2) / ε ^ 2 * gaussPoly ε (N + 1) (r - p.2)))
      (K' := fun r p => gaussPoly ε (N + 2) (t - p.1) *
        ((-(1 / ε ^ 2)) * gaussPoly ε (N + 1) (r - p.2) + ((r - p.2) ^ 2 / ε ^ 4) * gaussPoly ε N (r - p.2)))
      hf_cont hsupp_f
      (((hQP_cont _).comp (continuous_const.sub (continuous_fst.comp continuous_snd))).mul
        (((continuous_fst.sub (continuous_snd.comp continuous_snd)).neg.div_const (ε ^ 2)).mul
          ((hQP_cont _).comp (continuous_fst.sub (continuous_snd.comp continuous_snd)))))
      (((hQP_cont _).comp (continuous_const.sub (continuous_fst.comp continuous_snd))).mul
        ((continuous_const.mul ((hQP_cont _).comp (continuous_fst.sub (continuous_snd.comp continuous_snd)))).add
          ((((continuous_fst.sub (continuous_snd.comp continuous_snd)).pow 2).div_const (ε ^ 4)).mul
            ((hQP_cont _).comp (continuous_fst.sub (continuous_snd.comp continuous_snd))))))
      fun r _ p => by
        have h1 := (hasDerivAt_gaussPoly_deriv hε N (r - p.2)).comp r ((hasDerivAt_id' r).sub_const p.2)
        have hrew : (fun w => -(w / ε ^ 2) * gaussPoly ε (N + 1) w) ∘ (fun w => w - p.2) =
            fun w => -(w - p.2) / ε ^ 2 * gaussPoly ε (N + 1) (w - p.2) := by
          funext w; simp only [Function.comp_apply]; ring
        rw [hrew] at h1
        simpa using h1.const_mul (gaussPoly ε (N + 2) (t - p.1))
    exact hd.deriv
  -- Uniform error bounds between `gaussPoly` and `gauss1D` on `|u| ≤ Rbox`
  have herr_Q : ∀ m ∈ ({N, N + 1, N + 2} : Finset ℕ), ∀ u : ℝ, |u| ≤ Rbox →
      |gaussPoly ε m u - gauss1D ε u| ≤ Cε * (τ / (8 * Cscale)) ∧ |gaussPoly ε m u| ≤ 2 * Cε := by
    intro m hm u hu
    have harg : |-(u ^ 2 / (2 * ε ^ 2))| ≤ Rexp := by
      rw [abs_neg, abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_right (by rw [← sq_abs u]; exact pow_le_pow_left₀ (abs_nonneg u) hu 2) (by positivity)
    have htail : Real.exp Rexp - expTaylor m Rexp ≤ min (1 / (Cε + 1)) (τ / (8 * Cscale)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl <;> assumption
    have hdiff : |gaussPoly ε m u - gauss1D ε u| ≤ Cε * (Real.exp Rexp - expTaylor m Rexp) := by
      unfold gaussPoly gauss1D
      rw [← mul_sub, abs_mul, abs_of_pos hCε_pos, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left (abs_exp_sub_expTaylor_le harg m) hCε_pos.le
    refine ⟨hdiff.trans (mul_le_mul_of_nonneg_left (htail.trans (min_le_right _ _)) hCε_pos.le), ?_⟩
    have hle1 : Cε * (Real.exp Rexp - expTaylor m Rexp) ≤ Cε := by
      refine (mul_le_mul_of_nonneg_left (htail.trans (min_le_left _ _)) hCε_pos.le).trans ?_
      exact mul_le_of_le_one_right hCε_pos.le (by rw [div_le_one (by linarith)]; linarith)
    have hG1_abs : |gauss1D ε u| ≤ Cε := by rw [abs_of_pos (gauss1D_pos hε u)]; exact hG1_le u
    linarith [abs_sub_abs_le_abs_sub (gaussPoly ε m u) (gauss1D ε u)]
  -- Helper: bound `|∫ p, (K₁ p - K₂ p) * f p|` when `|K₁ p - K₂ p| ≤ B` on `‖p‖ ≤ Rf`
  have hint_diff : ∀ {K₁ K₂ : ℝ × ℝ → ℝ} {B : ℝ}, 0 ≤ B → Continuous K₁ → Continuous K₂ →
      (∀ p : ℝ × ℝ, ‖p‖ ≤ Rf → |K₁ p - K₂ p| ≤ B) →
      |(∫ p : ℝ × ℝ, K₁ p * f p.1 p.2) - (∫ p : ℝ × ℝ, K₂ p * f p.1 p.2)| ≤ B * If := by
    intro K₁ K₂ B hB hK1c hK2c hKbd
    have h1 : Integrable (fun p : ℝ × ℝ => K₁ p * f p.1 p.2) volume :=
      (hK1c.mul hf_cont).integrable_of_hasCompactSupport hf_cs.mul_left
    have h2 : Integrable (fun p : ℝ × ℝ => K₂ p * f p.1 p.2) volume :=
      (hK2c.mul hf_cont).integrable_of_hasCompactSupport hf_cs.mul_left
    rw [← integral_sub h1 h2]
    have hrew : (fun p : ℝ × ℝ => K₁ p * f p.1 p.2 - K₂ p * f p.1 p.2) =
        fun p : ℝ × ℝ => (K₁ p - K₂ p) * f p.1 p.2 := funext fun p => by ring
    rw [hrew]
    have hIf_int : Integrable (fun p : ℝ × ℝ => B * |f p.1 p.2|) volume :=
      (hf_cont.abs.integrable_of_hasCompactSupport hf_cs.abs).const_mul B
    calc |∫ p : ℝ × ℝ, (K₁ p - K₂ p) * f p.1 p.2|
        ≤ ∫ p : ℝ × ℝ, ‖(K₁ p - K₂ p) * f p.1 p.2‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ p : ℝ × ℝ, B * |f p.1 p.2| := integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hIf_int
          (ae_of_all _ fun p => by
            dsimp only
            by_cases hp : ‖p‖ ≤ Rf
            · rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right (hKbd p hp) (abs_nonneg _)
            · push Not at hp; rw [show f p.1 p.2 = 0 from hsupp_f p hp, mul_zero, norm_zero, abs_zero, mul_zero])
      _ = B * If := integral_const_mul _ _
  -- Assemble all four bounds on `Icc t₀ t₁ ×ˢ Icc (-2) 2`!
  refine ⟨P, hP_cd, hP_even, fun t ht y hy => ?_⟩
  have hq_sub : ∀ p : ℝ × ℝ, ‖p‖ ≤ Rf → |t - p.1| ≤ Rbox ∧ |y - p.2| ≤ Rbox := fun p hp => by
    have ht_abs : |t| ≤ max |t₀| |t₁| := abs_le.mpr
      ⟨by linarith [(abs_le.mp (le_max_left |t₀| |t₁|)).1, ht.1],
       by linarith [(abs_le.mp (le_max_right |t₀| |t₁|)).2, ht.2]⟩
    have hy_abs : |y| ≤ 2 := abs_le.mpr hy
    have hp1 : |p.1| ≤ Rf := (by simpa [Real.norm_eq_abs] using norm_fst_le p : |p.1| ≤ ‖p‖).trans hp
    have hp2 : |p.2| ≤ Rf := (by simpa [Real.norm_eq_abs] using norm_snd_le p : |p.2| ≤ ‖p‖).trans hp
    exact ⟨(abs_sub t p.1).trans (by dsimp only [Rbox]; linarith),
           (abs_sub y p.2).trans (by dsimp only [Rbox]; linarith [abs_nonneg t₀, le_max_left |t₀| |t₁|])⟩
  -- Part A: `g` vs `f` (all ≤ τ / 2)
  have hM_ge : M0 ≤ M ∧ Mt ≤ M ∧ Mx ≤ M ∧ M2 ≤ M := by
    dsimp only [M]
    exact ⟨le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (by linarith),
           le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (by linarith),
           le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (by linarith),
           le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (by linarith)⟩
  have hgf0 : |g t y - f t y| ≤ τ / 2 := by
    rw [hg_uform]
    have h1 := abs_gauss2D_conv_sub_le hε hδ hM.le (by positivity) hf_cont
      (fun q => (hb0 q).trans hM_ge.1) (fun a b u hu1 hu2 => huc0 a b u (lt_of_lt_of_le hu1 (le_trans (min_le_left _ _) (min_le_left _ _)))
        (lt_of_lt_of_le hu2 (le_trans (min_le_left _ _) (min_le_left _ _)))) t y
    linarith
  have hgft : |dTime g t y - dTime f t y| ≤ τ / 2 := by
    have hdt : dTime g t y = ∫ u : ℝ × ℝ, gauss1D ε u.1 * gauss1D ε u.2 * dTime f (t - u.1) (y - u.2) :=
      (hdt_g_u t y).deriv
    rw [hdt]
    have h1 := abs_gauss2D_conv_sub_le hε hδ hM.le (by positivity) hdt_cd.continuous
      (fun q => (hbt q).trans hM_ge.2.1) (fun a b u hu1 hu2 => huct a b u (lt_of_lt_of_le hu1 (le_trans (min_le_left _ _) (min_le_right _ _)))
        (lt_of_lt_of_le hu2 (le_trans (min_le_left _ _) (min_le_right _ _)))) t y
    linarith
  have hgfx : |dSpace g t y - dSpace f t y| ≤ τ / 2 := by
    have hdx : dSpace g t y = ∫ u : ℝ × ℝ, gauss1D ε u.1 * gauss1D ε u.2 * dSpace f (t - u.1) (y - u.2) :=
      (hdx_g_u t y).deriv
    rw [hdx]
    have h1 := abs_gauss2D_conv_sub_le hε hδ hM.le (by positivity) hdx_cd.continuous
      (fun q => (hbx q).trans hM_ge.2.2.1) (fun a b u hu1 hu2 => hucx a b u (lt_of_lt_of_le hu1 (le_trans (min_le_right _ _) (min_le_left _ _)))
        (lt_of_lt_of_le hu2 (le_trans (min_le_right _ _) (min_le_left _ _)))) t y
    linarith
  have hgf2 : |dSpace2 g t y - dSpace2 f t y| ≤ τ / 2 := by
    have hd2 : dSpace2 g t y = ∫ u : ℝ × ℝ, gauss1D ε u.1 * gauss1D ε u.2 * dSpace2 f (t - u.1) (y - u.2) :=
      (hd2x_g_u t y).deriv
    rw [hd2]
    have h1 := abs_gauss2D_conv_sub_le hε hδ hM.le (by positivity) hd2x_cd.continuous
      (fun q => (hb2 q).trans hM_ge.2.2.2) (fun a b u hu1 hu2 => huc2 a b u (lt_of_lt_of_le hu1 (le_trans (min_le_right _ _) (min_le_right _ _)))
        (lt_of_lt_of_le hu2 (le_trans (min_le_right _ _) (min_le_right _ _)))) t y
    linarith
  -- Part B: `P` vs `g` (all ≤ τ / 2)
  set ηT : ℝ := Cε * (τ / (8 * Cscale))
  have hηT_nn : 0 ≤ ηT := by positivity
  have hB_scale : 4 * Cε * (1 + Rbox / ε ^ 2 + 1 / ε ^ 2 + Rbox ^ 2 / ε ^ 4) * ηT * If ≤ τ / 2 := by
    have h1 : 4 * Cε * (1 + Rbox / ε ^ 2 + 1 / ε ^ 2 + Rbox ^ 2 / ε ^ 4) * Cε * If ≤ 4 * Cscale := by
      dsimp only [Cscale]
      have h2C : Cε ≤ 2 * Cε + 1 := by linarith
      have hIf1 : If ≤ If + 1 := by linarith
      have hmid : 0 ≤ (1 + Rbox / ε ^ 2 + 1 / ε ^ 2 + Rbox ^ 2 / ε ^ 4) * Cε := by positivity
      have hA : Cε * ((1 + Rbox / ε ^ 2 + 1 / ε ^ 2 + Rbox ^ 2 / ε ^ 4) * Cε) * If ≤
          (2 * Cε + 1) * ((1 + Rbox / ε ^ 2 + 1 / ε ^ 2 + Rbox ^ 2 / ε ^ 4) * Cε) * (If + 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_right h2C hmid) hIf1 hIf_nn (by positivity)
      linarith
    have hrew : 4 * Cε * (1 + Rbox / ε ^ 2 + 1 / ε ^ 2 + Rbox ^ 2 / ε ^ 4) * ηT * If =
        (4 * Cε * (1 + Rbox / ε ^ 2 + 1 / ε ^ 2 + Rbox ^ 2 / ε ^ 4) * Cε * If) * (τ / (8 * Cscale)) := by
      dsimp only [ηT]; ring
    rw [hrew]
    calc (4 * Cε * (1 + Rbox / ε ^ 2 + 1 / ε ^ 2 + Rbox ^ 2 / ε ^ 4) * Cε * If) * (τ / (8 * Cscale))
        ≤ (4 * Cscale) * (τ / (8 * Cscale)) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = τ / 2 := by field_simp [hCscale_pos.ne']; ring
  have hPg0 : |P t y - g t y| ≤ τ / 2 := by
    have h1 := hint_diff
      (K₁ := fun p : ℝ × ℝ => gaussPoly ε (N + 2) (t - p.1) * gaussPoly ε (N + 2) (y - p.2))
      (K₂ := fun p : ℝ × ℝ => gauss1D ε (t - p.1) * gauss1D ε (y - p.2))
      (B := 4 * Cε * (1 + Rbox / ε ^ 2 + 1 / ε ^ 2 + Rbox ^ 2 / ε ^ 4) * ηT) (by positivity)
      (((hQP_cont _).comp (continuous_const.sub continuous_fst)).mul ((hQP_cont _).comp (continuous_const.sub continuous_snd)))
      (by unfold gauss1D; fun_prop) fun p hp => by
        obtain ⟨hu1, hu2⟩ := hq_sub p hp
        obtain ⟨he1, hq1⟩ := herr_Q (N + 2) (by simp) (t - p.1) hu1
        obtain ⟨he2, _⟩ := herr_Q (N + 2) (by simp) (y - p.2) hu2
        have htri : |gaussPoly ε (N + 2) (t - p.1) * gaussPoly ε (N + 2) (y - p.2) -
            gauss1D ε (t - p.1) * gauss1D ε (y - p.2)| ≤ 3 * Cε * ηT := by
          have hrew : gaussPoly ε (N + 2) (t - p.1) * gaussPoly ε (N + 2) (y - p.2) -
              gauss1D ε (t - p.1) * gauss1D ε (y - p.2) =
              gaussPoly ε (N + 2) (t - p.1) * (gaussPoly ε (N + 2) (y - p.2) - gauss1D ε (y - p.2)) +
              (gaussPoly ε (N + 2) (t - p.1) - gauss1D ε (t - p.1)) * gauss1D ε (y - p.2) := by ring
          rw [hrew]
          have ha := mul_le_mul hq1 he2 (abs_nonneg _) (by positivity)
          have hb := mul_le_mul he1 (by rw [abs_of_pos (gauss1D_pos hε _)]; exact hG1_le _ : |gauss1D ε (y - p.2)| ≤ Cε)
            (abs_nonneg _) hηT_nn
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul]; linarith
        refine htri.trans ?_
        have hge : 1 ≤ 1 + Rbox / ε ^ 2 + 1 / ε ^ 2 + Rbox ^ 2 / ε ^ 4 := by
          have : 0 ≤ Rbox / ε ^ 2 + 1 / ε ^ 2 + Rbox ^ 2 / ε ^ 4 := by positivity
          linarith
        have h34 : 3 * Cε * ηT ≤ 4 * Cε * ηT := by
          have : 0 ≤ Cε * ηT := by positivity
          linarith
        exact h34.trans (by
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hge (by positivity : 0 ≤ 4 * Cε)) hηT_nn
          linarith)
    exact h1.trans hB_scale
  have hPgt : |dTime P t y - dTime g t y| ≤ τ / 2 := by
    rw [hdt_P t y, hdt_g_p t y]
    have h1 := hint_diff
      (K₁ := fun p : ℝ × ℝ => (-(t - p.1) / ε ^ 2 * gaussPoly ε (N + 1) (t - p.1)) * gaussPoly ε (N + 2) (y - p.2))
      (K₂ := fun p : ℝ × ℝ => (-(t - p.1) / ε ^ 2 * gauss1D ε (t - p.1)) * gauss1D ε (y - p.2))
      (B := 4 * Cε * (1 + Rbox / ε ^ 2 + 1 / ε ^ 2 + Rbox ^ 2 / ε ^ 4) * ηT) (by positivity)
      (((((continuous_const.sub continuous_fst).neg.div_const (ε ^ 2)).mul
        ((hQP_cont _).comp (continuous_const.sub continuous_fst)))).mul
        ((hQP_cont _).comp (continuous_const.sub continuous_snd)))
      (by unfold gauss1D; fun_prop) fun p hp => by
        obtain ⟨hu1, hu2⟩ := hq_sub p hp
        obtain ⟨he1, hq1⟩ := herr_Q (N + 1) (by simp) (t - p.1) hu1
        obtain ⟨he2, _⟩ := herr_Q (N + 2) (by simp) (y - p.2) hu2
        have hfac : |-(t - p.1) / ε ^ 2| ≤ Rbox / ε ^ 2 := by
          rw [abs_div, abs_neg, abs_of_pos (sq_pos_of_pos hε)]
          exact div_le_div_of_nonneg_right hu1 (sq_nonneg _)
        have hrew : (-(t - p.1) / ε ^ 2 * gaussPoly ε (N + 1) (t - p.1)) * gaussPoly ε (N + 2) (y - p.2) -
            (-(t - p.1) / ε ^ 2 * gauss1D ε (t - p.1)) * gauss1D ε (y - p.2) =
            (-(t - p.1) / ε ^ 2) * (gaussPoly ε (N + 1) (t - p.1) * (gaussPoly ε (N + 2) (y - p.2) - gauss1D ε (y - p.2)) +
              (gaussPoly ε (N + 1) (t - p.1) - gauss1D ε (t - p.1)) * gauss1D ε (y - p.2)) := by ring
        rw [hrew, abs_mul]
        have htri : |gaussPoly ε (N + 1) (t - p.1) * (gaussPoly ε (N + 2) (y - p.2) - gauss1D ε (y - p.2)) +
            (gaussPoly ε (N + 1) (t - p.1) - gauss1D ε (t - p.1)) * gauss1D ε (y - p.2)| ≤ 3 * Cε * ηT := by
          have ha := mul_le_mul hq1 he2 (abs_nonneg _) (by positivity)
          have hb := mul_le_mul he1 (by rw [abs_of_pos (gauss1D_pos hε _)]; exact hG1_le _ : |gauss1D ε (y - p.2)| ≤ Cε)
            (abs_nonneg _) hηT_nn
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul]; linarith
        refine (mul_le_mul hfac htri (abs_nonneg _) (by positivity)).trans ?_
        have hge : Rbox / ε ^ 2 ≤ 1 + Rbox / ε ^ 2 + 1 / ε ^ 2 + Rbox ^ 2 / ε ^ 4 := by
          have : 0 ≤ 1 + 1 / ε ^ 2 + Rbox ^ 2 / ε ^ 4 := by positivity
          linarith
        have h34 : Rbox / ε ^ 2 * (3 * Cε * ηT) ≤ 4 * Cε * (Rbox / ε ^ 2) * ηT := by
          have : 0 ≤ Rbox / ε ^ 2 * Cε * ηT := by positivity
          linarith
        exact h34.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hge (by positivity)) hηT_nn)
    exact h1.trans hB_scale
  have hPgx : |dSpace P t y - dSpace g t y| ≤ τ / 2 := by
    rw [hdx_P t y, hdx_g_p t y]
    have h1 := hint_diff
      (K₁ := fun p : ℝ × ℝ => gaussPoly ε (N + 2) (t - p.1) * (-(y - p.2) / ε ^ 2 * gaussPoly ε (N + 1) (y - p.2)))
      (K₂ := fun p : ℝ × ℝ => gauss1D ε (t - p.1) * (-(y - p.2) / ε ^ 2 * gauss1D ε (y - p.2)))
      (B := 4 * Cε * (1 + Rbox / ε ^ 2 + 1 / ε ^ 2 + Rbox ^ 2 / ε ^ 4) * ηT) (by positivity)
      (((hQP_cont _).comp (continuous_const.sub continuous_fst)).mul
        (((continuous_const.sub continuous_snd).neg.div_const (ε ^ 2)).mul
          ((hQP_cont _).comp (continuous_const.sub continuous_snd))))
      (by unfold gauss1D; fun_prop) fun p hp => by
        obtain ⟨hu1, hu2⟩ := hq_sub p hp
        obtain ⟨he1, hq1⟩ := herr_Q (N + 2) (by simp) (t - p.1) hu1
        obtain ⟨he2, _⟩ := herr_Q (N + 1) (by simp) (y - p.2) hu2
        have hfac : |-(y - p.2) / ε ^ 2| ≤ Rbox / ε ^ 2 := by
          rw [abs_div, abs_neg, abs_of_pos (sq_pos_of_pos hε)]
          exact div_le_div_of_nonneg_right hu2 (sq_nonneg _)
        have hrew : gaussPoly ε (N + 2) (t - p.1) * (-(y - p.2) / ε ^ 2 * gaussPoly ε (N + 1) (y - p.2)) -
            gauss1D ε (t - p.1) * (-(y - p.2) / ε ^ 2 * gauss1D ε (y - p.2)) =
            (-(y - p.2) / ε ^ 2) * (gaussPoly ε (N + 2) (t - p.1) * (gaussPoly ε (N + 1) (y - p.2) - gauss1D ε (y - p.2)) +
              (gaussPoly ε (N + 2) (t - p.1) - gauss1D ε (t - p.1)) * gauss1D ε (y - p.2)) := by ring
        rw [hrew, abs_mul]
        have htri : |gaussPoly ε (N + 2) (t - p.1) * (gaussPoly ε (N + 1) (y - p.2) - gauss1D ε (y - p.2)) +
            (gaussPoly ε (N + 2) (t - p.1) - gauss1D ε (t - p.1)) * gauss1D ε (y - p.2)| ≤ 3 * Cε * ηT := by
          have ha := mul_le_mul hq1 he2 (abs_nonneg _) (by positivity)
          have hb := mul_le_mul he1 (by rw [abs_of_pos (gauss1D_pos hε _)]; exact hG1_le _ : |gauss1D ε (y - p.2)| ≤ Cε)
            (abs_nonneg _) hηT_nn
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul]; linarith
        refine (mul_le_mul hfac htri (abs_nonneg _) (by positivity)).trans ?_
        have hge : Rbox / ε ^ 2 ≤ 1 + Rbox / ε ^ 2 + 1 / ε ^ 2 + Rbox ^ 2 / ε ^ 4 := by
          have : 0 ≤ 1 + 1 / ε ^ 2 + Rbox ^ 2 / ε ^ 4 := by positivity
          linarith
        have h34 : Rbox / ε ^ 2 * (3 * Cε * ηT) ≤ 4 * Cε * (Rbox / ε ^ 2) * ηT := by
          have : 0 ≤ Rbox / ε ^ 2 * Cε * ηT := by positivity
          linarith
        exact h34.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hge (by positivity)) hηT_nn)
    exact h1.trans hB_scale
  have hPg2 : |dSpace2 P t y - dSpace2 g t y| ≤ τ / 2 := by
    rw [hd2x_P t y, hd2x_g_p t y]
    have h1 := hint_diff
      (K₁ := fun p : ℝ × ℝ => gaussPoly ε (N + 2) (t - p.1) *
        ((-(1 / ε ^ 2)) * gaussPoly ε (N + 1) (y - p.2) + ((y - p.2) ^ 2 / ε ^ 4) * gaussPoly ε N (y - p.2)))
      (K₂ := fun p : ℝ × ℝ => gauss1D ε (t - p.1) *
        ((-(1 / ε ^ 2)) * gauss1D ε (y - p.2) + ((y - p.2) ^ 2 / ε ^ 4) * gauss1D ε (y - p.2)))
      (B := 4 * Cε * (1 + Rbox / ε ^ 2 + 1 / ε ^ 2 + Rbox ^ 2 / ε ^ 4) * ηT) (by positivity)
      (((hQP_cont _).comp (continuous_const.sub continuous_fst)).mul
        ((continuous_const.mul ((hQP_cont _).comp (continuous_const.sub continuous_snd))).add
          ((((continuous_const.sub continuous_snd).pow 2).div_const (ε ^ 4)).mul
            ((hQP_cont _).comp (continuous_const.sub continuous_snd)))))
      (by unfold gauss1D; fun_prop) fun p hp => by
        obtain ⟨hu1, hu2⟩ := hq_sub p hp
        obtain ⟨he1, hq1⟩ := herr_Q (N + 2) (by simp) (t - p.1) hu1
        obtain ⟨he2a, _⟩ := herr_Q (N + 1) (by simp) (y - p.2) hu2
        obtain ⟨he2b, _⟩ := herr_Q N (by simp) (y - p.2) hu2
        have hsq_bd : (y - p.2) ^ 2 / ε ^ 4 ≤ Rbox ^ 2 / ε ^ 4 :=
          div_le_div_of_nonneg_right (by rw [← sq_abs (y - p.2)]; exact pow_le_pow_left₀ (abs_nonneg _) hu2 2) (by positivity)
        have hrew : gaussPoly ε (N + 2) (t - p.1) *
              ((-(1 / ε ^ 2)) * gaussPoly ε (N + 1) (y - p.2) + ((y - p.2) ^ 2 / ε ^ 4) * gaussPoly ε N (y - p.2)) -
            gauss1D ε (t - p.1) *
              ((-(1 / ε ^ 2)) * gauss1D ε (y - p.2) + ((y - p.2) ^ 2 / ε ^ 4) * gauss1D ε (y - p.2)) =
            (-(1 / ε ^ 2)) * (gaussPoly ε (N + 2) (t - p.1) * (gaussPoly ε (N + 1) (y - p.2) - gauss1D ε (y - p.2)) +
              (gaussPoly ε (N + 2) (t - p.1) - gauss1D ε (t - p.1)) * gauss1D ε (y - p.2)) +
            ((y - p.2) ^ 2 / ε ^ 4) * (gaussPoly ε (N + 2) (t - p.1) * (gaussPoly ε N (y - p.2) - gauss1D ε (y - p.2)) +
              (gaussPoly ε (N + 2) (t - p.1) - gauss1D ε (t - p.1)) * gauss1D ε (y - p.2)) := by ring
        rw [hrew]
        have htriA : |gaussPoly ε (N + 2) (t - p.1) * (gaussPoly ε (N + 1) (y - p.2) - gauss1D ε (y - p.2)) +
            (gaussPoly ε (N + 2) (t - p.1) - gauss1D ε (t - p.1)) * gauss1D ε (y - p.2)| ≤ 3 * Cε * ηT := by
          have ha := mul_le_mul hq1 he2a (abs_nonneg _) (by positivity)
          have hb := mul_le_mul he1 (by rw [abs_of_pos (gauss1D_pos hε _)]; exact hG1_le _ : |gauss1D ε (y - p.2)| ≤ Cε)
            (abs_nonneg _) hηT_nn
          refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]; linarith
        have htriB : |gaussPoly ε (N + 2) (t - p.1) * (gaussPoly ε N (y - p.2) - gauss1D ε (y - p.2)) +
            (gaussPoly ε (N + 2) (t - p.1) - gauss1D ε (t - p.1)) * gauss1D ε (y - p.2)| ≤ 3 * Cε * ηT := by
          have ha := mul_le_mul hq1 he2b (abs_nonneg _) (by positivity)
          have hb := mul_le_mul he1 (by rw [abs_of_pos (gauss1D_pos hε _)]; exact hG1_le _ : |gauss1D ε (y - p.2)| ≤ Cε)
            (abs_nonneg _) hηT_nn
          refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]; linarith
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / ε ^ 2),
          abs_mul, abs_of_nonneg (by positivity : 0 ≤ (y - p.2) ^ 2 / ε ^ 4)]
        have hA := mul_le_mul_of_nonneg_left htriA (by positivity : 0 ≤ 1 / ε ^ 2)
        have hB := mul_le_mul hsq_bd htriB (abs_nonneg _) (by positivity)
        have hge : 1 / ε ^ 2 + Rbox ^ 2 / ε ^ 4 ≤ 1 + Rbox / ε ^ 2 + 1 / ε ^ 2 + Rbox ^ 2 / ε ^ 4 := by
          have : 0 ≤ 1 + Rbox / ε ^ 2 := by positivity
          linarith
        have h34 : (1 / ε ^ 2 + Rbox ^ 2 / ε ^ 4) * (3 * Cε * ηT) ≤ 4 * Cε * (1 / ε ^ 2 + Rbox ^ 2 / ε ^ 4) * ηT := by
          have : 0 ≤ (1 / ε ^ 2 + Rbox ^ 2 / ε ^ 4) * Cε * ηT := by positivity
          linarith
        have htot := h34.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hge (by positivity)) hηT_nn)
        linarith
    exact h1.trans hB_scale
  exact ⟨(abs_sub_le (P t y) (g t y) (f t y)).trans (by linarith),
    (abs_sub_le (dTime P t y) (dTime g t y) (dTime f t y)).trans (by linarith),
    (abs_sub_le (dSpace P t y) (dSpace g t y) (dSpace f t y)).trans (by linarith),
    (abs_sub_le (dSpace2 P t y) (dSpace2 g t y) (dSpace2 f t y)).trans (by linarith)⟩


/-- Perturbation bound for `coldSupNorm` under uniform `C^0` error `|g₁ - g₂| ≤ τ`. -/
private lemma coldSupNorm_pert {a k ζ τ : ℝ} (ha : 0 ≤ a) (hk : 0 < k) (hζ : 0 ≤ ζ)
    {g₁ g₂ : ℝ → ℝ} (hg₂ : ContinuousOn g₂ (Icc 0 ζ))
    (hdiff : ∀ x ∈ Icc 0 ζ, |g₁ x - g₂ x| ≤ τ) :
    coldSupNorm a k ζ g₁ ≤ coldSupNorm a k ζ g₂ + τ := by
  unfold coldSupNorm
  have hne : ((fun x => Real.exp (-(a * x ^ 2 / (2 * k))) * |g₁ x|) '' Icc 0 ζ).Nonempty :=
    ⟨_, ⟨0, ⟨le_rfl, hζ⟩, rfl⟩⟩
  have hbdd : BddAbove ((fun x => Real.exp (-(a * x ^ 2 / (2 * k))) * |g₂ x|) '' Icc 0 ζ) :=
    (isCompact_Icc.image_of_continuousOn
      ((Real.continuous_exp.comp (by fun_prop)).continuousOn.mul hg₂.abs)).bddAbove
  refine csSup_le hne ?_
  rintro _ ⟨x, hx, rfl⟩
  have hexp1 : Real.exp (-(a * x ^ 2 / (2 * k))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have h1 : Real.exp (-(a * x ^ 2 / (2 * k))) * |g₁ x| ≤
      Real.exp (-(a * x ^ 2 / (2 * k))) * |g₂ x| + τ := by
    have htri : |g₁ x| ≤ |g₂ x| + τ := by
      linarith [abs_sub_abs_le_abs_sub (g₁ x) (g₂ x), hdiff x hx]
    have hmul := mul_le_mul_of_nonneg_left htri (Real.exp_pos (-(a * x ^ 2 / (2 * k)))).le
    have hτ0 : 0 ≤ τ := (abs_nonneg _).trans (hdiff x hx)
    have hτ : Real.exp (-(a * x ^ 2 / (2 * k))) * τ ≤ τ := mul_le_of_le_one_left hτ0 hexp1
    linarith
  have h2 : Real.exp (-(a * x ^ 2 / (2 * k))) * |g₂ x| ≤
      sSup ((fun x => Real.exp (-(a * x ^ 2 / (2 * k))) * |g₂ x|) '' Icc 0 ζ) :=
    le_csSup hbdd ⟨x, hx, rfl⟩
  linarith

set_option maxHeartbeats 1200000 in
/-- Lifts the `coldSupNorm` conclusion of `coldgradv5_theorem_statement'` from real-analytic
(`ContDiffOn ℝ ⊤`) fields to smooth (`ContDiff ℝ (⊤ : ℕ∞)`) compactly supported even fields via
`approx_even_analytic`. -/
private lemma coldgradv5_lift_smooth_to_analytic
    {d k γ M a₀ c : ℝ} {N : PosPoly}
    (hGrad_inst : ∀ (s₀ s₁ : ℝ) (a ζ A ε H : ℝ → ℝ) (z G : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)),
      s₀ < s₁ → IsOpen U → {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ p.2 ∈ Icc 0 (ζ p.1)} ⊆ U →
      ContDiffOn ℝ ⊤ (Function.uncurry z) U →
      ContDiffOn ℝ 1 a (Icc s₀ s₁) → ContDiffOn ℝ 1 ζ (Icc s₀ s₁) → ContDiffOn ℝ 1 H (Icc s₀ s₁) →
      ContinuousOn A (Icc s₀ s₁) → ContinuousOn ε (Icc s₀ s₁) →
      (∀ s ∈ Icc s₀ s₁, a₀ ≤ a s ∧ 1 / 2 ≤ ζ s ∧ ζ s ≤ 2 ∧ 0 < H s ∧
        |A s - a s| + |ε s| + |derivWithin a (Icc s₀ s₁) s| +
          |derivWithin ζ (Icc s₀ s₁) s| ≤ (a s) ^ M * Real.exp (-(γ * a s))) →
      (∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc 0 (ζ s),
        deriv (fun t => z t x) s =
          d * deriv (deriv (z s)) x - A s * x * deriv (z s) x + ε s * z s x + G s x) →
      (∀ s ∈ Icc s₀ s₁, deriv (z s) 0 = 0 ∧ |deriv (z s) (ζ s)| ≤ H s) →
      ∀ Finf : ℝ → ℝ,
        ContDiffOn ℝ 1 Finf (Icc s₀ s₁) →
        (∀ s ∈ Icc s₀ s₁, 0 < Finf s ∧
          |derivWithin H (Icc s₀ s₁) s / H s| + |derivWithin Finf (Icc s₀ s₁) s / Finf s| ≤
            (a s) ^ M * Real.exp (-(γ * a s)) ∧
          (∀ x ∈ Icc 0 (ζ s), Real.exp (-(a s * x ^ 2 / (2 * k))) * |G s x| ≤ Finf s)) →
        ∀ s ∈ Icc s₀ s₁,
          coldSupNorm (a s) k (ζ s) (deriv (z s)) ≤
            N.eval (a s) * (Finf s + H s * Real.exp (-(a s * (ζ s) ^ 2 / (2 * k)))) +
            N.eval (a s₀) * Real.exp (-(c * ∫ σ in s₀..s, a σ)) *
              coldSupNorm (a s₀) k (ζ s₀) (deriv (z s₀)))
    (hk : 0 < k) (ha₀ : 1 ≤ a₀)
    (s₀ s₁ : ℝ) (a ζ A ε H : ℝ → ℝ) (z G : ℝ → ℝ → ℝ)
    (hs₀s₁ : s₀ < s₁)
    (hz_cd : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry z))
    (hz_cs : HasCompactSupport (Function.uncurry z))
    (hz_even : ∀ t y, z t (-y) = z t y)
    (ha_C1 : ContDiffOn ℝ 1 a (Icc s₀ s₁))
    (hζ_C1 : ContDiffOn ℝ 1 ζ (Icc s₀ s₁))
    (hH_C1 : ContDiffOn ℝ 1 H (Icc s₀ s₁))
    (hA_cont : ContinuousOn A (Icc s₀ s₁))
    (hε_cont : ContinuousOn ε (Icc s₀ s₁))
    (hcoeff : ∀ s ∈ Icc s₀ s₁, a₀ ≤ a s ∧ 1 / 2 ≤ ζ s ∧ ζ s ≤ 2 ∧ 0 < H s ∧
      |A s - a s| + |ε s| + |derivWithin a (Icc s₀ s₁) s| +
        |derivWithin ζ (Icc s₀ s₁) s| ≤ (a s) ^ M * Real.exp (-(γ * a s)))
    (hpde : ∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc 0 (ζ s),
      deriv (fun t => z t x) s =
        d * deriv (deriv (z s)) x - A s * x * deriv (z s) x + ε s * z s x + G s x)
    (hbdry : ∀ s ∈ Icc s₀ s₁, deriv (z s) 0 = 0 ∧ |deriv (z s) (ζ s)| ≤ H s)
    (Finf : ℝ → ℝ) (hF_C1 : ContDiffOn ℝ 1 Finf (Icc s₀ s₁))
    (hFinf : ∀ s ∈ Icc s₀ s₁, 0 < Finf s ∧
      |derivWithin H (Icc s₀ s₁) s / H s| + |derivWithin Finf (Icc s₀ s₁) s / Finf s| ≤
        (a s) ^ M * Real.exp (-(γ * a s)) ∧
      (∀ x ∈ Icc 0 (ζ s), Real.exp (-(a s * x ^ 2 / (2 * k))) * |G s x| ≤ Finf s)) :
    ∀ s ∈ Icc s₀ s₁,
      coldSupNorm (a s) k (ζ s) (deriv (z s)) ≤
        N.eval (a s) * (Finf s + H s * Real.exp (-(a s * (ζ s) ^ 2 / (2 * k)))) +
        N.eval (a s₀) * Real.exp (-(c * ∫ σ in s₀..s, a σ)) *
          coldSupNorm (a s₀) k (ζ s₀) (deriv (z s₀)) := by
  intro s hs
  -- Continuity of `deriv g` for `ContDiff ℝ 2 g`
  have hcont_deriv : ∀ {g : ℝ → ℝ}, ContDiff ℝ 2 g → Continuous (deriv g) := fun {g} hg => by
    have heq : deriv g = fun x => fderiv ℝ g x 1 := funext fun x =>
      ((hg.differentiable (by simp)).differentiableAt (x := x)).hasFDerivAt.hasDerivAt.deriv
    rw [heq]
    exact (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨MA0, hMA0⟩ := isCompact_Icc.exists_bound_of_continuousOn hA_cont
  obtain ⟨Mε0, hMε0⟩ := isCompact_Icc.exists_bound_of_continuousOn hε_cont
  set MA : ℝ := max MA0 0
  set Mε : ℝ := max Mε0 0
  have hMA : ∀ t ∈ Icc s₀ s₁, |A t| ≤ MA := fun t ht =>
    (by simpa [Real.norm_eq_abs] using hMA0 t ht : |A t| ≤ MA0).trans (le_max_left _ _)
  have hMε : ∀ t ∈ Icc s₀ s₁, |ε t| ≤ Mε := fun t ht =>
    (by simpa [Real.norm_eq_abs] using hMε0 t ht : |ε t| ≤ Mε0).trans (le_max_left _ _)
  set κ : ℝ := 1 + |d| + 2 * MA + Mε
  have hκ_pos : 0 < κ := by
    have : 0 ≤ MA := le_max_right _ _
    have : 0 ≤ Mε := le_max_right _ _
    positivity
  have hNas_nn : 0 ≤ N.eval (a s) := N.eval_nonneg (by linarith [(hcoeff s hs).1, ha₀])
  have hNas0_nn : 0 ≤ N.eval (a s₀) := N.eval_nonneg (by linarith [(hcoeff s₀ ⟨le_rfl, hs₀s₁.le⟩).1, ha₀])
  have hexp_c_nn : 0 ≤ Real.exp (-(c * ∫ σ in s₀..s, a σ)) := (Real.exp_pos _).le
  have hexp_s_le1 : Real.exp (-(a s * (ζ s) ^ 2 / (2 * k))) ≤ 1 := by
    have ha_s : 0 ≤ a s := by linarith [(hcoeff s hs).1, ha₀]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  refine le_of_forall_pos_le_add fun ρ hρ => ?_
  set Cscale : ℝ := 1 + N.eval (a s) * (κ + 1) + N.eval (a s₀) * Real.exp (-(c * ∫ σ in s₀..s, a σ))
  have hCscale_pos : 0 < Cscale := by positivity
  set τ : ℝ := ρ / Cscale
  have hτ_pos : 0 < τ := by positivity
  obtain ⟨P, hP_cd, hP_even, hP_approx⟩ := approx_even_analytic (t₀ := s₀) (t₁ := s₁) hτ_pos hz_cd hz_cs hz_even
  have hP_cd2 : ContDiff ℝ 2 (Function.uncurry P) := hP_cd.of_le le_top
  have hz_cd2 : ContDiff ℝ 2 (Function.uncurry z) := hz_cd.of_le (by simp)
  let GP : ℝ → ℝ → ℝ := fun t x =>
    deriv (fun r => P r x) t - d * deriv (deriv (P t)) x + A t * x * deriv (P t) x - ε t * P t x
  let Hτ : ℝ → ℝ := fun t => H t + τ
  let Fτ : ℝ → ℝ := fun t => Finf t + κ * τ
  have hHτ_dw : ∀ t ∈ Icc s₀ s₁, derivWithin Hτ (Icc s₀ s₁) t = derivWithin H (Icc s₀ s₁) t := fun t ht =>
    ((hH_C1.differentiableOn one_ne_zero t ht).hasDerivWithinAt.add_const τ).derivWithin
      (uniqueDiffOn_Icc hs₀s₁ t ht)
  have hFτ_dw : ∀ t ∈ Icc s₀ s₁, derivWithin Fτ (Icc s₀ s₁) t = derivWithin Finf (Icc s₀ s₁) t := fun t ht =>
    ((hF_C1.differentiableOn one_ne_zero t ht).hasDerivWithinAt.add_const (κ * τ)).derivWithin
      (uniqueDiffOn_Icc hs₀s₁ t ht)
  have hGrad_P := hGrad_inst s₀ s₁ a ζ A ε Hτ P GP univ hs₀s₁ isOpen_univ (subset_univ _)
    hP_cd.contDiffOn ha_C1 hζ_C1 (hH_C1.add contDiffOn_const) hA_cont hε_cont
    (fun t ht => by
      have hc := hcoeff t ht
      exact ⟨hc.1, hc.2.1, hc.2.2.1, by linarith [hc.2.2.2.1], hc.2.2.2.2⟩)
    (fun t _ x _ => by dsimp only [GP]; ring)
    (fun t ht => by
      constructor
      · have hPt_cd : ContDiff ℝ 2 (P t) := hP_cd2.comp (contDiff_const.prodMk contDiff_id)
        have hd0 := ((hPt_cd.differentiable (by simp)).differentiableAt (x := (0 : ℝ))).hasDerivAt
        have hcomp := (hd0.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))).congr_of_eventuallyEq
          (Filter.eventually_of_mem univ_mem fun r _ => (hP_even t r).symm)
        have hu := hcomp.unique hd0
        rw [hd0.deriv]; linarith
      · have hc := hcoeff t ht
        have hζ_mem : ζ t ∈ Icc (-2 : ℝ) 2 := ⟨by linarith [hc.2.1], hc.2.2.1⟩
        have hdx := (hP_approx t ht (ζ t) hζ_mem).2.2.1
        dsimp only [dSpace] at hdx
        have hbd := (hbdry t ht).2
        dsimp only [Hτ]
        linarith [abs_sub_abs_le_abs_sub (deriv (P t) (ζ t)) (deriv (z t) (ζ t))])
    Fτ (hF_C1.add contDiffOn_const)
    (fun t ht => by
      have hc := hcoeff t ht
      have hF := hFinf t ht
      have hκτ_pos : 0 < κ * τ := by positivity
      refine ⟨by linarith [hF.1], ?_, ?_⟩
      · rw [hHτ_dw t ht, hFτ_dw t ht]
        have h1 : |derivWithin H (Icc s₀ s₁) t / Hτ t| ≤ |derivWithin H (Icc s₀ s₁) t / H t| := by
          rw [abs_div, abs_div, abs_of_pos (by linarith [hc.2.2.2.1, hτ_pos] : 0 < Hτ t), abs_of_pos hc.2.2.2.1]
          exact div_le_div_of_nonneg_left (abs_nonneg _) hc.2.2.2.1 (by dsimp only [Hτ]; linarith [hτ_pos])
        have h2 : |derivWithin Finf (Icc s₀ s₁) t / Fτ t| ≤ |derivWithin Finf (Icc s₀ s₁) t / Finf t| := by
          have hκτ : 0 < κ * τ := by positivity
          rw [abs_div, abs_div, abs_of_pos (by linarith [hF.1, hκτ] : 0 < Fτ t), abs_of_pos hF.1]
          exact div_le_div_of_nonneg_left (abs_nonneg _) hF.1 (by dsimp only [Fτ]; linarith [hκτ])
        linarith [hF.2.1]
      · intro x hx
        have hx2 : x ∈ Icc (-2 : ℝ) 2 := ⟨by linarith [hx.1], hx.2.trans hc.2.2.1⟩
        obtain ⟨hp0, hpt, hpx, hp2⟩ := hP_approx t ht x hx2
        have hGP_sub : GP t x - G t x = (dTime P t x - dTime z t x) - d * (dSpace2 P t x - dSpace2 z t x) +
            A t * x * (dSpace P t x - dSpace z t x) - ε t * (P t x - z t x) := by
          have hG := hpde t ht x hx
          dsimp only [GP, dTime, dSpace, dSpace2]
          linarith
        have hGP_diff : |GP t x - G t x| ≤ κ * τ := by
          rw [hGP_sub]
          have h1 := abs_sub ((dTime P t x - dTime z t x) - d * (dSpace2 P t x - dSpace2 z t x) +
            A t * x * (dSpace P t x - dSpace z t x)) (ε t * (P t x - z t x))
          have h2 := abs_add_le ((dTime P t x - dTime z t x) - d * (dSpace2 P t x - dSpace2 z t x))
            (A t * x * (dSpace P t x - dSpace z t x))
          have h3 := abs_sub (dTime P t x - dTime z t x) (d * (dSpace2 P t x - dSpace2 z t x))
          have hd_bd : |d * (dSpace2 P t x - dSpace2 z t x)| ≤ |d| * τ := by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left hp2 (abs_nonneg _)
          have hA_bd : |A t * x * (dSpace P t x - dSpace z t x)| ≤ 2 * MA * τ := by
            rw [abs_mul, abs_mul, abs_of_nonneg hx.1]
            have hx_le2 : x ≤ 2 := hx.2.trans hc.2.2.1
            have hMA_nn : 0 ≤ MA := le_max_right _ _
            have hAx : |A t| * x ≤ MA * 2 := mul_le_mul (hMA t ht) hx_le2 hx.1 hMA_nn
            have := mul_le_mul hAx hpx (abs_nonneg _) (by positivity)
            linarith
          have hε_bd : |ε t * (P t x - z t x)| ≤ Mε * τ := by
            rw [abs_mul]
            exact mul_le_mul (hMε t ht) hp0 (abs_nonneg _) (le_max_right _ _)
          dsimp only [κ]; linarith
        have hexp_le1 : Real.exp (-(a t * x ^ 2 / (2 * k))) ≤ 1 := by
          have ha_t : 0 ≤ a t := by linarith [hc.1, ha₀]
          exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
        have htri : |GP t x| ≤ |G t x| + κ * τ := by
          linarith [abs_sub_abs_le_abs_sub (GP t x) (G t x)]
        have hmul := mul_le_mul_of_nonneg_left htri (Real.exp_pos (-(a t * x ^ 2 / (2 * k)))).le
        have hκτ : Real.exp (-(a t * x ^ 2 / (2 * k))) * (κ * τ) ≤ κ * τ :=
          mul_le_of_le_one_left (by positivity) hexp_le1
        have hG := hF.2.2 x hx
        dsimp only [Fτ]; linarith) s hs
  -- Pass from `P` back to `z` on `[0, ζ s]` and `[0, ζ s₀]`
  have hP_cont_s : ContinuousOn (deriv (P s)) (Icc 0 (ζ s)) :=
    (hcont_deriv (hP_cd2.comp (contDiff_const.prodMk contDiff_id))).continuousOn
  have hz_cont_s0 : ContinuousOn (deriv (z s₀)) (Icc 0 (ζ s₀)) :=
    (hcont_deriv (hz_cd2.comp (contDiff_const.prodMk contDiff_id))).continuousOn
  have hcs_s : coldSupNorm (a s) k (ζ s) (deriv (z s)) ≤ coldSupNorm (a s) k (ζ s) (deriv (P s)) + τ :=
    coldSupNorm_pert (by linarith [(hcoeff s hs).1, ha₀]) hk (by linarith [(hcoeff s hs).2.1]) hP_cont_s
      fun x hx => by
        rw [abs_sub_comm]
        exact (hP_approx s hs x ⟨by linarith [hx.1], hx.2.trans (hcoeff s hs).2.2.1⟩).2.2.1
  have hcs_s0 : coldSupNorm (a s₀) k (ζ s₀) (deriv (P s₀)) ≤ coldSupNorm (a s₀) k (ζ s₀) (deriv (z s₀)) + τ :=
    coldSupNorm_pert (by linarith [(hcoeff s₀ ⟨le_rfl, hs₀s₁.le⟩).1, ha₀]) hk
      (by linarith [(hcoeff s₀ ⟨le_rfl, hs₀s₁.le⟩).2.1]) hz_cont_s0
      fun x hx => (hP_approx s₀ ⟨le_rfl, hs₀s₁.le⟩ x ⟨by linarith [hx.1], hx.2.trans (hcoeff s₀ ⟨le_rfl, hs₀s₁.le⟩).2.2.1⟩).2.2.1
  dsimp only [Fτ, Hτ] at hGrad_P
  have hτ_exp : N.eval (a s) * (τ * Real.exp (-(a s * (ζ s) ^ 2 / (2 * k)))) ≤ N.eval (a s) * τ :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hτ_pos.le hexp_s_le1) hNas_nn
  have herr_s0 : N.eval (a s₀) * Real.exp (-(c * ∫ σ in s₀..s, a σ)) *
        coldSupNorm (a s₀) k (ζ s₀) (deriv (P s₀)) ≤
      N.eval (a s₀) * Real.exp (-(c * ∫ σ in s₀..s, a σ)) *
        (coldSupNorm (a s₀) k (ζ s₀) (deriv (z s₀)) + τ) :=
    mul_le_mul_of_nonneg_left hcs_s0 (by positivity)
  have hCτ : Cscale * τ = ρ := by
    dsimp only [τ]; field_simp [hCscale_pos.ne']
  have hexp_eq : τ + N.eval (a s) * (κ * τ) + N.eval (a s) * τ +
      N.eval (a s₀) * Real.exp (-(c * ∫ σ in s₀..s, a σ)) * τ = Cscale * τ := by
    dsimp only [Cscale]; ring
  linarith

/-- Proximity of `deriv (zη t) y` to `dSpace z t y` from uniform continuity of `dSpace z`. -/
private lemma dSpace_mollify_close {s₀ s₁ t₀ t₁ δ η σ : ℝ} {z zη : ℝ → ℝ → ℝ}
    (_hδ_pos : 0 < δ) (hη : 0 < η) (hη_δ : η < δ / 4) (hη_32 : η < 1 / 32) (hσ_pos : 0 < σ)
    (hQ_subC : Icc (t₀ - δ) (t₁ + δ) ×ˢ Icc (-(31 / 16 : ℝ)) (31 / 16) ⊆ Icc s₀ s₁ ×ˢ Icc (-2) 2)
    (hdz_cont : ContinuousOn (Function.uncurry (dSpace z)) (Icc s₀ s₁ ×ˢ Icc (-2) 2))
    {t y : ℝ} (ht : t ∈ Icc t₀ t₁) (hy : y ∈ Icc (0 : ℝ) (3 / 2))
    (hdx : HasDerivAt (zη t) (∫ p : ℝ × ℝ, evenMollifyKernel η hη p * dSpace z (t - p.1) (y - p.2)) y)
    (hdz_unif : ∀ p ∈ ball (0 : ℝ × ℝ) η, |dSpace z (t - p.1) (y - p.2) - dSpace z t y| ≤ σ / 4) :
    |deriv (zη t) y - dSpace z t y| ≤ σ / 4 := by
  rw [hdx.deriv]
  have hsub_cont : ContinuousOn (fun p : ℝ × ℝ => dSpace z (t - p.1) (y - p.2)) (closedBall (0 : ℝ × ℝ) η) :=
    continuousOn_uncurry_comp (hdz_cont.mono hQ_subC)
      ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd)).continuousOn
      fun p hp => by
        rw [mem_closedBall_zero_iff] at hp
        have hp1 : |p.1| ≤ η := (by simpa [Real.norm_eq_abs] using norm_fst_le p : |p.1| ≤ ‖p‖).trans hp
        have hp2 : |p.2| ≤ η := (by simpa [Real.norm_eq_abs] using norm_snd_le p : |p.2| ≤ ‖p‖).trans hp
        exact ⟨⟨show t₀ - δ ≤ t - p.1 by linarith [ht.1, (abs_le.mp hp1).2, hη_δ, hη],
                show t - p.1 ≤ t₁ + δ by linarith [ht.2, (abs_le.mp hp1).1, hη_δ, hη]⟩,
               ⟨show -(31 / 16 : ℝ) ≤ y - p.2 by linarith [hy.1, (abs_le.mp hp2).2, hη_32],
                show y - p.2 ≤ 31 / 16 by linarith [hy.2, (abs_le.mp hp2).1, hη_32]⟩⟩
  exact abs_mollify_sub_le hη (by positivity) hsub_cont hdz_unif

set_option maxHeartbeats 800000 in
/-- Integral identity for the PDE forcing residual of the mollified field `zη`. -/
private lemma mollify_pde_residual_int {d s₀ s₁ t₀ t₁ δ η : ℝ} {A ε : ℝ → ℝ} {z G zη : ℝ → ℝ → ℝ}
    (_hδ_pos : 0 < δ) (hη : 0 < η) (hη_δ : η < δ / 4) (hη_32 : η < 1 / 32)
    (hQ_sub : Icc (t₀ - δ) (t₁ + δ) ×ˢ Icc (-(31 / 16 : ℝ)) (31 / 16) ⊆ Ioo s₀ s₁ ×ˢ Ioo (-2) 2)
    (hQ_subC : Icc (t₀ - δ) (t₁ + δ) ×ˢ Icc (-(31 / 16 : ℝ)) (31 / 16) ⊆ Icc s₀ s₁ ×ˢ Icc (-2) 2)
    (hz_cont : ContinuousOn (Function.uncurry z) (Icc s₀ s₁ ×ˢ Icc (-2) 2))
    (hdz_cont : ContinuousOn (Function.uncurry (dSpace z)) (Icc s₀ s₁ ×ˢ Icc (-2) 2))
    (hd2z_cont : ContinuousOn (Function.uncurry (dSpace2 z)) (Ioo s₀ s₁ ×ˢ Ioo (-2) 2))
    (hdtz_cont : ContinuousOn (Function.uncurry (dTime z)) (Ioo s₀ s₁ ×ˢ Ioo (-2) 2))
    (hpde : ∀ t ∈ Ioo s₀ s₁, ∀ x ∈ Ioo (-2) 2,
      dTime z t x = d * dSpace2 z t x - A t * x * dSpace z t x + ε t * z t x + G t x)
    {t y : ℝ} (ht : t ∈ Icc t₀ t₁) (hy : y ∈ Icc (0 : ℝ) (3 / 2))
    (hdt : HasDerivAt (fun r => zη r y) (∫ p : ℝ × ℝ, evenMollifyKernel η hη p * dTime z (t - p.1) (y - p.2)) t)
    (hdx : HasDerivAt (zη t) (∫ p : ℝ × ℝ, evenMollifyKernel η hη p * dSpace z (t - p.1) (y - p.2)) y)
    (hd2x : HasDerivAt (deriv (zη t)) (∫ p : ℝ × ℝ, evenMollifyKernel η hη p * dSpace2 z (t - p.1) (y - p.2)) y)
    (hz_eq : zη t y = ∫ p : ℝ × ℝ, evenMollifyKernel η hη p * z (t - p.1) (y - p.2)) :
    deriv (fun r => zη r y) t - d * deriv (deriv (zη t)) y + A t * y * deriv (zη t) y - ε t * zη t y =
      ∫ p : ℝ × ℝ, evenMollifyKernel η hη p *
        (G (t - p.1) (y - p.2) + (A t * y - A (t - p.1) * (y - p.2)) * dSpace z (t - p.1) (y - p.2) -
          (ε t - ε (t - p.1)) * z (t - p.1) (y - p.2)) := by
  classical
  obtain ⟨hK_cd, _, hK_nn, _, hK_zero, _, hK_int⟩ := evenMollifyKernel_props hη
  set Q : Set (ℝ × ℝ) := Icc (t₀ - δ) (t₁ + δ) ×ˢ Icc (-(31 / 16 : ℝ)) (31 / 16)
  rw [hdt.deriv, hd2x.deriv, hdx.deriv, hz_eq]
  have hI : ∀ g : ℝ × ℝ → ℝ, ContinuousOn g Q →
      Integrable (fun p : ℝ × ℝ => evenMollifyKernel η hη p * g (t - p.1, y - p.2)) volume := fun g hg => by
    have hmp : MapsTo (fun p : ℝ × ℝ => (t - p.1, y - p.2)) (closedBall 0 η) Q := fun p hp => by
      rw [mem_closedBall_zero_iff] at hp
      have hp1 : |p.1| ≤ η := (by simpa [Real.norm_eq_abs] using norm_fst_le p : |p.1| ≤ ‖p‖).trans hp
      have hp2 : |p.2| ≤ η := (by simpa [Real.norm_eq_abs] using norm_snd_le p : |p.2| ≤ ‖p‖).trans hp
      exact ⟨⟨by linarith [ht.1, (abs_le.mp hp1).2, hη_δ], by linarith [ht.2, (abs_le.mp hp1).1, hη_δ]⟩,
             ⟨by linarith [hy.1, (abs_le.mp hp2).2, hη_32], by linarith [hy.2, (abs_le.mp hp2).1, hη_32]⟩⟩
    have hcg : ContinuousOn (fun p : ℝ × ℝ => g (t - p.1, y - p.2)) (closedBall 0 η) :=
      hg.comp ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd)).continuousOn hmp
    obtain ⟨Mg, hMg⟩ := (isCompact_closedBall (0 : ℝ × ℝ) η).exists_bound_of_continuousOn hcg
    have hmeas : AEStronglyMeasurable (fun p => evenMollifyKernel η hη p * g (t - p.1, y - p.2)) volume := by
      have heq : (fun p => evenMollifyKernel η hη p * g (t - p.1, y - p.2)) =
          (closedBall (0 : ℝ × ℝ) η).piecewise (fun p => evenMollifyKernel η hη p * g (t - p.1, y - p.2)) (fun _ => 0) := by
        funext p; by_cases hp : p ∈ closedBall (0 : ℝ × ℝ) η
        · simp [Set.piecewise, hp]
        · simp only [Set.piecewise, hp, ↓reduceIte]
          rw [mem_closedBall_zero_iff, not_le] at hp
          have hmax : η < max |p.1| |p.2| := by simpa [Prod.norm_def, Real.norm_eq_abs] using hp
          rcases lt_max_iff.mp hmax with h | h
          · rw [hK_zero p (Or.inl h.le), zero_mul]
          · rw [hK_zero p (Or.inr h.le), zero_mul]
      rw [heq]
      exact ((hK_cd.continuous.continuousOn.mul hcg).measurable_piecewise
        continuousOn_const measurableSet_closedBall).aestronglyMeasurable
    refine Integrable.mono' (hK_int.const_mul (max Mg 0)) hmeas (ae_of_all _ fun p => ?_)
    by_cases hp : p ∈ closedBall (0 : ℝ × ℝ) η
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn p), mul_comm]
      exact mul_le_mul_of_nonneg_right
        ((by simpa [Real.norm_eq_abs] using hMg p hp : |g (t - p.1, y - p.2)| ≤ Mg).trans (le_max_left _ _))
        (hK_nn p)
    · rw [mem_closedBall_zero_iff, not_le] at hp
      have hmax : η < max |p.1| |p.2| := by simpa [Prod.norm_def, Real.norm_eq_abs] using hp
      rcases lt_max_iff.mp hmax with h | h
      · rw [hK_zero p (Or.inl h.le), zero_mul, norm_zero, mul_zero]
      · rw [hK_zero p (Or.inr h.le), zero_mul, norm_zero, mul_zero]
  have hI_dt : Integrable (fun p : ℝ × ℝ => evenMollifyKernel η hη p * dTime z (t - p.1) (y - p.2)) volume :=
    hI (Function.uncurry (dTime z)) (hdtz_cont.mono hQ_sub)
  have hI_d2 : Integrable (fun p : ℝ × ℝ => evenMollifyKernel η hη p * dSpace2 z (t - p.1) (y - p.2)) volume :=
    hI (Function.uncurry (dSpace2 z)) (hd2z_cont.mono hQ_sub)
  have hI_dx : Integrable (fun p : ℝ × ℝ => evenMollifyKernel η hη p * dSpace z (t - p.1) (y - p.2)) volume :=
    hI (Function.uncurry (dSpace z)) (hdz_cont.mono hQ_subC)
  have hI_z : Integrable (fun p : ℝ × ℝ => evenMollifyKernel η hη p * z (t - p.1) (y - p.2)) volume :=
    hI (Function.uncurry z) (hz_cont.mono hQ_subC)
  have hI_1 : Integrable (fun p : ℝ × ℝ => evenMollifyKernel η hη p * dTime z (t - p.1) (y - p.2) -
      d * (evenMollifyKernel η hη p * dSpace2 z (t - p.1) (y - p.2))) volume := hI_dt.sub (hI_d2.const_mul d)
  have hI_2 : Integrable (fun p : ℝ × ℝ => (evenMollifyKernel η hη p * dTime z (t - p.1) (y - p.2) -
      d * (evenMollifyKernel η hη p * dSpace2 z (t - p.1) (y - p.2))) +
      A t * y * (evenMollifyKernel η hη p * dSpace z (t - p.1) (y - p.2))) volume := hI_1.add (hI_dx.const_mul (A t * y))
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub hI_dt (hI_d2.const_mul d),
    ← integral_add hI_1 (hI_dx.const_mul (A t * y)),
    ← integral_sub hI_2 (hI_z.const_mul (ε t))]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  by_cases hp : p ∈ ball (0 : ℝ × ℝ) η
  · have hp_norm : ‖p‖ < η := by simpa [mem_ball_zero_iff] using hp
    have hp1 : |p.1| < η := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_fst_le p) hp_norm
    have hp2 : |p.2| < η := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_snd_le p) hp_norm
    have hmem : (t - p.1, y - p.2) ∈ Ioo s₀ s₁ ×ˢ Ioo (-2) 2 :=
      hQ_sub ⟨⟨by linarith [ht.1, (abs_lt.mp hp1).2, hη_δ, hη],
        by linarith [ht.2, (abs_lt.mp hp1).1, hη_δ, hη]⟩,
        ⟨by linarith [hy.1, (abs_lt.mp hp2).2, hη_32], by linarith [hy.2, (abs_lt.mp hp2).1, hη_32]⟩⟩
    have hpde_p := hpde (t - p.1) hmem.1 (y - p.2) hmem.2
    dsimp only; rw [hpde_p]; ring
  · rw [mem_ball_zero_iff, not_lt] at hp
    have hmax : η ≤ max |p.1| |p.2| := by simpa [Prod.norm_def, Real.norm_eq_abs] using hp
    rcases le_max_iff.mp hmax with h | h
    · simp [hK_zero p (Or.inl h)]
    · simp [hK_zero p (Or.inr h)]

set_option maxHeartbeats 3600000 in
/-- Interior even-mollification step: lifts `coldgradv5_theorem_statement'` (`coldSupNorm`)
to a `C^{1,2}` even field on a strict subinterval `[t₀, t₁] ⊂ (s₀, s₁)` with `5/8 ≤ ζ ≤ 3/2`. -/
private lemma coldgradv5_sup_interior_even
    {d k γ M a₀ c : ℝ} {N : PosPoly}
    (hGrad_inst : ∀ (s₀ s₁ : ℝ) (a ζ A ε H : ℝ → ℝ) (z G : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)),
      s₀ < s₁ → IsOpen U → {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ p.2 ∈ Icc 0 (ζ p.1)} ⊆ U →
      ContDiffOn ℝ ⊤ (Function.uncurry z) U →
      ContDiffOn ℝ 1 a (Icc s₀ s₁) → ContDiffOn ℝ 1 ζ (Icc s₀ s₁) → ContDiffOn ℝ 1 H (Icc s₀ s₁) →
      ContinuousOn A (Icc s₀ s₁) → ContinuousOn ε (Icc s₀ s₁) →
      (∀ s ∈ Icc s₀ s₁, a₀ ≤ a s ∧ 1 / 2 ≤ ζ s ∧ ζ s ≤ 2 ∧ 0 < H s ∧
        |A s - a s| + |ε s| + |derivWithin a (Icc s₀ s₁) s| +
          |derivWithin ζ (Icc s₀ s₁) s| ≤ (a s) ^ M * Real.exp (-(γ * a s))) →
      (∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc 0 (ζ s),
        deriv (fun t => z t x) s =
          d * deriv (deriv (z s)) x - A s * x * deriv (z s) x + ε s * z s x + G s x) →
      (∀ s ∈ Icc s₀ s₁, deriv (z s) 0 = 0 ∧ |deriv (z s) (ζ s)| ≤ H s) →
      ∀ Finf : ℝ → ℝ,
        ContDiffOn ℝ 1 Finf (Icc s₀ s₁) →
        (∀ s ∈ Icc s₀ s₁, 0 < Finf s ∧
          |derivWithin H (Icc s₀ s₁) s / H s| + |derivWithin Finf (Icc s₀ s₁) s / Finf s| ≤
            (a s) ^ M * Real.exp (-(γ * a s)) ∧
          (∀ x ∈ Icc 0 (ζ s), Real.exp (-(a s * x ^ 2 / (2 * k))) * |G s x| ≤ Finf s)) →
        ∀ s ∈ Icc s₀ s₁,
          coldSupNorm (a s) k (ζ s) (deriv (z s)) ≤
            N.eval (a s) * (Finf s + H s * Real.exp (-(a s * (ζ s) ^ 2 / (2 * k)))) +
            N.eval (a s₀) * Real.exp (-(c * ∫ σ in s₀..s, a σ)) *
              coldSupNorm (a s₀) k (ζ s₀) (deriv (z s₀)))
    (hk : 0 < k) (ha₀ : 1 ≤ a₀)
    {s₀ s₁ t₀ t₁ : ℝ} {a ζ A ε H Finf : ℝ → ℝ} {z G : ℝ → ℝ → ℝ}
    (hs₀t₀ : s₀ < t₀) (ht₀t₁ : t₀ < t₁) (ht₁s₁ : t₁ < s₁)
    (ha_C1 : ContDiffOn ℝ 1 a (Icc s₀ s₁))
    (hζ_C1 : ContDiffOn ℝ 1 ζ (Icc s₀ s₁))
    (hH_C1 : ContDiffOn ℝ 1 H (Icc s₀ s₁))
    (hF_C1 : ContDiffOn ℝ 1 Finf (Icc s₀ s₁))
    (hA_cont : ContinuousOn A (Icc s₀ s₁))
    (hε_cont : ContinuousOn ε (Icc s₀ s₁))
    (hcoeff : ∀ s ∈ Icc s₀ s₁, a₀ ≤ a s ∧ 5 / 8 ≤ ζ s ∧ ζ s ≤ 3 / 2 ∧ 0 < H s ∧ 0 < Finf s ∧
      |A s - a s| + |ε s| + |derivWithin a (Icc s₀ s₁) s| +
        |derivWithin ζ (Icc s₀ s₁) s| ≤ (a s) ^ M * Real.exp (-(γ * a s)) ∧
      |derivWithin ζ (Icc s₀ s₁) s| ≤ 1 / 2 ∧
      |derivWithin H (Icc s₀ s₁) s / H s| + |derivWithin Finf (Icc s₀ s₁) s / Finf s| ≤
        (a s) ^ M * Real.exp (-(γ * a s)))
    (hz_even : ∀ t ∈ Icc s₀ s₁, ∀ x, z t (-x) = z t x)
    (hz_cont : ContinuousOn (Function.uncurry z) (Icc s₀ s₁ ×ˢ Icc (-2) 2))
    (hdz_cont : ContinuousOn (Function.uncurry (dSpace z)) (Icc s₀ s₁ ×ˢ Icc (-2) 2))
    (hd2z_cont : ContinuousOn (Function.uncurry (dSpace2 z)) (Ioo s₀ s₁ ×ˢ Ioo (-2) 2))
    (hdtz_cont : ContinuousOn (Function.uncurry (dTime z)) (Ioo s₀ s₁ ×ˢ Ioo (-2) 2))
    (hdz_has : ∀ t ∈ Icc s₀ s₁, ∀ x ∈ Ioo (-2) 2, HasDerivAt (z t) (dSpace z t x) x)
    (hd2z_has : ∀ t ∈ Ioo s₀ s₁, ∀ x ∈ Ioo (-2) 2, HasDerivAt (dSpace z t) (dSpace2 z t x) x)
    (hdtz_has : ∀ t ∈ Ioo s₀ s₁, ∀ x ∈ Ioo (-2) 2, HasDerivAt (fun r => z r x) (dTime z t x) t)
    (hpde : ∀ t ∈ Ioo s₀ s₁, ∀ x ∈ Ioo (-2) 2,
      dTime z t x = d * dSpace2 z t x - A t * x * dSpace z t x + ε t * z t x + G t x)
    (hbdry : ∀ t ∈ Icc s₀ s₁, |dSpace z t (ζ t)| ≤ H t)
    (hG_bd : ∀ t ∈ Icc s₀ s₁, ∀ x ∈ Icc 0 (ζ t),
      Real.exp (-(a t * x ^ 2 / (2 * k))) * |G t x| ≤ Finf t) :
    ∀ s ∈ Icc t₀ t₁, ∀ x ∈ Ico 0 (ζ s),
      Real.exp (-(a s * x ^ 2 / (2 * k))) * |dSpace z s x| ≤
        N.eval (a s) * (Finf s + H s * Real.exp (-(a s * (ζ s) ^ 2 / (2 * k)))) +
        N.eval (a t₀) * Real.exp (-(c * ∫ σ in t₀..s, a σ)) *
          coldSupNorm (a t₀) k (ζ t₀) (dSpace z t₀) := by
  intro s hs x hx
  have hsubI : Icc t₀ t₁ ⊆ Icc s₀ s₁ := Icc_subset_Icc hs₀t₀.le ht₁s₁.le
  have hsubO : Icc t₀ t₁ ⊆ Ioo s₀ s₁ := fun r hr => ⟨lt_of_lt_of_le hs₀t₀ hr.1, lt_of_le_of_lt hr.2 ht₁s₁⟩
  -- Shrink tolerance `δ > 0` for the surrounding box `[t₀ - δ, t₁ + δ] ⊂ (s₀, s₁)`
  set δ := min (min (t₀ - s₀) (s₁ - t₁)) (1 / 4) / 2
  have hδ_pos : 0 < δ := by
    have h1 : 0 < t₀ - s₀ := sub_pos.mpr hs₀t₀
    have h2 : 0 < s₁ - t₁ := sub_pos.mpr ht₁s₁
    positivity
  have hδ_lt_t₀ : s₀ < t₀ - δ := by
    have : 2 * δ ≤ t₀ - s₀ := by dsimp only [δ]; linarith [min_le_left (min (t₀ - s₀) (s₁ - t₁)) (1 / 4), min_le_left (t₀ - s₀) (s₁ - t₁)]
    linarith
  have hδ_lt_t₁ : t₁ + δ < s₁ := by
    have : 2 * δ ≤ s₁ - t₁ := by dsimp only [δ]; linarith [min_le_left (min (t₀ - s₀) (s₁ - t₁)) (1 / 4), min_le_right (t₀ - s₀) (s₁ - t₁)]
    linarith
  have hδ_le_8 : δ ≤ 1 / 8 := by
    have : 2 * δ ≤ 1 / 4 := by dsimp only [δ]; linarith [min_le_right (min (t₀ - s₀) (s₁ - t₁)) (1 / 4)]
    linarith
  -- Compact box `Q := [t₀ - δ, t₁ + δ] × [-31/16, 31/16] ⊂ (s₀, s₁) × (-2, 2)`
  classical
  set Q : Set (ℝ × ℝ) := Icc (t₀ - δ) (t₁ + δ) ×ˢ Icc (-(31 / 16)) (31 / 16)
  have hQ_sub : Q ⊆ Ioo s₀ s₁ ×ˢ Ioo (-2) 2 := fun p hp =>
    ⟨⟨lt_of_lt_of_le hδ_lt_t₀ hp.1.1, lt_of_le_of_lt hp.1.2 hδ_lt_t₁⟩,
     ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  have hQ_subC : Q ⊆ Icc s₀ s₁ ×ˢ Icc (-2) 2 := fun p hp =>
    ⟨Ioo_subset_Icc_self (hQ_sub hp).1, Ioo_subset_Icc_self (hQ_sub hp).2⟩
  have hQ_comp : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  -- Evenness of `G` on `Q`
  have hG_even : ∀ t ∈ Ioo s₀ s₁, ∀ y ∈ Ioo (-2) 2, G t (-y) = G t y := by
    intro t ht y hy
    have hny : -y ∈ Ioo (-2) 2 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have htcc : t ∈ Icc s₀ s₁ := Ioo_subset_Icc_self ht
    have hze : z t (-y) = z t y := hz_even t htcc y
    have hd1 : dSpace z t (-y) = -dSpace z t y := by
      have h1 := (hdz_has t htcc (-y) hny).comp y (hasDerivAt_neg y)
      have heq : z t ∘ Neg.neg = z t := funext (hz_even t htcc)
      rw [heq] at h1
      have hu := h1.unique (hdz_has t htcc y hy)
      linarith
    have hd2 : dSpace2 z t (-y) = dSpace2 z t y := by
      have h1 := (hd2z_has t ht (-y) hny).comp y (hasDerivAt_neg y)
      have heq : (fun r => -dSpace z t r) =ᶠ[𝓝 y] (dSpace z t ∘ Neg.neg) := by
        filter_upwards [Ioo_mem_nhds hy.1 hy.2] with r hr
        have hnr : -r ∈ Ioo (-2) 2 := ⟨by linarith [hr.2], by linarith [hr.1]⟩
        have h' := (hdz_has t htcc (-r) hnr).comp r (hasDerivAt_neg r)
        have heq' : z t ∘ Neg.neg = z t := funext (hz_even t htcc)
        rw [heq'] at h'
        dsimp only [Function.comp_apply]
        linarith [h'.unique (hdz_has t htcc r hr)]
      have h2 := (h1.congr_of_eventuallyEq heq).unique (hd2z_has t ht y hy).neg
      linarith
    have hdt : dTime z t (-y) = dTime z t y := by
      have heq : (fun r => z r y) =ᶠ[𝓝 t] (fun r => z r (-y)) :=
        Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun r hr => (hz_even r (Ioo_subset_Icc_self hr) y).symm
      exact ((hdtz_has t ht (-y) hny).congr_of_eventuallyEq heq).unique (hdtz_has t ht y hy)
    have h1 := hpde t ht (-y) hny
    have h2 := hpde t ht y hy
    rw [hdt, hd2, hd1, hze] at h1
    linarith
  -- Uniform continuity of `z, dSpace z, dSpace2 z, dTime z, A, ε, a, ζ, Finf, H` on compact sets
  have hz_uc := hQ_comp.uniformContinuousOn_of_continuous (hz_cont.mono hQ_subC)
  have hdz_uc := hQ_comp.uniformContinuousOn_of_continuous (hdz_cont.mono hQ_subC)
  have hA_uc := isCompact_Icc.uniformContinuousOn_of_continuous (hA_cont.mono (Icc_subset_Icc hδ_lt_t₀.le hδ_lt_t₁.le))
  have hε_uc := isCompact_Icc.uniformContinuousOn_of_continuous (hε_cont.mono (Icc_subset_Icc hδ_lt_t₀.le hδ_lt_t₁.le))
  have ha_uc := isCompact_Icc.uniformContinuousOn_of_continuous (ha_C1.continuousOn.mono (Icc_subset_Icc hδ_lt_t₀.le hδ_lt_t₁.le))
  have hζ_uc := isCompact_Icc.uniformContinuousOn_of_continuous (hζ_C1.continuousOn.mono (Icc_subset_Icc hδ_lt_t₀.le hδ_lt_t₁.le))
  have hF_uc := isCompact_Icc.uniformContinuousOn_of_continuous (hF_C1.continuousOn.mono (Icc_subset_Icc hδ_lt_t₀.le hδ_lt_t₁.le))
  obtain ⟨Mz, hMz⟩ := hQ_comp.exists_bound_of_continuousOn (hz_cont.mono hQ_subC)
  obtain ⟨Mdz, hMdz⟩ := hQ_comp.exists_bound_of_continuousOn (hdz_cont.mono hQ_subC)
  obtain ⟨Ma, hMa⟩ := isCompact_Icc.exists_bound_of_continuousOn (ha_C1.continuousOn.mono (Icc_subset_Icc hδ_lt_t₀.le hδ_lt_t₁.le))
  obtain ⟨MA, hMA⟩ := isCompact_Icc.exists_bound_of_continuousOn (hA_cont.mono (Icc_subset_Icc hδ_lt_t₀.le hδ_lt_t₁.le))
  obtain ⟨MF, hMF⟩ := isCompact_Icc.exists_bound_of_continuousOn (hF_C1.continuousOn.mono (Icc_subset_Icc hδ_lt_t₀.le hδ_lt_t₁.le))
  have hNz : 0 ≤ max Mz 0 := le_max_right _ _
  have hNdz : 0 ≤ max Mdz 0 := le_max_right _ _
  have hNa : 0 ≤ max Ma 0 := le_max_right _ _
  have hNA : 0 ≤ max MA 0 := le_max_right _ _
  have hNF : 0 ≤ max MF 0 := le_max_right _ _
  -- Show the claimed bound by proving it with arbitrary `+ σ` (`σ > 0`) on the RHS!
  set LHS := Real.exp (-(a s * x ^ 2 / (2 * k))) * |dSpace z s x|
  set RHS := N.eval (a s) * (Finf s + H s * Real.exp (-(a s * (ζ s) ^ 2 / (2 * k)))) +
      N.eval (a t₀) * Real.exp (-(c * ∫ σ in t₀..s, a σ)) * coldSupNorm (a t₀) k (ζ t₀) (dSpace z t₀)
  refine le_of_forall_pos_le_add fun ε₀ hε₀ => ?_
  have hNas_pos : 0 < N.eval (a s) := N.eval_pos (by linarith [(hcoeff s (hsubI hs)).1, ha₀])
  have hNat₀_pos : 0 < N.eval (a t₀) := N.eval_pos (by linarith [(hcoeff t₀ (hsubI ⟨le_rfl, ht₀t₁.le⟩)).1, ha₀])
  have hCexp_pos : 0 < Real.exp (-(c * ∫ σ in t₀..s, a σ)) := Real.exp_pos _
  have hHs_pos : 0 < H s := (hcoeff s (hsubI hs)).2.2.2.1
  -- Pick `σ > 0` small enough so all perturbation terms add up to `< ε₀`
  set Ctot := 1 + N.eval (a s) * (2 + H s) + N.eval (a t₀) * Real.exp (-(c * ∫ σ in t₀..s, a σ))
  have hCtot_pos : 0 < Ctot := by positivity
  set σ := ε₀ / (4 * Ctot)
  have hσ_pos : 0 < σ := by positivity
  -- Choose `η > 0` small enough from all uniform continuities!
  have hη_exists : ∃ η : ℝ, 0 < η ∧ η < min (δ / 4) (1 / 32) ∧ 2 * η < ζ s - x ∧
      (∀ t ∈ Icc t₀ t₁, ∀ y ∈ Icc (-(15 / 8)) (15 / 8), ∀ p ∈ ball (0 : ℝ × ℝ) η,
        |dSpace z (t - p.1) (y - p.2) - dSpace z t y| ≤ σ / 4) ∧
      (∀ t ∈ Icc t₀ t₁, ∀ y ∈ Icc (0 : ℝ) (3 / 2), ∀ p ∈ ball (0 : ℝ × ℝ) η,
        |A t * y - A (t - p.1) * (y - p.2)| * max Mdz 0 + |ε t - ε (t - p.1)| * max Mz 0 ≤ σ / 2) ∧
      (∀ t ∈ Icc t₀ t₁, ∀ y ∈ Icc (0 : ℝ) (3 / 2), ∀ p ∈ ball (0 : ℝ × ℝ) η,
        Real.exp (-(a t * y ^ 2 / (2 * k)) + a (t - p.1) * (y - p.2) ^ 2 / (2 * k)) * Finf (t - p.1) - Finf t ≤ σ / 2) ∧
      (∀ t ∈ Icc t₀ t₁, |dSpace z t (ζ t - 2 * η) - dSpace z t (ζ t)| ≤ σ / 4) ∧
      |Real.exp (-(a s * (ζ s - 2 * η) ^ 2 / (2 * k))) - Real.exp (-(a s * (ζ s) ^ 2 / (2 * k)))| ≤ σ := by
    -- Extract modulus `η₁` from `hdz_uc` for `σ / 4`
    rw [Metric.uniformContinuousOn_iff] at hdz_uc hA_uc hε_uc ha_uc hF_uc
    obtain ⟨η₁, hη₁, hdz_mod⟩ := hdz_uc (σ / 4) (by positivity)
    -- Modulus `η₂` for `A` and `ε`
    obtain ⟨η₂A, hη₂A, hA_mod⟩ := hA_uc (σ / (16 * (max Mdz 0 + 1))) (by positivity)
    obtain ⟨η₂ε, hη₂ε, hε_mod⟩ := hε_uc (σ / (8 * (max Mz 0 + 1))) (by positivity)
    -- Modulus `η₃` for `Finf` and `a` (for the weight ratio `exp(...) * Finf(t-u) - Finf(t) ≤ σ/2`)
    set τ₃ := min (σ / (8 * (max MF 0 + 1))) (1 / 2)
    have hτ₃_pos : 0 < τ₃ := lt_min (by positivity) (by norm_num)
    obtain ⟨η₃F, hη₃F, hF_mod⟩ := hF_uc (σ / 4) (by positivity)
    obtain ⟨η₃a, hη₃a, ha_mod⟩ := ha_uc (k * τ₃ / 8) (by positivity)
    -- Choose `η` smaller than all moduli and geometric bounds
    set η_bound := min (min (min (δ / 4) (1 / 32)) (min ((ζ s - x) / 3) (η₁ / 4)))
      (min (min (min η₂A η₂ε) (min η₃F η₃a))
        (min (min (σ / (16 * (max MA 0 + 1) * (max Mdz 0 + 1))) (k * τ₃ / (16 * (max Ma 0 + 1))))
          (k * σ / (16 * (max Ma 0 + 1)))))
    have hη_bound_pos : 0 < η_bound := by
      have hzx : 0 < ζ s - x := sub_pos.mpr hx.2
      positivity
    refine ⟨η_bound / 2, by positivity, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h1 : η_bound ≤ min (δ / 4) (1 / 32) :=
        (min_le_left _ _).trans (min_le_left _ _)
      linarith
    · have h1 : η_bound ≤ (ζ s - x) / 3 :=
        ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
      linarith
    · intro t ht y hy p hp
      have hη_lt1 : η_bound / 2 < η₁ / 4 := by
        have h1 : η_bound ≤ η₁ / 4 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
        linarith
      have hη_ltδ : η_bound / 2 < δ / 4 := by
        have h1 : η_bound ≤ δ / 4 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
        linarith
      have hη_lt32 : η_bound / 2 < 1 / 32 := by
        have h1 : η_bound ≤ 1 / 32 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
        linarith
      have hp_norm : ‖p‖ < η_bound / 2 := by simpa [mem_ball_zero_iff] using hp
      have hp1 : |p.1| < η_bound / 2 := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_fst_le p) hp_norm
      have hp2 : |p.2| < η_bound / 2 := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_snd_le p) hp_norm
      have hq1 : (t - p.1, y - p.2) ∈ Q := by
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · linarith [ht.1, (abs_lt.mp hp1).2, hη_ltδ]
        · linarith [ht.2, (abs_lt.mp hp1).1, hη_ltδ]
        · linarith [hy.1, (abs_lt.mp hp2).2, hη_lt32]
        · linarith [hy.2, (abs_lt.mp hp2).1, hη_lt32]
      have hq2 : (t, y) ∈ Q := ⟨⟨by linarith [ht.1, hδ_pos], by linarith [ht.2, hδ_pos]⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
      have hdist : dist (t - p.1, y - p.2) (t, y) < η₁ := by
        have : dist (t - p.1, y - p.2) (t, y) = ‖p‖ := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_sub_cancel_left, sub_sub_cancel_left,
            abs_neg, abs_neg, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
        rw [this]; linarith
      exact (by simpa [Real.dist_eq] using hdz_mod _ hq1 _ hq2 hdist : |dSpace z (t - p.1) (y - p.2) - dSpace z t y| < σ / 4).le
    · intro t ht y hy p hp
      have hp_norm : ‖p‖ < η_bound / 2 := by simpa [mem_ball_zero_iff] using hp
      have hp1 : |p.1| < η_bound / 2 := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_fst_le p) hp_norm
      have hp2 : |p.2| < η_bound / 2 := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_snd_le p) hp_norm
      have hη_ltδ : η_bound / 2 < δ / 4 := by
        have h1 : η_bound ≤ δ / 4 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
        linarith
      have ht_m : t - p.1 ∈ Icc (t₀ - δ) (t₁ + δ) :=
        ⟨by linarith [ht.1, (abs_lt.mp hp1).2, hη_ltδ], by linarith [ht.2, (abs_lt.mp hp1).1, hη_ltδ]⟩
      have ht_in : t ∈ Icc (t₀ - δ) (t₁ + δ) := ⟨by linarith [ht.1, hδ_pos], by linarith [ht.2, hδ_pos]⟩
      have hη_2A : η_bound / 2 < η₂A := by
        have h1 : η_bound ≤ η₂A := (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)).trans (min_le_left _ _)
        linarith
      have hη_2ε : η_bound / 2 < η₂ε := by
        have h1 : η_bound ≤ η₂ε := (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)).trans (min_le_right _ _)
        linarith
      have hη_MA : η_bound / 2 ≤ σ / (16 * (max MA 0 + 1) * (max Mdz 0 + 1)) := by
        have h1 : η_bound ≤ σ / (16 * (max MA 0 + 1) * (max Mdz 0 + 1)) :=
          (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)).trans (min_le_left _ _)
        linarith
      have hdA : |A t - A (t - p.1)| < σ / (16 * (max Mdz 0 + 1)) := by
        have hd : dist t (t - p.1) < η₂A := by
          rw [Real.dist_eq, sub_sub_cancel]; exact lt_trans hp1 hη_2A
        simpa [Real.dist_eq] using hA_mod t ht_in (t - p.1) ht_m hd
      have hdε : |ε t - ε (t - p.1)| < σ / (8 * (max Mz 0 + 1)) := by
        have hd : dist t (t - p.1) < η₂ε := by
          rw [Real.dist_eq, sub_sub_cancel]; exact lt_trans hp1 hη_2ε
        simpa [Real.dist_eq] using hε_mod t ht_in (t - p.1) ht_m hd
      have hAt_bd : |A (t - p.1)| ≤ max MA 0 :=
        (by simpa [Real.norm_eq_abs] using hMA (t - p.1) ht_m : |A (t - p.1)| ≤ MA).trans (le_max_left _ _)
      have hA_term : |A t * y - A (t - p.1) * (y - p.2)| * max Mdz 0 ≤ σ / 4 := by
        have htri : |A t * y - A (t - p.1) * (y - p.2)| ≤
            |A t - A (t - p.1)| * |y| + |A (t - p.1)| * |p.2| := by
          have heq : A t * y - A (t - p.1) * (y - p.2) = (A t - A (t - p.1)) * y + A (t - p.1) * p.2 := by ring
          rw [heq]; exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
        have hy_abs : |y| ≤ 2 := by rw [abs_of_nonneg hy.1]; linarith [hy.2]
        have h1 : |A t - A (t - p.1)| * |y| * max Mdz 0 ≤ σ / 8 := by
          have hm1 : |A t - A (t - p.1)| * |y| ≤ σ / (16 * (max Mdz 0 + 1)) * 2 :=
            mul_le_mul hdA.le hy_abs (abs_nonneg _) (by positivity)
          have hm2 := mul_le_mul_of_nonneg_right hm1 hNdz
          have hm3 : σ / (16 * (max Mdz 0 + 1)) * 2 * max Mdz 0 ≤ σ / 8 := by
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith [hσ_pos, hNdz]
          exact hm2.trans hm3
        have h2 : |A (t - p.1)| * |p.2| * max Mdz 0 ≤ σ / 8 := by
          have hm1 : |A (t - p.1)| * |p.2| ≤ max MA 0 * (η_bound / 2) :=
            mul_le_mul hAt_bd hp2.le (abs_nonneg _) hNA
          have hm2 := mul_le_mul_of_nonneg_right hm1 hNdz
          have hm3 : max MA 0 * (η_bound / 2) * max Mdz 0 ≤ σ / 8 := by
            have := mul_le_mul_of_nonneg_left hη_MA hNA
            have h3 := mul_le_mul_of_nonneg_right this hNdz
            have h4 : max MA 0 * (σ / (16 * (max MA 0 + 1) * (max Mdz 0 + 1))) * max Mdz 0 ≤ σ / 8 := by
              rw [mul_div_assoc', div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
              have hprod : max MA 0 * max Mdz 0 ≤ (max MA 0 + 1) * (max Mdz 0 + 1) :=
                mul_le_mul (by linarith) (by linarith) hNdz (by linarith)
              have h1 := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ 8 * σ)
              have h2 : 0 ≤ 8 * σ * ((max MA 0 + 1) * (max Mdz 0 + 1)) := by positivity
              calc max MA 0 * σ * max Mdz 0 * 8 = 8 * σ * (max MA 0 * max Mdz 0) := by ring
                _ ≤ 8 * σ * ((max MA 0 + 1) * (max Mdz 0 + 1)) := h1
                _ ≤ σ * (16 * (max MA 0 + 1) * (max Mdz 0 + 1)) := by linarith
            linarith
          exact hm2.trans hm3
        have hm := mul_le_mul_of_nonneg_right htri hNdz
        linarith
      have hε_term : |ε t - ε (t - p.1)| * max Mz 0 ≤ σ / 4 := by
        have hm := mul_le_mul_of_nonneg_right hdε.le hNz
        have hm2 : σ / (8 * (max Mz 0 + 1)) * max Mz 0 ≤ σ / 4 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [hσ_pos, hNz]
        exact hm.trans hm2
      linarith
    · intro t ht y hy p hp
      have hp_norm : ‖p‖ < η_bound / 2 := by simpa [mem_ball_zero_iff] using hp
      have hp1 : |p.1| < η_bound / 2 := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_fst_le p) hp_norm
      have hp2 : |p.2| < η_bound / 2 := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_snd_le p) hp_norm
      have hη_ltδ : η_bound / 2 < δ / 4 := by
        have h1 : η_bound ≤ δ / 4 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
        linarith
      have hη_lt32 : η_bound / 2 < 1 / 32 := by
        have h1 : η_bound ≤ 1 / 32 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
        linarith
      have ht_m : t - p.1 ∈ Icc (t₀ - δ) (t₁ + δ) :=
        ⟨by linarith [ht.1, (abs_lt.mp hp1).2, hη_ltδ], by linarith [ht.2, (abs_lt.mp hp1).1, hη_ltδ]⟩
      have ht_in : t ∈ Icc (t₀ - δ) (t₁ + δ) := ⟨by linarith [ht.1, hδ_pos], by linarith [ht.2, hδ_pos]⟩
      have hη_3F : η_bound / 2 < η₃F := by
        have h1 : η_bound ≤ η₃F := (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
        linarith
      have hη_3a : η_bound / 2 < η₃a := by
        have h1 : η_bound ≤ η₃a := (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
        linarith
      have hη_tau : η_bound / 2 ≤ k * τ₃ / (16 * (max Ma 0 + 1)) := by
        have h1 : η_bound ≤ k * τ₃ / (16 * (max Ma 0 + 1)) :=
          (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)).trans (min_le_right _ _)
        linarith
      have hdF : |Finf (t - p.1) - Finf t| < σ / 4 := by
        have hd : dist (t - p.1) t < η₃F := by
          rw [Real.dist_eq, sub_sub_cancel_left, abs_neg]; exact lt_trans hp1 hη_3F
        simpa [Real.dist_eq] using hF_mod (t - p.1) ht_m t ht_in hd
      have hda : |a (t - p.1) - a t| < k * τ₃ / 8 := by
        have hd : dist (t - p.1) t < η₃a := by
          rw [Real.dist_eq, sub_sub_cancel_left, abs_neg]; exact lt_trans hp1 hη_3a
        simpa [Real.dist_eq] using ha_mod (t - p.1) ht_m t ht_in hd
      have ham_bd : |a (t - p.1)| ≤ max Ma 0 :=
        (by simpa [Real.norm_eq_abs] using hMa (t - p.1) ht_m : |a (t - p.1)| ≤ Ma).trans (le_max_left _ _)
      have hFm_bd : Finf (t - p.1) ≤ max MF 0 :=
        ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hMF (t - p.1) ht_m : |Finf (t - p.1)| ≤ MF)).trans
          (le_max_left _ _)
      have hFm_nn : 0 ≤ Finf (t - p.1) := (hcoeff (t - p.1) (Icc_subset_Icc hδ_lt_t₀.le hδ_lt_t₁.le ht_m)).2.2.2.2.1.le
      -- Exponent difference `-(a t * y^2 / (2k)) + a(t-p1)*(y-p2)^2 / (2k) ≤ τ₃`
      have hexp_diff : -(a t * y ^ 2 / (2 * k)) + a (t - p.1) * (y - p.2) ^ 2 / (2 * k) ≤ τ₃ := by
        have hrew : -(a t * y ^ 2 / (2 * k)) + a (t - p.1) * (y - p.2) ^ 2 / (2 * k) =
            ((a (t - p.1) - a t) * y ^ 2 + a (t - p.1) * (p.2 ^ 2 - 2 * y * p.2)) / (2 * k) := by ring
        rw [hrew, div_le_iff₀ (by positivity)]
        have hy2 : y ^ 2 ≤ 4 := by nlinarith [hy.1, hy.2]
        have ht1 : (a (t - p.1) - a t) * y ^ 2 ≤ k * τ₃ / 2 := by
          have h1 : (a (t - p.1) - a t) * y ^ 2 ≤ |a (t - p.1) - a t| * y ^ 2 :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg y)
          have h2 : |a (t - p.1) - a t| * y ^ 2 ≤ (k * τ₃ / 8) * 4 :=
            mul_le_mul hda.le hy2 (sq_nonneg y) (by positivity)
          linarith
        have ht2 : a (t - p.1) * (p.2 ^ 2 - 2 * y * p.2) ≤ k * τ₃ / 2 := by
          have hp2_sq : |p.2 ^ 2 - 2 * y * p.2| ≤ 4 * |p.2| := by
            have h1 : p.2 ^ 2 - 2 * y * p.2 = p.2 * (p.2 - 2 * y) := by ring
            rw [h1, abs_mul]
            have h2 : |p.2 - 2 * y| ≤ 4 := by
              rw [abs_le]; constructor <;> linarith [hy.1, hy.2, (abs_lt.mp hp2).1, (abs_lt.mp hp2).2, hη_lt32]
            have := mul_le_mul_of_nonneg_left h2 (abs_nonneg p.2); linarith
          have h3 : a (t - p.1) * (p.2 ^ 2 - 2 * y * p.2) ≤ max Ma 0 * (4 * (η_bound / 2)) := by
            calc a (t - p.1) * (p.2 ^ 2 - 2 * y * p.2)
                ≤ |a (t - p.1) * (p.2 ^ 2 - 2 * y * p.2)| := le_abs_self _
              _ = |a (t - p.1)| * |p.2 ^ 2 - 2 * y * p.2| := abs_mul _ _
              _ ≤ max Ma 0 * (4 * (η_bound / 2)) :=
                  mul_le_mul ham_bd (hp2_sq.trans (by linarith)) (abs_nonneg _) hNa
          have h4 : max Ma 0 * (4 * (η_bound / 2)) ≤ k * τ₃ / 2 := by
            have := mul_le_mul_of_nonneg_left hη_tau (show 0 ≤ 4 * max Ma 0 by positivity)
            have h5 : 4 * max Ma 0 * (k * τ₃ / (16 * (max Ma 0 + 1))) ≤ k * τ₃ / 2 := by
              rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
              have hkt : 0 < k * τ₃ := mul_pos hk hτ₃_pos
              have h1 := mul_le_mul_of_nonneg_left (show max Ma 0 ≤ 2 * (max Ma 0 + 1) by linarith) (by positivity : 0 ≤ 8 * (k * τ₃))
              linarith
            linarith
          exact h3.trans h4
        have hkt_pos : 0 < k * τ₃ := mul_pos hk hτ₃_pos
        linarith [ht1, ht2, hkt_pos, show τ₃ * (2 * k) = 2 * (k * τ₃) by ring]
      -- `exp(τ₃) ≤ 1 + 2 τ₃` since `0 < τ₃ ≤ 1/2`
      have hexp_le : Real.exp (-(a t * y ^ 2 / (2 * k)) + a (t - p.1) * (y - p.2) ^ 2 / (2 * k)) ≤ 1 + 2 * τ₃ := by
        refine (Real.exp_le_exp.mpr hexp_diff).trans ?_
        have hτhalf : τ₃ ≤ 1 / 2 := min_le_right _ _
        have h1 := Real.add_one_le_exp (-τ₃)
        have h2 : 1 - τ₃ ≤ (Real.exp τ₃)⁻¹ := by rw [← Real.exp_neg]; linarith
        have h3 : 0 < 1 - τ₃ := by linarith
        have h4 : Real.exp τ₃ ≤ (1 - τ₃)⁻¹ := by
          rw [le_inv_comm₀ (Real.exp_pos _) h3]; exact h2
        have h5 : (1 - τ₃)⁻¹ ≤ 1 + 2 * τ₃ := by
          rw [inv_le_iff_one_le_mul₀ h3]; nlinarith
        exact h4.trans h5
      have h2τF : 2 * τ₃ * Finf (t - p.1) ≤ σ / 4 := by
        have hτ1 : τ₃ ≤ σ / (8 * (max MF 0 + 1)) := min_le_left _ _
        have hm := mul_le_mul (by linarith : 2 * τ₃ ≤ 2 * (σ / (8 * (max MF 0 + 1)))) hFm_bd hFm_nn (by positivity)
        have hm2 : 2 * (σ / (8 * (max MF 0 + 1))) * max MF 0 ≤ σ / 4 := by
          rw [mul_div_assoc', div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [hσ_pos, hNF]
        exact hm.trans hm2
      have hmul := mul_le_mul_of_nonneg_right hexp_le hFm_nn
      linarith [(abs_lt.mp hdF).2]
    · intro t ht
      have hη_lt1 : η_bound / 2 < η₁ / 4 := by
        have h1 : η_bound ≤ η₁ / 4 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
        linarith
      have hη_lt32 : η_bound / 2 < 1 / 32 := by
        have h1 : η_bound ≤ 1 / 32 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
        linarith
      have hζt := hcoeff t (hsubI ht)
      have hq1 : (t, ζ t - 2 * (η_bound / 2)) ∈ Q :=
        ⟨⟨by linarith [ht.1, hδ_pos], by linarith [ht.2, hδ_pos]⟩,
         ⟨by linarith [hζt.2.1, hη_lt32], by linarith [hζt.2.2.1, hη_bound_pos]⟩⟩
      have hq2 : (t, ζ t) ∈ Q :=
        ⟨⟨by linarith [ht.1, hδ_pos], by linarith [ht.2, hδ_pos]⟩,
         ⟨by linarith [hζt.2.1], by linarith [hζt.2.2.1]⟩⟩
      have hd : dist (t, ζ t - 2 * (η_bound / 2)) (t, ζ t) < η₁ := by
        simp only [Prod.dist_eq, dist_self, Real.dist_eq]
        rw [show ζ t - 2 * (η_bound / 2) - ζ t = -η_bound by ring, abs_neg,
          abs_of_pos hη_bound_pos, max_eq_right hη_bound_pos.le]
        linarith
      exact (by simpa [Real.dist_eq] using hdz_mod _ hq1 _ hq2 hd :
        |dSpace z t (ζ t - 2 * (η_bound / 2)) - dSpace z t (ζ t)| < σ / 4).le
    · -- `|exp(-(a s * (ζ s - 2 η)^2 / (2 k))) - exp(-(a s * (ζ s)^2 / (2 k)))| ≤ σ`
      have hη_lt32 : η_bound / 2 < 1 / 32 := by
        have h1 : η_bound ≤ 1 / 32 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
        linarith
      have hη_sig : η_bound / 2 ≤ k * σ / (16 * (max Ma 0 + 1)) := by
        have h1 : η_bound ≤ k * σ / (16 * (max Ma 0 + 1)) :=
          (min_le_right _ _).trans (min_le_right _ _) |> (·.trans (min_le_right _ _))
        linarith
      have hζs := hcoeff s (hsubI hs)
      have has_nn : 0 ≤ a s := by linarith [hζs.1, ha₀]
      have has_bd : a s ≤ max Ma 0 :=
        ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hMa s ⟨by linarith [hs.1, hδ_pos], by linarith [hs.2, hδ_pos]⟩)).trans
          (le_max_left _ _)
      have h1 : 0 ≤ a s * (ζ s - 2 * (η_bound / 2)) ^ 2 / (2 * k) := by positivity
      have h2 : a s * (ζ s - 2 * (η_bound / 2)) ^ 2 / (2 * k) ≤ a s * (ζ s) ^ 2 / (2 * k) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by linarith [hζs.2.1, hη_lt32]) (by linarith [hη_bound_pos]) 2) has_nn
      -- `|exp(-A) - exp(-B)| ≤ B - A` for `0 ≤ A ≤ B` (by MVT on `exp` on `[-B, -A] ⊆ (-∞, 0]`)
      have hmv : |Real.exp (-(a s * (ζ s - 2 * (η_bound / 2)) ^ 2 / (2 * k))) -
          Real.exp (-(a s * (ζ s) ^ 2 / (2 * k)))| ≤
          a s * (ζ s) ^ 2 / (2 * k) - a s * (ζ s - 2 * (η_bound / 2)) ^ 2 / (2 * k) := by
        have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.exp) (f' := Real.exp)
          (s := Iic 0) (C := 1) (fun r _ => (Real.hasDerivAt_exp r).hasDerivWithinAt)
          (fun r hr => by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.mpr hr)
          (convex_Iic 0) (show -(a s * (ζ s) ^ 2 / (2 * k)) ≤ 0 by linarith [h1, h2])
          (show -(a s * (ζ s - 2 * (η_bound / 2)) ^ 2 / (2 * k)) ≤ 0 by linarith [h1])
        rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul] at hm
        have hdiff_eq : -(a s * (ζ s - 2 * (η_bound / 2)) ^ 2 / (2 * k)) - -(a s * (ζ s) ^ 2 / (2 * k)) =
            a s * (ζ s) ^ 2 / (2 * k) - a s * (ζ s - 2 * (η_bound / 2)) ^ 2 / (2 * k) := by ring
        rw [hdiff_eq] at hm
        rw [abs_of_nonneg (sub_nonneg.mpr h2)] at hm
        exact hm
      refine hmv.trans ?_
      have hrew : a s * (ζ s) ^ 2 / (2 * k) - a s * (ζ s - 2 * (η_bound / 2)) ^ 2 / (2 * k) =
          a s * ((2 * ζ s - η_bound) * η_bound) / (2 * k) := by ring
      rw [hrew, div_le_iff₀ (by positivity)]
      have hlin : (2 * ζ s - η_bound) * η_bound ≤ 4 * η_bound := by
        have : 2 * ζ s - η_bound ≤ 4 := by linarith [hζs.2.2.1, hη_bound_pos]
        nlinarith [hη_bound_pos]
      have h3 : a s * ((2 * ζ s - η_bound) * η_bound) ≤ max Ma 0 * (4 * η_bound) :=
        mul_le_mul has_bd hlin (by nlinarith [hζs.2.1, hη_lt32, hη_bound_pos]) hNa
      have h4 : max Ma 0 * (4 * η_bound) ≤ σ * (2 * k) := by
        have := mul_le_mul_of_nonneg_left hη_sig (show 0 ≤ 8 * max Ma 0 by positivity)
        have h5 : 8 * max Ma 0 * (k * σ / (16 * (max Ma 0 + 1))) ≤ σ * (2 * k) := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          have hks : 0 < k * σ := mul_pos hk hσ_pos
          have h1 := mul_le_mul_of_nonneg_left (show max Ma 0 ≤ 4 * (max Ma 0 + 1) by linarith) (by positivity : 0 ≤ 8 * (k * σ))
          linarith
        linarith
      exact h3.trans h4
  obtain ⟨η, hη, hη_sm, h2η_lt, hdz_unif, hAε_unif, hF_unif, hζ_unif, hexp_ζ⟩ := hη_exists
  have hη_δ : η < δ / 4 := lt_of_lt_of_le hη_sm (min_le_left _ _)
  have hη_32 : η < 1 / 32 := lt_of_lt_of_le hη_sm (min_le_right _ _)
  -- Build the globally smooth mollification `z_η` via `convolution K z_loc`
  let K := evenMollifyKernel η hη
  obtain ⟨hK_cd, hK_cs, hK_nn, hK_even, hK_zero, hK_mass, hK_int⟩ := evenMollifyKernel_props hη
  let z_loc : ℝ × ℝ → ℝ := Q.indicator (Function.uncurry z)
  have hz_loc_li : LocallyIntegrable z_loc volume := by
    have hz_loc_eq : z_loc = Q.piecewise (Function.uncurry z) (fun _ => 0) := by
      funext p
      by_cases hp : p ∈ Q
      · simp only [z_loc, Set.indicator_of_mem hp, Set.piecewise_eq_of_mem _ _ _ hp]
      · simp only [z_loc, Set.indicator_of_notMem hp, Set.piecewise_eq_of_notMem _ _ _ hp]
    have hmeas : Measurable z_loc := by
      rw [hz_loc_eq]
      exact (hz_cont.mono hQ_subC).measurable_piecewise continuousOn_const (isClosed_Icc.prod isClosed_Icc).measurableSet
    refine (Integrable.mono' ((integrableOn_const (hs := hQ_comp.measure_lt_top.ne)
      (C := max Mz 0)).integrable_indicator (isClosed_Icc.prod isClosed_Icc).measurableSet) hmeas.aestronglyMeasurable
      (ae_of_all _ fun p => ?_)).locallyIntegrable
    by_cases hp : p ∈ Q
    · simp only [z_loc, Set.indicator_of_mem hp, Real.norm_eq_abs]
      exact (by simpa [Real.norm_eq_abs] using hMz p hp : |Function.uncurry z p| ≤ Mz).trans (le_max_left _ _)
    · simp only [z_loc, Set.indicator_of_notMem hp, norm_zero, le_rfl]
  let zη_unc : ℝ × ℝ → ℝ := convolution K z_loc (ContinuousLinearMap.lsmul ℝ ℝ) volume
  let zη : ℝ → ℝ → ℝ := Function.curry zη_unc
  have hzη_cd : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry zη) := by
    have : Function.uncurry zη = zη_unc := rfl
    rw [this]
    exact hK_cs.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hK_cd hz_loc_li
  have hzη_cs : HasCompactSupport (Function.uncurry zη) := by
    set Qη : Set (ℝ × ℝ) := Icc (t₀ - δ - η) (t₁ + δ + η) ×ˢ Icc (-(31 / 16) - η) (31 / 16 + η)
    refine HasCompactSupport.of_support_subset_isCompact (K := Qη) (isCompact_Icc.prod isCompact_Icc) fun q hq => ?_
    by_contra hnot; apply hq
    show convolution K z_loc (ContinuousLinearMap.lsmul ℝ ℝ) volume q = 0
    rw [convolution_def]
    refine integral_eq_zero_of_ae (ae_of_all _ fun p => ?_)
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    by_cases hp : ‖p‖ < η
    · have hp1 : |p.1| < η := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_fst_le p) hp
      have hp2 : |p.2| < η := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_snd_le p) hp
      have hqp : q - p ∉ Q := fun hmem => by
        have h1 : t₀ - δ ≤ q.1 - p.1 := hmem.1.1
        have h2 : q.1 - p.1 ≤ t₁ + δ := hmem.1.2
        have h3 : -(31 / 16 : ℝ) ≤ q.2 - p.2 := hmem.2.1
        have h4 : q.2 - p.2 ≤ 31 / 16 := hmem.2.2
        exact hnot ⟨⟨by linarith [(abs_lt.mp hp1).1], by linarith [(abs_lt.mp hp1).2]⟩,
                    ⟨by linarith [(abs_lt.mp hp2).1], by linarith [(abs_lt.mp hp2).2]⟩⟩
      simp only [z_loc, Set.indicator_of_notMem hqp, mul_zero]; rfl
    · push Not at hp
      have hmax : η ≤ max |p.1| |p.2| := by simpa [Prod.norm_def, Real.norm_eq_abs] using hp
      dsimp only [K]
      rcases le_max_iff.mp hmax with h | h
      · rw [hK_zero p (Or.inl h), zero_mul]; rfl
      · rw [hK_zero p (Or.inr h), zero_mul]; rfl
  have hzη_even_all : ∀ t y : ℝ, zη t (-y) = zη t y := fun t y => by
    show convolution K z_loc (ContinuousLinearMap.lsmul ℝ ℝ) volume (t, -y) =
         convolution K z_loc (ContinuousLinearMap.lsmul ℝ ℝ) volume (t, y)
    rw [convolution_def, convolution_def]
    have hmp := measurePreserving_flipSnd.integral_comp'
      (g := fun p : ℝ × ℝ => (ContinuousLinearMap.lsmul ℝ ℝ) (K p) (z_loc ((t, -y) - p)))
    rw [← hmp]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, flipSndEquiv_apply, Prod.mk_sub_mk]
    rw [show K (p.1, -p.2) = K p from hK_even p, show -y - -p.2 = -(y - p.2) by ring,
      show (t, y) - p = (t - p.1, y - p.2) from rfl]
    congr 1
    by_cases hmem : (t - p.1, y - p.2) ∈ Q
    · have hmem' : (t - p.1, -(y - p.2)) ∈ Q := ⟨hmem.1, ⟨by linarith [hmem.2.2], by linarith [hmem.2.1]⟩⟩
      dsimp only [z_loc]
      rw [Set.indicator_of_mem hmem', Set.indicator_of_mem hmem]
      exact hz_even (t - p.1) (hQ_subC hmem).1 (y - p.2)
    · have hmem' : (t - p.1, -(y - p.2)) ∉ Q := fun h => hmem ⟨h.1, ⟨by linarith [h.2.2], by linarith [h.2.1]⟩⟩
      dsimp only [z_loc]
      rw [Set.indicator_of_notMem hmem', Set.indicator_of_notMem hmem]
  -- On `U₀ := Ioo (t₀ - δ/2) (t₁ + δ/2) ×ˢ Ioo (-7/4) (7/4)`, `zη t y = ∫ p, K p * z (t - p.1) (y - p.2)`
  set U₀ : Set (ℝ × ℝ) := Ioo (t₀ - δ / 2) (t₁ + δ / 2) ×ˢ Ioo (-(7 / 4)) (7 / 4)
  have hzη_eq : ∀ q ∈ U₀, zη q.1 q.2 = ∫ p : ℝ × ℝ, K p * z (q.1 - p.1) (q.2 - p.2) := by
    intro q hq
    show convolution K z_loc (ContinuousLinearMap.lsmul ℝ ℝ) volume q = _
    rw [convolution_def]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    by_cases hp : p ∈ ball (0 : ℝ × ℝ) η
    · have hp_norm : ‖p‖ < η := by simpa [mem_ball_zero_iff] using hp
      have hp1 : |p.1| < η := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_fst_le p) hp_norm
      have hp2 : |p.2| < η := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_snd_le p) hp_norm
      have hmem : q - p ∈ Q := by
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · change t₀ - δ ≤ q.1 - p.1; linarith [hq.1.1, (abs_lt.mp hp1).2, hη_δ]
        · change q.1 - p.1 ≤ t₁ + δ; linarith [hq.1.2, (abs_lt.mp hp1).1, hη_δ]
        · change -(31 / 16) ≤ q.2 - p.2; linarith [hq.2.1, (abs_lt.mp hp2).2, hη_32]
        · change q.2 - p.2 ≤ 31 / 16; linarith [hq.2.2, (abs_lt.mp hp2).1, hη_32]
      simp only [z_loc, Set.indicator_of_mem hmem, Function.uncurry, Prod.fst_sub, Prod.snd_sub]
    · rw [mem_ball_zero_iff, not_lt] at hp
      have hmax : η ≤ max |p.1| |p.2| := by simpa [Prod.norm_def, Real.norm_eq_abs] using hp
      dsimp only [K]
      rcases le_max_iff.mp hmax with h | h
      · rw [hK_zero p (Or.inl h), zero_mul, zero_mul]
      · rw [hK_zero p (Or.inr h), zero_mul, zero_mul]
  -- Evenness of `zη` on `U₀` gives `deriv (zη t) 0 = 0` for all `t ∈ Icc t₀ t₁`
  have hzη_even : ∀ t ∈ Icc t₀ t₁, ∀ y ∈ Ioo (-(7 / 4)) (7 / 4), zη t (-y) = zη t y := by
    intro t ht y hy
    have hq1 : (t, -y) ∈ U₀ := ⟨⟨by linarith [ht.1, hδ_pos], by linarith [ht.2, hδ_pos]⟩,
      ⟨by linarith [hy.2], by linarith [hy.1]⟩⟩
    have hq2 : (t, y) ∈ U₀ := ⟨⟨by linarith [ht.1, hδ_pos], by linarith [ht.2, hδ_pos]⟩, hy⟩
    rw [hzη_eq _ hq1, hzη_eq _ hq2]
    have hmp := measurePreserving_flipSnd.integral_comp' (g := fun p : ℝ × ℝ => K p * z (t - p.1) (-y - p.2))
    rw [← hmp]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only [K, flipSndEquiv_apply]
    by_cases hp : p ∈ ball (0 : ℝ × ℝ) η
    · have hp_norm : ‖p‖ < η := by simpa [mem_ball_zero_iff] using hp
      have hp1 : |p.1| < η := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_fst_le p) hp_norm
      have ht_m : t - p.1 ∈ Icc s₀ s₁ :=
        ⟨by linarith [ht.1, (abs_lt.mp hp1).2, hη_δ, hδ_lt_t₀], by linarith [ht.2, (abs_lt.mp hp1).1, hη_δ, hδ_lt_t₁]⟩
      rw [hK_even p, show -y - -p.2 = -(y - p.2) by ring, hz_even (t - p.1) ht_m (y - p.2)]
    · rw [mem_ball_zero_iff, not_lt] at hp
      have hmax : η ≤ max |p.1| |p.2| := by simpa [Prod.norm_def, Real.norm_eq_abs] using hp
      rcases le_max_iff.mp hmax with h | h
      · rw [hK_even p, hK_zero p (Or.inl h), zero_mul, zero_mul]
      · rw [hK_even p, hK_zero p (Or.inr h), zero_mul, zero_mul]
  -- Derivatives `∂_t zη`, `∂_x zη`, `∂_{xx} zη` on `Icc t₀ t₁ × Icc 0 (3/2)` via `mollify_derivs`
  have hderiv_zη : ∀ t ∈ Icc t₀ t₁, ∀ y ∈ Icc (0 : ℝ) (3 / 2),
      HasDerivAt (fun r => zη r y) (∫ p : ℝ × ℝ, K p * dTime z (t - p.1) (y - p.2)) t ∧
      HasDerivAt (zη t) (∫ p : ℝ × ℝ, K p * dSpace z (t - p.1) (y - p.2)) y ∧
      HasDerivAt (deriv (zη t)) (∫ p : ℝ × ℝ, K p * dSpace2 z (t - p.1) (y - p.2)) y :=
    mollify_derivs hδ_pos hη hη_δ hη_32 hQ_sub hQ_subC hz_cont hdz_cont hd2z_cont hdtz_cont
      hdz_has hd2z_has hdtz_has hzη_eq
  -- Define shifted cut `ζη(t) := ζ(t) - 2η`, shifted envelopes `Hσ := H + σ`, `Fσ := Finf + σ`, and PDE forcing `Gη`
  let ζη : ℝ → ℝ := fun t => ζ t - 2 * η
  let Hσ : ℝ → ℝ := fun t => H t + σ
  let Fσ : ℝ → ℝ := fun t => Finf t + σ
  let Gη : ℝ → ℝ → ℝ := fun t y =>
    deriv (fun r => zη r y) t - d * deriv (deriv (zη t)) y + A t * y * deriv (zη t) y - ε t * zη t y
  -- Verify `derivWithin` invariance on `Icc t₀ t₁`
  have hdw_eq : ∀ (f : ℝ → ℝ), ContDiffOn ℝ 1 f (Icc s₀ s₁) → ∀ t ∈ Icc t₀ t₁,
      derivWithin f (Icc t₀ t₁) t = derivWithin f (Icc s₀ s₁) t := fun f hf t ht => by
    have h1 := ((hf.differentiableOn one_ne_zero t (hsubI ht)).hasDerivWithinAt).hasDerivAt
      (Icc_mem_nhds (lt_of_lt_of_le hs₀t₀ ht.1) (lt_of_le_of_lt ht.2 ht₁s₁))
    rw [h1.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc ht₀t₁ t ht)]
  have hζ_sub_dw : ∀ t ∈ Icc t₀ t₁, derivWithin ζη (Icc t₀ t₁) t = derivWithin ζ (Icc s₀ s₁) t := fun t ht => by
    have h1 : HasDerivWithinAt ζ (derivWithin ζ (Icc s₀ s₁) t) (Icc t₀ t₁) t :=
      ((hζ_C1.differentiableOn one_ne_zero t (hsubI ht)).hasDerivWithinAt).mono hsubI
    exact (h1.sub_const (2 * η)).derivWithin (uniqueDiffOn_Icc ht₀t₁ t ht)
  have hHσ_dw : ∀ t ∈ Icc t₀ t₁, derivWithin Hσ (Icc t₀ t₁) t = derivWithin H (Icc s₀ s₁) t := fun t ht => by
    have h1 : HasDerivWithinAt H (derivWithin H (Icc s₀ s₁) t) (Icc t₀ t₁) t :=
      ((hH_C1.differentiableOn one_ne_zero t (hsubI ht)).hasDerivWithinAt).mono hsubI
    exact (h1.add_const σ).derivWithin (uniqueDiffOn_Icc ht₀t₁ t ht)
  have hFσ_dw : ∀ t ∈ Icc t₀ t₁, derivWithin Fσ (Icc t₀ t₁) t = derivWithin Finf (Icc s₀ s₁) t := fun t ht => by
    have h1 : HasDerivWithinAt Finf (derivWithin Finf (Icc s₀ s₁) t) (Icc t₀ t₁) t :=
      ((hF_C1.differentiableOn one_ne_zero t (hsubI ht)).hasDerivWithinAt).mono hsubI
    exact (h1.add_const σ).derivWithin (uniqueDiffOn_Icc ht₀t₁ t ht)
  -- Apply `coldgradv5_lift_smooth_to_analytic hGrad_inst` to `zη` on `[t₀, t₁]` with `ζη`, `Hσ`, `Fσ`!
  have hGrad_zη := coldgradv5_lift_smooth_to_analytic hGrad_inst hk ha₀ t₀ t₁ a ζη A ε Hσ zη Gη ht₀t₁
    hzη_cd hzη_cs hzη_even_all (ha_C1.mono hsubI) ((hζ_C1.mono hsubI).sub contDiffOn_const)
    ((hH_C1.mono hsubI).add contDiffOn_const) (hA_cont.mono hsubI) (hε_cont.mono hsubI)
    (fun t ht => by
      have hc := hcoeff t (hsubI ht)
      rw [hdw_eq a ha_C1 t ht, hζ_sub_dw t ht]
      exact ⟨hc.1, by linarith [hc.2.1, hη_32], by linarith [hc.2.2.1, hη], by linarith [hc.2.2.2.1, hσ_pos],
        hc.2.2.2.2.2.1⟩)
    (fun t _ y _ => by dsimp only [Gη]; ring)
    (fun t ht => by
      constructor
      · have hdx0 := (hderiv_zη t ht 0 ⟨le_rfl, by norm_num⟩).2.1
        have hcomp := (hdx0.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Ioo_mem_nhds (by norm_num : -(7 / 4 : ℝ) < 0) (by norm_num : (0 : ℝ) < 7 / 4))
            fun r hr => (hzη_even t ht r hr).symm)
        have hu := hcomp.unique hdx0
        rw [hdx0.deriv]; linarith
      · have hc := hcoeff t (hsubI ht)
        have hζ_mem : ζη t ∈ Icc (0 : ℝ) (3 / 2) := ⟨by linarith [hc.2.1, hη_32], by linarith [hc.2.2.1, hη]⟩
        have hclose : |deriv (zη t) (ζη t) - dSpace z t (ζη t)| ≤ σ / 4 :=
          dSpace_mollify_close hδ_pos hη hη_δ hη_32 hσ_pos hQ_subC hdz_cont ht hζ_mem
            (hderiv_zη t ht (ζη t) hζ_mem).2.1
            fun p hp => hdz_unif t ht (ζη t) ⟨by linarith [hζ_mem.1], by linarith [hζ_mem.2]⟩ p hp
        have h1 := hζ_unif t ht
        have h2 := hbdry t (hsubI ht)
        calc |deriv (zη t) (ζη t)|
            ≤ |dSpace z t (ζη t)| + σ / 4 := by linarith [abs_sub_abs_le_abs_sub (deriv (zη t) (ζη t)) (dSpace z t (ζη t))]
          _ ≤ |dSpace z t (ζ t)| + σ / 4 + σ / 4 := by linarith [abs_sub_abs_le_abs_sub (dSpace z t (ζη t)) (dSpace z t (ζ t))]
          _ ≤ H t + σ := by linarith [hσ_pos])
    Fσ ((hF_C1.mono hsubI).add contDiffOn_const)
    (fun t ht => by
      have hc := hcoeff t (hsubI ht)
      refine ⟨by linarith [hc.2.2.2.2.1, hσ_pos], ?_, ?_⟩
      · rw [hHσ_dw t ht, hFσ_dw t ht]
        have h1 : |derivWithin H (Icc s₀ s₁) t / Hσ t| ≤ |derivWithin H (Icc s₀ s₁) t / H t| := by
          rw [abs_div, abs_div, abs_of_pos (by linarith [hc.2.2.2.1, hσ_pos] : 0 < Hσ t), abs_of_pos hc.2.2.2.1]
          exact div_le_div_of_nonneg_left (abs_nonneg _) hc.2.2.2.1 (by linarith [hσ_pos] : H t ≤ Hσ t)
        have h2 : |derivWithin Finf (Icc s₀ s₁) t / Fσ t| ≤ |derivWithin Finf (Icc s₀ s₁) t / Finf t| := by
          rw [abs_div, abs_div, abs_of_pos (by linarith [hc.2.2.2.2.1, hσ_pos] : 0 < Fσ t), abs_of_pos hc.2.2.2.2.1]
          exact div_le_div_of_nonneg_left (abs_nonneg _) hc.2.2.2.2.1 (by linarith [hσ_pos] : Finf t ≤ Fσ t)
        linarith [hc.2.2.2.2.2.2.2]
      · intro y hy
        have hy_mem : y ∈ Icc (0 : ℝ) (3 / 2) := ⟨hy.1, hy.2.trans (by linarith [hc.2.2.1, hη])⟩
        obtain ⟨hdt, hdx, hd2x⟩ := hderiv_zη t ht y hy_mem
        have hz_eq : zη t y = ∫ p : ℝ × ℝ, K p * z (t - p.1) (y - p.2) :=
          hzη_eq (t, y) ⟨⟨by linarith [ht.1, hδ_pos], by linarith [ht.2, hδ_pos]⟩,
            ⟨by linarith [hy_mem.1], by linarith [hy_mem.2]⟩⟩
        have hGη_int : Gη t y = ∫ p : ℝ × ℝ, K p *
            (G (t - p.1) (y - p.2) + (A t * y - A (t - p.1) * (y - p.2)) * dSpace z (t - p.1) (y - p.2) -
              (ε t - ε (t - p.1)) * z (t - p.1) (y - p.2)) :=
          mollify_pde_residual_int hδ_pos hη hη_δ hη_32 hQ_sub hQ_subC hz_cont hdz_cont hd2z_cont hdtz_cont
            hpde ht hy_mem hdt hdx hd2x hz_eq
        -- Multiply `|Gη t y|` by `exp(-(a t * y^2 / (2 k)))` and bound pointwise inside `ball 0 η`
        have hm_pos : 0 < Real.exp (-(a t * y ^ 2 / (2 * k))) := Real.exp_pos _
        have hm_le1 : Real.exp (-(a t * y ^ 2 / (2 * k))) ≤ 1 := by
          have ha_t : 0 ≤ a t := by linarith [hc.1, ha₀]
          exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
        rw [hGη_int, ← abs_of_pos hm_pos, ← abs_mul, ← integral_const_mul]
        have hrew_int : (fun p : ℝ × ℝ => Real.exp (-(a t * y ^ 2 / (2 * k))) * (K p *
            (G (t - p.1) (y - p.2) + (A t * y - A (t - p.1) * (y - p.2)) * dSpace z (t - p.1) (y - p.2) -
              (ε t - ε (t - p.1)) * z (t - p.1) (y - p.2)))) =
            fun p : ℝ × ℝ => K p * (Real.exp (-(a t * y ^ 2 / (2 * k))) *
            (G (t - p.1) (y - p.2) + (A t * y - A (t - p.1) * (y - p.2)) * dSpace z (t - p.1) (y - p.2) -
              (ε t - ε (t - p.1)) * z (t - p.1) (y - p.2))) := by funext p; ring
        rw [hrew_int]
        refine abs_mollify_le_const hη (by linarith [hc.2.2.2.2.1, hσ_pos]) fun p hp => ?_
        have hp_norm : ‖p‖ < η := by simpa [mem_ball_zero_iff] using hp
        have hp1 : |p.1| < η := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_fst_le p) hp_norm
        have hp2 : |p.2| < η := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_snd_le p) hp_norm
        have hq_mem : (t - p.1, y - p.2) ∈ Q :=
          ⟨⟨by linarith [ht.1, (abs_lt.mp hp1).2, hη_δ], by linarith [ht.2, (abs_lt.mp hp1).1, hη_δ]⟩,
           ⟨by linarith [hy_mem.1, (abs_lt.mp hp2).2, hη_32], by linarith [hy_mem.2, (abs_lt.mp hp2).1, hη_32]⟩⟩
        have htm_cc : t - p.1 ∈ Icc s₀ s₁ := (hQ_subC hq_mem).1
        -- Check `|y - p.2| ≤ ζ (t - p.1)` using `|ζ'| ≤ 1/2` and `y ≤ ζ t - 2η`
        have hζ_lip : |ζ (t - p.1) - ζ t| ≤ (1 / 2) * |p.1| := by
          have hmv := (convex_Icc s₀ s₁).norm_image_sub_le_of_norm_hasDerivWithin_le
            (f := ζ) (f' := derivWithin ζ (Icc s₀ s₁)) (C := 1 / 2)
            (fun r hr => (hζ_C1.differentiableOn one_ne_zero r hr).hasDerivWithinAt)
            (fun r hr => by rw [Real.norm_eq_abs]; exact (hcoeff r hr).2.2.2.2.2.2.1)
            (hsubI ht) htm_cc
          simpa [Real.norm_eq_abs] using hmv
        have hy_in_ζ : |y - p.2| ≤ ζ (t - p.1) := by
          have h1 : y - p.2 ≤ ζ (t - p.1) := by linarith [hy.2, (abs_lt.mp hp2).1, (abs_le.mp hζ_lip).1, (abs_lt.mp hp1).2, hη]
          have h2 : -(y - p.2) ≤ ζ (t - p.1) := by
            have hζ_m := (hcoeff (t - p.1) htm_cc).2.1
            linarith [hy.1, (abs_lt.mp hp2).2, hη_32, hζ_m]
          exact abs_le.mpr ⟨by linarith, h1⟩
        have hG_p : Real.exp (-(a (t - p.1) * (y - p.2) ^ 2 / (2 * k))) * |G (t - p.1) (y - p.2)| ≤ Finf (t - p.1) := by
          have hGe : |G (t - p.1) (y - p.2)| = |G (t - p.1) (|y - p.2|)| := by
            rcases le_or_gt 0 (y - p.2) with hnn | hneg
            · rw [abs_of_nonneg hnn]
            · rw [abs_of_neg hneg, hG_even (t - p.1) (hQ_sub hq_mem).1 (y - p.2) (hQ_sub hq_mem).2]
          rw [hGe, ← sq_abs (y - p.2)]
          exact hG_bd (t - p.1) htm_cc |y - p.2| ⟨abs_nonneg _, hy_in_ζ⟩
        have hG_term : Real.exp (-(a t * y ^ 2 / (2 * k))) * |G (t - p.1) (y - p.2)| ≤ Finf t + σ / 2 := by
          have hfac : Real.exp (-(a t * y ^ 2 / (2 * k))) =
              Real.exp (-(a t * y ^ 2 / (2 * k)) + a (t - p.1) * (y - p.2) ^ 2 / (2 * k)) *
              Real.exp (-(a (t - p.1) * (y - p.2) ^ 2 / (2 * k))) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hfac, mul_assoc]
          have h1 := mul_le_mul_of_nonneg_left hG_p
            (Real.exp_pos (-(a t * y ^ 2 / (2 * k)) + a (t - p.1) * (y - p.2) ^ 2 / (2 * k))).le
          linarith [hF_unif t ht y hy_mem p hp]
        have hcomm_term : |A t * y - A (t - p.1) * (y - p.2)| * |dSpace z (t - p.1) (y - p.2)| +
            |ε t - ε (t - p.1)| * |z (t - p.1) (y - p.2)| ≤ σ / 2 := by
          have hz_b : |z (t - p.1) (y - p.2)| ≤ max Mz 0 :=
            (by simpa [Real.norm_eq_abs] using hMz _ hq_mem : |z (t - p.1) (y - p.2)| ≤ Mz).trans (le_max_left _ _)
          have hdz_b : |dSpace z (t - p.1) (y - p.2)| ≤ max Mdz 0 :=
            (by simpa [Real.norm_eq_abs] using hMdz _ hq_mem : |dSpace z (t - p.1) (y - p.2)| ≤ Mdz).trans (le_max_left _ _)
          have h1 := mul_le_mul_of_nonneg_left hdz_b (abs_nonneg (A t * y - A (t - p.1) * (y - p.2)))
          have h2 := mul_le_mul_of_nonneg_left hz_b (abs_nonneg (ε t - ε (t - p.1)))
          linarith [hAε_unif t ht y hy_mem p hp]
        rw [abs_mul, abs_of_pos hm_pos]
        have htri : |G (t - p.1) (y - p.2) + (A t * y - A (t - p.1) * (y - p.2)) * dSpace z (t - p.1) (y - p.2) -
            (ε t - ε (t - p.1)) * z (t - p.1) (y - p.2)| ≤
            |G (t - p.1) (y - p.2)| + (|A t * y - A (t - p.1) * (y - p.2)| * |dSpace z (t - p.1) (y - p.2)| +
              |ε t - ε (t - p.1)| * |z (t - p.1) (y - p.2)|) := by
          calc |G (t - p.1) (y - p.2) + (A t * y - A (t - p.1) * (y - p.2)) * dSpace z (t - p.1) (y - p.2) -
                (ε t - ε (t - p.1)) * z (t - p.1) (y - p.2)|
              ≤ |G (t - p.1) (y - p.2) + (A t * y - A (t - p.1) * (y - p.2)) * dSpace z (t - p.1) (y - p.2)| +
                |(ε t - ε (t - p.1)) * z (t - p.1) (y - p.2)| := abs_sub _ _
            _ ≤ (|G (t - p.1) (y - p.2)| + |(A t * y - A (t - p.1) * (y - p.2)) * dSpace z (t - p.1) (y - p.2)|) +
                |(ε t - ε (t - p.1)) * z (t - p.1) (y - p.2)| := by linarith [abs_add_le (G (t - p.1) (y - p.2)) ((A t * y - A (t - p.1) * (y - p.2)) * dSpace z (t - p.1) (y - p.2))]
            _ = _ := by rw [abs_mul, abs_mul]; ring
        have hmul := mul_le_mul_of_nonneg_left htri hm_pos.le
        have h2 : Real.exp (-(a t * y ^ 2 / (2 * k))) *
            (|A t * y - A (t - p.1) * (y - p.2)| * |dSpace z (t - p.1) (y - p.2)| +
              |ε t - ε (t - p.1)| * |z (t - p.1) (y - p.2)|) ≤ σ / 2 :=
          (mul_le_of_le_one_left (by positivity) hm_le1).trans hcomm_term
        linarith)
    s hs
  -- Extract pointwise bound at `(s, x)` (note `x ∈ Icc 0 (ζη s)` since `2 η < ζ s - x`!)
  have hx_in_ζη : x ∈ Icc 0 (ζη s) := ⟨hx.1, by dsimp only [ζη]; linarith⟩
  have hpt_zη : Real.exp (-(a s * x ^ 2 / (2 * k))) * |deriv (zη s) x| ≤
      coldSupNorm (a s) k (ζη s) (deriv (zη s)) := by
    unfold coldSupNorm
    have hcont_x : ContinuousOn (fun y => Real.exp (-(a s * y ^ 2 / (2 * k))) * |deriv (zη s) y|) (Icc 0 (ζη s)) := by
      have hcd1 : ContDiff ℝ 1 (zη s) :=
        (hzη_cd.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
      have hcd_d : Continuous (deriv (zη s)) := by
        have heq : deriv (zη s) = fun y => fderiv ℝ (zη s) y 1 := funext fun y =>
          ((hcd1.differentiable (by simp)).differentiableAt (x := y)).hasFDerivAt.hasDerivAt.deriv
        rw [heq]
        exact (hcd1.continuous_fderiv (by simp)).clm_apply continuous_const
      exact ((Real.continuous_exp.comp (by fun_prop)).mul (continuous_abs.comp hcd_d)).continuousOn
    exact le_csSup (isCompact_Icc.image_of_continuousOn hcont_x).bddAbove ⟨x, hx_in_ζη, rfl⟩
  -- Compare `|dSpace z s x|` with `|deriv (zη s) x|`
  have hx_mem32 : x ∈ Icc (0 : ℝ) (3 / 2) := ⟨hx.1, hx.2.le.trans (hcoeff s (hsubI hs)).2.2.1⟩
  have hdx_s : |deriv (zη s) x - dSpace z s x| ≤ σ / 4 :=
    dSpace_mollify_close hδ_pos hη hη_δ hη_32 hσ_pos hQ_subC hdz_cont hs hx_mem32
      (hderiv_zη s hs x hx_mem32).2.1
      fun p hp => hdz_unif s hs x ⟨by linarith [hx_mem32.1], by linarith [hx_mem32.2]⟩ p hp
  have hm_sx_le1 : Real.exp (-(a s * x ^ 2 / (2 * k))) ≤ 1 := by
    have ha_s : 0 ≤ a s := by linarith [(hcoeff s (hsubI hs)).1, ha₀]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hLHS_le : LHS ≤ coldSupNorm (a s) k (ζη s) (deriv (zη s)) + σ := by
    have h1 : |dSpace z s x| ≤ |deriv (zη s) x| + σ / 4 := by
      linarith [abs_sub_abs_le_abs_sub (dSpace z s x) (deriv (zη s) x), abs_sub_comm (deriv (zη s) x) (dSpace z s x)]
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(a s * x ^ 2 / (2 * k)))).le
    have h3 : Real.exp (-(a s * x ^ 2 / (2 * k))) * (σ / 4) ≤ σ / 4 := mul_le_of_le_one_left (by positivity) hm_sx_le1
    dsimp only [LHS]; linarith [hpt_zη]
  -- Compare `coldSupNorm (a t₀) k (ζη t₀) (deriv (zη t₀))` with `coldSupNorm (a t₀) k (ζ t₀) (dSpace z t₀)`
  have hinit_le : coldSupNorm (a t₀) k (ζη t₀) (deriv (zη t₀)) ≤
      coldSupNorm (a t₀) k (ζ t₀) (dSpace z t₀) + σ := by
    unfold coldSupNorm
    have hne : ((fun y => Real.exp (-(a t₀ * y ^ 2 / (2 * k))) * |deriv (zη t₀) y|) '' Icc 0 (ζη t₀)).Nonempty :=
      ⟨_, ⟨0, ⟨le_rfl, by linarith [(hcoeff t₀ (hsubI ⟨le_rfl, ht₀t₁.le⟩)).2.1, hη_32]⟩, rfl⟩⟩
    have hbdd_z : BddAbove ((fun y => Real.exp (-(a t₀ * y ^ 2 / (2 * k))) * |dSpace z t₀ y|) '' Icc 0 (ζ t₀)) := by
      have hmap_id : ContinuousOn (fun y : ℝ => (t₀, y)) (Icc 0 (ζ t₀)) :=
        continuousOn_const.prodMk continuousOn_id
      have hcz : ContinuousOn (fun y => Real.exp (-(a t₀ * y ^ 2 / (2 * k))) * |dSpace z t₀ y|) (Icc 0 (ζ t₀)) :=
        ((Real.continuous_exp.comp (by fun_prop)).continuousOn).mul
          (continuous_abs.comp_continuousOn (hdz_cont.comp hmap_id
            fun y hy => ⟨hsubI ⟨le_rfl, ht₀t₁.le⟩,
              ⟨show (-2 : ℝ) ≤ y by linarith [hy.1],
               show y ≤ 2 by linarith [hy.2, (hcoeff t₀ (hsubI ⟨le_rfl, ht₀t₁.le⟩)).2.2.1]⟩⟩))
      exact (isCompact_Icc.image_of_continuousOn hcz).bddAbove
    refine csSup_le hne ?_
    rintro _ ⟨y, hy, rfl⟩
    have hy_mem : y ∈ Icc (0 : ℝ) (3 / 2) :=
      ⟨hy.1, hy.2.trans (by linarith [(hcoeff t₀ (hsubI ⟨le_rfl, ht₀t₁.le⟩)).2.2.1, hη])⟩
    have hy_ζ : y ∈ Icc 0 (ζ t₀) := ⟨hy.1, hy.2.trans (by dsimp only [ζη]; linarith)⟩
    have hdx_t₀ : |deriv (zη t₀) y - dSpace z t₀ y| ≤ σ / 4 :=
      dSpace_mollify_close hδ_pos hη hη_δ hη_32 hσ_pos hQ_subC hdz_cont ⟨le_rfl, ht₀t₁.le⟩ hy_mem
        (hderiv_zη t₀ ⟨le_rfl, ht₀t₁.le⟩ y hy_mem).2.1
        fun p hp => hdz_unif t₀ ⟨le_rfl, ht₀t₁.le⟩ y ⟨by linarith [hy_mem.1], by linarith [hy_mem.2]⟩ p hp
    have hm_le1 : Real.exp (-(a t₀ * y ^ 2 / (2 * k))) ≤ 1 := by
      have ha_t0 : 0 ≤ a t₀ := by linarith [(hcoeff t₀ (hsubI ⟨le_rfl, ht₀t₁.le⟩)).1, ha₀]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have h1 : |deriv (zη t₀) y| ≤ |dSpace z t₀ y| + σ / 4 := by
      linarith [abs_sub_abs_le_abs_sub (deriv (zη t₀) y) (dSpace z t₀ y)]
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(a t₀ * y ^ 2 / (2 * k)))).le
    have h3 : Real.exp (-(a t₀ * y ^ 2 / (2 * k))) * (σ / 4) ≤ σ / 4 := mul_le_of_le_one_left (by positivity) hm_le1
    have h4 : Real.exp (-(a t₀ * y ^ 2 / (2 * k))) * |dSpace z t₀ y| ≤
        sSup ((fun y => Real.exp (-(a t₀ * y ^ 2 / (2 * k))) * |dSpace z t₀ y|) '' Icc 0 (ζ t₀)) :=
      le_csSup hbdd_z ⟨y, hy_ζ, rfl⟩
    linarith
  -- Assemble the `σ`-perturbation bound into `LHS ≤ RHS + ε₀`
  have hm_ζη_le1 : Real.exp (-(a s * (ζη s) ^ 2 / (2 * k))) ≤ 1 := by
    have ha_s : 0 ≤ a s := by linarith [(hcoeff s (hsubI hs)).1, ha₀]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hH_diff : Hσ s * Real.exp (-(a s * (ζη s) ^ 2 / (2 * k))) ≤
      H s * Real.exp (-(a s * (ζ s) ^ 2 / (2 * k))) + (1 + H s) * σ := by
    have h1 : Real.exp (-(a s * (ζη s) ^ 2 / (2 * k))) ≤ Real.exp (-(a s * (ζ s) ^ 2 / (2 * k))) + σ := by
      linarith [(abs_le.mp hexp_ζ).2]
    dsimp only [Hσ]
    have h2 : H s * Real.exp (-(a s * (ζη s) ^ 2 / (2 * k))) ≤
        H s * (Real.exp (-(a s * (ζ s) ^ 2 / (2 * k))) + σ) := mul_le_mul_of_nonneg_left h1 hHs_pos.le
    have h3 : σ * Real.exp (-(a s * (ζη s) ^ 2 / (2 * k))) ≤ σ := mul_le_of_le_one_right hσ_pos.le hm_ζη_le1
    linarith
  have hterm1 : N.eval (a s) * (Fσ s + Hσ s * Real.exp (-(a s * (ζη s) ^ 2 / (2 * k)))) ≤
      N.eval (a s) * (Finf s + H s * Real.exp (-(a s * (ζ s) ^ 2 / (2 * k)))) + N.eval (a s) * (2 + H s) * σ := by
    dsimp only [Fσ]
    have := mul_le_mul_of_nonneg_left (show Finf s + σ + Hσ s * Real.exp (-(a s * (ζη s) ^ 2 / (2 * k))) ≤
      Finf s + H s * Real.exp (-(a s * (ζ s) ^ 2 / (2 * k))) + (2 + H s) * σ by linarith) hNas_pos.le
    linarith
  have hterm2 : N.eval (a t₀) * Real.exp (-(c * ∫ σ' in t₀..s, a σ')) *
        coldSupNorm (a t₀) k (ζη t₀) (deriv (zη t₀)) ≤
      N.eval (a t₀) * Real.exp (-(c * ∫ σ' in t₀..s, a σ')) *
        coldSupNorm (a t₀) k (ζ t₀) (dSpace z t₀) +
      N.eval (a t₀) * Real.exp (-(c * ∫ σ' in t₀..s, a σ')) * σ := by
    have := mul_le_mul_of_nonneg_left hinit_le (mul_pos hNat₀_pos hCexp_pos).le
    linarith
  have hσ_tot : σ + N.eval (a s) * (2 + H s) * σ +
      N.eval (a t₀) * Real.exp (-(c * ∫ σ' in t₀..s, a σ')) * σ ≤ ε₀ := by
    have heq : σ + N.eval (a s) * (2 + H s) * σ +
        N.eval (a t₀) * Real.exp (-(c * ∫ σ' in t₀..s, a σ')) * σ = Ctot * σ := by
      dsimp only [Ctot]; ring
    rw [heq]
    have : Ctot * σ = ε₀ / 4 := by dsimp only [σ]; field_simp [hCtot_pos.ne']
    linarith
  dsimp only [RHS]
  linarith [hLHS_le, hGrad_zη, hterm1, hterm2, hσ_tot]

set_option maxHeartbeats 800000 in
/-- Full even-mollification bridge: extends `coldgradv5_sup_interior_even` to the entire closed
region `{(s, x) : s ∈ [s₀, s₁], x ∈ [0, ζ(s)]}` using joint continuity of `dSpace z` up to `s₀, s₁`. -/
theorem coldgradv5_of_classical_even
    (hGrad : coldgradv5_theorem_statement')
    {d k γ M : ℝ} (hd : 0 < d) (hdk : d ≤ k) (hγ : 0 < γ) (hM : 0 ≤ M) :
    ∃ (a₀ c : ℝ) (N : PosPoly), 1 ≤ a₀ ∧ 0 < c ∧
      ∀ (s₀ s₁ : ℝ) (a ζ A ε H Finf : ℝ → ℝ) (z G : ℝ → ℝ → ℝ),
        s₀ < s₁ →
        ContDiffOn ℝ 1 a (Icc s₀ s₁) →
        ContDiffOn ℝ 1 ζ (Icc s₀ s₁) →
        ContDiffOn ℝ 1 H (Icc s₀ s₁) →
        ContDiffOn ℝ 1 Finf (Icc s₀ s₁) →
        ContinuousOn A (Icc s₀ s₁) →
        ContinuousOn ε (Icc s₀ s₁) →
        (∀ s ∈ Icc s₀ s₁, a₀ ≤ a s ∧ 5 / 8 ≤ ζ s ∧ ζ s ≤ 3 / 2 ∧ 0 < H s ∧ 0 < Finf s ∧
          |A s - a s| + |ε s| + |derivWithin a (Icc s₀ s₁) s| +
            |derivWithin ζ (Icc s₀ s₁) s| ≤ (a s) ^ M * Real.exp (-(γ * a s)) ∧
          |derivWithin ζ (Icc s₀ s₁) s| ≤ 1 / 2 ∧
          |derivWithin H (Icc s₀ s₁) s / H s| + |derivWithin Finf (Icc s₀ s₁) s / Finf s| ≤
            (a s) ^ M * Real.exp (-(γ * a s))) →
        (∀ t ∈ Icc s₀ s₁, ∀ x, z t (-x) = z t x) →
        ContinuousOn (Function.uncurry z) (Icc s₀ s₁ ×ˢ Icc (-2) 2) →
        ContinuousOn (Function.uncurry (dSpace z)) (Icc s₀ s₁ ×ˢ Icc (-2) 2) →
        ContinuousOn (Function.uncurry (dSpace2 z)) (Ioo s₀ s₁ ×ˢ Ioo (-2) 2) →
        ContinuousOn (Function.uncurry (dTime z)) (Ioo s₀ s₁ ×ˢ Ioo (-2) 2) →
        (∀ t ∈ Icc s₀ s₁, ∀ x ∈ Ioo (-2) 2, HasDerivAt (z t) (dSpace z t x) x) →
        (∀ t ∈ Ioo s₀ s₁, ∀ x ∈ Ioo (-2) 2, HasDerivAt (dSpace z t) (dSpace2 z t x) x) →
        (∀ t ∈ Ioo s₀ s₁, ∀ x ∈ Ioo (-2) 2, HasDerivAt (fun r => z r x) (dTime z t x) t) →
        (∀ t ∈ Ioo s₀ s₁, ∀ x ∈ Ioo (-2) 2,
          dTime z t x = d * dSpace2 z t x - A t * x * dSpace z t x + ε t * z t x + G t x) →
        (∀ t ∈ Icc s₀ s₁, |dSpace z t (ζ t)| ≤ H t) →
        (∀ t ∈ Icc s₀ s₁, ∀ x ∈ Icc 0 (ζ t),
          Real.exp (-(a t * x ^ 2 / (2 * k))) * |G t x| ≤ Finf t) →
        ∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc 0 (ζ s),
          Real.exp (-(a s * x ^ 2 / (2 * k))) * |dSpace z s x| ≤
            N.eval (a s) * (Finf s + H s * Real.exp (-(a s * (ζ s) ^ 2 / (2 * k)))) +
            N.eval (a s₀) * Real.exp (-(c * ∫ σ in s₀..s, a σ)) *
              coldSupNorm (a s₀) k (ζ s₀) (dSpace z s₀) := by
  obtain ⟨a₀, c, N, ha₀, hc, hG⟩ := hGrad d k γ M hd hdk hγ hM
  have hk : 0 < k := lt_of_lt_of_le hd hdk
  refine ⟨a₀, c, N, ha₀, hc, fun s₀ s₁ a ζ A ε H Finf z G hs₀₁ ha_C1 hζ_C1 hH_C1 hF_C1
    hA_cont hε_cont hcoeff hz_even hz_cont hdz_cont hd2z_cont hdtz_cont hdz_has hd2z_has
    hdtz_has hpde hbdry hG_bd => ?_⟩
  -- Step 1: Interior time `s ∈ Ioo s₀ s₁`, interior space `x ∈ Ico 0 (ζ s)` by letting `t₀ ↓ s₀`
  have h_open : ∀ s ∈ Ioo s₀ s₁, ∀ x ∈ Ico 0 (ζ s),
      Real.exp (-(a s * x ^ 2 / (2 * k))) * |dSpace z s x| ≤
        N.eval (a s) * (Finf s + H s * Real.exp (-(a s * (ζ s) ^ 2 / (2 * k)))) +
        N.eval (a s₀) * Real.exp (-(c * ∫ σ in s₀..s, a σ)) *
          coldSupNorm (a s₀) k (ζ s₀) (dSpace z s₀) := by
    intro s hs x hx
    -- Pick fixed `t₁ := (s + s₁) / 2 ∈ (s, s₁)` and let `t₀ := s₀ + δ ↓ s₀`
    let t₁ := (s + s₁) / 2
    have hst₁ : s < t₁ := by dsimp only [t₁]; linarith [hs.2]
    have ht₁s₁ : t₁ < s₁ := by dsimp only [t₁]; linarith [hs.2]
    -- Show `coldSupNorm (a t) k (ζ t) (dSpace z t) → coldSupNorm (a s₀) k (ζ s₀) (dSpace z s₀)` (limsup) as `t → s₀⁺`
    have hcs_limsup : ∀ ε₁ > 0, ∃ δ₁ > 0, ∀ t ∈ Icc s₀ s₁, t - s₀ < δ₁ →
        coldSupNorm (a t) k (ζ t) (dSpace z t) ≤ coldSupNorm (a s₀) k (ζ s₀) (dSpace z s₀) + ε₁ := by
      intro ε₁ hε₁
      let φ : ℝ × ℝ → ℝ := fun p => Real.exp (-(a p.1 * p.2 ^ 2 / (2 * k))) * |dSpace z p.1 p.2|
      have hφ_cont : ContinuousOn φ (Icc s₀ s₁ ×ˢ Icc (-2) 2) :=
        (Real.continuous_exp.comp_continuousOn
          (((ha_C1.continuousOn.comp continuousOn_fst (fun _ (hp : _ ∈ Icc s₀ s₁ ×ˢ Icc (-2) 2) => hp.1)).mul
            (continuousOn_snd.pow 2)).div_const (2 * k)).neg).mul
          (continuous_abs.comp_continuousOn hdz_cont)
      have hφ_uc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hφ_cont
      rw [Metric.uniformContinuousOn_iff] at hφ_uc
      obtain ⟨r₁, hr₁, hφ_mod⟩ := hφ_uc ε₁ hε₁
      have hζ_c := Metric.continuousWithinAt_iff.mp (hζ_C1.continuousOn s₀ ⟨le_rfl, hs₀₁.le⟩) r₁ hr₁
      obtain ⟨r₂, hr₂, hζ_mod⟩ := hζ_c
      refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun t ht hdt => ?_⟩
      unfold coldSupNorm
      have hne : ((fun y => Real.exp (-(a t * y ^ 2 / (2 * k))) * |dSpace z t y|) '' Icc 0 (ζ t)).Nonempty :=
        ⟨_, ⟨0, ⟨le_rfl, by linarith [(hcoeff t ht).2.1]⟩, rfl⟩⟩
      have hbdd0 : BddAbove ((fun y => Real.exp (-(a s₀ * y ^ 2 / (2 * k))) * |dSpace z s₀ y|) '' Icc 0 (ζ s₀)) := by
        have hcz : ContinuousOn (fun y => φ (s₀, y)) (Icc 0 (ζ s₀)) :=
          hφ_cont.comp (continuousOn_const.prodMk continuousOn_id) fun y hy =>
            ⟨⟨le_rfl, hs₀₁.le⟩, ⟨by linarith [hy.1], by linarith [hy.2, (hcoeff s₀ ⟨le_rfl, hs₀₁.le⟩).2.2.1]⟩⟩
        exact (isCompact_Icc.image_of_continuousOn hcz).bddAbove
      refine csSup_le hne ?_
      rintro _ ⟨y, hy, rfl⟩
      set y₀ := min y (ζ s₀)
      have hy₀_in : y₀ ∈ Icc 0 (ζ s₀) :=
        ⟨le_min hy.1 (by linarith [(hcoeff s₀ ⟨le_rfl, hs₀₁.le⟩).2.1]), min_le_right _ _⟩
      have hdt_r1 : dist t s₀ < r₁ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
        exact lt_of_lt_of_le hdt (min_le_left _ _)
      have hdt_r2 : dist t s₀ < r₂ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
        exact lt_of_lt_of_le hdt (min_le_right _ _)
      have hζ_close : |ζ t - ζ s₀| < r₁ := by simpa [Real.dist_eq] using hζ_mod ht hdt_r2
      have hdy : |y - y₀| < r₁ := by
        rcases le_or_gt y (ζ s₀) with hle | hgt
        · rw [show y₀ = y from min_eq_left hle, sub_self, abs_zero]; exact hr₁
        · rw [show y₀ = ζ s₀ from min_eq_right hgt.le, abs_of_pos (sub_pos.mpr hgt)]
          linarith [hy.2, (abs_lt.mp hζ_close).2]
      have hdist : dist (t, y) (s₀, y₀) < r₁ := by
        rw [Prod.dist_eq, max_lt_iff]; exact ⟨hdt_r1, by simpa [Real.dist_eq] using hdy⟩
      have hty_in : (t, y) ∈ Icc s₀ s₁ ×ˢ Icc (-2) 2 :=
        ⟨ht, ⟨by linarith [hy.1], by linarith [hy.2, (hcoeff t ht).2.2.1]⟩⟩
      have hs0_in : (s₀, y₀) ∈ Icc s₀ s₁ ×ˢ Icc (-2) 2 :=
        ⟨⟨le_rfl, hs₀₁.le⟩, ⟨by linarith [hy₀_in.1], by linarith [hy₀_in.2, (hcoeff s₀ ⟨le_rfl, hs₀₁.le⟩).2.2.1]⟩⟩
      have hφ_d : |φ (t, y) - φ (s₀, y₀)| < ε₁ := by simpa [Real.dist_eq] using hφ_mod _ hty_in _ hs0_in hdist
      have hle0 : φ (s₀, y₀) ≤ sSup ((fun y => Real.exp (-(a s₀ * y ^ 2 / (2 * k))) * |dSpace z s₀ y|) '' Icc 0 (ζ s₀)) :=
        le_csSup hbdd0 ⟨y₀, hy₀_in, rfl⟩
      exact le_of_lt (by linarith [(abs_lt.mp hφ_d).2, hle0])
    -- Now let `t₀ ↓ s₀` using continuity of `t ↦ N.eval (a t) * exp(-c ∫_t^s a)`!
    let coeffFn : ℝ → ℝ := fun t => N.eval (a t) * Real.exp (-(c * ∫ σ in t..s, a σ))
    have hcoeff_cont : ContinuousOn coeffFn (Icc s₀ s₁) := by
      have ha_c := ha_C1.continuousOn
      have hN_c : ContinuousOn (fun t => N.eval (a t)) (Icc s₀ s₁) := N.continuous_eval.comp_continuousOn ha_c
      have hint_c : ContinuousOn (fun t => ∫ σ in t..s, a σ) (Icc s₀ s₁) := by
        have h1 : ∀ t ∈ Icc s₀ s₁, (∫ σ in t..s, a σ) = (∫ σ in s₀..s, a σ) - ∫ σ in s₀..t, a σ := fun t ht => by
          have hi1 : IntervalIntegrable a volume s₀ t :=
            (ha_c.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
          have hi2 : IntervalIntegrable a volume t s := by
            rcases le_or_gt t s with hts | hst
            · exact (ha_c.mono (Icc_subset_Icc ht.1 hs.2.le)).intervalIntegrable_of_Icc hts
            · exact ((ha_c.mono (Icc_subset_Icc hs.1.le ht.2)).intervalIntegrable_of_Icc hst.le).symm
          have := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
          linarith
        have hF_c : ContinuousOn (fun t => ∫ σ in s₀..t, a σ) (Icc s₀ s₁) := by
          simpa [uIcc_of_le hs₀₁.le] using
            intervalIntegral.continuousOn_primitive_interval' (ha_c.intervalIntegrable_of_Icc hs₀₁.le) left_mem_uIcc
        exact (continuousOn_const.sub hF_c).congr h1
      exact hN_c.mul (Real.continuous_exp.comp_continuousOn ((continuousOn_const.mul hint_c).neg))
    refine le_of_forall_pos_le_add fun ε₂ hε₂ => ?_
    have hM0_nn : 0 ≤ coldSupNorm (a s₀) k (ζ s₀) (dSpace z s₀) := by
      unfold coldSupNorm
      exact Real.sSup_nonneg fun _ ⟨_, _, hy⟩ => hy ▸ mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
    have hc0_pos : 0 < coeffFn s₀ :=
      mul_pos (N.eval_pos (by linarith [(hcoeff s₀ ⟨le_rfl, hs₀₁.le⟩).1, ha₀])) (Real.exp_pos _)
    set ε_c := min (ε₂ / (4 * (coldSupNorm (a s₀) k (ζ s₀) (dSpace z s₀) + 1))) (coeffFn s₀)
    have hε_c_pos : 0 < ε_c := lt_min (by positivity) hc0_pos
    obtain ⟨δ_c, hδ_c, hc_mod⟩ := Metric.continuousWithinAt_iff.mp (hcoeff_cont s₀ ⟨le_rfl, hs₀₁.le⟩) ε_c hε_c_pos
    set ε_s := ε₂ / (4 * (2 * coeffFn s₀))
    have hε_s_pos : 0 < ε_s := by positivity
    obtain ⟨δ_s, hδ_s, hs_mod⟩ := hcs_limsup ε_s hε_s_pos
    set t₀ := s₀ + min (min δ_c δ_s) (s - s₀) / 2
    have ht₀_gt : s₀ < t₀ := by
      have : 0 < min (min δ_c δ_s) (s - s₀) := lt_min (lt_min hδ_c hδ_s) (sub_pos.mpr hs.1)
      dsimp only [t₀]; linarith
    have ht₀_lt_s : t₀ < s := by
      have : min (min δ_c δ_s) (s - s₀) ≤ s - s₀ := min_le_right _ _
      have : 0 < s - s₀ := sub_pos.mpr hs.1
      dsimp only [t₀]; linarith
    have ht₀_in : t₀ ∈ Icc s₀ s₁ := ⟨ht₀_gt.le, ht₀_lt_s.le.trans hs.2.le⟩
    have hdt₀_c : dist t₀ s₀ < δ_c := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht₀_gt)]
      have h1 : min (min δ_c δ_s) (s - s₀) ≤ δ_c := (min_le_left _ _).trans (min_le_left _ _)
      dsimp only [t₀]; linarith
    have hdt₀_s : t₀ - s₀ < δ_s := by
      have h1 : min (min δ_c δ_s) (s - s₀) ≤ δ_s := (min_le_left _ _).trans (min_le_right _ _)
      dsimp only [t₀]; linarith
    have hstep := coldgradv5_sup_interior_even
      (fun s₀' s₁' a' ζ' A' ε' H' z' G' U' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
        (hG s₀' s₁' a' ζ' A' ε' H' z' G' U' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12).2)
      hk ha₀ ht₀_gt (lt_trans ht₀_lt_s hst₁) ht₁s₁
      ha_C1 hζ_C1 hH_C1 hF_C1 hA_cont hε_cont hcoeff hz_even hz_cont hdz_cont hd2z_cont hdtz_cont
      hdz_has hd2z_has hdtz_has hpde hbdry hG_bd s ⟨ht₀_lt_s.le, hst₁.le⟩ x hx
    have hcs_bd := hs_mod t₀ ht₀_in hdt₀_s
    have hc_bd : |coeffFn t₀ - coeffFn s₀| < ε_c := by simpa [Real.dist_eq] using hc_mod ht₀_in hdt₀_c
    have hct₀_le : coeffFn t₀ ≤ 2 * coeffFn s₀ := by linarith [(abs_lt.mp hc_bd).2, min_le_right (ε₂ / (4 * (coldSupNorm (a s₀) k (ζ s₀) (dSpace z s₀) + 1))) (coeffFn s₀)]
    have hct₀_nn : 0 ≤ coeffFn t₀ :=
      mul_nonneg (N.eval_nonneg (by linarith [(hcoeff t₀ ht₀_in).1, ha₀])) (Real.exp_pos _).le
    have hprod_le : coeffFn t₀ * coldSupNorm (a t₀) k (ζ t₀) (dSpace z t₀) ≤
        coeffFn s₀ * coldSupNorm (a s₀) k (ζ s₀) (dSpace z s₀) + ε₂ := by
      have h1 : coeffFn t₀ * coldSupNorm (a t₀) k (ζ t₀) (dSpace z t₀) ≤
          coeffFn t₀ * (coldSupNorm (a s₀) k (ζ s₀) (dSpace z s₀) + ε_s) :=
        mul_le_mul_of_nonneg_left hcs_bd hct₀_nn
      have h2 : coeffFn t₀ * ε_s ≤ ε₂ / 4 := by
        have := mul_le_mul_of_nonneg_right hct₀_le hε_s_pos.le
        have heq : 2 * coeffFn s₀ * ε_s = ε₂ / 4 := by dsimp only [ε_s]; field_simp [hc0_pos.ne']
        linarith
      have h3 : (coeffFn t₀ - coeffFn s₀) * coldSupNorm (a s₀) k (ζ s₀) (dSpace z s₀) ≤ ε₂ / 4 := by
        have h3a : coeffFn t₀ - coeffFn s₀ ≤ ε₂ / (4 * (coldSupNorm (a s₀) k (ζ s₀) (dSpace z s₀) + 1)) :=
          (abs_lt.mp hc_bd).2.le.trans (min_le_left _ _)
        have h3b := mul_le_mul_of_nonneg_right h3a hM0_nn
        have h3c : ε₂ / (4 * (coldSupNorm (a s₀) k (ζ s₀) (dSpace z s₀) + 1)) *
            coldSupNorm (a s₀) k (ζ s₀) (dSpace z s₀) ≤ ε₂ / 4 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [hε₂, hM0_nn]
        exact h3b.trans h3c
      linarith
    exact hstep.trans (by dsimp only [coeffFn] at hprod_le; linarith)
  -- Step 2: Extend from `x ∈ Ico 0 (ζ s)` to `x ∈ Icc 0 (ζ s)` for `s ∈ Ioo s₀ s₁` by continuity in `x`
  have h_open_t : ∀ s ∈ Ioo s₀ s₁, ∀ x ∈ Icc 0 (ζ s),
      Real.exp (-(a s * x ^ 2 / (2 * k))) * |dSpace z s x| ≤
        N.eval (a s) * (Finf s + H s * Real.exp (-(a s * (ζ s) ^ 2 / (2 * k)))) +
        N.eval (a s₀) * Real.exp (-(c * ∫ σ in s₀..s, a σ)) *
          coldSupNorm (a s₀) k (ζ s₀) (dSpace z s₀) := by
    intro s hs x hx
    rcases hx.2.eq_or_lt with rfl | hlt
    · -- `x = ζ s`: approximate by `y_n = ζ s - 1 / (n + 4) ↑ ζ s`
      have hζs_pos : 0 < ζ s := by linarith [(hcoeff s (Ioo_subset_Icc_self hs)).2.1]
      let g : ℝ → ℝ := fun y => Real.exp (-(a s * y ^ 2 / (2 * k))) * |dSpace z s y|
      have hg_cont : ContinuousOn g (Icc 0 (ζ s)) :=
        ((Real.continuous_exp.comp (by fun_prop)).continuousOn).mul
          (continuous_abs.comp_continuousOn (hdz_cont.comp (continuousOn_const.prodMk continuousOn_id)
            (fun y (hy : y ∈ Icc 0 (ζ s)) => ⟨Ioo_subset_Icc_self hs,
              ⟨show (-2 : ℝ) ≤ y by linarith [hy.1],
               show y ≤ 2 by linarith [hy.2, (hcoeff s (Ioo_subset_Icc_self hs)).2.2.1]⟩⟩)))
      have htend : Tendsto (fun n : ℕ => ζ s - ζ s / ((n : ℝ) + 2)) atTop (𝓝[Icc 0 (ζ s)] (ζ s)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ (Eventually.of_forall fun n => ?_)
        · have h1 : Tendsto (fun n : ℕ => ζ s / ((n : ℝ) + 2)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa using tendsto_const_nhds.sub h1
        · have hden : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          have hle : ζ s / ((n : ℝ) + 2) ≤ ζ s / 2 := div_le_div_of_nonneg_left hζs_pos.le (by norm_num) hden
          exact ⟨by linarith, by linarith [div_pos hζs_pos (by linarith : (0 : ℝ) < (n : ℝ) + 2)]⟩
      exact le_of_tendsto ((hg_cont (ζ s) ⟨hζs_pos.le, le_rfl⟩).tendsto.comp htend)
        (Eventually.of_forall fun n => h_open s hs _ ⟨by
          have hden : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          have hle : ζ s / ((n : ℝ) + 2) ≤ ζ s / 2 := div_le_div_of_nonneg_left hζs_pos.le (by norm_num) hden
          linarith, by linarith [div_pos hζs_pos (by linarith : (0 : ℝ) < (n : ℝ) + 2)]⟩)
    · exact h_open s hs x ⟨hx.1, hlt⟩
  -- Step 3: Extend from `s ∈ Ioo s₀ s₁` to `s ∈ Icc s₀ s₁` by continuity in `(s, x)` (with `s = s₀` or `s = s₁`)
  intro s hs x hx
  rcases hs.1.eq_or_lt with hs0 | hgt
  · -- `s = s₀` (limit from `s_n ↓ s₀`)
    rw [← hs0] at hx ⊢
    have hζs_pos : 0 < ζ s₀ := by linarith [(hcoeff s₀ ⟨le_rfl, hs₀₁.le⟩).2.1]
    have hRHS_cont : ContinuousOn (fun t =>
        N.eval (a t) * (Finf t + H t * Real.exp (-(a t * (ζ t) ^ 2 / (2 * k)))) +
        N.eval (a s₀) * Real.exp (-(c * ∫ σ in s₀..t, a σ)) *
          coldSupNorm (a s₀) k (ζ s₀) (dSpace z s₀)) (Icc s₀ s₁) := by
      have ha_c := ha_C1.continuousOn
      have hζ_c := hζ_C1.continuousOn
      have hI_c : ContinuousOn (fun t => ∫ σ in s₀..t, a σ) (Icc s₀ s₁) := by
        simpa [uIcc_of_le hs₀₁.le] using
          intervalIntegral.continuousOn_primitive_interval' (ha_c.intervalIntegrable_of_Icc hs₀₁.le) left_mem_uIcc
      exact ((N.continuous_eval.comp_continuousOn ha_c).mul
        (hF_C1.continuousOn.add (hH_C1.continuousOn.mul
          (Real.continuous_exp.comp_continuousOn (((ha_c.mul (hζ_c.pow 2)).div_const (2 * k)).neg))))).add
        ((continuousOn_const.mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hI_c).neg)).mul
          continuousOn_const)
    let sn : ℕ → ℝ := fun n => s₀ + (s₁ - s₀) / ((n : ℝ) + 2)
    let xn : ℕ → ℝ := fun n => min x (ζ (sn n))
    have hsn_in : ∀ n, sn n ∈ Ioo s₀ s₁ := fun n => by
      have hden : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hpos : 0 < (s₁ - s₀) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hs₀₁) (by linarith)
      have hle : (s₁ - s₀) / ((n : ℝ) + 2) ≤ (s₁ - s₀) / 2 :=
        div_le_div_of_nonneg_left (sub_pos.mpr hs₀₁).le (by norm_num) hden
      exact ⟨by dsimp only [sn]; linarith, by dsimp only [sn]; linarith⟩
    have hsn_t : Tendsto sn atTop (𝓝 s₀) := by
      have h1 : Tendsto (fun n : ℕ => (s₁ - s₀) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [sn] using tendsto_const_nhds.add h1
    have hsn_tend : Tendsto sn atTop (𝓝[Icc s₀ s₁] s₀) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsn_t
        (Eventually.of_forall fun n => Ioo_subset_Icc_self (hsn_in n))
    have hxn_tend : Tendsto xn atTop (𝓝 x) := by
      have hζ_t : Tendsto (fun n => ζ (sn n)) atTop (𝓝 (ζ s₀)) :=
        (hζ_C1.continuousOn s₀ ⟨le_rfl, hs₀₁.le⟩).tendsto.comp hsn_tend
      have hmin : Tendsto (fun n => min x (ζ (sn n))) atTop (𝓝 (min x (ζ s₀))) :=
        tendsto_const_nhds.min hζ_t
      rwa [min_eq_left hx.2] at hmin
    have hL_tend : Tendsto (fun n => Real.exp (-(a (sn n) * (xn n) ^ 2 / (2 * k))) * |dSpace z (sn n) (xn n)|)
        atTop (𝓝 (Real.exp (-(a s₀ * x ^ 2 / (2 * k))) * |dSpace z s₀ x|)) := by
      have ha_t := (ha_C1.continuousOn s₀ ⟨le_rfl, hs₀₁.le⟩).tendsto.comp hsn_tend
      have hpair : Tendsto (fun n => (sn n, xn n)) atTop (𝓝[Icc s₀ s₁ ×ˢ Icc (-2) 2] (s₀, x)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((hsn_tend.mono_right nhdsWithin_le_nhds).prodMk_nhds hxn_tend)
          (Eventually.of_forall fun n => ⟨Ioo_subset_Icc_self (hsn_in n),
            ⟨by linarith [le_min hx.1 (by linarith [(hcoeff (sn n) (Ioo_subset_Icc_self (hsn_in n))).2.1] : 0 ≤ ζ (sn n))],
             by linarith [min_le_right x (ζ (sn n)), (hcoeff (sn n) (Ioo_subset_Icc_self (hsn_in n))).2.2.1]⟩⟩)
      have hdz_t := (hdz_cont (s₀, x) ⟨⟨le_rfl, hs₀₁.le⟩,
        ⟨by linarith [hx.1], by linarith [hx.2, (hcoeff s₀ ⟨le_rfl, hs₀₁.le⟩).2.2.1]⟩⟩).tendsto.comp hpair
      exact (Real.continuous_exp.continuousAt.tendsto.comp (((ha_t.mul (hxn_tend.pow 2)).div_const (2 * k)).neg)).mul
        (continuous_abs.continuousAt.tendsto.comp hdz_t)
    have hR_tend := (hRHS_cont s₀ ⟨le_rfl, hs₀₁.le⟩).tendsto.comp hsn_tend
    exact le_of_tendsto_of_tendsto hL_tend hR_tend (Eventually.of_forall fun n =>
      h_open_t (sn n) (hsn_in n) (xn n)
        ⟨le_min hx.1 (by linarith [(hcoeff (sn n) (Ioo_subset_Icc_self (hsn_in n))).2.1]), min_le_right _ _⟩)
  · rcases hs.2.eq_or_lt with hs1 | hlt
    · -- `s = s₁` (limit from `s_n ↑ s₁`)
      rw [hs1] at hx ⊢
      have hRHS_cont : ContinuousOn (fun t =>
          N.eval (a t) * (Finf t + H t * Real.exp (-(a t * (ζ t) ^ 2 / (2 * k)))) +
          N.eval (a s₀) * Real.exp (-(c * ∫ σ in s₀..t, a σ)) *
            coldSupNorm (a s₀) k (ζ s₀) (dSpace z s₀)) (Icc s₀ s₁) := by
        have ha_c := ha_C1.continuousOn
        have hζ_c := hζ_C1.continuousOn
        have hI_c : ContinuousOn (fun t => ∫ σ in s₀..t, a σ) (Icc s₀ s₁) := by
          simpa [uIcc_of_le hs₀₁.le] using
            intervalIntegral.continuousOn_primitive_interval' (ha_c.intervalIntegrable_of_Icc hs₀₁.le) left_mem_uIcc
        exact ((N.continuous_eval.comp_continuousOn ha_c).mul
          (hF_C1.continuousOn.add (hH_C1.continuousOn.mul
            (Real.continuous_exp.comp_continuousOn (((ha_c.mul (hζ_c.pow 2)).div_const (2 * k)).neg))))).add
          ((continuousOn_const.mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hI_c).neg)).mul
            continuousOn_const)
      let sn : ℕ → ℝ := fun n => s₁ - (s₁ - s₀) / ((n : ℝ) + 2)
      let xn : ℕ → ℝ := fun n => min x (ζ (sn n))
      have hsn_in : ∀ n, sn n ∈ Ioo s₀ s₁ := fun n => by
        have hden : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hpos : 0 < (s₁ - s₀) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hs₀₁) (by linarith)
        have hle : (s₁ - s₀) / ((n : ℝ) + 2) ≤ (s₁ - s₀) / 2 :=
          div_le_div_of_nonneg_left (sub_pos.mpr hs₀₁).le (by norm_num) hden
        exact ⟨by dsimp only [sn]; linarith, by dsimp only [sn]; linarith⟩
      have hsn_t : Tendsto sn atTop (𝓝 s₁) := by
        have h1 : Tendsto (fun n : ℕ => (s₁ - s₀) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [sn] using tendsto_const_nhds.sub h1
      have hsn_tend : Tendsto sn atTop (𝓝[Icc s₀ s₁] s₁) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsn_t
          (Eventually.of_forall fun n => Ioo_subset_Icc_self (hsn_in n))
      have hxn_tend : Tendsto xn atTop (𝓝 x) := by
        have hζ_t : Tendsto (fun n => ζ (sn n)) atTop (𝓝 (ζ s₁)) :=
          (hζ_C1.continuousOn s₁ ⟨hs₀₁.le, le_rfl⟩).tendsto.comp hsn_tend
        have hmin : Tendsto (fun n => min x (ζ (sn n))) atTop (𝓝 (min x (ζ s₁))) :=
          tendsto_const_nhds.min hζ_t
        rwa [min_eq_left hx.2] at hmin
      have hL_tend : Tendsto (fun n => Real.exp (-(a (sn n) * (xn n) ^ 2 / (2 * k))) * |dSpace z (sn n) (xn n)|)
          atTop (𝓝 (Real.exp (-(a s₁ * x ^ 2 / (2 * k))) * |dSpace z s₁ x|)) := by
        have ha_t := (ha_C1.continuousOn s₁ ⟨hs₀₁.le, le_rfl⟩).tendsto.comp hsn_tend
        have hpair : Tendsto (fun n => (sn n, xn n)) atTop (𝓝[Icc s₀ s₁ ×ˢ Icc (-2) 2] (s₁, x)) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            ((hsn_tend.mono_right nhdsWithin_le_nhds).prodMk_nhds hxn_tend)
            (Eventually.of_forall fun n => ⟨Ioo_subset_Icc_self (hsn_in n),
              ⟨by linarith [le_min hx.1 (by linarith [(hcoeff (sn n) (Ioo_subset_Icc_self (hsn_in n))).2.1] : 0 ≤ ζ (sn n))],
               by linarith [min_le_right x (ζ (sn n)), (hcoeff (sn n) (Ioo_subset_Icc_self (hsn_in n))).2.2.1]⟩⟩)
        have hdz_t := (hdz_cont (s₁, x) ⟨⟨hs₀₁.le, le_rfl⟩,
          ⟨by linarith [hx.1], by linarith [hx.2, (hcoeff s₁ ⟨hs₀₁.le, le_rfl⟩).2.2.1]⟩⟩).tendsto.comp hpair
        exact (Real.continuous_exp.continuousAt.tendsto.comp (((ha_t.mul (hxn_tend.pow 2)).div_const (2 * k)).neg)).mul
          (continuous_abs.continuousAt.tendsto.comp hdz_t)
      have hR_tend := (hRHS_cont s₁ ⟨hs₀₁.le, le_rfl⟩).tendsto.comp hsn_tend
      exact le_of_tendsto_of_tendsto hL_tend hR_tend (Eventually.of_forall fun n =>
        h_open_t (sn n) (hsn_in n) (xn n)
          ⟨le_min hx.1 (by linarith [(hcoeff (sn n) (Ioo_subset_Icc_self (hsn_in n))).2.1]), min_le_right _ _⟩)
    · exact h_open_t s ⟨hgt, hlt⟩ x hx

/-! ### Section 2: Reference bundle, cold reaction error, and pointwise-to-mass inequalities -/

/-- For `a ≥ 1`, `p.derivEval a ≤ p.deg * p.eval a`. -/
lemma posPoly_derivEval_le (p : PosPoly) {a : ℝ} (ha : 1 ≤ a) :
    p.derivEval a ≤ (p.deg : ℝ) * p.eval a := by
  unfold PosPoly.derivEval PosPoly.eval
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk_le : k ≤ p.deg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 : (k : ℝ) ≤ (p.deg : ℝ) := by exact_mod_cast hk_le
  have h2 : a ^ (k - 1) ≤ a ^ k := pow_le_pow_right₀ ha (Nat.sub_le k 1)
  have hck : 0 ≤ p.coeff k := p.nonneg k
  calc (k : ℝ) * p.coeff k * a ^ (k - 1)
      ≤ (p.deg : ℝ) * p.coeff k * a ^ k := by
        have hm1 : (k : ℝ) * p.coeff k ≤ (p.deg : ℝ) * p.coeff k := mul_le_mul_of_nonneg_right h1 hck
        exact mul_le_mul hm1 h2 (pow_nonneg (by linarith) _) (by positivity)
    _ = (p.deg : ℝ) * (p.coeff k * a ^ k) := by ring

set_option maxHeartbeats 1600000 in
/-- Consolidated reference estimates on `[0, cutPoint (-Kc) P]` for any fixed `Kc ≥ 30`. -/
private lemma cold_ref_bundle {Kc : ℝ} (hKc : 30 ≤ Kc) :
    ∃ (Cref βref : ℝ), 1 ≤ Cref ∧ 100 < βref ∧
      ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ β ≥ βref,
        let a := refA ν β
        let P := refP ν β
        let μ := refMu ν β
        let ζ := cutPoint (-Kc) P
        50000 ≤ a ∧ Real.log β ≤ a ∧ a ≤ 3 * Real.log β ∧
        β ≤ P ∧ P ≤ 2 * β * a ∧ Real.exp (a / 2) ≤ P ∧ P ≤ 4 * √a * Real.exp (a / 2) ∧
        5 / 8 ≤ ζ ∧ ζ < 1 ∧
        (1 / Cref) * P ^ (-(1 / ν)) ≤ μ ∧ μ ≤ Cref * a ^ 6 * P ^ (-(1 / ν)) ∧
        Real.exp (a / (2 * ν)) ≤ Cref * a ^ 6 / μ ∧
        gw a ζ ≤ Cref * a / P ∧
        gwNu a ν ζ ≤ Cref * a ^ 6 * μ ∧
        (∀ x ∈ Icc 0 ζ,
          0 < profF ν β x ∧ profF ν β x ≤ 2 * β ∧
          gwNu a ν x * |profF ν β x - refSdotU ν β x| ≤ Cref * a * μ * P ∧
          gwNu a ν x * |profF' ν β x| ≤ Cref * a * μ * P ∧
          gw a x * |refFaV ν β x| ≤ 2 * a + 2 ∧
          |refSdotV ν β x| ≤ 300 * P ∧
          profEvalE ν β x ≤ 10 ^ 4 * P ^ 2 * Real.exp (-refDepth ν β x) ∧
          (Kc / 8) * Real.log P ≤ refDepth ν β x ∧
          refDepth ν β x ≤ P + 10 ∧
          |profW ν β x - calW β| ≤ refDepth ν β x + 15) := by
  have hKc7 : 7 ≤ Kc := by linarith
  obtain ⟨βCF, hCF⟩ := cold_facts canonColdFamily hKc7
  obtain ⟨βH1, hH1⟩ := profile_H1_scales canonColdFamily
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨βTh, hTh⟩ := thermal_shapes canonColdFamily
  obtain ⟨CH8, hCH8_nn, βD8, hD8⟩ := profile_H8_Dfdot canonColdFamily (M := 10) le_rfl
  obtain ⟨CF8, hCF8_nn, βF8, hF8⟩ := profile_H8_fdot canonColdFamily (M := 10) le_rfl
  obtain ⟨βS, hβS, hS⟩ := ref_scale_bounds
  -- Small threshold so `(Kc * log P + |innerC0|) / P ≤ 1/8` and `a * (Kc * log P + |innerC0|) / P ≤ 1/2`
  obtain ⟨Qcut, hQcut_eval⟩ : ∃ Q : PosPoly, ∀ a, Q.eval a = 16 * (Kc + |innerC0| + 1) * (1 + a) ^ 2 :=
    ⟨PosPoly.oneAddPow (16 * (Kc + |innerC0| + 1)) (by positivity) 2,
      fun a => by simp only [PosPoly.eval_oneAddPow]⟩
  obtain ⟨βcut, hβcut, hcut⟩ := posPoly_refA_mul_rpow_neg_le Qcut one_pos (show (0 : ℝ) < 1 / 4 by norm_num)
  set Cref : ℝ := max (10 ^ 8) (4 * (CH8 + CF8) + 100)
  have hCref1 : 1 ≤ Cref := le_trans (by norm_num) (le_max_left _ _)
  set βref := max (max (max βCF βH1) (max βZ βTh))
    (max (max βD8 βF8) (max (max βS βcut) (Real.exp (2 * |innerC0| + 100))))
  have hβref_100 : 100 < βref := by
    have h1 : (100 : ℝ) < Real.exp (2 * |innerC0| + 100) := by
      have h2 := Real.add_one_le_exp (2 * |innerC0| + 100)
      linarith [abs_nonneg innerC0]
    exact lt_of_lt_of_le h1 (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  refine ⟨Cref, βref, hCref1, hβref_100, fun ν hν β hβ => ?_⟩
  have hνpos : 0 < ν := by linarith [hν.1]
  have h1 := le_max_left (max (max βCF βH1) (max βZ βTh))
    (max (max βD8 βF8) (max (max βS βcut) (Real.exp (2 * |innerC0| + 100))))
  have h2 := le_max_right (max (max βCF βH1) (max βZ βTh))
    (max (max βD8 βF8) (max (max βS βcut) (Real.exp (2 * |innerC0| + 100))))
  have hβCF : βCF ≤ β := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h1) hβ
  have hβH1 : βH1 ≤ β := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h1) hβ
  have hβZ : βZ ≤ β := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h1) hβ
  have hβTh : βTh ≤ β := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h1) hβ
  have hβD8 : βD8 ≤ β := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h2) hβ
  have hβF8 : βF8 ≤ β := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h2) hβ
  have hβS' : βS ≤ β := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) h2)) hβ
  have hβcut' : βcut ≤ β := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) h2)) hβ
  have hβexp : Real.exp (2 * |innerC0| + 100) ≤ β := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) h2)) hβ
  have F := hCF β hβCF ν hν
  obtain ⟨hy, hy0⟩ := hZ β hβZ ν hν
  obtain ⟨ξm1, hξm1, hmax1, _, _, _, _, hμlo1, hμhi1, _, _, _, _⟩ := hH1 β hβH1 ν hν _ hy hy0
  obtain ⟨-, hTh_cold, -⟩ := hTh β hβTh ν hν
  obtain ⟨ξmD, hξmD, hmaxD, _, hD_all⟩ := hD8 β hβD8 ν hν
  obtain ⟨ξmF, hξmF, hmaxF, hF_all⟩ := hF8 β hβF8 ν hν
  have hsc := hS ν hν β hβS'
  set a := refA ν β
  set P := refP ν β
  set μ := refMu ν β
  set ζ := cutPoint (-Kc) P
  have ha50 : 50000 ≤ a := F.ha
  have ha0 : 0 < a := by linarith
  have hβ0 : 0 < β := by linarith [F.hβ]
  have hP0 : 0 < P := by linarith [F.hPb]
  have hP1 : 1 < P := by linarith [F.hPb]
  have hPstar_eq : P = Pstar a := rfl
  have hPb_bds := Pstar_bounds (by linarith [ha50] : 1 ≤ a)
  have hlogP_le : Real.log P ≤ a := F.hlogP
  have hlogP_ge : 2 * |innerC0| + 100 ≤ Real.log P := by
    have h1' : 2 * |innerC0| + 100 ≤ Real.log β := by
      have := Real.log_le_log (Real.exp_pos _) hβexp; rwa [Real.log_exp] at this
    exact h1'.trans (Real.log_le_log hβ0 F.hPβ)
  -- Check `coldZeta Kc a = ζ`
  have hζ_eq : coldZeta Kc a = ζ := by dsimp only [ζ]; unfold coldZeta cutPoint; rw [← hPstar_eq]; ring
  -- Check `a * (Kc * log P + |innerC0|) / P ≤ 1/4`
  have hcut_sm : (1 + a) * ((Kc * Real.log P + |innerC0|) / P) ≤ 1 / 4 := by
    have hq := hcut ν hν β hβcut'
    rw [hQcut_eval, Real.rpow_neg_one, ← div_eq_mul_inv] at hq
    have hnum : (1 + a) * (Kc * Real.log P + |innerC0|) ≤ 16 * (Kc + |innerC0| + 1) * (1 + a) ^ 2 := by
      have h1' : Kc * Real.log P + |innerC0| ≤ (Kc + |innerC0| + 1) * (1 + a) := by
        nlinarith [hlogP_le, hKc, abs_nonneg innerC0, ha0]
      nlinarith [h1', ha0, hKc, abs_nonneg innerC0]
    rw [← mul_div_assoc]
    calc (1 + a) * (Kc * Real.log P + |innerC0|) / P
        ≤ 16 * (Kc + |innerC0| + 1) * (1 + a) ^ 2 / P := div_le_div_of_nonneg_right hnum hP0.le
      _ ≤ 16 * (Kc + |innerC0| + 1) * (1 + a) ^ 2 / β := div_le_div_of_nonneg_left (by positivity) hβ0 F.hPβ
      _ ≤ 1 / 4 := hq
  have hζ_ge : 5 / 8 ≤ ζ := by
    unfold ζ cutPoint
    have h1 : (Kc * Real.log P + |innerC0|) / P ≤ 1 / 4 := by
      have hnn : 0 ≤ (Kc * Real.log P + |innerC0|) / P := by
        have : 0 ≤ Real.log P := Real.log_nonneg hP1.le; positivity
      nlinarith [hcut_sm, hnn, ha0]
    have h2 : (-Kc * Real.log P - innerC0) / P ≥ -(Kc * Real.log P + |innerC0|) / P := by
      apply div_le_div_of_nonneg_right _ hP0.le
      linarith [le_abs_self innerC0]
    have h3 : -(Kc * Real.log P + |innerC0|) / P = -((Kc * Real.log P + |innerC0|) / P) := by ring
    linarith
  have hζ_lt1 : ζ < 1 := by rw [← hζ_eq]; exact F.hζ1
  -- Compare `Q := asmP ... ξm1` with `P`: `P / 2 ≤ Q ≤ 2 * P`
  set Q := asmP canonK canonK' β ν (mZero canonK canonK' β ν) ξm1
  have hQ_eq : Q = ThermoBlowup.refP canonK canonK' ν β := by
    unfold Q ThermoBlowup.refP asmP; rw [refWmax_eq hξm1 hmax1]
  have hQP : P / 2 ≤ Q ∧ Q ≤ 2 * P := by rw [hQ_eq]; exact F.hP
  have hQ_pos : 0 < Q := by linarith [hQP.1, hP0]
  have hQD_eq : asmP canonK canonK' β ν (mZero canonK canonK' β ν) ξmD = Q :=
    asmP_congr hξmD hξm1 hmaxD hmax1
  have hQF_eq : asmP canonK canonK' β ν (mZero canonK canonK' β ν) ξmF = Q :=
    asmP_congr hξmF hξm1 hmaxF hmax1
  -- Check `μ` two-sided bounds in terms of `P` (using `P/2 ≤ Q ≤ 2P` and `1 ≤ 1/ν ≤ 2`)
  have hL1 : 1 ≤ 1 / ν := by rw [le_div_iff₀ hνpos]; linarith [hν.2]
  have hL2 : 1 / ν ≤ 2 := by rw [div_le_iff₀ hνpos]; linarith [hν.1]
  have hμ_lo : (1 / Cref) * P ^ (-(1 / ν)) ≤ μ := by
    have h1 : (2 * P) ^ (-(1 / ν)) ≤ Q ^ (-(1 / ν)) :=
      Real.rpow_le_rpow_of_nonpos hQ_pos hQP.2 (by linarith)
    have h2 : (2 * P) ^ (-(1 / ν)) = (2 : ℝ) ^ (-(1 / ν)) * P ^ (-(1 / ν)) :=
      Real.mul_rpow (by norm_num) hP0.le
    have h2_ge : (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (-(1 / ν)) := by
      have : (2 : ℝ) ^ (-2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / ν)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h4 : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]; norm_num
      linarith
    have h3 : (1 / (4 * 10 ^ 5)) * P ^ (-(1 / ν)) ≤ μ := by
      have : (1 / 4 : ℝ) * P ^ (-(1 / ν)) / 10 ^ 5 ≤ Q ^ (-(1 / ν)) / 10 ^ 5 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        calc (1 / 4 : ℝ) * P ^ (-(1 / ν)) ≤ (2 : ℝ) ^ (-(1 / ν)) * P ^ (-(1 / ν)) :=
              mul_le_mul_of_nonneg_right h2_ge (Real.rpow_pos_of_pos hP0 _).le
          _ = (2 * P) ^ (-(1 / ν)) := h2.symm
          _ ≤ Q ^ (-(1 / ν)) := h1
      have hμ_eq : μ = mMu canonK ν (mZero canonK canonK' β ν).2.2.2.1 (mZero canonK canonK' β ν).2.2.1 := rfl
      rw [hμ_eq]; linarith [hμlo1]
    have hC4 : (1 / Cref) ≤ 1 / (4 * 10 ^ 5) := by
      apply one_div_le_one_div_of_le (by norm_num)
      exact le_trans (by norm_num) (le_max_left _ _)
    exact (mul_le_mul_of_nonneg_right hC4 (Real.rpow_pos_of_pos hP0 _).le).trans h3
  have hμ_hi : μ ≤ Cref * a ^ 6 * P ^ (-(1 / ν)) := by
    have h1 : Q ^ (-(1 / ν)) ≤ (P / 2) ^ (-(1 / ν)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hQP.1 (by linarith)
    have h2 : (P / 2) ^ (-(1 / ν)) = P ^ (-(1 / ν)) / (2 : ℝ) ^ (-(1 / ν)) :=
      Real.div_rpow hP0.le (by norm_num) _
    have h2_le : (2 : ℝ) ^ (1 / ν) ≤ 4 := by
      have h2r : (2 : ℝ) ^ (1 / ν) ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hL2
      rw [Real.rpow_two] at h2r
      exact h2r.trans (by norm_num)
    have h3 : Q ^ (-(1 / ν)) ≤ 4 * P ^ (-(1 / ν)) := by
      rw [h2, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul] at h1
      calc Q ^ (-(1 / ν)) ≤ P ^ (-(1 / ν)) * (2 : ℝ) ^ (1 / ν) := h1
        _ ≤ P ^ (-(1 / ν)) * 4 := mul_le_mul_of_nonneg_left h2_le (Real.rpow_pos_of_pos hP0 _).le
        _ = 4 * P ^ (-(1 / ν)) := by ring
    have hμ_eq : μ = mMu canonK ν (mZero canonK canonK' β ν).2.2.2.1 (mZero canonK canonK' β ν).2.2.1 := rfl
    have h4 : μ ≤ 4 * 10 ^ 5 * a ^ 6 * P ^ (-(1 / ν)) := by
      rw [hμ_eq]
      calc mMu canonK ν (mZero canonK canonK' β ν).2.2.2.1 (mZero canonK canonK' β ν).2.2.1
          ≤ 10 ^ 5 * a ^ 6 * Q ^ (-(1 / ν)) := hμhi1
        _ ≤ 10 ^ 5 * a ^ 6 * (4 * P ^ (-(1 / ν))) := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = 4 * 10 ^ 5 * a ^ 6 * P ^ (-(1 / ν)) := by ring
    have hC4 : (4 * 10 ^ 5 : ℝ) ≤ Cref := le_trans (by norm_num) (le_max_left _ _)
    calc μ ≤ 4 * 10 ^ 5 * a ^ 6 * P ^ (-(1 / ν)) := h4
      _ = (4 * 10 ^ 5) * (a ^ 6 * P ^ (-(1 / ν))) := by ring
      _ ≤ Cref * (a ^ 6 * P ^ (-(1 / ν))) := mul_le_mul_of_nonneg_right hC4 (by positivity)
      _ = Cref * a ^ 6 * P ^ (-(1 / ν)) := by ring
  have hμ_pos : 0 < μ := lt_of_lt_of_le (by positivity) hμ_lo
  -- `exp(a / (2 ν)) ≤ Cref * a^6 / μ`
  have hexp_a2ν : Real.exp (a / (2 * ν)) ≤ Cref * a ^ 6 / μ := by
    have h1 : Real.exp (a / (2 * ν)) ≤ P ^ (1 / ν) := by
      have heq : Real.exp (a / (2 * ν)) = Real.exp (a / 2) ^ (1 / ν) := by
        rw [← Real.exp_mul]; congr 1; field_simp
      rw [heq]
      exact Real.rpow_le_rpow (Real.exp_pos _).le F.hexpP (by positivity)
    rw [le_div_iff₀ hμ_pos]
    have h2 : P ^ (1 / ν) * P ^ (-(1 / ν)) = 1 := by
      rw [← Real.rpow_add hP0, add_neg_cancel, Real.rpow_zero]
    calc Real.exp (a / (2 * ν)) * μ
        ≤ P ^ (1 / ν) * (Cref * a ^ 6 * P ^ (-(1 / ν))) :=
          mul_le_mul h1 hμ_hi hμ_pos.le (Real.rpow_pos_of_pos hP0 _).le
      _ = Cref * a ^ 6 * (P ^ (1 / ν) * P ^ (-(1 / ν))) := by ring
      _ = Cref * a ^ 6 := by rw [h2, mul_one]
  have h1mζ2 : a * (1 - ζ ^ 2) / 2 ≤ 1 / 2 := by
    have h1 : 1 - ζ ≤ (Kc * Real.log P + |innerC0|) / P := by
      dsimp only [ζ]; unfold cutPoint
      have hle : (Kc * Real.log P + innerC0) / P ≤ (Kc * Real.log P + |innerC0|) / P :=
        div_le_div_of_nonneg_right (by linarith [le_abs_self innerC0]) hP0.le
      have heq : 1 - (1 + (-Kc * Real.log P - innerC0) / P) = (Kc * Real.log P + innerC0) / P := by ring
      linarith
    have h2 : 1 - ζ ^ 2 ≤ 2 * (1 - ζ) := by
      have hfac : 1 - ζ ^ 2 = (1 + ζ) * (1 - ζ) := by ring
      rw [hfac]
      exact mul_le_mul_of_nonneg_right (by linarith [hζ_lt1]) (by linarith [hζ_lt1])
    have h3 : a * (1 - ζ) ≤ 1 / 4 := by
      have hnn : 0 ≤ (Kc * Real.log P + |innerC0|) / P := by
        have : 0 ≤ Real.log P := Real.log_nonneg hP1.le; positivity
      have h4 := mul_le_mul_of_nonneg_left h1 ha0.le
      have h5 : a * ((Kc * Real.log P + |innerC0|) / P) ≤ (1 + a) * ((Kc * Real.log P + |innerC0|) / P) :=
        mul_le_mul_of_nonneg_right (by linarith) hnn
      linarith [hcut_sm]
    have h4 := mul_le_mul_of_nonneg_left h2 ha0.le
    linarith
  have hgw_ζ : gw a ζ ≤ Cref * a / P := by
    unfold gw
    have h1 : Real.exp (-(a * ζ ^ 2) / 2) ≤ Real.exp (1 / 2) * Real.exp (-(a / 2)) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; linarith
    have h2 : Real.exp (-(a / 2)) ≤ 4 * √a / P := by
      rw [le_div_iff₀ hP0, Real.exp_neg]
      have hmul := mul_le_mul_of_nonneg_left hPb_bds.2 (Real.exp_pos (-(a / 2))).le
      rw [Real.exp_neg, ← hPstar_eq] at hmul
      have hinv : (Real.exp (a / 2))⁻¹ * (4 * √a * Real.exp (a / 2)) = 4 * √a := by
        field_simp [(Real.exp_pos (a / 2)).ne']
      linarith
    have hehalf : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
      exact le_of_lt (lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq)
    have hsqa : √a ≤ a := by
      rw [Real.sqrt_le_left ha0.le]
      exact le_self_pow₀ (by linarith [ha50]) two_ne_zero
    calc Real.exp (-(a * ζ ^ 2) / 2) ≤ 2 * (4 * a / P) :=
          h1.trans (mul_le_mul hehalf (h2.trans (div_le_div_of_nonneg_right (by linarith) hP0.le)) (Real.exp_pos _).le (by norm_num))
      _ ≤ Cref * a / P := by
          have hC8 : (8 : ℝ) ≤ Cref := le_trans (by norm_num) (le_max_left _ _)
          have : 2 * (4 * a / P) = 8 * a / P := by ring
          rw [this]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC8 ha0.le) hP0.le
  have hgwNu_ζ : gwNu a ν ζ ≤ Cref * a ^ 6 * μ := by
    unfold gwNu
    have h1 : Real.exp (-(a / ν * ζ ^ 2) / 2) ≤ Real.exp 1 * Real.exp (-(a / (2 * ν))) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have hdiv : a * (1 - ζ ^ 2) / (2 * ν) ≤ 1 := by
        have h1m_nn : 0 ≤ a * (1 - ζ ^ 2) / 2 := by
          have hζ2 : ζ ^ 2 ≤ 1 := by
            have : ζ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (by linarith [hζ_ge]) hζ_lt1.le 2
            linarith
          exact div_nonneg (mul_nonneg ha0.le (by linarith)) (by norm_num)
        have : a * (1 - ζ ^ 2) / (2 * ν) = (a * (1 - ζ ^ 2) / 2) * (1 / ν) := by ring
        rw [this]
        exact (mul_le_mul h1mζ2 hL2 (by positivity) (by norm_num)).trans (by norm_num)
      have heq : -(a / ν * ζ ^ 2) / 2 = a * (1 - ζ ^ 2) / (2 * ν) - a / (2 * ν) := by ring
      linarith
    have h2 : Real.exp (-(a / (2 * ν))) ≤ (4 * √a) ^ (1 / ν) * P ^ (-(1 / ν)) := by
      have h3 : P ^ (1 / ν) ≤ (4 * √a * Real.exp (a / 2)) ^ (1 / ν) :=
        Real.rpow_le_rpow hP0.le (by dsimp only [P, refP]; exact hPb_bds.2) (by positivity)
      rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul,
        show a / 2 * (1 / ν) = a / (2 * ν) by ring] at h3
      have hmul := mul_le_mul_of_nonneg_left h3 (mul_pos (Real.exp_pos (-(a / (2 * ν)))) (Real.rpow_pos_of_pos hP0 (-(1 / ν)))).le
      have hL_eq : Real.exp (-(a / (2 * ν))) * P ^ (-(1 / ν)) * P ^ (1 / ν) = Real.exp (-(a / (2 * ν))) := by
        rw [mul_assoc, ← Real.rpow_add hP0, neg_add_cancel, Real.rpow_zero, mul_one]
      have hR_eq : Real.exp (-(a / (2 * ν))) * P ^ (-(1 / ν)) * ((4 * √a) ^ (1 / ν) * Real.exp (a / (2 * ν))) =
          (4 * √a) ^ (1 / ν) * P ^ (-(1 / ν)) := by
        calc Real.exp (-(a / (2 * ν))) * P ^ (-(1 / ν)) * ((4 * √a) ^ (1 / ν) * Real.exp (a / (2 * ν)))
            = (Real.exp (-(a / (2 * ν))) * Real.exp (a / (2 * ν))) * ((4 * √a) ^ (1 / ν) * P ^ (-(1 / ν))) := by ring
          _ = _ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      linarith
    have h4sq : (4 * √a) ^ (1 / ν) ≤ 16 * a := by
      have hge1 : 1 ≤ 4 * √a := by
        have : 1 ≤ √a := by rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt (by linarith [ha50])
        linarith
      calc (4 * √a) ^ (1 / ν) ≤ (4 * √a) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hge1 hL2
        _ = 16 * a := by rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, mul_pow, Real.sq_sqrt ha0.le]; norm_num
    have hPinv : P ^ (-(1 / ν)) ≤ Cref * μ := by
      have := mul_le_mul_of_nonneg_left hμ_lo (by linarith [hCref1] : 0 ≤ Cref)
      have heq : Cref * ((1 / Cref) * P ^ (-(1 / ν))) = P ^ (-(1 / ν)) := by field_simp [(by linarith [hCref1] : (0 : ℝ) < Cref).ne']
      linarith
    have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    -- Note `48 * a * Cref ≤ Cref * a^6` since `a ≥ 50000`!
    have h48 : 48 * a ≤ a ^ 6 := by
      have h50 : (48 : ℝ) ≤ 50000 ^ 5 := by norm_num
      have ha5 : 48 ≤ a ^ 5 := h50.trans (pow_le_pow_left₀ (by norm_num) ha50 5)
      have : a * 48 ≤ a * a ^ 5 := mul_le_mul_of_nonneg_left ha5 ha0.le
      linarith [pow_succ' a 5]
    calc Real.exp (-(a / ν * ζ ^ 2) / 2)
        ≤ 3 * ((16 * a) * (Cref * μ)) :=
          h1.trans (mul_le_mul he1 (h2.trans (mul_le_mul h4sq hPinv (Real.rpow_pos_of_pos hP0 _).le (by positivity)))
            (Real.exp_pos _).le (by norm_num))
      _ = (48 * a) * (Cref * μ) := by ring
      _ ≤ a ^ 6 * (Cref * μ) := mul_le_mul_of_nonneg_right h48 (by positivity)
      _ = Cref * a ^ 6 * μ := by ring
  -- Check `ζ ≤ 1 + (-(10 * log Q) - innerC0) / Q` so `profile_H8_Dfdot` and `profile_H8_fdot` apply!
  have hζ_le_H8 : ζ ≤ 1 + (-(10 * Real.log Q) - innerC0) / Q := by
    unfold ζ cutPoint
    have hlogQ_le : Real.log Q ≤ Real.log P + 1 := by
      have h1 := Real.log_le_log hQ_pos hQP.2
      rw [Real.log_mul (by norm_num) hP0.ne'] at h1
      linarith [Real.log_two_lt_d9]
    have hnum_Q : 10 * Real.log Q + innerC0 ≤ 12 * Real.log P := by
      linarith [hlogQ_le, hlogP_ge, le_abs_self innerC0, abs_nonneg innerC0]
    have hQ_frac : (10 * Real.log Q + innerC0) / Q ≤ 24 * Real.log P / P := by
      have hnum_nn : 0 ≤ 12 * Real.log P := by linarith [hlogP_ge, abs_nonneg innerC0]
      calc (10 * Real.log Q + innerC0) / Q
          ≤ 12 * Real.log P / Q := div_le_div_of_nonneg_right hnum_Q hQ_pos.le
        _ ≤ 12 * Real.log P / (P / 2) := div_le_div_of_nonneg_left hnum_nn (by positivity) hQP.1
        _ = 24 * Real.log P / P := by ring
    have hP_frac : 24 * Real.log P / P ≤ (Kc * Real.log P + innerC0) / P := by
      apply div_le_div_of_nonneg_right _ hP0.le
      have hlogP_nn : 0 ≤ Real.log P := by linarith [hlogP_ge, abs_nonneg innerC0]
      have h30 : 30 * Real.log P ≤ Kc * Real.log P := mul_le_mul_of_nonneg_right hKc hlogP_nn
      linarith [hlogP_ge, neg_abs_le innerC0, abs_nonneg innerC0]
    have he1 : (-Kc * Real.log P - innerC0) / P = -((Kc * Real.log P + innerC0) / P) := by ring
    have he2 : (-(10 * Real.log Q) - innerC0) / Q = -((10 * Real.log Q + innerC0) / Q) := by ring
    linarith
  -- Assemble all conclusions (note: replace `hexp_a2ν` in statement with `Cref * a ^ 6 / μ`, done below!)
  refine ⟨ha50, F.hloga, F.halog, F.hPβ, F.hPβa, F.hexpP, hPb_bds.2, hζ_ge, hζ_lt1,
    hμ_lo, hμ_hi, hexp_a2ν, hgw_ζ, hgwNu_ζ, fun x hx => ?_⟩
  have hx_H8 : x ∈ Icc 0 (1 + (-(10 * Real.log Q) - innerC0) / Q) := ⟨hx.1, hx.2.trans hζ_le_H8⟩
  have hx_abs : |x| ≤ coldZeta Kc a := by rw [abs_of_nonneg hx.1, hζ_eq]; exact hx.2
  have hf_bds := F.hf x hx_abs
  rw [refF_eq_abs, abs_of_nonneg hx.1] at hf_bds
  have hf_eq : profF ν β x = asmF canonK canonK' β ν (mZero canonK canonK' β ν) x := by
    unfold profF; rw [abs_of_nonneg hx.1]
  have hf'_eq : profF' ν β x = asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x := profF'_eq_pc1 hx.1
  have hgwNu_eq : gwNu a ν x = Real.exp (-(a * x ^ 2) / (2 * ν)) := by unfold gwNu; congr 1; ring
  have hD_x := hD_all x (by rw [hQD_eq]; exact hx_H8)
  have hF_x := hF_all x (by rw [hQF_eq]; exact hx_H8)
  obtain ⟨fd, hfd, hF_can⟩ := hF_x
  have hSdotU_eq : refSdotU ν β x = β * fd := by
    unfold refSdotU refDot
    have heq : (fun β' => profF ν β' x) = fun β' => asmF canonK canonK' β' ν (mZero canonK canonK' β' ν) x := by
      funext β'; unfold profF; rw [abs_of_nonneg hx.1]
    rw [heq, hfd.deriv]
  have hcan_bd : gwNu a ν x * |profF ν β x - refSdotU ν β x| ≤ Cref * a * μ * P := by
    rw [hgwNu_eq, hf_eq, hSdotU_eq]
    rw [hQF_eq] at hF_can
    calc Real.exp (-(a * x ^ 2) / (2 * ν)) * |asmF canonK canonK' β ν (mZero canonK canonK' β ν) x - β * fd|
        ≤ 2 * CF8 * a * μ * Q := hF_can
      _ ≤ 2 * CF8 * a * μ * (2 * P) := mul_le_mul_of_nonneg_left hQP.2 (by positivity)
      _ = 4 * CF8 * a * μ * P := by ring
      _ ≤ Cref * a * μ * P := by
          have hC : 4 * CF8 ≤ Cref := le_trans (by linarith [hCH8_nn]) (le_max_right _ _)
          have hμ_nn : 0 ≤ μ := (lt_of_lt_of_le (by positivity) hμ_lo).le
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC ha0.le) hμ_nn) hP0.le
  have hf'_bd : gwNu a ν x * |profF' ν β x| ≤ Cref * a * μ * P := by
    rw [hgwNu_eq, hf'_eq]
    obtain ⟨_, _, hD1, _, _⟩ := hD_x
    rw [hQD_eq] at hD1
    calc Real.exp (-(a * x ^ 2) / (2 * ν)) * |asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x|
        ≤ CH8 * a * μ * Q := hD1
      _ ≤ CH8 * a * μ * (2 * P) := mul_le_mul_of_nonneg_left hQP.2 (by positivity)
      _ = 2 * CH8 * a * μ * P := by ring
      _ ≤ Cref * a * μ * P := by
          have hC : 2 * CH8 ≤ Cref := le_trans (by linarith [hCF8_nn, hCH8_nn]) (le_max_right _ _)
          have hμ_nn : 0 ≤ μ := (lt_of_lt_of_le (by positivity) hμ_lo).le
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC ha0.le) hμ_nn) hP0.le
  have hFaV_bd : gw a x * |refFaV ν β x| ≤ 2 * a + 2 := by
    have hwx := F.hw' x hx_abs
    have hw'_eq : profW' ν β x = oddExt (asmW' canonK canonK' β ν (mZero canonK canonK' β ν)) x := by
      unfold profW' oddExt
      rcases hx.1.eq_or_lt with rfl | hpos
      · simp
      · simp [hpos.le]
    unfold refFaV
    rw [hw'_eq]
    have htri : |-(x * oddExt (asmW' canonK canonK' β ν (mZero canonK canonK' β ν)) x) - 2| ≤
        |x * oddExt (asmW' canonK canonK' β ν (mZero canonK canonK' β ν)) x| + 2 := by
      have := abs_sub (-(x * oddExt (asmW' canonK canonK' β ν (mZero canonK canonK' β ν)) x)) 2
      rw [abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at this; exact this
    have hgw_e : gw a x * Real.exp (a * x ^ 2 / 2) = 1 := by
      unfold gw; rw [← Real.exp_add, show -(a * x ^ 2) / 2 + a * x ^ 2 / 2 = 0 by ring, Real.exp_zero]
    have hgw1 : gw a x ≤ 1 := gw_le_one' ha0.le x
    have hx2 : x ^ 2 ≤ 1 := by
      have hx1 : x ≤ 1 := hx.2.trans hζ_lt1.le
      exact (pow_le_pow_left₀ hx.1 hx1 2).trans (by norm_num)
    calc gw a x * |-(x * oddExt (asmW' canonK canonK' β ν (mZero canonK canonK' β ν)) x) - 2|
        ≤ gw a x * (2 * a * x ^ 2 * Real.exp (a * x ^ 2 / 2) + 2) := by
          have hwx' : |x * oddExt (asmW' canonK canonK' β ν (mZero canonK canonK' β ν)) x| ≤
              2 * a * x ^ 2 * Real.exp (a * x ^ 2 / 2) := hwx
          exact mul_le_mul_of_nonneg_left (htri.trans (by linarith)) (gw_pos a x).le
      _ = 2 * a * x ^ 2 * (gw a x * Real.exp (a * x ^ 2 / 2)) + 2 * gw a x := by ring
      _ = 2 * a * x ^ 2 + 2 * gw a x := by rw [hgw_e, mul_one]
      _ ≤ 2 * a + 2 := add_le_add (mul_le_of_le_one_right (by positivity) hx2)
          (mul_le_of_le_one_right (by norm_num) hgw1)
  have hSdotV_bd : |refSdotV ν β x| ≤ 300 * P := by
    obtain ⟨wd, hwd, hwb⟩ := F.hwd x (by rw [abs_of_nonneg hx.1]; exact hx.2.trans hζ_lt1.le)
    have hEq : refSdotV ν β x = β * wd := by
      unfold refSdotV refDot
      have heq : (fun β' => profW ν β' x) = fun β' => ThermoBlowup.refW canonK canonK' ν β' x := rfl
      rw [heq, hwd.deriv]
    rw [hEq]; exact hwb
  have hdepth_eq : refDepth ν β x =
      ThermoBlowup.refWmax canonK canonK' ν β - ThermoBlowup.refW canonK canonK' ν β x := by
    unfold refDepth ThermoBlowup.refWmax
    congr 1; congr 1
    ext r; constructor
    · rintro ⟨t, _, rfl⟩; exact ⟨t, rfl⟩
    · rintro ⟨t, rfl⟩; exact ⟨|t|, abs_nonneg t, by show profW ν β |t| = profW ν β t; unfold profW; simp⟩
  have hE_bd : profEvalE ν β x ≤ 10 ^ 4 * P ^ 2 * Real.exp (-refDepth ν β x) := by
    rw [hdepth_eq]
    have hrew : profEvalE ν β x = Real.exp (ThermoBlowup.refWmax canonK canonK' ν β) *
        Real.exp (-(ThermoBlowup.refWmax canonK canonK' ν β - ThermoBlowup.refW canonK canonK' ν β x)) := by
      rw [← Real.exp_add]; unfold profEvalE; congr 1
      have : profW ν β x = ThermoBlowup.refW canonK canonK' ν β x := rfl
      linarith
    rw [hrew]
    have hE2 : Real.exp (ThermoBlowup.refWmax canonK canonK' ν β) ≤ 10 ^ 4 * P ^ 2 := by
      have hP2 : 0 ≤ P ^ 2 := sq_nonneg P
      have hFmax : Real.exp (ThermoBlowup.refWmax canonK canonK' ν β) ≤ 2 * P ^ 2 := F.hEmax
      linarith
    exact mul_le_mul_of_nonneg_right hE2 (Real.exp_pos _).le
  have hsh_x : depth a 1 x - 13 ≤ ThermoBlowup.refWmax canonK canonK' ν β - ThermoBlowup.refW canonK canonK' ν β x ∧
      ThermoBlowup.refWmax canonK canonK' ν β - ThermoBlowup.refW canonK canonK' ν β x ≤ depth a 1 x + 10 := by
    have h := F.hshape x (by rw [abs_of_nonneg hx.1]; exact hx.2.trans hζ_lt1.le)
    rwa [abs_of_nonneg hx.1] at h
  have hd_lo : (Kc / 8) * Real.log P ≤ refDepth ν β x := by
    rw [hdepth_eq]
    have h1 : Kc * Real.log P + innerC0 - 1 ≤ depth a 1 ζ := by rw [← hζ_eq]; exact F.hedge.1
    have h2 : depth a 1 ζ ≤ depth a 1 x := depth_one_anti ha0.le hx.1 hx.2
    have hlog_nn : 0 ≤ Real.log P := by linarith [hlogP_ge, abs_nonneg innerC0]
    have h78 : 20 * (2 * |innerC0| + 100) ≤ (7 / 8 : ℝ) * Kc * Real.log P := by
      have hKc_ge : (20 : ℝ) ≤ (7 / 8 : ℝ) * Kc := by linarith [hKc]
      exact mul_le_mul hKc_ge hlogP_ge (by linarith [abs_nonneg innerC0]) (by positivity)
    linarith [hsh_x.1, neg_abs_le innerC0, abs_nonneg innerC0]
  have hd_hi : refDepth ν β x ≤ P + 10 := by
    rw [hdepth_eq]
    have hd0 : depth a 1 x ≤ P := F.hdepth0 x ⟨hx.1, hx.2.trans hζ_lt1.le⟩
    linarith [hsh_x.2]
  have hwW_bd : |profW ν β x - calW β| ≤ refDepth ν β x + 15 := by
    have hW := F.hW
    have hrew : profW ν β x - calW β = (ThermoBlowup.refWmax canonK canonK' ν β - calW β) - refDepth ν β x := by
      rw [hdepth_eq]
      have : ThermoBlowup.refW canonK canonK' ν β x = profW ν β x := rfl
      linarith
    rw [hrew]
    have hd_nn : 0 ≤ refDepth ν β x := by rw [hdepth_eq]; exact F.hd0 x
    have h1 := abs_sub (ThermoBlowup.refWmax canonK canonK' ν β - calW β) (refDepth ν β x)
    rw [abs_of_nonneg hd_nn] at h1
    linarith
  exact ⟨by rw [hf_eq]; exact hf_bds.1, by rw [hf_eq]; exact hf_bds.2, hcan_bd, hf'_bd,
    hFaV_bd, hSdotV_bd, hE_bd, hd_lo, hd_hi, hwW_bd⟩

/-! ### Reaction error bound directly from the cold depth bound -/

set_option maxHeartbeats 600000 in
/-- On `[0, cutPoint (-Kc) P]`, the cold depth bound `|rawZv| ≤ Ndep Δ (1 + d)` and fuel cap
`0 ≤ ℱ ≤ Cf β` directly yield `|rawReactRem| ≤ P^(-J)` once `Kc ≥ max 30 (10 * (J + 4))`. -/
lemma cold_reaction_error_of_depth {ν : ℝ} {ρ : ℕ} {Kminus Kplus : ℝ}
    (hν : ν ∈ Icc (1 / 2 : ℝ) 1) (hρ : 2 ≤ ρ) (hKm : 0 < Kminus) (hKmp : Kminus ≤ Kplus)
    (M₀ _Ng Ndep : PosPoly) {Cf J Kc : ℝ} (hCf : 0 < Cf) (hJ : 0 < J)
    (hKc : max 30 (10 * (J + 4)) ≤ Kc) :
    ∃ βre : ℝ, 1 < βre ∧
      ∀ (F T : ℝ → ℝ → ℝ) (y : ChartState),
        βre ≤ y.β → Kminus / 2 ≤ y.K → y.K ≤ Kplus → |y.h| ≤ 1 →
        ∀ x ∈ Icc 0 (cutPoint (-Kc) (y.P ν)),
          0 ≤ y.fullFuel ν ρ F x → y.fullFuel ν ρ F x ≤ Cf * y.β →
          |y.rawZv ν ρ T x| ≤ Ndep.eval (y.a ν) * deltaScale M₀ ρ (y.a ν) y.β * (1 + refDepth ν y.β x) →
          |rawReactRem ν ρ F T y x| ≤ (y.P ν) ^ (-J) := by
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hp1 : 1 < pExp ρ := one_lt_pExp_of_ge_two hρ
  have hpm1 : 0 < pExp ρ - 1 := by linarith
  have hKp0 : 0 < Kplus := lt_of_lt_of_le hKm hKmp
  have hKc30 : 30 ≤ Kc := le_trans (le_max_left _ _) hKc
  have hKcJ : 10 * (J + 4) ≤ Kc := le_trans (le_max_right _ _) hKc
  obtain ⟨Cref, βref, hCref1, hβref, hRef⟩ := cold_ref_bundle hKc30
  set cBlo : ℝ := ((ρ : ℝ) * Kplus) ^ (-pExp ρ) with hcBlo_def
  have hcBlo_pos : 0 < cBlo := Real.rpow_pos_of_pos (mul_pos hρ0 hKp0) _
  set Cqρ : ℝ := (ρ : ℝ) * ((ρ : ℝ) - 1) * ((1 / 2 : ℝ) ^ ((ρ : ℝ) - 2) + (3 / 2 : ℝ) ^ ((ρ : ℝ) - 2)) / (ρ : ℝ) ^ 2
  have hCqρ_nn : 0 ≤ Cqρ := by
    have : 0 ≤ (ρ : ℝ) - 1 := by linarith
    positivity
  obtain ⟨Q1, hQ1_eval⟩ : ∃ Q : PosPoly, ∀ a, Q.eval a = Ndep.eval a * M₀.eval a :=
    ⟨Ndep.mul M₀, fun a => PosPoly.eval_mul Ndep M₀ a⟩
  obtain ⟨β1, hβ1, hq1⟩ := posPoly_refA_mul_rpow_neg_le Q1 hpm1 (show (0 : ℝ) < 1 / 16 by norm_num)
  obtain ⟨Q2, hQ2_eval⟩ : ∃ Q : PosPoly, ∀ a, Q.eval a = 64 * (Cqρ + 1) * (1 + a) / cBlo :=
    ⟨PosPoly.oneAddPow (64 * (Cqρ + 1) / cBlo) (by positivity) 1,
      fun a => by simp only [PosPoly.eval_oneAddPow, pow_one]; ring⟩
  obtain ⟨β2, hβ2, hq2⟩ := posPoly_refA_mul_rpow_neg_le Q2 hpm1 (show (0 : ℝ) < 1 / 16 by norm_num)
  set βre := max (max (max βref β1) β2) (max (10 ^ 6 * (Cf + 2)) 100)
  have hβre_gt1 : 1 < βre := lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨βre, hβre_gt1, fun F T y hβ hK1 hK2 hh x hx hF0 hFcap hv => ?_⟩
  have hβref' : βref ≤ y.β := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hβ
  have hβ1' : β1 ≤ y.β := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hβ
  have hβ2' : β2 ≤ y.β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hβCf : 10 ^ 6 * (Cf + 2) ≤ y.β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
  have hβ100 : 100 ≤ y.β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ
  have hR := hRef ν hν y.β hβref'
  have hRx := hR.2.2.2.2.2.2.2.2.2.2.2.2.2.2 x hx
  set a := refA ν y.β
  set P := refP ν y.β
  set B := y.B ρ
  set d := refDepth ν y.β x
  have ha0 : 0 < a := by linarith [hR.1]
  have hβ0 : 0 < y.β := by linarith [hβ100]
  have hP0 : 0 < P := lt_of_lt_of_le hβ0 hR.2.2.2.1
  have hP1 : 1 < P := by linarith [hβ100, hR.2.2.2.1]
  have hB_lo : cBlo * y.β ^ pExp ρ ≤ B := by
    have hb := (chartB_bounds hρ hKm hK1 hK2 hβ0).1
    have hdiv : (y.β / ((ρ : ℝ) * Kplus)) ^ pExp ρ = cBlo * y.β ^ pExp ρ := by
      rw [div_rpow hβ0.le (mul_pos hρ0 hKp0).le, hcBlo_def, Real.rpow_neg (mul_pos hρ0 hKp0).le]; ring
    change cBlo * y.β ^ pExp ρ ≤ chartB ρ y.β y.K
    linarith
  have hB_pos : 0 < B := lt_of_lt_of_le (mul_pos hcBlo_pos (Real.rpow_pos_of_pos hβ0 _)) hB_lo
  have hNΔ : Ndep.eval a * deltaScale M₀ ρ a y.β ≤ 1 / 16 := by
    have h1 := hq1 ν hν y.β hβ1'
    rw [hQ1_eval] at h1
    unfold deltaScale
    have heq : Ndep.eval a * (M₀.eval a * y.β ^ (1 - pExp ρ)) =
        Ndep.eval a * M₀.eval a * y.β ^ (-(pExp ρ - 1)) := by
      rw [show 1 - pExp ρ = -(pExp ρ - 1) by ring]; ring
    rw [heq]; exact h1
  have hd_pos : 0 ≤ d := by
    have h1 : 0 ≤ Real.log P := Real.log_nonneg hP1.le
    have h2 : 0 ≤ (Kc / 8) * Real.log P := by positivity
    exact h2.trans hRx.2.2.2.2.2.2.2.1
  have hv_le : |y.rawZv ν ρ T x| ≤ (1 / 16) * (1 + d) :=
    hv.trans (mul_le_mul_of_nonneg_right hNΔ (by linarith))
  have hyh_le : |y.yh ν x| ≤ d + 17 := by
    unfold ChartState.yh ChartState.Wh
    have hrew : profW ν y.β x - (calW y.β + 2 * y.h) = (profW ν y.β x - calW y.β) - 2 * y.h := by ring
    rw [hrew]
    exact (abs_sub _ _).trans (by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith [hRx.2.2.2.2.2.2.2.2.2, hh])
  have hz_le : |y.yh ν x + y.rawZv ν ρ T x| ≤ 2 * d + 18 :=
    (abs_add_le _ _).trans (by linarith)
  have hz_le_P : |y.yh ν x + y.rawZv ν ρ T x| ≤ 4 * P := by
    have : (38 : ℝ) ≤ 2 * P := by linarith [hβ100, hR.2.2.2.1]
    linarith [hRx.2.2.2.2.2.2.2.2.1]
  have hz_over_B : (Cqρ + 1) * |y.yh ν x + y.rawZv ν ρ T x| / B ≤ 1 / 32 := by
    have h1 := hq2 ν hν y.β hβ2'
    rw [hQ2_eval] at h1
    have hnum : (Cqρ + 1) * |y.yh ν x + y.rawZv ν ρ T x| ≤ 8 * (Cqρ + 1) * y.β * a := by
      have hP_le : P ≤ 2 * y.β * a := hR.2.2.2.2.1
      have : |y.yh ν x + y.rawZv ν ρ T x| ≤ 8 * y.β * a := by linarith
      have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ Cqρ + 1)
      linarith
    calc (Cqρ + 1) * |y.yh ν x + y.rawZv ν ρ T x| / B
        ≤ 8 * (Cqρ + 1) * y.β * a / (cBlo * y.β ^ pExp ρ) :=
          div_le_div₀ (by positivity) hnum (mul_pos hcBlo_pos (Real.rpow_pos_of_pos hβ0 _)) hB_lo
      _ = (8 * (Cqρ + 1) * a / cBlo) * y.β ^ (-(pExp ρ - 1)) := by
          rw [Real.rpow_neg hβ0.le, Real.rpow_sub hβ0, Real.rpow_one, div_eq_mul_inv, inv_div]
          field_simp [hβ0.ne', hcBlo_pos.ne', (Real.rpow_pos_of_pos hβ0 (pExp ρ)).ne']
      _ ≤ (1 / 8) * (64 * (Cqρ + 1) * (1 + a) / cBlo * y.β ^ (-(pExp ρ - 1))) := by
          have hpos : 0 ≤ y.β ^ (-(pExp ρ - 1)) := (Real.rpow_pos_of_pos hβ0 _).le
          have hcoef : 8 * (Cqρ + 1) * a / cBlo ≤ (1 / 8) * (64 * (Cqρ + 1) * (1 + a) / cBlo) := by
            rw [show (1 / 8) * (64 * (Cqρ + 1) * (1 + a) / cBlo) = 8 * (Cqρ + 1) * (1 + a) / cBlo by ring]
            exact div_le_div_of_nonneg_right (by nlinarith [hCqρ_nn]) hcBlo_pos.le
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hcoef hpos
      _ ≤ (1 / 8) * (1 / 16) := mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ ≤ 1 / 32 := by norm_num
  have hz_half : |y.yh ν x + y.rawZv ν ρ T x| ≤ (ρ : ℝ) * B / 2 := by
    have h1 : |y.yh ν x + y.rawZv ν ρ T x| / B ≤ 1 / 32 := by
      calc |y.yh ν x + y.rawZv ν ρ T x| / B
          ≤ (Cqρ + 1) * |y.yh ν x + y.rawZv ν ρ T x| / B :=
            div_le_div_of_nonneg_right (by nlinarith [hCqρ_nn, abs_nonneg (y.yh ν x + y.rawZv ν ρ T x)]) hB_pos.le
        _ ≤ 1 / 32 := hz_over_B
    have h2 := (div_le_iff₀ hB_pos).mp h1
    nlinarith [hρ2, hB_pos]
  have hQB_bd : |lawQB ρ B (y.yh ν x + y.rawZv ν ρ T x)| ≤ (1 / 16) * d + 2 := by
    have hlaw_eq : lawQB ρ B (y.yh ν x + y.rawZv ν ρ T x) =
        B * ((1 + (y.yh ν x + y.rawZv ν ρ T x) / ((ρ : ℝ) * B)) ^ (ρ : ℝ) - 1) -
          (y.yh ν x + y.rawZv ν ρ T x) := by
      unfold lawQB; rw [Real.rpow_natCast]
    rw [hlaw_eq]
    have hqb := QB_bound (by linarith [hρ2]) hB_pos hz_half
    have hrew : (ρ : ℝ) * ((ρ : ℝ) - 1) * ((1 / 2 : ℝ) ^ ((ρ : ℝ) - 2) + (3 / 2 : ℝ) ^ ((ρ : ℝ) - 2)) *
        (y.yh ν x + y.rawZv ν ρ T x) ^ 2 / ((ρ : ℝ) ^ 2 * B) =
        (Cqρ * |y.yh ν x + y.rawZv ν ρ T x| / B) * |y.yh ν x + y.rawZv ν ρ T x| := by
      rw [← sq_abs (y.yh ν x + y.rawZv ν ρ T x)]; dsimp only [Cqρ]; field_simp [hρ0.ne', hB_pos.ne']
    rw [hrew] at hqb
    have hfac : Cqρ * |y.yh ν x + y.rawZv ν ρ T x| / B ≤ 1 / 32 :=
      (div_le_div_of_nonneg_right (by nlinarith [abs_nonneg (y.yh ν x + y.rawZv ν ρ T x)]) hB_pos.le).trans hz_over_B
    calc |B * ((1 + (y.yh ν x + y.rawZv ν ρ T x) / ((ρ : ℝ) * B)) ^ (ρ : ℝ) - 1) - (y.yh ν x + y.rawZv ν ρ T x)|
        ≤ (1 / 32) * |y.yh ν x + y.rawZv ν ρ T x| :=
          hqb.trans (mul_le_mul_of_nonneg_right hfac (abs_nonneg _))
      _ ≤ (1 / 32) * (2 * d + 18) := mul_le_mul_of_nonneg_left hz_le (by norm_num)
      _ ≤ (1 / 16) * d + 2 := by linarith
  -- Bound `|rawReactRem|`!
  have hexp_arg : y.rawZv ν ρ T x + lawQB ρ B (y.yh ν x + y.rawZv ν ρ T x) ≤ d / 8 + 3 := by
    linarith [(abs_le.mp hv_le).2, (abs_le.mp hQB_bd).2]
  have hE_exp : profEvalE ν y.β x * Real.exp (y.rawZv ν ρ T x + lawQB ρ B (y.yh ν x + y.rawZv ν ρ T x)) ≤
      10 ^ 4 * Real.exp 3 * P ^ 2 * Real.exp (-(7 / 8 * d)) := by
    calc profEvalE ν y.β x * Real.exp (y.rawZv ν ρ T x + lawQB ρ B (y.yh ν x + y.rawZv ν ρ T x))
        ≤ (10 ^ 4 * P ^ 2 * Real.exp (-d)) * Real.exp (d / 8 + 3) :=
          mul_le_mul hRx.2.2.2.2.2.2.1 (Real.exp_le_exp.mpr hexp_arg) (Real.exp_pos _).le (by positivity)
      _ = 10 ^ 4 * Real.exp 3 * P ^ 2 * (Real.exp (-d) * Real.exp (d / 8)) := by
          rw [Real.exp_add]; ring
      _ = 10 ^ 4 * Real.exp 3 * P ^ 2 * Real.exp (-(7 / 8 * d)) := by
          rw [← Real.exp_add]; congr 2; ring
  have hE_f : profEvalE ν y.β x * profF ν y.β x ≤ 10 ^ 4 * P ^ 2 * Real.exp (-(7 / 8 * d)) * (2 * P) := by
    have hd_78 : Real.exp (-d) ≤ Real.exp (-(7 / 8 * d)) := Real.exp_le_exp.mpr (by linarith)
    calc profEvalE ν y.β x * profF ν y.β x
        ≤ (10 ^ 4 * P ^ 2 * Real.exp (-d)) * (2 * y.β) :=
          mul_le_mul hRx.2.2.2.2.2.2.1 hRx.2.1 hRx.1.le (by positivity)
      _ ≤ (10 ^ 4 * P ^ 2 * Real.exp (-(7 / 8 * d))) * (2 * P) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hd_78 (by positivity)) (by linarith [hR.2.2.2.1]) (by positivity) (by positivity)
  have hRe_tri : |rawReactRem ν ρ F T y x| ≤
      profEvalE ν y.β x * Real.exp (y.rawZv ν ρ T x + lawQB ρ B (y.yh ν x + y.rawZv ν ρ T x)) * (Cf * P) +
      profEvalE ν y.β x * profF ν y.β x := by
    unfold rawReactRem
    dsimp only
    have hF_eq : profF ν y.β x + y.rawZu ν ρ F x = y.fullFuel ν ρ F x := by
      unfold ChartState.rawZu ChartState.fullFuel; ring
    rw [hF_eq]
    have hEpos : 0 < profEvalE ν y.β x := Real.exp_pos _
    have h1 : |profEvalE ν y.β x * (y.fullFuel ν ρ F x *
        Real.exp (y.rawZv ν ρ T x + lawQB ρ B (y.yh ν x + y.rawZv ν ρ T x)) - profF ν y.β x)| ≤
        profEvalE ν y.β x * (y.fullFuel ν ρ F x *
          Real.exp (y.rawZv ν ρ T x + lawQB ρ B (y.yh ν x + y.rawZv ν ρ T x)) + profF ν y.β x) := by
      rw [abs_mul, abs_of_pos hEpos]
      apply mul_le_mul_of_nonneg_left _ hEpos.le
      exact (abs_sub _ _).trans (by
        rw [abs_of_nonneg (mul_nonneg hF0 (Real.exp_pos _).le), abs_of_nonneg hRx.1.le])
    have hF_leP : y.fullFuel ν ρ F x ≤ Cf * P := hFcap.trans (mul_le_mul_of_nonneg_left hR.2.2.2.1 hCf.le)
    calc |profEvalE ν y.β x * (y.fullFuel ν ρ F x *
          Real.exp (y.rawZv ν ρ T x + lawQB ρ B (y.yh ν x + y.rawZv ν ρ T x)) - profF ν y.β x)|
        ≤ profEvalE ν y.β x * Real.exp (y.rawZv ν ρ T x + lawQB ρ B (y.yh ν x + y.rawZv ν ρ T x)) *
            y.fullFuel ν ρ F x + profEvalE ν y.β x * profF ν y.β x := by linarith
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left hF_leP
            (mul_pos hEpos (Real.exp_pos (y.rawZv ν ρ T x + lawQB ρ B (y.yh ν x + y.rawZv ν ρ T x)))).le
          linarith
  have he3_le : Real.exp 3 ≤ 100 := by
    have h1 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h1]
    have h2 : Real.exp 1 ^ 3 ≤ (2.8 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 3
    norm_num at h2; linarith
  have hexp_d : Real.exp (-(7 / 8 * d)) ≤ P ^ (-(J + 4)) := by
    rw [Real.rpow_def_of_pos hP0]
    apply Real.exp_le_exp.mpr
    have h1 : (J + 4) * Real.log P ≤ (7 * Kc / 64) * Real.log P :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.log_nonneg hP1.le)
    linarith [hRx.2.2.2.2.2.2.2.1]
  have hRe_1 : |rawReactRem ν ρ F T y x| ≤ 10 ^ 6 * (Cf + 2) * P ^ 3 * Real.exp (-(7 / 8 * d)) := by
    have h1 : 10 ^ 4 * Real.exp 3 * P ^ 2 * Real.exp (-(7 / 8 * d)) * (Cf * P) ≤
        10 ^ 6 * Cf * P ^ 3 * Real.exp (-(7 / 8 * d)) := by
      have := mul_le_mul_of_nonneg_right he3_le (show 0 ≤ 10 ^ 4 * Cf * P ^ 3 * Real.exp (-(7 / 8 * d)) by positivity)
      linarith
    have h2 : 10 ^ 4 * P ^ 2 * Real.exp (-(7 / 8 * d)) * (2 * P) ≤ 10 ^ 6 * 2 * P ^ 3 * Real.exp (-(7 / 8 * d)) := by
      have : 0 ≤ P ^ 3 * Real.exp (-(7 / 8 * d)) := by positivity
      linarith
    have h3 : profEvalE ν y.β x * Real.exp (y.rawZv ν ρ T x + lawQB ρ B (y.yh ν x + y.rawZv ν ρ T x)) * (Cf * P) ≤
        10 ^ 4 * Real.exp 3 * P ^ 2 * Real.exp (-(7 / 8 * d)) * (Cf * P) :=
      mul_le_mul_of_nonneg_right hE_exp (by positivity)
    linarith [hRe_tri, h3, h1, hE_f, h2]
  have hCfP : 10 ^ 6 * (Cf + 2) ≤ P := hβCf.trans hR.2.2.2.1
  calc |rawReactRem ν ρ F T y x|
      ≤ 10 ^ 6 * (Cf + 2) * P ^ 3 * P ^ (-(J + 4)) :=
        hRe_1.trans (mul_le_mul_of_nonneg_left hexp_d (by positivity))
    _ ≤ P * P ^ 3 * P ^ (-(J + 4)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCfP (by positivity)) (Real.rpow_pos_of_pos hP0 _).le
    _ = P ^ (4 : ℝ) * P ^ (-(J + 4)) := by
        rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]; ring
    _ = P ^ (-J) := by rw [← Real.rpow_add hP0]; congr 1; ring

/-! ### Elementary pointwise-to-mass inequalities on `[0, ζ]` -/

set_option maxHeartbeats 600000 in
/-- From weighted derivative supremum bounds on `[0, ζ]` (`0 ≤ ζ ≤ 1`), derives all five
`coldgradv5:physical` pointwise and integral conclusions. -/
private lemma cold_pointwise_to_mass {ν a P μ Δ ζ Cu Cv Cref : ℝ}
    (hν : ν ∈ Icc (1 / 2 : ℝ) 1) (ha : 1 ≤ a) (hP : 1 ≤ P) (hμ : 0 < μ) (hΔ : 0 < Δ)
    (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (hCu : 0 ≤ Cu) (hCv : 0 ≤ Cv) (hCref : 1 ≤ Cref)
    (hP_lo : Real.exp (a / 2) ≤ P) (hP_hi : P ≤ 4 * √a * Real.exp (a / 2))
    (hμ_exp : Real.exp (a / (2 * ν)) ≤ Cref * a ^ 6 / μ)
    {u v : ℝ → ℝ}
    (hdu_cont : ContinuousOn (deriv u) (Icc 0 ζ))
    (hdv_cont : ContinuousOn (deriv v) (Icc 0 ζ))
    (hu_bd : ∀ x ∈ Icc 0 ζ, gwNu a ν x * |deriv u x| ≤ Cu * μ * P * Δ)
    (hv_bd : ∀ x ∈ Icc 0 ζ, gw a x * |deriv v x| ≤ Cv * Δ) :
    let Du := dilOp u
    let Dv := dilOp v
    (∀ x ∈ Icc 0 ζ,
      |Du x| ≤ Cu * μ * P * Δ / gwNu a ν x ∧
      |Dv x| ≤ Cv * (2 + a) * Δ * (1 + x ^ 2 / gw a x)) ∧
    √(∫ x in Icc 0 ζ, (Du x ^ 2 + Dv x ^ 2) * gw a x) ≤
      (2 * Cref * a ^ 7 * Cu + 4 * Cv * (2 + a)) * √P * Δ ∧
    (∫ x in Icc 0 ζ, gwNu a ν x * |Du x|) ≤ Cu * μ * P * Δ ∧
    √(∫ x in Icc 0 ζ, Du x ^ 2 * gwNu a ν x) ≤ Cref * a ^ 3 * Cu * √μ * P * Δ := by
  have hνpos : 0 < ν := by linarith [hν.1]
  have ha0 : 0 < a := by linarith
  have hP0 : 0 < P := by linarith
  have hDu_cont : ContinuousOn (dilOp u) (Icc 0 ζ) :=
    (continuousOn_id.mul hdu_cont).neg
  have hDv_cont : ContinuousOn (dilOp v) (Icc 0 ζ) :=
    (continuousOn_id.mul hdv_cont).neg
  -- 1. Pointwise `|Du x|` and `|Dv x|`
  have hpt : ∀ x ∈ Icc 0 ζ,
      |dilOp u x| ≤ Cu * μ * P * Δ / gwNu a ν x ∧
      |dilOp v x| ≤ Cv * (2 + a) * Δ * (1 + x ^ 2 / gw a x) := by
    intro x hx
    have hx1 : x ≤ 1 := hx.2.trans hζ1
    constructor
    · unfold dilOp
      have hgwNu_pos : 0 < gwNu a ν x := Real.exp_pos _
      rw [abs_neg, abs_mul, abs_of_nonneg hx.1, le_div_iff₀ hgwNu_pos]
      calc x * |deriv u x| * gwNu a ν x = x * (gwNu a ν x * |deriv u x|) := by ring
        _ ≤ 1 * (Cu * μ * P * Δ) := mul_le_mul hx1 (hu_bd x hx) (mul_nonneg hgwNu_pos.le (abs_nonneg _)) zero_le_one
        _ = Cu * μ * P * Δ := one_mul _
    · unfold dilOp
      rw [abs_neg, abs_mul, abs_of_nonneg hx.1]
      have hdv_x : |deriv v x| ≤ Cv * Δ / gw a x := (le_div_iff₀ (gw_pos a x)).mpr (by linarith [hv_bd x hx])
      have hx_gw : x / gw a x ≤ (2 + a) * (1 + x ^ 2 / gw a x) := by
        rcases le_or_gt x (1 / √a) with hsmall | hbig
        · have hax2 : a * x ^ 2 / 2 ≤ 1 / 2 := by
            have hsq : x ^ 2 ≤ (1 / √a) ^ 2 := pow_le_pow_left₀ hx.1 hsmall 2
            rw [div_pow, one_pow, Real.sq_sqrt ha0.le] at hsq
            have := mul_le_mul_of_nonneg_left hsq ha0.le
            rw [mul_one_div_cancel ha0.ne'] at this
            linarith
          have hgw_inv : (gw a x)⁻¹ ≤ 2 := by
            unfold gw; rw [← Real.exp_neg, neg_div, neg_neg]
            have he : Real.exp (1 / 2 : ℝ) ≤ 2 := by
              have : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
              nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]
            exact (Real.exp_le_exp.mpr hax2).trans he
          have h1 : x / gw a x ≤ 2 := by
            rw [div_eq_mul_inv]
            calc x * (gw a x)⁻¹ ≤ 1 * 2 := mul_le_mul hx1 hgw_inv (inv_nonneg.mpr (gw_pos a x).le) zero_le_one
              _ = 2 := one_mul _
          have hnn : 0 ≤ x ^ 2 / gw a x := div_nonneg (sq_nonneg x) (gw_pos a x).le
          nlinarith [ha, hnn]
        · have hx_le_sq : x ≤ √a * x ^ 2 := by
            have h1 : 1 ≤ √a * x := by
              have := (div_lt_iff₀ (Real.sqrt_pos.mpr ha0)).mp hbig
              linarith
            have h2 := mul_le_mul_of_nonneg_right h1 hx.1
            linarith
          have hsqa : √a ≤ a := by rw [Real.sqrt_le_left ha0.le]; nlinarith [ha]
          have h1 : x / gw a x ≤ a * (x ^ 2 / gw a x) := by
            rw [mul_div_assoc']
            exact div_le_div_of_nonneg_right (hx_le_sq.trans (mul_le_mul_of_nonneg_right hsqa (sq_nonneg x))) (gw_pos a x).le
          have hnn : 0 ≤ x ^ 2 / gw a x := div_nonneg (sq_nonneg x) (gw_pos a x).le
          nlinarith [ha, hnn]
      calc x * |deriv v x| ≤ x * (Cv * Δ / gw a x) := mul_le_mul_of_nonneg_left hdv_x hx.1
        _ = Cv * Δ * (x / gw a x) := by ring
        _ ≤ Cv * Δ * ((2 + a) * (1 + x ^ 2 / gw a x)) := mul_le_mul_of_nonneg_left hx_gw (by positivity)
        _ = Cv * (2 + a) * Δ * (1 + x ^ 2 / gw a x) := by ring
  -- 2. Weighted `L¹(m_ν)` mass of `Du`
  have hL1 : (∫ x in Icc 0 ζ, gwNu a ν x * |dilOp u x|) ≤ Cu * μ * P * Δ := by
    have hcont : ContinuousOn (fun x => gwNu a ν x * |dilOp u x|) (Icc 0 ζ) :=
      (Real.continuous_exp.comp (by fun_prop)).continuousOn.mul (continuous_abs.comp_continuousOn hDu_cont)
    have h1 := setIntegral_mono_on hcont.integrableOn_Icc
      (integrableOn_const (C := Cu * μ * P * Δ) (hs := (measure_Icc_lt_top (μ := volume)).ne))
      measurableSet_Icc fun x hx => by
        have h := (hpt x hx).1
        have hgwNu_pos : 0 < gwNu a ν x := Real.exp_pos _
        rw [le_div_iff₀ hgwNu_pos] at h
        rwa [mul_comm] at h
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hζ0, sub_zero] at h1
    exact h1.trans (mul_le_of_le_one_left (by positivity) hζ1)
  -- 3. `L²(m_ν)` norm of `Du`
  have hL2_nu : √(∫ x in Icc 0 ζ, dilOp u x ^ 2 * gwNu a ν x) ≤ Cref * a ^ 3 * Cu * √μ * P * Δ := by
    have hcont : ContinuousOn (fun x => dilOp u x ^ 2 * gwNu a ν x) (Icc 0 ζ) :=
      (hDu_cont.pow 2).mul (Real.continuous_exp.comp (by fun_prop)).continuousOn
    have hpt_sq : ∀ x ∈ Icc 0 ζ, dilOp u x ^ 2 * gwNu a ν x ≤ (Cref * a ^ 3 * Cu * √μ * P * Δ) ^ 2 := by
      intro x hx
      have h1 : dilOp u x ^ 2 ≤ (Cu * μ * P * Δ) ^ 2 / gwNu a ν x ^ 2 := by
        rw [← sq_abs, ← div_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hpt x hx).1 2
      have h2 : dilOp u x ^ 2 * gwNu a ν x ≤ (Cu * μ * P * Δ) ^ 2 / gwNu a ν x := by
        have hgw_pos : 0 < gwNu a ν x := Real.exp_pos _
        have hm := mul_le_mul_of_nonneg_right h1 hgw_pos.le
        have heq : (Cu * μ * P * Δ) ^ 2 / gwNu a ν x ^ 2 * gwNu a ν x = (Cu * μ * P * Δ) ^ 2 / gwNu a ν x := by
          field_simp [hgw_pos.ne']
        linarith
      have hinv : (gwNu a ν x)⁻¹ ≤ Cref * a ^ 6 / μ := by
        unfold gwNu; rw [neg_div, Real.exp_neg, inv_inv]
        have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2, hζ1]
        have hle : a / ν * x ^ 2 / 2 ≤ a / (2 * ν) := by
          rw [show a / ν * x ^ 2 / 2 = a * x ^ 2 / (2 * ν) by ring]
          exact div_le_div_of_nonneg_right (by nlinarith [hx2, ha0]) (by positivity)
        exact (Real.exp_le_exp.mpr hle).trans hμ_exp
      calc dilOp u x ^ 2 * gwNu a ν x
          ≤ (Cu * μ * P * Δ) ^ 2 * (Cref * a ^ 6 / μ) := by
            rw [div_eq_mul_inv] at h2
            exact h2.trans (mul_le_mul_of_nonneg_left hinv (sq_nonneg _))
        _ = Cref * a ^ 6 * Cu ^ 2 * μ * P ^ 2 * Δ ^ 2 := by field_simp [hμ.ne']
        _ ≤ Cref ^ 2 * a ^ 6 * Cu ^ 2 * μ * P ^ 2 * Δ ^ 2 := by
            have hC : Cref ≤ Cref ^ 2 := by nlinarith [hCref]
            have hnn : 0 ≤ a ^ 6 * Cu ^ 2 * μ * P ^ 2 * Δ ^ 2 := by positivity
            nlinarith
        _ = (Cref * a ^ 3 * Cu * √μ * P * Δ) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hμ.le]; ring
    have h1 := setIntegral_mono_on hcont.integrableOn_Icc
      (integrableOn_const (C := (Cref * a ^ 3 * Cu * √μ * P * Δ) ^ 2) (hs := (measure_Icc_lt_top (μ := volume)).ne))
      measurableSet_Icc hpt_sq
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hζ0, sub_zero] at h1
    have h2 := h1.trans (mul_le_of_le_one_left (sq_nonneg _) hζ1)
    calc √(∫ x in Icc 0 ζ, dilOp u x ^ 2 * gwNu a ν x)
        ≤ √((Cref * a ^ 3 * Cu * √μ * P * Δ) ^ 2) := Real.sqrt_le_sqrt h2
      _ = Cref * a ^ 3 * Cu * √μ * P * Δ := Real.sqrt_sq (by positivity)
  -- 4. `L²(m₁)` norm of `(Du, Dv)`
  have hL2_1 : √(∫ x in Icc 0 ζ, (dilOp u x ^ 2 + dilOp v x ^ 2) * gw a x) ≤
      (2 * Cref * a ^ 7 * Cu + 4 * Cv * (2 + a)) * √P * Δ := by
    have hcont : ContinuousOn (fun x => (dilOp u x ^ 2 + dilOp v x ^ 2) * gw a x) (Icc 0 ζ) :=
      ((hDu_cont.pow 2).add (hDv_cont.pow 2)).mul (continuous_gw a).continuousOn
    have hpt_sq : ∀ x ∈ Icc 0 ζ,
        (dilOp u x ^ 2 + dilOp v x ^ 2) * gw a x ≤ ((2 * Cref * a ^ 7 * Cu + 4 * Cv * (2 + a)) * √P * Δ) ^ 2 := by
      intro x hx
      have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2, hζ1]
      have hgw_le1 : gw a x ≤ 1 := gw_le_one' ha0.le x
      -- Fuel piece: `Du^2 * gw a x ≤ (Cu μ P Δ)^2 * (gw a x / gwNu a ν x ^ 2)`
      -- Note `gw a x / gwNu a ν x ^ 2 = exp((2/ν - 1) * a x^2 / 2) ≤ exp((2/ν - 1) * a / 2) = exp(a / ν) * exp(-a / 2)`!
      have hu_piece : dilOp u x ^ 2 * gw a x ≤ (2 * Cref * a ^ 7 * Cu * √P * Δ) ^ 2 := by
        have h1 : dilOp u x ^ 2 ≤ (Cu * μ * P * Δ) ^ 2 / gwNu a ν x ^ 2 := by
          rw [← sq_abs, ← div_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hpt x hx).1 2
        have hrat : gw a x / gwNu a ν x ^ 2 ≤ (Cref * a ^ 6 / μ) ^ 2 * (4 * a / P) := by
          have h2ν1 : 0 ≤ 2 / ν - 1 := by
            have h1 : 1 ≤ 1 / ν := by rw [le_div_iff₀ hνpos]; linarith [hν.2]
            have h2 : 2 / ν = 2 * (1 / ν) := by ring
            linarith
          have heq : gw a x / gwNu a ν x ^ 2 = Real.exp ((2 / ν - 1) * (a * x ^ 2 / 2)) := by
            unfold gw gwNu
            rw [← Real.exp_nat_mul, ← Real.exp_sub]
            congr 1; field_simp [hνpos.ne']; ring
          rw [heq]
          have hmono : Real.exp ((2 / ν - 1) * (a * x ^ 2 / 2)) ≤ Real.exp ((2 / ν - 1) * (a / 2)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by nlinarith [hx2, ha0]) h2ν1)
          have hsplit : Real.exp ((2 / ν - 1) * (a / 2)) = Real.exp (a / (2 * ν)) ^ 2 * Real.exp (-(a / 2)) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; field_simp [hνpos.ne']; ring
          have hexp_neg : Real.exp (-(a / 2)) ≤ 4 * a / P := by
            rw [le_div_iff₀ hP0, Real.exp_neg]
            have hmul := mul_le_mul_of_nonneg_left hP_hi (Real.exp_pos (-(a / 2))).le
            rw [Real.exp_neg] at hmul
            have hinv : (Real.exp (a / 2))⁻¹ * (4 * √a * Real.exp (a / 2)) = 4 * √a := by
              field_simp [(Real.exp_pos (a / 2)).ne']
            have hsqa : √a ≤ a := by rw [Real.sqrt_le_left ha0.le]; nlinarith [ha]
            linarith
          rw [hsplit] at hmono
          exact hmono.trans (mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le hμ_exp 2) hexp_neg
            (Real.exp_pos _).le (sq_nonneg _))
        calc dilOp u x ^ 2 * gw a x
            ≤ (Cu * μ * P * Δ) ^ 2 * (gw a x / gwNu a ν x ^ 2) := by
              have := mul_le_mul_of_nonneg_right h1 (gw_pos a x).le
              linarith [show (Cu * μ * P * Δ) ^ 2 / gwNu a ν x ^ 2 * gw a x =
                (Cu * μ * P * Δ) ^ 2 * (gw a x / gwNu a ν x ^ 2) by ring]
          _ ≤ (Cu * μ * P * Δ) ^ 2 * ((Cref * a ^ 6 / μ) ^ 2 * (4 * a / P)) :=
              mul_le_mul_of_nonneg_left hrat (sq_nonneg _)
          _ = 4 * Cref ^ 2 * a ^ 13 * Cu ^ 2 * P * Δ ^ 2 := by field_simp [hμ.ne', hP0.ne']
          _ ≤ 4 * Cref ^ 2 * a ^ 14 * Cu ^ 2 * P * Δ ^ 2 := by
              have h13 : a ^ 13 ≤ a ^ 14 := pow_le_pow_right₀ ha (by norm_num)
              have hnn : 0 ≤ 4 * Cref ^ 2 * Cu ^ 2 * P * Δ ^ 2 := by positivity
              nlinarith
          _ = (2 * Cref * a ^ 7 * Cu * √P * Δ) ^ 2 := by
              rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hP0.le]; ring
      -- Temp piece: `Dv^2 * gw a x ≤ (Cv * (2 + a) * Δ)^2 * (1 + x^2 / gw a x)^2 * gw a x ≤ 4 * (Cv * (2 + a) * Δ)^2 * P`
      have hv_piece : dilOp v x ^ 2 * gw a x ≤ (4 * Cv * (2 + a) * √P * Δ) ^ 2 := by
        have h1 : dilOp v x ^ 2 ≤ (Cv * (2 + a) * Δ) ^ 2 * (1 + x ^ 2 / gw a x) ^ 2 := by
          rw [← sq_abs, ← mul_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hpt x hx).2 2
        have hgw_inv_le : (gw a x)⁻¹ ≤ P := by
          unfold gw; rw [← Real.exp_neg, neg_div, neg_neg]
          exact (Real.exp_le_exp.mpr (by nlinarith [hx2, ha0])).trans hP_lo
        have h2 : (1 + x ^ 2 / gw a x) ^ 2 * gw a x ≤ 4 * P := by
          have hsq : (1 + x ^ 2 / gw a x) ^ 2 ≤ 2 * (1 + (x ^ 2 / gw a x) ^ 2) := by
            nlinarith [sq_nonneg (1 - x ^ 2 / gw a x)]
          have hterm : (x ^ 2 / gw a x) ^ 2 * gw a x ≤ P := by
            have heq : (x ^ 2 / gw a x) ^ 2 * gw a x = x ^ 4 * (gw a x)⁻¹ := by
              field_simp [(gw_pos a x).ne']
            rw [heq]
            have hx4 : x ^ 4 ≤ 1 := by
              calc x ^ 4 = (x ^ 2) ^ 2 := by ring
                _ ≤ 1 ^ 2 := pow_le_pow_left₀ (sq_nonneg x) hx2 2
                _ = 1 := one_pow 2
            calc x ^ 4 * (gw a x)⁻¹ ≤ 1 * P := mul_le_mul hx4 hgw_inv_le (inv_nonneg.mpr (gw_pos a x).le) zero_le_one
              _ = P := one_mul _
          have hm := mul_le_mul_of_nonneg_right hsq (gw_pos a x).le
          nlinarith [hgw_le1, hP]
        calc dilOp v x ^ 2 * gw a x
            ≤ (Cv * (2 + a) * Δ) ^ 2 * ((1 + x ^ 2 / gw a x) ^ 2 * gw a x) := by
              have := mul_le_mul_of_nonneg_right h1 (gw_pos a x).le; linarith
          _ ≤ (Cv * (2 + a) * Δ) ^ 2 * (4 * P) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
          _ ≤ 16 * (Cv * (2 + a) * Δ) ^ 2 * P := by
              have hnn : 0 ≤ (Cv * (2 + a) * Δ) ^ 2 * P := by positivity
              linarith
          _ = (4 * Cv * (2 + a) * √P * Δ) ^ 2 := by
              rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hP0.le]; ring
      have hA_nn : 0 ≤ 2 * Cref * a ^ 7 * Cu * √P * Δ := by positivity
      have hB_nn : 0 ≤ 4 * Cv * (2 + a) * √P * Δ := by positivity
      have hsum_sq : (2 * Cref * a ^ 7 * Cu * √P * Δ) ^ 2 + (4 * Cv * (2 + a) * √P * Δ) ^ 2 ≤
          ((2 * Cref * a ^ 7 * Cu + 4 * Cv * (2 + a)) * √P * Δ) ^ 2 := by
        nlinarith [mul_nonneg hA_nn hB_nn]
      linarith
    have h1 := setIntegral_mono_on hcont.integrableOn_Icc
      (integrableOn_const (C := ((2 * Cref * a ^ 7 * Cu + 4 * Cv * (2 + a)) * √P * Δ) ^ 2) (hs := (measure_Icc_lt_top (μ := volume)).ne))
      measurableSet_Icc hpt_sq
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hζ0, sub_zero] at h1
    have h2 := h1.trans (mul_le_of_le_one_left (sq_nonneg _) hζ1)
    calc √(∫ x in Icc 0 ζ, (dilOp u x ^ 2 + dilOp v x ^ 2) * gw a x)
        ≤ √(((2 * Cref * a ^ 7 * Cu + 4 * Cv * (2 + a)) * √P * Δ) ^ 2) := Real.sqrt_le_sqrt h2
      _ = (2 * Cref * a ^ 7 * Cu + 4 * Cv * (2 + a)) * √P * Δ := Real.sqrt_sq (by positivity)
  exact ⟨hpt, hL2_1, hL1, hL2_nu⟩

/-! ### Section 3: Core theorem `coldgradv5_physical_of_depth_bound` and headline #5 `coldgradv5_physical_of` -/

/-- Helper: even extension of joint continuity of `profF, profW, profF', profW'` from `Icc 0 2` to `Icc (-2) 2`. -/
private lemma refProfile_joint_continuous_symm :
    ∃ βJ : ℝ, 1 < βJ ∧
      ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
        ContinuousOn (fun p : ℝ × ℝ => profF ν p.1 p.2) (Ici βJ ×ˢ Icc (-2) 2) ∧
        ContinuousOn (fun p : ℝ × ℝ => profF' ν p.1 p.2) (Ici βJ ×ˢ Icc (-2) 2) ∧
        ContinuousOn (fun p : ℝ × ℝ => profW ν p.1 p.2) (Ici βJ ×ˢ Icc (-2) 2) ∧
        ContinuousOn (fun p : ℝ × ℝ => profW' ν p.1 p.2) (Ici βJ ×ˢ Icc (-2) 2) := by
  obtain ⟨βJ, hβJ, hJ⟩ := refProfile_joint_continuous
  obtain ⟨βSt, hSt⟩ := steady_profile_family canonColdFamily
  refine ⟨max βJ βSt, lt_of_lt_of_le hβJ (le_max_left _ _), fun ν hν => ?_⟩
  obtain ⟨hJF, hJF', hJW, hJW', _, _⟩ := hJ ν hν 2 (by norm_num)
  have hsub : Ici (max βJ βSt) ⊆ Ici βJ := Ici_subset_Ici.mpr (le_max_left _ _)
  have hmap_abs : MapsTo (fun p : ℝ × ℝ => (p.1, |p.2|)) (Ici (max βJ βSt) ×ˢ Icc (-2) 2) (Ici βJ ×ˢ Icc 0 2) :=
    fun p hp => ⟨hsub hp.1, ⟨abs_nonneg _, abs_le.mpr hp.2⟩⟩
  have habs_cont : Continuous (fun p : ℝ × ℝ => (p.1, |p.2|)) := continuous_fst.prodMk (continuous_abs.comp continuous_snd)
  have hF_c : ContinuousOn (fun p : ℝ × ℝ => profF ν p.1 p.2) (Ici (max βJ βSt) ×ˢ Icc (-2) 2) :=
    (hJF.comp habs_cont.continuousOn hmap_abs).congr fun p _ => by
      dsimp only [Function.comp_apply]; unfold profF; rw [abs_abs]
  have hW_c : ContinuousOn (fun p : ℝ × ℝ => profW ν p.1 p.2) (Ici (max βJ βSt) ×ˢ Icc (-2) 2) :=
    (hJW.comp habs_cont.continuousOn hmap_abs).congr fun p _ => by
      dsimp only [Function.comp_apply]; unfold profW; rw [abs_abs]
  -- For `profF'` and `profW'` (odd, vanishing at `0`), glue `Icc (-2) 0` and `Icc 0 2`!
  have hglue : ∀ g : ℝ → ℝ → ℝ,
      ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (Ici βJ ×ˢ Icc 0 2) →
      (∀ β ≥ max βJ βSt, ∀ x, g β (-x) = -g β x) →
      ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (Ici (max βJ βSt) ×ˢ Icc (-2) 2) := by
    intro g hg hodd
    have hunion : Ici (max βJ βSt) ×ˢ Icc (-2 : ℝ) 2 =
        (Ici (max βJ βSt) ×ˢ Icc (-2) 0) ∪ (Ici (max βJ βSt) ×ˢ Icc 0 2) := by
      ext ⟨β, x⟩; simp only [mem_prod, mem_Ici, mem_Icc, mem_union]
      constructor
      · rintro ⟨hβ, h1, h2⟩
        rcases le_total x 0 with h | h
        · exact Or.inl ⟨hβ, h1, h⟩
        · exact Or.inr ⟨hβ, h, h2⟩
      · rintro (⟨hβ, h1, h2⟩ | ⟨hβ, h1, h2⟩) <;> exact ⟨hβ, by linarith, by linarith⟩
    rw [hunion]
    have hpos : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (Ici (max βJ βSt) ×ˢ Icc 0 2) :=
      hg.mono (prod_mono hsub Subset.rfl)
    have hneg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (Ici (max βJ βSt) ×ˢ Icc (-2) 0) := by
      have h1 : ContinuousOn (fun p : ℝ × ℝ => -g p.1 (-p.2)) (Ici (max βJ βSt) ×ˢ Icc (-2) 0) :=
        (hg.comp (continuous_fst.prodMk continuous_snd.neg).continuousOn
          (fun p (hp : p ∈ Ici (max βJ βSt) ×ˢ Icc (-2) 0) =>
            ⟨hsub hp.1, ⟨show 0 ≤ -p.2 by linarith [hp.2.2], show -p.2 ≤ 2 by linarith [hp.2.1]⟩⟩)).neg
      exact h1.congr fun p hp => by
        dsimp only [Function.comp_apply]; rw [hodd p.1 hp.1 p.2, neg_neg]
    exact hneg.union_of_isClosed hpos (isClosed_Ici.prod isClosed_Icc) (isClosed_Ici.prod isClosed_Icc)
  refine ⟨hF_c, hglue (profF' ν) hJF' fun β hβ x => ?_, hW_c, hglue (profW' ν) hJW' fun β hβ x => ?_⟩
  · have hsp := hSt β ((le_max_right _ _).trans hβ) ν hν
    exact profF'_odd hsp.nf
  · have hsp := hSt β ((le_max_right _ _).trans hβ) ν hν
    exact profW'_odd hsp.nw

/-- Helper: regularity of `rawZu` and `rawZv` on the symmetric box `Icc s₀ s₁ ×ˢ Icc (-2) 2`. -/
private lemma cold_raw_regularity_symm {ν : ℝ} {ρ : ℕ}
    (hν : ν ∈ Icc (1 / 2 : ℝ) 1) (hρ : 2 ≤ ρ) :
    ∃ βreg : ℝ, 1 < βreg ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
        ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
        (∀ t ∈ Icc s₀ s₁, βreg ≤ y.β t) →
        let u : ℝ → ℝ → ℝ := fun t z => (y.state t).rawZu ν ρ F z
        let v : ℝ → ℝ → ℝ := fun t z => (y.state t).rawZv ν ρ T z
        ContinuousOn (y.aEffWithin ν s₀ s₁) (Icc s₀ s₁) ∧
        ContinuousOn (fun t => (y.state t).eps ν ρ) (Icc s₀ s₁) ∧
        (∀ t ∈ Icc s₀ s₁, ∀ x, u t (-x) = u t x ∧ v t (-x) = v t x) ∧
        ContinuousOn (Function.uncurry u) (Icc s₀ s₁ ×ˢ Icc (-2) 2) ∧
        ContinuousOn (Function.uncurry v) (Icc s₀ s₁ ×ˢ Icc (-2) 2) ∧
        ContinuousOn (Function.uncurry (dSpace u)) (Icc s₀ s₁ ×ˢ Icc (-2) 2) ∧
        ContinuousOn (Function.uncurry (dSpace v)) (Icc s₀ s₁ ×ˢ Icc (-2) 2) ∧
        ContinuousOn (Function.uncurry (dSpace2 u)) (Ioo s₀ s₁ ×ˢ Ioo (-2) 2) ∧
        ContinuousOn (Function.uncurry (dSpace2 v)) (Ioo s₀ s₁ ×ˢ Ioo (-2) 2) ∧
        ContinuousOn (Function.uncurry (dTime u)) (Ioo s₀ s₁ ×ˢ Ioo (-2) 2) ∧
        ContinuousOn (Function.uncurry (dTime v)) (Ioo s₀ s₁ ×ˢ Ioo (-2) 2) ∧
        (∀ t ∈ Icc s₀ s₁, ∀ x ∈ Ioo (-2) 2, HasDerivAt (u t) (dSpace u t x) x ∧ HasDerivAt (v t) (dSpace v t x) x) ∧
        (∀ t ∈ Ioo s₀ s₁, ∀ x ∈ Ioo (-2) 2,
          HasDerivAt (dSpace u t) (dSpace2 u t x) x ∧ HasDerivAt (dSpace v t) (dSpace2 v t x) x) ∧
        (∀ t ∈ Ioo s₀ s₁, ∀ x ∈ Ioo (-2) 2,
          HasDerivAt (fun r => u r x) (dTime u t x) t ∧ HasDerivAt (fun r => v r x) (dTime v t x) t) ∧
        (∀ t ∈ Ioo s₀ s₁, ∀ x ∈ Ioo (-2) 2,
          dTime u t x = ν * dSpace2 u t x - y.aEffWithin ν s₀ s₁ t * x * dSpace u t x +
            (y.state t).eps ν ρ * u t x +
            ((y.state t).speedE ν ρ * (profF ν (y.β t) x - refSdotU ν (y.β t) x) +
              (2 * refMu ν (y.β t) * (y.state t).b) * profF ν (y.β t) x +
              y.cVelWithin ν s₀ s₁ t * refFaU ν (y.β t) x -
              rawReactRem ν ρ F T (y.state t) x) ∧
          dTime v t x = dSpace2 v t x - y.aEffWithin ν s₀ s₁ t * x * dSpace v t x +
            (y.state t).eps ν ρ * v t x +
            (y.cVelWithin ν s₀ s₁ t * refFaV ν (y.β t) x +
              (y.state t).eps ν ρ * (y.state t).yh ν x -
              (y.state t).speedE ν ρ * refSdotV ν (y.β t) x +
              ν⁻¹ * rawReactRem ν ρ F T (y.state t) x)) := by
  have hνpos : 0 < ν := by linarith [hν.1]
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < ρ := by linarith
  obtain ⟨βraw, hβraw, hraw⟩ := coldtraj_raw_of_chartCtx
  obtain ⟨βJs, hβJs, hJointS⟩ := refProfile_joint_continuous_symm
  obtain ⟨βJ, hβJ, hJoint⟩ := refProfile_joint_continuous
  obtain ⟨βS, hβS, hS⟩ := ref_scale_bounds
  obtain ⟨βsm, hβsm, hsm⟩ := prof_physODE_and_smooth
  set βreg := max (max (max βraw (βJs + 1)) (max (βJ + 1) βS)) (max βsm (Real.exp 10))
  have hβreg_gt1 : 1 < βreg :=
    lt_of_lt_of_le hβraw (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _))
  refine ⟨βreg, hβreg_gt1, fun F₀ T₀ F T τmax y s₀ s₁ hctx hF₀_C1 hT₀_C1 hβ_all => ?_⟩
  have h1 := le_max_left (max (max βraw (βJs + 1)) (max (βJ + 1) βS)) (max βsm (Real.exp 10))
  have h2 := le_max_right (max (max βraw (βJs + 1)) (max (βJ + 1) βS)) (max βsm (Real.exp 10))
  have hβraw_all : ∀ t ∈ Icc s₀ s₁, βraw ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h1) (hβ_all t ht)
  have hβJs_all : ∀ t ∈ Icc s₀ s₁, βJs ≤ y.β t := fun t ht => by
    have : βJs + 1 ≤ y.β t := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h1) (hβ_all t ht)
    linarith
  have hβJ_all : ∀ t ∈ Icc s₀ s₁, βJ < y.β t := fun t ht => by
    have : βJ + 1 ≤ y.β t := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h1) (hβ_all t ht)
    linarith
  have hβS_all : ∀ t ∈ Icc s₀ s₁, βS ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h1) (hβ_all t ht)
  have hβsm_all : ∀ t ∈ Icc s₀ s₁, βsm ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_left _ _) h2) (hβ_all t ht)
  have hβe10_all : ∀ t ∈ Icc s₀ s₁, Real.exp 10 ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_right _ _) h2) (hβ_all t ht)
  -- Chart continuities
  have hβ_cont : ContinuousOn y.β (Icc s₀ s₁) := fun t ht => (hctx.deriv_β t ht).continuousWithinAt
  have hK_cont : ContinuousOn y.K (Icc s₀ s₁) := fun t ht => (hctx.deriv_K t ht).continuousWithinAt
  have hτ_cont : ContinuousOn y.τ (Icc s₀ s₁) := fun t ht => (hctx.deriv_τ t ht).continuousWithinAt
  have hh_cont : ContinuousOn y.h (Icc s₀ s₁) := hctx.contDiff_h.continuousOn
  have hh'_cont : ContinuousOn (derivWithin y.h (Icc s₀ s₁)) (Icc s₀ s₁) :=
    hctx.contDiff_h.continuousOn_derivWithin (uniqueDiffOn_Icc hctx.s₀_lt_s₁) le_rfl
  have hrefA_cont : ContinuousOn (fun t => refA ν (y.β t)) (Icc s₀ s₁) := fun t ht =>
    (hS ν hν (y.β t) (hβS_all t ht)).2.2.2.2.2.2.2.2.1.continuousAt.comp_continuousWithinAt (hβ_cont t ht)
  have hrefMu_cont : ContinuousOn (fun t => refMu ν (y.β t)) (Icc s₀ s₁) := fun t ht =>
    (hS ν hν (y.β t) (hβS_all t ht)).2.2.2.2.2.2.2.2.2.2.2.1.continuousAt.comp_continuousWithinAt (hβ_cont t ht)
  have hq_cont : ContinuousOn (fun t => (y.state t).q) (Icc s₀ s₁) :=
    hβ_cont.div hK_cont (fun t ht => (hctx.K_pos t ht).ne')
  have hquot : ContinuousOn (fun t => y.β t / ((ρ : ℝ) * y.K t)) (Icc s₀ s₁) :=
    hβ_cont.div (continuousOn_const.mul hK_cont) (fun t ht => (mul_pos hρ0 (hctx.K_pos t ht)).ne')
  have hB_cont : ContinuousOn (fun t => (y.state t).B ρ) (Icc s₀ s₁) :=
    hquot.rpow_const fun t ht => Or.inl (div_pos (lt_trans zero_lt_one (hctx.β_gt_one t ht))
      (mul_pos hρ0 (hctx.K_pos t ht))).ne'
  have hΘ_cont : ContinuousOn (fun t => (y.state t).Theta ρ) (Icc s₀ s₁) :=
    hquot.rpow_const fun t ht => Or.inl (div_pos (lt_trans zero_lt_one (hctx.β_gt_one t ht))
      (mul_pos hρ0 (hctx.K_pos t ht))).ne'
  have hcalW_cont : ContinuousOn (fun t => calW (y.β t)) (Icc s₀ s₁) := fun t ht => by
    have hβpos : 0 < y.β t := lt_trans zero_lt_one (hctx.β_gt_one t ht)
    have hlogβ : 10 ≤ Real.log (y.β t) := by rw [← Real.log_exp 10]; exact Real.log_le_log (Real.exp_pos _) (hβe10_all t ht)
    have h1 : ContinuousAt calW (y.β t) := by
      unfold calW
      exact (continuousAt_const.mul (Real.continuousAt_log hβpos.ne')).add
        (continuousAt_const.mul ((Real.continuousAt_log (by linarith : (0 : ℝ) < Real.log (y.β t)).ne').comp
          (Real.continuousAt_log hβpos.ne')))
    exact h1.comp_continuousWithinAt (hβ_cont t ht)
  have hcalWdot_cont : ContinuousOn (fun t => calWdot (y.β t)) (Icc s₀ s₁) := fun t ht => by
    have hβpos : 0 < y.β t := lt_trans zero_lt_one (hctx.β_gt_one t ht)
    have hlogβ : 10 ≤ Real.log (y.β t) := by rw [← Real.log_exp 10]; exact Real.log_le_log (Real.exp_pos _) (hβe10_all t ht)
    have h1 : ContinuousAt calWdot (y.β t) := by
      unfold calWdot
      exact continuousAt_const.add (continuousAt_const.div (Real.continuousAt_log hβpos.ne')
        (by linarith : (0 : ℝ) < Real.log (y.β t)).ne')
    exact h1.comp_continuousWithinAt (hβ_cont t ht)
  have hA_st_cont : ContinuousOn (fun t => (y.state t).A) (Icc s₀ s₁) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hh_cont)
  have hb_st_cont : ContinuousOn (fun t => (y.state t).b) (Icc s₀ s₁) :=
    (hA_st_cont.sub continuousOn_const).div_const 2
  have hlam_cont : ContinuousOn (fun t => (y.state t).lam ρ) (Icc s₀ s₁) := by
    have : (fun t => (y.state t).lam ρ) = fun t => Real.exp ((calW (y.β t) - (y.state t).B ρ) / 2 + y.h t) := rfl
    rw [this]; exact Real.continuous_exp.comp_continuousOn (((hcalW_cont.sub hB_cont).div_const 2).add hh_cont)
  have hcVel_cont : ContinuousOn (y.cVelWithin ν s₀ s₁) (Icc s₀ s₁) := by
    have : y.cVelWithin ν s₀ s₁ = fun t => 2 * refA ν (y.β t) * (y.state t).b - derivWithin y.h (Icc s₀ s₁) t := rfl
    rw [this]; exact ((continuousOn_const.mul hrefA_cont).mul hb_st_cont).sub hh'_cont
  have haEff_cont : ContinuousOn (y.aEffWithin ν s₀ s₁) (Icc s₀ s₁) := hrefA_cont.add hcVel_cont
  have hspeedE_cont : ContinuousOn (fun t => (y.state t).speedE ν ρ) (Icc s₀ s₁) := by
    have : (fun t => (y.state t).speedE ν ρ) = fun t =>
        (y.state t).A * (2 * refA ν (y.β t) - pExp ρ * (y.state t).B ρ * refMu ν (y.β t)) /
          (pExp ρ * (y.state t).B ρ - calWdot (y.β t)) := rfl
    rw [this]
    exact (hA_st_cont.mul ((continuousOn_const.mul hrefA_cont).sub
      ((continuousOn_const.mul hB_cont).mul hrefMu_cont))).div
      ((continuousOn_const.mul hB_cont).sub hcalWdot_cont)
      fun t ht => sub_ne_zero.mpr (hctx.denom_pos t ht).ne'
  have heps_cont : ContinuousOn (fun t => (y.state t).eps ν ρ) (Icc s₀ s₁) :=
    hspeedE_cont.add (hA_st_cont.mul hrefMu_cont)
  -- Evenness
  have huv_even : ∀ t ∈ Icc s₀ s₁, ∀ x,
      (y.state t).rawZu ν ρ F (-x) = (y.state t).rawZu ν ρ F x ∧
      (y.state t).rawZv ν ρ T (-x) = (y.state t).rawZv ν ρ T x := by
    intro t ht x
    unfold ChartState.rawZu ChartState.rawZv
    dsimp only [ChartTraj.state]
    rw [mul_neg, hctx.even_F (y.τ t) (hctx.τ_mem t ht), hctx.even_T (y.τ t) (hctx.τ_mem t ht),
      profF_even, profW_even]
    exact ⟨rfl, rfl⟩
  -- Symmetric continuities on `Icc s₀ s₁ ×ˢ Icc (-2) 2`
  have hexpPow_cont : Continuous (expPow ρ) := by unfold expPow; fun_prop
  obtain ⟨hdF_cont, hdT_cont⟩ :=
    IsClassicalSolution.continuousOn_dSpace_Ico hctx.sol hνpos hexpPow_cont hF₀_C1 hT₀_C1
  have hfst_cc : MapsTo Prod.fst (Icc s₀ s₁ ×ˢ Icc (-2 : ℝ) 2) (Icc s₀ s₁) := fun _ hp => hp.1
  have hmap_phys : ContinuousOn (fun p : ℝ × ℝ => (y.τ p.1, (y.state p.1).lam ρ * p.2)) (Icc s₀ s₁ ×ˢ Icc (-2) 2) :=
    (hτ_cont.comp continuousOn_fst hfst_cc).prodMk ((hlam_cont.comp continuousOn_fst hfst_cc).mul continuousOn_snd)
  have hmap_phys_mem : MapsTo (fun p : ℝ × ℝ => (y.τ p.1, (y.state p.1).lam ρ * p.2))
      (Icc s₀ s₁ ×ˢ Icc (-2) 2) (Ico 0 τmax ×ˢ univ) := fun p hp => ⟨hctx.τ_mem p.1 hp.1, mem_univ _⟩
  have hF_comp := hctx.sol.cont_F.comp hmap_phys hmap_phys_mem
  have hT_comp := hctx.sol.cont_T.comp hmap_phys hmap_phys_mem
  have hdF_comp := hdF_cont.comp hmap_phys hmap_phys_mem
  have hdT_comp := hdT_cont.comp hmap_phys hmap_phys_mem
  obtain ⟨hJFs, hJF's, hJWs, hJW's⟩ := hJointS ν hν
  obtain ⟨_, _, _, _, hJSU, hJSV⟩ := hJoint ν hν 2 (by norm_num)
  have hmap_β : ContinuousOn (fun p : ℝ × ℝ => (y.β p.1, p.2)) (Icc s₀ s₁ ×ˢ Icc (-2) 2) :=
    (hβ_cont.comp continuousOn_fst hfst_cc).prodMk continuousOn_snd
  have hmap_β_mem : MapsTo (fun p : ℝ × ℝ => (y.β p.1, p.2)) (Icc s₀ s₁ ×ˢ Icc (-2) 2) (Ici βJs ×ˢ Icc (-2) 2) :=
    fun p hp => ⟨hβJs_all p.1 hp.1, hp.2⟩
  have hprofF_c := hJFs.comp hmap_β hmap_β_mem
  have hprofF'_c := hJF's.comp hmap_β hmap_β_mem
  have hprofW_c := hJWs.comp hmap_β hmap_β_mem
  have hprofW'_c := hJW's.comp hmap_β hmap_β_mem
  let u : ℝ → ℝ → ℝ := fun t z => (y.state t).rawZu ν ρ F z
  let v : ℝ → ℝ → ℝ := fun t z => (y.state t).rawZv ν ρ T z
  have hu_cont : ContinuousOn (Function.uncurry u) (Icc s₀ s₁ ×ˢ Icc (-2) 2) :=
    (((hq_cont.comp continuousOn_fst hfst_cc).mul continuousOn_const).mul hF_comp).sub hprofF_c
  have hv_cont : ContinuousOn (Function.uncurry v) (Icc s₀ s₁ ×ˢ Icc (-2) 2) :=
    (((hq_cont.comp continuousOn_fst hfst_cc).mul
      (hT_comp.sub (hΘ_cont.comp continuousOn_fst hfst_cc))).sub hprofW_c).add
      ((hcalW_cont.comp continuousOn_fst hfst_cc).add (continuousOn_const.mul (hh_cont.comp continuousOn_fst hfst_cc)))
  -- Spatial derivatives on all of `ℝ`
  have hdSpace_uv : ∀ t ∈ Icc s₀ s₁, ∀ z,
      HasDerivAt (u t) ((y.state t).q * ν * (y.state t).lam ρ *
        dSpace F (y.τ t) ((y.state t).lam ρ * z) - profF' ν (y.β t) z) z ∧
      HasDerivAt (v t) ((y.state t).q * (y.state t).lam ρ *
        dSpace T (y.τ t) ((y.state t).lam ρ * z) - profW' ν (y.β t) z) z := by
    intro t ht z
    have hlin : HasDerivAt (fun w => (y.state t).lam ρ * w) ((y.state t).lam ρ) z := by
      simpa using (hasDerivAt_id' z).const_mul ((y.state t).lam ρ)
    constructor
    · have hF_diff : HasDerivAt (F (y.τ t)) (dSpace F (y.τ t) ((y.state t).lam ρ * z)) ((y.state t).lam ρ * z) := by
        rcases eq_or_lt_of_le (hctx.τ_mem t ht).1 with hτ0 | hτpos
        · have hFeq : F (y.τ t) = F₀ := by rw [← hτ0]; exact funext hctx.sol.initial_F
          unfold dSpace; rw [hFeq]; exact (hF₀_C1.differentiable one_ne_zero _).hasDerivAt
        · exact ((hctx.sol.contDiffSpace_F (y.τ t) ⟨hτpos, (hctx.τ_mem t ht).2⟩).differentiable (by norm_num) _).hasDerivAt
      exact (((hF_diff.comp z hlin).const_mul ((y.state t).q * ν)).sub
        ((hsm ν hν (y.β t) (hβsm_all t ht)).1 z).1).congr_deriv (by ring)
    · have hT_diff : HasDerivAt (T (y.τ t)) (dSpace T (y.τ t) ((y.state t).lam ρ * z)) ((y.state t).lam ρ * z) := by
        rcases eq_or_lt_of_le (hctx.τ_mem t ht).1 with hτ0 | hτpos
        · have hTeq : T (y.τ t) = T₀ := by rw [← hτ0]; exact funext hctx.sol.initial_T
          unfold dSpace; rw [hTeq]; exact (hT₀_C1.differentiable one_ne_zero _).hasDerivAt
        · exact ((hctx.sol.contDiffSpace_T (y.τ t) ⟨hτpos, (hctx.τ_mem t ht).2⟩).differentiable (by norm_num) _).hasDerivAt
      exact (((((hT_diff.comp z hlin).sub_const ((y.state t).Theta ρ)).const_mul (y.state t).q).sub
        ((hsm ν hν (y.β t) (hβsm_all t ht)).1 z).2.2.1).add_const (y.state t).Wh).congr_deriv (by ring)
  have hdu_cont : ContinuousOn (Function.uncurry (dSpace u)) (Icc s₀ s₁ ×ˢ Icc (-2) 2) :=
    (((((hq_cont.comp continuousOn_fst hfst_cc).mul continuousOn_const).mul
      (hlam_cont.comp continuousOn_fst hfst_cc)).mul hdF_comp).sub hprofF'_c).congr
      fun p hp => (hdSpace_uv p.1 hp.1 p.2).1.deriv
  have hdv_cont : ContinuousOn (Function.uncurry (dSpace v)) (Icc s₀ s₁ ×ˢ Icc (-2) 2) :=
    ((((hq_cont.comp continuousOn_fst hfst_cc).mul
      (hlam_cont.comp continuousOn_fst hfst_cc)).mul hdT_comp).sub hprofW'_c).congr
      fun p hp => (hdSpace_uv p.1 hp.1 p.2).2.deriv
  -- Second spatial derivatives and continuity on `Ioo s₀ s₁ ×ˢ Ioo (-2) 2`
  have hsubO : Ioo s₀ s₁ ×ˢ Ioo (-2 : ℝ) 2 ⊆ Icc s₀ s₁ ×ˢ Icc (-2) 2 := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hfstO : MapsTo Prod.fst (Ioo s₀ s₁ ×ˢ Ioo (-2 : ℝ) 2) (Icc s₀ s₁) := fun _ hp => Ioo_subset_Icc_self hp.1
  have hd2_uv : ∀ t ∈ Ioo s₀ s₁, ∀ z,
      HasDerivAt (dSpace u t)
        ((y.state t).q * ν * (y.state t).lam ρ ^ 2 * dSpace2 F (y.τ t) ((y.state t).lam ρ * z) -
          (refA ν (y.β t) * z * profF' ν (y.β t) z -
            (refMu ν (y.β t) - Real.exp (profW ν (y.β t) z)) * profF ν (y.β t) z) / ν) z ∧
      HasDerivAt (dSpace v t)
        ((y.state t).q * (y.state t).lam ρ ^ 2 * dSpace2 T (y.τ t) ((y.state t).lam ρ * z) -
          (refA ν (y.β t) * z * profW' ν (y.β t) z -
            (1 / ν) * Real.exp (profW ν (y.β t) z) * profF ν (y.β t) z +
            2 * refA ν (y.β t))) z := by
    intro t ht z
    have ht_cc := Ioo_subset_Icc_self ht
    have hlin : HasDerivAt (fun w => (y.state t).lam ρ * w) ((y.state t).lam ρ) z := by
      simpa using (hasDerivAt_id' z).const_mul ((y.state t).lam ρ)
    have hode := (hsm ν hν (y.β t) (hβsm_all t ht_cc)).1 z
    constructor
    · have hdu_fun : dSpace u t = fun w =>
          (y.state t).q * ν * (y.state t).lam ρ * dSpace F (y.τ t) ((y.state t).lam ρ * w) -
          profF' ν (y.β t) w := funext fun w => (hdSpace_uv t ht_cc w).1.deriv
      have hC2 : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (F (y.τ t)) :=
        hctx.sol.contDiffSpace_F (y.τ t) (hctx.τ_mem_Ioo ht)
      have hdF_d : HasDerivAt (dSpace F (y.τ t)) (dSpace2 F (y.τ t) ((y.state t).lam ρ * z)) ((y.state t).lam ρ * z) :=
        ((contDiff_succ_iff_deriv.mp hC2).2.2.differentiable one_ne_zero _).hasDerivAt
      rw [hdu_fun]
      exact (((hdF_d.comp z hlin).const_mul ((y.state t).q * ν * (y.state t).lam ρ)).sub hode.2.1).congr_deriv
        (by field_simp [hνpos.ne'])
    · have hdv_fun : dSpace v t = fun w =>
          (y.state t).q * (y.state t).lam ρ * dSpace T (y.τ t) ((y.state t).lam ρ * w) -
          profW' ν (y.β t) w := funext fun w => (hdSpace_uv t ht_cc w).2.deriv
      have hC2 : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (T (y.τ t)) :=
        hctx.sol.contDiffSpace_T (y.τ t) (hctx.τ_mem_Ioo ht)
      have hdT_d : HasDerivAt (dSpace T (y.τ t)) (dSpace2 T (y.τ t) ((y.state t).lam ρ * z)) ((y.state t).lam ρ * z) :=
        ((contDiff_succ_iff_deriv.mp hC2).2.2.differentiable one_ne_zero _).hasDerivAt
      rw [hdv_fun]
      exact (((hdT_d.comp z hlin).const_mul ((y.state t).q * (y.state t).lam ρ)).sub hode.2.2.2).congr_deriv (by ring)
  have hd2u_cont : ContinuousOn (Function.uncurry (dSpace2 u)) (Ioo s₀ s₁ ×ˢ Ioo (-2) 2) := by
    have hF2 := hctx.sol.contDeriv_F.2.2.comp (hmap_phys.mono hsubO) fun p hp => ⟨hctx.τ_mem_Ioo hp.1, mem_univ _⟩
    have htot : ContinuousOn (fun p : ℝ × ℝ =>
        (y.state p.1).q * ν * (y.state p.1).lam ρ ^ 2 * dSpace2 F (y.τ p.1) ((y.state p.1).lam ρ * p.2) -
        (refA ν (y.β p.1) * p.2 * profF' ν (y.β p.1) p.2 -
          (refMu ν (y.β p.1) - Real.exp (profW ν (y.β p.1) p.2)) * profF ν (y.β p.1) p.2) / ν)
        (Ioo s₀ s₁ ×ˢ Ioo (-2) 2) :=
      ((((hq_cont.comp continuousOn_fst hfstO).mul continuousOn_const).mul
        ((hlam_cont.comp continuousOn_fst hfstO).pow 2)).mul hF2).sub
      (((((hrefA_cont.comp continuousOn_fst hfstO).mul continuousOn_snd).mul (hprofF'_c.mono hsubO)).sub
        (((hrefMu_cont.comp continuousOn_fst hfstO).sub
          (Real.continuous_exp.comp_continuousOn (hprofW_c.mono hsubO))).mul (hprofF_c.mono hsubO))).div_const ν)
    exact htot.congr fun p hp => (hd2_uv p.1 hp.1 p.2).1.deriv
  have hd2v_cont : ContinuousOn (Function.uncurry (dSpace2 v)) (Ioo s₀ s₁ ×ˢ Ioo (-2) 2) := by
    have hT2 := hctx.sol.contDeriv_T.2.2.comp (hmap_phys.mono hsubO) fun p hp => ⟨hctx.τ_mem_Ioo hp.1, mem_univ _⟩
    have htot : ContinuousOn (fun p : ℝ × ℝ =>
        (y.state p.1).q * (y.state p.1).lam ρ ^ 2 * dSpace2 T (y.τ p.1) ((y.state p.1).lam ρ * p.2) -
        (refA ν (y.β p.1) * p.2 * profW' ν (y.β p.1) p.2 -
          (1 / ν) * Real.exp (profW ν (y.β p.1) p.2) * profF ν (y.β p.1) p.2 + 2 * refA ν (y.β p.1)))
        (Ioo s₀ s₁ ×ˢ Ioo (-2) 2) :=
      (((hq_cont.comp continuousOn_fst hfstO).mul
        ((hlam_cont.comp continuousOn_fst hfstO).pow 2)).mul hT2).sub
      (((((hrefA_cont.comp continuousOn_fst hfstO).mul continuousOn_snd).mul (hprofW'_c.mono hsubO)).sub
        ((continuousOn_const.mul (Real.continuous_exp.comp_continuousOn (hprofW_c.mono hsubO))).mul
          (hprofF_c.mono hsubO))).add (continuousOn_const.mul (hrefA_cont.comp continuousOn_fst hfstO)))
    exact htot.congr fun p hp => (hd2_uv p.1 hp.1 p.2).2.deriv
  -- Raw time derivatives and PDE
  have hraw_pde : ∀ t ∈ Ioo s₀ s₁, ∀ z,
      HasDerivAt (fun r => u r z)
        (ν * dSpace2 u t z - y.aEffWithin ν s₀ s₁ t * z * dSpace u t z + (y.state t).eps ν ρ * u t z +
          ((y.state t).speedE ν ρ * (profF ν (y.β t) z - refSdotU ν (y.β t) z) +
            (2 * refMu ν (y.β t) * (y.state t).b) * profF ν (y.β t) z +
            y.cVelWithin ν s₀ s₁ t * refFaU ν (y.β t) z - rawReactRem ν ρ F T (y.state t) z)) t ∧
      HasDerivAt (fun r => v r z)
        (dSpace2 v t z - y.aEffWithin ν s₀ s₁ t * z * dSpace v t z + (y.state t).eps ν ρ * v t z +
          (y.cVelWithin ν s₀ s₁ t * refFaV ν (y.β t) z + (y.state t).eps ν ρ * (y.state t).yh ν z -
            (y.state t).speedE ν ρ * refSdotV ν (y.β t) z + ν⁻¹ * rawReactRem ν ρ F T (y.state t) z)) t := by
    intro t ht z
    have hr := hraw hν hρ hctx t ht (hβraw_all t (Ioo_subset_Icc_self ht)) z
    exact ⟨hr.2.1.2.2.congr_deriv (by unfold dSpace2 dSpace u ChartState.mu; dsimp only [ChartTraj.state]; ring),
           hr.2.2.1.2.2.congr_deriv (by unfold dSpace2 dSpace v; dsimp only [ChartTraj.state]; ring)⟩
  -- Continuity of `dTime u, dTime v` on `Ioo s₀ s₁ ×ˢ Ioo (-2) 2`
  have hSdotU_c : ContinuousOn (fun p : ℝ × ℝ => refSdotU ν (y.β p.1) p.2) (Ioo s₀ s₁ ×ˢ Ioo (-2) 2) := by
    have h1 := hJSU.comp ((hβ_cont.comp continuousOn_fst hfstO).prodMk (continuous_abs.comp continuous_snd).continuousOn)
      fun p hp => ⟨hβJ_all p.1 (Ioo_subset_Icc_self hp.1), ⟨abs_nonneg _, abs_le.mpr (Ioo_subset_Icc_self hp.2)⟩⟩
    exact h1.congr fun p _ => by
      dsimp only [Function.comp_apply]; unfold refSdotU
      congr 1; funext β'; unfold profF; rw [abs_abs]
  have hSdotV_c : ContinuousOn (fun p : ℝ × ℝ => refSdotV ν (y.β p.1) p.2) (Ioo s₀ s₁ ×ˢ Ioo (-2) 2) := by
    have h1 := hJSV.comp ((hβ_cont.comp continuousOn_fst hfstO).prodMk (continuous_abs.comp continuous_snd).continuousOn)
      fun p hp => ⟨hβJ_all p.1 (Ioo_subset_Icc_self hp.1), ⟨abs_nonneg _, abs_le.mpr (Ioo_subset_Icc_self hp.2)⟩⟩
    exact h1.congr fun p _ => by
      dsimp only [Function.comp_apply]; unfold refSdotV
      congr 1; funext β'; unfold profW; rw [abs_abs]
  have hyh_c : ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).yh ν p.2) (Ioo s₀ s₁ ×ˢ Ioo (-2) 2) :=
    (hprofW_c.mono hsubO).sub ((hcalW_cont.comp continuousOn_fst hfstO).add
      (continuousOn_const.mul (hh_cont.comp continuousOn_fst hfstO)))
  have hRe_c : ContinuousOn (fun p : ℝ × ℝ => rawReactRem ν ρ F T (y.state p.1) p.2) (Ioo s₀ s₁ ×ˢ Ioo (-2) 2) := by
    have hB_c := hB_cont.comp continuousOn_fst hfstO
    have hlaw_c : ContinuousOn (fun p : ℝ × ℝ =>
        lawQB ρ ((y.state p.1).B ρ) ((y.state p.1).yh ν p.2 + v p.1 p.2)) (Ioo s₀ s₁ ×ˢ Ioo (-2) 2) := by
      unfold lawQB
      exact (hB_c.mul (((continuousOn_const.add ((hyh_c.add (hv_cont.mono hsubO)).div
        (continuousOn_const.mul hB_c) fun p hp =>
          (mul_pos hρ0 (B_pos_of_pos hρ (lt_trans zero_lt_one (hctx.β_gt_one p.1 (Ioo_subset_Icc_self hp.1)))
            (hctx.K_pos p.1 (Ioo_subset_Icc_self hp.1)))).ne')).pow ρ).sub continuousOn_const)).sub
        (hyh_c.add (hv_cont.mono hsubO))
    unfold rawReactRem profEvalE
    exact (Real.continuous_exp.comp_continuousOn (hprofW_c.mono hsubO)).mul
      ((((hprofF_c.mono hsubO).add (hu_cont.mono hsubO)).mul
        (Real.continuous_exp.comp_continuousOn ((hv_cont.mono hsubO).add hlaw_c))).sub (hprofF_c.mono hsubO))
  have hdtu_cont : ContinuousOn (Function.uncurry (dTime u)) (Ioo s₀ s₁ ×ˢ Ioo (-2) 2) := by
    have hFaU_c : ContinuousOn (fun p : ℝ × ℝ => refFaU ν (y.β p.1) p.2) (Ioo s₀ s₁ ×ˢ Ioo (-2) 2) :=
      (continuousOn_snd.mul (hprofF'_c.mono hsubO)).neg
    have htot : ContinuousOn (fun p : ℝ × ℝ =>
        ν * dSpace2 u p.1 p.2 - y.aEffWithin ν s₀ s₁ p.1 * p.2 * dSpace u p.1 p.2 + (y.state p.1).eps ν ρ * u p.1 p.2 +
        ((y.state p.1).speedE ν ρ * (profF ν (y.β p.1) p.2 - refSdotU ν (y.β p.1) p.2) +
          (2 * refMu ν (y.β p.1) * (y.state p.1).b) * profF ν (y.β p.1) p.2 +
          y.cVelWithin ν s₀ s₁ p.1 * refFaU ν (y.β p.1) p.2 - rawReactRem ν ρ F T (y.state p.1) p.2))
        (Ioo s₀ s₁ ×ˢ Ioo (-2) 2) :=
      ((((continuousOn_const.mul hd2u_cont).sub
        (((haEff_cont.comp continuousOn_fst hfstO).mul continuousOn_snd).mul (hdu_cont.mono hsubO))).add
        ((heps_cont.comp continuousOn_fst hfstO).mul (hu_cont.mono hsubO))).add
        (((((hspeedE_cont.comp continuousOn_fst hfstO).mul ((hprofF_c.mono hsubO).sub hSdotU_c)).add
          (((continuousOn_const.mul (hrefMu_cont.comp continuousOn_fst hfstO)).mul
            (hb_st_cont.comp continuousOn_fst hfstO)).mul (hprofF_c.mono hsubO))).add
          ((hcVel_cont.comp continuousOn_fst hfstO).mul hFaU_c)).sub hRe_c))
    exact htot.congr fun p hp => (hraw_pde p.1 hp.1 p.2).1.deriv
  have hdtv_cont : ContinuousOn (Function.uncurry (dTime v)) (Ioo s₀ s₁ ×ˢ Ioo (-2) 2) := by
    have hFaV_c : ContinuousOn (fun p : ℝ × ℝ => refFaV ν (y.β p.1) p.2) (Ioo s₀ s₁ ×ˢ Ioo (-2) 2) :=
      (continuousOn_snd.mul (hprofW'_c.mono hsubO)).neg.sub continuousOn_const
    have htot : ContinuousOn (fun p : ℝ × ℝ =>
        dSpace2 v p.1 p.2 - y.aEffWithin ν s₀ s₁ p.1 * p.2 * dSpace v p.1 p.2 + (y.state p.1).eps ν ρ * v p.1 p.2 +
        (y.cVelWithin ν s₀ s₁ p.1 * refFaV ν (y.β p.1) p.2 + (y.state p.1).eps ν ρ * (y.state p.1).yh ν p.2 -
          (y.state p.1).speedE ν ρ * refSdotV ν (y.β p.1) p.2 + ν⁻¹ * rawReactRem ν ρ F T (y.state p.1) p.2))
        (Ioo s₀ s₁ ×ˢ Ioo (-2) 2) :=
      (((hd2v_cont.sub (((haEff_cont.comp continuousOn_fst hfstO).mul continuousOn_snd).mul (hdv_cont.mono hsubO))).add
        ((heps_cont.comp continuousOn_fst hfstO).mul (hv_cont.mono hsubO))).add
        (((((hcVel_cont.comp continuousOn_fst hfstO).mul hFaV_c).add
          ((heps_cont.comp continuousOn_fst hfstO).mul hyh_c)).sub
          ((hspeedE_cont.comp continuousOn_fst hfstO).mul hSdotV_c)).add (continuousOn_const.mul hRe_c)))
    exact htot.congr fun p hp => (hraw_pde p.1 hp.1 p.2).2.deriv
  exact ⟨haEff_cont, heps_cont, huv_even, hu_cont, hv_cont, hdu_cont, hdv_cont, hd2u_cont, hd2v_cont,
    hdtu_cont, hdtv_cont,
    fun t ht x _ => ⟨(hdSpace_uv t ht x).1.differentiableAt.hasDerivAt, (hdSpace_uv t ht x).2.differentiableAt.hasDerivAt⟩,
    fun t ht x _ => ⟨(hd2_uv t ht x).1.differentiableAt.hasDerivAt, (hd2_uv t ht x).2.differentiableAt.hasDerivAt⟩,
    fun t ht x _ => ⟨(hraw_pde t ht x).1.differentiableAt.hasDerivAt, (hraw_pde t ht x).2.differentiableAt.hasDerivAt⟩,
    fun t ht x _ => ⟨(hraw_pde t ht x).1.deriv, (hraw_pde t ht x).2.deriv⟩⟩

/-- Helper: log-derivative bound for `PosPoly.eval (refA ν (y.β s)) * refMu^j1 * refP^j2 * y.β^(1 - p)`
and initial-term absorption `exp(-c ∫_{s₀}^s a) * Φ(s₀) ≤ Φ(s)`. -/
private lemma env_c1_and_log_deriv {ν : ℝ} {ρ : ℕ}
    (hν : ν ∈ Icc (1 / 2 : ℝ) 1) (hρ : 2 ≤ ρ) :
    ∃ βenv : ℝ, 1 < βenv ∧
      ∀ (y : ChartTraj) (s₀ s₁ : ℝ),
        ChartPathCtx ν ρ y s₀ s₁ →
        (∀ s ∈ Icc s₀ s₁, βenv ≤ y.β s) →
        ContDiffOn ℝ 1 (fun s => refA ν (y.β s)) (Icc s₀ s₁) ∧
        ContDiffOn ℝ 1 (fun s => refMu ν (y.β s)) (Icc s₀ s₁) ∧
        ContDiffOn ℝ 1 (fun s => refP ν (y.β s)) (Icc s₀ s₁) ∧
        ContDiffOn ℝ 1 (fun s => y.β s ^ (1 - pExp ρ)) (Icc s₀ s₁) ∧
        (∀ s ∈ Icc s₀ s₁,
          |derivWithin (fun t => refA ν (y.β t)) (Icc s₀ s₁) s| ≤ 3 * |(y.state s).speedE ν ρ| ∧
          |derivWithin (fun t => refMu ν (y.β t)) (Icc s₀ s₁) s| ≤ 9 * |(y.state s).speedE ν ρ| * refMu ν (y.β s) ∧
          |derivWithin (fun t => refP ν (y.β t)) (Icc s₀ s₁) s| ≤ 3 * |(y.state s).speedE ν ρ| * refP ν (y.β s) ∧
          |derivWithin (fun t => y.β t ^ (1 - pExp ρ)) (Icc s₀ s₁) s| ≤
            (pExp ρ - 1) * |(y.state s).speedE ν ρ| * y.β s ^ (1 - pExp ρ)) := by
  have hp1 : 1 < pExp ρ := one_lt_pExp_of_ge_two hρ
  obtain ⟨βAs, hAs⟩ := ProfileC1.assemblev3_theorem canonColdFamily
  obtain ⟨βS, hβS, hS⟩ := ref_scale_bounds
  set βenv := max (max βAs βS) 4
  refine ⟨βenv, lt_of_lt_of_le (by norm_num) (le_max_right _ _), fun y s₀ s₁ hctx hβ_all => ?_⟩
  have huniq : UniqueDiffOn ℝ (Icc s₀ s₁) := ChartPathCtx.uniqueDiffOn hctx
  have hβAs_all : ∀ s ∈ Icc s₀ s₁, βAs ≤ y.β s := fun s hs => ((le_max_left _ _).trans (le_max_left _ _)).trans (hβ_all s hs)
  have hβS_all : ∀ s ∈ Icc s₀ s₁, βS ≤ y.β s := fun s hs => ((le_max_right _ _).trans (le_max_left _ _)).trans (hβ_all s hs)
  have hβ4_all : ∀ s ∈ Icc s₀ s₁, 4 ≤ y.β s := fun s hs => (le_max_right _ _).trans (hβ_all s hs)
  have hβ_cont : ContinuousOn y.β (Icc s₀ s₁) := ChartPathCtx.cont_β hctx
  have hK_cont : ContinuousOn y.K (Icc s₀ s₁) := fun t ht => (hctx.deriv_K t ht).continuousWithinAt
  have hh_cont : ContinuousOn y.h (Icc s₀ s₁) := hctx.contDiff_h.continuousOn
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hrefA_c : ContinuousOn (fun t => refA ν (y.β t)) (Icc s₀ s₁) := fun t ht =>
    (hS ν hν (y.β t) (hβS_all t ht)).2.2.2.2.2.2.2.2.1.continuousAt.comp_continuousWithinAt (hβ_cont t ht)
  have hrefMu_c : ContinuousOn (fun t => refMu ν (y.β t)) (Icc s₀ s₁) := fun t ht =>
    (hS ν hν (y.β t) (hβS_all t ht)).2.2.2.2.2.2.2.2.2.2.2.1.continuousAt.comp_continuousWithinAt (hβ_cont t ht)
  have hB_c : ContinuousOn (fun t => (y.state t).B ρ) (Icc s₀ s₁) :=
    (hβ_cont.div (continuousOn_const.mul hK_cont) (fun t ht => (mul_pos hρ0 (hctx.K_pos t ht)).ne')).rpow_const
      fun t ht => Or.inl (div_pos (by linarith [hβ4_all t ht]) (mul_pos hρ0 (hctx.K_pos t ht))).ne'
  have hcalWdot_c : ContinuousOn (fun t => calWdot (y.β t)) (Icc s₀ s₁) := fun t ht => by
    have hβpos : 0 < y.β t := by linarith [hβ4_all t ht]
    have hlog1 : 1 ≤ Real.log (y.β t) := by
      have : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (this.trans (hβ4_all t ht))
    have h1 : ContinuousAt calWdot (y.β t) := by
      unfold calWdot
      exact continuousAt_const.add (continuousAt_const.div (Real.continuousAt_log hβpos.ne') (by linarith : (0 : ℝ) < Real.log (y.β t)).ne')
    exact h1.comp_continuousWithinAt (hβ_cont t ht)
  have hA_st_c : ContinuousOn (fun t => (y.state t).A) (Icc s₀ s₁) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hh_cont)
  have hspeedE_c : ContinuousOn (fun t => (y.state t).speedE ν ρ) (Icc s₀ s₁) := by
    have : (fun t => (y.state t).speedE ν ρ) = fun t =>
        (y.state t).A * (2 * refA ν (y.β t) - pExp ρ * (y.state t).B ρ * refMu ν (y.β t)) /
          (pExp ρ * (y.state t).B ρ - calWdot (y.β t)) := rfl
    rw [this]
    exact (hA_st_c.mul ((continuousOn_const.mul hrefA_c).sub ((continuousOn_const.mul hB_c).mul hrefMu_c))).div
      ((continuousOn_const.mul hB_c).sub hcalWdot_c) fun t ht => sub_ne_zero.mpr (hctx.denom_pos t ht).ne'
  have hβ_C1 : ContDiffOn ℝ 1 y.β (Icc s₀ s₁) := by
    rw [contDiffOn_one_iff_derivWithin huniq]
    refine ⟨fun t ht => (hctx.deriv_β t ht).differentiableWithinAt, ?_⟩
    have h1 : ContinuousOn (fun t => (y.state t).phiBeta ν ρ) (Icc s₀ s₁) := by
      have : (fun t => (y.state t).phiBeta ν ρ) = fun t => y.β t * (y.state t).speedE ν ρ := rfl
      rw [this]; exact hβ_cont.mul hspeedE_c
    exact h1.congr fun t ht => (hctx.deriv_β t ht).derivWithin (huniq t ht)
  obtain ⟨hCA, hCMu, hCP, _⟩ := hAs ν hν
  have ha_C1 : ContDiffOn ℝ 1 (fun s => refA ν (y.β s)) (Icc s₀ s₁) :=
    hCA.comp hβ_C1 fun s hs => hβAs_all s hs
  have hμ_C1 : ContDiffOn ℝ 1 (fun s => refMu ν (y.β s)) (Icc s₀ s₁) :=
    hCMu.comp hβ_C1 fun s hs => hβAs_all s hs
  have hP_C1 : ContDiffOn ℝ 1 (fun s => refP ν (y.β s)) (Icc s₀ s₁) :=
    hCP.comp hβ_C1 fun s hs => hβAs_all s hs
  have hpow_C1 : ContDiffOn ℝ 1 (fun s => y.β s ^ (1 - pExp ρ)) (Icc s₀ s₁) :=
    hβ_C1.rpow_const_of_ne (fun s hs => (by linarith [hβ4_all s hs] : y.β s ≠ 0))
  refine ⟨ha_C1, hμ_C1, hP_C1, hpow_C1, fun s hs => ?_⟩
  have hsc := hS ν hν (y.β s) (hβS_all s hs)
  have hβpos : 0 < y.β s := by linarith [hβ4_all s hs]
  have hdβ : HasDerivWithinAt y.β (y.β s * (y.state s).speedE ν ρ) (Icc s₀ s₁) s := hctx.deriv_β s hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hda := hsc.2.2.2.2.2.2.2.2.1.comp_hasDerivWithinAt s hdβ
    rw [show (fun t => refA ν (y.β t)) = refA ν ∘ y.β from rfl, hda.derivWithin (huniq s hs),
      show deriv (refA ν) (y.β s) * (y.β s * (y.state s).speedE ν ρ) =
        (y.β s * deriv (refA ν) (y.β s)) * (y.state s).speedE ν ρ by ring, abs_mul]
    have h1 : |y.β s * deriv (refA ν) (y.β s)| ≤ 3 :=
      abs_le.mpr ⟨by linarith [hsc.2.2.2.2.2.2.2.2.2.1], by linarith [hsc.2.2.2.2.2.2.2.2.2.2.1]⟩
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  · have hdμ := hsc.2.2.2.2.2.2.2.2.2.2.2.1.comp_hasDerivWithinAt s hdβ
    rw [show (fun t => refMu ν (y.β t)) = refMu ν ∘ y.β from rfl, hdμ.derivWithin (huniq s hs),
      show deriv (refMu ν) (y.β s) * (y.β s * (y.state s).speedE ν ρ) =
        (y.β s * deriv (refMu ν) (y.β s)) * (y.state s).speedE ν ρ by ring, abs_mul]
    have h1 := mul_le_mul_of_nonneg_right hsc.2.2.2.2.2.2.2.2.2.2.2.2.1 (abs_nonneg ((y.state s).speedE ν ρ))
    linarith
  · have hdP := hsc.2.2.2.2.2.2.2.2.2.2.2.2.2.1.comp_hasDerivWithinAt s hdβ
    rw [show (fun t => refP ν (y.β t)) = refP ν ∘ y.β from rfl, hdP.derivWithin (huniq s hs),
      show deriv (refP ν) (y.β s) * (y.β s * (y.state s).speedE ν ρ) =
        (y.β s * deriv (refP ν) (y.β s)) * (y.state s).speedE ν ρ by ring, abs_mul]
    have h1 := mul_le_mul_of_nonneg_right hsc.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (abs_nonneg ((y.state s).speedE ν ρ))
    have hP_pos : 0 ≤ refP ν (y.β s) := by linarith [hsc.2.2.2.2.2.1, hβpos]
    nlinarith [abs_nonneg ((y.state s).speedE ν ρ)]
  · have hdp := (Real.hasDerivAt_rpow_const (p := 1 - pExp ρ) (Or.inl hβpos.ne')).comp_hasDerivWithinAt s hdβ
    rw [show (fun t => y.β t ^ (1 - pExp ρ)) = (fun x => x ^ (1 - pExp ρ)) ∘ y.β from rfl,
      hdp.derivWithin (huniq s hs)]
    have heq : (1 - pExp ρ) * y.β s ^ (1 - pExp ρ - 1) * (y.β s * (y.state s).speedE ν ρ) =
        -(pExp ρ - 1) * (y.state s).speedE ν ρ * y.β s ^ (1 - pExp ρ) := by
      have h1 : y.β s ^ (1 - pExp ρ - 1) * y.β s = y.β s ^ (1 - pExp ρ) := by
        rw [← Real.rpow_add_one hβpos.ne', sub_add_cancel]
      calc (1 - pExp ρ) * y.β s ^ (1 - pExp ρ - 1) * (y.β s * (y.state s).speedE ν ρ)
          = (1 - pExp ρ) * (y.state s).speedE ν ρ * (y.β s ^ (1 - pExp ρ - 1) * y.β s) := by ring
        _ = -(pExp ρ - 1) * (y.state s).speedE ν ρ * y.β s ^ (1 - pExp ρ) := by rw [h1]; ring
    rw [heq, abs_mul, abs_mul, abs_neg, abs_of_pos (by linarith : 0 < pExp ρ - 1),
      abs_of_pos (Real.rpow_pos_of_pos hβpos _)]

/-- Helper: positive `C¹` function `Φ` with `|Φ'/Φ| ≤ c * a` satisfies
`exp(-c ∫_{s₀}^s a) * Φ(s₀) ≤ Φ(s)` on `Icc s₀ s₁`. -/
private lemma exp_decay_absorb_env {s₀ s₁ c : ℝ} {a Φ : ℝ → ℝ} (hs₀₁ : s₀ < s₁)
    (ha_cont : ContinuousOn a (Icc s₀ s₁))
    (hΦ_C1 : ContDiffOn ℝ 1 Φ (Icc s₀ s₁))
    (hΦ_pos : ∀ s ∈ Icc s₀ s₁, 0 < Φ s)
    (hlog_bd : ∀ s ∈ Icc s₀ s₁, |derivWithin Φ (Icc s₀ s₁) s / Φ s| ≤ c * a s) :
    ∀ s ∈ Icc s₀ s₁, Real.exp (-(c * ∫ σ in s₀..s, a σ)) * Φ s₀ ≤ Φ s := by
  intro s hs
  have huniq := uniqueDiffOn_Icc hs₀₁
  let g : ℝ → ℝ := fun t => Real.log (Φ t) + c * ∫ σ in s₀..t, a σ
  have hg_cont : ContinuousOn g (Icc s₀ s) := by
    have hlog_c : ContinuousOn (fun t => Real.log (Φ t)) (Icc s₀ s) :=
      ContinuousOn.log (hΦ_C1.continuousOn.mono (Icc_subset_Icc_right hs.2))
        fun t ht => (hΦ_pos t ⟨ht.1, ht.2.trans hs.2⟩).ne'
    have hI_all : ContinuousOn (fun t => ∫ σ in s₀..t, a σ) (Icc s₀ s₁) := by
      simpa [uIcc_of_le hs₀₁.le] using
        intervalIntegral.continuousOn_primitive_interval'
          (ha_cont.intervalIntegrable_of_Icc hs₀₁.le) left_mem_uIcc
    have hI_c : ContinuousOn (fun t => ∫ σ in s₀..t, a σ) (Icc s₀ s) :=
      hI_all.mono (Icc_subset_Icc_right hs.2)
    exact hlog_c.add (continuousOn_const.mul hI_c)
  have hg_mono : MonotoneOn g (Icc s₀ s) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc s₀ s) hg_cont ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      have htO : t ∈ Ioo s₀ s₁ := ⟨ht.1, lt_of_lt_of_le ht.2 hs.2⟩
      have ht_cc := Ioo_subset_Icc_self htO
      have hdΦ : HasDerivAt Φ (derivWithin Φ (Icc s₀ s₁) t) t :=
        ((hΦ_C1.differentiableOn one_ne_zero t ht_cc).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds htO.1 htO.2)
      have hdI : HasDerivAt (fun r => ∫ σ in s₀..r, a σ) (a t) t :=
        intervalIntegral.integral_hasDerivAt_right
          ((ha_cont.mono (Icc_subset_Icc_right ht_cc.2)).intervalIntegrable_of_Icc ht_cc.1)
          ((ha_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t htO)
          (ha_cont.continuousAt (Icc_mem_nhds htO.1 htO.2))
      exact ((hdΦ.log (hΦ_pos t ht_cc).ne').add (hdI.const_mul c)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have htO : t ∈ Ioo s₀ s₁ := ⟨ht.1, lt_of_lt_of_le ht.2 hs.2⟩
      have ht_cc := Ioo_subset_Icc_self htO
      have hdΦ : HasDerivAt Φ (derivWithin Φ (Icc s₀ s₁) t) t :=
        ((hΦ_C1.differentiableOn one_ne_zero t ht_cc).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds htO.1 htO.2)
      have hdI : HasDerivAt (fun r => ∫ σ in s₀..r, a σ) (a t) t :=
        intervalIntegral.integral_hasDerivAt_right
          ((ha_cont.mono (Icc_subset_Icc_right ht_cc.2)).intervalIntegrable_of_Icc ht_cc.1)
          ((ha_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t htO)
          (ha_cont.continuousAt (Icc_mem_nhds htO.1 htO.2))
      have hdg : HasDerivAt g (derivWithin Φ (Icc s₀ s₁) t / Φ t + c * a t) t :=
        (hdΦ.log (hΦ_pos t ht_cc).ne').add (hdI.const_mul c)
      rw [hdg.deriv]
      linarith [(abs_le.mp (hlog_bd t ht_cc)).1]
  have hgs := hg_mono ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hs.1
  dsimp only [g] at hgs
  rw [intervalIntegral.integral_same, mul_zero, add_zero] at hgs
  have h1 : Real.log (Φ s₀) - c * ∫ σ in s₀..s, a σ ≤ Real.log (Φ s) := by linarith
  have hexp := Real.exp_le_exp.mpr h1
  rw [Real.exp_sub, Real.exp_log (hΦ_pos s₀ ⟨le_rfl, hs₀₁.le⟩), Real.exp_log (hΦ_pos s hs),
    div_eq_mul_inv, ← Real.exp_neg, mul_comm] at hexp
  exact hexp

/-- Standalone derivative / log-derivative check for the cold physical envelopes `ζf, Δf, Hu, Fu, Fv`. -/
private lemma cold_envelopes_logd {ν Kc Dtot : ℝ} {ρ : ℕ} {M₀ Ntr CuPoly CvPoly Nu Nv Ngi : PosPoly}
    {y : ChartTraj} {s₀ s₁ t : ℝ}
    (hKc30 : 30 ≤ Kc) (hp1 : 1 < pExp ρ)
    (hDtot : Dtot = 20 + (CuPoly.deg : ℝ) + (CvPoly.deg : ℝ) + (Ntr.deg : ℝ) + (Nu.deg : ℝ) +
      (Nv.deg : ℝ) + (Ngi.deg : ℝ) + (M₀.deg : ℝ) + pExp ρ)
    (huniq : UniqueDiffOn ℝ (Icc s₀ s₁)) (ht : t ∈ Icc s₀ s₁)
    (ha_C1 : ContDiffOn ℝ 1 (fun r => refA ν (y.β r)) (Icc s₀ s₁))
    (hμ_C1 : ContDiffOn ℝ 1 (fun r => refMu ν (y.β r)) (Icc s₀ s₁))
    (hP_C1 : ContDiffOn ℝ 1 (fun r => refP ν (y.β r)) (Icc s₀ s₁))
    (hpow_C1 : ContDiffOn ℝ 1 (fun r => y.β r ^ (1 - pExp ρ)) (Icc s₀ s₁))
    (hEnv_dt : |derivWithin (fun r => refA ν (y.β r)) (Icc s₀ s₁) t| ≤ 3 * |(y.state t).speedE ν ρ| ∧
      |derivWithin (fun r => refMu ν (y.β r)) (Icc s₀ s₁) t| ≤ 9 * |(y.state t).speedE ν ρ| * refMu ν (y.β t) ∧
      |derivWithin (fun r => refP ν (y.β r)) (Icc s₀ s₁) t| ≤ 3 * |(y.state t).speedE ν ρ| * refP ν (y.β t) ∧
      |derivWithin (fun r => y.β r ^ (1 - pExp ρ)) (Icc s₀ s₁) t| ≤
        (pExp ρ - 1) * |(y.state t).speedE ν ρ| * y.β t ^ (1 - pExp ρ))
    (hpoly_dw : ∀ Q : PosPoly,
      |derivWithin (fun r => Q.eval (refA ν (y.β r))) (Icc s₀ s₁) t| ≤
        3 * (Q.deg : ℝ) * (y.state t).speedE ν ρ * Q.eval (refA ν (y.β t)))
    (ha50 : 50000 ≤ refA ν (y.β t)) (hβ0 : 0 < y.β t) (hP0 : 0 < refP ν (y.β t)) (hP1 : 1 < refP ν (y.β t))
    (hP_exp : refP ν (y.β t) ≤ 4 * √(refA ν (y.β t)) * Real.exp (refA ν (y.β t) / 2))
    (hμ0 : 0 < refMu ν (y.β t)) (he0 : 0 ≤ (y.state t).speedE ν ρ) :
    let af : ℝ → ℝ := fun r => refA ν (y.β r)
    let Pf : ℝ → ℝ := fun r => refP ν (y.β r)
    let μf : ℝ → ℝ := fun r => refMu ν (y.β r)
    let Δf : ℝ → ℝ := fun r => deltaScale M₀ ρ (af r) (y.β r)
    let ζf : ℝ → ℝ := fun r => cutPoint (-Kc) (Pf r)
    let Hu : ℝ → ℝ := fun r => Ntr.eval (af r) * Pf r * Δf r
    let Fu : ℝ → ℝ := fun r => CuPoly.eval (af r) * μf r * Pf r * Δf r
    let Fv : ℝ → ℝ := fun r => CvPoly.eval (af r) * Δf r
    let a := af t; let P := Pf t; let μ := μf t; let Δ := Δf t; let e := (y.state t).speedE ν ρ
    |derivWithin ζf (Icc s₀ s₁) t| ≤ 6 * (1 + Kc) * a * e ∧
    |derivWithin Hu (Icc s₀ s₁) t / Hu t| + |derivWithin Fu (Icc s₀ s₁) t / Fu t| ≤ 12 * Dtot * e ∧
    |derivWithin Hu (Icc s₀ s₁) t / Hu t| + |derivWithin Fv (Icc s₀ s₁) t / Fv t| ≤ 12 * Dtot * e ∧
    |derivWithin (fun r => Nu.eval (af r) * Ngi.eval (af r) * μf r * Pf r * Δf r) (Icc s₀ s₁) t /
      (Nu.eval a * Ngi.eval a * μ * P * Δ)| ≤ 6 * Dtot * e ∧
    |derivWithin (fun r => Nv.eval (af r) * Ngi.eval (af r) * Δf r) (Icc s₀ s₁) t /
      (Nv.eval a * Ngi.eval a * Δ)| ≤ 6 * Dtot * e := by
  intro af Pf μf Δf ζf Hu Fu Fv a P μ Δ e
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hΔ0 : 0 < Δ := mul_pos (M₀.eval_pos ha0.le) (Real.rpow_pos_of_pos hβ0 _)
  have hΔ_C1 : ContDiffOn ℝ 1 Δf (Icc s₀ s₁) :=
    ((M₀.contDiff_eval.of_le (by simp)).comp_contDiffOn ha_C1).mul hpow_C1
  have hdζ_bd : |derivWithin ζf (Icc s₀ s₁) t| ≤ 6 * (1 + Kc) * a * e := by
    have hdP : HasDerivWithinAt Pf (derivWithin Pf (Icc s₀ s₁) t) (Icc s₀ s₁) t :=
      (hP_C1.differentiableOn one_ne_zero t ht).hasDerivWithinAt
    have hd_cut : HasDerivAt (fun p => cutPoint (-Kc) p)
        ((-Kc + innerC0 + Kc * Real.log P) / P ^ 2) P := by
      unfold cutPoint
      have h1 : HasDerivAt (fun p => -Kc * Real.log p - innerC0) (-Kc * P⁻¹) P :=
        ((Real.hasDerivAt_log hP0.ne').const_mul (-Kc)).sub_const innerC0
      refine ((h1.div (hasDerivAt_id P) hP0.ne').const_add 1).congr_deriv ?_
      have hinv : -Kc * P⁻¹ * P = -Kc := by rw [mul_assoc, inv_mul_cancel₀ hP0.ne', mul_one]
      dsimp only [id_eq]; rw [hinv]; ring
    have hdζ := hd_cut.comp_hasDerivWithinAt t hdP
    rw [show ζf = (fun p => cutPoint (-Kc) p) ∘ Pf from rfl, hdζ.derivWithin (huniq t ht),
      abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hP0)]
    have hP' := hEnv_dt.2.2.1
    rw [abs_of_nonneg he0] at hP'
    have hnum : |-Kc + innerC0 + Kc * Real.log P| ≤ 2 * (1 + Kc) * a := by
      have hlogP_le : Real.log P ≤ a := by
        have h1 := Real.log_le_log hP0 hP_exp
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h1
        have h2 : Real.log (4 * √a) ≤ a / 2 := by
          have : Real.log (4 * √a) ≤ 4 * √a - 1 := Real.log_le_sub_one_of_pos (by positivity)
          have : 4 * √a ≤ a / 2 := by
            rw [show a / 2 = (a / 8) * 4 by ring]
            have hsq : √a ≤ a / 8 := by
              rw [Real.sqrt_le_left (by positivity)]
              have ha64 : (64 : ℝ) ≤ a := by linarith [ha50]
              have := mul_le_mul_of_nonneg_right ha64 ha0.le
              have hrew : (a / 8) ^ 2 = a * a / 64 := by ring
              linarith
            linarith
          linarith
        linarith
      have h1 : |innerC0| ≤ a :=
        abs_le.mpr ⟨by linarith [innerC0_bounds.1, ha50], by linarith [innerC0_bounds.2, ha50]⟩
      have hlog_nn : 0 ≤ Real.log P := Real.log_nonneg hP1.le
      have hKc_pos : 0 < Kc := by linarith [hKc30]
      calc |-Kc + innerC0 + Kc * Real.log P|
          ≤ |-Kc + innerC0| + |Kc * Real.log P| := abs_add_le _ _
        _ ≤ (|-Kc| + |innerC0|) + Kc * Real.log P := by
            rw [abs_mul, abs_of_pos hKc_pos, abs_of_nonneg hlog_nn]
            linarith [abs_add_le (-Kc) innerC0]
        _ ≤ (Kc + a) + Kc * a := by
            rw [abs_neg, abs_of_pos hKc_pos]
            have := mul_le_mul_of_nonneg_left hlogP_le hKc_pos.le
            linarith
        _ ≤ 2 * (1 + Kc) * a := by
            have hKa : Kc ≤ Kc * a := le_mul_of_one_le_right (by linarith [hKc30]) ha1
            linarith [ha50]
    calc |-Kc + innerC0 + Kc * Real.log P| / P ^ 2 * |derivWithin Pf (Icc s₀ s₁) t|
        ≤ (2 * (1 + Kc) * a) / P ^ 2 * (3 * e * P) :=
          mul_le_mul (div_le_div_of_nonneg_right hnum (sq_pos_of_pos hP0).le) hP' (abs_nonneg _) (by positivity)
      _ = 6 * (1 + Kc) * a * e / P := by field_simp [hP0.ne']; ring
      _ ≤ 6 * (1 + Kc) * a * e := div_le_self (by positivity) hP1.le
  have hΔ_logd : |derivWithin Δf (Icc s₀ s₁) t / Δ| ≤ (3 * (M₀.deg : ℝ) + (pExp ρ - 1)) * e := by
    have hdM := ((M₀.contDiff_eval.of_le (by simp)).comp_contDiffOn ha_C1).differentiableOn one_ne_zero t ht |>.hasDerivWithinAt
    have hdp := (hpow_C1.differentiableOn one_ne_zero t ht).hasDerivWithinAt
    have hdΔ := hdM.mul hdp
    have hΔ_deriv : derivWithin Δf (Icc s₀ s₁) t =
        derivWithin (fun r => M₀.eval (af r)) (Icc s₀ s₁) t * y.β t ^ (1 - pExp ρ) +
          M₀.eval a * derivWithin (fun r => y.β r ^ (1 - pExp ρ)) (Icc s₀ s₁) t :=
      hdΔ.derivWithin (huniq t ht)
    rw [hΔ_deriv, abs_div, abs_of_pos hΔ0, div_le_iff₀ hΔ0]
    have h1 := hpoly_dw M₀
    have h2 := hEnv_dt.2.2.2
    rw [abs_of_nonneg he0] at h2
    have hM_pos : 0 < M₀.eval a := M₀.eval_pos ha0.le
    have hpow_pos : 0 < y.β t ^ (1 - pExp ρ) := Real.rpow_pos_of_pos hβ0 _
    calc |derivWithin (fun r => M₀.eval (af r)) (Icc s₀ s₁) t * y.β t ^ (1 - pExp ρ) +
            M₀.eval a * derivWithin (fun r => y.β r ^ (1 - pExp ρ)) (Icc s₀ s₁) t|
        ≤ |derivWithin (fun r => M₀.eval (af r)) (Icc s₀ s₁) t| * y.β t ^ (1 - pExp ρ) +
            M₀.eval a * |derivWithin (fun r => y.β r ^ (1 - pExp ρ)) (Icc s₀ s₁) t| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_pos hpow_pos, abs_of_pos hM_pos]
      _ ≤ (3 * (M₀.deg : ℝ) * e * M₀.eval a) * y.β t ^ (1 - pExp ρ) +
            M₀.eval a * ((pExp ρ - 1) * e * y.β t ^ (1 - pExp ρ)) :=
          add_le_add (mul_le_mul_of_nonneg_right h1 hpow_pos.le) (mul_le_mul_of_nonneg_left h2 hM_pos.le)
      _ = (3 * (M₀.deg : ℝ) + (pExp ρ - 1)) * e * Δ := by dsimp only [Δ, Δf, deltaScale]; ring
  have hlogd_mul : ∀ f g : ℝ → ℝ, ContDiffOn ℝ 1 f (Icc s₀ s₁) → ContDiffOn ℝ 1 g (Icc s₀ s₁) →
      0 < f t → 0 < g t →
      |derivWithin (fun r => f r * g r) (Icc s₀ s₁) t / (f t * g t)| ≤
        |derivWithin f (Icc s₀ s₁) t / f t| + |derivWithin g (Icc s₀ s₁) t / g t| := by
    intro f g hf hg hft hgt
    have hd := ((hf.differentiableOn one_ne_zero t ht).hasDerivWithinAt).mul
      ((hg.differentiableOn one_ne_zero t ht).hasDerivWithinAt)
    have hfg_deriv : derivWithin (fun r => f r * g r) (Icc s₀ s₁) t =
        derivWithin f (Icc s₀ s₁) t * g t + f t * derivWithin g (Icc s₀ s₁) t :=
      hd.derivWithin (huniq t ht)
    rw [hfg_deriv]
    have hrew : (derivWithin f (Icc s₀ s₁) t * g t + f t * derivWithin g (Icc s₀ s₁) t) / (f t * g t) =
        derivWithin f (Icc s₀ s₁) t / f t + derivWithin g (Icc s₀ s₁) t / g t := by
      field_simp [hft.ne', hgt.ne']
    rw [hrew]; exact abs_add_le _ _
  have hlogd_poly : ∀ Q : PosPoly,
      |derivWithin (fun r => Q.eval (af r)) (Icc s₀ s₁) t / Q.eval a| ≤ 3 * (Q.deg : ℝ) * e := fun Q => by
    rw [abs_div, abs_of_pos (Q.eval_pos ha0.le), div_le_iff₀ (Q.eval_pos ha0.le)]
    exact hpoly_dw Q
  have hlogd_μ : |derivWithin μf (Icc s₀ s₁) t / μ| ≤ 9 * e := by
    rw [abs_div, abs_of_pos hμ0, div_le_iff₀ hμ0]
    have := hEnv_dt.2.1; rwa [abs_of_nonneg he0] at this
  have hlogd_P : |derivWithin Pf (Icc s₀ s₁) t / P| ≤ 3 * e := by
    rw [abs_div, abs_of_pos hP0, div_le_iff₀ hP0]
    have := hEnv_dt.2.2.1; rwa [abs_of_nonneg he0] at this
  have hHu_logd : |derivWithin Hu (Icc s₀ s₁) t / Hu t| ≤ (3 * (Ntr.deg : ℝ) + 3 + 3 * (M₀.deg : ℝ) + (pExp ρ - 1)) * e := by
    have h1 := hlogd_mul (fun r => Ntr.eval (af r) * Pf r) Δf
      (((Ntr.contDiff_eval.of_le (by simp)).comp_contDiffOn ha_C1).mul hP_C1) hΔ_C1
      (mul_pos (Ntr.eval_pos ha0.le) hP0) hΔ0
    have h2 := hlogd_mul (fun r => Ntr.eval (af r)) Pf
      ((Ntr.contDiff_eval.of_le (by simp)).comp_contDiffOn ha_C1) hP_C1 (Ntr.eval_pos ha0.le) hP0
    linarith [h1, h2, hlogd_poly Ntr, hlogd_P, hΔ_logd]
  have hFu_logd : |derivWithin Fu (Icc s₀ s₁) t / Fu t| ≤
      (3 * (CuPoly.deg : ℝ) + 12 + 3 * (M₀.deg : ℝ) + (pExp ρ - 1)) * e := by
    have h1 := hlogd_mul (fun r => CuPoly.eval (af r) * μf r * Pf r) Δf
      ((((CuPoly.contDiff_eval.of_le (by simp)).comp_contDiffOn ha_C1).mul hμ_C1).mul hP_C1) hΔ_C1
      (mul_pos (mul_pos (CuPoly.eval_pos ha0.le) hμ0) hP0) hΔ0
    have h2 := hlogd_mul (fun r => CuPoly.eval (af r) * μf r) Pf
      (((CuPoly.contDiff_eval.of_le (by simp)).comp_contDiffOn ha_C1).mul hμ_C1) hP_C1
      (mul_pos (CuPoly.eval_pos ha0.le) hμ0) hP0
    have h3 := hlogd_mul (fun r => CuPoly.eval (af r)) μf
      ((CuPoly.contDiff_eval.of_le (by simp)).comp_contDiffOn ha_C1) hμ_C1 (CuPoly.eval_pos ha0.le) hμ0
    linarith [h1, h2, h3, hlogd_poly CuPoly, hlogd_μ, hlogd_P, hΔ_logd]
  have hFv_logd : |derivWithin Fv (Icc s₀ s₁) t / Fv t| ≤
      (3 * (CvPoly.deg : ℝ) + 3 * (M₀.deg : ℝ) + (pExp ρ - 1)) * e := by
    have h1 := hlogd_mul (fun r => CvPoly.eval (af r)) Δf
      ((CvPoly.contDiff_eval.of_le (by simp)).comp_contDiffOn ha_C1) hΔ_C1 (CvPoly.eval_pos ha0.le) hΔ0
    linarith [h1, hlogd_poly CvPoly, hΔ_logd]
  have hAbs_u_logd : |derivWithin (fun r => Nu.eval (af r) * Ngi.eval (af r) * μf r * Pf r * Δf r) (Icc s₀ s₁) t /
      (Nu.eval a * Ngi.eval a * μ * P * Δ)| ≤ 6 * Dtot * e := by
    have h1 := hlogd_mul (fun r => Nu.eval (af r) * Ngi.eval (af r) * μf r * Pf r) Δf
      (((((Nu.contDiff_eval.of_le (by simp)).comp_contDiffOn ha_C1).mul
        ((Ngi.contDiff_eval.of_le (by simp)).comp_contDiffOn ha_C1)).mul hμ_C1).mul hP_C1) hΔ_C1
      (mul_pos (mul_pos (mul_pos (Nu.eval_pos ha0.le) (Ngi.eval_pos ha0.le)) hμ0) hP0) hΔ0
    have h2 := hlogd_mul (fun r => Nu.eval (af r) * Ngi.eval (af r) * μf r) Pf
      ((((Nu.contDiff_eval.of_le (by simp)).comp_contDiffOn ha_C1).mul
        ((Ngi.contDiff_eval.of_le (by simp)).comp_contDiffOn ha_C1)).mul hμ_C1) hP_C1
      (mul_pos (mul_pos (Nu.eval_pos ha0.le) (Ngi.eval_pos ha0.le)) hμ0) hP0
    have h3 := hlogd_mul (fun r => Nu.eval (af r) * Ngi.eval (af r)) μf
      (((Nu.contDiff_eval.of_le (by simp)).comp_contDiffOn ha_C1).mul
        ((Ngi.contDiff_eval.of_le (by simp)).comp_contDiffOn ha_C1)) hμ_C1
      (mul_pos (Nu.eval_pos ha0.le) (Ngi.eval_pos ha0.le)) hμ0
    have h4 := hlogd_mul (fun r => Nu.eval (af r)) (fun r => Ngi.eval (af r))
      ((Nu.contDiff_eval.of_le (by simp)).comp_contDiffOn ha_C1)
      ((Ngi.contDiff_eval.of_le (by simp)).comp_contDiffOn ha_C1) (Nu.eval_pos ha0.le) (Ngi.eval_pos ha0.le)
    have hsum : 3 * (Nu.deg : ℝ) + 3 * (Ngi.deg : ℝ) + 9 + 3 + 3 * (M₀.deg : ℝ) + (pExp ρ - 1) ≤ 6 * Dtot := by
      rw [hDtot]; linarith [hp1]
    have := mul_le_mul_of_nonneg_right hsum he0
    linarith [h1, h2, h3, h4, hlogd_poly Nu, hlogd_poly Ngi, hlogd_μ, hlogd_P, hΔ_logd]
  have hAbs_v_logd : |derivWithin (fun r => Nv.eval (af r) * Ngi.eval (af r) * Δf r) (Icc s₀ s₁) t /
      (Nv.eval a * Ngi.eval a * Δ)| ≤ 6 * Dtot * e := by
    have h1 := hlogd_mul (fun r => Nv.eval (af r) * Ngi.eval (af r)) Δf
      (((Nv.contDiff_eval.of_le (by simp)).comp_contDiffOn ha_C1).mul
        ((Ngi.contDiff_eval.of_le (by simp)).comp_contDiffOn ha_C1)) hΔ_C1
      (mul_pos (Nv.eval_pos ha0.le) (Ngi.eval_pos ha0.le)) hΔ0
    have h2 := hlogd_mul (fun r => Nv.eval (af r)) (fun r => Ngi.eval (af r))
      ((Nv.contDiff_eval.of_le (by simp)).comp_contDiffOn ha_C1)
      ((Ngi.contDiff_eval.of_le (by simp)).comp_contDiffOn ha_C1) (Nv.eval_pos ha0.le) (Ngi.eval_pos ha0.le)
    have hsum : 3 * (Nv.deg : ℝ) + 3 * (Ngi.deg : ℝ) + 3 * (M₀.deg : ℝ) + (pExp ρ - 1) ≤ 6 * Dtot := by
      rw [hDtot]; linarith [hp1]
    have := mul_le_mul_of_nonneg_right hsum he0
    linarith [h1, h2, hlogd_poly Nv, hlogd_poly Ngi, hΔ_logd]
  refine ⟨hdζ_bd, ?_, ?_, hAbs_u_logd, hAbs_v_logd⟩
  · have hsum : (3 * (Ntr.deg : ℝ) + 3 + 3 * (M₀.deg : ℝ) + (pExp ρ - 1)) +
        (3 * (CuPoly.deg : ℝ) + 12 + 3 * (M₀.deg : ℝ) + (pExp ρ - 1)) ≤ 12 * Dtot := by
      rw [hDtot]; linarith [hp1]
    have := mul_le_mul_of_nonneg_right hsum he0
    linarith [hHu_logd, hFu_logd]
  · have hsum : (3 * (Ntr.deg : ℝ) + 3 + 3 * (M₀.deg : ℝ) + (pExp ρ - 1)) +
        (3 * (CvPoly.deg : ℝ) + 3 * (M₀.deg : ℝ) + (pExp ρ - 1)) ≤ 12 * Dtot := by
      rw [hDtot]; linarith [hp1]
    have := mul_le_mul_of_nonneg_right hsum he0
    linarith [hHu_logd, hFv_logd]

/-- Standalone pointwise forcing bound on the cold region `[0, cutPoint (-Kc) P]`. -/
private lemma cold_forcing_pt {ν Cref Kc J : ℝ} {ρ : ℕ} {M₀ Ng CuPoly CvPoly : PosPoly}
    {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ s₁ t x : ℝ}
    (hνpos : 0 < ν) (hCref1 : 1 ≤ Cref) (hM₀0 : 0 < M₀.coeff 0)
    (hCu_eval : ∀ a, CuPoly.eval a = 2 * Cref * (1 + a) + (4 + 2 * Cref * (1 + a)) * Ng.eval a + 2)
    (hCv_eval : ∀ a, CvPoly.eval a = (2 * a + 2) * Ng.eval a + 800 * (1 + a) * Ng.eval a / M₀.coeff 0 + 30)
    (ha0 : 0 < refA ν (y.β t)) (hβ0 : 0 < y.β t) (hP0 : 0 < refP ν (y.β t))
    (hP_le_2βa : refP ν (y.β t) ≤ 2 * y.β t * refA ν (y.β t))
    (hμ0 : 0 < refMu ν (y.β t)) (hΔ0 : 0 < deltaScale M₀ ρ (refA ν (y.β t)) (y.β t))
    (he0 : 0 ≤ (y.state t).speedE ν ρ)
    (he_bd : (y.state t).speedE ν ρ ≤ Ng.eval (refA ν (y.β t)) * y.β t ^ (-pExp ρ))
    (he_le_Δ : (y.state t).speedE ν ρ ≤ deltaScale M₀ ρ (refA ν (y.β t)) (y.β t))
    (hμP_le_Δ : 16 * refMu ν (y.β t) * refP ν (y.β t) ≤ deltaScale M₀ ρ (refA ν (y.β t)) (y.β t))
    (hbhc : |(y.state t).b| + |y.h t| + |y.cVelWithin ν s₀ s₁ t| ≤
      Ng.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t))
    (heps_bd : |(y.state t).eps ν ρ| ≤ (y.state t).speedE ν ρ + 8 * refMu ν (y.β t))
    (hPJ_le : refP ν (y.β t) ^ (-J) ≤ refMu ν (y.β t) * refP ν (y.β t) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) ∧
      ν⁻¹ * refP ν (y.β t) ^ (-J) ≤ deltaScale M₀ ρ (refA ν (y.β t)) (y.β t))
    (hx : x ∈ Icc 0 (cutPoint (-Kc) (refP ν (y.β t)))) (hx1 : x ≤ 1)
    (hRe_tx : |rawReactRem ν ρ F T (y.state t) x| ≤ refP ν (y.β t) ^ (-J))
    (hf_pos : 0 < profF ν (y.β t) x) (hf_P : profF ν (y.β t) x ≤ 2 * refP ν (y.β t))
    (hSdotU : gwNu (refA ν (y.β t)) ν x * |profF ν (y.β t) x - refSdotU ν (y.β t) x| ≤
      Cref * refA ν (y.β t) * refMu ν (y.β t) * refP ν (y.β t))
    (hF' : gwNu (refA ν (y.β t)) ν x * |profF' ν (y.β t) x| ≤
      Cref * refA ν (y.β t) * refMu ν (y.β t) * refP ν (y.β t))
    (hFaV : gw (refA ν (y.β t)) x * |refFaV ν (y.β t) x| ≤ 2 * refA ν (y.β t) + 2)
    (hSdotV : |refSdotV ν (y.β t) x| ≤ 300 * refP ν (y.β t))
    (hyh_leP : |(y.state t).yh ν x| ≤ 2 * refP ν (y.β t)) :
    let a := refA ν (y.β t); let P := refP ν (y.β t); let μ := refMu ν (y.β t)
    let Δ := deltaScale M₀ ρ a (y.β t)
    gwNu a ν x * |(y.state t).speedE ν ρ * (profF ν (y.β t) x - refSdotU ν (y.β t) x) +
        (2 * μ * (y.state t).b) * profF ν (y.β t) x +
        y.cVelWithin ν s₀ s₁ t * refFaU ν (y.β t) x - rawReactRem ν ρ F T (y.state t) x| ≤
      CuPoly.eval a * μ * P * Δ ∧
    gw a x * |y.cVelWithin ν s₀ s₁ t * refFaV ν (y.β t) x +
        (y.state t).eps ν ρ * (y.state t).yh ν x -
        (y.state t).speedE ν ρ * refSdotV ν (y.β t) x +
        ν⁻¹ * rawReactRem ν ρ F T (y.state t) x| ≤
      CvPoly.eval a * Δ := by
  intro a P μ Δ
  set βt := y.β t
  set e := (y.state t).speedE ν ρ
  have hgwNu_le1 : gwNu a ν x ≤ 1 := by
    rw [gwNu_eq_exp, Real.exp_le_one_iff]
    have : 0 ≤ a * x ^ 2 / (2 * ν) := by positivity
    linarith
  have hgw_le1 : gw a x ≤ 1 := gw_le_one' ha0.le x
  have hb_bd : |(y.state t).b| ≤ Ng.eval a * Δ := by linarith [hbhc, abs_nonneg (y.h t), abs_nonneg (y.cVelWithin ν s₀ s₁ t)]
  have hc_bd : |y.cVelWithin ν s₀ s₁ t| ≤ Ng.eval a * Δ := by linarith [hbhc, abs_nonneg (y.h t), abs_nonneg (y.state t).b]
  constructor
  · have htri : |e * (profF ν βt x - refSdotU ν βt x) + (2 * μ * (y.state t).b) * profF ν βt x +
          y.cVelWithin ν s₀ s₁ t * refFaU ν βt x - rawReactRem ν ρ F T (y.state t) x| ≤
        e * |profF ν βt x - refSdotU ν βt x| + 2 * μ * |(y.state t).b| * profF ν βt x +
        |y.cVelWithin ν s₀ s₁ t| * |profF' ν βt x| + |rawReactRem ν ρ F T (y.state t) x| := by
      have hFaU_abs : |refFaU ν βt x| ≤ |profF' ν βt x| := by
        unfold refFaU; rw [abs_neg, abs_mul, abs_of_nonneg hx.1]
        exact mul_le_of_le_one_left (abs_nonneg _) hx1
      calc |e * (profF ν βt x - refSdotU ν βt x) + (2 * μ * (y.state t).b) * profF ν βt x +
              y.cVelWithin ν s₀ s₁ t * refFaU ν βt x - rawReactRem ν ρ F T (y.state t) x|
          ≤ |e * (profF ν βt x - refSdotU ν βt x) + (2 * μ * (y.state t).b) * profF ν βt x +
              y.cVelWithin ν s₀ s₁ t * refFaU ν βt x| + |rawReactRem ν ρ F T (y.state t) x| := abs_sub _ _
        _ ≤ (|e * (profF ν βt x - refSdotU ν βt x)| + |(2 * μ * (y.state t).b) * profF ν βt x|) +
              |y.cVelWithin ν s₀ s₁ t * refFaU ν βt x| + |rawReactRem ν ρ F T (y.state t) x| := by
            have h1 := abs_add_le (e * (profF ν βt x - refSdotU ν βt x) + (2 * μ * (y.state t).b) * profF ν βt x)
              (y.cVelWithin ν s₀ s₁ t * refFaU ν βt x)
            have h2 := abs_add_le (e * (profF ν βt x - refSdotU ν βt x)) ((2 * μ * (y.state t).b) * profF ν βt x)
            linarith
        _ = e * |profF ν βt x - refSdotU ν βt x| + 2 * μ * |(y.state t).b| * profF ν βt x +
              |y.cVelWithin ν s₀ s₁ t| * |refFaU ν βt x| + |rawReactRem ν ρ F T (y.state t) x| := by
            rw [abs_mul, abs_of_nonneg he0, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
              abs_of_pos hμ0, abs_of_pos hf_pos, abs_mul]
        _ ≤ _ := by
            have := mul_le_mul_of_nonneg_left hFaU_abs (abs_nonneg (y.cVelWithin ν s₀ s₁ t))
            linarith
    have h1 : gwNu a ν x * (e * |profF ν βt x - refSdotU ν βt x|) ≤ Cref * (1 + a) * μ * P * Δ := by
      rw [show gwNu a ν x * (e * |profF ν βt x - refSdotU ν βt x|) = e * (gwNu a ν x * |profF ν βt x - refSdotU ν βt x|) by ring]
      calc e * (gwNu a ν x * |profF ν βt x - refSdotU ν βt x|)
          ≤ Δ * (Cref * a * μ * P) := mul_le_mul he_le_Δ hSdotU (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) hΔ0.le
        _ ≤ Cref * (1 + a) * μ * P * Δ := by
            have hnn : 0 ≤ Cref * μ * P * Δ := by positivity
            have : Cref * a * μ * P * Δ + Cref * μ * P * Δ = Cref * (1 + a) * μ * P * Δ := by ring
            linarith
    have h2 : gwNu a ν x * (2 * μ * |(y.state t).b| * profF ν βt x) ≤ 4 * Ng.eval a * μ * P * Δ := by
      have hNgΔ_nn : 0 ≤ Ng.eval a * Δ := mul_nonneg (Ng.eval_nonneg ha0.le) hΔ0.le
      calc gwNu a ν x * (2 * μ * |(y.state t).b| * profF ν βt x)
          ≤ 1 * (2 * μ * (Ng.eval a * Δ) * (2 * P)) :=
            mul_le_mul hgwNu_le1
              (mul_le_mul (mul_le_mul_of_nonneg_left hb_bd (by positivity)) hf_P hf_pos.le
                (mul_nonneg (by positivity) hNgΔ_nn))
              (mul_nonneg (mul_nonneg (by positivity) (abs_nonneg _)) hf_pos.le) zero_le_one
        _ = 4 * Ng.eval a * μ * P * Δ := by ring
    have h3 : gwNu a ν x * (|y.cVelWithin ν s₀ s₁ t| * |profF' ν βt x|) ≤ Cref * (1 + a) * Ng.eval a * μ * P * Δ := by
      rw [show gwNu a ν x * (|y.cVelWithin ν s₀ s₁ t| * |profF' ν βt x|) =
        |y.cVelWithin ν s₀ s₁ t| * (gwNu a ν x * |profF' ν βt x|) by ring]
      have hNgΔ_nn : 0 ≤ Ng.eval a * Δ := mul_nonneg (Ng.eval_nonneg ha0.le) hΔ0.le
      calc |y.cVelWithin ν s₀ s₁ t| * (gwNu a ν x * |profF' ν βt x|)
          ≤ (Ng.eval a * Δ) * (Cref * a * μ * P) :=
            mul_le_mul hc_bd hF' (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) hNgΔ_nn
        _ ≤ Cref * (1 + a) * Ng.eval a * μ * P * Δ := by
            have hNg0 : 0 ≤ Ng.eval a := Ng.eval_nonneg ha0.le
            have hnn : 0 ≤ Cref * Ng.eval a * μ * P * Δ := by positivity
            have : Cref * a * Ng.eval a * μ * P * Δ + Cref * Ng.eval a * μ * P * Δ =
                Cref * (1 + a) * Ng.eval a * μ * P * Δ := by ring
            linarith
    have h4 : gwNu a ν x * |rawReactRem ν ρ F T (y.state t) x| ≤ μ * P * Δ :=
      (mul_le_of_le_one_left (abs_nonneg _) hgwNu_le1).trans (hRe_tx.trans hPJ_le.1)
    have hgw_pos : 0 < gwNu a ν x := Real.exp_pos _
    have htot_u := mul_le_mul_of_nonneg_left htri hgw_pos.le
    rw [hCu_eval]
    have hnn1 : 0 ≤ Cref * (1 + a) * μ * P * Δ := by positivity
    have hNg0 : 0 ≤ Ng.eval a := Ng.eval_nonneg ha0.le
    have hnn2 : 0 ≤ Cref * (1 + a) * Ng.eval a * μ * P * Δ := by positivity
    have hnn3 : 0 ≤ μ * P * Δ := by positivity
    linarith
  · have htri : |y.cVelWithin ν s₀ s₁ t * refFaV ν βt x + (y.state t).eps ν ρ * (y.state t).yh ν x -
          e * refSdotV ν βt x + ν⁻¹ * rawReactRem ν ρ F T (y.state t) x| ≤
        |y.cVelWithin ν s₀ s₁ t| * |refFaV ν βt x| + |(y.state t).eps ν ρ| * |(y.state t).yh ν x| +
        e * |refSdotV ν βt x| + ν⁻¹ * |rawReactRem ν ρ F T (y.state t) x| := by
      calc |y.cVelWithin ν s₀ s₁ t * refFaV ν βt x + (y.state t).eps ν ρ * (y.state t).yh ν x -
              e * refSdotV ν βt x + ν⁻¹ * rawReactRem ν ρ F T (y.state t) x|
          ≤ |y.cVelWithin ν s₀ s₁ t * refFaV ν βt x + (y.state t).eps ν ρ * (y.state t).yh ν x -
              e * refSdotV ν βt x| + |ν⁻¹ * rawReactRem ν ρ F T (y.state t) x| := abs_add_le _ _
        _ ≤ (|y.cVelWithin ν s₀ s₁ t * refFaV ν βt x + (y.state t).eps ν ρ * (y.state t).yh ν x| +
              |e * refSdotV ν βt x|) + |ν⁻¹ * rawReactRem ν ρ F T (y.state t) x| := by
            linarith [abs_sub (y.cVelWithin ν s₀ s₁ t * refFaV ν βt x + (y.state t).eps ν ρ * (y.state t).yh ν x)
              (e * refSdotV ν βt x)]
        _ ≤ (|y.cVelWithin ν s₀ s₁ t * refFaV ν βt x| + |(y.state t).eps ν ρ * (y.state t).yh ν x|) +
              |e * refSdotV ν βt x| + |ν⁻¹ * rawReactRem ν ρ F T (y.state t) x| := by
            linarith [abs_add_le (y.cVelWithin ν s₀ s₁ t * refFaV ν βt x) ((y.state t).eps ν ρ * (y.state t).yh ν x)]
        _ = _ := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg he0, abs_mul, abs_of_pos (inv_pos.mpr hνpos)]
    have h1 : gw a x * (|y.cVelWithin ν s₀ s₁ t| * |refFaV ν βt x|) ≤ (2 * a + 2) * Ng.eval a * Δ := by
      rw [show gw a x * (|y.cVelWithin ν s₀ s₁ t| * |refFaV ν βt x|) =
        |y.cVelWithin ν s₀ s₁ t| * (gw a x * |refFaV ν βt x|) by ring]
      have hNgΔ_nn : 0 ≤ Ng.eval a * Δ := mul_nonneg (Ng.eval_nonneg ha0.le) hΔ0.le
      calc |y.cVelWithin ν s₀ s₁ t| * (gw a x * |refFaV ν βt x|)
          ≤ (Ng.eval a * Δ) * (2 * a + 2) := mul_le_mul hc_bd hFaV (mul_nonneg (gw_pos a x).le (abs_nonneg _)) hNgΔ_nn
        _ = (2 * a + 2) * Ng.eval a * Δ := by ring
    have heP_le : e * P ≤ 2 * (1 + a) * Ng.eval a / M₀.coeff 0 * Δ := by
      have h1' : e * P ≤ Ng.eval a * βt ^ (-pExp ρ) * (2 * βt * a) :=
        mul_le_mul he_bd hP_le_2βa hP0.le (mul_nonneg (Ng.eval_nonneg ha0.le) (Real.rpow_pos_of_pos hβ0 _).le)
      have hrew : Ng.eval a * βt ^ (-pExp ρ) * (2 * βt * a) = 2 * a * Ng.eval a * βt ^ (1 - pExp ρ) := by
        have : βt ^ (-pExp ρ) * βt = βt ^ (1 - pExp ρ) := by
          rw [← Real.rpow_add_one hβ0.ne']; congr 1; ring
        calc Ng.eval a * βt ^ (-pExp ρ) * (2 * βt * a) = 2 * a * Ng.eval a * (βt ^ (-pExp ρ) * βt) := by ring
          _ = _ := by rw [this]
      rw [hrew] at h1'
      have h2' : βt ^ (1 - pExp ρ) ≤ Δ / M₀.coeff 0 := by
        rw [le_div_iff₀ hM₀0]
        dsimp only [Δ, deltaScale]
        have := mul_le_mul_of_nonneg_right (M₀.eval_ge_const ha0.le) (Real.rpow_pos_of_pos hβ0 (1 - pExp ρ)).le
        linarith
      calc e * P ≤ 2 * a * Ng.eval a * (Δ / M₀.coeff 0) :=
            h1'.trans (mul_le_mul_of_nonneg_left h2' (mul_nonneg (by positivity) (Ng.eval_nonneg ha0.le)))
        _ = 2 * a * Ng.eval a / M₀.coeff 0 * Δ := by ring
        _ ≤ 2 * (1 + a) * Ng.eval a / M₀.coeff 0 * Δ := by
            have hnn : 0 ≤ Ng.eval a / M₀.coeff 0 * Δ := mul_nonneg (div_nonneg (Ng.eval_nonneg ha0.le) hM₀0.le) hΔ0.le
            have : 2 * a * Ng.eval a / M₀.coeff 0 * Δ + 2 * (Ng.eval a / M₀.coeff 0 * Δ) =
                2 * (1 + a) * Ng.eval a / M₀.coeff 0 * Δ := by ring
            linarith
    have h2 : gw a x * (|(y.state t).eps ν ρ| * |(y.state t).yh ν x|) ≤
        (4 * (1 + a) * Ng.eval a / M₀.coeff 0 + 1) * Δ := by
      have h2a : |(y.state t).eps ν ρ| * |(y.state t).yh ν x| ≤ (e + 8 * μ) * (2 * P) :=
        mul_le_mul heps_bd hyh_leP (abs_nonneg _) (by positivity)
      have h2b : (e + 8 * μ) * (2 * P) = 2 * (e * P) + 16 * μ * P := by ring
      have h2c : 2 * (e * P) + 16 * μ * P ≤ (4 * (1 + a) * Ng.eval a / M₀.coeff 0 + 1) * Δ := by
        have : 2 * (2 * (1 + a) * Ng.eval a / M₀.coeff 0 * Δ) + Δ =
            (4 * (1 + a) * Ng.eval a / M₀.coeff 0 + 1) * Δ := by ring
        linarith [heP_le, hμP_le_Δ]
      exact (mul_le_of_le_one_left (by positivity) hgw_le1).trans (by linarith [h2a, h2b, h2c])
    have h3 : gw a x * (e * |refSdotV ν βt x|) ≤ 600 * (1 + a) * Ng.eval a / M₀.coeff 0 * Δ := by
      have h3a : e * |refSdotV ν βt x| ≤ 300 * (e * P) := by
        have := mul_le_mul_of_nonneg_left hSdotV he0; linarith
      have h3b : 300 * (e * P) ≤ 600 * (1 + a) * Ng.eval a / M₀.coeff 0 * Δ := by
        have : 300 * (2 * (1 + a) * Ng.eval a / M₀.coeff 0 * Δ) =
            600 * (1 + a) * Ng.eval a / M₀.coeff 0 * Δ := by ring
        linarith [heP_le]
      exact (mul_le_of_le_one_left (by positivity) hgw_le1).trans (h3a.trans h3b)
    have h4 : gw a x * (ν⁻¹ * |rawReactRem ν ρ F T (y.state t) x|) ≤ Δ := by
      have h4a := mul_le_mul_of_nonneg_left hRe_tx (inv_pos.mpr hνpos).le
      exact (mul_le_of_le_one_left (by positivity) hgw_le1).trans (h4a.trans hPJ_le.2)
    have htot_v := mul_le_mul_of_nonneg_left htri (gw_pos a x).le
    have hdist : gw a x * (|y.cVelWithin ν s₀ s₁ t| * |refFaV ν βt x| + |(y.state t).eps ν ρ| * |(y.state t).yh ν x| +
          e * |refSdotV ν βt x| + ν⁻¹ * |rawReactRem ν ρ F T (y.state t) x|) =
        gw a x * (|y.cVelWithin ν s₀ s₁ t| * |refFaV ν βt x|) +
        gw a x * (|(y.state t).eps ν ρ| * |(y.state t).yh ν x|) +
        gw a x * (e * |refSdotV ν βt x|) +
        gw a x * (ν⁻¹ * |rawReactRem ν ρ F T (y.state t) x|) := by ring
    rw [hdist] at htot_v
    rw [hCv_eval]
    have hnn_Ng : 0 ≤ (1 + a) * Ng.eval a / M₀.coeff 0 * Δ :=
      mul_nonneg (div_nonneg (mul_nonneg (by positivity) (Ng.eval_nonneg ha0.le)) hM₀0.le) hΔ0.le
    have hexpand : ((2 * a + 2) * Ng.eval a + 800 * (1 + a) * Ng.eval a / M₀.coeff 0 + 30) * Δ =
        (2 * a + 2) * Ng.eval a * Δ + 800 * ((1 + a) * Ng.eval a / M₀.coeff 0 * Δ) + 30 * Δ := by ring
    have h4600 : (4 * (1 + a) * Ng.eval a / M₀.coeff 0 + 1) * Δ + 600 * (1 + a) * Ng.eval a / M₀.coeff 0 * Δ + Δ =
        604 * ((1 + a) * Ng.eval a / M₀.coeff 0 * Δ) + 2 * Δ := by ring
    linarith

set_option maxHeartbeats 1200000 in
/-- Standalone slow-parameter & envelope-derivative checks at a single time `t ∈ Icc s₀ s₁`. -/
private lemma cold_slow_coeff_t {ν Kc Cref Dtot a₀u a₀v cu cv γ : ℝ} {ρ : ℕ}
    {M₀ Ng Ntr CuPoly CvPoly Nu Nv Ngi Qμ Qslow : PosPoly}
    {y : ChartTraj} {s₀ s₁ t : ℝ}
    (hνpos : 0 < ν) (hp1 : 1 < pExp ρ) (hpL : pExp ρ < ν⁻¹) (hKc30 : 30 ≤ Kc)
    (hCref1 : 1 ≤ Cref) (hγ : γ = (pExp ρ - 1) / 6) (hcu : 0 < cu) (hcv : 0 < cv)
    (hDtot : Dtot = 20 + (CuPoly.deg : ℝ) + (CvPoly.deg : ℝ) + (Ntr.deg : ℝ) + (Nu.deg : ℝ) +
      (Nv.deg : ℝ) + (Ngi.deg : ℝ) + (M₀.deg : ℝ) + pExp ρ)
    (hQμ_eval : ∀ a, Qμ.eval a = 16 * Cref * (1 + a) ^ 7)
    (hQslow_eval : ∀ a, Qslow.eval a =
      64 * (1 + Kc) * Dtot * (1 + a) ^ 2 * Ng.eval a * (M₀.eval a + 1) + 16 * Cref * (1 + a) ^ 6)
    (huniq : UniqueDiffOn ℝ (Icc s₀ s₁)) (ht : t ∈ Icc s₀ s₁)
    (ha_C1 : ContDiffOn ℝ 1 (fun r => refA ν (y.β r)) (Icc s₀ s₁))
    (hμ_C1 : ContDiffOn ℝ 1 (fun r => refMu ν (y.β r)) (Icc s₀ s₁))
    (hP_C1 : ContDiffOn ℝ 1 (fun r => refP ν (y.β r)) (Icc s₀ s₁))
    (hpow_C1 : ContDiffOn ℝ 1 (fun r => y.β r ^ (1 - pExp ρ)) (Icc s₀ s₁))
    (hEnv_dt : |derivWithin (fun r => refA ν (y.β r)) (Icc s₀ s₁) t| ≤ 3 * |(y.state t).speedE ν ρ| ∧
      |derivWithin (fun r => refMu ν (y.β r)) (Icc s₀ s₁) t| ≤ 9 * |(y.state t).speedE ν ρ| * refMu ν (y.β t) ∧
      |derivWithin (fun r => refP ν (y.β r)) (Icc s₀ s₁) t| ≤ 3 * |(y.state t).speedE ν ρ| * refP ν (y.β t) ∧
      |derivWithin (fun r => y.β r ^ (1 - pExp ρ)) (Icc s₀ s₁) t| ≤
        (pExp ρ - 1) * |(y.state t).speedE ν ρ| * y.β t ^ (1 - pExp ρ))
    (hpoly_dw : ∀ Q : PosPoly,
      |derivWithin (fun r => Q.eval (refA ν (y.β r))) (Icc s₀ s₁) t| ≤
        3 * (Q.deg : ℝ) * (y.state t).speedE ν ρ * Q.eval (refA ν (y.β t)))
    (hβ1 : 1 < y.β t) (hβ_exp : Real.exp (max a₀u a₀v + 10) ≤ y.β t)
    (ha50 : 50000 ≤ refA ν (y.β t)) (ha_log_lo : Real.log (y.β t) ≤ refA ν (y.β t))
    (ha_log_hi : refA ν (y.β t) ≤ 3 * Real.log (y.β t))
    (hP_ge_β : y.β t ≤ refP ν (y.β t))
    (hP_exp : refP ν (y.β t) ≤ 4 * √(refA ν (y.β t)) * Real.exp (refA ν (y.β t) / 2))
    (hζ_lo : 5 / 8 ≤ cutPoint (-Kc) (refP ν (y.β t)))
    (hζ_lt1 : cutPoint (-Kc) (refP ν (y.β t)) < 1)
    (hμ0 : 0 < refMu ν (y.β t))
    (hμ_hi : refMu ν (y.β t) ≤ Cref * refA ν (y.β t) ^ 6 * refP ν (y.β t) ^ (-(1 / ν)))
    (he0 : 0 ≤ (y.state t).speedE ν ρ)
    (he_bd : (y.state t).speedE ν ρ ≤ Ng.eval (refA ν (y.β t)) * y.β t ^ (-pExp ρ))
    (hbhc : |(y.state t).b| + |y.h t| + |y.cVelWithin ν s₀ s₁ t| ≤
      Ng.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t))
    (hNg_β : Ng.eval (refA ν (y.β t)) * y.β t ^ (-1 : ℝ) ≤ M₀.coeff 0)
    (hq2 : Qμ.eval (refA ν (y.β t)) * y.β t ^ (-(ν⁻¹ - pExp ρ)) ≤ M₀.coeff 0)
    (hq4 : Qslow.eval (refA ν (y.β t)) * y.β t ^ (-((pExp ρ - 1) / 2)) ≤ min (1 / 4) (min cu cv)) :
    let af : ℝ → ℝ := fun r => refA ν (y.β r)
    let Pf : ℝ → ℝ := fun r => refP ν (y.β r)
    let μf : ℝ → ℝ := fun r => refMu ν (y.β r)
    let Δf : ℝ → ℝ := fun r => deltaScale M₀ ρ (af r) (y.β r)
    let ζf : ℝ → ℝ := fun r => cutPoint (-Kc) (Pf r)
    let Hu : ℝ → ℝ := fun r => Ntr.eval (af r) * Pf r * Δf r
    let Fu : ℝ → ℝ := fun r => CuPoly.eval (af r) * μf r * Pf r * Δf r
    let Fv : ℝ → ℝ := fun r => CvPoly.eval (af r) * Δf r
    let a := af t; let P := Pf t; let μ := μf t; let Δ := Δf t; let e := (y.state t).speedE ν ρ
    (max a₀u a₀v ≤ a ∧ 5 / 8 ≤ ζf t ∧ ζf t ≤ 3 / 2 ∧ 0 < Hu t ∧ 0 < Fu t ∧ 0 < Fv t ∧
      |y.aEffWithin ν s₀ s₁ t - a| + |(y.state t).eps ν ρ| +
        |derivWithin af (Icc s₀ s₁) t| + |derivWithin ζf (Icc s₀ s₁) t| ≤ Real.exp (-(γ * a)) ∧
      |derivWithin ζf (Icc s₀ s₁) t| ≤ 1 / 2 ∧
      |derivWithin Hu (Icc s₀ s₁) t / Hu t| + |derivWithin Fu (Icc s₀ s₁) t / Fu t| ≤ Real.exp (-(γ * a)) ∧
      |derivWithin Hu (Icc s₀ s₁) t / Hu t| + |derivWithin Fv (Icc s₀ s₁) t / Fv t| ≤ Real.exp (-(γ * a)) ∧
      |derivWithin (fun r => Nu.eval (af r) * Ngi.eval (af r) * μf r * Pf r * Δf r) (Icc s₀ s₁) t /
        (Nu.eval a * Ngi.eval a * μ * P * Δ)| ≤ cu * a ∧
      |derivWithin (fun r => Nv.eval (af r) * Ngi.eval (af r) * Δf r) (Icc s₀ s₁) t /
        (Nv.eval a * Ngi.eval a * Δ)| ≤ cv * a) ∧
    (e ≤ Δ ∧ 16 * μ * P ≤ Δ ∧ |y.h t| ≤ 1 ∧ |(y.state t).eps ν ρ| ≤ e + 8 * μ) := by
  intro af Pf μf Δf ζf Hu Fu Fv a P μ Δ e
  set βt := y.β t
  have hβ0 : 0 < βt := lt_trans zero_lt_one hβ1
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hP0 : 0 < P := lt_of_lt_of_le hβ0 hP_ge_β
  have hP1 : 1 < P := lt_of_lt_of_le hβ1 hP_ge_β
  have hΔ0 : 0 < Δ := mul_pos (M₀.eval_pos ha0.le) (Real.rpow_pos_of_pos hβ0 _)
  have hγ_pos : 0 < γ := by rw [hγ]; linarith
  have hDtot_ge1 : 1 ≤ Dtot := by
    rw [hDtot]
    have hnn : 0 ≤ (CuPoly.deg : ℝ) + (CvPoly.deg : ℝ) + (Ntr.deg : ℝ) + (Nu.deg : ℝ) + (Nv.deg : ℝ) +
        (Ngi.deg : ℝ) + (M₀.deg : ℝ) + pExp ρ := by positivity
    linarith
  have hDtot_pos : 0 < Dtot := by linarith
  have hmin_c : 0 < min cu cv := lt_min hcu hcv
  have ha_ge : max a₀u a₀v ≤ a := by
    have h1 : max a₀u a₀v + 10 ≤ Real.log βt := by
      have := Real.log_le_log (Real.exp_pos _) hβ_exp
      rwa [Real.log_exp] at this
    linarith
  have hexp_γ : βt ^ (-((pExp ρ - 1) / 2)) ≤ Real.exp (-(γ * a)) := by
    rw [Real.rpow_def_of_pos hβ0]
    apply Real.exp_le_exp.mpr
    have : γ * a ≤ ((pExp ρ - 1) / 2) * Real.log βt := by
      rw [hγ]
      have := mul_le_mul_of_nonneg_left ha_log_hi (by linarith : (0 : ℝ) ≤ (pExp ρ - 1) / 6)
      linarith
    linarith
  have he_le_Δ : e ≤ Δ := by
    have h1 : Ng.eval a * βt ^ (-pExp ρ) = (Ng.eval a * βt ^ (-1 : ℝ)) * βt ^ (1 - pExp ρ) := by
      rw [mul_assoc, ← Real.rpow_add hβ0]; congr 2; ring
    have h2 := mul_le_mul_of_nonneg_right (hNg_β.trans (M₀.eval_ge_const ha0.le)) (Real.rpow_pos_of_pos hβ0 (1 - pExp ρ)).le
    exact he_bd.trans (by rw [h1]; exact h2)
  have hμP_le_Δ : 16 * μ * P ≤ Δ := by
    rw [hQμ_eval] at hq2
    have h1 : μ * P ≤ Cref * a ^ 6 * P ^ (1 - 1 / ν) := by
      have hm := mul_le_mul_of_nonneg_right hμ_hi hP0.le
      have hrew : P ^ (-(1 / ν)) * P = P ^ (1 - 1 / ν) := by
        rw [← Real.rpow_add_one hP0.ne']; congr 1; ring
      calc μ * P ≤ (Cref * a ^ 6 * P ^ (-(1 / ν))) * P := hm
        _ = Cref * a ^ 6 * (P ^ (-(1 / ν)) * P) := by ring
        _ = Cref * a ^ 6 * P ^ (1 - 1 / ν) := by rw [hrew]
    have hP_rpow : P ^ (1 - 1 / ν) ≤ βt ^ (1 - 1 / ν) :=
      Real.rpow_le_rpow_of_nonpos hβ0 hP_ge_β (by rw [one_div]; linarith [hp1, hpL])
    have h2 : 16 * μ * P ≤ (16 * Cref * (1 + a) ^ 7 * βt ^ (-(ν⁻¹ - pExp ρ))) * βt ^ (1 - pExp ρ) := by
      have ha6 : a ^ 6 ≤ (1 + a) ^ 7 :=
        (pow_le_pow_left₀ ha0.le (by linarith) 6).trans (pow_le_pow_right₀ (by linarith) (by norm_num))
      have h3 : 16 * Cref * a ^ 6 ≤ 16 * Cref * (1 + a) ^ 7 :=
        mul_le_mul_of_nonneg_left ha6 (by positivity)
      have h4 : βt ^ (1 - 1 / ν) = βt ^ (-(ν⁻¹ - pExp ρ)) * βt ^ (1 - pExp ρ) := by
        rw [← Real.rpow_add hβ0]; congr 1; rw [one_div]; ring
      rw [h4] at hP_rpow
      calc 16 * μ * P ≤ 16 * (Cref * a ^ 6 * P ^ (1 - 1 / ν)) := by linarith
        _ ≤ 16 * (Cref * (1 + a) ^ 7 * (βt ^ (-(ν⁻¹ - pExp ρ)) * βt ^ (1 - pExp ρ))) := by
            have := mul_le_mul h3 hP_rpow (Real.rpow_pos_of_pos hP0 _).le (by positivity)
            linarith
        _ = _ := by ring
    exact h2.trans (mul_le_mul_of_nonneg_right (hq2.trans (M₀.eval_ge_const ha0.le))
      (Real.rpow_pos_of_pos hβ0 (1 - pExp ρ)).le)
  have hμ_le_βpm : μ ≤ Cref * (1 + a) ^ 6 * βt ^ (-(pExp ρ - 1)) := by
    have h1 : P ^ (-(1 / ν)) ≤ βt ^ (-(pExp ρ - 1)) := by
      have ha_exp : -(1 / ν) ≤ -(pExp ρ - 1) := by rw [one_div]; linarith
      calc P ^ (-(1 / ν)) ≤ βt ^ (-(1 / ν)) :=
            Real.rpow_le_rpow_of_nonpos hβ0 hP_ge_β (by have h1 : (0 : ℝ) < 1 / ν := div_pos one_pos hνpos; linarith)
        _ ≤ βt ^ (-(pExp ρ - 1)) := Real.rpow_le_rpow_of_exponent_le hβ1.le ha_exp
    have ha6 : a ^ 6 ≤ (1 + a) ^ 6 := pow_le_pow_left₀ ha0.le (by linarith) 6
    exact hμ_hi.trans (mul_le_mul (mul_le_mul_of_nonneg_left ha6 (by linarith [hCref1])) h1
      (Real.rpow_pos_of_pos hP0 _).le (by positivity))
  have hbig_pref : 1 ≤ 64 * (1 + Kc) * Dtot * (1 + a) ^ 2 := by
    calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
      _ ≤ (64 * (1 + Kc)) * Dtot * (1 + a) ^ 2 :=
          mul_le_mul (mul_le_mul (by linarith [hKc30]) hDtot_ge1 zero_le_one (by positivity))
            (one_le_pow₀ (by linarith [ha0])) zero_le_one (by positivity)
  have hNgΔ_le_Q : Ng.eval a * M₀.eval a ≤
      64 * (1 + Kc) * Dtot * (1 + a) ^ 2 * Ng.eval a * (M₀.eval a + 1) + 16 * Cref * (1 + a) ^ 6 := by
    have h2' : Ng.eval a * M₀.eval a ≤ Ng.eval a * (M₀.eval a + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (Ng.eval_nonneg ha0.le)
    have h3' : Ng.eval a * (M₀.eval a + 1) ≤ (64 * (1 + Kc) * Dtot * (1 + a) ^ 2) * (Ng.eval a * (M₀.eval a + 1)) :=
      le_mul_of_one_le_left (mul_nonneg (Ng.eval_nonneg ha0.le) (by linarith [M₀.eval_nonneg ha0.le])) hbig_pref
    have h4' : 0 ≤ 16 * Cref * (1 + a) ^ 6 := by positivity
    linarith
  have hh1 : |y.h t| ≤ 1 := by
    have h1 : |y.h t| ≤ Ng.eval a * Δ := by linarith [hbhc, abs_nonneg (y.state t).b, abs_nonneg (y.cVelWithin ν s₀ s₁ t)]
    have h2 : Ng.eval a * Δ ≤ Qslow.eval a * βt ^ (-((pExp ρ - 1) / 2)) := by
      rw [hQslow_eval]
      have hpow : βt ^ (1 - pExp ρ) ≤ βt ^ (-((pExp ρ - 1) / 2)) :=
        Real.rpow_le_rpow_of_exponent_le hβ1.le (by linarith)
      unfold Δ Δf deltaScale
      rw [← mul_assoc]
      exact mul_le_mul hNgΔ_le_Q hpow (Real.rpow_pos_of_pos hβ0 _).le
        (by rw [← hQslow_eval]; exact Qslow.eval_nonneg ha0.le)
    have h4 : Qslow.eval a * βt ^ (-((pExp ρ - 1) / 2)) ≤ 1 / 4 := hq4.trans (min_le_left _ _)
    linarith
  have heps_bd : |(y.state t).eps ν ρ| ≤ e + 8 * μ := by
    have hA_le8 : (y.state t).A ≤ 8 := by
      unfold ChartState.A
      dsimp only [ChartTraj.state]
      have h1 : Real.exp (2 * y.h t) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith [(abs_le.mp hh1).2])
      have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h2] at h1
      have h3 : Real.exp 1 ^ 2 ≤ (2.8 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 2
      norm_num at h3; linarith
    have hA_pos : 0 < (y.state t).A := Real.exp_pos _
    unfold ChartState.eps
    change |e + (y.state t).A * μ| ≤ e + 8 * μ
    rw [abs_of_nonneg (add_nonneg he0 (mul_nonneg hA_pos.le hμ0.le))]
    have := mul_le_mul_of_nonneg_right hA_le8 hμ0.le
    linarith
  have hq4_q : Qslow.eval a * βt ^ (-(pExp ρ - 1)) ≤ (1 / 4) * Real.exp (-(γ * a)) := by
    have hsplit : βt ^ (-(pExp ρ - 1)) = βt ^ (-((pExp ρ - 1) / 2)) * βt ^ (-((pExp ρ - 1) / 2)) := by
      rw [← Real.rpow_add hβ0]; congr 1; ring
    rw [hsplit, ← mul_assoc]
    exact mul_le_mul (hq4.trans (min_le_left _ _)) hexp_γ (Real.rpow_pos_of_pos hβ0 _).le (by norm_num)
  have hβp_le : βt ^ (-pExp ρ) ≤ βt ^ (-(pExp ρ - 1)) :=
    Real.rpow_le_rpow_of_exponent_le hβ1.le (by linarith)
  obtain ⟨hdζ_bd, hHuFu_logd, hHuFv_logd, hAbs_u_logd, hAbs_v_logd⟩ :=
    cold_envelopes_logd (M₀ := M₀) (Ntr := Ntr) (CuPoly := CuPoly) (CvPoly := CvPoly)
      (Nu := Nu) (Nv := Nv) (Ngi := Ngi) hKc30 hp1 hDtot huniq ht ha_C1 hμ_C1 hP_C1 hpow_C1
      hEnv_dt hpoly_dw ha50 hβ0 hP0 hP1 hP_exp hμ0 he0
  have hslow_dom : |y.aEffWithin ν s₀ s₁ t - a| + |(y.state t).eps ν ρ| +
      |derivWithin af (Icc s₀ s₁) t| + |derivWithin ζf (Icc s₀ s₁) t| ≤ Qslow.eval a * βt ^ (-(pExp ρ - 1)) ∧
      12 * Dtot * e ≤ Qslow.eval a * βt ^ (-(pExp ρ - 1)) := by
    have haEff_diff : |y.aEffWithin ν s₀ s₁ t - a| ≤ Ng.eval a * Δ := by
      have h1 : y.aEffWithin ν s₀ s₁ t - a = y.cVelWithin ν s₀ s₁ t := by
        unfold ChartTraj.aEffWithin ChartTraj.aEffOn ChartTraj.cVelWithin a af; ring
      rw [h1]; linarith [hbhc, abs_nonneg (y.state t).b, abs_nonneg (y.h t)]
    have hda_bd : |derivWithin af (Icc s₀ s₁) t| ≤ 3 * e := by
      have := hEnv_dt.1; rwa [abs_of_nonneg he0] at this
    have hsum_e : e + 3 * e + 6 * (1 + Kc) * a * e ≤ 10 * (1 + Kc) * (1 + a) * Ng.eval a * βt ^ (-(pExp ρ - 1)) := by
      have h1 : 4 + 6 * (1 + Kc) * a ≤ 10 * (1 + Kc) * (1 + a) := by
        have h1a : (4 : ℝ) ≤ 10 * (1 + Kc) := by linarith [hKc30]
        have h1b : 6 * (1 + Kc) * a ≤ 10 * (1 + Kc) * a :=
          mul_le_mul_of_nonneg_right (by linarith [hKc30]) ha0.le
        linarith
      calc e + 3 * e + 6 * (1 + Kc) * a * e = (4 + 6 * (1 + Kc) * a) * e := by ring
        _ ≤ 10 * (1 + Kc) * (1 + a) * (Ng.eval a * βt ^ (-(pExp ρ - 1))) :=
            mul_le_mul h1 (he_bd.trans (mul_le_mul_of_nonneg_left hβp_le (Ng.eval_nonneg ha0.le))) he0 (by positivity)
        _ = _ := by ring
    have hΔ_rew : Ng.eval a * Δ = Ng.eval a * M₀.eval a * βt ^ (-(pExp ρ - 1)) := by
      unfold Δ Δf deltaScale; rw [show 1 - pExp ρ = -(pExp ρ - 1) by ring]; ring
    rw [hQslow_eval]
    constructor
    · have hpart1 : (10 * (1 + Kc) * (1 + a) * Ng.eval a + Ng.eval a * M₀.eval a) ≤
          64 * (1 + Kc) * Dtot * (1 + a) ^ 2 * Ng.eval a * (M₀.eval a + 1) := by
        have h2 : 1 ≤ 1 + a := by linarith
        have h3 : 1 ≤ M₀.eval a + 1 := by linarith [M₀.eval_nonneg ha0.le]
        have hNg_nn := Ng.eval_nonneg ha0.le
        have hA : 10 * (1 + Kc) * (1 + a) * Ng.eval a ≤
            10 * (1 + Kc) * Dtot * (1 + a) ^ 2 * Ng.eval a * (M₀.eval a + 1) := by
          have hstep1 : 10 * (1 + Kc) * (1 + a) ≤ 10 * (1 + Kc) * Dtot * (1 + a) ^ 2 := by
            have hD1a : 1 ≤ Dtot * (1 + a) := one_le_mul_of_one_le_of_one_le hDtot_ge1 h2
            calc 10 * (1 + Kc) * (1 + a) = 10 * (1 + Kc) * (1 + a) * 1 := by ring
              _ ≤ 10 * (1 + Kc) * (1 + a) * (Dtot * (1 + a)) := mul_le_mul_of_nonneg_left hD1a (by positivity)
              _ = 10 * (1 + Kc) * Dtot * (1 + a) ^ 2 := by ring
          calc 10 * (1 + Kc) * (1 + a) * Ng.eval a
              ≤ 10 * (1 + Kc) * Dtot * (1 + a) ^ 2 * Ng.eval a := mul_le_mul_of_nonneg_right hstep1 hNg_nn
            _ ≤ 10 * (1 + Kc) * Dtot * (1 + a) ^ 2 * Ng.eval a * (M₀.eval a + 1) := le_mul_of_one_le_right (by positivity) h3
        have hB : Ng.eval a * M₀.eval a ≤ 1 * (1 + Kc) * Dtot * (1 + a) ^ 2 * Ng.eval a * (M₀.eval a + 1) := by
          have h12 : 1 ≤ 1 * (1 + Kc) * Dtot * (1 + a) ^ 2 := by
            calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
              _ ≤ (1 * (1 + Kc)) * Dtot * (1 + a) ^ 2 :=
                  mul_le_mul (mul_le_mul (by linarith [hKc30]) hDtot_ge1 zero_le_one (by positivity))
                    (one_le_pow₀ h2) zero_le_one (by positivity)
          calc Ng.eval a * M₀.eval a
              ≤ Ng.eval a * (M₀.eval a + 1) := mul_le_mul_of_nonneg_left (by linarith) hNg_nn
            _ ≤ (1 * (1 + Kc) * Dtot * (1 + a) ^ 2) * (Ng.eval a * (M₀.eval a + 1)) :=
                le_mul_of_one_le_left (mul_nonneg hNg_nn (by linarith)) h12
            _ = 1 * (1 + Kc) * Dtot * (1 + a) ^ 2 * Ng.eval a * (M₀.eval a + 1) := by ring
        have hnn : 0 ≤ (1 + Kc) * Dtot * (1 + a) ^ 2 * Ng.eval a * (M₀.eval a + 1) := by positivity
        linarith
      have hpart2 : 8 * μ ≤ 16 * Cref * (1 + a) ^ 6 * βt ^ (-(pExp ρ - 1)) := by
        have := mul_le_mul_of_nonneg_left hμ_le_βpm (by norm_num : (0 : ℝ) ≤ 8)
        have hnn : 0 ≤ Cref * (1 + a) ^ 6 * βt ^ (-(pExp ρ - 1)) := by positivity
        linarith
      have hm1 := mul_le_mul_of_nonneg_right hpart1 (Real.rpow_pos_of_pos hβ0 (-(pExp ρ - 1))).le
      linarith [haEff_diff, heps_bd, hda_bd, hdζ_bd, hsum_e, hΔ_rew, hm1, hpart2]
    · have h1 : 12 * Dtot * Ng.eval a ≤ 64 * (1 + Kc) * Dtot * (1 + a) ^ 2 * Ng.eval a * (M₀.eval a + 1) +
          16 * Cref * (1 + a) ^ 6 := by
        have h2 : 1 ≤ (1 + Kc) * (1 + a) ^ 2 :=
          one_le_mul_of_one_le_of_one_le (by linarith [hKc30]) (one_le_pow₀ (by linarith))
        have h3 : 1 ≤ M₀.eval a + 1 := by linarith [M₀.eval_nonneg ha0.le]
        have h4 : 0 ≤ 16 * Cref * (1 + a) ^ 6 := by positivity
        have hNg_nn := Ng.eval_nonneg ha0.le
        have hA : 12 * Dtot * Ng.eval a ≤ 12 * ((1 + Kc) * (1 + a) ^ 2) * (Dtot * Ng.eval a) * (M₀.eval a + 1) := by
          have hA1 := le_mul_of_one_le_left (mul_nonneg hDtot_pos.le hNg_nn) h2
          have hA2 := mul_le_mul_of_nonneg_left hA1 (by norm_num : (0 : ℝ) ≤ 12)
          have hA3 := le_mul_of_one_le_right (show 0 ≤ 12 * ((1 + Kc) * (1 + a) ^ 2) * (Dtot * Ng.eval a) by positivity) h3
          linarith
        have hnn : 0 ≤ (1 + Kc) * Dtot * (1 + a) ^ 2 * Ng.eval a * (M₀.eval a + 1) := by positivity
        linarith
      calc 12 * Dtot * e
          ≤ 12 * Dtot * (Ng.eval a * βt ^ (-(pExp ρ - 1))) :=
            mul_le_mul_of_nonneg_left (he_bd.trans (mul_le_mul_of_nonneg_left hβp_le (Ng.eval_nonneg ha0.le))) (by positivity)
        _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hβ0 _).le
  have hexp_le1 : Real.exp (-(γ * a)) ≤ 1 := Real.exp_le_one_iff.mpr (by have : 0 ≤ γ * a := mul_nonneg hγ_pos.le ha0.le; linarith)
  have h12_e_cu : 12 * Dtot * e ≤ min cu cv * a := by
    have h1 : 12 * Dtot * e ≤ Qslow.eval a * βt ^ (-((pExp ρ - 1) / 2)) :=
      hslow_dom.2.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hβ1.le (by linarith)) (Qslow.eval_nonneg ha0.le))
    have h2 : Qslow.eval a * βt ^ (-((pExp ρ - 1) / 2)) ≤ min cu cv := hq4.trans (min_le_right _ _)
    exact (h1.trans h2).trans (le_mul_of_one_le_right hmin_c.le ha1)
  refine ⟨⟨ha_ge, hζ_lo, by linarith,
    mul_pos (mul_pos (Ntr.eval_pos ha0.le) hP0) hΔ0,
    mul_pos (mul_pos (mul_pos (CuPoly.eval_pos ha0.le) hμ0) hP0) hΔ0,
    mul_pos (CvPoly.eval_pos ha0.le) hΔ0,
    hslow_dom.1.trans (by linarith [hq4_q, Real.exp_pos (-(γ * a))]),
    by have h1 : |derivWithin ζf (Icc s₀ s₁) t| ≤ (1 / 4) * Real.exp (-(γ * a)) := by
         linarith [hslow_dom.1, hq4_q, abs_nonneg (y.aEffWithin ν s₀ s₁ t - a), abs_nonneg ((y.state t).eps ν ρ),
           abs_nonneg (derivWithin af (Icc s₀ s₁) t)]
       linarith,
    by linarith [hHuFu_logd, hslow_dom.2, hq4_q, Real.exp_pos (-(γ * a))],
    by linarith [hHuFv_logd, hslow_dom.2, hq4_q, Real.exp_pos (-(γ * a))],
    hAbs_u_logd.trans (by
      have hDe : 0 ≤ Dtot * e := mul_nonneg hDtot_pos.le he0
      have := mul_le_mul_of_nonneg_right (min_le_left cu cv) ha0.le
      linarith [h12_e_cu, hDe]),
    hAbs_v_logd.trans (by
      have hDe : 0 ≤ Dtot * e := mul_nonneg hDtot_pos.le he0
      have := mul_le_mul_of_nonneg_right (min_le_right cu cv) ha0.le
      linarith [h12_e_cu, hDe])⟩,
    he_le_Δ, hμP_le_Δ, hh1, heps_bd⟩

set_option maxHeartbeats 3600000 in
/-- **Reusable core for #5 (`coldgradv5:physical`) and #12 (`rawprepv5:theorem`)**:
conditional ONLY on #3 (`coldgradv5_theorem_statement'`), taking the cold depth bound
`|rawZv| ≤ Ndep(a) Δ (1 + refDepth)` as a hypothesis (and deriving `|rawReactRem| ≤ P^(-J)` directly). -/
theorem coldgradv5_physical_of_depth_bound (ν : ℝ) (ρ : ℕ) (Kminus Kplus : ℝ)
    (hGrad : coldgradv5_theorem_statement')
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hpL : pExp ρ < ν⁻¹)
    (hKm : 0 < Kminus) (hKmp : Kminus ≤ Kplus)
    (M₀ Ng Ndep Ntr Ngi : PosPoly) (Cf Kc : ℝ) (hCf : 0 < Cf)
    (hKc : max 30 (10 * (1 / ν + pExp ρ + 4)) ≤ Kc) :
    ∃ (N : PosPoly) (βstar : ℝ), 1 < βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
        ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
        βstar ≤ y.β s₀ →
        ChartGaugeH1' ν ρ Kminus Kplus M₀ Ng y s₀ s₁ →
        (∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc 0 (cutPoint (-Kc) ((y.state s).P ν)),
          0 ≤ (y.state s).fullFuel ν ρ F x ∧ (y.state s).fullFuel ν ρ F x ≤ Cf * y.β s ∧
          |(y.state s).rawZv ν ρ T x| ≤
            Ndep.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) *
              (1 + refDepth ν (y.β s) x)) →
        (∀ s ∈ Icc s₀ s₁,
          let ys := y.state s
          let a := ys.a ν
          let P := ys.P ν
          let Δ := deltaScale M₀ ρ a (y.β s)
          let ζ := cutPoint (-Kc) P
          |deriv (ys.rawZu ν ρ F) ζ| + |deriv (ys.rawZv ν ρ T) ζ| ≤ Ntr.eval a * P * Δ) →
        (∀ x ∈ Icc 0 (cutPoint (-Kc) ((y.state s₀).P ν)),
          let ys₀ := y.state s₀
          let a₀ := ys₀.a ν
          let P₀ := ys₀.P ν
          let μ₀ := ys₀.mu ν
          let Δ₀ := deltaScale M₀ ρ a₀ (y.β s₀)
          gwNu a₀ ν x * |deriv (ys₀.rawZu ν ρ F) x| ≤ Ngi.eval a₀ * μ₀ * P₀ * Δ₀ ∧
          gw a₀ x * |deriv (ys₀.rawZv ν ρ T) x| ≤ Ngi.eval a₀ * Δ₀) →
        ∀ s ∈ Icc s₀ s₁,
          let ys := y.state s
          let a := ys.a ν
          let P := ys.P ν
          let μ := ys.mu ν
          let Δ := deltaScale M₀ ρ a (y.β s)
          let ζ := cutPoint (-Kc) P
          let Du := dilOp (ys.rawZu ν ρ F)
          let Dv := dilOp (ys.rawZv ν ρ T)
          (∀ x ∈ Icc 0 ζ,
            |Du x| ≤ N.eval a * μ * P * Δ / gwNu a ν x ∧
            |Dv x| ≤ N.eval a * Δ * (1 + x ^ 2 / gw a x)) ∧
          √(∫ x in Icc 0 ζ, (Du x ^ 2 + Dv x ^ 2) * gw a x) ≤ N.eval a * √P * Δ ∧
          (∫ x in Icc 0 ζ, gwNu a ν x * |Du x|) ≤ N.eval a * μ * P * Δ ∧
          √(∫ x in Icc 0 ζ, Du x ^ 2 * gwNu a ν x) ≤ N.eval a * √μ * P * Δ := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hνpos : 0 < ν := by linarith
  have hp1 : 1 < pExp ρ := one_lt_pExp_of_ge_two hρ
  have hpm1 : 0 < pExp ρ - 1 := by linarith
  have hgap : 0 < ν⁻¹ - pExp ρ := by linarith
  -- Choose reaction error order `J := 1 / ν + pExp ρ` so `max 30 (10 * (J + 4)) = max 30 (10 * (1 / ν + pExp ρ + 4)) ≤ Kc`
  set J : ℝ := 1 / ν + pExp ρ
  have hJ_pos : 0 < J := by positivity
  have hKcJ : max 30 (10 * (J + 4)) ≤ Kc := hKc
  have hKc30 : 30 ≤ Kc := (le_max_left _ _).trans hKcJ
  -- Instantiate #3 (`coldgradv5_of_classical_even`) with `γ := (pExp ρ - 1) / 6`, `M := 0`, for `(d, k) = (ν, ν)` and `(1, 1)`
  set γ : ℝ := (pExp ρ - 1) / 6
  have hγ_pos : 0 < γ := by positivity
  obtain ⟨a₀u, cu, Nu, ha₀u, hcu, hGrad_u⟩ :=
    coldgradv5_of_classical_even hGrad hνpos le_rfl hγ_pos le_rfl
  obtain ⟨a₀v, cv, Nv, ha₀v, hcv, hGrad_v⟩ :=
    coldgradv5_of_classical_even hGrad one_pos le_rfl hγ_pos le_rfl
  -- Reference bundle, reaction error bound, regularity, and envelope C¹ lemmas
  obtain ⟨Cref, βref, hCref1, hβref, hRef⟩ := cold_ref_bundle hKc30
  obtain ⟨βre, hβre, hRe_bd⟩ := cold_reaction_error_of_depth hν hρ hKm hKmp M₀ Ng Ndep hCf hJ_pos hKcJ
  obtain ⟨βreg, hβreg, hReg⟩ := cold_raw_regularity_symm hν hρ
  obtain ⟨βenv, hβenv, hEnv⟩ := env_c1_and_log_deriv hν hρ
  -- Build opaque forcing envelopes `CuPoly`, `CvPoly`, and final polynomial `N`
  have hM₀0 : 0 < M₀.coeff 0 := M₀.pos_zero
  obtain ⟨CuPoly, hCu_eval⟩ : ∃ P : PosPoly, ∀ a, P.eval a =
      2 * Cref * (1 + a) + (4 + 2 * Cref * (1 + a)) * Ng.eval a + 2 :=
    ⟨((PosPoly.oneAddPow (2 * Cref) (by positivity) 1).add
      (((PosPoly.const 4 (by norm_num)).add (PosPoly.oneAddPow (2 * Cref) (by positivity) 1)).mul Ng)).add
      (PosPoly.const 2 (by norm_num)),
     fun a => by simp only [PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_oneAddPow, pow_one]⟩
  obtain ⟨CvPoly, hCv_eval⟩ : ∃ P : PosPoly, ∀ a, P.eval a =
      (2 * a + 2) * Ng.eval a + 800 * (1 + a) * Ng.eval a / M₀.coeff 0 + 30 :=
    ⟨(((PosPoly.linear 2 2 (by norm_num) (by norm_num)).mul Ng).add
      ((PosPoly.oneAddPow (800 / M₀.coeff 0) (by positivity) 1).mul Ng)).add (PosPoly.const 30 (by norm_num)),
     fun a => by simp only [PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_linear,
       PosPoly.eval_oneAddPow, pow_one]; ring⟩
  -- After applying `hGrad_u` and `hGrad_v` + absorbing initial terms, we get:
  -- `gwNu * |u_x| ≤ SuPoly(a) * μ * P * Δ` and `gw * |v_x| ≤ SvPoly(a) * Δ`
  obtain ⟨SuPoly, hSu_eval⟩ : ∃ P : PosPoly, ∀ a, P.eval a =
      Nu.eval a * (CuPoly.eval a + Cref * (1 + a) ^ 6 * Ntr.eval a) + Nu.eval a * Ngi.eval a :=
    ⟨(Nu.mul (CuPoly.add ((PosPoly.oneAddPow Cref (by positivity) 6).mul Ntr))).add (Nu.mul Ngi),
     fun a => by simp only [PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_oneAddPow]⟩
  obtain ⟨SvPoly, hSv_eval⟩ : ∃ P : PosPoly, ∀ a, P.eval a =
      Nv.eval a * (CvPoly.eval a + Cref * (1 + a) * Ntr.eval a) + Nv.eval a * Ngi.eval a :=
    ⟨(Nv.mul (CvPoly.add ((PosPoly.oneAddPow Cref (by positivity) 1).mul Ntr))).add (Nv.mul Ngi),
     fun a => by simp only [PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_oneAddPow, pow_one]⟩
  -- Final output polynomial `N` dominating all 5 outputs of `cold_pointwise_to_mass`:
  obtain ⟨N, hN_eval⟩ : ∃ P : PosPoly, ∀ a, P.eval a =
      2 * Cref * (1 + a) ^ 7 * SuPoly.eval a + 4 * SvPoly.eval a * (2 + a) :=
    ⟨((PosPoly.oneAddPow (2 * Cref) (by positivity) 7).mul SuPoly).add
      ((SvPoly.smulPos 4 (by norm_num)).mul (PosPoly.linear 2 1 (by norm_num) zero_le_one)),
     fun a => by simp only [PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_smulPos, PosPoly.eval_oneAddPow,
       PosPoly.eval_linear]; ring⟩
  -- Slow-parameter smallness thresholds!
  -- Collect degree sum `Dtot` for all log-derivatives of envelopes
  set Dtot : ℝ := 20 + (CuPoly.deg : ℝ) + (CvPoly.deg : ℝ) + (Ntr.deg : ℝ) + (Nu.deg : ℝ) + (Nv.deg : ℝ) +
    (Ngi.deg : ℝ) + (M₀.deg : ℝ) + pExp ρ
  have hDtot_ge1 : 1 ≤ Dtot := by
    dsimp only [Dtot]
    have hnn : 0 ≤ (CuPoly.deg : ℝ) + (CvPoly.deg : ℝ) + (Ntr.deg : ℝ) + (Nu.deg : ℝ) + (Nv.deg : ℝ) +
        (Ngi.deg : ℝ) + (M₀.deg : ℝ) + pExp ρ := by positivity
    linarith
  have hDtot_pos : 0 < Dtot := by linarith
  -- Thresholds via `posPoly_refA_mul_rpow_neg_le`:
  -- (T1) `Ng(a) * β^(-1) ≤ M₀.coeff 0` (so `e ≤ Δ`, `|aEff - a| ≤ ...`, etc.)
  obtain ⟨βt1, hβt1, ht1⟩ := posPoly_refA_mul_rpow_neg_le Ng one_pos hM₀0
  -- (T2) `Cref * a^6 * β^(-(1/ν - pExp ρ)) ≤ M₀.coeff 0 / 16` (so `μ * P ≤ Δ / 8`, `μ ≤ Δ`)
  obtain ⟨Qμ, hQμ_eval⟩ : ∃ Q : PosPoly, ∀ a, Q.eval a = 16 * Cref * (1 + a) ^ 7 :=
    ⟨PosPoly.oneAddPow (16 * Cref) (by positivity) 7, fun a => by simp only [PosPoly.eval_oneAddPow]⟩
  obtain ⟨βt2, hβt2, ht2⟩ := posPoly_refA_mul_rpow_neg_le Qμ hgap hM₀0
  -- (T3) `Cref * β^(-2) ≤ M₀.coeff 0` (for `P^(-J) ≤ μ * P * Δ` and `2 * P^(-J) ≤ Δ`)
  obtain ⟨βt3, hβt3, ht3⟩ := posPoly_refA_mul_rpow_neg_le (PosPoly.const (2 * Cref) (by positivity))
    (show (0 : ℝ) < 2 by norm_num) hM₀0
  -- (T4) Slow-parameter decay: `(20 * (1 + Kc) * (1 + a) * Ng(a) * (M₀(a) + 1) * Dtot + 16 * Cref * (1 + a)^6) * β^(-(pExp ρ - 1)/2) ≤ 1/4`
  -- Wait: since `a ≤ 3 log β`, `exp(-γ a) ≥ exp(-(p-1)/2 * log β) = β^(-(p-1)/2)`!
  -- So if `Q_slow(a) * β^(-(p-1)/2) ≤ 1/2`, then `Q_slow(a) * β^(-(p-1)) ≤ (1/2) * β^(-(p-1)/2) ≤ exp(-γ a)`!!
  obtain ⟨Qslow, hQslow_eval⟩ : ∃ Q : PosPoly, ∀ a, Q.eval a =
      64 * (1 + Kc) * Dtot * (1 + a) ^ 2 * Ng.eval a * (M₀.eval a + 1) + 16 * Cref * (1 + a) ^ 6 :=
    ⟨(((PosPoly.oneAddPow (64 * (1 + Kc) * Dtot) (by positivity) 2).mul Ng).mul
      (M₀.add (PosPoly.const 1 one_pos))).add (PosPoly.oneAddPow (16 * Cref) (by positivity) 6),
     fun a => by simp only [PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_oneAddPow]⟩
  have hpm_half : 0 < (pExp ρ - 1) / 2 := by linarith
  have hmin_c : 0 < min cu cv := lt_min hcu hcv
  obtain ⟨βt4, hβt4, ht4⟩ := posPoly_refA_mul_rpow_neg_le Qslow hpm_half (lt_min (show (0 : ℝ) < 1 / 4 by norm_num) hmin_c)
  -- (T5) `a ≥ max a₀u a₀v` via `log β ≤ a`
  set βstar := max (max (max βref βre) (max βreg βenv))
    (max (max (max βt1 βt2) (max βt3 βt4)) (Real.exp (max a₀u a₀v + 10)))
  have hβstar_gt1 : 1 < βstar :=
    lt_of_lt_of_le (by linarith [hβref]) (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _))
  refine ⟨N, βstar, hβstar_gt1, fun F₀ T₀ F T τmax y s₀ s₁ hctx hF₀ hT₀ hβs₀ hH1 hval htr hinit => ?_⟩
  -- Since `y.β` is monotone on `[s₀, s₁]` (from `e ≥ 0` in `ChartGaugeH1'`), `βstar ≤ y.β s` for ALL `s ∈ [s₀, s₁]`!
  have hβ_all : ∀ s ∈ Icc s₀ s₁, βstar ≤ y.β s := fun s hs =>
    hβs₀.trans (ChartPathCtx.β_ge_initial hctx.toChartPathCtx (fun t ht => (hH1 t ht).2.2.1) hs)
  have hβ_split : ∀ s ∈ Icc s₀ s₁,
      βref ≤ y.β s ∧ βre ≤ y.β s ∧ βreg ≤ y.β s ∧ βenv ≤ y.β s ∧
      βt1 ≤ y.β s ∧ βt2 ≤ y.β s ∧ βt3 ≤ y.β s ∧ βt4 ≤ y.β s ∧
      Real.exp (max a₀u a₀v + 10) ≤ y.β s := by
    intro s hs
    have hb := hβ_all s hs
    have hL := le_max_left (max (max βref βre) (max βreg βenv))
      (max (max (max βt1 βt2) (max βt3 βt4)) (Real.exp (max a₀u a₀v + 10)))
    have hR := le_max_right (max (max βref βre) (max βreg βenv))
      (max (max (max βt1 βt2) (max βt3 βt4)) (Real.exp (max a₀u a₀v + 10)))
    exact ⟨le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL) hb,
      le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL) hb,
      le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL) hb,
      le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL) hb,
      le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hR) hb,
      le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hR) hb,
      le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hR) hb,
      le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hR) hb,
      le_trans (le_trans (le_max_right _ _) hR) hb⟩
  -- Unpack regularity and envelope C¹ properties
  obtain ⟨haEff_c, heps_c, huv_even, hu_c, hv_c, hdu_c, hdv_c, hd2u_c, hd2v_c, hdtu_c, hdtv_c,
    huv_dx, huv_d2x, huv_dt, huv_pde⟩ :=
    hReg F₀ T₀ F T τmax y s₀ s₁ hctx hF₀ hT₀ (fun s hs => (hβ_split s hs).2.2.1)
  obtain ⟨ha_C1, hμ_C1, hP_C1, hpow_C1, hEnv_d⟩ :=
    hEnv y s₀ s₁ hctx.toChartPathCtx (fun s hs => (hβ_split s hs).2.2.2.1)
  have huniq := ChartPathCtx.uniqueDiffOn hctx.toChartPathCtx
  -- Define time-dependent functions `af, Pf, μf, Δf, ζf` and envelopes `Hu, Fu, Hv, Fv`
  let af : ℝ → ℝ := fun t => refA ν (y.β t)
  let Pf : ℝ → ℝ := fun t => refP ν (y.β t)
  let μf : ℝ → ℝ := fun t => refMu ν (y.β t)
  let Δf : ℝ → ℝ := fun t => deltaScale M₀ ρ (af t) (y.β t)
  let ζf : ℝ → ℝ := fun t => cutPoint (-Kc) (Pf t)
  let Hu : ℝ → ℝ := fun t => Ntr.eval (af t) * Pf t * Δf t
  let Fu : ℝ → ℝ := fun t => CuPoly.eval (af t) * μf t * Pf t * Δf t
  let Fv : ℝ → ℝ := fun t => CvPoly.eval (af t) * Δf t
  -- C¹ regularity of `Δf`, `ζf`, `Hu`, `Fu`, `Fv`
  have hΔ_C1 : ContDiffOn ℝ 1 Δf (Icc s₀ s₁) :=
    ((M₀.contDiff_eval.of_le (by simp)).comp_contDiffOn ha_C1).mul hpow_C1
  have hζ_C1 : ContDiffOn ℝ 1 ζf (Icc s₀ s₁) := by
    unfold ζf cutPoint
    have hP_ne : ∀ t ∈ Icc s₀ s₁, Pf t ≠ 0 := fun t ht => by
      have hR := hRef ν hν (y.β t) (hβ_split t ht).1
      linarith [hR.2.2.2.1, (hβ_split t ht).1, hβref]
    exact contDiffOn_const.add (((contDiffOn_const.mul (hP_C1.log hP_ne)).sub contDiffOn_const).div hP_C1 hP_ne)
  have hHu_C1 : ContDiffOn ℝ 1 Hu (Icc s₀ s₁) :=
    (((Ntr.contDiff_eval.of_le (by simp)).comp_contDiffOn ha_C1).mul hP_C1).mul hΔ_C1
  have hFu_C1 : ContDiffOn ℝ 1 Fu (Icc s₀ s₁) :=
    ((((CuPoly.contDiff_eval.of_le (by simp)).comp_contDiffOn ha_C1).mul hμ_C1).mul hP_C1).mul hΔ_C1
  have hFv_C1 : ContDiffOn ℝ 1 Fv (Icc s₀ s₁) :=
    ((CvPoly.contDiff_eval.of_le (by simp)).comp_contDiffOn ha_C1).mul hΔ_C1
  -- Reusable log-derivative helper for a `PosPoly` composed with `af`
  have hpoly_dw : ∀ (Q : PosPoly), ∀ t ∈ Icc s₀ s₁,
      |derivWithin (fun r => Q.eval (af r)) (Icc s₀ s₁) t| ≤
        (3 * (Q.deg : ℝ)) * (y.state t).speedE ν ρ * Q.eval (af t) := by
    intro Q t ht
    have hR := hRef ν hν (y.β t) (hβ_split t ht).1
    have ha1 : 1 ≤ af t := by linarith [hR.1]
    have hd_a : HasDerivWithinAt af (derivWithin af (Icc s₀ s₁) t) (Icc s₀ s₁) t :=
      (ha_C1.differentiableOn one_ne_zero t ht).hasDerivWithinAt
    have hdQ := (Q.hasDerivAt_eval (af t)).comp_hasDerivWithinAt t hd_a
    rw [show (fun r => Q.eval (af r)) = Q.eval ∘ af from rfl, hdQ.derivWithin (huniq t ht),
      abs_mul, abs_of_nonneg (Q.derivEval_nonneg (by linarith [ha1]))]
    have he0 : 0 ≤ (y.state t).speedE ν ρ := (hH1 t ht).2.2.1
    have hda_le : |derivWithin af (Icc s₀ s₁) t| ≤ 3 * (y.state t).speedE ν ρ := by
      have := (hEnv_d t ht).1; rwa [abs_of_nonneg he0] at this
    calc Q.derivEval (af t) * |derivWithin af (Icc s₀ s₁) t|
        ≤ ((Q.deg : ℝ) * Q.eval (af t)) * (3 * (y.state t).speedE ν ρ) :=
          mul_le_mul (posPoly_derivEval_le Q ha1) hda_le (abs_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _) (Q.eval_nonneg (by linarith [ha1])))
      _ = 3 * (Q.deg : ℝ) * (y.state t).speedE ν ρ * Q.eval (af t) := by ring
  -- Pointwise coefficient, derivative, and forcing checks for EVERY `t ∈ Icc s₀ s₁`
  have hcoeff_all : ∀ t ∈ Icc s₀ s₁,
      let a := af t
      let P := Pf t
      let μ := μf t
      let Δ := Δf t
      let e := (y.state t).speedE ν ρ
      max a₀u a₀v ≤ a ∧ 5 / 8 ≤ ζf t ∧ ζf t ≤ 3 / 2 ∧
      0 < Hu t ∧ 0 < Fu t ∧ 0 < Fv t ∧
      |y.aEffWithin ν s₀ s₁ t - a| + |(y.state t).eps ν ρ| +
        |derivWithin af (Icc s₀ s₁) t| + |derivWithin ζf (Icc s₀ s₁) t| ≤ Real.exp (-(γ * a)) ∧
      |derivWithin ζf (Icc s₀ s₁) t| ≤ 1 / 2 ∧
      |derivWithin Hu (Icc s₀ s₁) t / Hu t| + |derivWithin Fu (Icc s₀ s₁) t / Fu t| ≤ Real.exp (-(γ * a)) ∧
      |derivWithin Hu (Icc s₀ s₁) t / Hu t| + |derivWithin Fv (Icc s₀ s₁) t / Fv t| ≤ Real.exp (-(γ * a)) ∧
      |derivWithin (fun r => Nu.eval (af r) * Ngi.eval (af r) * μf r * Pf r * Δf r) (Icc s₀ s₁) t /
        (Nu.eval a * Ngi.eval a * μ * P * Δ)| ≤ cu * a ∧
      |derivWithin (fun r => Nv.eval (af r) * Ngi.eval (af r) * Δf r) (Icc s₀ s₁) t /
        (Nv.eval a * Ngi.eval a * Δ)| ≤ cv * a ∧
      (∀ x ∈ Icc 0 (ζf t),
        gwNu a ν x * |(y.state t).speedE ν ρ * (profF ν (y.β t) x - refSdotU ν (y.β t) x) +
            (2 * μ * (y.state t).b) * profF ν (y.β t) x +
            y.cVelWithin ν s₀ s₁ t * refFaU ν (y.β t) x - rawReactRem ν ρ F T (y.state t) x| ≤ Fu t ∧
        gw a x * |y.cVelWithin ν s₀ s₁ t * refFaV ν (y.β t) x +
            (y.state t).eps ν ρ * (y.state t).yh ν x -
            (y.state t).speedE ν ρ * refSdotV ν (y.β t) x +
            ν⁻¹ * rawReactRem ν ρ F T (y.state t) x| ≤ Fv t) := by
    intro t ht
    dsimp only
    have hsp := hβ_split t ht
    have hR := hRef ν hν (y.β t) hsp.1
    have hg := hH1 t ht
    set βt := y.β t
    set a := af t
    set P := Pf t
    set μ := μf t
    set Δ := Δf t
    set e := (y.state t).speedE ν ρ
    have hcVel_eq : y.cVelWithin ν s₀ s₁ t = y.cVelOn ν (Icc s₀ s₁) t := rfl
    have hbhc : |(y.state t).b| + |y.h t| + |y.cVelWithin ν s₀ s₁ t| ≤ Ng.eval a * Δ := by
      rw [hcVel_eq]; exact hg.2.2.2.2
    have ha0 : 0 < a := by linarith [hR.1]
    have hβ0 : 0 < βt := by linarith [hsp.1, hβref]
    have hβ1 : 1 < βt := by linarith [hsp.1, hβref]
    have hP0 : 0 < P := lt_of_lt_of_le hβ0 hR.2.2.2.1
    have hP1 : 1 < P := lt_of_lt_of_le hβ1 hR.2.2.2.1
    have hμ0 : 0 < μ := lt_of_lt_of_le (by positivity) hR.2.2.2.2.2.2.2.2.2.1
    have hΔ0 : 0 < Δ := mul_pos (M₀.eval_pos ha0.le) (Real.rpow_pos_of_pos hβ0 _)
    have he0 : 0 ≤ e := hg.2.2.1
    have he_bd : e ≤ Ng.eval a * βt ^ (-pExp ρ) := hg.2.2.2.1
    obtain ⟨hslow, he_le_Δ, hμP_le_Δ, hh1, heps_bd⟩ :=
      cold_slow_coeff_t (M₀ := M₀) (Ng := Ng) (Ntr := Ntr) (CuPoly := CuPoly) (CvPoly := CvPoly)
        (Nu := Nu) (Nv := Nv) (Ngi := Ngi) (Qμ := Qμ) (Qslow := Qslow)
        hνpos hp1 hpL hKc30 hCref1 rfl hcu hcv rfl hQμ_eval hQslow_eval huniq ht
        ha_C1 hμ_C1 hP_C1 hpow_C1 (hEnv_d t ht) (fun Q => hpoly_dw Q t ht)
        hβ1 hsp.2.2.2.2.2.2.2.2 hR.1 hR.2.1 hR.2.2.1 hR.2.2.2.1 hR.2.2.2.2.2.2.1
        hR.2.2.2.2.2.2.2.1 hR.2.2.2.2.2.2.2.2.1 hμ0 hR.2.2.2.2.2.2.2.2.2.2.1
        he0 he_bd hbhc (ht1 ν hν βt hsp.2.2.2.2.1) (ht2 ν hν βt hsp.2.2.2.2.2.1)
        (ht4 ν hν βt hsp.2.2.2.2.2.2.2.1)
    refine ⟨hslow.1, hslow.2.1, hslow.2.2.1, hslow.2.2.2.1, hslow.2.2.2.2.1, hslow.2.2.2.2.2.1,
      hslow.2.2.2.2.2.2.1, hslow.2.2.2.2.2.2.2.1, hslow.2.2.2.2.2.2.2.2.1,
      hslow.2.2.2.2.2.2.2.2.2.1, hslow.2.2.2.2.2.2.2.2.2.2.1, hslow.2.2.2.2.2.2.2.2.2.2.2,
      fun x hx => ?_⟩
    -- Forcing bounds at `(t, x)` with `x ∈ Icc 0 (ζf t)`!
    have hRx := hR.2.2.2.2.2.2.2.2.2.2.2.2.2.2 x hx
    have hval_tx := hval t ht x hx
    have hRe_tx : |rawReactRem ν ρ F T (y.state t) x| ≤ P ^ (-J) :=
      hRe_bd F T (y.state t) hsp.2.1 hg.1 hg.2.1 hh1 x hx hval_tx.1 hval_tx.2.1 hval_tx.2.2
    have hPJ_le : P ^ (-J) ≤ μ * P * Δ ∧ ν⁻¹ * P ^ (-J) ≤ Δ := by
      have hq3 := ht3 ν hν βt hsp.2.2.2.2.2.2.1
      rw [PosPoly.eval_const] at hq3
      have hPJ_u : P ^ (-J) ≤ (1 / 2) * ((1 / Cref) * P ^ (-(1 / ν)) * P * (M₀.coeff 0 * βt ^ (1 - pExp ρ))) := by
        have hP_exp : P ^ (-J) ≤ P ^ (-(1 / ν)) * P * βt ^ (1 - pExp ρ) * βt ^ (-2 : ℝ) := by
          have hP_le1 : P ^ (-J) = P ^ (-(1 / ν)) * P * P ^ (1 - pExp ρ) * P ^ (-2 : ℝ) := by
            rw [← Real.rpow_add_one hP0.ne', ← Real.rpow_add hP0, ← Real.rpow_add hP0]
            congr 1; dsimp only [J]; ring
          rw [hP_le1]
          have hP_β1 : P ^ (1 - pExp ρ) ≤ βt ^ (1 - pExp ρ) :=
            Real.rpow_le_rpow_of_nonpos hβ0 hR.2.2.2.1 (by linarith)
          have hP_β2 : P ^ (-2 : ℝ) ≤ βt ^ (-2 : ℝ) :=
            Real.rpow_le_rpow_of_nonpos hβ0 hR.2.2.2.1 (by norm_num)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hP_β1 (by positivity)) hP_β2 (Real.rpow_pos_of_pos hP0 _).le (by positivity)
        have hβ2_le : βt ^ (-2 : ℝ) ≤ M₀.coeff 0 / (2 * Cref) := by
          rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Cref)]; linarith
        have h2 := hP_exp.trans (mul_le_mul_of_nonneg_left hβ2_le (by positivity))
        have hrew : P ^ (-(1 / ν)) * P * βt ^ (1 - pExp ρ) * (M₀.coeff 0 / (2 * Cref)) =
            (1 / 2) * ((1 / Cref) * P ^ (-(1 / ν)) * P * (M₀.coeff 0 * βt ^ (1 - pExp ρ))) := by ring
        rwa [hrew] at h2
      have hμ_ge := hR.2.2.2.2.2.2.2.2.2.1
      have hM_ge := M₀.eval_ge_const ha0.le
      have h1 : P ^ (-J) ≤ μ * P * Δ := by
        have hnn : 0 ≤ (1 / Cref) * P ^ (-(1 / ν)) * P * (M₀.coeff 0 * βt ^ (1 - pExp ρ)) := by positivity
        have hle1 : P ^ (-J) ≤ (1 / Cref) * P ^ (-(1 / ν)) * P * (M₀.coeff 0 * βt ^ (1 - pExp ρ)) := by linarith
        refine hle1.trans ?_
        exact mul_le_mul (mul_le_mul_of_nonneg_right hμ_ge hP0.le)
          (mul_le_mul_of_nonneg_right hM_ge (Real.rpow_pos_of_pos hβ0 _).le) (by positivity) (by positivity)
      have h2 : ν⁻¹ * P ^ (-J) ≤ Δ := by
        have hνinv : ν⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ hνpos]; linarith [hν1]
        have hCref_inv : 1 / Cref ≤ 1 := by rw [div_le_one (by linarith [hCref1])]; exact hCref1
        have hP_le1 : P ^ (-(1 / ν)) * P ≤ 1 := by
          rw [← Real.rpow_add_one hP0.ne']
          exact Real.rpow_le_one_of_one_le_of_nonpos hP1.le (by rw [one_div]; linarith [hp1, hpL])
        have hM_le_Δ : M₀.coeff 0 * βt ^ (1 - pExp ρ) ≤ Δ :=
          mul_le_mul_of_nonneg_right hM_ge (Real.rpow_pos_of_pos hβ0 _).le
        have hhalf : P ^ (-J) ≤ (1 / 2) * Δ := by
          refine hPJ_u.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
          calc (1 / Cref) * P ^ (-(1 / ν)) * P * (M₀.coeff 0 * βt ^ (1 - pExp ρ))
              = ((1 / Cref) * (P ^ (-(1 / ν)) * P)) * (M₀.coeff 0 * βt ^ (1 - pExp ρ)) := by ring
            _ ≤ (1 * 1) * Δ := mul_le_mul (mul_le_mul hCref_inv hP_le1 (by positivity) zero_le_one) hM_le_Δ (by positivity) (by norm_num)
            _ = Δ := by ring
        exact (mul_le_mul hνinv hhalf (Real.rpow_pos_of_pos hP0 _).le (by norm_num)).trans (by linarith)
      exact ⟨h1, h2⟩
    have hyh_leP : |(y.state t).yh ν x| ≤ 2 * P := by
      unfold ChartState.yh ChartState.Wh
      dsimp only [ChartTraj.state]
      have hrew : profW ν βt x - (calW βt + 2 * y.h t) = (profW ν βt x - calW βt) - 2 * y.h t := by ring
      rw [hrew]
      have h1' : |(profW ν βt x - calW βt) - 2 * y.h t| ≤ refDepth ν βt x + 15 + 2 :=
        (abs_sub (profW ν βt x - calW βt) (2 * y.h t)).trans (by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          linarith [hRx.2.2.2.2.2.2.2.2.2, hh1])
      have h17 : (27 : ℝ) ≤ P := by linarith [hsp.1, hβref, hR.2.2.2.1]
      linarith [hRx.2.2.2.2.2.2.2.2.1]
    exact cold_forcing_pt (M₀ := M₀) (Ng := Ng) (CuPoly := CuPoly) (CvPoly := CvPoly)
      hνpos hCref1 hM₀0 hCu_eval hCv_eval ha0 hβ0 hP0 hR.2.2.2.2.1 hμ0 hΔ0 he0 he_bd he_le_Δ
      hμP_le_Δ hbhc heps_bd hPJ_le hx (hx.2.trans hR.2.2.2.2.2.2.2.2.1.le) hRe_tx hRx.1
      (hRx.2.1.trans (by linarith [hR.2.2.2.1])) hRx.2.2.1 hRx.2.2.2.1 hRx.2.2.2.2.1
      hRx.2.2.2.2.2.1 hyh_leP
  -- Apply `hGrad_u` and `hGrad_v` to `rawZu` and `rawZv`!
  let u : ℝ → ℝ → ℝ := fun t z => (y.state t).rawZu ν ρ F z
  let v : ℝ → ℝ → ℝ := fun t z => (y.state t).rawZv ν ρ T z
  let Gu : ℝ → ℝ → ℝ := fun t z =>
    (y.state t).speedE ν ρ * (profF ν (y.β t) z - refSdotU ν (y.β t) z) +
    (2 * refMu ν (y.β t) * (y.state t).b) * profF ν (y.β t) z +
    y.cVelWithin ν s₀ s₁ t * refFaU ν (y.β t) z - rawReactRem ν ρ F T (y.state t) z
  let Gv : ℝ → ℝ → ℝ := fun t z =>
    y.cVelWithin ν s₀ s₁ t * refFaV ν (y.β t) z + (y.state t).eps ν ρ * (y.state t).yh ν z -
    (y.state t).speedE ν ρ * refSdotV ν (y.β t) z + ν⁻¹ * rawReactRem ν ρ F T (y.state t) z
  have hgu_res := hGrad_u s₀ s₁ af ζf (y.aEffWithin ν s₀ s₁) (fun t => (y.state t).eps ν ρ) Hu Fu u Gu
    hctx.s₀_lt_s₁ ha_C1 hζ_C1 hHu_C1 hFu_C1 haEff_c heps_c
    (fun t ht => by
      have hc := hcoeff_all t ht
      refine ⟨(le_max_left a₀u a₀v).trans hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, ?_, hc.2.2.2.2.2.2.2.1, ?_⟩
      · rw [Real.rpow_zero, one_mul]; exact hc.2.2.2.2.2.2.1
      · rw [Real.rpow_zero, one_mul]; exact hc.2.2.2.2.2.2.2.2.1)
    (fun t ht x => (huv_even t ht x).1) hu_c hdu_c hd2u_c hdtu_c
    (fun t ht x hx => (huv_dx t ht x hx).1) (fun t ht x hx => (huv_d2x t ht x hx).1)
    (fun t ht x hx => (huv_dt t ht x hx).1) (fun t ht x hx => (huv_pde t ht x hx).1)
    (fun t ht => by
      have htr_t := htr t ht
      change |deriv (u t) (ζf t)| + |deriv (v t) (ζf t)| ≤ Hu t at htr_t
      change |deriv (u t) (ζf t)| ≤ Hu t
      linarith [abs_nonneg (deriv (v t) (ζf t))])
    (fun t ht x hx => by
      have h1 := ((hcoeff_all t ht).2.2.2.2.2.2.2.2.2.2.2.2 x hx).1
      rw [← gwNu_eq_exp]; exact h1)
  have hgv_res := hGrad_v s₀ s₁ af ζf (y.aEffWithin ν s₀ s₁) (fun t => (y.state t).eps ν ρ) Hu Fv v Gv
    hctx.s₀_lt_s₁ ha_C1 hζ_C1 hHu_C1 hFv_C1 haEff_c heps_c
    (fun t ht => by
      have hc := hcoeff_all t ht
      refine ⟨(le_max_right a₀u a₀v).trans hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.2.1, ?_, hc.2.2.2.2.2.2.2.1, ?_⟩
      · rw [Real.rpow_zero, one_mul]; exact hc.2.2.2.2.2.2.1
      · rw [Real.rpow_zero, one_mul]; exact hc.2.2.2.2.2.2.2.2.2.1)
    (fun t ht x => (huv_even t ht x).2) hv_c hdv_c hd2v_c hdtv_c
    (fun t ht x hx => (huv_dx t ht x hx).2) (fun t ht x hx => (huv_d2x t ht x hx).2)
    (fun t ht x hx => (huv_dt t ht x hx).2) (fun t ht x hx => by rw [one_mul]; exact (huv_pde t ht x hx).2)
    (fun t ht => by
      have htr_t := htr t ht
      change |deriv (u t) (ζf t)| + |deriv (v t) (ζf t)| ≤ Hu t at htr_t
      change |deriv (v t) (ζf t)| ≤ Hu t
      linarith [abs_nonneg (deriv (u t) (ζf t))])
    (fun t ht x hx => by
      have h1 := ((hcoeff_all t ht).2.2.2.2.2.2.2.2.2.2.2.2 x hx).2
      have hrew : Real.exp (-(af t * x ^ 2 / (2 * 1))) = gw (af t) x := by unfold gw; congr 1; ring
      rw [hrew]; exact h1)
  -- Initial-term absorption via `exp_decay_absorb_env`
  have habs_u := exp_decay_absorb_env (c := cu) (a := af)
    (Φ := fun r => Nu.eval (af r) * Ngi.eval (af r) * μf r * Pf r * Δf r) hctx.s₀_lt_s₁ ha_C1.continuousOn
    ((((((Nu.contDiff_eval.of_le (by simp)).comp_contDiffOn ha_C1).mul
      ((Ngi.contDiff_eval.of_le (by simp)).comp_contDiffOn ha_C1)).mul hμ_C1).mul hP_C1).mul hΔ_C1)
    (fun t ht => by
      have hR := hRef ν hν (y.β t) (hβ_split t ht).1
      have ha0 : 0 < af t := by linarith [hR.1]
      have hβ0 : 0 < y.β t := by linarith [(hβ_split t ht).1, hβref]
      have hP0 : 0 < Pf t := lt_of_lt_of_le hβ0 hR.2.2.2.1
      have hμ0 : 0 < μf t := lt_of_lt_of_le (by positivity) hR.2.2.2.2.2.2.2.2.2.1
      have hΔ0 : 0 < Δf t := mul_pos (M₀.eval_pos ha0.le) (Real.rpow_pos_of_pos hβ0 _)
      exact mul_pos (mul_pos (mul_pos (mul_pos (Nu.eval_pos ha0.le) (Ngi.eval_pos ha0.le)) hμ0) hP0) hΔ0)
    (fun t ht => (hcoeff_all t ht).2.2.2.2.2.2.2.2.2.2.1)
  have habs_v := exp_decay_absorb_env (c := cv) (a := af)
    (Φ := fun r => Nv.eval (af r) * Ngi.eval (af r) * Δf r) hctx.s₀_lt_s₁ ha_C1.continuousOn
    ((((Nv.contDiff_eval.of_le (by simp)).comp_contDiffOn ha_C1).mul
      ((Ngi.contDiff_eval.of_le (by simp)).comp_contDiffOn ha_C1)).mul hΔ_C1)
    (fun t ht => by
      have hR := hRef ν hν (y.β t) (hβ_split t ht).1
      have ha0 : 0 < af t := by linarith [hR.1]
      have hβ0 : 0 < y.β t := by linarith [(hβ_split t ht).1, hβref]
      have hΔ0 : 0 < Δf t := mul_pos (M₀.eval_pos ha0.le) (Real.rpow_pos_of_pos hβ0 _)
      exact mul_pos (mul_pos (Nv.eval_pos ha0.le) (Ngi.eval_pos ha0.le)) hΔ0)
    (fun t ht => (hcoeff_all t ht).2.2.2.2.2.2.2.2.2.2.2.1)
  -- Bound initial `coldSupNorm` at `s₀`
  have hcs_u0 : coldSupNorm (af s₀) ν (ζf s₀) (dSpace u s₀) ≤ Ngi.eval (af s₀) * μf s₀ * Pf s₀ * Δf s₀ := by
    unfold coldSupNorm
    have hne : ((fun x => Real.exp (-(af s₀ * x ^ 2 / (2 * ν))) * |dSpace u s₀ x|) '' Icc 0 (ζf s₀)).Nonempty :=
      ⟨_, ⟨0, ⟨le_rfl, by linarith [(hcoeff_all s₀ ⟨le_rfl, hctx.s₀_lt_s₁.le⟩).2.1]⟩, rfl⟩⟩
    refine csSup_le hne ?_
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [← gwNu_eq_exp]
    exact (hinit x hx).1
  have hcs_v0 : coldSupNorm (af s₀) 1 (ζf s₀) (dSpace v s₀) ≤ Ngi.eval (af s₀) * Δf s₀ := by
    unfold coldSupNorm
    have hne : ((fun x => Real.exp (-(af s₀ * x ^ 2 / (2 * 1))) * |dSpace v s₀ x|) '' Icc 0 (ζf s₀)).Nonempty :=
      ⟨_, ⟨0, ⟨le_rfl, by linarith [(hcoeff_all s₀ ⟨le_rfl, hctx.s₀_lt_s₁.le⟩).2.1]⟩, rfl⟩⟩
    refine csSup_le hne ?_
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    have h1 := (hinit x hx).2
    have hrew : Real.exp (-(af s₀ * x ^ 2 / (2 * 1))) = gw (af s₀) x := by unfold gw; congr 1; ring
    rw [hrew]; exact h1
  -- Conclude for every `s ∈ Icc s₀ s₁` via `cold_pointwise_to_mass`!
  intro s hs
  dsimp only
  have hRs := hRef ν hν (y.β s) (hβ_split s hs).1
  have has0 : 0 < af s := by linarith [hRs.1]
  have has0_init : 0 ≤ af s₀ := by
    have := (hRef ν hν (y.β s₀) (hβ_split s₀ ⟨le_rfl, hctx.s₀_lt_s₁.le⟩).1).1
    show 0 ≤ refA ν (y.β s₀); linarith
  have hβs_pos : 0 < y.β s := by linarith [(hβ_split s hs).1, hβref]
  have hPs_pos : 0 < Pf s := lt_of_lt_of_le hβs_pos hRs.2.2.2.1
  have hμs_pos : 0 < μf s := lt_of_lt_of_le (by positivity) hRs.2.2.2.2.2.2.2.2.2.1
  have hΔs_pos : 0 < Δf s := mul_pos (M₀.eval_pos has0.le) (Real.rpow_pos_of_pos hβs_pos _)
  have hu_sup : ∀ x ∈ Icc 0 (ζf s), gwNu (af s) ν x * |deriv (u s) x| ≤ SuPoly.eval (af s) * μf s * Pf s * Δf s := by
    intro x hx
    have h1 := hgu_res s hs x hx
    have hgw_ζ := hRs.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h2 : Hu s * Real.exp (-(af s * (ζf s) ^ 2 / (2 * ν))) ≤
        Cref * (1 + af s) ^ 6 * Ntr.eval (af s) * μf s * Pf s * Δf s := by
      have ha6 : (af s) ^ 6 ≤ (1 + af s) ^ 6 := pow_le_pow_left₀ has0.le (by linarith) 6
      have hH_nn : 0 ≤ Hu s := (hcoeff_all s hs).2.2.2.1.le
      rw [← gwNu_eq_exp]
      calc Hu s * gwNu (af s) ν (ζf s)
          ≤ (Ntr.eval (af s) * Pf s * Δf s) * (Cref * (af s) ^ 6 * μf s) :=
            mul_le_mul_of_nonneg_left hgw_ζ hH_nn
        _ ≤ (Ntr.eval (af s) * Pf s * Δf s) * (Cref * (1 + af s) ^ 6 * μf s) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha6 (by linarith [hCref1])) hμs_pos.le) hH_nn
        _ = Cref * (1 + af s) ^ 6 * Ntr.eval (af s) * μf s * Pf s * Δf s := by ring
    have h3 : Nu.eval (af s₀) * Real.exp (-(cu * ∫ σ in s₀..s, af σ)) * coldSupNorm (af s₀) ν (ζf s₀) (dSpace u s₀) ≤
        Nu.eval (af s) * Ngi.eval (af s) * μf s * Pf s * Δf s := by
      have h3a := mul_le_mul_of_nonneg_left hcs_u0
        (mul_nonneg (Nu.eval_nonneg has0_init) (Real.exp_pos (-(cu * ∫ σ in s₀..s, af σ))).le)
      have h3b := habs_u s hs
      have hrew : Nu.eval (af s₀) * Real.exp (-(cu * ∫ σ in s₀..s, af σ)) * (Ngi.eval (af s₀) * μf s₀ * Pf s₀ * Δf s₀) =
          Real.exp (-(cu * ∫ σ in s₀..s, af σ)) * (Nu.eval (af s₀) * Ngi.eval (af s₀) * μf s₀ * Pf s₀ * Δf s₀) := by ring
      linarith
    have hNu_nn := Nu.eval_nonneg has0.le
    have h4 := mul_le_mul_of_nonneg_left (add_le_add_left h2 (Fu s)) hNu_nn
    rw [hSu_eval, gwNu_eq_exp]; dsimp only [Fu] at h4
    have hexpand : (Nu.eval (af s) * (CuPoly.eval (af s) + Cref * (1 + af s) ^ 6 * Ntr.eval (af s)) +
        Nu.eval (af s) * Ngi.eval (af s)) * μf s * Pf s * Δf s =
        Nu.eval (af s) * (CuPoly.eval (af s) * μf s * Pf s * Δf s +
          Cref * (1 + af s) ^ 6 * Ntr.eval (af s) * μf s * Pf s * Δf s) +
        Nu.eval (af s) * Ngi.eval (af s) * μf s * Pf s * Δf s := by ring
    dsimp only [dSpace] at h1
    linarith
  have hv_sup : ∀ x ∈ Icc 0 (ζf s), gw (af s) x * |deriv (v s) x| ≤ SvPoly.eval (af s) * Δf s := by
    intro x hx
    have h1 := hgv_res s hs x hx
    have hgw_ζ := hRs.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h2 : Hu s * Real.exp (-(af s * (ζf s) ^ 2 / (2 * 1))) ≤
        Cref * (1 + af s) * Ntr.eval (af s) * Δf s := by
      have hrew : Real.exp (-(af s * (ζf s) ^ 2 / (2 * 1))) = gw (af s) (ζf s) := by unfold gw; congr 1; ring
      rw [hrew]
      have hH_nn : 0 ≤ Hu s := (hcoeff_all s hs).2.2.2.1.le
      calc Hu s * gw (af s) (ζf s)
          ≤ (Ntr.eval (af s) * Pf s * Δf s) * (Cref * af s / Pf s) :=
            mul_le_mul_of_nonneg_left hgw_ζ hH_nn
        _ = Cref * af s * Ntr.eval (af s) * Δf s := by field_simp [hPs_pos.ne']
        _ ≤ Cref * (1 + af s) * Ntr.eval (af s) * Δf s := by
            have hnn : 0 ≤ Cref * Ntr.eval (af s) * Δf s :=
              mul_nonneg (mul_nonneg (by linarith [hCref1]) (Ntr.eval_nonneg has0.le)) hΔs_pos.le
            have : Cref * af s * Ntr.eval (af s) * Δf s + Cref * Ntr.eval (af s) * Δf s =
                Cref * (1 + af s) * Ntr.eval (af s) * Δf s := by ring
            linarith
    have h3 : Nv.eval (af s₀) * Real.exp (-(cv * ∫ σ in s₀..s, af σ)) * coldSupNorm (af s₀) 1 (ζf s₀) (dSpace v s₀) ≤
        Nv.eval (af s) * Ngi.eval (af s) * Δf s := by
      have h3a := mul_le_mul_of_nonneg_left hcs_v0
        (mul_nonneg (Nv.eval_nonneg has0_init) (Real.exp_pos (-(cv * ∫ σ in s₀..s, af σ))).le)
      have h3b := habs_v s hs
      have hrew : Nv.eval (af s₀) * Real.exp (-(cv * ∫ σ in s₀..s, af σ)) * (Ngi.eval (af s₀) * Δf s₀) =
          Real.exp (-(cv * ∫ σ in s₀..s, af σ)) * (Nv.eval (af s₀) * Ngi.eval (af s₀) * Δf s₀) := by ring
      linarith
    have hNv_nn := Nv.eval_nonneg has0.le
    have h4 := mul_le_mul_of_nonneg_left (add_le_add_left h2 (Fv s)) hNv_nn
    rw [hSv_eval]; dsimp only [Fv] at h4
    have hrew : gw (af s) x = Real.exp (-(af s * x ^ 2 / (2 * 1))) := by unfold gw; congr 1; ring
    have hexpand : (Nv.eval (af s) * (CvPoly.eval (af s) + Cref * (1 + af s) * Ntr.eval (af s)) +
        Nv.eval (af s) * Ngi.eval (af s)) * Δf s =
        Nv.eval (af s) * (CvPoly.eval (af s) * Δf s + Cref * (1 + af s) * Ntr.eval (af s) * Δf s) +
        Nv.eval (af s) * Ngi.eval (af s) * Δf s := by ring
    dsimp only [dSpace] at h1
    rw [hrew]; linarith
  -- Apply `cold_pointwise_to_mass`!
  have hdu_c_s : ContinuousOn (deriv (u s)) (Icc 0 (ζf s)) :=
    continuousOn_uncurry_comp (g := dSpace u) hdu_c (continuousOn_const.prodMk continuousOn_id)
      fun x hx => ⟨hs, ⟨by linarith [hx.1], by linarith [hx.2, hRs.2.2.2.2.2.2.2.2.1]⟩⟩
  have hdv_c_s : ContinuousOn (deriv (v s)) (Icc 0 (ζf s)) :=
    continuousOn_uncurry_comp (g := dSpace v) hdv_c (continuousOn_const.prodMk continuousOn_id)
      fun x hx => ⟨hs, ⟨by linarith [hx.1], by linarith [hx.2, hRs.2.2.2.2.2.2.2.2.1]⟩⟩
  have hmass := cold_pointwise_to_mass hν (by linarith [hRs.1]) (by linarith [hRs.2.2.2.1, (hβ_split s hs).1, hβref])
    hμs_pos hΔs_pos (by linarith [hRs.2.2.2.2.2.2.2.1]) hRs.2.2.2.2.2.2.2.2.1.le
    (SuPoly.eval_nonneg has0.le) (SvPoly.eval_nonneg has0.le) hCref1
    hRs.2.2.2.2.2.1 hRs.2.2.2.2.2.2.1 hRs.2.2.2.2.2.2.2.2.2.2.2.1
    hdu_c_s hdv_c_s hu_sup hv_sup
  -- Match constants against `N.eval (af s)`
  have hN_ge1 : SuPoly.eval (af s) ≤ N.eval (af s) := by
    rw [hN_eval]
    have h1 : 1 ≤ 2 * Cref * (1 + af s) ^ 7 := by
      have hpow : 1 ≤ (1 + af s) ^ 7 := one_le_pow₀ (by linarith [has0])
      exact one_le_mul_of_one_le_of_one_le (by linarith [hCref1]) hpow
    have h2 : 0 ≤ 4 * SvPoly.eval (af s) * (2 + af s) :=
      mul_nonneg (mul_nonneg (by norm_num) (SvPoly.eval_nonneg has0.le)) (by linarith [has0])
    have h3 : SuPoly.eval (af s) ≤ 2 * Cref * (1 + af s) ^ 7 * SuPoly.eval (af s) :=
      le_mul_of_one_le_left (SuPoly.eval_nonneg has0.le) h1
    linarith
  have hN_ge2 : SvPoly.eval (af s) * (2 + af s) ≤ N.eval (af s) := by
    rw [hN_eval]
    have h1 : 0 ≤ 2 * Cref * (1 + af s) ^ 7 * SuPoly.eval (af s) :=
      mul_nonneg (by positivity) (SuPoly.eval_nonneg has0.le)
    have h2 : 0 ≤ SvPoly.eval (af s) * (2 + af s) :=
      mul_nonneg (SvPoly.eval_nonneg has0.le) (by linarith [has0])
    linarith
  have hN_ge3 : 2 * Cref * (af s) ^ 7 * SuPoly.eval (af s) + 4 * SvPoly.eval (af s) * (2 + af s) ≤ N.eval (af s) := by
    rw [hN_eval]
    have ha7 : (af s) ^ 7 ≤ (1 + af s) ^ 7 := pow_le_pow_left₀ has0.le (by linarith) 7
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha7 (SuPoly.eval_nonneg has0.le)) (by positivity : 0 ≤ 2 * Cref)
    linarith
  have hN_ge4 : Cref * (af s) ^ 3 * SuPoly.eval (af s) ≤ N.eval (af s) := by
    rw [hN_eval]
    have ha3 : (af s) ^ 3 ≤ (1 + af s) ^ 7 := by
      have h1 : (af s) ^ 3 ≤ (1 + af s) ^ 3 := pow_le_pow_left₀ has0.le (by linarith) 3
      have h2 : (1 + af s) ^ 3 ≤ (1 + af s) ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
      exact h1.trans h2
    have h1 : 0 ≤ 4 * SvPoly.eval (af s) * (2 + af s) :=
      mul_nonneg (mul_nonneg (by norm_num) (SvPoly.eval_nonneg has0.le)) (by linarith [has0])
    have h2 : Cref * (af s) ^ 3 * SuPoly.eval (af s) ≤ 2 * Cref * (1 + af s) ^ 7 * SuPoly.eval (af s) := by
      have hA := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha3 (by linarith [hCref1] : 0 ≤ Cref)) (SuPoly.eval_nonneg has0.le)
      have hB : 0 ≤ Cref * (1 + af s) ^ 7 * SuPoly.eval (af s) :=
        mul_nonneg (by positivity) (SuPoly.eval_nonneg has0.le)
      linarith
    linarith
  refine ⟨fun x hx => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · exact (hmass.1 x hx).1.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN_ge1 hμs_pos.le) hPs_pos.le) hΔs_pos.le)
      (Real.exp_pos _).le)
  · exact (hmass.1 x hx).2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hN_ge2 hΔs_pos.le) (add_nonneg zero_le_one (div_nonneg (sq_nonneg x) (gw_pos _ _).le)))
  · exact hmass.2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN_ge3 (Real.sqrt_nonneg _)) hΔs_pos.le)
  · exact hmass.2.2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN_ge1 hμs_pos.le) hPs_pos.le) hΔs_pos.le)
  · exact hmass.2.2.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN_ge4 (Real.sqrt_nonneg _)) hPs_pos.le) hΔs_pos.le)

/-- **Proof of #5 `coldgradv5:physical` (`DynStmtR2.coldgradv5_physical_statement'`)**,
conditional on #1 (`coldtrajv5_depth_statement'`) and #3 (`coldgradv5_theorem_statement'`). -/
theorem coldgradv5_physical_of (ν : ℝ) (ρ : ℕ) (Kminus Kplus : ℝ)
    (hDepth : coldtrajv5_depth_statement' ν ρ Kminus Kplus)
    (hGrad : coldgradv5_theorem_statement') :
    coldgradv5_physical_statement' ν ρ Kminus Kplus := by
  intro hν1 hν2 hρ hpL hKm hKmp M₀ Ng Nbd Nin Ntr Ngi Cf hCf
  obtain ⟨Kc1, hKc1, hD_kc⟩ := hDepth hν1 hν2 hρ hpL hKm hKmp M₀ Ng Nbd Nin Cf 1 hCf one_pos
  set Kc₀ : ℝ := max Kc1 (max 30 (10 * (1 / ν + pExp ρ + 4)))
  refine ⟨Kc₀, lt_of_lt_of_le hKc1 (le_max_left _ _), fun Kc hKc => ?_⟩
  obtain ⟨Ndep, hD_δ⟩ := hD_kc Kc ((le_max_left _ _).trans hKc)
  obtain ⟨βd, hβd, hD_run⟩ := hD_δ 1 one_pos
  obtain ⟨N, βc, hβc, hC_run⟩ :=
    coldgradv5_physical_of_depth_bound ν ρ Kminus Kplus hGrad hν1 hν2 hρ hpL hKm hKmp
      M₀ Ng Ndep Ntr Ngi Cf Kc hCf ((le_max_right _ _).trans hKc)
  refine ⟨N, max βd βc, lt_of_lt_of_le hβd (le_max_left _ _),
    fun F₀ T₀ F T τmax y s₀ s₁ hctx hF₀ hT₀ hβs₀ hH1 hfuel hbd hinit => ?_⟩
  have hdepth_out := hD_run F₀ T₀ F T τmax y s₀ s₁ hctx ((le_max_left _ _).trans hβs₀) hH1 hfuel
    (fun s hs => (hbd s hs).1) (fun x hx => (hinit x hx).1)
  exact hC_run F₀ T₀ F T τmax y s₀ s₁ hctx hF₀ hT₀ ((le_max_right _ _).trans hβs₀) hH1
    (fun s hs x hx => ⟨(hfuel s hs x hx).1, (hfuel s hs x hx).2, (hdepth_out s hs x hx).1⟩)
    (fun s hs => (hbd s hs).2) (fun x hx => ⟨(hinit x hx).2.1, (hinit x hx).2.2⟩)

end ThermoBlowup.Dyn.V
