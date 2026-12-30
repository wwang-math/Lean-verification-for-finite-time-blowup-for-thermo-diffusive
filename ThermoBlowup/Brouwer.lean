/-
# Brouwer's no-retraction theorem

This file proves `NoRetraction n` for every `n`: there is no continuous retraction of the cube
`[-1,1]^n` onto its boundary. This removes the topological hypothesis from
`theoremA_of_framework`: Theorem A now follows from `PaperResults` alone
(`theoremA_of_paperResults`).

The proof is analytic and has three steps.

1. **Smooth case** (`no_smooth_retraction`). Let `r` be a `C¹` map from the closed Euclidean
   unit ball `B` to the unit sphere `S` that fixes `S`. For small `t`, the map
   `f_t = id + t (r - id)` sends `B` bijectively onto `B`, so the change of variables formula
   gives `∫_B det Df_t = vol B`. Since `t ↦ det Df_t(x)` is a polynomial of degree `≤ n`, Lagrange
   interpolation gives the same identity at `t = 1`, where `f_1 = r`. But `det Dr = 0` in the
   open ball by the inverse function theorem, since `r` takes values in `S`. Hence `vol B = 0`,
   a contradiction.
2. **Smoothing** (`exists_smooth_sphere_map`). A continuous retraction `B → S` is turned into a
   smooth map `E → S` that fixes `S`, by mollification and a cutoff.
3. **Cube to ball.** A retraction of the cube onto its boundary is conjugated into a retraction
   of the Euclidean ball onto the sphere.
-/
import ThermoBlowup.MainTheorem
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Contracting

open Set Metric Filter Topology MeasureTheory Polynomial
open scoped ContDiff

namespace ThermoBlowup

/-! ### `det (1 + z A)` is a polynomial of degree at most `n` -/

/-- `det(1 + zA)` is a polynomial of degree at most `n = dim E` in `z`, so it equals its Lagrange
interpolant on any `n + 1` distinct nodes. -/
lemma det_id_add_smul_eq_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} (b : Module.Basis (Fin n) ℝ E) (A : E →L[ℝ] E)
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (v : ι → ℝ) (hvs : Set.InjOn v s)
    (hcard : n < s.card) (z : ℝ) :
    (ContinuousLinearMap.id ℝ E + z • A).det =
      ∑ i ∈ s, (ContinuousLinearMap.id ℝ E + v i • A).det * (Lagrange.basis s v i).eval z := by
  set M := LinearMap.toMatrix b b (A : E →ₗ[ℝ] E) with hM
  set P : ℝ[X] := Matrix.det ((X : ℝ[X]) • M.map C + (1 : Matrix (Fin n) (Fin n) ℝ).map C)
    with hP
  have heval : ∀ y : ℝ, P.eval y = (ContinuousLinearMap.id ℝ E + y • A).det := by
    intro y
    have h1 : P.eval y = Matrix.det (y • M + 1) := by
      rw [hP, ← Polynomial.coe_evalRingHom, RingHom.map_det]
      congr 1
      ext i j
      by_cases hij : i = j <;> simp [hij] <;> ring
    rw [h1, ContinuousLinearMap.det, ← LinearMap.det_toMatrix b]
    congr 1
    simp [hM, add_comm]
  have hdeg : P.degree < s.card := by
    have h := Polynomial.natDegree_det_X_add_C_le M (1 : Matrix (Fin n) (Fin n) ℝ)
    rw [Fintype.card_fin] at h
    calc P.degree ≤ n := Polynomial.degree_le_of_natDegree_le h
      _ < s.card := by exact_mod_cast hcard
  have hint := congrArg (Polynomial.eval z) (Lagrange.eq_interpolate hvs hdeg)
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at hint
  rw [← heval z, hint]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_mul, eval_C, heval]

/-! ### Elementary facts -/

section Elementary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Radial projection onto the closed unit ball does not increase distances to points of the
ball. -/
lemma norm_sub_radial_le {x y : E} (hx : ‖x‖ ≤ 1) (hy : 1 < ‖y‖) :
    ‖x - ‖y‖⁻¹ • y‖ ≤ ‖x - y‖ := by
  have hy0 : 0 < ‖y‖ := lt_trans one_pos hy
  have h1 : ‖x - ‖y‖⁻¹ • y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_right, norm_smul, norm_inv,
      norm_norm, inv_mul_cancel₀ hy0.ne']
    have hxy : inner ℝ x y ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
    have hs : ‖y‖⁻¹ * inner ℝ x y ≤ 1 := by
      rw [inv_mul_le_iff₀ hy0]; nlinarith
    have ht : inner ℝ x y = ‖y‖ * (‖y‖⁻¹ * inner ℝ x y) := by field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hy.le) (sub_nonneg.mpr hs)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h1

/-- Extension by zero of a map that vanishes on the unit sphere and is `L`-Lipschitz on the
closed unit ball is `L`-Lipschitz everywhere. -/
lemma norm_indicator_sub_le {h : E → E} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x ∈ closedBall (0 : E) 1, ∀ y ∈ closedBall (0 : E) 1, ‖h x - h y‖ ≤ L * ‖x - y‖)
    (hzero : ∀ x ∈ sphere (0 : E) 1, h x = 0) (x y : E) :
    ‖(closedBall (0 : E) 1).indicator h x - (closedBall (0 : E) 1).indicator h y‖ ≤
      L * ‖x - y‖ := by
  -- one point inside, one outside
  have mixed : ∀ x y : E, ‖x‖ ≤ 1 → 1 < ‖y‖ → ‖h x‖ ≤ L * ‖x - y‖ := by
    intro x y hx hy
    have hy0 : y ≠ 0 := by rintro rfl; rw [norm_zero] at hy; linarith
    have hu : ‖‖y‖⁻¹ • y‖ = 1 := norm_smul_inv_norm hy0
    have h1 := hlip x (mem_closedBall_zero_iff.mpr hx) _ (mem_closedBall_zero_iff.mpr hu.le)
    rw [hzero _ (mem_sphere_zero_iff_norm.mpr hu), sub_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (norm_sub_radial_le hx hy) hL)
  by_cases hx : ‖x‖ ≤ 1 <;> by_cases hy : ‖y‖ ≤ 1
  · rw [indicator_of_mem (mem_closedBall_zero_iff.mpr hx),
      indicator_of_mem (mem_closedBall_zero_iff.mpr hy)]
    exact hlip x (mem_closedBall_zero_iff.mpr hx) y (mem_closedBall_zero_iff.mpr hy)
  · rw [indicator_of_mem (mem_closedBall_zero_iff.mpr hx),
      indicator_of_notMem (by simpa using hy), sub_zero]
    exact mixed x y hx (not_le.mp hy)
  · rw [indicator_of_notMem (by simpa using hx),
      indicator_of_mem (mem_closedBall_zero_iff.mpr hy), zero_sub, norm_neg, norm_sub_rev]
    exact mixed y x hy (not_le.mp hx)
  · rw [indicator_of_notMem (by simpa using hx), indicator_of_notMem (by simpa using hy),
      sub_zero, norm_zero]
    positivity

end Elementary

/-- `det (1 + t A) > 0` when `t ≥ 0` and `t ‖A‖ < 1`. -/
lemma det_id_add_smul_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {A : E →L[ℝ] E} {t L : ℝ} (ht : 0 ≤ t) (hA : ‖A‖ ≤ L)
    (htL : t * L < 1) : 0 < (ContinuousLinearMap.id ℝ E + t • A).det := by
  set g : ℝ → ℝ := fun s => (ContinuousLinearMap.id ℝ E + s • A).det with hg
  have hgc : Continuous g :=
    ContinuousLinearMap.continuous_det.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hg0 : g 0 = 1 := by simp [hg, ContinuousLinearMap.det]
  have hne : ∀ s ∈ Icc 0 t, g s ≠ 0 := by
    intro s hs hgs
    have hker := LinearMap.bot_lt_ker_of_det_eq_zero (f := ((ContinuousLinearMap.id ℝ E + s • A :
      E →L[ℝ] E) : E →ₗ[ℝ] E)) hgs
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker.ne'
    have hw' : w + s • A w = 0 := by simpa using hw
    have h1 : ‖w‖ = s * ‖A w‖ := by
      have e : ‖w‖ = ‖-(s • A w)‖ := congrArg norm (eq_neg_of_add_eq_zero_left hw')
      rw [e, norm_neg, norm_smul, Real.norm_of_nonneg hs.1]
    have h2 : ‖A w‖ ≤ L * ‖w‖ := (A.le_opNorm w).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
    have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have h3 : s * L ≤ t * L := mul_le_mul_of_nonneg_right hs.2 (le_trans (norm_nonneg _) hA)
    nlinarith [mul_le_mul_of_nonneg_left h2 hs.1]
  by_contra hcon
  push Not at hcon
  have hivt := intermediate_value_Icc' ht hgc.continuousOn
  obtain ⟨s, hs, hgs⟩ := hivt ⟨hcon, by rw [hg0]; exact zero_le_one⟩
  exact hne s hs hgs

/-! ### Step 1: no smooth retraction of the Euclidean ball -/

/-- The unit sphere is not a neighborhood of any of its points. -/
lemma sphere_not_mem_nhds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E}
    (hp : ‖p‖ = 1) : sphere (0 : E) 1 ∉ 𝓝 p := by
  intro h
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp h
  have hmem : (1 + ε / 2) • p ∈ ball p ε := by
    rw [mem_ball, dist_eq_norm]
    have e : (1 + ε / 2) • p - p = (ε / 2) • p := by rw [add_smul, one_smul]; abel
    rw [e, norm_smul, hp, mul_one, Real.norm_of_nonneg (by positivity)]
    linarith
  have h2 := hball hmem
  rw [mem_sphere_zero_iff_norm, norm_smul, hp, mul_one,
    Real.norm_of_nonneg (by positivity)] at h2
  linarith

/-- A `C¹` map sending the open unit ball into the unit sphere has zero Jacobian there (inverse
function theorem). -/
lemma det_fderiv_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {r : E → E} (hr : ContDiff ℝ 1 r)
    (hS : ∀ x ∈ ball (0 : E) 1, ‖r x‖ = 1) {x : E} (hx : x ∈ ball (0 : E) 1) :
    (fderiv ℝ r x).det = 0 := by
  by_contra hne
  have hstrict : HasStrictFDerivAt r
      ((fderiv ℝ r x).toContinuousLinearEquivOfDetNeZero hne : E →L[ℝ] E) x := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact hr.contDiffAt.hasStrictFDerivAt
      ((hr.differentiable one_ne_zero) x).hasFDerivAt one_ne_zero
  have h1 : r '' ball (0 : E) 1 ∈ 𝓝 (r x) := by
    rw [← hstrict.map_nhds_eq_of_equiv]
    exact image_mem_map (isOpen_ball.mem_nhds hx)
  exact sphere_not_mem_nhds (hS x hx) (mem_of_superset h1 (by
    rintro _ ⟨y, hy, rfl⟩; exact mem_sphere_zero_iff_norm.mpr (hS y hy)))

section SmoothNoRetraction

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- **No smooth retraction.** There is no `C¹` map from `ℝⁿ` (`n ≥ 1`) that sends the closed
unit ball into the unit sphere and fixes the sphere. -/
theorem no_smooth_retraction (hn : 0 < n) {r : 𝔼 → 𝔼} (hr : ContDiff ℝ 1 r)
    (hS : ∀ x ∈ closedBall (0 : 𝔼) 1, ‖r x‖ = 1) (hid : ∀ x ∈ sphere (0 : 𝔼) 1, r x = x) :
    False := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set I := ContinuousLinearMap.id ℝ 𝔼 with hI
  set A : 𝔼 → 𝔼 →L[ℝ] 𝔼 := fun x => fderiv ℝ r x - I with hA
  have hAc : Continuous A := (hr.continuous_fderiv one_ne_zero).sub continuous_const
  have hrd : ∀ x, HasFDerivAt r (fderiv ℝ r x) x := fun x =>
    ((hr.differentiable one_ne_zero) x).hasFDerivAt
  have hhd : ∀ x, HasFDerivAt (fun y => r y - y) (A x) x := fun x =>
    (hrd x).fun_sub (hasFDerivAt_id x)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : 𝔼) 1).exists_bound_of_continuousOn
    hAc.continuousOn
  set L := max C 0 with hLdef
  have hL0 : 0 ≤ L := le_max_right _ _
  have hAL : ∀ x ∈ closedBall (0 : 𝔼) 1, ‖A x‖ ≤ L := fun x hx =>
    (hC x hx).trans (le_max_left _ _)
  have hlip : ∀ x ∈ closedBall (0 : 𝔼) 1, ∀ y ∈ closedBall (0 : 𝔼) 1,
      ‖(r x - x) - (r y - y)‖ ≤ L * ‖x - y‖ := fun x hx y hy =>
    (convex_closedBall (0 : 𝔼) 1).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ => (hhd z).hasFDerivWithinAt) hAL hy hx
  have hzero : ∀ x ∈ sphere (0 : 𝔼) 1, r x - x = 0 := fun x hx => by rw [hid x hx, sub_self]
  have hcontdet : ∀ t : ℝ, Continuous fun x => (I + t • A x).det := fun t =>
    ContinuousLinearMap.continuous_det.comp (continuous_const.add (hAc.const_smul t))
  -- small deformations `id + t (r - id)` preserve the volume of the ball
  set t₀ : ℝ := 1 / (2 * (L + 1)) with ht₀
  have ht₀pos : 0 < t₀ := by positivity
  have ht₀L : t₀ * L < 1 := by
    rw [ht₀, div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]; linarith
  have ht₀1 : t₀ ≤ 1 := by
    rw [ht₀, div_le_one (by positivity)]; linarith
  have hvol : ∀ t, 0 ≤ t → t ≤ t₀ → ∫ x in closedBall (0 : 𝔼) 1, (I + t • A x).det =
      (volume (closedBall (0 : 𝔼) 1)).toReal := by
    intro t ht0 htt₀
    have htL : t * L < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_right htt₀ hL0) ht₀L
    have ht1 : t ≤ 1 := htt₀.trans ht₀1
    set f : 𝔼 → 𝔼 := fun x => x + t • (r x - x) with hf
    have hfd : ∀ x, HasFDerivAt f (I + t • A x) x := fun x =>
      (hasFDerivAt_id x).fun_add ((hhd x).const_smul t)
    have hinj : InjOn f (closedBall 0 1) := by
      intro x hx y hy hxy
      have h1 : x - y = t • (r y - y) - t • (r x - x) := by
        rw [sub_eq_sub_iff_add_eq_add]
        have := hxy
        simp only [hf] at this
        rw [this, add_comm]
      have h2 : ‖x - y‖ ≤ t * L * ‖x - y‖ := by
        calc ‖x - y‖ = ‖t • ((r y - y) - (r x - x))‖ := by rw [h1, ← smul_sub]
          _ = t * ‖(r y - y) - (r x - x)‖ := by rw [norm_smul, Real.norm_of_nonneg ht0]
          _ ≤ t * (L * ‖y - x‖) := mul_le_mul_of_nonneg_left (hlip y hy x hx) ht0
          _ = t * L * ‖x - y‖ := by rw [norm_sub_rev]; ring
      have h3 : ‖x - y‖ = 0 := by
        have := norm_nonneg (x - y)
        nlinarith
      exact sub_eq_zero.mp (norm_eq_zero.mp h3)
    have himage : f '' closedBall 0 1 = closedBall 0 1 := by
      apply Subset.antisymm
      · rintro _ ⟨x, hx, rfl⟩
        rw [mem_closedBall_zero_iff] at hx ⊢
        have e : f x = (1 - t) • x + t • r x := by
          simp only [hf]; rw [smul_sub, sub_smul, one_smul]; abel
        rw [e]
        calc ‖(1 - t) • x + t • r x‖ ≤ ‖(1 - t) • x‖ + ‖t • r x‖ := norm_add_le _ _
          _ = (1 - t) * ‖x‖ + t * ‖r x‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
                Real.norm_of_nonneg ht0]
          _ ≤ (1 - t) * 1 + t * 1 := by
              rw [hS x (mem_closedBall_zero_iff.mpr hx)]
              nlinarith
          _ = 1 := by ring
      · intro y hy
        set g : 𝔼 → 𝔼 := (closedBall (0 : 𝔼) 1).indicator (fun x => r x - x) with hg
        have hglip := norm_indicator_sub_le hL0 hlip hzero
        set K : NNReal := ⟨t * L, mul_nonneg ht0 hL0⟩ with hK
        have hcontr : ContractingWith K (fun z => y - t • g z) := by
          refine ⟨by rw [← NNReal.coe_lt_coe]; exact htL, LipschitzWith.of_dist_le_mul ?_⟩
          intro a b
          have hKval : (K : ℝ) = t * L := rfl
          rw [dist_eq_norm, dist_eq_norm, hKval]
          calc ‖y - t • g a - (y - t • g b)‖ = t * ‖g a - g b‖ := by
                rw [show y - t • g a - (y - t • g b) = t • (g b - g a) by
                  rw [smul_sub]; abel, norm_smul, Real.norm_of_nonneg ht0, norm_sub_rev]
            _ ≤ t * (L * ‖a - b‖) := mul_le_mul_of_nonneg_left (hglip a b) ht0
            _ = t * L * ‖a - b‖ := by ring
        set z := ContractingWith.fixedPoint _ hcontr with hz
        have hfix : y - t • g z = z := ContractingWith.fixedPoint_isFixedPt hcontr
        by_cases hzB : z ∈ closedBall (0 : 𝔼) 1
        · refine ⟨z, hzB, ?_⟩
          rw [hg, indicator_of_mem hzB] at hfix
          exact (sub_eq_iff_eq_add.mp hfix).symm
        · exfalso
          rw [hg, indicator_of_notMem hzB, smul_zero, sub_zero] at hfix
          exact hzB (hfix ▸ hy)
    have hdetpos : ∀ x ∈ closedBall (0 : 𝔼) 1, 0 < (I + t • A x).det := fun x hx =>
      det_id_add_smul_pos ht0 (hAL x hx) htL
    have hlin := lintegral_abs_det_fderiv_eq_addHaar_image (μ := volume) measurableSet_closedBall
      (fun x _ => (hfd x).hasFDerivWithinAt) hinj
    rw [himage] at hlin
    rw [integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_closedBall
      fun x hx => (hdetpos x hx).le) (hcontdet t).aestronglyMeasurable, ← hlin]
    congr 1
    refine setLIntegral_congr_fun measurableSet_closedBall (fun x hx => ?_)
    rw [abs_of_pos (hdetpos x hx)]
  -- the Jacobian of `r` vanishes in the open ball
  have hdet0 : ∀ x ∈ ball (0 : 𝔼) 1, (I + (1 : ℝ) • A x).det = 0 := by
    intro x hx
    have e : I + (1 : ℝ) • A x = fderiv ℝ r x := by simp [hA]
    rw [e]
    exact det_fderiv_eq_zero hr (fun y hy => hS y (ball_subset_closedBall hy)) hx
  -- interpolation at `n + 1` small nodes
  set s : Finset (Fin (n + 1)) := Finset.univ with hs
  set v : Fin (n + 1) → ℝ := fun i => t₀ * (((i : ℕ) : ℝ) + 1) / (n + 1) with hv
  have hvinj : Set.InjOn v s := by
    intro i _ j _ hij
    simp only [hv] at hij
    have h1 : (((i : ℕ) : ℝ) + 1) = (((j : ℕ) : ℝ) + 1) := by
      field_simp at hij
      nlinarith [ht₀pos]
    exact Fin.ext (by exact_mod_cast (add_right_cancel h1))
  have hv0 : ∀ i, 0 ≤ v i := fun i => by simp only [hv]; positivity
  have hvt : ∀ i, v i ≤ t₀ := by
    intro i
    simp only [hv]
    have hi : ((i : ℕ) : ℝ) + 1 ≤ (n : ℝ) + 1 := by
      have := i.isLt
      have : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp this
      exact_mod_cast Nat.add_le_add_right this 1
    rw [mul_div_assoc]
    exact mul_le_of_le_one_right ht₀pos.le ((div_le_one (by positivity)).mpr hi)
  have hcard : n < s.card := by simp [hs]
  have hint : ∀ t : ℝ, IntegrableOn (fun x => (I + t • A x).det) (closedBall (0 : 𝔼) 1) :=
    fun t => (hcontdet t).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hJ1 : ∫ x in closedBall (0 : 𝔼) 1, (I + (1 : ℝ) • A x).det =
      (volume (closedBall (0 : 𝔼) 1)).toReal := by
    have hpt : ∀ x, (I + (1 : ℝ) • A x).det =
        ∑ i ∈ s, (I + v i • A x).det * (Lagrange.basis s v i).eval 1 := fun x =>
      det_id_add_smul_eq_sum (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (A x) s v hvinj hcard 1
    simp_rw [hpt]
    rw [integral_finsetSum _ (fun i _ => (hint (v i)).mul_const _)]
    simp_rw [integral_mul_const]
    rw [Finset.sum_congr rfl (fun i _ => by rw [hvol (v i) (hv0 i) (hvt i)]),
      ← Finset.mul_sum, ← Polynomial.eval_finsetSum,
      Lagrange.sum_basis hvinj ⟨0, by simp [hs]⟩, eval_one, mul_one]
  have hJ0 : ∫ x in closedBall (0 : 𝔼) 1, (I + (1 : ℝ) • A x).det = 0 := by
    have hnull : volume (sphere (0 : 𝔼) 1) = 0 := Measure.addHaar_sphere volume 0 1
    have hae : ∀ᵐ x ∂(volume.restrict (closedBall (0 : 𝔼) 1)),
        (I + (1 : ℝ) • A x).det = 0 := by
      rw [ae_restrict_iff' measurableSet_closedBall]
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with x hxS hxB
      rw [← ball_union_sphere] at hxB
      exact hdet0 x (hxB.resolve_right hxS)
    rw [integral_congr_ae hae, integral_zero]
  have hpos : 0 < (volume (closedBall (0 : 𝔼) 1)).toReal :=
    ENNReal.toReal_pos (measure_closedBall_pos volume 0 one_pos).ne'
      measure_closedBall_lt_top.ne
  linarith [hJ1, hJ0]

end SmoothNoRetraction

/-! ### Step 2: smoothing a continuous retraction -/

section Smoothing

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- **Smoothing.** A continuous retraction of the closed unit ball onto the unit sphere yields a
smooth map `ℝⁿ → S` that fixes the sphere. -/
theorem exists_smooth_sphere_map {r : 𝔼 → 𝔼} (hrc : ContinuousOn r (closedBall 0 1))
    (hrS : MapsTo r (closedBall 0 1) (sphere 0 1)) (hid : ∀ x ∈ sphere (0 : 𝔼) 1, r x = x) :
    ∃ r' : 𝔼 → 𝔼, ContDiff ℝ ∞ r' ∧ (∀ x, ‖r' x‖ = 1) ∧ ∀ x ∈ sphere (0 : 𝔼) 1, r' x = x := by
  -- the radial retraction onto the closed ball
  set π : 𝔼 → 𝔼 := fun z => (max 1 ‖z‖)⁻¹ • z with hπ
  have hπc : Continuous π := by
    simp only [hπ]
    exact ((continuous_const.max continuous_norm).inv₀
      (fun z => (lt_of_lt_of_le one_pos (le_max_left _ _)).ne')).smul continuous_id
  have hπB : ∀ z, π z ∈ closedBall (0 : 𝔼) 1 := by
    intro z
    rw [mem_closedBall_zero_iff, hπ, norm_smul, norm_inv,
      Real.norm_of_nonneg (le_trans zero_le_one (le_max_left _ _))]
    rw [inv_mul_le_iff₀ (lt_of_lt_of_le one_pos (le_max_left _ _)), mul_one]
    exact le_max_right _ _
  -- an extension of `r` which is radial on `‖x‖ ≥ 1/2`
  set R : 𝔼 → 𝔼 := fun x => r (π ((2 : ℝ) • x)) with hR
  have hRc : Continuous R :=
    hrc.comp_continuous (hπc.comp (continuous_const_smul (2 : ℝ))) (fun x => hπB _)
  have hRn : ∀ x, ‖R x‖ = 1 := fun x => mem_sphere_zero_iff_norm.mp (hrS (hπB _))
  have hRrad : ∀ x : 𝔼, 1 / 2 ≤ ‖x‖ → R x = ‖x‖⁻¹ • x := by
    intro x hx
    have hx0 : 0 < ‖x‖ := by linarith
    have h2 : ‖(2 : ℝ) • x‖ = 2 * ‖x‖ := by rw [norm_smul]; norm_num
    have hπ2 : π ((2 : ℝ) • x) = ‖x‖⁻¹ • x := by
      rw [hπ]
      beta_reduce
      rw [h2, max_eq_right (by linarith), smul_smul]
      congr 1
      field_simp
    have hS : ‖x‖⁻¹ • x ∈ sphere (0 : 𝔼) 1 := by
      rw [mem_sphere_zero_iff_norm]; exact norm_smul_inv_norm (norm_pos_iff.mp hx0)
    simp only [hR]
    rw [hπ2, hid _ hS]
  -- a smooth approximation, `1/4`-close on the ball of radius `7/8`
  obtain ⟨δ₀, hδ₀, hδ₀R⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : 𝔼) 1).uniformContinuousOn_of_continuous hRc.continuousOn)
    (1 / 4) (by norm_num)
  set ε := min δ₀ (1 / 8) with hε
  have hε0 : 0 < ε := lt_min hδ₀ (by norm_num)
  obtain ⟨q, hqc, hq⟩ := hRc.exists_contDiff_dist_le_of_forall_mem_ball_dist_le hε0
  have hqR : ∀ a : 𝔼, ‖a‖ ≤ 7 / 8 → ‖q a - R a‖ ≤ 1 / 4 := by
    intro a ha
    rw [← dist_eq_norm]
    refine hq a _ fun x hx => ?_
    have hxa : dist x a < ε := hx
    have hxB : x ∈ closedBall (0 : 𝔼) 1 := by
      rw [mem_closedBall_zero_iff]
      have h1 : ‖x‖ ≤ ‖a‖ + dist x a := by
        rw [dist_eq_norm]; linarith [norm_le_insert' x a]
      have h2 : ε ≤ 1 / 8 := min_le_right _ _
      linarith
    have haB : a ∈ closedBall (0 : 𝔼) 1 := by rw [mem_closedBall_zero_iff]; linarith
    exact (hδ₀R x hxB a haB (lt_of_lt_of_le hxa (min_le_left _ _))).le
  -- a smooth cutoff
  set χ : ContDiffBump (0 : 𝔼) := ⟨1 / 2, 7 / 8, by norm_num, by norm_num⟩ with hχ
  set w : 𝔼 → 𝔼 := fun x => χ x • q x + (1 - χ x) • x with hw
  have hwc : ContDiff ℝ ∞ w :=
    (χ.contDiff.smul hqc).add ((contDiff_const.sub χ.contDiff).smul contDiff_id)
  have hw0 : ∀ x, w x ≠ 0 := by
    intro x
    rcases le_or_gt ‖x‖ (1 / 2) with h1 | h1
    · -- near the origin `w = q`, and `‖q‖ ≥ 3/4`
      have hχ1 : χ x = 1 := χ.one_of_mem_closedBall (by
        rw [mem_closedBall, dist_zero_right]; exact h1)
      have hwq : w x = q x := by simp only [hw, hχ1, one_smul, sub_self, zero_smul, add_zero]
      rw [hwq]
      intro hq0
      have := hqR x (by linarith)
      rw [hq0, zero_sub, norm_neg, hRn] at this
      norm_num at this
    · -- away from the origin `⟨w, x⟩ > 0`
      intro hwx
      have hinner : 0 < inner ℝ (w x) x := by
        have hx0 : 0 < ‖x‖ := by linarith
        have hχ0 := χ.nonneg (x := x)
        have hχ1 := χ.le_one (x := x)
        rcases lt_or_ge ‖x‖ (7 / 8) with h2 | h2
        · have hqx : 0 < inner ℝ (q x) x := by
            have e : inner ℝ (q x) x = inner ℝ (R x) x + inner ℝ (q x - R x) x := by
              rw [inner_sub_left]; ring
            have hRx : inner ℝ (R x) x = ‖x‖ := by
              rw [hRrad x h1.le, real_inner_smul_left, real_inner_self_eq_norm_sq]
              field_simp
            have hle : |inner ℝ (q x - R x) x| ≤ 1 / 4 * ‖x‖ :=
              (abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_right (hqR x h2.le) (norm_nonneg _))
            rw [e, hRx]
            linarith [neg_abs_le (inner ℝ (q x - R x) x)]
          have e : inner ℝ (w x) x = χ x * inner ℝ (q x) x + (1 - χ x) * ‖x‖ ^ 2 := by
            simp only [hw]
            rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
              real_inner_self_eq_norm_sq]
          rw [e]
          rcases eq_or_lt_of_le hχ1 with h3 | h3
          · rw [h3]; simpa using hqx
          · have : 0 < (1 - χ x) * ‖x‖ ^ 2 := mul_pos (by linarith) (by positivity)
            nlinarith [mul_nonneg hχ0 hqx.le]
        · have hχ0' : χ x = 0 := χ.zero_of_le_dist (by rw [dist_zero_right]; exact h2)
          have hwxx : w x = x := by simp only [hw, hχ0', zero_smul, sub_zero, one_smul, zero_add]
          rw [hwxx, real_inner_self_eq_norm_sq]
          positivity
      rw [hwx, inner_zero_left] at hinner
      exact lt_irrefl _ hinner
  refine ⟨fun x => ‖w x‖⁻¹ • w x, ((hwc.norm ℝ hw0).inv fun x => norm_ne_zero_iff.mpr (hw0 x)).smul hwc,
    fun x => norm_smul_inv_norm (hw0 x), fun x hx => ?_⟩
  have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  have hχ0 : χ x = 0 := χ.zero_of_le_dist (by rw [dist_zero_right, hx1]; norm_num)
  have hwxx : w x = x := by simp only [hw, hχ0, zero_smul, sub_zero, one_smul, zero_add]
  simp only
  rw [hwxx, hx1, inv_one, one_smul]

end Smoothing

/-! ### Step 3: from the cube to the Euclidean ball -/

/-- **Brouwer's no-retraction theorem** for the cube `[-1,1]^n`, in every dimension. -/
theorem noRetraction (n : ℕ) : NoRetraction n := by
  rintro ⟨r, hrc, hrmaps, hrid⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- in dimension `0` the boundary of the cube is empty
    have h0 : (0 : Fin 0 → ℝ) ∈ cube 0 := mem_closedBall_self zero_le_one
    have h1 := hrmaps h0
    simp only [cubeBoundary, mem_sphere_zero_iff_norm] at h1
    rw [Subsingleton.elim (r 0) 0, norm_zero] at h1
    exact zero_ne_one h1
  · set e := EuclideanSpace.equiv (Fin n) ℝ with he
    set Φ : EuclideanSpace ℝ (Fin n) → (Fin n → ℝ) := fun y => (‖y‖ / ‖e y‖) • e y with hΦ
    set Ψ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) := fun x => ‖e.symm x‖⁻¹ • e.symm x
      with hΨ
    have hΦn : ∀ y, ‖Φ y‖ = ‖y‖ := by
      intro y
      rcases eq_or_ne y 0 with rfl | hy
      · simp [hΦ]
      · have hey : e y ≠ 0 := by simpa using hy
        rw [hΦ, norm_smul, Real.norm_of_nonneg (by positivity),
          div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hey)]
    have hΦc : Continuous Φ := by
      rw [continuous_iff_continuousAt]
      intro y
      rcases eq_or_ne y 0 with rfl | hy
      · have hΦ0 : Φ 0 = 0 := by simp [hΦ]
        rw [ContinuousAt, hΦ0]
        exact squeeze_zero_norm (fun z => (hΦn z).le) (continuous_norm.tendsto' 0 0 norm_zero)
      · have hey : ‖e y‖ ≠ 0 := norm_ne_zero_iff.mpr (by simpa using hy)
        exact ((continuous_norm.continuousAt).div
          ((continuous_norm.comp e.continuous).continuousAt) hey).smul e.continuous.continuousAt
    have hΨc : ContinuousOn Ψ (cubeBoundary n) := by
      intro x hx
      have hx0 : x ≠ 0 := by
        rintro rfl
        simp [cubeBoundary] at hx
      have hex : ‖e.symm x‖ ≠ 0 := norm_ne_zero_iff.mpr (by simpa using hx0)
      exact ((((continuous_norm.comp e.symm.continuous).continuousAt).inv₀ hex).smul
        e.symm.continuous.continuousAt).continuousWithinAt
    have hΨn : ∀ x ∈ cubeBoundary n, ‖Ψ x‖ = 1 := by
      intro x hx
      have hx0 : x ≠ 0 := by
        rintro rfl
        simp [cubeBoundary] at hx
      exact norm_smul_inv_norm (by simpa using hx0)
    have hΦB : MapsTo Φ (closedBall 0 1) (cube n) := fun y hy => by
      simp only [cube, mem_closedBall_zero_iff, hΦn]; exact mem_closedBall_zero_iff.mp hy
    have hΦS : ∀ y ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, Φ y ∈ cubeBoundary n := fun y hy => by
      simp only [cubeBoundary, mem_sphere_zero_iff_norm, hΦn]; exact mem_sphere_zero_iff_norm.mp hy
    have hΨΦ : ∀ y ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, Ψ (Φ y) = y := by
      intro y hy
      have hy1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hy
      have hy0 : y ≠ 0 := by rintro rfl; simp at hy1
      have hey : ‖e y‖ ≠ 0 := norm_ne_zero_iff.mpr (by simpa using hy0)
      have hc : 0 < 1 / ‖e y‖ := by positivity
      have h1 : e.symm (Φ y) = (1 / ‖e y‖) • y := by
        simp only [hΦ, hy1, map_smul, ContinuousLinearEquiv.symm_apply_apply]
      simp only [hΨ]
      rw [h1, norm_smul, hy1, mul_one, Real.norm_of_nonneg hc.le, smul_smul,
        inv_mul_cancel₀ hc.ne', one_smul]
    -- the conjugated retraction of the Euclidean ball
    have hrBc : ContinuousOn (fun y => Ψ (r (Φ y))) (closedBall 0 1) :=
      hΨc.comp (hrc.comp hΦc.continuousOn hΦB) (fun y hy => hrmaps (hΦB hy))
    have hrBmaps : MapsTo (fun y => Ψ (r (Φ y))) (closedBall 0 1) (sphere 0 1) := fun y hy =>
      mem_sphere_zero_iff_norm.mpr (hΨn _ (hrmaps (hΦB hy)))
    have hrBid : ∀ y ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, Ψ (r (Φ y)) = y := by
      intro y hy
      rw [hrid _ (hΦS y hy), hΨΦ y hy]
    obtain ⟨r', hr's, hr'n, hr'id⟩ := exists_smooth_sphere_map hrBc hrBmaps hrBid
    exact no_smooth_retraction hn (hr's.of_le (by exact_mod_cast le_top)) (fun x _ => hr'n x) hr'id

/-! ### Consequences for the proof of Theorem A -/

/-- **Steps 3–4 of the proof of `rc9:main`, unconditionally**: for any shooting data, some
parameter `θ` in the cube gives a trajectory that stays in the tube forever. -/
theorem ShootingData.exists_trapped' {n : ℕ} (S : ShootingData n) :
    ∃ θ ∈ cube n, ∀ s ≥ S.s₀, S.tube θ s :=
  S.exists_trapped (noRetraction n)

/-- **Theorem A from the paper's analytic results alone.** Since Brouwer's no-retraction theorem
is now proved, the only remaining hypothesis is `PaperResults`, the output of Parts I–IV. -/
theorem theoremA_of_paperResults (hpaper : PaperResults) : TheoremA :=
  theoremA_of_framework (noRetraction 4) hpaper

end ThermoBlowup
