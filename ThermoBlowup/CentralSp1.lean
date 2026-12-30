/-
Copyright (c) 2026. All rights reserved.

# Track C, part 1: Form-domain Hilbert–Schmidt bounds, holomorphy of `B_z^{reg}`, and
the Kummer frame identity on `|w| = a / 32`

Provides the core analytic tools for Lemma `centralspacev4:local`:
* `formNormSq_apply_of_tsum_basis`: converts a Hilbert–Schmidt Dirichlet bound
  `∑' n, formNormSq ha (A (b n)) ≤ E` into the operator form bound
  `A h ∈ formDomain ha ∧ formNormSq ha (A h) ≤ E * ‖h‖ ^ 2` for every `h ∈ 𝓗`.
* `hasDerivAt_ouRep_frameBreg` and `norm_ouRep_frameBreg_le_sphere`: holomorphy and
  maximum modulus of `w ↦ ouRep ha (frameBreg ha ν μ w Y) x` on `ball 0 (a / 2)` for every
  `Y ∈ formDomain ha` and `x ≥ 0`.
* `physGamma_hermFun_integral`, `frameKernel_hermFun_integral`, and `frameB_kummer_identity`:
  for `a ≥ a₀`, `‖w‖ = (1 / 32) * a`, `ν ∈ [1/2, 1]`, `μ ∈ [0, 1]`, `x ∈ [3/4, 5/4]`, and
  every `u ∈ formDomain ha`,
  `ouRep ha (frameB ha hw hw0 ν μ u) x = ν * ouRep ha u x + ∫_0^∞ 𝓕_w(x, y) ouRep ha u y dy`
  with the explicit Kummer frame kernel `KummerFrame.frameKernel a ν μ w x y`.
* `frameKernel_weighted_sq_integrable` and `frameKernel_tail_sq_bound`: weighted `L²` row bounds
  for `KummerFrame.frameKernel` on `(0, ∞)` and on `(3/2, ∞)`.
-/
import ThermoBlowup.CPCentralProj
import ThermoBlowup.KummerFrame

open Complex Metric Set MeasureTheory Filter Topology InnerProductSpace Asymptotics
open scoped Real ComplexConjugate ENNReal

namespace ThermoBlowup.CentralSp

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-! ### Section 1: Basic `formDomain` and `ouMeasure` utilities -/

lemma zero_mem_formDomain (ha : 0 < a) : (0 : 𝓗) ∈ formDomain ha := by
  show Summable _
  simp only [map_zero, lp.coeFn_zero, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero]
  exact summable_zero

lemma smul_mem_formDomain (ha : 0 < a) (c : ℂ) {u : 𝓗} (hu : u ∈ formDomain ha) :
    c • u ∈ formDomain ha := by
  show Summable _
  have h : (fun n : ℕ => 2 * a * (n : ℝ) * ‖((hermiteBasis ha).repr (c • u) : ℕ → ℂ) n‖ ^ 2) =
      fun n : ℕ => ‖c‖ ^ 2 * (2 * a * (n : ℝ) * ‖((hermiteBasis ha).repr u : ℕ → ℂ) n‖ ^ 2) := by
    funext n
    simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
    ring
  rw [h]
  exact hu.mul_left _

lemma add_mem_formDomain (ha : 0 < a) {u v : 𝓗} (hu : u ∈ formDomain ha) (hv : v ∈ formDomain ha) :
    u + v ∈ formDomain ha := by
  show Summable _
  have hle : ∀ n : ℕ,
      2 * a * (n : ℝ) * ‖((hermiteBasis ha).repr (u + v) : ℕ → ℂ) n‖ ^ 2 ≤
        2 * (2 * a * (n : ℝ) * ‖((hermiteBasis ha).repr u : ℕ → ℂ) n‖ ^ 2) +
        2 * (2 * a * (n : ℝ) * ‖((hermiteBasis ha).repr v : ℕ → ℂ) n‖ ^ 2) := by
    intro n
    simp only [map_add, lp.coeFn_add, Pi.add_apply]
    have h1 := norm_add_le (((hermiteBasis ha).repr u : ℕ → ℂ) n) (((hermiteBasis ha).repr v : ℕ → ℂ) n)
    have h2 : ‖((hermiteBasis ha).repr u : ℕ → ℂ) n + ((hermiteBasis ha).repr v : ℕ → ℂ) n‖ ^ 2 ≤
        2 * ‖((hermiteBasis ha).repr u : ℕ → ℂ) n‖ ^ 2 +
        2 * ‖((hermiteBasis ha).repr v : ℕ → ℂ) n‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖((hermiteBasis ha).repr u : ℕ → ℂ) n‖ -
        ‖((hermiteBasis ha).repr v : ℕ → ℂ) n‖)]
    have hc : 0 ≤ 2 * a * (n : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h2 hc]
  exact Summable.of_nonneg_of_le (fun _ => by positivity) hle ((hu.mul_left 2).add (hv.mul_left 2))

lemma sub_mem_formDomain (ha : 0 < a) {u v : 𝓗} (hu : u ∈ formDomain ha) (hv : v ∈ formDomain ha) :
    u - v ∈ formDomain ha := by
  rw [sub_eq_add_neg]
  have hneg : -v = (-1 : ℂ) • v := (neg_one_smul ℂ v).symm
  rw [hneg]
  exact add_mem_formDomain ha hu (smul_mem_formDomain ha (-1 : ℂ) hv)

lemma ouRep_zero (ha : 0 < a) {x : ℝ} (hx : 0 ≤ x) : ouRep ha (0 : 𝓗) x = 0 := by
  have h := ouRep_smul_of_mem ha (0 : ℂ) (zero_mem_formDomain ha) (by simp [zero_mem_formDomain]) hx
  simpa using h

lemma ouRep_sub_of_mem (ha : 0 < a) {u v : 𝓗} (hu : u ∈ formDomain ha) (hv : v ∈ formDomain ha)
    (huv : u - v ∈ formDomain ha) {x : ℝ} (hx : 0 ≤ x) :
    ouRep ha (u - v) x = ouRep ha u x - ouRep ha v x := by
  have hneg : -v ∈ formDomain ha := by
    have : (-1 : ℂ) • v = -v := neg_one_smul ℂ v
    rw [← this]; exact smul_mem_formDomain ha (-1 : ℂ) hv
  have h1 := ouRep_add_of_mem ha hu hneg (by rwa [← sub_eq_add_neg]) hx
  have h2 := ouRep_smul_of_mem ha (-1 : ℂ) hv (by rwa [neg_one_smul]) hx
  rw [neg_one_smul] at h2
  rw [sub_eq_add_neg, h1, h2]; ring

lemma integrableOn_ouW_mul_complex (ha : 0 < a) {g : ℝ → ℂ} (hg : Integrable g (ouMeasure a)) :
    IntegrableOn (fun x => (ouW a x : ℂ) * g x) (Ioi 0) := by
  have h1 := integrableOn_ouW_mul ha hg.norm
  refine Integrable.mono' h1 ?_ (Eventually.of_forall fun x => ?_)
  · exact ((Complex.continuous_ofReal.comp (continuous_ouW a)).aestronglyMeasurable).mul
      (hg.aestronglyMeasurable.mono_ac (ouMeasure_ac a))
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ouW_pos a x)]

lemma integrable_ouMeasure_of_ouW_mul {f : ℝ → ℝ} (_hf0 : ∀ x, 0 ≤ f x)
    (hfi : IntegrableOn (fun x => ouW a x * f x) (Ioi 0)) :
    Integrable f (ouMeasure a) := by
  unfold ouMeasure
  rw [integrable_withDensity_iff (measurable_ouDensity a)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine IntegrableOn.congr_fun hfi (fun x _ => ?_) measurableSet_Ioi
  simp only [ENNReal.toReal_ofReal (ouW_pos a x).le, mul_comm]

/-- Elementary Gaussian-polynomial integrability: `(1 + y)^k * exp(-c y^2)` is integrable on
`(0, ∞)` for every `k : ℕ` and `c > 0`. -/
lemma integrableOn_poly_exp_sq (k : ℕ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun y : ℝ => (1 + y) ^ k * Real.exp (-(c * y ^ 2))) (Ioi 0) := by
  have hpt : ∀ y : ℝ, 0 ≤ y →
      (1 + y) ^ k * Real.exp (-(c * y ^ 2)) ≤
        Real.exp (((k : ℝ) + 1) ^ 2 / (4 * c)) * Real.exp (-y) := by
    intro y hy
    have h1 : 1 + y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
    have hk : (1 + y) ^ k ≤ Real.exp ((k : ℝ) * y) := by
      calc (1 + y) ^ k ≤ Real.exp y ^ k := pow_le_pow_left₀ (by linarith) h1 k
        _ = Real.exp ((k : ℝ) * y) := (Real.exp_nat_mul y k).symm
    have hexp : (k : ℝ) * y + -(c * y ^ 2) ≤ ((k : ℝ) + 1) ^ 2 / (4 * c) + -y := by
      have hsq : 0 ≤ c * (y - ((k : ℝ) + 1) / (2 * c)) ^ 2 := by positivity
      have heq : c * (y - ((k : ℝ) + 1) / (2 * c)) ^ 2 =
          c * y ^ 2 - ((k : ℝ) + 1) * y + ((k : ℝ) + 1) ^ 2 / (4 * c) := by
        field_simp; ring
      linarith
    calc (1 + y) ^ k * Real.exp (-(c * y ^ 2))
        ≤ Real.exp ((k : ℝ) * y) * Real.exp (-(c * y ^ 2)) :=
          mul_le_mul_of_nonneg_right hk (Real.exp_pos _).le
      _ = Real.exp ((k : ℝ) * y + -(c * y ^ 2)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (((k : ℝ) + 1) ^ 2 / (4 * c) + -y) := Real.exp_le_exp.mpr hexp
      _ = Real.exp (((k : ℝ) + 1) ^ 2 / (4 * c)) * Real.exp (-y) := Real.exp_add _ _
  have hi_exp : IntegrableOn (fun y : ℝ => Real.exp (((k : ℝ) + 1) ^ 2 / (4 * c)) * Real.exp (-y))
      (Ioi 0) := by
    have h := (integrableOn_exp_mul_Ioi (a := -(1 : ℝ)) (by norm_num) 0).const_mul
      (Real.exp (((k : ℝ) + 1) ^ 2 / (4 * c)))
    refine IntegrableOn.congr_fun h (fun y _ => ?_) measurableSet_Ioi
    simp only [neg_one_mul]
  refine hi_exp.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (by linarith [mem_Ioi.mp hy]) _) (Real.exp_pos _).le)]
  exact hpt y (le_of_lt hy)

/-- A Hilbert–Schmidt Dirichlet bound `∑' n, formNormSq ha (A (b n)) ≤ E` implies that `A` maps
all of `𝓗` into `formDomain ha` with `formNormSq ha (A h) ≤ E * ‖h‖ ^ 2`. -/
theorem formNormSq_apply_of_tsum_basis (ha : 0 < a) (A : 𝓗 →L[ℂ] 𝓗) {E : ℝ} (hE0 : 0 ≤ E)
    (hS : Summable (fun n : ℕ => formNormSq ha (A (hermiteBasis ha n))))
    (hE : ∑' n : ℕ, formNormSq ha (A (hermiteBasis ha n)) ≤ E)
    (hmem : ∀ n : ℕ, A (hermiteBasis ha n) ∈ formDomain ha) (h : 𝓗) :
    A h ∈ formDomain ha ∧ formNormSq ha (A h) ≤ E * ‖h‖ ^ 2 := by
  set b := hermiteBasis ha with hb
  have hAdj : ∀ m : ℕ,
      ‖ContinuousLinearMap.adjoint A (b m)‖ ^ 2 =
        ∑' n : ℕ, ‖((b.repr (A (b n)) : ℕ → ℂ) m)‖ ^ 2 := by
    intro m
    rw [norm_sq_eq_tsum_repr ha (ContinuousLinearMap.adjoint A (b m))]
    congr 1; funext n
    have h1 : ((b.repr (ContinuousLinearMap.adjoint A (b m)) : ℕ → ℂ) n) =
        inner ℂ (b n) (ContinuousLinearMap.adjoint A (b m)) := b.repr_apply_apply _ n
    have h2 : ((b.repr (A (b n)) : ℕ → ℂ) m) = inner ℂ (b m) (A (b n)) := b.repr_apply_apply _ m
    have hsym : inner ℂ (A (b n)) (b m) = conj (inner ℂ (b m) (A (b n))) :=
      (inner_conj_symm (A (b n)) (b m)).symm
    rw [h1, h2, ContinuousLinearMap.adjoint_inner_right, hsym, Complex.norm_conj]
  have hcoord : ∀ m : ℕ, ‖((b.repr (A h) : ℕ → ℂ) m)‖ ^ 2 ≤
      ‖ContinuousLinearMap.adjoint A (b m)‖ ^ 2 * ‖h‖ ^ 2 := by
    intro m
    have h1 : ((b.repr (A h) : ℕ → ℂ) m) = inner ℂ (b m) (A h) := b.repr_apply_apply _ m
    rw [h1, ← ContinuousLinearMap.adjoint_inner_left]
    have h2 := norm_inner_le_norm (𝕜 := ℂ) (ContinuousLinearMap.adjoint A (b m)) h
    have := pow_le_pow_left₀ (norm_nonneg _) h2 2
    rwa [mul_pow] at this
  have hterm : ∀ m : ℕ,
      ENNReal.ofReal (2 * a * (m : ℝ) * ‖((b.repr (A h) : ℕ → ℂ) m)‖ ^ 2) ≤
        ENNReal.ofReal (‖h‖ ^ 2) *
          ∑' n : ℕ, ENNReal.ofReal (2 * a * (m : ℝ) * ‖((b.repr (A (b n)) : ℕ → ℂ) m)‖ ^ 2) := by
    intro m
    have hsm : Summable (fun n : ℕ => ‖((b.repr (A (b n)) : ℕ → ℂ) m)‖ ^ 2) := by
      have hs := summable_repr_sq ha (ContinuousLinearMap.adjoint A (b m))
      refine hs.congr fun n => ?_
      have h1 : ((b.repr (ContinuousLinearMap.adjoint A (b m)) : ℕ → ℂ) n) =
          inner ℂ (b n) (ContinuousLinearMap.adjoint A (b m)) := b.repr_apply_apply _ n
      have h2 : ((b.repr (A (b n)) : ℕ → ℂ) m) = inner ℂ (b m) (A (b n)) := b.repr_apply_apply _ m
      have hsym : inner ℂ (A (b n)) (b m) = conj (inner ℂ (b m) (A (b n))) :=
        (inner_conj_symm (A (b n)) (b m)).symm
      rw [h1, h2, ContinuousLinearMap.adjoint_inner_right, hsym, Complex.norm_conj]
    have hsm2 : Summable (fun n : ℕ => 2 * a * (m : ℝ) * ‖((b.repr (A (b n)) : ℕ → ℂ) m)‖ ^ 2) :=
      hsm.mul_left _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsm2, tsum_mul_left, ← hAdj m,
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have := mul_le_mul_of_nonneg_left (hcoord m) (show (0 : ℝ) ≤ 2 * a * (m : ℝ) by positivity)
    linarith
  have hton :
      ∑' m : ℕ, ENNReal.ofReal (2 * a * (m : ℝ) * ‖((b.repr (A h) : ℕ → ℂ) m)‖ ^ 2) ≤
        ENNReal.ofReal (E * ‖h‖ ^ 2) := by
    calc ∑' m : ℕ, ENNReal.ofReal (2 * a * (m : ℝ) * ‖((b.repr (A h) : ℕ → ℂ) m)‖ ^ 2)
        ≤ ∑' m : ℕ, ENNReal.ofReal (‖h‖ ^ 2) *
            ∑' n : ℕ, ENNReal.ofReal (2 * a * (m : ℝ) * ‖((b.repr (A (b n)) : ℕ → ℂ) m)‖ ^ 2) :=
          tsum_le_tsum hterm
      _ = ENNReal.ofReal (‖h‖ ^ 2) *
            ∑' m : ℕ, ∑' n : ℕ,
              ENNReal.ofReal (2 * a * (m : ℝ) * ‖((b.repr (A (b n)) : ℕ → ℂ) m)‖ ^ 2) := by
          rw [ENNReal.tsum_mul_left]
      _ = ENNReal.ofReal (‖h‖ ^ 2) *
            ∑' n : ℕ, ∑' m : ℕ,
              ENNReal.ofReal (2 * a * (m : ℝ) * ‖((b.repr (A (b n)) : ℕ → ℂ) m)‖ ^ 2) := by
          rw [tsum_comm]
      _ = ENNReal.ofReal (‖h‖ ^ 2) *
            ∑' n : ℕ, ENNReal.ofReal (formNormSq ha (A (b n))) := by
          congr 2; funext n
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) (hmem n)]; rfl
      _ = ENNReal.ofReal (‖h‖ ^ 2) *
            ENNReal.ofReal (∑' n : ℕ, formNormSq ha (A (b n))) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => formNormSq_nonneg' ha _) hS]
      _ ≤ ENNReal.ofReal (‖h‖ ^ 2) * ENNReal.ofReal E := by gcongr
      _ = ENNReal.ofReal (E * ‖h‖ ^ 2) := by
          rw [← ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
  have hfin_sum : ∀ s : Finset ℕ,
      ∑ m ∈ s, 2 * a * (m : ℝ) * ‖((b.repr (A h) : ℕ → ℂ) m)‖ ^ 2 ≤ E * ‖h‖ ^ 2 := by
    intro s
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hE0 (sq_nonneg _)),
      ENNReal.ofReal_sum_of_nonneg (fun m _ => by positivity)]
    exact (sum_le_tsum s).trans hton
  have hAh : A h ∈ formDomain ha :=
    summable_of_sum_le (fun _ => by positivity) hfin_sum
  exact ⟨hAh, hAh.tsum_le_of_sum_le hfin_sum⟩

lemma ouRep_hermiteBasis (ha : 0 < a) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ouRep ha (hermiteBasis ha n) x = (hermFun a n x : ℂ) := by
  have h := tendsto_partial_sum ha
    (mem_formDomain_of_ouDomain ha ⟨_, hermiteBasis_mem_ouDomain ha n⟩) hx
  refine tendsto_nhds_unique h (tendsto_atTop_of_eventually_const (i₀ := n + 1) fun M hM => ?_)
  have hnM : n ∈ Finset.range M := Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hM)
  rw [Finset.sum_eq_single n]
  · simp [HilbertBasis.repr_self, lp.single_apply]
  · intro k _ hkn
    simp [HilbertBasis.repr_self, lp.single_apply, hkn]
  · intro hnot; exact absurd hnM hnot

lemma tendsto_norm_sub_hTrunc (ha : 0 < a) (u : 𝓗) :
    Tendsto (fun N => ‖u - hTrunc ha u N‖) atTop (𝓝 0) := by
  have hsq : Tendsto (fun N => ‖u - hTrunc ha u N‖ ^ 2) atTop (𝓝 0) := by
    have hsum := (summable_repr_sq ha u).hasSum.tendsto_sum_nat
    have hsub : Tendsto (fun N => (∑' n : ℕ, ‖((hermiteBasis ha).repr u : ℕ → ℂ) n‖ ^ 2) -
        ∑ n ∈ Finset.range N, ‖((hermiteBasis ha).repr u : ℕ → ℂ) n‖ ^ 2) atTop (𝓝 0) := by
      have h1 := (tendsto_const_nhds (x := ∑' n : ℕ,
        ‖((hermiteBasis ha).repr u : ℕ → ℂ) n‖ ^ 2)).sub hsum
      rwa [sub_self] at h1
    refine hsub.congr fun N => ?_
    rw [norm_sq_eq_tsum_repr ha (u - hTrunc ha u N)]
    have hterm : ∀ n : ℕ,
        ‖((hermiteBasis ha).repr (u - hTrunc ha u N) : ℕ → ℂ) n‖ ^ 2 =
          if n ∈ Finset.range N then 0 else ‖((hermiteBasis ha).repr u : ℕ → ℂ) n‖ ^ 2 := by
      intro n
      simp only [map_sub, lp.coeFn_sub, Pi.sub_apply, repr_hTrunc]
      split_ifs <;> simp
    simp_rw [hterm]
    have hsplit := (summable_repr_sq ha u).sum_add_tsum_compl (s := Finset.range N)
    have hcompl : ∑' n : ℕ, (if n ∈ Finset.range N then (0 : ℝ) else
        ‖((hermiteBasis ha).repr u : ℕ → ℂ) n‖ ^ 2) =
        ∑' n : ((Finset.range N : Set ℕ)ᶜ : Set ℕ),
          ‖((hermiteBasis ha).repr u : ℕ → ℂ) (n : ℕ)‖ ^ 2 := by
      rw [← tsum_subtype_eq_of_support_subset (s := ((Finset.range N : Set ℕ)ᶜ))]
      · congr 1; funext ⟨n, hn⟩; simp [Finset.mem_coe.not.mp hn]
      · intro n hn; simp only [Function.mem_support, ne_eq] at hn
        by_contra hc; simp only [Set.mem_compl_iff, Finset.mem_coe, not_not] at hc
        simp [hc] at hn
    rw [hcompl]
    linarith [hsplit]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun N => Real.sqrt_sq (norm_nonneg _)

lemma tendsto_formNormSq_sub_hTrunc (ha : 0 < a) {u : 𝓗} (hu : u ∈ formDomain ha) :
    Tendsto (fun N => formNormSq ha (u - hTrunc ha u N)) atTop (𝓝 0) := by
  have hsum := hu.hasSum.tendsto_sum_nat
  have hsub : Tendsto (fun N =>
      (∑' n : ℕ, 2 * a * (n : ℝ) * ‖((hermiteBasis ha).repr u : ℕ → ℂ) n‖ ^ 2) -
        ∑ n ∈ Finset.range N, 2 * a * (n : ℝ) * ‖((hermiteBasis ha).repr u : ℕ → ℂ) n‖ ^ 2)
      atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := ∑' n : ℕ,
      2 * a * (n : ℝ) * ‖((hermiteBasis ha).repr u : ℕ → ℂ) n‖ ^ 2)).sub hsum
    rwa [sub_self] at h1
  refine hsub.congr fun N => ?_
  unfold formNormSq
  have hterm : ∀ n : ℕ,
      2 * a * (n : ℝ) * ‖((hermiteBasis ha).repr (u - hTrunc ha u N) : ℕ → ℂ) n‖ ^ 2 =
        if n ∈ Finset.range N then 0
        else 2 * a * (n : ℝ) * ‖((hermiteBasis ha).repr u : ℕ → ℂ) n‖ ^ 2 := by
    intro n
    simp only [map_sub, lp.coeFn_sub, Pi.sub_apply, repr_hTrunc]
    split_ifs <;> simp
  simp_rw [hterm]
  have hsplit := hu.sum_add_tsum_compl (s := Finset.range N)
  have hcompl : ∑' n : ℕ, (if n ∈ Finset.range N then (0 : ℝ) else
      2 * a * (n : ℝ) * ‖((hermiteBasis ha).repr u : ℕ → ℂ) n‖ ^ 2) =
      ∑' n : ((Finset.range N : Set ℕ)ᶜ : Set ℕ),
        2 * a * ((n : ℕ) : ℝ) * ‖((hermiteBasis ha).repr u : ℕ → ℂ) (n : ℕ)‖ ^ 2 := by
    rw [← tsum_subtype_eq_of_support_subset (s := ((Finset.range N : Set ℕ)ᶜ))]
    · congr 1; funext ⟨n, hn⟩; simp [Finset.mem_coe.not.mp hn]
    · intro n hn; simp only [Function.mem_support, ne_eq] at hn
      by_contra hc; simp only [Set.mem_compl_iff, Finset.mem_coe, not_not] at hc
      simp [hc] at hn
  rw [hcompl]
  linarith [hsplit]

/-- Explicit `ouRep` fourth-power bound from `conjRep_pow_four_le_form`. -/
lemma norm_ouRep_pow_four_le (ha : 0 < a) {u : 𝓗} (hu : u ∈ formDomain ha) {x : ℝ} (hx : 0 ≤ x) :
    ‖ouRep ha u x‖ ^ 4 ≤
      Real.exp (a * x ^ 2) * (4 * ‖u‖ ^ 2 * (formNormSq ha u + a / 2 * ‖u‖ ^ 2)) := by
  have h := conjRep_pow_four_le_form ha hu hx
  have hconj : ‖conjRep ha u x‖ = Real.exp (-(a * x ^ 2) / 4) * ‖ouRep ha u x‖ := by
    rw [conjRep, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [hconj, mul_pow, ← Real.exp_nat_mul] at h
  have hexp : Real.exp ((4 : ℕ) * (-(a * x ^ 2) / 4)) * Real.exp (a * x ^ 2) = 1 := by
    rw [← Real.exp_add]; push_cast; ring_nf; exact Real.exp_zero
  have := mul_le_mul_of_nonneg_left h (Real.exp_pos (a * x ^ 2)).le
  calc ‖ouRep ha u x‖ ^ 4
      = (Real.exp ((4 : ℕ) * (-(a * x ^ 2) / 4)) * Real.exp (a * x ^ 2)) * ‖ouRep ha u x‖ ^ 4 := by
          rw [hexp, one_mul]
    _ = Real.exp (a * x ^ 2) * (Real.exp ((4 : ℕ) * (-(a * x ^ 2) / 4)) * ‖ouRep ha u x‖ ^ 4) := by
          ring
    _ ≤ Real.exp (a * x ^ 2) * (4 * ‖u‖ ^ 2 * (formNormSq ha u + a / 2 * ‖u‖ ^ 2)) := this

/-! ### Section 2: Holomorphy and maximum modulus of `w ↦ ouRep ha (frameBreg w Y) x` -/

lemma hermOp_bregLD_form (ha : 0 < a) (ν μ : ℝ) (w : ℂ) {Y : 𝓗} (hY : Y ∈ formDomain ha) :
    hermOp ha (bregLD ha ν μ w) Y ∈ formDomain ha := by
  have hb := form_coeff_bound (c := ((hermiteBasis ha).repr Y : ℕ → ℂ))
    (α := bregDiagD a μ w) (β := bregShiftD a ν w) ha.le (by positivity)
    (fun m _ => bregDiagD_le ha μ w m) (fun m _ => bregShiftD_le ha ν w m) hY
  have e : (fun m : ℕ => 2 * a * (m : ℝ) *
      ‖((hermiteBasis ha).repr (hermOp ha (bregLD ha ν μ w) Y) : ℕ → ℂ) m‖ ^ 2) =
      fun m : ℕ => 2 * a * (m : ℝ) *
        ‖bregDiagD a μ w m * ((hermiteBasis ha).repr Y : ℕ → ℂ) m +
          bregShiftD a ν w m * ((hermiteBasis ha).repr Y : ℕ → ℂ) (m + 1)‖ ^ 2 := by
    funext m
    rw [repr_hermOp]
    simp only [bregLD, FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.comp_apply,
      lp.coeFn_add, lpDiag_apply, lpShift_apply]
  show Summable _
  rw [e]
  exact hb.1

/-- Second-order form-domain remainder of `z ↦ frameBreg ha ν μ z Y` on `|z|, |w| ≤ a/2`. -/
lemma frameBreg_remainder_form (ha : 0 < a) (ν μ : ℝ) {z w : ℂ} (hz : ‖z‖ ≤ a / 2)
    (hw : ‖w‖ ≤ a / 2) {Y : 𝓗} (hY : Y ∈ formDomain ha) :
    let R := frameBreg ha ν μ z Y - frameBreg ha ν μ w Y -
      (z - w) • hermOp ha (bregLD ha ν μ w) Y
    R ∈ formDomain ha ∧
      ‖R‖ ≤ (|μ| / a ^ 3 + 4 * |1 - ν| / a ^ 2) * ‖z - w‖ ^ 2 * ‖Y‖ ∧
      formNormSq ha R ≤
        2 * ((|μ| / a ^ 3) ^ 2 + (4 * |1 - ν| / a ^ 2) ^ 2) * ‖z - w‖ ^ 4 * formNormSq ha Y := by
  intro R
  have hz' : ¬ (a / 2 < ‖z‖) := not_lt.mpr hz
  have hw' : ¬ (a / 2 < ‖w‖) := not_lt.mpr hw
  set eD : ℕ → ℂ := fun n => if n = 0 then 0 else
    -(μ * (z - w) ^ 2 * resCoeff a w n ^ 2 * resCoeff a z n) with heD
  set eS : ℕ → ℂ := fun n => if n = 0 then 0 else
    (((1 - ν) * a : ℝ) : ℂ) * ((√((2 * n + 2) * (2 * n + 1)) : ℝ) : ℂ) * (z - w) ^ 2 *
      resCoeff a w n ^ 2 * resCoeff a z n with heS
  have hr3 : ∀ n : ℕ, 1 ≤ n → ‖resCoeff a w n‖ ^ 2 * ‖resCoeff a z n‖ ≤ ((a * n)⁻¹) ^ 3 := by
    intro n hn
    have h1 := resCoeff_le_small ha hw hn
    have h2 := resCoeff_le_small ha hz hn
    calc ‖resCoeff a w n‖ ^ 2 * ‖resCoeff a z n‖ ≤ ((a * n)⁻¹) ^ 2 * (a * n)⁻¹ :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 2) h2 (norm_nonneg _) (by positivity)
      _ = ((a * n)⁻¹) ^ 3 := by ring
  have heD_le : ∀ n, ‖eD n‖ ≤ |μ| / a ^ 3 * ‖z - w‖ ^ 2 := by
    intro n
    simp only [heD]
    split_ifs with hn
    · rw [norm_zero]; positivity
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      have h3 := hr3 n hn1
      have h4 : ((a * n)⁻¹) ^ 3 ≤ (a ^ 3)⁻¹ := by
        rw [inv_pow]; exact inv_anti₀ (by positivity) (pow_le_pow_left₀ ha.le (by nlinarith) 3)
      rw [norm_neg, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real,
        Real.norm_eq_abs]
      calc |μ| * ‖z - w‖ ^ 2 * ‖resCoeff a w n‖ ^ 2 * ‖resCoeff a z n‖ =
          |μ| * ‖z - w‖ ^ 2 * (‖resCoeff a w n‖ ^ 2 * ‖resCoeff a z n‖) := by ring
        _ ≤ |μ| * ‖z - w‖ ^ 2 * (a ^ 3)⁻¹ :=
            mul_le_mul_of_nonneg_left (h3.trans h4) (by positivity)
        _ = |μ| / a ^ 3 * ‖z - w‖ ^ 2 := by ring
  have heS_le : ∀ n, ‖eS n‖ ≤ 4 * |1 - ν| / a ^ 2 * ‖z - w‖ ^ 2 := by
    intro n
    simp only [heS]
    split_ifs with hn
    · rw [norm_zero]; positivity
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      have h3 := hr3 n hn1
      have hs := sqrt_shift_le n
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos ha,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      have h5 : a * (√((2 * (n : ℝ) + 2) * (2 * n + 1)) *
          (‖resCoeff a w n‖ ^ 2 * ‖resCoeff a z n‖)) ≤ 4 / a ^ 2 := by
        calc a * (√((2 * (n : ℝ) + 2) * (2 * n + 1)) *
              (‖resCoeff a w n‖ ^ 2 * ‖resCoeff a z n‖)) ≤
            a * ((2 * n + 2) * ((a * n)⁻¹) ^ 3) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hs h3 (by positivity) (by positivity)) ha.le
          _ = (2 * n + 2) / (a ^ 2 * n ^ 3) := by field_simp
          _ ≤ 4 / a ^ 2 := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
              have hn3 : (n : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith
              nlinarith
      calc |1 - ν| * a * √((2 * (n : ℝ) + 2) * (2 * n + 1)) * ‖z - w‖ ^ 2 *
            ‖resCoeff a w n‖ ^ 2 * ‖resCoeff a z n‖ =
          |1 - ν| * ‖z - w‖ ^ 2 * (a * (√((2 * (n : ℝ) + 2) * (2 * n + 1)) *
            (‖resCoeff a w n‖ ^ 2 * ‖resCoeff a z n‖))) := by ring
        _ ≤ |1 - ν| * ‖z - w‖ ^ 2 * (4 / a ^ 2) := mul_le_mul_of_nonneg_left h5 (by positivity)
        _ = 4 * |1 - ν| / a ^ 2 * ‖z - w‖ ^ 2 := by ring
  have hdiff : ∀ n : ℕ, 1 ≤ n → resCoeff a z n - resCoeff a w n =
      -((z - w) * resCoeff a z n * resCoeff a w n) := by
    intro n hn
    have h1 := resCoeff_mul_small ha hz hn
    have h2 := resCoeff_mul_small ha hw hn
    linear_combination resCoeff a w n * h1 - resCoeff a z n * h2
  have hrepr : ∀ m : ℕ, ((hermiteBasis ha).repr R : ℕ → ℂ) m =
      eD m * ((hermiteBasis ha).repr Y : ℕ → ℂ) m +
        eS m * ((hermiteBasis ha).repr Y : ℕ → ℂ) (m + 1) := by
    intro m
    simp only [R, map_sub, map_smul, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, repr_frameBreg, repr_hermOp]
    simp only [bregLD, FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.comp_apply,
      lp.coeFn_add, lpDiag_apply, lpShift_apply]
    simp only [heD, heS, bregDiag, bregDiagD, bregShift, bregShiftD, dilShift, hz', hw', or_false]
    split_ifs with hm
    · ring
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      have h3 := hdiff m hm1
      linear_combination
        (-((μ : ℂ) * ((hermiteBasis ha).repr Y : ℕ → ℂ) m) +
          (((1 - ν) * a : ℝ) : ℂ) * ((√((2 * m + 2) * (2 * m + 1)) : ℝ) : ℂ) *
            ((hermiteBasis ha).repr Y : ℕ → ℂ) (m + 1)) *
        (h3 - (z - w) * resCoeff a w m * h3)
  have hform := form_coeff_bound (c := ((hermiteBasis ha).repr Y : ℕ → ℂ))
    (α := eD) (β := eS) ha.le (by positivity) (fun m _ => heD_le m) (fun m _ => heS_le m) hY
  have hnormR : ‖R‖ ≤ (|μ| / a ^ 3 + 4 * |1 - ν| / a ^ 2) * ‖z - w‖ ^ 2 * ‖Y‖ := by
    have h1 : R = hermOp ha (bregL ha ν μ z - bregL ha ν μ w - (z - w) • bregLD ha ν μ w) Y := by
      simp only [R, frameBreg, hermOp_apply, FunLike.coe_sub, FunLike.coe_smul,
        Pi.sub_apply, Pi.smul_apply, map_sub, map_smul]
    rw [h1]
    calc ‖hermOp ha (bregL ha ν μ z - bregL ha ν μ w - (z - w) • bregLD ha ν μ w) Y‖
        ≤ ‖hermOp ha (bregL ha ν μ z - bregL ha ν μ w - (z - w) • bregLD ha ν μ w)‖ * ‖Y‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖bregL ha ν μ z - bregL ha ν μ w - (z - w) • bregLD ha ν μ w‖ * ‖Y‖ :=
          mul_le_mul_of_nonneg_right (norm_hermOp_le ha _) (norm_nonneg _)
      _ ≤ ((|μ| / a ^ 3 + 4 * |1 - ν| / a ^ 2) * ‖z - w‖ ^ 2) * ‖Y‖ :=
          mul_le_mul_of_nonneg_right (bregL_remainder ha ν μ hz hw) (norm_nonneg _)
  have he : (fun m : ℕ => 2 * a * (m : ℝ) * ‖((hermiteBasis ha).repr R : ℕ → ℂ) m‖ ^ 2) =
      fun m : ℕ => 2 * a * (m : ℝ) *
        ‖eD m * ((hermiteBasis ha).repr Y : ℕ → ℂ) m +
          eS m * ((hermiteBasis ha).repr Y : ℕ → ℂ) (m + 1)‖ ^ 2 := by
    funext m; rw [hrepr m]
  refine ⟨?_, hnormR, ?_⟩
  · show Summable _; rw [he]; exact hform.1
  · unfold formNormSq
    rw [he]
    refine hform.2.trans (le_of_eq ?_)
    ring

/-- For every `Y ∈ formDomain ha` and `x ≥ 0`, `w ↦ ouRep ha (frameBreg ha ν μ w Y) x` is
complex differentiable on `ball 0 (a / 2)`. -/
theorem hasDerivAt_ouRep_frameBreg {ν μ : ℝ} (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (hμ0 : 0 ≤ μ) (hμa : μ ≤ a) {Y : 𝓗} (hY : Y ∈ formDomain ha) {x : ℝ} (hx : 0 ≤ x)
    {w : ℂ} (hw : ‖w‖ < a / 2) :
    HasDerivAt (fun z => ouRep ha (frameBreg ha ν μ z Y) x)
      (ouRep ha (hermOp ha (bregLD ha ν μ w) Y) x) w := by
  rw [hasDerivAt_iff_isLittleO]
  have hmem : Metric.ball (0 : ℂ) (a / 2) ∈ 𝓝 w :=
    Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; exact hw)
  set C₁ : ℝ := |μ| / a ^ 3 + 4 * |1 - ν| / a ^ 2
  set C₂ : ℝ := 2 * ((|μ| / a ^ 3) ^ 2 + (4 * |1 - ν| / a ^ 2) ^ 2)
  set K : ℝ := Real.exp (a * x ^ 2 / 4) *
    (4 * (C₁ * ‖Y‖) ^ 2 * (C₂ * formNormSq ha Y + a / 2 * (C₁ * ‖Y‖) ^ 2)) ^ ((1 : ℝ) / 4)
  have hD : hermOp ha (bregLD ha ν μ w) Y ∈ formDomain ha := hermOp_bregLD_form ha ν μ w hY
  have hO : (fun z => ouRep ha (frameBreg ha ν μ z Y) x - ouRep ha (frameBreg ha ν μ w Y) x -
      (z - w) * ouRep ha (hermOp ha (bregLD ha ν μ w) Y) x) =O[𝓝 w] (fun z => ‖z - w‖ ^ 2) := by
    refine IsBigO.of_bound K ?_
    filter_upwards [hmem] with z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    set R := frameBreg ha ν μ z Y - frameBreg ha ν μ w Y -
      (z - w) • hermOp ha (bregLD ha ν μ w) Y
    have hBz : frameBreg ha ν μ z Y ∈ formDomain ha :=
      (frameBreg_form_bound ha hν1 hν2 hμ0 hμa z hY).1
    have hBw : frameBreg ha ν μ w Y ∈ formDomain ha :=
      (frameBreg_form_bound ha hν1 hν2 hμ0 hμa w hY).1
    have hsub : frameBreg ha ν μ z Y - frameBreg ha ν μ w Y ∈ formDomain ha :=
      sub_mem_formDomain ha hBz hBw
    have hsm : (z - w) • hermOp ha (bregLD ha ν μ w) Y ∈ formDomain ha :=
      smul_mem_formDomain ha (z - w) hD
    obtain ⟨hRm, hRn, hRf⟩ := frameBreg_remainder_form ha ν μ hz.le hw.le hY
    have hrep : ouRep ha (frameBreg ha ν μ z Y) x - ouRep ha (frameBreg ha ν μ w Y) x -
        (z - w) * ouRep ha (hermOp ha (bregLD ha ν μ w) Y) x = ouRep ha R x := by
      rw [ouRep_sub_of_mem ha hsub hsm hRm hx, ouRep_sub_of_mem ha hBz hBw hsub hx,
        ouRep_smul_of_mem ha (z - w) hD hsm hx]
    rw [hrep, norm_pow, norm_norm]
    have h4 := norm_ouRep_pow_four_le ha hRm hx
    have hB0 : 0 ≤ 4 * (C₁ * ‖Y‖) ^ 2 * (C₂ * formNormSq ha Y + a / 2 * (C₁ * ‖Y‖) ^ 2) := by
      have := formNormSq_nonneg' ha Y; positivity
    have h4' : ‖ouRep ha R x‖ ^ 4 ≤ (K * ‖z - w‖ ^ 2) ^ 4 := by
      have hK4 : K ^ 4 = Real.exp (a * x ^ 2) *
          (4 * (C₁ * ‖Y‖) ^ 2 * (C₂ * formNormSq ha Y + a / 2 * (C₁ * ‖Y‖) ^ 2)) := by
        dsimp only [K]
        rw [mul_pow, ← Real.exp_nat_mul, ← Real.rpow_natCast _ 4, ← Real.rpow_mul hB0]
        congr 1
        · congr 1; push_cast; ring
        · norm_num
      rw [mul_pow, hK4]
      refine h4.trans ?_
      have hRn2 : ‖R‖ ^ 2 ≤ (C₁ * ‖Y‖) ^ 2 * ‖z - w‖ ^ 4 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg R) hRn 2
        refine h1.trans (le_of_eq ?_); ring
      have hRf' : formNormSq ha R + a / 2 * ‖R‖ ^ 2 ≤
          (C₂ * formNormSq ha Y + a / 2 * (C₁ * ‖Y‖) ^ 2) * ‖z - w‖ ^ 4 := by
        have : a / 2 * ‖R‖ ^ 2 ≤ a / 2 * ((C₁ * ‖Y‖) ^ 2 * ‖z - w‖ ^ 4) :=
          mul_le_mul_of_nonneg_left hRn2 (by positivity)
        have hRf'' : formNormSq ha R ≤ C₂ * formNormSq ha Y * ‖z - w‖ ^ 4 := by
          linarith [hRf]
        linarith
      have h0 : 0 ≤ formNormSq ha R + a / 2 * ‖R‖ ^ 2 := by
        have := formNormSq_nonneg' ha R; positivity
      have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hRn2 (by norm_num : (0 : ℝ) ≤ 4)) hRf'
        h0 (by positivity)
      calc Real.exp (a * x ^ 2) * (4 * ‖R‖ ^ 2 * (formNormSq ha R + a / 2 * ‖R‖ ^ 2))
          ≤ Real.exp (a * x ^ 2) *
              (4 * ((C₁ * ‖Y‖) ^ 2 * ‖z - w‖ ^ 4) *
                ((C₂ * formNormSq ha Y + a / 2 * (C₁ * ‖Y‖) ^ 2) * ‖z - w‖ ^ 4)) :=
            mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le
        _ = Real.exp (a * x ^ 2) *
              (4 * (C₁ * ‖Y‖) ^ 2 * (C₂ * formNormSq ha Y + a / 2 * (C₁ * ‖Y‖) ^ 2)) *
              (‖z - w‖ ^ 2) ^ 4 := by ring
    exact le_of_pow_le_pow_left₀ (by norm_num) (by dsimp only [K]; positivity) h4'
  have hsmul : (fun z => ouRep ha (frameBreg ha ν μ z Y) x - ouRep ha (frameBreg ha ν μ w Y) x -
      (z - w) • ouRep ha (hermOp ha (bregLD ha ν μ w) Y) x) =O[𝓝 w] (fun z => ‖z - w‖ ^ 2) := by
    simpa [smul_eq_mul] using hO
  exact hsmul.trans_isLittleO (isLittleO_pow_sub_sub w one_lt_two)

/-- **Maximum modulus for `ouRep ha (frameBreg ha ν μ z Y) x`** on `closedBall 0 (a / 32)`:
for `‖z‖ ≤ a / 32`, `|ouRep (B_z^{reg} Y) x| ≤ sup_{|w| = a / 32} |ouRep (B_w^{reg} Y) x|`. -/
theorem norm_ouRep_frameBreg_le_sphere {ν μ : ℝ} (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (hμ0 : 0 ≤ μ) (hμa : μ ≤ a) {Y : 𝓗} (hY : Y ∈ formDomain ha) {x : ℝ} (hx : 0 ≤ x)
    {M : ℝ} (hM : ∀ w : ℂ, ‖w‖ = a / 32 → ‖ouRep ha (frameBreg ha ν μ w Y) x‖ ≤ M)
    {z : ℂ} (hz : ‖z‖ ≤ a / 32) :
    ‖ouRep ha (frameBreg ha ν μ z Y) x‖ ≤ M := by
  have hdiff : DifferentiableOn ℂ (fun w => ouRep ha (frameBreg ha ν μ w Y) x)
      (Metric.ball (0 : ℂ) (a / 2)) := fun w hw => by
    rw [Metric.mem_ball, dist_zero_right] at hw
    exact (hasDerivAt_ouRep_frameBreg ha hν1 hν2 hμ0 hμa hY hx hw).differentiableAt.differentiableWithinAt
  have hsub : closedBall (0 : ℂ) (a / 32) ⊆ ball (0 : ℂ) (a / 2) :=
    closedBall_subset_ball (by linarith)
  have hH : DiffContOnCl ℂ (fun w => ouRep ha (frameBreg ha ν μ w Y) x) (ball 0 (a / 32)) := by
    refine ⟨hdiff.mono (ball_subset_ball (by linarith)), ?_⟩
    rw [closure_ball (0 : ℂ) (by positivity)]
    exact (hdiff.continuousOn).mono hsub
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hH (fun ζ hζ => ?_) ?_
  · rw [frontier_ball (0 : ℂ) (by positivity), mem_sphere_zero_iff_norm] at hζ
    exact hM ζ hζ
  · rw [closure_ball (0 : ℂ) (by positivity), mem_closedBall_zero_iff]
    exact hz

/-! ### Section 3: Physical Kummer frame kernel identity on `‖w‖ = a / 32` -/

section KummerBridge

/-- Any real polynomial `p` evaluated at `c * y` satisfies `|p.eval (c * y)| ≤ C * (1 + y)^d`
for `y ≥ 0`, hence `y ↦ y^j * p.eval (c * y)` lies in `L²(ouMeasure a)`. -/
private lemma memLp_poly_ouMeasure (ha : 0 < a) (p : Polynomial ℝ) (c : ℝ) (hc : 0 ≤ c) :
    MemLp (fun y : ℝ => Polynomial.eval (c * y) p) 2 (ouMeasure a) := by
  have hcont : Continuous (fun y : ℝ => Polynomial.eval (c * y) p) :=
    p.continuous.comp (continuous_const.mul continuous_id)
  have hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 0 ≤ y →
      |Polynomial.eval (c * y) p| ≤ C * (1 + y) ^ p.natDegree := by
    refine ⟨∑ i ∈ p.support, |p.coeff i| * (max 1 c) ^ i,
      Finset.sum_nonneg fun i _ => by positivity, fun y hy => ?_⟩
    rw [Polynomial.eval_eq_sum, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    have hid : i ≤ p.natDegree := Polynomial.le_natDegree_of_mem_supp i hi
    rw [abs_mul, abs_pow, abs_of_nonneg (mul_nonneg hc hy), mul_pow]
    have hc1 : c ^ i ≤ (max 1 c) ^ i := pow_le_pow_left₀ hc (le_max_right 1 c) i
    have hy1 : y ^ i ≤ (1 + y) ^ p.natDegree :=
      (pow_le_pow_left₀ hy (by linarith) i).trans (pow_le_pow_right₀ (by linarith) hid)
    have hmul : c ^ i * y ^ i ≤ (max 1 c) ^ i * (1 + y) ^ p.natDegree :=
      mul_le_mul hc1 hy1 (pow_nonneg hy i) (by positivity)
    calc |p.coeff i| * (c ^ i * y ^ i) ≤ |p.coeff i| * ((max 1 c) ^ i * (1 + y) ^ p.natDegree) :=
          mul_le_mul_of_nonneg_left hmul (abs_nonneg _)
      _ = |p.coeff i| * (max 1 c) ^ i * (1 + y) ^ p.natDegree := by ring
  obtain ⟨C, hC0, hC⟩ := hbound
  refine (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr ?_
  refine integrable_ouMeasure_of_ouW_mul (fun _ => sq_nonneg _) ?_
  have hdom := (integrableOn_poly_exp_sq (2 * p.natDegree) (c := a / 2) (by positivity)).const_mul (C ^ 2)
  refine hdom.mono' ((continuous_ouW a).mul (hcont.norm.pow 2)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hy0 : 0 ≤ y := le_of_lt hy
  rw [Real.norm_of_nonneg (mul_nonneg (ouW_pos a y).le (sq_nonneg _)), Real.norm_eq_abs]
  have hsq : |Polynomial.eval (c * y) p| ^ 2 ≤ C ^ 2 * (1 + y) ^ (2 * p.natDegree) := by
    calc |Polynomial.eval (c * y) p| ^ 2 ≤ (C * (1 + y) ^ p.natDegree) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (hC y hy0) 2
      _ = C ^ 2 * ((1 + y) ^ p.natDegree) ^ 2 := by ring
      _ = C ^ 2 * (1 + y) ^ (2 * p.natDegree) := by rw [← pow_mul, mul_comm p.natDegree 2]
  have he : ouW a y = Real.exp (-(a / 2 * y ^ 2)) := by unfold ouW; congr 1; ring
  rw [he]
  calc Real.exp (-(a / 2 * y ^ 2)) * |Polynomial.eval (c * y) p| ^ 2
      ≤ Real.exp (-(a / 2 * y ^ 2)) * (C ^ 2 * (1 + y) ^ (2 * p.natDegree)) :=
        mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le
    _ = C ^ 2 * ((1 + y) ^ (2 * p.natDegree) * Real.exp (-(a / 2 * y ^ 2))) := by ring

private lemma memLp_hermFun_real (ha : 0 < a) (n : ℕ) :
    MemLp (hermFun a n) 2 (ouMeasure a) := by
  have hp := memLp_poly_ouMeasure ha ((Polynomial.hermite (2 * n)).map (Int.castRingHom ℝ))
    (Real.sqrt a) (Real.sqrt_nonneg a)
  have hmul := hp.const_mul (hermC a n)⁻¹
  refine hmul.ae_eq (Eventually.of_forall fun y => ?_)
  simp only [hermFun, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, div_eq_inv_mul]
  rfl

private lemma memLp_x_mul_hermFun_real (ha : 0 < a) (n : ℕ) :
    MemLp (fun y : ℝ => y * hermFun a n y) 2 (ouMeasure a) := by
  have hp := memLp_poly_ouMeasure ha
    (Polynomial.X * (Polynomial.hermite (2 * n)).map (algebraMap ℤ ℝ))
    (Real.sqrt a) (Real.sqrt_nonneg a)
  have hmul := hp.const_mul ((Real.sqrt a * hermC a n)⁻¹)
  refine hmul.ae_eq (Eventually.of_forall fun y => ?_)
  have hsq : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hCne : hermC a n ≠ 0 := (hermC_pos ha n).ne'
  simp only [Polynomial.eval_mul, Polynomial.eval_X, hermFun, Polynomial.aeval_def,
    Polynomial.eval₂_eq_eval_map]
  field_simp

/-- Polynomial-times-Gaussian integrability on `(x, ∞)` for `recY` / `recY1` times Hermite
polynomials. -/
private lemma integrableOn_gauss_recY_mul_poly {w : ℂ} {x : ℝ}
    (ha : 0 < a) (ha800 : 800 ≤ a) (haB : 128 * (2 * (1 / 64 : ℝ) + 1) ≤ a)
    (haC : 2 * (528 + 4 * (2 * (1 / 64 : ℝ) + 1) ^ 2 + 40 * (2 * (1 / 64 : ℝ) + 1)) ≤ a)
    (hw : ‖w‖ = (1 / 32 : ℝ) * a) (hx : 1 / 2 ≤ x) {p : ℝ → ℝ} (_hp : Continuous p)
    (hpL : MemLp p 2 (ouMeasure a)) :
    IntegrableOn (fun y => (KummerFrame.gaussWeight a y : ℂ) *
      KummerFrame.recY a (w / (2 * (a : ℂ))) y * (p y : ℂ)) (Ioi x) ∧
    IntegrableOn (fun y => (KummerFrame.gaussWeight a y : ℂ) *
      KummerFrame.recY1 a (w / (2 * (a : ℂ))) y * (p y : ℂ)) (Ioi x) ∧
    IntegrableOn (fun y => (KummerFrame.gaussWeight a y : ℂ) *
      ((y : ℂ) * KummerFrame.recY a (w / (2 * (a : ℂ))) y) * (p y : ℂ)) (Ioi x) ∧
    IntegrableOn (fun y => (KummerFrame.gaussWeight a y : ℂ) *
      ((y : ℂ) * KummerFrame.recY1 a (w / (2 * (a : ℂ))) y) * (p y : ℂ)) (Ioi x) := by
  set b : ℂ := w / (2 * (a : ℂ)) with hbd
  have hbn : ‖b‖ = 1 / 64 := by
    rw [hbd, norm_div, norm_mul, hw, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
    norm_num; field_simp; norm_num
  have hbre : |b.re| ≤ 1 / 64 := (Complex.abs_re_le_norm b).trans hbn.le
  have hYmag := KummerFrame.recY_magnitude (a := a) (B := 1 / 64) hbn.le ha800 haB haC
  have hYlog := KummerFrame.recY_logDeriv_asymp (a := a) (B := 1 / 64) hbn.le ha800 haB
  have hrecY_le : ∀ y, 1 / 2 ≤ y → ‖KummerFrame.recY a b y‖ ≤ Real.exp 1 * a * (1 + y) := by
    intro y hy
    have h1 := (hYmag y hy).2
    have hpos : 0 < a * y ^ 2 / 2 := by positivity
    have hpow : (a * y ^ 2 / 2) ^ (-b.re) ≤ a * (1 + y) := by
      rcases le_or_gt 0 (-b.re) with hnn | hneg
      · have hle : a * y ^ 2 / 2 ≤ a * (1 + y) ^ 2 := by nlinarith
        have h1' : (a * y ^ 2 / 2) ^ (-b.re) ≤ (a * (1 + y) ^ 2) ^ (-b.re) :=
          Real.rpow_le_rpow hpos.le hle hnn
        have hge1 : 1 ≤ a * (1 + y) ^ 2 := by nlinarith
        have h2' : (a * (1 + y) ^ 2) ^ (-b.re) ≤ (a * (1 + y) ^ 2) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le hge1 (by linarith [(abs_le.mp hbre).1])
        have h3' : (a * (1 + y) ^ 2) ^ ((1 : ℝ) / 2) ≤ a * (1 + y) := by
          rw [← Real.sqrt_eq_rpow, Real.sqrt_mul ha.le, Real.sqrt_sq (by linarith)]
          have : Real.sqrt a ≤ a := by rw [Real.sqrt_le_left ha.le]; nlinarith
          nlinarith
        exact h1'.trans (h2'.trans h3')
      · have hge : (1 : ℝ) ≤ a * y ^ 2 / 2 := by nlinarith
        calc (a * y ^ 2 / 2) ^ (-b.re) ≤ (a * y ^ 2 / 2) ^ (0 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hge hneg.le
          _ = 1 := Real.rpow_zero _
          _ ≤ a * (1 + y) := by nlinarith
    exact h1.trans (by
      calc Real.exp 1 * (a * y ^ 2 / 2) ^ (-b.re) ≤ Real.exp 1 * (a * (1 + y)) :=
            mul_le_mul_of_nonneg_left hpow (Real.exp_pos 1).le
        _ = Real.exp 1 * a * (1 + y) := by ring)
  have hrecY1_le : ∀ y, 1 / 2 ≤ y →
      ‖KummerFrame.recY1 a b y‖ ≤ 2000 * (Real.exp 1 * a * (1 + y)) := by
    intro y hy
    have hlog := hYlog y hy
    have hrat : ‖KummerFrame.recY1 a b y / KummerFrame.recY a b y‖ ≤ 2000 := by
      have h1 := hlog.2
      have h2 : ‖2 * b / (y : ℂ)‖ ≤ 1 := by
        rw [norm_div, norm_mul, Complex.norm_ofNat, hbn, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith)]
        rw [div_le_one (by linarith)]; linarith
      have h3 : (528 + 4 * (2 * (1 / 64 : ℝ) + 1) ^ 2 + 40 * (2 * (1 / 64 : ℝ) + 1)) /
          (a * y ^ 3) ≤ 100 := by
        rw [div_le_iff₀ (by positivity)]
        have hy2 : (1 / 4 : ℝ) ≤ y ^ 2 := by nlinarith
        have hy3 : (1 / 8 : ℝ) ≤ y ^ 3 := by nlinarith
        nlinarith
      have hsub := norm_sub_le (KummerFrame.recY1 a b y / KummerFrame.recY a b y + 2 * b / (y : ℂ))
        (2 * b / (y : ℂ))
      rw [add_sub_cancel_right] at hsub
      linarith
    have hmul : KummerFrame.recY1 a b y =
        (KummerFrame.recY1 a b y / KummerFrame.recY a b y) * KummerFrame.recY a b y := by
      rw [div_mul_cancel₀ _ hlog.1]
    rw [hmul, norm_mul]
    exact mul_le_mul hrat (hrecY_le y hy) (norm_nonneg _) (by norm_num)
  have hpoly_int : ∀ (g : ℝ → ℂ) (C : ℝ), 0 ≤ C → Continuous g →
      (∀ y, 1 / 2 ≤ y → ‖g y‖ ≤ C * (1 + y) ^ 2) →
      IntegrableOn (fun y => (KummerFrame.gaussWeight a y : ℂ) * g y * (p y : ℂ)) (Ioi x) := by
    intro g C hC hgc hg
    have hmeas : AEStronglyMeasurable (fun y : ℝ => (Ici (1 / 2 : ℝ)).indicator g y) (ouMeasure a) :=
      hgc.aestronglyMeasurable.indicator measurableSet_Ici
    have hmemG : MemLp (fun y : ℝ => (Ici (1 / 2 : ℝ)).indicator g y) 2 (ouMeasure a) := by
      refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
      refine integrable_ouMeasure_of_ouW_mul (fun _ => sq_nonneg _) ?_
      have hdom := (integrableOn_poly_exp_sq 4 (c := a / 2) (by positivity)).const_mul (C ^ 2)
      refine hdom.mono' ((continuous_ouW a).aestronglyMeasurable.mul
        ((hgc.aestronglyMeasurable.indicator measurableSet_Ici).norm.pow 2)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      rw [Real.norm_of_nonneg (mul_nonneg (ouW_pos a y).le (sq_nonneg _))]
      have he : ouW a y = Real.exp (-(a / 2 * y ^ 2)) := by unfold ouW; congr 1; ring
      rw [he]
      by_cases h12 : y ∈ Ici (1 / 2 : ℝ)
      · simp only [Set.indicator_of_mem h12]
        have hsq : ‖g y‖ ^ 2 ≤ C ^ 2 * (1 + y) ^ 4 := by
          have := pow_le_pow_left₀ (norm_nonneg _) (hg y h12) 2
          linarith [show (C * (1 + y) ^ 2) ^ 2 = C ^ 2 * (1 + y) ^ 4 by ring]
        calc Real.exp (-(a / 2 * y ^ 2)) * ‖g y‖ ^ 2
            ≤ Real.exp (-(a / 2 * y ^ 2)) * (C ^ 2 * (1 + y) ^ 4) :=
              mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le
          _ = C ^ 2 * ((1 + y) ^ 4 * Real.exp (-(a / 2 * y ^ 2))) := by ring
      · simp only [Set.indicator_of_notMem h12, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, mul_zero]
        exact mul_nonneg (sq_nonneg C) (mul_nonneg (pow_nonneg (by linarith [mem_Ioi.mp hy]) 4)
          (Real.exp_pos _).le)
    have hmul : Integrable (fun y : ℝ => (Ici (1 / 2 : ℝ)).indicator g y * (p y : ℂ)) (ouMeasure a) :=
      hmemG.integrable_mul (hpL.ofReal (K := ℂ))
    have hIoi0 : IntegrableOn (fun y : ℝ =>
        (ouW a y : ℂ) * ((Ici (1 / 2 : ℝ)).indicator g y * (p y : ℂ))) (Ioi 0) :=
      integrableOn_ouW_mul_complex ha hmul
    refine (hIoi0.mono_set (Ioi_subset_Ioi (by linarith : (0 : ℝ) ≤ x))).congr_fun
      (fun y hy => ?_) measurableSet_Ioi
    have hy12 : y ∈ Ici (1 / 2 : ℝ) := le_trans hx (le_of_lt hy)
    simp only [Set.indicator_of_mem hy12, KummerFrame.gaussWeight, ouW]
    ring
  have hrecY_cont : Continuous (KummerFrame.recY a b) :=
    continuous_iff_continuousAt.mpr fun y => (KummerFrame.recY_hasDerivAt a b y).continuousAt
  have hrecY1_cont : Continuous (KummerFrame.recY1 a b) :=
    continuous_iff_continuousAt.mpr fun y => (KummerFrame.recY1_hasDerivAt a b y).continuousAt
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hpoly_int (KummerFrame.recY a b) (Real.exp 1 * a) (by positivity) hrecY_cont
      (fun y hy => (hrecY_le y hy).trans (by
        have h1y : 1 + y ≤ (1 + y) ^ 2 := by nlinarith
        calc Real.exp 1 * a * (1 + y) ≤ Real.exp 1 * a * (1 + y) ^ 2 :=
              mul_le_mul_of_nonneg_left h1y (by positivity)))
  · exact hpoly_int (KummerFrame.recY1 a b) (2000 * Real.exp 1 * a) (by positivity) hrecY1_cont
      (fun y hy => (hrecY1_le y hy).trans (by
        have h1y : 1 + y ≤ (1 + y) ^ 2 := by nlinarith
        calc 2000 * (Real.exp 1 * a * (1 + y)) = 2000 * Real.exp 1 * a * (1 + y) := by ring
          _ ≤ 2000 * Real.exp 1 * a * (1 + y) ^ 2 :=
              mul_le_mul_of_nonneg_left h1y (by positivity)))
  · exact hpoly_int (fun y => (y : ℂ) * KummerFrame.recY a b y) (Real.exp 1 * a) (by positivity)
      (Complex.continuous_ofReal.mul hrecY_cont) (fun y hy => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
        have h1 := hrecY_le y hy
        calc y * ‖KummerFrame.recY a b y‖ ≤ (1 + y) * (Real.exp 1 * a * (1 + y)) :=
              mul_le_mul (by linarith) h1 (norm_nonneg _) (by linarith)
          _ = Real.exp 1 * a * (1 + y) ^ 2 := by ring)
  · exact hpoly_int (fun y => (y : ℂ) * KummerFrame.recY1 a b y) (2000 * Real.exp 1 * a)
      (by positivity) (Complex.continuous_ofReal.mul hrecY1_cont) (fun y hy => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
        have h1 := hrecY1_le y hy
        calc y * ‖KummerFrame.recY1 a b y‖ ≤ (1 + y) * (2000 * (Real.exp 1 * a * (1 + y))) :=
              mul_le_mul (by linarith) h1 (norm_nonneg _) (by linarith)
          _ = 2000 * Real.exp 1 * a * (1 + y) ^ 2 := by ring)

/-- **Physical Green's function action on every Hermite polynomial**: for `‖w‖ = (1 / 32) * a`,
`x ∈ [3/4, 5/4]`, and `wronskian a (w / (2a)) 1 ≠ 0`,
`∫_0^∞ physGamma a w x y * hermFun a n y dy = resCoeff a w n * hermFun a n x`. -/
theorem physGamma_hermFun_integral {w : ℂ} {x : ℝ}
    (ha : 0 < a) (ha800 : 800 ≤ a) (haB : 128 * (2 * (1 / 64 : ℝ) + 1) ≤ a)
    (haC : 2 * (528 + 4 * (2 * (1 / 64 : ℝ) + 1) ^ 2 + 40 * (2 * (1 / 64 : ℝ) + 1)) ≤ a)
    (hw : ‖w‖ = (1 / 32 : ℝ) * a)
    (hW : KummerFrame.wronskian a (w / (2 * (a : ℂ))) 1 ≠ 0)
    (hx : x ∈ Icc (3 / 4 : ℝ) (5 / 4)) (n : ℕ) :
    IntegrableOn (fun y => KummerFrame.physGamma a w x y * (hermFun a n y : ℂ)) (Ioi 0) ∧
    ∫ y in Ioi 0, KummerFrame.physGamma a w x y * (hermFun a n y : ℂ) =
      resCoeff a w n * (hermFun a n x : ℂ) := by
  set b : ℂ := w / (2 * (a : ℂ)) with hbd
  have ha0c : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have h2ab : 2 * (a : ℂ) * b = w := by rw [hbd]; field_simp
  have hx0 : 0 < x := by linarith [hx.1]
  have hx12 : 1 / 2 ≤ x := by linarith [hx.1]
  have hcont_L : ContinuousOn (fun y => KummerFrame.physGamma a w x y * (hermFun a n y : ℂ))
      (Icc 0 x) := by
    have h1 : Continuous (fun y =>
        -(KummerFrame.recY a b x / KummerFrame.wronskian a b 1) *
          serSol 1 a 0 (2 * (a : ℂ) * b - a) y * (hermFun a n y : ℂ)) :=
      (continuous_const.mul (continuous_iff_continuousAt.mpr fun y =>
        (serSol_hasDerivAt one_pos a (p := 0) (by norm_num) _ y).continuousAt)).mul
        (Complex.continuous_ofReal.comp (continuous_hermFun a n))
    refine h1.continuousOn.congr fun y hy => ?_
    rw [KummerFrame.physGamma_of_le a w hy.2, ← hbd]
  have hi_L : IntegrableOn (fun y => KummerFrame.physGamma a w x y * (hermFun a n y : ℂ))
      (Ioc 0 x) :=
    (hcont_L.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  obtain ⟨hi_R0, hi_R1, -, -⟩ := integrableOn_gauss_recY_mul_poly ha ha800 haB haC hw hx12
    (continuous_hermFun a n) (memLp_hermFun_real ha n)
  obtain ⟨hi_Rd0, -, -, -⟩ := integrableOn_gauss_recY_mul_poly ha ha800 haB haC hw hx12
    (continuous_hermDeriv a n) (memLp_hermDeriv_real ha n)
  have hi_R : IntegrableOn (fun y => KummerFrame.physGamma a w x y * (hermFun a n y : ℂ))
      (Ioi x) := by
    refine IntegrableOn.congr_fun
      (hi_R0.const_mul (-(KummerFrame.evenH a b x / KummerFrame.wronskian a b 1)))
      (fun y hy => ?_) measurableSet_Ioi
    unfold KummerFrame.physGamma
    dsimp only
    rw [min_eq_left (le_of_lt hy), max_eq_right (le_of_lt hy), ← hbd]
    ring
  have hi_all : IntegrableOn (fun y => KummerFrame.physGamma a w x y * (hermFun a n y : ℂ))
      (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi hx0.le]
    exact hi_L.union hi_R
  refine ⟨hi_all, ?_⟩
  set FL : ℝ → ℂ := fun y =>
    -(KummerFrame.recY a b x / KummerFrame.wronskian a b 1) *
      (KummerFrame.gaussWeight a y : ℂ) *
      (KummerFrame.evenH1 a b y * (hermFun a n y : ℂ) -
        KummerFrame.evenH a b y * (hermDeriv a n y : ℂ)) with hFLd
  have hFL_deriv : ∀ y : ℝ, HasDerivAt FL
      ((w + 2 * (a : ℂ) * (n : ℂ)) *
        (-(KummerFrame.recY a b x / KummerFrame.wronskian a b 1) *
          KummerFrame.evenH a b y * (KummerFrame.gaussWeight a y : ℂ) * (hermFun a n y : ℂ))) y := by
    intro y
    have hgw := KummerFrame.hasDerivAt_gaussWeight a y
    have hH := KummerFrame.evenH_hasDerivAt a b y
    have hH1 := KummerFrame.evenH1_hasDerivAt a b y
    have hh := (hasDerivAt_hermFun ha.le n y).ofReal_comp
    have hh1 := (hasDerivAt_hermDeriv ha.le n y).ofReal_comp
    have hprod := (hgw.const_mul (-(KummerFrame.recY a b x / KummerFrame.wronskian a b 1))).mul
      ((hH1.mul hh).sub (hH.mul hh1))
    refine hprod.congr_deriv ?_
    have hHode := KummerFrame.evenH_ode a b y
    have hhode : ((hermDeriv2 a n y : ℝ) : ℂ) - ((a * y : ℝ) : ℂ) * (hermDeriv a n y : ℂ) =
        -(2 * (a : ℂ) * (n : ℂ)) * (hermFun a n y : ℂ) := by
      have := hermFun_ou ha.le n y; exact_mod_cast this
    rw [h2ab] at hHode
    have hH2 : KummerFrame.evenH2 a b y =
        ((a * y : ℝ) : ℂ) * KummerFrame.evenH1 a b y + w * KummerFrame.evenH a b y := by
      linear_combination hHode
    have hh2 : ((hermDeriv2 a n y : ℝ) : ℂ) =
        ((a * y : ℝ) : ℂ) * (hermDeriv a n y : ℂ) -
          2 * (a : ℂ) * (n : ℂ) * (hermFun a n y : ℂ) := by
      linear_combination hhode
    simp only [Pi.sub_apply, Pi.mul_apply]
    rw [hH2, hh2]; push_cast; ring
  have hFL0 : FL 0 = 0 := by simp [hFLd, KummerFrame.evenH1_zero, hermDeriv_at_zero]
  have hint_L : ∫ y in Ioc 0 x, (w + 2 * (a : ℂ) * (n : ℂ)) *
      (KummerFrame.physGamma a w x y * (hermFun a n y : ℂ)) = FL x := by
    rw [← intervalIntegral.integral_of_le hx0.le]
    have hcongr : ∫ y in (0 : ℝ)..x, (w + 2 * (a : ℂ) * (n : ℂ)) *
        (KummerFrame.physGamma a w x y * (hermFun a n y : ℂ)) =
        ∫ y in (0 : ℝ)..x, (w + 2 * (a : ℂ) * (n : ℂ)) *
          (-(KummerFrame.recY a b x / KummerFrame.wronskian a b 1) *
            KummerFrame.evenH a b y * (KummerFrame.gaussWeight a y : ℂ) *
              (hermFun a n y : ℂ)) := by
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [uIcc_of_le hx0.le] at hy
      unfold KummerFrame.physGamma; dsimp only
      rw [min_eq_right hy.2, max_eq_left hy.2, ← hbd]; ring
    have hi_L_fn : IntegrableOn (fun y => (w + 2 * (a : ℂ) * (n : ℂ)) *
        (-(KummerFrame.recY a b x / KummerFrame.wronskian a b 1) *
          KummerFrame.evenH a b y * (KummerFrame.gaussWeight a y : ℂ) *
            (hermFun a n y : ℂ))) (Ioc 0 x) := by
      refine IntegrableOn.congr_fun (hi_L.const_mul (w + 2 * (a : ℂ) * (n : ℂ)))
        (fun y hy => ?_) measurableSet_Ioc
      unfold KummerFrame.physGamma; dsimp only
      rw [min_eq_right hy.2, max_eq_left hy.2, ← hbd]; ring
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hFL_deriv y)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx0.le).mpr hi_L_fn), hFL0, sub_zero]
  set FR : ℝ → ℂ := fun y =>
    -(KummerFrame.evenH a b x / KummerFrame.wronskian a b 1) *
      (KummerFrame.gaussWeight a y : ℂ) *
      (KummerFrame.recY1 a b y * (hermFun a n y : ℂ) -
        KummerFrame.recY a b y * (hermDeriv a n y : ℂ)) with hFRd
  have hFR_deriv : ∀ y ∈ Ioi x, HasDerivAt FR
      ((w + 2 * (a : ℂ) * (n : ℂ)) *
        (KummerFrame.physGamma a w x y * (hermFun a n y : ℂ))) y := by
    intro y hy
    have hgw := KummerFrame.hasDerivAt_gaussWeight a y
    have hY := KummerFrame.recY_hasDerivAt a b y
    have hY1 := KummerFrame.recY1_hasDerivAt a b y
    have hh := (hasDerivAt_hermFun ha.le n y).ofReal_comp
    have hh1 := (hasDerivAt_hermDeriv ha.le n y).ofReal_comp
    have hprod := (hgw.const_mul (-(KummerFrame.evenH a b x / KummerFrame.wronskian a b 1))).mul
      ((hY1.mul hh).sub (hY.mul hh1))
    refine hprod.congr_deriv ?_
    have hYode := KummerFrame.recY_ode a b y
    have hhode : ((hermDeriv2 a n y : ℝ) : ℂ) - ((a * y : ℝ) : ℂ) * (hermDeriv a n y : ℂ) =
        -(2 * (a : ℂ) * (n : ℂ)) * (hermFun a n y : ℂ) := by
      have := hermFun_ou ha.le n y; exact_mod_cast this
    rw [h2ab] at hYode
    have hY2 : KummerFrame.recY2 a b y =
        ((a * y : ℝ) : ℂ) * KummerFrame.recY1 a b y + w * KummerFrame.recY a b y := by
      linear_combination hYode
    have hh2 : ((hermDeriv2 a n y : ℝ) : ℂ) =
        ((a * y : ℝ) : ℂ) * (hermDeriv a n y : ℂ) -
          2 * (a : ℂ) * (n : ℂ) * (hermFun a n y : ℂ) := by
      linear_combination hhode
    unfold KummerFrame.physGamma; dsimp only
    simp only [Pi.sub_apply, Pi.mul_apply]
    rw [min_eq_left (le_of_lt hy), max_eq_right (le_of_lt hy), ← hbd, hY2, hh2]
    push_cast; ring
  have hFR_int : IntegrableOn FR (Ioi x) := by
    have h1 := (hi_R1.sub hi_Rd0).const_mul (-(KummerFrame.evenH a b x / KummerFrame.wronskian a b 1))
    refine IntegrableOn.congr_fun h1 (fun y _ => ?_) measurableSet_Ioi
    simp only [hFRd, Pi.sub_apply]; ring
  have hFR_tendsto : Tendsto FR atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hFR_deriv
      (hi_R.const_mul (w + 2 * (a : ℂ) * (n : ℂ))) hFR_int
  have hFR_cont : ContinuousWithinAt FR (Ici x) x := by
    have h1 : Continuous FR := by
      have hc1 : Continuous (KummerFrame.recY a b) :=
        continuous_iff_continuousAt.mpr fun y => (KummerFrame.recY_hasDerivAt a b y).continuousAt
      have hc2 : Continuous (KummerFrame.recY1 a b) :=
        continuous_iff_continuousAt.mpr fun y => (KummerFrame.recY1_hasDerivAt a b y).continuousAt
      have hc0 : Continuous (fun y => (KummerFrame.gaussWeight a y : ℂ)) :=
        Complex.continuous_ofReal.comp (by unfold KummerFrame.gaussWeight; fun_prop)
      exact (continuous_const.mul hc0).mul
        ((hc2.mul (Complex.continuous_ofReal.comp (continuous_hermFun a n))).sub
          (hc1.mul (Complex.continuous_ofReal.comp (continuous_hermDeriv a n))))
    exact h1.continuousWithinAt
  have hint_R : ∫ y in Ioi x, (w + 2 * (a : ℂ) * (n : ℂ)) *
      (KummerFrame.physGamma a w x y * (hermFun a n y : ℂ)) = -FR x := by
    have := integral_Ioi_of_hasDerivAt_of_tendsto hFR_cont hFR_deriv
      (hi_R.const_mul (w + 2 * (a : ℂ) * (n : ℂ))) hFR_tendsto
    simpa using this
  have hcomb : (w + 2 * (a : ℂ) * (n : ℂ)) *
      ∫ y in Ioi 0, KummerFrame.physGamma a w x y * (hermFun a n y : ℂ) =
      (hermFun a n x : ℂ) := by
    rw [← integral_const_mul, ← Ioc_union_Ioi_eq_Ioi hx0.le,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hi_L.const_mul _) (hi_R.const_mul _), hint_L, hint_R]
    have hWx := KummerFrame.wronskian_const a b x
    simp only [hFLd, hFRd]
    have halg :
        -(KummerFrame.recY a b x / KummerFrame.wronskian a b 1) *
            (KummerFrame.gaussWeight a x : ℂ) *
            (KummerFrame.evenH1 a b x * (hermFun a n x : ℂ) -
              KummerFrame.evenH a b x * (hermDeriv a n x : ℂ)) +
          -(-(KummerFrame.evenH a b x / KummerFrame.wronskian a b 1) *
            (KummerFrame.gaussWeight a x : ℂ) *
            (KummerFrame.recY1 a b x * (hermFun a n x : ℂ) -
              KummerFrame.recY a b x * (hermDeriv a n x : ℂ))) =
        (KummerFrame.wronskian a b x / KummerFrame.wronskian a b 1) * (hermFun a n x : ℂ) := by
      unfold KummerFrame.wronskian; ring
    rw [halg, hWx, div_self hW, one_mul]
  have hwnz : w + 2 * (a : ℂ) * (n : ℂ) ≠ 0 := by
    rcases n with _ | m
    · simp only [Nat.cast_zero, mul_zero, add_zero]
      exact norm_pos_iff.mp (by rw [hw]; positivity)
    · intro h0
      have hre : (w + 2 * (a : ℂ) * ((m + 1 : ℕ) : ℂ)).re = 0 := by rw [h0]; simp
      have hwr : -(a / 32) ≤ w.re := by
        have := (abs_le.mp ((Complex.abs_re_le_norm w).trans hw.le)).1; linarith
      have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
        Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im,
        mul_zero, sub_zero] at hre
      nlinarith
  have hres : resCoeff a w n = (w + 2 * (a : ℂ) * (n : ℂ))⁻¹ := by unfold resCoeff; ring_nf
  rw [hres, eq_inv_mul_iff_mul_eq₀ hwnz]
  exact hcomb

/-- Integration by parts for `y * physGamma a w x y` against `hermFun a n`. -/
private lemma physGamma_ibp_hermFun {w : ℂ} {x : ℝ}
    (ha : 0 < a) (ha800 : 800 ≤ a) (haB : 128 * (2 * (1 / 64 : ℝ) + 1) ≤ a)
    (haC : 2 * (528 + 4 * (2 * (1 / 64 : ℝ) + 1) ^ 2 + 40 * (2 * (1 / 64 : ℝ) + 1)) ≤ a)
    (hw : ‖w‖ = (1 / 32 : ℝ) * a)
    (_hW : KummerFrame.wronskian a (w / (2 * (a : ℂ))) 1 ≠ 0)
    (hx : x ∈ Icc (3 / 4 : ℝ) (5 / 4)) (n : ℕ)
    (hi_dil : IntegrableOn (fun y => KummerFrame.physGamma a w x y *
      ((y : ℂ) * (hermDeriv a n y : ℂ))) (Ioi 0)) :
    IntegrableOn (fun y =>
      deriv (fun t : ℝ => (t : ℂ) * KummerFrame.physGamma a w x t) y * (hermFun a n y : ℂ))
      (Ioi 0) ∧
    ∫ y in Ioi 0,
      deriv (fun t : ℝ => (t : ℂ) * KummerFrame.physGamma a w x t) y * (hermFun a n y : ℂ) =
      -∫ y in Ioi 0, KummerFrame.physGamma a w x y * ((y : ℂ) * (hermDeriv a n y : ℂ)) := by
  set b : ℂ := w / (2 * (a : ℂ)) with hbd
  have hx0 : 0 < x := by linarith [hx.1]
  have hx12 : 1 / 2 ≤ x := by linarith [hx.1]
  set G : ℝ → ℂ := fun y => (y : ℂ) * KummerFrame.physGamma a w x y * (hermFun a n y : ℂ) with hGd
  set dL : ℝ → ℂ := fun y =>
    -(KummerFrame.recY a b x / KummerFrame.wronskian a b 1) *
      (serSol 1 a 0 (2 * (a : ℂ) * b - a) y +
        (y : ℂ) * serSol1 1 a 0 (2 * (a : ℂ) * b - a) y) * (hermFun a n y : ℂ)
  set dR : ℝ → ℂ := fun y =>
    -(KummerFrame.evenH a b x / KummerFrame.wronskian a b 1) *
      (KummerFrame.recG a b y + (y : ℂ) * KummerFrame.recG1 a b y) * (hermFun a n y : ℂ)
  have hdL_cont : Continuous dL := by
    have hS0 : Continuous (serSol 1 a 0 (2 * (a : ℂ) * b - a)) :=
      continuous_iff_continuousAt.mpr fun y =>
        (serSol_hasDerivAt one_pos a (p := 0) (by norm_num) _ y).continuousAt
    have hS1 : Continuous (serSol1 1 a 0 (2 * (a : ℂ) * b - a)) :=
      continuous_iff_continuousAt.mpr fun y =>
        (serSol1_hasDerivAt one_pos a (p := 0) (by norm_num) _ y).continuousAt
    exact (continuous_const.mul (hS0.add (Complex.continuous_ofReal.mul hS1))).mul
      (Complex.continuous_ofReal.comp (continuous_hermFun a n))
  have hdL_int : IntegrableOn dL (Ioc 0 x) :=
    (hdL_cont.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  obtain ⟨hi_R0, -, hi_Ry0, hi_Ry1⟩ := integrableOn_gauss_recY_mul_poly ha ha800 haB haC hw hx12
    (continuous_hermFun a n) (memLp_hermFun_real ha n)
  obtain ⟨-, -, hi_y2, -⟩ := integrableOn_gauss_recY_mul_poly ha ha800 haB haC hw hx12
    (continuous_id.mul (continuous_hermFun a n)) (memLp_x_mul_hermFun_real ha n)
  have hdR_int : IntegrableOn dR (Ioi x) := by
    have hrecG1_eq : ∀ y : ℝ, KummerFrame.recG1 a b y =
        (KummerFrame.gaussWeight a y : ℂ) *
          (KummerFrame.recY1 a b y - ((a * y : ℝ) : ℂ) * KummerFrame.recY a b y) := by
      intro y
      have hd1 := (KummerFrame.recY_hasDerivAt a b y).fun_mul (KummerFrame.hasDerivAt_gaussWeight a y)
      have hd2 := KummerFrame.recG_hasDerivAt a b y
      have heq : (fun t => KummerFrame.recY a b t * (KummerFrame.gaussWeight a t : ℂ)) =
          KummerFrame.recG a b := funext (KummerFrame.recY_mul_gaussWeight a b)
      rw [heq] at hd1
      have huniq := hd1.unique hd2
      push_cast at huniq ⊢
      linear_combination -huniq
    have hcomb := ((hi_R0.add hi_Ry1).sub (hi_y2.const_mul (a : ℂ))).const_mul
      (-(KummerFrame.evenH a b x / KummerFrame.wronskian a b 1))
    refine IntegrableOn.congr_fun hcomb (fun y _ => ?_) measurableSet_Ioi
    simp only [dR, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, id_eq, hrecG1_eq,
      ← KummerFrame.recY_mul_gaussWeight a b y]
    push_cast; ring
  have hderiv_L_ae : ∀ y ∈ Ioo (0 : ℝ) x,
      deriv (fun t : ℝ => (t : ℂ) * KummerFrame.physGamma a w x t) y * (hermFun a n y : ℂ) =
        dL y := fun y hy => by
    rw [(KummerFrame.hasDerivAt_mul_physGamma_of_lt a w hy.2).deriv, ← hbd]
  have hderiv_R_ae : ∀ y ∈ Ioi x,
      deriv (fun t : ℝ => (t : ℂ) * KummerFrame.physGamma a w x t) y * (hermFun a n y : ℂ) =
        dR y := fun y hy => by
    rw [(KummerFrame.hasDerivAt_mul_physGamma_of_gt a w hy).deriv, ← hbd]
  have hi_deriv_L : IntegrableOn (fun y =>
      deriv (fun t : ℝ => (t : ℂ) * KummerFrame.physGamma a w x t) y * (hermFun a n y : ℂ))
      (Ioc 0 x) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    exact (hdL_int.mono_set Ioo_subset_Ioc_self).congr_fun (fun y hy => (hderiv_L_ae y hy).symm)
      measurableSet_Ioo
  have hi_deriv_R : IntegrableOn (fun y =>
      deriv (fun t : ℝ => (t : ℂ) * KummerFrame.physGamma a w x t) y * (hermFun a n y : ℂ))
      (Ioi x) :=
    hdR_int.congr_fun (fun y hy => (hderiv_R_ae y hy).symm) measurableSet_Ioi
  have hi_deriv_all : IntegrableOn (fun y =>
      deriv (fun t : ℝ => (t : ℂ) * KummerFrame.physGamma a w x t) y * (hermFun a n y : ℂ))
      (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi hx0.le]
    exact hi_deriv_L.union hi_deriv_R
  refine ⟨hi_deriv_all, ?_⟩
  have hG_deriv_L : ∀ y ∈ Ioo (0 : ℝ) x,
      HasDerivAt G (dL y + KummerFrame.physGamma a w x y *
        ((y : ℂ) * (hermDeriv a n y : ℂ))) y := fun y hy => by
    have h1 := KummerFrame.hasDerivAt_mul_physGamma_of_lt a w hy.2
    have h2 := (hasDerivAt_hermFun ha.le n y).ofReal_comp
    refine (h1.mul h2).congr_deriv ?_
    simp only [dL, ← hbd]; ring
  have hG_deriv_R : ∀ y ∈ Ioi x,
      HasDerivAt G (dR y + KummerFrame.physGamma a w x y *
        ((y : ℂ) * (hermDeriv a n y : ℂ))) y := fun y hy => by
    have h1 := KummerFrame.hasDerivAt_mul_physGamma_of_gt a w hy
    have h2 := (hasDerivAt_hermFun ha.le n y).ofReal_comp
    refine (h1.mul h2).congr_deriv ?_
    simp only [dR, ← hbd]; ring
  have hG_cont_L : ContinuousOn G (Icc 0 x) := by
    have hc : Continuous (fun y : ℝ => (y : ℂ) *
        (-(KummerFrame.recY a b x / KummerFrame.wronskian a b 1) *
          serSol 1 a 0 (2 * (a : ℂ) * b - a) y) * (hermFun a n y : ℂ)) :=
      (Complex.continuous_ofReal.mul (continuous_const.mul (continuous_iff_continuousAt.mpr fun y =>
        (serSol_hasDerivAt one_pos a (p := 0) (by norm_num) _ y).continuousAt))).mul
        (Complex.continuous_ofReal.comp (continuous_hermFun a n))
    refine hc.continuousOn.congr fun y hy => ?_
    simp only [hGd, KummerFrame.physGamma_of_le a w hy.2, ← hbd]
  have hG_cont_R : ContinuousWithinAt G (Ici x) x := by
    have hc : Continuous (fun y : ℝ => (y : ℂ) *
        (-(KummerFrame.evenH a b x / KummerFrame.wronskian a b 1) *
          KummerFrame.recG a b y) * (hermFun a n y : ℂ)) :=
      (Complex.continuous_ofReal.mul (continuous_const.mul (continuous_iff_continuousAt.mpr fun y =>
        (KummerFrame.recG_hasDerivAt a b y).continuousAt))).mul
        (Complex.continuous_ofReal.comp (continuous_hermFun a n))
    exact hc.continuousWithinAt.congr (fun y hy => by
      simp only [hGd, KummerFrame.physGamma_of_ge a w hy, ← hbd])
      (by simp only [hGd, KummerFrame.physGamma_of_ge a w le_rfl, ← hbd])
  have hG_int_R : IntegrableOn G (Ioi x) := by
    refine IntegrableOn.congr_fun
      (hi_Ry0.const_mul (-(KummerFrame.evenH a b x / KummerFrame.wronskian a b 1)))
      (fun y hy => ?_) measurableSet_Ioi
    simp only [hGd, KummerFrame.physGamma_of_ge a w (le_of_lt hy), ← hbd,
      ← KummerFrame.recY_mul_gaussWeight a b y]
    ring
  have hG_tendsto : Tendsto G atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hG_deriv_R
      (hdR_int.add (hi_dil.mono_set (Ioi_subset_Ioi hx0.le))) hG_int_R
  have hIBP_L : ∫ y in Ioc 0 x, (dL y + KummerFrame.physGamma a w x y *
      ((y : ℂ) * (hermDeriv a n y : ℂ))) = G x := by
    rw [← intervalIntegral.integral_of_le hx0.le]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx0.le hG_cont_L
      hG_deriv_L ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx0.le).mpr
        (hdL_int.add (hi_dil.mono_set Ioc_subset_Ioi_self)))
    have hG0 : G 0 = 0 := by simp [hGd]
    rw [hG0, sub_zero] at hftc
    exact hftc
  have hIBP_R : ∫ y in Ioi x, (dR y + KummerFrame.physGamma a w x y *
      ((y : ℂ) * (hermDeriv a n y : ℂ))) = -G x := by
    have := integral_Ioi_of_hasDerivAt_of_tendsto hG_cont_R hG_deriv_R
      (hdR_int.add (hi_dil.mono_set (Ioi_subset_Ioi hx0.le))) hG_tendsto
    simpa using this
  have hL : ∫ y in Ioc 0 x, deriv (fun t : ℝ => (t : ℂ) * KummerFrame.physGamma a w x t) y *
      (hermFun a n y : ℂ) = ∫ y in Ioc 0 x, dL y := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc.symm, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
    exact setIntegral_congr_fun measurableSet_Ioo (fun y hy => hderiv_L_ae y hy)
  have hR : ∫ y in Ioi x, deriv (fun t : ℝ => (t : ℂ) * KummerFrame.physGamma a w x t) y *
      (hermFun a n y : ℂ) = ∫ y in Ioi x, dR y :=
    setIntegral_congr_fun measurableSet_Ioi (fun y hy => hderiv_R_ae y hy)
  have hsum0 : (∫ y in Ioi 0, deriv (fun t : ℝ => (t : ℂ) * KummerFrame.physGamma a w x t) y *
      (hermFun a n y : ℂ)) +
      ∫ y in Ioi 0, KummerFrame.physGamma a w x y * ((y : ℂ) * (hermDeriv a n y : ℂ)) = 0 := by
    rw [← Ioc_union_Ioi_eq_Ioi hx0.le,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hi_deriv_L hi_deriv_R,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hi_dil.mono_set Ioc_subset_Ioi_self)
        (hi_dil.mono_set (Ioi_subset_Ioi hx0.le)),
      hL, hR]
    have haddL : (∫ y in Ioc 0 x, dL y) +
        (∫ y in Ioc 0 x, KummerFrame.physGamma a w x y * ((y : ℂ) * (hermDeriv a n y : ℂ))) =
        G x := by
      rw [← integral_add hdL_int (hi_dil.mono_set Ioc_subset_Ioi_self)]; exact hIBP_L
    have haddR : (∫ y in Ioi x, dR y) +
        (∫ y in Ioi x, KummerFrame.physGamma a w x y * ((y : ℂ) * (hermDeriv a n y : ℂ))) =
        -G x := by
      rw [← integral_add hdR_int (hi_dil.mono_set (Ioi_subset_Ioi hx0.le))]; exact hIBP_R
    linear_combination haddL + haddR
  linear_combination hsum0

/-- **Frame kernel identity on every Hermite polynomial**: for `‖w‖ = (1 / 32) * a`,
`x ∈ [3/4, 5/4]`, and `n : ℕ`,
`ouRep ha (frameB ha hwre hw0 ν μ (hermiteBasis ha n)) x = ν * hermFun a n x + ∫_0^∞ 𝓕_w(x, y) hermFun a n y dy`. -/
theorem frameKernel_hermFun_integral {ν μ : ℝ} {w : ℂ} {x : ℝ}
    (ha : 0 < a) (ha800 : 800 ≤ a) (haB : 128 * (2 * (1 / 64 : ℝ) + 1) ≤ a)
    (haC : 2 * (528 + 4 * (2 * (1 / 64 : ℝ) + 1) ^ 2 + 40 * (2 * (1 / 64 : ℝ) + 1)) ≤ a)
    (hw : ‖w‖ = (1 / 32 : ℝ) * a) (hwre : -(a / 8) ≤ w.re) (hw0 : w ≠ 0)
    (hW : KummerFrame.wronskian a (w / (2 * (a : ℂ))) 1 ≠ 0)
    (hx : x ∈ Icc (3 / 4 : ℝ) (5 / 4)) (n : ℕ) :
    IntegrableOn (fun y => KummerFrame.frameKernel a ν μ w x y * (hermFun a n y : ℂ)) (Ioi 0) ∧
    ouRep ha (frameB ha hwre hw0 ν μ (hermiteBasis ha n)) x =
      (ν : ℂ) * (hermFun a n x : ℂ) +
        ∫ y in Ioi 0, KummerFrame.frameKernel a ν μ w x y * (hermFun a n y : ℂ) := by
  have hx0 : 0 < x := by linarith [hx.1]
  obtain ⟨hi_G, hG_eq⟩ := physGamma_hermFun_integral ha ha800 haB haC hw hW hx n
  have hdil_int : IntegrableOn (fun y => KummerFrame.physGamma a w x y *
      ((y : ℂ) * (hermDeriv a n y : ℂ))) (Ioi 0) ∧
      ∫ y in Ioi 0, KummerFrame.physGamma a w x y * ((y : ℂ) * (hermDeriv a n y : ℂ)) =
        ouRep ha (dilResolvent ha hwre hw0 (hermiteBasis ha n)) x := by
    rcases n with _ | m
    · simp only [hermDeriv_zero, Complex.ofReal_zero, mul_zero, dilResolvent_hermite_zero]
      exact ⟨integrableOn_zero, by rw [integral_zero, ouRep_zero ha hx0.le]⟩
    · obtain ⟨hi_m, h_m⟩ := physGamma_hermFun_integral ha ha800 haB haC hw hW hx m
      have hcomb : ∀ y : ℝ, KummerFrame.physGamma a w x y *
          ((y : ℂ) * (hermDeriv a (m + 1) y : ℂ)) =
          ((2 * ((m : ℝ) + 1) : ℝ) : ℂ) * (KummerFrame.physGamma a w x y * (hermFun a (m + 1) y : ℂ)) +
          ((√((2 * (m : ℝ) + 2) * (2 * m + 1)) : ℝ) : ℂ) *
            (KummerFrame.physGamma a w x y * (hermFun a m y : ℂ)) := by
        intro y
        have hd := hermFun_dilation ha m y
        have hdc : ((y : ℂ) * (hermDeriv a (m + 1) y : ℂ)) =
            ((2 * ((m : ℝ) + 1) : ℝ) : ℂ) * (hermFun a (m + 1) y : ℂ) +
            ((√((2 * (m : ℝ) + 2) * (2 * m + 1)) : ℝ) : ℂ) * (hermFun a m y : ℂ) := by
          exact_mod_cast hd
        rw [hdc]; ring
      have hi1 := (hi_G.const_mul (((2 * ((m : ℝ) + 1) : ℝ) : ℂ))).add
        (hi_m.const_mul (((√((2 * (m : ℝ) + 2) * (2 * m + 1)) : ℝ) : ℂ)))
      refine ⟨IntegrableOn.congr_fun hi1 (fun y _ => (hcomb y).symm) measurableSet_Ioi, ?_⟩
      rw [setIntegral_congr_fun measurableSet_Ioi (fun y _ => hcomb y),
        integral_add (hi_G.const_mul _) (hi_m.const_mul _),
        integral_const_mul, integral_const_mul, hG_eq, h_m, dilResolvent_hermite_succ]
      have hm1 : hermiteBasis ha (m + 1) ∈ formDomain ha :=
        mem_formDomain_of_ouDomain ha ⟨_, hermiteBasis_mem_ouDomain ha (m + 1)⟩
      have hm0 : hermiteBasis ha m ∈ formDomain ha :=
        mem_formDomain_of_ouDomain ha ⟨_, hermiteBasis_mem_ouDomain ha m⟩
      have hsm1 := smul_mem_formDomain ha (dilDiag a w (m + 1)) hm1
      have hsm0 := smul_mem_formDomain ha (dilShift a w m) hm0
      rw [ouRep_add_of_mem ha hsm1 hsm0 (add_mem_formDomain ha hsm1 hsm0) hx0.le,
        ouRep_smul_of_mem ha _ hm1 hsm1 hx0.le, ouRep_smul_of_mem ha _ hm0 hsm0 hx0.le,
        ouRep_hermiteBasis ha (m + 1) hx0.le, ouRep_hermiteBasis ha m hx0.le]
      simp only [dilDiag, dilShift]
      push_cast; ring
  obtain ⟨hi_deriv_all, hIBP⟩ := physGamma_ibp_hermFun ha ha800 haB haC hw hW hx n hdil_int.1
  have hfk_eq : ∀ y : ℝ, KummerFrame.frameKernel a ν μ w x y * (hermFun a n y : ℂ) =
      ((1 - (ν : ℂ)) * w - (μ : ℂ)) * (KummerFrame.physGamma a w x y * (hermFun a n y : ℂ)) -
        ((1 - (ν : ℂ)) * (a : ℂ)) *
          (deriv (fun t : ℝ => (t : ℂ) * KummerFrame.physGamma a w x t) y *
            (hermFun a n y : ℂ)) := by
    intro y; unfold KummerFrame.frameKernel; ring
  have hi_fk : IntegrableOn (fun y => KummerFrame.frameKernel a ν μ w x y * (hermFun a n y : ℂ))
      (Ioi 0) :=
    IntegrableOn.congr_fun
      ((hi_G.const_mul ((1 - (ν : ℂ)) * w - (μ : ℂ))).sub
        (hi_deriv_all.const_mul ((1 - (ν : ℂ)) * (a : ℂ))))
      (fun y _ => (hfk_eq y).symm) measurableSet_Ioi
  refine ⟨hi_fk, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi (fun y _ => hfk_eq y),
    integral_sub (hi_G.const_mul _) (hi_deriv_all.const_mul _),
    integral_const_mul, integral_const_mul, hG_eq, hIBP, hdil_int.2]
  have hhn : hermiteBasis ha n ∈ formDomain ha :=
    mem_formDomain_of_ouDomain ha ⟨_, hermiteBasis_mem_ouDomain ha n⟩
  have hfn : freeResolvent ha hwre hw0 (hermiteBasis ha n) ∈ formDomain ha :=
    mem_formDomain_of_ouDomain ha ⟨_, freeResolvent_mem_ouDomain ha hwre hw0 _⟩
  have hdn : dilResolvent ha hwre hw0 (hermiteBasis ha n) ∈ formDomain ha := by
    obtain ⟨g, -, hg⟩ := dilResolvent_extends ha hwre hw0 n
    rw [hg]
    exact mem_formDomain_of_ouDomain ha ⟨_, freeResolvent_mem_ouDomain ha hwre hw0 g⟩
  have h1 := smul_mem_formDomain ha (ν : ℂ) hhn
  have h2 := smul_mem_formDomain ha ((1 - (ν : ℂ)) * w - (μ : ℂ)) hfn
  have h3 := smul_mem_formDomain ha (((1 - ν) * a : ℝ) : ℂ) hdn
  have h12 := add_mem_formDomain ha h1 h2
  have h123 := add_mem_formDomain ha h12 h3
  have hfb : frameB ha hwre hw0 ν μ (hermiteBasis ha n) =
      (ν : ℂ) • hermiteBasis ha n +
        ((1 - (ν : ℂ)) * w - (μ : ℂ)) • freeResolvent ha hwre hw0 (hermiteBasis ha n) +
        (((1 - ν) * a : ℝ) : ℂ) • dilResolvent ha hwre hw0 (hermiteBasis ha n) := by
    simp [frameB]
  rw [hfb, ouRep_add_of_mem ha h12 h3 h123 hx0.le, ouRep_add_of_mem ha h1 h2 h12 hx0.le,
    ouRep_smul_of_mem ha _ hhn h1 hx0.le, ouRep_smul_of_mem ha _ hfn h2 hx0.le,
    ouRep_smul_of_mem ha _ hdn h3 hx0.le, freeResolvent_hermite,
    ouRep_smul_of_mem ha _ hhn (smul_mem_formDomain ha _ hhn) hx0.le,
    ouRep_hermiteBasis ha n hx0.le]
  push_cast; ring

/-- Measurability of `y ↦ KummerFrame.frameKernel a ν μ w x y` on `Ioi 0`. -/
lemma aestronglyMeasurable_frameKernel (a ν μ : ℝ) (w : ℂ) (x : ℝ) :
    AEStronglyMeasurable (fun y => KummerFrame.frameKernel a ν μ w x y)
      (volume.restrict (Ioi 0)) := by
  have hcont_phys : Continuous (fun y => KummerFrame.physGamma a w x y) := by
    unfold KummerFrame.physGamma
    have hcH : Continuous (KummerFrame.evenH a (w / (2 * (a : ℂ)))) :=
      continuous_iff_continuousAt.mpr fun y => (KummerFrame.evenH_hasDerivAt _ _ y).continuousAt
    have hcY : Continuous (KummerFrame.recY a (w / (2 * (a : ℂ)))) :=
      continuous_iff_continuousAt.mpr fun y => (KummerFrame.recY_hasDerivAt _ _ y).continuousAt
    have hcG : Continuous (fun y => (KummerFrame.gaussWeight a y : ℂ)) :=
      Complex.continuous_ofReal.comp (by unfold KummerFrame.gaussWeight; fun_prop)
    exact ((((hcH.comp (continuous_const.min continuous_id)).mul
      (hcY.comp (continuous_const.max continuous_id))).mul hcG).div_const _).neg
  have hmeas_deriv : Measurable (deriv (fun t : ℝ => (t : ℂ) * KummerFrame.physGamma a w x t)) :=
    measurable_deriv _
  unfold KummerFrame.frameKernel
  exact ((continuous_const.mul hcont_phys).aestronglyMeasurable).sub
    (hmeas_deriv.aestronglyMeasurable.const_mul _)

/-- Explicit absolute bound `∫_0^∞ (1 + y)^6 e^{-y² / 30} dy ≤ 10 ^ 10`. -/
lemma integral_poly6_exp_thirty_le :
    ∫ y in Ioi (0 : ℝ), (1 + y) ^ 6 * Real.exp (-((1 / 30 : ℝ) * y ^ 2)) ≤ 10 ^ 10 := by
  have hpt : ∀ y : ℝ, 0 ≤ y →
      (1 + y) ^ 6 * Real.exp (-((1 / 30 : ℝ) * y ^ 2)) ≤ 10 ^ 9 * Real.exp (-(y / 10)) := by
    intro y hy
    have h1 : 1 + y ≤ 10 * Real.exp (y / 10) := by
      have := Real.add_one_le_exp (y / 10); linarith
    have h6 : (1 + y) ^ 6 ≤ 10 ^ 6 * Real.exp (6 * (y / 10)) := by
      calc (1 + y) ^ 6 ≤ (10 * Real.exp (y / 10)) ^ 6 := pow_le_pow_left₀ (by linarith) h1 6
        _ = 10 ^ 6 * Real.exp (y / 10) ^ 6 := by ring
        _ = 10 ^ 6 * Real.exp (6 * (y / 10)) := by rw [← Real.exp_nat_mul]; push_cast; rfl
    have hexp : 6 * (y / 10) + -((1 / 30 : ℝ) * y ^ 2) ≤ 4 + -(y / 10) := by
      nlinarith [sq_nonneg (y - 21 / 2)]
    have he4 : Real.exp 4 ≤ 10 ^ 3 := by
      have h1' : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      calc Real.exp 4 = Real.exp ((4 : ℕ) * (1 : ℝ)) := by norm_num
        _ = Real.exp 1 ^ 4 := Real.exp_nat_mul 1 4
        _ ≤ 3 ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le h1' 4
        _ ≤ 10 ^ 3 := by norm_num
    calc (1 + y) ^ 6 * Real.exp (-((1 / 30 : ℝ) * y ^ 2))
        ≤ (10 ^ 6 * Real.exp (6 * (y / 10))) * Real.exp (-((1 / 30 : ℝ) * y ^ 2)) :=
          mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le
      _ = 10 ^ 6 * Real.exp (6 * (y / 10) + -((1 / 30 : ℝ) * y ^ 2)) := by
          rw [mul_assoc, ← Real.exp_add]
      _ ≤ 10 ^ 6 * Real.exp (4 + -(y / 10)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
      _ = (10 ^ 6 * Real.exp 4) * Real.exp (-(y / 10)) := by rw [Real.exp_add]; ring
      _ ≤ 10 ^ 9 * Real.exp (-(y / 10)) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have hi_exp : IntegrableOn (fun y : ℝ => (10 : ℝ) ^ 9 * Real.exp (-(y / 10))) (Ioi 0) := by
    have h := (integrableOn_exp_mul_Ioi (a := -(1 / 10 : ℝ)) (by norm_num) 0).const_mul (10 ^ 9)
    refine IntegrableOn.congr_fun h (fun y _ => ?_) measurableSet_Ioi
    congr 2; ring
  have hval : ∫ y in Ioi (0 : ℝ), (10 : ℝ) ^ 9 * Real.exp (-(y / 10)) = 10 ^ 10 := by
    rw [integral_const_mul]
    have h := integral_exp_mul_Ioi (a := -(1 / 10 : ℝ)) (by norm_num) 0
    have e : ∫ y in Ioi (0 : ℝ), Real.exp (-(y / 10)) =
        ∫ y in Ioi (0 : ℝ), Real.exp (-(1 / 10 : ℝ) * y) :=
      setIntegral_congr_fun measurableSet_Ioi fun y _ => by congr 1; ring
    rw [e, h]
    norm_num
  calc ∫ y in Ioi (0 : ℝ), (1 + y) ^ 6 * Real.exp (-((1 / 30 : ℝ) * y ^ 2))
      ≤ ∫ y in Ioi (0 : ℝ), (10 : ℝ) ^ 9 * Real.exp (-(y / 10)) :=
        setIntegral_mono_on (integrableOn_poly_exp_sq 6 (by norm_num)) hi_exp measurableSet_Ioi
          fun y hy => hpt y (le_of_lt hy)
    _ = 10 ^ 10 := hval

/-- **Weighted `L²` row bound for `KummerFrame.frameKernel`** on `(0, ∞)`. -/
theorem frameKernel_weighted_sq_integrable {ν μ C : ℝ} {w : ℂ} {x : ℝ}
    (ha1 : 1 ≤ a) (hC0 : 0 ≤ C) (hx : x ∈ Icc (3 / 4 : ℝ) (5 / 4))
    (hker : ∀ y : ℝ, 0 ≤ y →
      (y ≤ 1 / 2 → ‖KummerFrame.frameKernel a ν μ w x y‖ ≤ C * a ^ 4) ∧
      (1 / 2 ≤ y → y ≤ x → ‖KummerFrame.frameKernel a ν μ w x y‖ ≤ C) ∧
      (x ≤ y → ‖KummerFrame.frameKernel a ν μ w x y‖ ≤
        C * a * (1 + y) ^ 3 * Real.exp (-(a * (y ^ 2 - x ^ 2) / 2)))) :
    IntegrableOn (fun y => ‖KummerFrame.frameKernel a ν μ w x y‖ ^ 2 / ouW a y) (Ioi 0) ∧
    ∫ y in Ioi 0, ‖KummerFrame.frameKernel a ν μ w x y‖ ^ 2 / ouW a y ≤
      (2 * C ^ 2 + 10 ^ 10 * C ^ 2) * a ^ 8 * Real.exp (a * x ^ 2) := by
  have ha0 : 0 < a := by linarith
  have hx0 : 0 < x := by linarith [hx.1]
  have hmeas : AEStronglyMeasurable
      (fun y => ‖KummerFrame.frameKernel a ν μ w x y‖ ^ 2 / ouW a y) (volume.restrict (Ioi 0)) := by
    have hinv : Continuous (fun y => (ouW a y)⁻¹) :=
      (continuous_ouW a).inv₀ fun y => (ouW_pos a y).ne'
    exact (((aestronglyMeasurable_frameKernel a ν μ w x).norm.pow 2).mul
      hinv.aestronglyMeasurable).congr (Eventually.of_forall fun y => (div_eq_mul_inv _ _).symm)
  have hL_pt : ∀ y ∈ Ioc 0 x,
      ‖KummerFrame.frameKernel a ν μ w x y‖ ^ 2 / ouW a y ≤
        C ^ 2 * a ^ 8 * Real.exp (a * x ^ 2 / 2) := by
    intro y hy
    have hfk : ‖KummerFrame.frameKernel a ν μ w x y‖ ≤ C * a ^ 4 := by
      rcases le_or_gt y (1 / 2) with h1 | h1
      · exact (hker y hy.1.le).1 h1
      · refine ((hker y hy.1.le).2.1 h1.le hy.2).trans ?_
        exact le_mul_of_one_le_right hC0 (one_le_pow₀ ha1)
    have h2 : ‖KummerFrame.frameKernel a ν μ w x y‖ ^ 2 ≤ C ^ 2 * a ^ 8 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hfk 2
      linarith [show (C * a ^ 4) ^ 2 = C ^ 2 * a ^ 8 by ring]
    have hm : Real.exp (-(a * x ^ 2 / 2)) ≤ ouW a y := by
      unfold ouW
      apply Real.exp_le_exp.mpr
      have : y ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hy.1.le hy.2 2
      nlinarith
    rw [div_le_iff₀ (ouW_pos a y)]
    calc ‖KummerFrame.frameKernel a ν μ w x y‖ ^ 2 ≤ C ^ 2 * a ^ 8 := h2
      _ = C ^ 2 * a ^ 8 * Real.exp (a * x ^ 2 / 2) * Real.exp (-(a * x ^ 2 / 2)) := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ C ^ 2 * a ^ 8 * Real.exp (a * x ^ 2 / 2) * ouW a y :=
          mul_le_mul_of_nonneg_left hm (by positivity)
  have hi_L : IntegrableOn (fun y => ‖KummerFrame.frameKernel a ν μ w x y‖ ^ 2 / ouW a y)
      (Ioc 0 x) := by
    refine (integrableOn_const (C := C ^ 2 * a ^ 8 * Real.exp (a * x ^ 2 / 2))
      (hs := measure_Ioc_lt_top.ne)).mono' (hmeas.mono_set Ioc_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (ouW_pos a y).le)]
    exact hL_pt y hy
  have hb_L : ∫ y in Ioc 0 x, ‖KummerFrame.frameKernel a ν μ w x y‖ ^ 2 / ouW a y ≤
      2 * C ^ 2 * a ^ 8 * Real.exp (a * x ^ 2) := by
    have h1 := setIntegral_mono_on hi_L (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      measurableSet_Ioc hL_pt
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hx0.le, sub_zero] at h1
    have he : Real.exp (a * x ^ 2 / 2) ≤ Real.exp (a * x ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith [ha0, sq_nonneg x])
    refine h1.trans ?_
    calc x * (C ^ 2 * a ^ 8 * Real.exp (a * x ^ 2 / 2))
        ≤ 2 * (C ^ 2 * a ^ 8 * Real.exp (a * x ^ 2)) :=
          mul_le_mul (by linarith [hx.2]) (mul_le_mul_of_nonneg_left he (by positivity))
            (by positivity) (by norm_num)
      _ = 2 * C ^ 2 * a ^ 8 * Real.exp (a * x ^ 2) := by ring
  have hR_pt : ∀ y ∈ Ioi x,
      ‖KummerFrame.frameKernel a ν μ w x y‖ ^ 2 / ouW a y ≤
        C ^ 2 * a ^ 2 * Real.exp (a * x ^ 2) *
          ((1 + y) ^ 6 * Real.exp (-((1 / 30 : ℝ) * y ^ 2))) := by
    intro y hy
    have hxy : x < y := mem_Ioi.mp hy
    have hfk := (hker y (by linarith)).2.2 hxy.le
    have h2 : ‖KummerFrame.frameKernel a ν μ w x y‖ ^ 2 ≤
        C ^ 2 * a ^ 2 * (1 + y) ^ 6 * Real.exp (-(a * (y ^ 2 - x ^ 2))) := by
      have := pow_le_pow_left₀ (norm_nonneg _) hfk 2
      refine this.trans (le_of_eq ?_)
      rw [mul_pow, mul_pow, mul_pow, ← Real.exp_nat_mul]
      push_cast; ring_nf
    rw [div_eq_mul_inv, ouW, ← Real.exp_neg, neg_neg]
    have hexp1 : Real.exp (-(a * (y ^ 2 - x ^ 2))) * Real.exp (a * y ^ 2 / 2) =
        Real.exp (a * x ^ 2) * Real.exp (-(a * y ^ 2 / 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hexp2 : Real.exp (-(a * y ^ 2 / 2)) ≤ Real.exp (-((1 / 30 : ℝ) * y ^ 2)) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg y])
    calc ‖KummerFrame.frameKernel a ν μ w x y‖ ^ 2 * Real.exp (a * y ^ 2 / 2)
        ≤ C ^ 2 * a ^ 2 * (1 + y) ^ 6 * Real.exp (-(a * (y ^ 2 - x ^ 2))) *
            Real.exp (a * y ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = C ^ 2 * a ^ 2 * (1 + y) ^ 6 * (Real.exp (a * x ^ 2) * Real.exp (-(a * y ^ 2 / 2))) := by
          rw [mul_assoc, hexp1]
      _ ≤ C ^ 2 * a ^ 2 * (1 + y) ^ 6 *
            (Real.exp (a * x ^ 2) * Real.exp (-((1 / 30 : ℝ) * y ^ 2))) := by
          have h1y6 : 0 ≤ (1 + y) ^ 6 := pow_nonneg (by linarith) 6
          gcongr
      _ = C ^ 2 * a ^ 2 * Real.exp (a * x ^ 2) *
            ((1 + y) ^ 6 * Real.exp (-((1 / 30 : ℝ) * y ^ 2))) := by ring
  have hi_domR : IntegrableOn (fun y => C ^ 2 * a ^ 2 * Real.exp (a * x ^ 2) *
      ((1 + y) ^ 6 * Real.exp (-((1 / 30 : ℝ) * y ^ 2)))) (Ioi x) :=
    ((integrableOn_poly_exp_sq 6 (by norm_num)).mono_set (Ioi_subset_Ioi hx0.le)).const_mul _
  have hi_R : IntegrableOn (fun y => ‖KummerFrame.frameKernel a ν μ w x y‖ ^ 2 / ouW a y)
      (Ioi x) := by
    refine hi_domR.mono' (hmeas.mono_set (Ioi_subset_Ioi hx0.le)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (ouW_pos a y).le)]
    exact hR_pt y hy
  have hb_R : ∫ y in Ioi x, ‖KummerFrame.frameKernel a ν μ w x y‖ ^ 2 / ouW a y ≤
      10 ^ 10 * C ^ 2 * a ^ 8 * Real.exp (a * x ^ 2) := by
    have h1 := setIntegral_mono_on hi_R hi_domR measurableSet_Ioi hR_pt
    rw [integral_const_mul] at h1
    have hsub : ∫ y in Ioi x, (1 + y) ^ 6 * Real.exp (-((1 / 30 : ℝ) * y ^ 2)) ≤
        ∫ y in Ioi (0 : ℝ), (1 + y) ^ 6 * Real.exp (-((1 / 30 : ℝ) * y ^ 2)) :=
      setIntegral_mono_set (integrableOn_poly_exp_sq 6 (by norm_num))
        (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy =>
          mul_nonneg (pow_nonneg (by linarith [mem_Ioi.mp hy]) 6) (Real.exp_pos _).le)
        (ae_of_all _ fun y hy => Ioi_subset_Ioi hx0.le hy)
    have ha28 : a ^ 2 ≤ a ^ 8 := pow_le_pow_right₀ ha1 (by norm_num)
    calc ∫ y in Ioi x, ‖KummerFrame.frameKernel a ν μ w x y‖ ^ 2 / ouW a y
        ≤ C ^ 2 * a ^ 2 * Real.exp (a * x ^ 2) * 10 ^ 10 :=
          h1.trans (mul_le_mul_of_nonneg_left (hsub.trans integral_poly6_exp_thirty_le)
            (by positivity))
      _ ≤ C ^ 2 * a ^ 8 * Real.exp (a * x ^ 2) * 10 ^ 10 := by gcongr
      _ = 10 ^ 10 * C ^ 2 * a ^ 8 * Real.exp (a * x ^ 2) := by ring
  have hU : Ioi (0 : ℝ) = Ioc 0 x ∪ Ioi x := (Ioc_union_Ioi_eq_Ioi hx0.le).symm
  refine ⟨by rw [hU]; exact hi_L.union hi_R, ?_⟩
  rw [hU, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hi_L hi_R]
  linarith

/-- **Hot-tail weighted `L²` row bound for `KummerFrame.frameKernel`** on `(3/2, ∞)` when
`x ∈ [3/4, 1 + 1/100]`: no exponential factor in `a`! -/
theorem frameKernel_tail_sq_bound {ν μ C : ℝ} {w : ℂ} {x : ℝ}
    (ha1 : 1 ≤ a) (_hC0 : 0 ≤ C) (hx1 : 3 / 4 ≤ x) (hx2 : x ≤ 1 + 1 / 100)
    (hker : ∀ y : ℝ, x ≤ y → ‖KummerFrame.frameKernel a ν μ w x y‖ ≤
      C * a * (1 + y) ^ 3 * Real.exp (-(a * (y ^ 2 - x ^ 2) / 2))) :
    IntegrableOn (fun y => ‖KummerFrame.frameKernel a ν μ w x y‖ ^ 2 / ouW a y) (Ioi (3 / 2)) ∧
    ∫ y in Ioi (3 / 2), ‖KummerFrame.frameKernel a ν μ w x y‖ ^ 2 / ouW a y ≤
      10 ^ 10 * C ^ 2 * a ^ 2 := by
  have hmeas : AEStronglyMeasurable
      (fun y => ‖KummerFrame.frameKernel a ν μ w x y‖ ^ 2 / ouW a y)
      (volume.restrict (Ioi (3 / 2))) := by
    have hinv : Continuous (fun y => (ouW a y)⁻¹) :=
      (continuous_ouW a).inv₀ fun y => (ouW_pos a y).ne'
    exact ((((aestronglyMeasurable_frameKernel a ν μ w x).norm.pow 2).mul
      hinv.aestronglyMeasurable).congr (Eventually.of_forall fun y =>
        (div_eq_mul_inv _ _).symm)).mono_set (Ioi_subset_Ioi (by norm_num))
  have hpt : ∀ y ∈ Ioi (3 / 2 : ℝ),
      ‖KummerFrame.frameKernel a ν μ w x y‖ ^ 2 / ouW a y ≤
        C ^ 2 * a ^ 2 * ((1 + y) ^ 6 * Real.exp (-((1 / 30 : ℝ) * y ^ 2))) := by
    intro y hy
    have hxy : x ≤ y := by linarith [mem_Ioi.mp hy]
    have hfk := hker y hxy
    have h2 : ‖KummerFrame.frameKernel a ν μ w x y‖ ^ 2 ≤
        C ^ 2 * a ^ 2 * (1 + y) ^ 6 * Real.exp (-(a * (y ^ 2 - x ^ 2))) := by
      have := pow_le_pow_left₀ (norm_nonneg _) hfk 2
      refine this.trans (le_of_eq ?_)
      rw [mul_pow, mul_pow, mul_pow, ← Real.exp_nat_mul]
      push_cast; ring_nf
    rw [div_eq_mul_inv, ouW, ← Real.exp_neg, neg_neg]
    have hexp_alg : Real.exp (-(a * (y ^ 2 - x ^ 2))) * Real.exp (a * y ^ 2 / 2) =
        Real.exp (a * (x ^ 2 - y ^ 2 / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_le : a * (x ^ 2 - y ^ 2 / 2) ≤ -((1 / 30 : ℝ) * y ^ 2) := by
      have hxsq : x ^ 2 ≤ 103 / 100 := by nlinarith
      have hysq : 9 / 4 ≤ y ^ 2 := by nlinarith [mem_Ioi.mp hy]
      have hneg : x ^ 2 - y ^ 2 / 2 ≤ -((1 / 30 : ℝ) * y ^ 2) := by linarith
      nlinarith
    calc ‖KummerFrame.frameKernel a ν μ w x y‖ ^ 2 * Real.exp (a * y ^ 2 / 2)
        ≤ C ^ 2 * a ^ 2 * (1 + y) ^ 6 * Real.exp (-(a * (y ^ 2 - x ^ 2))) *
            Real.exp (a * y ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = C ^ 2 * a ^ 2 * (1 + y) ^ 6 * Real.exp (a * (x ^ 2 - y ^ 2 / 2)) := by
          rw [mul_assoc, hexp_alg]
      _ ≤ C ^ 2 * a ^ 2 * (1 + y) ^ 6 * Real.exp (-((1 / 30 : ℝ) * y ^ 2)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le)
            (mul_nonneg (mul_nonneg (sq_nonneg C) (sq_nonneg a)) (pow_nonneg (by linarith [mem_Ioi.mp hy]) 6))
      _ = C ^ 2 * a ^ 2 * ((1 + y) ^ 6 * Real.exp (-((1 / 30 : ℝ) * y ^ 2))) := by ring
  have hi_dom : IntegrableOn (fun y => C ^ 2 * a ^ 2 *
      ((1 + y) ^ 6 * Real.exp (-((1 / 30 : ℝ) * y ^ 2)))) (Ioi (3 / 2)) :=
    ((integrableOn_poly_exp_sq 6 (by norm_num)).mono_set (Ioi_subset_Ioi (by norm_num))).const_mul _
  have hi : IntegrableOn (fun y => ‖KummerFrame.frameKernel a ν μ w x y‖ ^ 2 / ouW a y)
      (Ioi (3 / 2)) := by
    refine hi_dom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (ouW_pos a y).le)]
    exact hpt y hy
  refine ⟨hi, ?_⟩
  have h1 := setIntegral_mono_on hi hi_dom measurableSet_Ioi hpt
  rw [integral_const_mul] at h1
  have hsub : ∫ y in Ioi (3 / 2 : ℝ), (1 + y) ^ 6 * Real.exp (-((1 / 30 : ℝ) * y ^ 2)) ≤
      ∫ y in Ioi (0 : ℝ), (1 + y) ^ 6 * Real.exp (-((1 / 30 : ℝ) * y ^ 2)) :=
    setIntegral_mono_set (integrableOn_poly_exp_sq 6 (by norm_num))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy =>
        mul_nonneg (pow_nonneg (by linarith [mem_Ioi.mp hy]) 6) (Real.exp_pos _).le)
      (ae_of_all _ fun y hy => Ioi_subset_Ioi (by norm_num) hy)
  calc ∫ y in Ioi (3 / 2 : ℝ), ‖KummerFrame.frameKernel a ν μ w x y‖ ^ 2 / ouW a y
      ≤ C ^ 2 * a ^ 2 * 10 ^ 10 :=
        h1.trans (mul_le_mul_of_nonneg_left (hsub.trans integral_poly6_exp_thirty_le) (by positivity))
    _ = 10 ^ 10 * C ^ 2 * a ^ 2 := by ring

/-- Cauchy–Schwarz pairing of a weighted `L²` kernel `K` on a measurable subset `S ⊆ (0, ∞)`
against `ouRep ha u` (`u ∈ formDomain ha`). -/
lemma kernel_pairing_L2 (ha : 0 < a) {K : ℝ → ℂ} {S : Set ℝ} (hSm : MeasurableSet S)
    (hS0 : S ⊆ Ioi 0) (hKm : AEStronglyMeasurable K (volume.restrict S))
    (hK : IntegrableOn (fun y => ‖K y‖ ^ 2 / ouW a y) S)
    {u : 𝓗} (hu : u ∈ formDomain ha) :
    IntegrableOn (fun y => K y * ouRep ha u y) S ∧
    ‖∫ y in S, K y * ouRep ha u y‖ ≤
      Real.sqrt (∫ y in S, ‖K y‖ ^ 2 / ouW a y) * ‖u‖ := by
  have hinv_cont : Continuous (fun t : ℝ => ((ouW a t : ℂ))⁻¹) :=
    (Complex.continuous_ofReal.comp (continuous_ouW a)).inv₀ fun t =>
      Complex.ofReal_ne_zero.mpr (ouW_pos a t).ne'
  have hmemK : MemLp (fun y => S.indicator (fun t => conj (K t) / (ouW a t : ℂ)) y) 2 (ouMeasure a) := by
    have hm : AEStronglyMeasurable (fun y => S.indicator (fun t => conj (K t) / (ouW a t : ℂ)) y)
        (ouMeasure a) := by
      have h1 : AEStronglyMeasurable (fun t => conj (K t) / (ouW a t : ℂ)) (volume.restrict S) :=
        ((Complex.continuous_conj.comp_aestronglyMeasurable hKm).mul hinv_cont.aestronglyMeasurable).congr
          (Eventually.of_forall fun t => (div_eq_mul_inv _ _).symm)
      have h2 : AEStronglyMeasurable (S.indicator (fun t => conj (K t) / (ouW a t : ℂ)))
          (volume.restrict (Ioi 0)) :=
        (aestronglyMeasurable_indicator_iff hSm).mpr (by
          rw [Measure.restrict_restrict hSm, Set.inter_eq_left.mpr hS0]; exact h1)
      exact h2.mono_ac (ouMeasure_ac' a)
    refine (memLp_two_iff_integrable_sq_norm hm).mpr ?_
    refine integrable_ouMeasure_of_ouW_mul (fun _ => sq_nonneg _) ?_
    have hi : IntegrableOn (fun y => S.indicator (fun t => ‖K t‖ ^ 2 / ouW a t) y) (Ioi 0) :=
      (integrableOn_indicator_iff hSm.nullMeasurableSet).mpr (hK.mono_set Set.inter_subset_left)
    refine IntegrableOn.congr_fun hi (fun y _ => ?_) measurableSet_Ioi
    by_cases hy : y ∈ S
    · simp only [Set.indicator_of_mem hy, norm_div, Complex.norm_conj, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (ouW_pos a y), div_pow]
      field_simp [(ouW_pos a y).ne']
    · simp [Set.indicator_of_notMem hy]
  have hu_ae : ∀ᵐ y ∂(ouMeasure a), (u : ℝ → ℂ) y = ouRep ha u y := (ouRep_spec ha hu).2.1
  set g : 𝓗 := hmemK.toLp (fun y => S.indicator (fun t => conj (K t) / (ouW a t : ℂ)) y)
  have hinner_int : Integrable (fun y => inner ℂ ((g : ℝ → ℂ) y) ((u : ℝ → ℂ) y)) (ouMeasure a) :=
    L2.integrable_inner g u
  have hi0 : IntegrableOn (fun y => (ouW a y : ℂ) * inner ℂ ((g : ℝ → ℂ) y) ((u : ℝ → ℂ) y)) (Ioi 0) :=
    integrableOn_ouW_mul_complex ha hinner_int
  have hgu_ae : ∀ᵐ y ∂(volume.restrict (Ioi 0)),
      (ouW a y : ℂ) * inner ℂ ((g : ℝ → ℂ) y) ((u : ℝ → ℂ) y) =
        S.indicator (fun t => K t * ouRep ha u t) y := by
    filter_upwards [(ouMeasure_ac a).ae_le (hmemK.coeFn_toLp.and hu_ae)] with y ⟨h1, h2⟩
    rw [h1, h2]
    by_cases hy : y ∈ S
    · simp only [Set.indicator_of_mem hy, RCLike.inner_apply, map_div₀, Complex.conj_conj,
        Complex.conj_ofReal]
      have hw : (ouW a y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ouW_pos a y).ne'
      field_simp
    · simp [Set.indicator_of_notMem hy]
  have hiS : IntegrableOn (fun y => K y * ouRep ha u y) S := by
    have hi_ind : IntegrableOn (S.indicator (fun t => K t * ouRep ha u t)) (Ioi 0) :=
      hi0.congr hgu_ae
    have hi_inter := (integrableOn_indicator_iff hSm.nullMeasurableSet).mp hi_ind
    rwa [Set.inter_eq_left.mpr hS0] at hi_inter
  refine ⟨hiS, ?_⟩
  have heq_inner : ∫ y in S, K y * ouRep ha u y = inner ℂ g u := by
    rw [L2.inner_def, integral_ouMeasure]
    have hsm : ∫ y in Ioi 0, ouW a y • inner ℂ ((g : ℝ → ℂ) y) ((u : ℝ → ℂ) y) =
        ∫ y in Ioi 0, S.indicator (fun t => K t * ouRep ha u t) y := by
      refine integral_congr_ae ?_
      filter_upwards [hgu_ae] with y hy
      rw [Complex.real_smul, hy]
    rw [hsm, setIntegral_indicator hSm, Set.inter_eq_right.mpr hS0]
  have hg_norm_sq : ‖g‖ ^ 2 = ∫ y in S, ‖K y‖ ^ 2 / ouW a y := by
    have hgg : (inner ℂ g g).re = ‖g‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    have hre_int : (inner ℂ g g).re =
        ∫ y, (inner ℂ ((g : ℝ → ℂ) y) ((g : ℝ → ℂ) y)).re ∂(ouMeasure a) := by
      rw [L2.inner_def]
      exact (Complex.reCLM.integral_comp_comm (L2.integrable_inner g g)).symm
    rw [← hgg, hre_int, integral_ouMeasure]
    have hcongr : ∫ y in Ioi 0, ouW a y • (inner ℂ ((g : ℝ → ℂ) y) ((g : ℝ → ℂ) y)).re =
        ∫ y in Ioi 0, S.indicator (fun t => ‖K t‖ ^ 2 / ouW a t) y := by
      refine integral_congr_ae ?_
      filter_upwards [(ouMeasure_ac a).ae_le hmemK.coeFn_toLp] with y hy
      rw [hy]
      by_cases hyS : y ∈ S
      · simp only [Set.indicator_of_mem hyS, smul_eq_mul, RCLike.inner_apply, map_div₀,
          Complex.conj_conj, Complex.conj_ofReal]
        have h1 : (conj (K y) / (ouW a y : ℂ) * (K y / (ouW a y : ℂ))).re =
            ‖K y‖ ^ 2 / (ouW a y) ^ 2 := by
          have hmul : conj (K y) / (ouW a y : ℂ) * (K y / (ouW a y : ℂ)) =
              ((‖K y‖ ^ 2 / ouW a y ^ 2 : ℝ) : ℂ) := by
            have hkc : K y * conj (K y) = ((‖K y‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
            push_cast
            calc conj (K y) / (ouW a y : ℂ) * (K y / (ouW a y : ℂ))
                = (K y * conj (K y)) / (ouW a y : ℂ) ^ 2 := by ring
              _ = ((‖K y‖ ^ 2 : ℝ) : ℂ) / (ouW a y : ℂ) ^ 2 := by rw [hkc]
              _ = _ := by push_cast; ring
          rw [hmul, Complex.ofReal_re]
        rw [h1]
        field_simp [(ouW_pos a y).ne']
      · simp [Set.indicator_of_notMem hyS]
    rw [hcongr, setIntegral_indicator hSm, Set.inter_eq_right.mpr hS0]
  rw [heq_inner]
  calc ‖inner ℂ g u‖ ≤ ‖g‖ * ‖u‖ := norm_inner_le_norm g u
    _ = Real.sqrt (∫ y in S, ‖K y‖ ^ 2 / ouW a y) * ‖u‖ := by
        rw [← hg_norm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- **Physical Kummer frame identity on the entire form domain**: for `‖w‖ = (1 / 32) * a`,
`ν ∈ [1/2, 1]`, `μ ∈ [0, 1]`, `x ∈ [3/4, 5/4]`, and EVERY `u ∈ formDomain ha`,
`ouRep ha (frameB ha hwre hw0 ν μ u) x = ν * ouRep ha u x + ∫_0^∞ 𝓕_w(x, y) ouRep ha u y dy`. -/
theorem frameB_kummer_identity {ν μ C : ℝ} {w : ℂ} {x : ℝ}
    (ha : 0 < a) (ha800 : 800 ≤ a) (haB : 128 * (2 * (1 / 64 : ℝ) + 1) ≤ a)
    (haC : 2 * (528 + 4 * (2 * (1 / 64 : ℝ) + 1) ^ 2 + 40 * (2 * (1 / 64 : ℝ) + 1)) ≤ a)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hC0 : 0 ≤ C)
    (hw : ‖w‖ = (1 / 32 : ℝ) * a) (hwre : -(a / 8) ≤ w.re) (hw0 : w ≠ 0)
    (hW : KummerFrame.wronskian a (w / (2 * (a : ℂ))) 1 ≠ 0)
    (hx : x ∈ Icc (3 / 4 : ℝ) (5 / 4))
    (hker : ∀ y : ℝ, 0 ≤ y →
      (y ≤ 1 / 2 → ‖KummerFrame.frameKernel a ν μ w x y‖ ≤ C * a ^ 4) ∧
      (1 / 2 ≤ y → y ≤ x → ‖KummerFrame.frameKernel a ν μ w x y‖ ≤ C) ∧
      (x ≤ y → ‖KummerFrame.frameKernel a ν μ w x y‖ ≤
        C * a * (1 + y) ^ 3 * Real.exp (-(a * (y ^ 2 - x ^ 2) / 2))))
    {u : 𝓗} (hu : u ∈ formDomain ha) :
    IntegrableOn (fun y => KummerFrame.frameKernel a ν μ w x y * ouRep ha u y) (Ioi 0) ∧
    ouRep ha (frameB ha hwre hw0 ν μ u) x =
      (ν : ℂ) * ouRep ha u x +
        ∫ y in Ioi 0, KummerFrame.frameKernel a ν μ w x y * ouRep ha u y := by
  have hx0 : 0 ≤ x := by linarith [hx.1]
  have ha1 : 1 ≤ a := by linarith
  have hμa : μ ≤ a := by linarith
  have hKsq := (frameKernel_weighted_sq_integrable ha1 hC0 hx hker).1
  have hKm := aestronglyMeasurable_frameKernel a ν μ w x
  have hpair := kernel_pairing_L2 ha measurableSet_Ioi subset_rfl hKm hKsq hu
  refine ⟨hpair.1, ?_⟩
  have hN : ∀ N : ℕ,
      ouRep ha (frameB ha hwre hw0 ν μ (hTrunc ha u N)) x =
        (ν : ℂ) * ouRep ha (hTrunc ha u N) x +
          ∫ y in Ioi 0, KummerFrame.frameKernel a ν μ w x y * ouRep ha (hTrunc ha u N) y := by
    intro N
    induction N with
    | zero =>
      simp only [hTrunc, Finset.range_zero, Finset.sum_empty, map_zero]
      rw [ouRep_zero ha hx0, mul_zero, zero_add,
        setIntegral_congr_fun measurableSet_Ioi (fun y hy => by
          rw [ouRep_zero ha (le_of_lt hy), mul_zero]), integral_zero]
    | succ N ih =>
      set c := ((hermiteBasis ha).repr u : ℕ → ℂ) N
      have hsplit : hTrunc ha u (N + 1) = hTrunc ha u N + c • hermiteBasis ha N := by
        simp [hTrunc, Finset.sum_range_succ, c]
      have h1 : hTrunc ha u N ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, hTrunc_mem ha u N⟩
      have h2 : c • hermiteBasis ha N ∈ formDomain ha :=
        smul_mem_formDomain ha c (mem_formDomain_of_ouDomain ha ⟨_, hermiteBasis_mem_ouDomain ha N⟩)
      have h12 : hTrunc ha u (N + 1) ∈ formDomain ha :=
        mem_formDomain_of_ouDomain ha ⟨_, hTrunc_mem ha u (N + 1)⟩
      have hB1 := (frameB_form_bound ha hwre hw0 hν1 hν2 hμ0 hμa h1).1
      have hB2 := (frameB_form_bound ha hwre hw0 hν1 hν2 hμ0 hμa h2).1
      have hB12 := (frameB_form_bound ha hwre hw0 hν1 hν2 hμ0 hμa h12).1
      have hBn := (frameB_form_bound ha hwre hw0 hν1 hν2 hμ0 hμa
        (mem_formDomain_of_ouDomain ha ⟨_, hermiteBasis_mem_ouDomain ha N⟩)).1
      have hcBn := smul_mem_formDomain ha c hBn
      obtain ⟨hi_n, h_n⟩ := frameKernel_hermFun_integral (ν := ν) (μ := μ)
        ha ha800 haB haC hw hwre hw0 hW hx N
      have hpairN := (kernel_pairing_L2 ha measurableSet_Ioi subset_rfl hKm hKsq h1).1
      rw [hsplit, map_add, map_smul,
        ouRep_add_of_mem ha hB1 hcBn (add_mem_formDomain ha hB1 hcBn) hx0,
        ouRep_smul_of_mem ha c hBn hcBn hx0, ih, h_n,
        ouRep_add_of_mem ha h1 h2 (add_mem_formDomain ha h1 h2) hx0,
        ouRep_smul_of_mem ha c (mem_formDomain_of_ouDomain ha ⟨_, hermiteBasis_mem_ouDomain ha N⟩) h2 hx0,
        ouRep_hermiteBasis ha N hx0]
      have hint_eq : ∫ y in Ioi 0, KummerFrame.frameKernel a ν μ w x y *
            ouRep ha (hTrunc ha u N + c • hermiteBasis ha N) y =
          (∫ y in Ioi 0, KummerFrame.frameKernel a ν μ w x y * ouRep ha (hTrunc ha u N) y) +
            c * ∫ y in Ioi 0, KummerFrame.frameKernel a ν μ w x y * (hermFun a N y : ℂ) := by
        rw [← integral_const_mul, ← integral_add hpairN (hi_n.const_mul c)]
        refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
        rw [ouRep_add_of_mem ha h1 h2 (by rwa [← hsplit]) (le_of_lt hy),
          ouRep_smul_of_mem ha c (mem_formDomain_of_ouDomain ha ⟨_, hermiteBasis_mem_ouDomain ha N⟩) h2 (le_of_lt hy),
          ouRep_hermiteBasis ha N (le_of_lt hy)]
        ring
      rw [hint_eq]; ring
  have hBu : frameB ha hwre hw0 ν μ u ∈ formDomain ha :=
    (frameB_form_bound ha hwre hw0 hν1 hν2 hμ0 hμa hu).1
  have hLHS : Tendsto (fun N => ouRep ha (frameB ha hwre hw0 ν μ (hTrunc ha u N)) x) atTop
      (𝓝 (ouRep ha (frameB ha hwre hw0 ν μ u) x)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h1 := tendsto_norm_sub_hTrunc ha u
    have h2 := tendsto_formNormSq_sub_hTrunc ha hu
    have hB_norm : Tendsto (fun N => ‖frameB ha hwre hw0 ν μ (u - hTrunc ha u N)‖) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => norm_nonneg _)
        (fun N => ContinuousLinearMap.le_opNorm _ _) ?_
      simpa using h1.const_mul ‖frameB ha hwre hw0 ν μ‖
    have hB_form : Tendsto (fun N => formNormSq ha (frameB ha hwre hw0 ν μ (u - hTrunc ha u N)))
        atTop (𝓝 0) := by
      refine squeeze_zero (g := fun N => 16 * formNormSq ha (u - hTrunc ha u N))
        (fun _ => formNormSq_nonneg' ha _) (fun N => ?_) ?_
      · exact (frameB_form_bound ha hwre hw0 hν1 hν2 hμ0 hμa
          (sub_mem_formDomain ha hu (mem_formDomain_of_ouDomain ha ⟨_, hTrunc_mem ha u N⟩))).2
      · simpa using h2.const_mul 16
    have hpow4 : Tendsto (fun N =>
        Real.exp (a * x ^ 2) * (4 * ‖frameB ha hwre hw0 ν μ (u - hTrunc ha u N)‖ ^ 2 *
          (formNormSq ha (frameB ha hwre hw0 ν μ (u - hTrunc ha u N)) +
            a / 2 * ‖frameB ha hwre hw0 ν μ (u - hTrunc ha u N)‖ ^ 2))) atTop (𝓝 0) := by
      have := (((hB_norm.pow 2).const_mul 4).mul
        (hB_form.add ((hB_norm.pow 2).const_mul (a / 2)))).const_mul (Real.exp (a * x ^ 2))
      simpa using this
    filter_upwards [(hpow4.eventually (gt_mem_nhds (pow_pos hε 4)))] with N hNlt
    rw [dist_comm, dist_eq_norm]
    have hmN := mem_formDomain_of_ouDomain ha ⟨_, hTrunc_mem ha u N⟩
    have hBN := (frameB_form_bound ha hwre hw0 hν1 hν2 hμ0 hμa hmN).1
    have hBsub := (frameB_form_bound ha hwre hw0 hν1 hν2 hμ0 hμa (sub_mem_formDomain ha hu hmN)).1
    rw [← ouRep_sub_of_mem ha hBu hBN (by rwa [← map_sub]) hx0, ← map_sub]
    have h4 := (norm_ouRep_pow_four_le ha hBsub hx0).trans_lt hNlt
    exact lt_of_pow_lt_pow_left₀ 4 hε.le h4
  have hRHS1 : Tendsto (fun N => (ν : ℂ) * ouRep ha (hTrunc ha u N) x) atTop
      (𝓝 ((ν : ℂ) * ouRep ha u x)) := by
    simp_rw [ouRep_hTrunc ha u _ hx0]
    exact (tendsto_partial_sum ha hu hx0).const_mul _
  have hRHS2 : Tendsto (fun N => ∫ y in Ioi 0,
        KummerFrame.frameKernel a ν μ w x y * ouRep ha (hTrunc ha u N) y) atTop
      (𝓝 (∫ y in Ioi 0, KummerFrame.frameKernel a ν μ w x y * ouRep ha u y)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero
      (g := fun N => Real.sqrt (∫ y in Ioi 0, ‖KummerFrame.frameKernel a ν μ w x y‖ ^ 2 / ouW a y) *
        ‖u - hTrunc ha u N‖) (fun _ => norm_nonneg _) (fun N => ?_) ?_
    · have hmN := mem_formDomain_of_ouDomain ha ⟨_, hTrunc_mem ha u N⟩
      have hsub := sub_mem_formDomain ha hu hmN
      have h1 := kernel_pairing_L2 ha measurableSet_Ioi subset_rfl hKm hKsq hsub
      have h2 := (kernel_pairing_L2 ha measurableSet_Ioi subset_rfl hKm hKsq hmN).1
      rw [norm_sub_rev, ← integral_sub hpair.1 h2]
      have heq : ∫ y in Ioi 0, (KummerFrame.frameKernel a ν μ w x y * ouRep ha u y -
            KummerFrame.frameKernel a ν μ w x y * ouRep ha (hTrunc ha u N) y) =
          ∫ y in Ioi 0, KummerFrame.frameKernel a ν μ w x y * ouRep ha (u - hTrunc ha u N) y := by
        refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
        rw [ouRep_sub_of_mem ha hu hmN hsub (le_of_lt hy)]; ring
      rw [heq]
      exact h1.2
    · simpa using (tendsto_norm_sub_hTrunc ha u).const_mul
        (Real.sqrt (∫ y in Ioi 0, ‖KummerFrame.frameKernel a ν μ w x y‖ ^ 2 / ouW a y))
  exact tendsto_nhds_unique hLHS ((hRHS1.add hRHS2).congr fun N => (hN N).symm)

end KummerBridge

end ThermoBlowup.CentralSp
