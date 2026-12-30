/-
# The Hermite form domain as a function space (point values)

For `u ∈ L²((0, ∞), e^{-ax²/2})` in the form domain of the Neumann Ornstein–Uhlenbeck operator
(`∑ 2an|cₙ|² < ∞`, `cₙ = ⟨hₙ, u⟩`), the Hermite partial sums `S_N = ∑_{n<N} cₙhₙ` converge
locally uniformly on `[0, ∞)`; the limit `ŷ` is a continuous representative of `u`, with the
point bound `|ŷ(x)| ≤ 2√2(‖u‖ + ‖u'‖)e^{a(x+1)²/4}` (Lemma `rc9:apriori` applied to the partial
sums, `‖S_N'‖² = ∑_{n<N} 2an|cₙ|²`). This is the first half of "the Hermite description of
`D(A₁)`" used in Proposition `rc9:Qfree`.
-/
import ThermoBlowup.FuelSpectral

open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate

namespace ThermoBlowup

variable {a : ℝ}

/-! ### Real Hermite sums -/

/-- `∑_{k∈s} c_k h_k(x)`. -/
noncomputable def hSum (a : ℝ) (c : ℕ → ℝ) (s : Finset ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ s, c k * hermFun a k x

/-- `∑_{k∈s} c_k h_k'(x)`. -/
noncomputable def hSumD (a : ℝ) (c : ℕ → ℝ) (s : Finset ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ s, c k * hermDeriv a k x

lemma hasDerivAt_hSum (ha : 0 ≤ a) (c : ℕ → ℝ) (s : Finset ℕ) (x : ℝ) :
    HasDerivAt (hSum a c s) (hSumD a c s x) x := by
  have := HasDerivAt.sum (u := s) (fun k _ => (hasDerivAt_hermFun ha k x).const_mul (c k))
  unfold hSum hSumD
  convert this using 1
  funext y; simp

lemma continuous_hSum (a : ℝ) (c : ℕ → ℝ) (s : Finset ℕ) : Continuous (hSum a c s) := by
  unfold hSum
  exact continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_hermFun a k)

lemma continuous_hSumD (a : ℝ) (c : ℕ → ℝ) (s : Finset ℕ) : Continuous (hSumD a c s) := by
  unfold hSumD
  exact continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_hermDeriv a k)

lemma memLp_hSum (ha : 0 < a) (c : ℕ → ℝ) (s : Finset ℕ) :
    MemLp (hSum a c s) 2 (ouMeasure a) := by
  have := memLp_finsetSum s (fun k _ => (memLp_hermFun_real ha k).const_mul (c k))
  convert this using 1
  funext x; simp [hSum]

lemma memLp_hSumD (ha : 0 < a) (c : ℕ → ℝ) (s : Finset ℕ) :
    MemLp (hSumD a c s) 2 (ouMeasure a) := by
  have := memLp_finsetSum s (fun k _ => (memLp_hermDeriv_real ha k).const_mul (c k))
  convert this using 1
  funext x; simp [hSumD]

/-- `∫_0^∞ (∑_{k∈s} c_kh_k)²m = ∑_{k∈s} c_k²`. -/
lemma integral_sq_hSum (ha : 0 < a) (c : ℕ → ℝ) (s : Finset ℕ) :
    ∫ x in Ioi 0, hSum a c s x ^ 2 * exp (-(a * x ^ 2) / 2) = ∑ k ∈ s, c k ^ 2 := by
  have hsq : ∀ x, hSum a c s x ^ 2 * exp (-(a * x ^ 2) / 2) =
      ∑ j ∈ s, ∑ k ∈ s, c j * c k * (ouW a x * (hermFun a j x * hermFun a k x)) := by
    intro x
    rw [hSum, sq, Finset.sum_mul_sum, ← ouW_eq_exp, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  simp_rw [hsq]
  have hint : ∀ j k, IntegrableOn (fun x => ouW a x * (hermFun a j x * hermFun a k x)) (Ioi 0) :=
    fun j k => integrableOn_ouW_mul_of_memLp ha (memLp_hermFun_real ha j)
      (memLp_hermFun_real ha k)
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ =>
    (hint j k).const_mul _))]
  have e : ∀ j ∈ s, ∫ x in Ioi 0, ∑ k ∈ s, c j * c k *
      (ouW a x * (hermFun a j x * hermFun a k x)) =
      ∑ k ∈ s, c j * c k * (if j = k then 1 else 0) := by
    intro j _
    rw [integral_finsetSum _ (fun k _ => (hint j k).const_mul _)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, integral_hermFun_mul ha]
  rw [Finset.sum_congr rfl e]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq s j, if_pos hj]; ring

/-- `∫_0^∞ (∑_{k∈s} c_kh_k')²m = ∑_{k∈s} 2akc_k²`. -/
lemma integral_sq_hSumD (ha : 0 < a) (c : ℕ → ℝ) (s : Finset ℕ) :
    ∫ x in Ioi 0, hSumD a c s x ^ 2 * exp (-(a * x ^ 2) / 2) = ∑ k ∈ s, 2 * a * k * c k ^ 2 := by
  have hsq : ∀ x, hSumD a c s x ^ 2 * exp (-(a * x ^ 2) / 2) =
      ∑ j ∈ s, ∑ k ∈ s, c j * c k * (ouW a x * (hermDeriv a j x * hermDeriv a k x)) := by
    intro x
    rw [hSumD, sq, Finset.sum_mul_sum, ← ouW_eq_exp, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  simp_rw [hsq]
  have hint : ∀ j k, IntegrableOn (fun x => ouW a x * (hermDeriv a j x * hermDeriv a k x))
      (Ioi 0) := fun j k => integrableOn_ouW_mul_of_memLp ha (memLp_hermDeriv_real ha j)
        (memLp_hermDeriv_real ha k)
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ =>
    (hint j k).const_mul _))]
  have e : ∀ j ∈ s, ∫ x in Ioi 0, ∑ k ∈ s, c j * c k *
      (ouW a x * (hermDeriv a j x * hermDeriv a k x)) =
      ∑ k ∈ s, c j * c k * (if j = k then 2 * a * k else 0) := by
    intro j _
    rw [integral_finsetSum _ (fun k _ => (hint j k).const_mul _)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, integral_hermDeriv_mul ha]
  rw [Finset.sum_congr rfl e]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq s j, if_pos hj]; ring

/-- **The point bound for Hermite sums** (Lemma `rc9:apriori` on `∑_{k∈s} c_kh_k`). -/
lemma abs_hSum_le (ha : 0 < a) (c : ℕ → ℝ) (s : Finset ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |hSum a c s x| ≤ √2 * (√(∑ k ∈ s, c k ^ 2) + √(∑ k ∈ s, 2 * a * k * c k ^ 2)) *
      exp (a * (x + 1) ^ 2 / 4) := by
  have i1 : IntegrableOn (fun t => hSum a c s t ^ 2 * exp (-(a * t ^ 2) / 2)) (Ioi 0) := by
    refine (integrableOn_ouW_mul_of_memLp ha (memLp_hSum ha c s) (memLp_hSum ha c s)).congr_fun
      (fun t _ => ?_) measurableSet_Ioi
    beta_reduce; rw [ouW_eq_exp]; ring
  have i2 : IntegrableOn (fun t => hSumD a c s t ^ 2 * exp (-(a * t ^ 2) / 2)) (Ioi 0) := by
    refine (integrableOn_ouW_mul_of_memLp ha (memLp_hSumD ha c s)
      (memLp_hSumD ha c s)).congr_fun (fun t _ => ?_) measurableSet_Ioi
    beta_reduce; rw [ouW_eq_exp]; ring
  have h := apriori_growth ha.le (fun t _ => hasDerivAt_hSum ha.le c s t)
    (continuous_hSumD a c s) i1 i2 hx
  rwa [integral_sq_hSum ha, integral_sq_hSumD ha] at h

/-! ### Limits of the partial sums -/

/-- The tail `∑_{k≥M} f_k` bounds the finite sums over `[M, N)`. -/
lemma sum_Ico_le_tail {f : ℕ → ℝ} (hf0 : ∀ k, 0 ≤ f k) (hf : Summable f) (M N : ℕ) :
    ∑ k ∈ Finset.Ico M N, f k ≤ ∑' k, f (k + M) := by
  rw [Finset.sum_Ico_eq_sum_range]
  have hs : Summable fun k => f (k + M) := (summable_nat_add_iff M).mpr hf
  calc ∑ k ∈ Finset.range (N - M), f (M + k) = ∑ k ∈ Finset.range (N - M), f (k + M) := by
        refine Finset.sum_congr rfl fun k _ => by rw [add_comm]
    _ ≤ ∑' k, f (k + M) := hs.sum_le_tsum _ (fun k _ => hf0 _)

lemma hSum_range_sub (c : ℕ → ℝ) {M N : ℕ} (h : M ≤ N) (x : ℝ) :
    hSum a c (Finset.range N) x - hSum a c (Finset.range M) x = hSum a c (Finset.Ico M N) x := by
  unfold hSum
  rw [← Finset.sum_range_add_sum_Ico _ h]; ring

/-- The uniform tail bound on `[0, R]`. -/
noncomputable def tailB (a : ℝ) (c : ℕ → ℝ) (M : ℕ) (R : ℝ) : ℝ :=
  √2 * (√(∑' k, c (k + M) ^ 2) + √(∑' k, 2 * a * ((k + M : ℕ) : ℝ) * c (k + M) ^ 2)) *
    exp (a * (R + 1) ^ 2 / 4)

lemma tailB_tendsto (c : ℕ → ℝ) (h1 : Summable fun k => c k ^ 2)
    (h2 : Summable fun k : ℕ => 2 * a * k * c k ^ 2) (R : ℝ) :
    Tendsto (fun M => tailB a c M R) atTop (𝓝 0) := by
  have t1 := tendsto_sum_nat_add (fun k => c k ^ 2)
  have t2 := tendsto_sum_nat_add (fun k : ℕ => 2 * a * k * c k ^ 2)
  have s1 := (Real.continuous_sqrt.tendsto 0).comp t1
  have s2 := (Real.continuous_sqrt.tendsto 0).comp t2
  rw [Real.sqrt_zero] at s1 s2
  have := ((s1.add s2).const_mul (√2)).mul_const (exp (a * (R + 1) ^ 2 / 4))
  simp only [add_zero, mul_zero, zero_mul] at this
  refine Tendsto.congr (fun M => ?_) this
  simp only [Function.comp_apply, tailB]

/-- **The difference bound**: `|S_N(x) - S_M(x)| ≤ tailB(M, R)` for `M ≤ N`, `x ∈ [0, R]`. -/
lemma abs_hSum_sub_le (ha : 0 < a) (c : ℕ → ℝ) (h1 : Summable fun k => c k ^ 2)
    (h2 : Summable fun k : ℕ => 2 * a * k * c k ^ 2) {M N : ℕ} (hMN : M ≤ N) {x R : ℝ}
    (hx : 0 ≤ x) (hxR : x ≤ R) :
    |hSum a c (Finset.range N) x - hSum a c (Finset.range M) x| ≤ tailB a c M R := by
  rw [hSum_range_sub c hMN]
  refine (abs_hSum_le ha c _ hx).trans ?_
  unfold tailB
  have e1 := sum_Ico_le_tail (f := fun k => c k ^ 2) (fun k => sq_nonneg _) h1 M N
  have e2 := sum_Ico_le_tail (f := fun k : ℕ => 2 * a * k * c k ^ 2)
    (fun k => by have := ha.le; positivity) h2 M N
  have hexp : exp (a * (x + 1) ^ 2 / 4) ≤ exp (a * (R + 1) ^ 2 / 4) := by
    apply exp_le_exp.mpr
    have : (x + 1) ^ 2 ≤ (R + 1) ^ 2 := by nlinarith
    have := ha.le
    nlinarith
  have hs1 := Real.sqrt_le_sqrt e1
  have hs2 := Real.sqrt_le_sqrt e2
  gcongr

/-- The limit `ŷ(x) = lim S_N(x)`. -/
noncomputable def hLim (a : ℝ) (c : ℕ → ℝ) (x : ℝ) : ℝ :=
  limUnder atTop fun N => hSum a c (Finset.range N) x

lemma tendsto_hLim (ha : 0 < a) (c : ℕ → ℝ) (h1 : Summable fun k => c k ^ 2)
    (h2 : Summable fun k : ℕ => 2 * a * k * c k ^ 2) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun N => hSum a c (Finset.range N) x) atTop (𝓝 (hLim a c x)) := by
  have hc : CauchySeq fun N => hSum a c (Finset.range N) x := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    have ht := tailB_tendsto c h1 h2 x
    obtain ⟨M, hM⟩ := (ht.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
    refine ⟨M, fun N hN => ?_⟩
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (abs_hSum_sub_le ha c h1 h2 hN hx le_rfl) (hM M le_rfl)
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hc)

lemma abs_hLim_sub_le (ha : 0 < a) (c : ℕ → ℝ) (h1 : Summable fun k => c k ^ 2)
    (h2 : Summable fun k : ℕ => 2 * a * k * c k ^ 2) (M : ℕ) {x R : ℝ} (hx : 0 ≤ x)
    (hxR : x ≤ R) : |hLim a c x - hSum a c (Finset.range M) x| ≤ tailB a c M R := by
  have ht := (tendsto_hLim ha c h1 h2 hx).sub_const (hSum a c (Finset.range M) x)
  have ha' := (continuous_abs.tendsto _).comp ht
  refine le_of_tendsto ha' ?_
  rw [eventually_atTop]
  exact ⟨M, fun N hN => abs_hSum_sub_le ha c h1 h2 hN hx hxR⟩

lemma continuousOn_hLim (ha : 0 < a) (c : ℕ → ℝ) (h1 : Summable fun k => c k ^ 2)
    (h2 : Summable fun k : ℕ => 2 * a * k * c k ^ 2) : ContinuousOn (hLim a c) (Ici 0) := by
  intro x hx
  have hx0 : (0 : ℝ) ≤ x := hx
  have hU : TendstoUniformlyOn (fun N => hSum a c (Finset.range N)) (hLim a c) atTop
      (Icc 0 (x + 1)) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have ht := tailB_tendsto c h1 h2 (x + 1)
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with M hM
    intro t ht'
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (abs_hLim_sub_le ha c h1 h2 M ht'.1 ht'.2) hM
  have hc : ContinuousOn (hLim a c) (Icc 0 (x + 1)) :=
    hU.continuousOn (Frequently.of_forall fun N => (continuous_hSum a c _).continuousOn)
  have hmem : Icc 0 (x + 1) ∈ 𝓝[Ici 0] x := by
    rw [mem_nhdsWithin]
    refine ⟨Iio (x + 1), isOpen_Iio, by simp, fun t ht => ⟨ht.2, le_of_lt ht.1⟩⟩
  exact (hc x ⟨hx0, by linarith⟩).mono_of_mem_nhdsWithin hmem

lemma abs_hLim_le (ha : 0 < a) (c : ℕ → ℝ) (h1 : Summable fun k => c k ^ 2)
    (h2 : Summable fun k : ℕ => 2 * a * k * c k ^ 2) {x : ℝ} (hx : 0 ≤ x) :
    |hLim a c x| ≤ √2 * (√(∑' k, c k ^ 2) + √(∑' k : ℕ, 2 * a * k * c k ^ 2)) *
      exp (a * (x + 1) ^ 2 / 4) := by
  have ht := (continuous_abs.tendsto _).comp (tendsto_hLim ha c h1 h2 hx)
  refine le_of_tendsto ht (Eventually.of_forall fun N => ?_)
  refine (abs_hSum_le ha c _ hx).trans ?_
  have e1 : ∑ k ∈ Finset.range N, c k ^ 2 ≤ ∑' k, c k ^ 2 :=
    h1.sum_le_tsum _ (fun k _ => sq_nonneg _)
  have e2 : ∑ k ∈ Finset.range N, 2 * a * k * c k ^ 2 ≤ ∑' k : ℕ, 2 * a * k * c k ^ 2 :=
    h2.sum_le_tsum _ (fun k _ => by have := ha.le; positivity)
  have hs1 := Real.sqrt_le_sqrt e1
  have hs2 := Real.sqrt_le_sqrt e2
  gcongr


/-! ### The continuous representative of an element of the form domain -/

section Complex

/-- The real parts of the Hermite coefficients. -/
noncomputable def cRe (ha : 0 < a) (u : Lp ℂ 2 (ouMeasure a)) (k : ℕ) : ℝ :=
  (((hermiteBasis ha).repr u : ℕ → ℂ) k).re

/-- The imaginary parts of the Hermite coefficients. -/
noncomputable def cIm (ha : 0 < a) (u : Lp ℂ 2 (ouMeasure a)) (k : ℕ) : ℝ :=
  (((hermiteBasis ha).repr u : ℕ → ℂ) k).im

lemma re_sq_le_norm_sq (z : ℂ) : z.re ^ 2 ≤ ‖z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith [sq_nonneg z.im]

lemma im_sq_le_norm_sq (z : ℂ) : z.im ^ 2 ≤ ‖z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith [sq_nonneg z.re]

lemma summable_cRe (ha : 0 < a) (u : Lp ℂ 2 (ouMeasure a)) :
    Summable fun k => cRe ha u k ^ 2 :=
  (summable_repr_sq ha u).of_nonneg_of_le (fun k => sq_nonneg _) fun k => re_sq_le_norm_sq _

lemma summable_cIm (ha : 0 < a) (u : Lp ℂ 2 (ouMeasure a)) :
    Summable fun k => cIm ha u k ^ 2 :=
  (summable_repr_sq ha u).of_nonneg_of_le (fun k => sq_nonneg _) fun k => im_sq_le_norm_sq _

lemma summable_cRe_form (ha : 0 < a) {u : Lp ℂ 2 (ouMeasure a)} (hu : u ∈ formDomain ha) :
    Summable fun k : ℕ => 2 * a * k * cRe ha u k ^ 2 :=
  (show Summable _ from hu).of_nonneg_of_le (fun k => by have := ha.le; positivity)
    fun k => mul_le_mul_of_nonneg_left (re_sq_le_norm_sq _) (by have := ha.le; positivity)

lemma summable_cIm_form (ha : 0 < a) {u : Lp ℂ 2 (ouMeasure a)} (hu : u ∈ formDomain ha) :
    Summable fun k : ℕ => 2 * a * k * cIm ha u k ^ 2 :=
  (show Summable _ from hu).of_nonneg_of_le (fun k => by have := ha.le; positivity)
    fun k => mul_le_mul_of_nonneg_left (im_sq_le_norm_sq _) (by have := ha.le; positivity)

/-- **The continuous representative** `ŷ = lim ∑_{n<N}cₙhₙ` of `u`. -/
noncomputable def ouRep (ha : 0 < a) (u : Lp ℂ 2 (ouMeasure a)) (x : ℝ) : ℂ :=
  (hLim a (cRe ha u) x : ℂ) + (hLim a (cIm ha u) x : ℂ) * Complex.I

lemma partial_sum_split (ha : 0 < a) (u : Lp ℂ 2 (ouMeasure a)) (N : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range N, ((hermiteBasis ha).repr u : ℕ → ℂ) k * (hermFun a k x : ℂ) =
      (hSum a (cRe ha u) (Finset.range N) x : ℂ) +
        (hSum a (cIm ha u) (Finset.range N) x : ℂ) * Complex.I := by
  unfold hSum cRe cIm
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  conv_lhs => rw [← Complex.re_add_im (((hermiteBasis ha).repr u : ℕ → ℂ) k)]
  ring

lemma tendsto_partial_sum (ha : 0 < a) {u : Lp ℂ 2 (ouMeasure a)} (hu : u ∈ formDomain ha)
    {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun N => ∑ k ∈ Finset.range N, ((hermiteBasis ha).repr u : ℕ → ℂ) k *
      (hermFun a k x : ℂ)) atTop (𝓝 (ouRep ha u x)) := by
  simp_rw [partial_sum_split ha u]
  have h1 := tendsto_hLim ha (cRe ha u) (summable_cRe ha u) (summable_cRe_form ha hu) hx
  have h2 := tendsto_hLim ha (cIm ha u) (summable_cIm ha u) (summable_cIm_form ha hu) hx
  exact ((Complex.continuous_ofReal.tendsto _).comp h1).add
    (((Complex.continuous_ofReal.tendsto _).comp h2).mul_const Complex.I)

lemma continuousOn_ouRep (ha : 0 < a) {u : Lp ℂ 2 (ouMeasure a)} (hu : u ∈ formDomain ha) :
    ContinuousOn (ouRep ha u) (Ici 0) := by
  have h1 := continuousOn_hLim ha (cRe ha u) (summable_cRe ha u) (summable_cRe_form ha hu)
  have h2 := continuousOn_hLim ha (cIm ha u) (summable_cIm ha u) (summable_cIm_form ha hu)
  exact (Complex.continuous_ofReal.comp_continuousOn h1).add
    ((Complex.continuous_ofReal.comp_continuousOn h2).mul continuousOn_const)

lemma norm_ouRep_le (ha : 0 < a) {u : Lp ℂ 2 (ouMeasure a)} (hu : u ∈ formDomain ha) {x : ℝ}
    (hx : 0 ≤ x) :
    ‖ouRep ha u x‖ ≤ 2 * √2 * (‖u‖ + √(formNormSq ha u)) * exp (a * (x + 1) ^ 2 / 4) := by
  have hn : ∑' k, ‖((hermiteBasis ha).repr u : ℕ → ℂ) k‖ ^ 2 = ‖u‖ ^ 2 :=
    (norm_sq_eq_tsum_repr ha u).symm
  have hRe : √(∑' k, cRe ha u k ^ 2) ≤ ‖u‖ := by
    rw [Real.sqrt_le_left (norm_nonneg _), ← hn]
    exact (summable_cRe ha u).tsum_le_tsum (fun k => re_sq_le_norm_sq _) (summable_repr_sq ha u)
  have hIm : √(∑' k, cIm ha u k ^ 2) ≤ ‖u‖ := by
    rw [Real.sqrt_le_left (norm_nonneg _), ← hn]
    exact (summable_cIm ha u).tsum_le_tsum (fun k => im_sq_le_norm_sq _) (summable_repr_sq ha u)
  have hRe2 : √(∑' k : ℕ, 2 * a * k * cRe ha u k ^ 2) ≤ √(formNormSq ha u) :=
    Real.sqrt_le_sqrt ((summable_cRe_form ha hu).tsum_le_tsum
      (fun k => mul_le_mul_of_nonneg_left (re_sq_le_norm_sq _) (by have := ha.le; positivity))
      hu)
  have hIm2 : √(∑' k : ℕ, 2 * a * k * cIm ha u k ^ 2) ≤ √(formNormSq ha u) :=
    Real.sqrt_le_sqrt ((summable_cIm_form ha hu).tsum_le_tsum
      (fun k => mul_le_mul_of_nonneg_left (im_sq_le_norm_sq _) (by have := ha.le; positivity))
      hu)
  have b1 := abs_hLim_le ha (cRe ha u) (summable_cRe ha u) (summable_cRe_form ha hu) hx
  have b2 := abs_hLim_le ha (cIm ha u) (summable_cIm ha u) (summable_cIm_form ha hu) hx
  have he := exp_pos (a * (x + 1) ^ 2 / 4)
  have hs2 : 0 ≤ √2 := Real.sqrt_nonneg 2
  have c1 : |hLim a (cRe ha u) x| ≤ √2 * (‖u‖ + √(formNormSq ha u)) * exp (a * (x + 1) ^ 2 / 4) :=
    b1.trans (by gcongr)
  have c2 : |hLim a (cIm ha u) x| ≤ √2 * (‖u‖ + √(formNormSq ha u)) * exp (a * (x + 1) ^ 2 / 4) :=
    b2.trans (by gcongr)
  calc ‖ouRep ha u x‖ ≤ ‖(hLim a (cRe ha u) x : ℂ)‖ + ‖(hLim a (cIm ha u) x : ℂ) * Complex.I‖ :=
        norm_add_le _ _
    _ = |hLim a (cRe ha u) x| + |hLim a (cIm ha u) x| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ _ := by linarith

/-- The Hermite partial sums as elements of `𝓗` are represented by the function partial sums. -/
lemma coeFn_partial_sum (ha : 0 < a) (u : Lp ℂ 2 (ouMeasure a)) (N : ℕ) :
    ((∑ k ∈ Finset.range N, ((hermiteBasis ha).repr u : ℕ → ℂ) k • hermiteBasis ha k :
      Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun x => ∑ k ∈ Finset.range N, ((hermiteBasis ha).repr u : ℕ → ℂ) k *
        (hermFun a k x : ℂ) := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact Lp.coeFn_zero _ _ _
  | succ N ih =>
    simp only [Finset.sum_range_succ]
    filter_upwards [Lp.coeFn_add (∑ k ∈ Finset.range N, ((hermiteBasis ha).repr u : ℕ → ℂ) k •
        hermiteBasis ha k) (((hermiteBasis ha).repr u : ℕ → ℂ) N • hermiteBasis ha N),
      Lp.coeFn_smul (((hermiteBasis ha).repr u : ℕ → ℂ) N) (hermiteBasis ha N : Lp ℂ 2 _), ih,
      hermiteBasis_apply ha N] with x h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, smul_eq_mul]

/-- **Elements of the form domain have a continuous representative**: for `u` with
`∑ 2an|cₙ|² < ∞`, the Hermite partial sums converge on `[0, ∞)` to a continuous `ŷ` with
`u = ŷ` a.e. and `|ŷ(x)| ≤ 2√2(‖u‖ + ‖u'‖)e^{a(x+1)²/4}`. -/
theorem ouRep_spec (ha : 0 < a) {u : Lp ℂ 2 (ouMeasure a)} (hu : u ∈ formDomain ha) :
    ContinuousOn (ouRep ha u) (Ici 0) ∧ (u : ℝ → ℂ) =ᵐ[ouMeasure a] ouRep ha u ∧
      (∀ x, 0 ≤ x → ‖ouRep ha u x‖ ≤
        2 * √2 * (‖u‖ + √(formNormSq ha u)) * exp (a * (x + 1) ^ 2 / 4)) ∧
      ∀ x, 0 ≤ x → Tendsto (fun N => ∑ k ∈ Finset.range N,
        ((hermiteBasis ha).repr u : ℕ → ℂ) k * (hermFun a k x : ℂ)) atTop
          (𝓝 (ouRep ha u x)) := by
  refine ⟨continuousOn_ouRep ha hu, ?_, fun x hx => norm_ouRep_le ha hu hx,
    fun x hx => tendsto_partial_sum ha hu hx⟩
  have hL := ((hermiteBasis ha).hasSum_repr u).tendsto_sum_nat
  have hM := tendstoInMeasure_of_tendsto_Lp hL
  obtain ⟨ns, hns, hae⟩ := hM.exists_seq_tendsto_ae
  have hall : ∀ᵐ x ∂(ouMeasure a), ∀ N,
      ((∑ k ∈ Finset.range N, ((hermiteBasis ha).repr u : ℕ → ℂ) k • hermiteBasis ha k :
        Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) x =
        ∑ k ∈ Finset.range N, ((hermiteBasis ha).repr u : ℕ → ℂ) k * (hermFun a k x : ℂ) :=
    ae_all_iff.mpr fun N => coeFn_partial_sum ha u N
  filter_upwards [hae, hall, ae_ouMeasure_of_pos (b := a) fun x hx => hx] with x h1 h2 h3
  simp only [h2] at h1
  exact tendsto_nhds_unique h1 ((tendsto_partial_sum ha hu h3.le).comp hns.tendsto_atTop)

end Complex


/-! ### A generic limit lemma for Hermite-type sums -/

/-- The hypotheses of the limit argument: finite sums `F s` with nonnegative summable weights
and the point bound of Lemma `rc9:apriori`. -/
structure SumBound (a : ℝ) (F : Finset ℕ → ℝ → ℝ) (w1 w2 : ℕ → ℝ) : Prop where
  nonneg1 : ∀ k, 0 ≤ w1 k
  nonneg2 : ∀ k, 0 ≤ w2 k
  sum1 : Summable w1
  sum2 : Summable w2
  sub : ∀ M N, M ≤ N → ∀ x, F (Finset.range N) x - F (Finset.range M) x = F (Finset.Ico M N) x
  bound : ∀ s x, 0 ≤ x →
    |F s x| ≤ √2 * (√(∑ k ∈ s, w1 k) + √(∑ k ∈ s, w2 k)) * exp (a * (x + 1) ^ 2 / 4)
  cont : ∀ s, Continuous (F s)

namespace SumBound

variable {F : Finset ℕ → ℝ → ℝ} {w1 w2 : ℕ → ℝ}

/-- The tail bound on `[0, R]`. -/
noncomputable def tail (a : ℝ) (w1 w2 : ℕ → ℝ) (M : ℕ) (R : ℝ) : ℝ :=
  √2 * (√(∑' k, w1 (k + M)) + √(∑' k, w2 (k + M))) * exp (a * (R + 1) ^ 2 / 4)

lemma tail_tendsto (H : SumBound a F w1 w2) (R : ℝ) :
    Tendsto (fun M => tail a w1 w2 M R) atTop (𝓝 0) := by
  have t1 := tendsto_sum_nat_add w1
  have t2 := tendsto_sum_nat_add w2
  have s1 := (Real.continuous_sqrt.tendsto 0).comp t1
  have s2 := (Real.continuous_sqrt.tendsto 0).comp t2
  rw [Real.sqrt_zero] at s1 s2
  have := ((s1.add s2).const_mul (√2)).mul_const (exp (a * (R + 1) ^ 2 / 4))
  simp only [add_zero, mul_zero, zero_mul] at this
  refine Tendsto.congr (fun M => ?_) this
  simp only [Function.comp_apply, tail]

lemma sub_le (H : SumBound a F w1 w2) {M N : ℕ} (hMN : M ≤ N) {x R : ℝ} (hx : 0 ≤ x)
    (hxR : x ≤ R) (ha : 0 ≤ a) :
    |F (Finset.range N) x - F (Finset.range M) x| ≤ tail a w1 w2 M R := by
  rw [H.sub M N hMN x]
  refine (H.bound _ x hx).trans ?_
  unfold tail
  have e1 := sum_Ico_le_tail H.nonneg1 H.sum1 M N
  have e2 := sum_Ico_le_tail H.nonneg2 H.sum2 M N
  have hexp : exp (a * (x + 1) ^ 2 / 4) ≤ exp (a * (R + 1) ^ 2 / 4) := by
    apply exp_le_exp.mpr
    have : (x + 1) ^ 2 ≤ (R + 1) ^ 2 := by nlinarith
    nlinarith
  have hs1 := Real.sqrt_le_sqrt e1
  have hs2 := Real.sqrt_le_sqrt e2
  gcongr

/-- The limit `lim_N F(range N)(x)`. -/
noncomputable def lim (F : Finset ℕ → ℝ → ℝ) (x : ℝ) : ℝ :=
  limUnder atTop fun N => F (Finset.range N) x

lemma tendsto_lim (H : SumBound a F w1 w2) (ha : 0 ≤ a) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun N => F (Finset.range N) x) atTop (𝓝 (lim F x)) := by
  have hc : CauchySeq fun N => F (Finset.range N) x := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨M, hM⟩ := ((H.tail_tendsto x).eventually (gt_mem_nhds hε)).exists_forall_of_atTop
    refine ⟨M, fun N hN => ?_⟩
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (H.sub_le hN hx le_rfl ha) (hM M le_rfl)
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hc)

lemma lim_sub_le (H : SumBound a F w1 w2) (ha : 0 ≤ a) (M : ℕ) {x R : ℝ} (hx : 0 ≤ x)
    (hxR : x ≤ R) : |lim F x - F (Finset.range M) x| ≤ tail a w1 w2 M R := by
  have ht := (H.tendsto_lim ha hx).sub_const (F (Finset.range M) x)
  have ha' := (continuous_abs.tendsto _).comp ht
  refine le_of_tendsto ha' ?_
  rw [eventually_atTop]
  exact ⟨M, fun N hN => H.sub_le hN hx hxR ha⟩

lemma tendstoUniformlyOn (H : SumBound a F w1 w2) (ha : 0 ≤ a) (R : ℝ) :
    TendstoUniformlyOn (fun N => F (Finset.range N)) (lim F) atTop (Icc 0 R) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(H.tail_tendsto R).eventually (gt_mem_nhds hε)] with M hM
  intro t ht'
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (H.lim_sub_le ha M ht'.1 ht'.2) hM

lemma continuousOn_lim (H : SumBound a F w1 w2) (ha : 0 ≤ a) : ContinuousOn (lim F) (Ici 0) := by
  intro x hx
  have hx0 : (0 : ℝ) ≤ x := hx
  have hc : ContinuousOn (lim F) (Icc 0 (x + 1)) :=
    (H.tendstoUniformlyOn ha (x + 1)).continuousOn
      (Frequently.of_forall fun N => (H.cont _).continuousOn)
  have hmem : Icc 0 (x + 1) ∈ 𝓝[Ici 0] x := by
    rw [mem_nhdsWithin]
    refine ⟨Iio (x + 1), isOpen_Iio, by simp, fun t ht => ⟨ht.2, le_of_lt ht.1⟩⟩
  exact (hc x ⟨hx0, by linarith⟩).mono_of_mem_nhdsWithin hmem

end SumBound

/-! ### Second derivatives of the Hermite functions -/

lemma hermDeriv2_zero (x : ℝ) : hermDeriv2 a 0 x = 0 := by simp [hermDeriv2]

lemma continuous_hermDeriv2' (a : ℝ) (n : ℕ) : Continuous (hermDeriv2 a n) := by
  unfold hermDeriv2
  exact (continuous_const.mul ((Polynomial.continuous_aeval _).comp (by fun_prop))).div_const _

lemma memLp_hermDeriv2_real (ha : 0 < a) (n : ℕ) : MemLp (hermDeriv2 a n) 2 (ouMeasure a) := by
  rcases n with _ | n
  · have : hermDeriv2 a 0 = fun _ => 0 := funext fun x => hermDeriv2_zero x
    rw [this]; exact MemLp.zero' (ε := ℝ)
  · have := (memLp_hermFun_real ha n).const_mul (a * √((2 * (n : ℝ) + 2) * (2 * n + 1)))
    convert this using 1
    funext x; rw [hermFun_second ha]

/-- `∫_0^∞ h_j''h_k''m = δ_{jk}a²(2k)(2k - 1)`. -/
theorem integral_hermDeriv2_mul (ha : 0 < a) (j k : ℕ) :
    ∫ x in Ioi 0, ouW a x * (hermDeriv2 a j x * hermDeriv2 a k x) =
      if j = k then a ^ 2 * (2 * k) * (2 * k - 1) else 0 := by
  rcases j with _ | j
  · simp only [hermDeriv2_zero, zero_mul, mul_zero, integral_zero]
    split_ifs with h
    · subst h; simp
    · rfl
  rcases k with _ | k
  · simp only [hermDeriv2_zero, mul_zero, integral_zero]
    simp
  simp_rw [hermFun_second ha]
  have e : ∀ x, ouW a x * (a * √((2 * (j : ℝ) + 2) * (2 * j + 1)) * hermFun a j x *
      (a * √((2 * (k : ℝ) + 2) * (2 * k + 1)) * hermFun a k x)) =
      (a * √((2 * (j : ℝ) + 2) * (2 * j + 1)) * (a * √((2 * (k : ℝ) + 2) * (2 * k + 1)))) *
        (ouW a x * (hermFun a j x * hermFun a k x)) := fun x => by ring
  simp_rw [e]
  rw [integral_const_mul, integral_hermFun_mul ha]
  by_cases hjk : j = k
  · subst hjk
    rw [if_pos rfl, if_pos rfl, mul_one]
    have hs : √((2 * (j : ℝ) + 2) * (2 * j + 1)) * √((2 * (j : ℝ) + 2) * (2 * j + 1)) =
        (2 * (j : ℝ) + 2) * (2 * j + 1) := Real.mul_self_sqrt (by positivity)
    push_cast
    nlinarith [hs]
  · rw [if_neg hjk, if_neg (by omega), mul_zero]

/-- `∑_{k∈s} c_k h_k''(x)`. -/
noncomputable def hSumD2 (a : ℝ) (c : ℕ → ℝ) (s : Finset ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ s, c k * hermDeriv2 a k x

lemma hasDerivAt_hSumD (ha : 0 ≤ a) (c : ℕ → ℝ) (s : Finset ℕ) (x : ℝ) :
    HasDerivAt (hSumD a c s) (hSumD2 a c s x) x := by
  have := HasDerivAt.sum (u := s) (fun k _ => (hasDerivAt_hermDeriv ha k x).const_mul (c k))
  unfold hSumD hSumD2
  convert this using 1
  funext y; simp

lemma continuous_hSumD2 (a : ℝ) (c : ℕ → ℝ) (s : Finset ℕ) : Continuous (hSumD2 a c s) := by
  unfold hSumD2
  exact continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_hermDeriv2' a k)

lemma memLp_hSumD2 (ha : 0 < a) (c : ℕ → ℝ) (s : Finset ℕ) :
    MemLp (hSumD2 a c s) 2 (ouMeasure a) := by
  have := memLp_finsetSum s (fun k _ => (memLp_hermDeriv2_real ha k).const_mul (c k))
  convert this using 1
  funext x; simp [hSumD2]

lemma integral_sq_hSumD2 (ha : 0 < a) (c : ℕ → ℝ) (s : Finset ℕ) :
    ∫ x in Ioi 0, hSumD2 a c s x ^ 2 * exp (-(a * x ^ 2) / 2) =
      ∑ k ∈ s, a ^ 2 * (2 * k) * (2 * k - 1) * c k ^ 2 := by
  have hsq : ∀ x, hSumD2 a c s x ^ 2 * exp (-(a * x ^ 2) / 2) =
      ∑ j ∈ s, ∑ k ∈ s, c j * c k * (ouW a x * (hermDeriv2 a j x * hermDeriv2 a k x)) := by
    intro x
    rw [hSumD2, sq, Finset.sum_mul_sum, ← ouW_eq_exp, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  simp_rw [hsq]
  have hint : ∀ j k, IntegrableOn (fun x => ouW a x * (hermDeriv2 a j x * hermDeriv2 a k x))
      (Ioi 0) := fun j k => integrableOn_ouW_mul_of_memLp ha (memLp_hermDeriv2_real ha j)
        (memLp_hermDeriv2_real ha k)
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ =>
    (hint j k).const_mul _))]
  have e : ∀ j ∈ s, ∫ x in Ioi 0, ∑ k ∈ s, c j * c k *
      (ouW a x * (hermDeriv2 a j x * hermDeriv2 a k x)) =
      ∑ k ∈ s, c j * c k * (if j = k then a ^ 2 * (2 * k) * (2 * k - 1) else 0) := by
    intro j _
    rw [integral_finsetSum _ (fun k _ => (hint j k).const_mul _)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, integral_hermDeriv2_mul ha]
  rw [Finset.sum_congr rfl e]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq s j, if_pos hj]; ring

lemma abs_hSumD_le (ha : 0 < a) (c : ℕ → ℝ) (s : Finset ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |hSumD a c s x| ≤ √2 * (√(∑ k ∈ s, 2 * a * k * c k ^ 2) +
      √(∑ k ∈ s, a ^ 2 * (2 * k) * (2 * k - 1) * c k ^ 2)) * exp (a * (x + 1) ^ 2 / 4) := by
  have i1 : IntegrableOn (fun t => hSumD a c s t ^ 2 * exp (-(a * t ^ 2) / 2)) (Ioi 0) := by
    refine (integrableOn_ouW_mul_of_memLp ha (memLp_hSumD ha c s)
      (memLp_hSumD ha c s)).congr_fun (fun t _ => ?_) measurableSet_Ioi
    beta_reduce; rw [ouW_eq_exp]; ring
  have i2 : IntegrableOn (fun t => hSumD2 a c s t ^ 2 * exp (-(a * t ^ 2) / 2)) (Ioi 0) := by
    refine (integrableOn_ouW_mul_of_memLp ha (memLp_hSumD2 ha c s)
      (memLp_hSumD2 ha c s)).congr_fun (fun t _ => ?_) measurableSet_Ioi
    beta_reduce; rw [ouW_eq_exp]; ring
  have h := apriori_growth ha.le (fun t _ => hasDerivAt_hSumD ha.le c s t)
    (continuous_hSumD2 a c s) i1 i2 hx
  rwa [integral_sq_hSumD ha, integral_sq_hSumD2 ha] at h

/-- The derivative sums satisfy the hypotheses of the limit argument. -/
lemma sumBound_hSumD (ha : 0 < a) (c : ℕ → ℝ) (h2 : Summable fun k : ℕ => 2 * a * k * c k ^ 2)
    (h3 : Summable fun k : ℕ => a ^ 2 * (2 * k) * (2 * k - 1) * c k ^ 2) :
    SumBound a (hSumD a c) (fun k : ℕ => 2 * a * k * c k ^ 2)
      (fun k : ℕ => a ^ 2 * (2 * k) * (2 * k - 1) * c k ^ 2) where
  nonneg1 k := by have := ha.le; positivity
  nonneg2 k := by
    rcases k with _ | k
    · simp
    · have : (0 : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
      have := sq_nonneg (c (k + 1))
      positivity
  sum1 := h2
  sum2 := h3
  sub M N hMN x := by unfold hSumD; rw [← Finset.sum_range_add_sum_Ico _ hMN]; ring
  bound s x hx := abs_hSumD_le ha c s hx
  cont s := continuous_hSumD a c s


/-! ### The operator domain: the derivative and the flux formula -/

section Domain

lemma summable_domain_sq (ha : 0 < a) (u : ouDomain ha) :
    Summable fun n : ℕ => (2 * a * n) ^ 2 * ‖((hermiteBasis ha).repr (u : Lp ℂ 2 (ouMeasure a)) :
      ℕ → ℂ) n‖ ^ 2 := by
  have h2 := (show Memℓp _ 2 from u.2).summable (by norm_num : 0 < (2 : ENNReal).toReal)
  rw [two_toReal] at h2
  simp only [Real.rpow_two] at h2
  refine h2.congr fun n => ?_
  rw [norm_mul, show (2 * a * n : ℂ) = ((2 * a * n : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

lemma summable_D2_le (ha : 0 < a) (u : ouDomain ha) {f : ℕ → ℝ}
    (hf : ∀ k, f k ^ 2 ≤ ‖((hermiteBasis ha).repr (u : Lp ℂ 2 (ouMeasure a)) : ℕ → ℂ) k‖ ^ 2) :
    Summable fun k : ℕ => a ^ 2 * (2 * k) * (2 * k - 1) * f k ^ 2 := by
  refine (summable_domain_sq ha u).of_nonneg_of_le (fun k => ?_) (fun k => ?_)
  · rcases k with _ | k
    · simp
    · have : (0 : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
      have := sq_nonneg (f (k + 1))
      positivity
  · have h1 : a ^ 2 * (2 * (k : ℝ)) * (2 * k - 1) ≤ (2 * a * k) ^ 2 := by
      have := ha.le; have : (0 : ℝ) ≤ k := k.cast_nonneg; nlinarith
    have h0 : 0 ≤ a ^ 2 * (2 * (k : ℝ)) * (2 * k - 1) ∨ a ^ 2 * (2 * (k : ℝ)) * (2 * k - 1) < 0 :=
      le_or_gt _ _
    rcases h0 with h0 | h0
    · calc a ^ 2 * (2 * (k : ℝ)) * (2 * k - 1) * f k ^ 2 ≤
            (2 * a * k) ^ 2 * f k ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_left (hf k) (sq_nonneg _)
    · have : a ^ 2 * (2 * (k : ℝ)) * (2 * k - 1) * f k ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h0.le (sq_nonneg _)
      exact this.trans (by positivity)

lemma mem_formDomain_of_ouDomain (ha : 0 < a) (u : ouDomain ha) :
    (u : Lp ℂ 2 (ouMeasure a)) ∈ formDomain ha := summable_form ha u

/-- The derivative of the continuous representative. -/
noncomputable def ouRepD (ha : 0 < a) (u : Lp ℂ 2 (ouMeasure a)) (x : ℝ) : ℂ :=
  (SumBound.lim (hSumD a (cRe ha u)) x : ℂ) +
    (SumBound.lim (hSumD a (cIm ha u)) x : ℂ) * Complex.I

lemma sumBound_re (ha : 0 < a) (u : ouDomain ha) :
    SumBound a (hSumD a (cRe ha u)) (fun k : ℕ => 2 * a * k * cRe ha u k ^ 2)
      (fun k : ℕ => a ^ 2 * (2 * k) * (2 * k - 1) * cRe ha u k ^ 2) :=
  sumBound_hSumD ha _ (summable_cRe_form ha (mem_formDomain_of_ouDomain ha u))
    (summable_D2_le ha u fun k => re_sq_le_norm_sq _)

lemma sumBound_im (ha : 0 < a) (u : ouDomain ha) :
    SumBound a (hSumD a (cIm ha u)) (fun k : ℕ => 2 * a * k * cIm ha u k ^ 2)
      (fun k : ℕ => a ^ 2 * (2 * k) * (2 * k - 1) * cIm ha u k ^ 2) :=
  sumBound_hSumD ha _ (summable_cIm_form ha (mem_formDomain_of_ouDomain ha u))
    (summable_D2_le ha u fun k => im_sq_le_norm_sq _)

lemma partial_sumD_split (ha : 0 < a) (u : Lp ℂ 2 (ouMeasure a)) (N : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range N, ((hermiteBasis ha).repr u : ℕ → ℂ) k * (hermDeriv a k x : ℂ) =
      (hSumD a (cRe ha u) (Finset.range N) x : ℂ) +
        (hSumD a (cIm ha u) (Finset.range N) x : ℂ) * Complex.I := by
  unfold hSumD cRe cIm
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  conv_lhs => rw [← Complex.re_add_im (((hermiteBasis ha).repr u : ℕ → ℂ) k)]
  ring

lemma tendsto_partial_sumD (ha : 0 < a) (u : ouDomain ha) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun N => ∑ k ∈ Finset.range N,
      ((hermiteBasis ha).repr (u : Lp ℂ 2 (ouMeasure a)) : ℕ → ℂ) k * (hermDeriv a k x : ℂ))
      atTop (𝓝 (ouRepD ha u x)) := by
  simp_rw [partial_sumD_split ha]
  exact ((Complex.continuous_ofReal.tendsto _).comp ((sumBound_re ha u).tendsto_lim ha.le hx)).add
    (((Complex.continuous_ofReal.tendsto _).comp
      ((sumBound_im ha u).tendsto_lim ha.le hx)).mul_const Complex.I)

/-- `∫_0^x m(-2akhₖ) = m(x)hₖ'(x)` (`(mhₖ')' = m𝒜₁hₖ`, `hₖ'(0) = 0`). -/
lemma integral_ouW_hermFun (ha : 0 < a) (k : ℕ) (x : ℝ) :
    ∫ t in (0 : ℝ)..x, ouW a t * (-(2 * a * k) * hermFun a k t) = ouW a x * hermDeriv a k x := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) x, HasDerivAt (fun t => ouW a t * hermDeriv a k t)
      (ouW a t * (-(2 * a * k) * hermFun a k t)) t := by
    intro t _
    have := (hasDerivAt_ouW a t).mul (hasDerivAt_hermDeriv ha.le k t)
    refine this.congr_deriv ?_
    have hou := hermFun_ou ha.le k t
    linear_combination (ouW a t) * hou
  have hc : Continuous fun t => ouW a t * (-(2 * a * k) * hermFun a k t) :=
    (continuous_ouW a).mul (continuous_const.mul (continuous_hermFun a k))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _),
    hermDeriv_at_zero, mul_zero, sub_zero]

/-- Set integrals against `m dx` over `(0, x]`. -/
lemma setIntegral_ouMeasure_Ioc {x : ℝ} (hx : 0 ≤ x) (g : ℝ → ℂ) :
    ∫ t in Ioc 0 x, g t ∂(ouMeasure a) = ∫ t in (0 : ℝ)..x, (ouW a t : ℂ) * g t := by
  rw [← integral_indicator measurableSet_Ioc, integral_ouMeasure, intervalIntegral.integral_of_le hx]
  have e : (fun t => ouW a t • (Ioc 0 x).indicator g t) =
      (Ioc 0 x).indicator (fun t => (ouW a t : ℂ) * g t) := by
    funext t
    by_cases ht : t ∈ Ioc 0 x
    · rw [indicator_of_mem ht, indicator_of_mem ht, Complex.real_smul]
    · rw [indicator_of_notMem ht, indicator_of_notMem ht, smul_zero]
  rw [e, setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_right.mpr (Ioc_subset_Ioi_self : Ioc (0 : ℝ) x ⊆ Ioi 0)]

lemma ouMeasure_Ioc_ne_top (ha : 0 ≤ a) (x : ℝ) : ouMeasure a (Ioc 0 x) ≠ ⊤ := by
  unfold ouMeasure
  rw [withDensity_apply _ measurableSet_Ioc]
  refine ne_top_of_le_ne_top (b := volume (Ioc 0 x)) (by simp [Real.volume_Ioc]) ?_
  calc ∫⁻ t in Ioc 0 x, ENNReal.ofReal (ouW a t) ∂(volume.restrict (Ioi 0)) ≤
        ∫⁻ t in Ioc 0 x, 1 ∂(volume.restrict (Ioi 0)) := by
        refine lintegral_mono fun t => ?_
        rw [ENNReal.ofReal_le_one]
        unfold ouW
        rw [Real.exp_le_one_iff]
        have := sq_nonneg t
        nlinarith
    _ = (volume.restrict (Ioi 0)) (Ioc 0 x) := by rw [setLIntegral_one]
    _ ≤ volume (Ioc 0 x) := Measure.restrict_apply_le _ _


/-- The partial sums of `𝒜₁u` integrate to `m(x)S_N'(x)`. -/
lemma integral_partial_ouGen (ha : 0 < a) (u : ouDomain ha) (N : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∫ t in Ioc 0 x, ((∑ k ∈ Finset.range N, ((hermiteBasis ha).repr (ouGen ha u) : ℕ → ℂ) k •
      hermiteBasis ha k : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) t ∂(ouMeasure a) =
      (ouW a x : ℂ) * ∑ k ∈ Finset.range N,
        ((hermiteBasis ha).repr (u : Lp ℂ 2 (ouMeasure a)) : ℕ → ℂ) k * (hermDeriv a k x : ℂ) := by
  rw [integral_congr_ae (ae_restrict_of_ae (coeFn_partial_sum ha (ouGen ha u) N)),
    setIntegral_ouMeasure_Ioc hx, Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum (fun k _ => by
    exact ((Complex.continuous_ofReal.comp (continuous_ouW a)).mul
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_hermFun a k)))).intervalIntegrable
        _ _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : (fun t => (ouW a t : ℂ) * (((hermiteBasis ha).repr (ouGen ha u) : ℕ → ℂ) k *
      (hermFun a k t : ℂ))) = fun t => ((hermiteBasis ha).repr (ouGen ha u) : ℕ → ℂ) k *
        ((ouW a t * hermFun a k t : ℝ) : ℂ) := by
    funext t; push_cast; ring
  rw [e, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, repr_ouGen]
  have hk := integral_ouW_hermFun ha k x
  have e2 : (fun t => ouW a t * (-(2 * a * k) * hermFun a k t)) =
      fun t => (-(2 * a * k)) * (ouW a t * hermFun a k t) := by funext t; ring
  rw [e2, intervalIntegral.integral_const_mul] at hk
  have hk' := congrArg (fun r : ℝ => (r : ℂ)) hk
  push_cast at hk'
  linear_combination (((hermiteBasis ha).repr (u : Lp ℂ 2 (ouMeasure a)) : ℕ → ℂ) k) * hk'

/-- **The Hermite description of `D(A₁)`** (Proposition `rc9:Qfree`): every `u` in the Hermite
domain of the Neumann Ornstein–Uhlenbeck operator `𝒜₁` has a continuous representative `ŷ`
(`ouRep_spec`) which is differentiable on `(0, ∞)` with a derivative `ŷ'` continuous on `[0, ∞)`,
`ŷ'(0) = 0` (the Neumann condition), and the flux formula `m(x)ŷ'(x) = ∫_0^x m 𝒜₁u` holds for
every `x ≥ 0`. -/
theorem ouRep_domain (ha : 0 < a) (u : ouDomain ha) :
    ContinuousOn (ouRepD ha u) (Ici 0) ∧ ouRepD ha u 0 = 0 ∧
      (∀ x, 0 < x → HasDerivAt (ouRep ha u) (ouRepD ha u x) x) ∧
      ∀ x, 0 ≤ x → (ouW a x : ℂ) * ouRepD ha u x =
        ∫ t in Ioc 0 x, (ouGen ha u : ℝ → ℂ) t ∂(ouMeasure a) := by
  have hR := sumBound_re ha u
  have hI := sumBound_im ha u
  have hf := mem_formDomain_of_ouDomain ha u
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (Complex.continuous_ofReal.comp_continuousOn (hR.continuousOn_lim ha.le)).add
      ((Complex.continuous_ofReal.comp_continuousOn (hI.continuousOn_lim ha.le)).mul
        continuousOn_const)
  · have hz : ∀ (c : ℕ → ℝ) N, hSumD a c (Finset.range N) 0 = 0 := fun c N => by
      unfold hSumD; simp [hermDeriv_at_zero]
    have h1 := hR.tendsto_lim ha.le le_rfl
    simp only [hz] at h1
    have h2 := hI.tendsto_lim ha.le le_rfl
    simp only [hz] at h2
    rw [ouRepD, ← tendsto_nhds_unique tendsto_const_nhds h1,
      ← tendsto_nhds_unique tendsto_const_nhds h2]
    simp
  · intro x hx
    have hs : IsOpen (Ioo (0 : ℝ) (x + 1)) := isOpen_Ioo
    have hxs : x ∈ Ioo (0 : ℝ) (x + 1) := ⟨hx, by linarith⟩
    have dR : HasDerivAt (hLim a (cRe ha u)) (SumBound.lim (hSumD a (cRe ha u)) x) x :=
      hasDerivAt_of_tendstoUniformlyOn hs
        ((hR.tendstoUniformlyOn ha.le (x + 1)).mono Ioo_subset_Icc_self)
        (Eventually.of_forall fun N t _ => hasDerivAt_hSum ha.le _ _ t)
        (fun t ht => tendsto_hLim ha _ (summable_cRe ha u) (summable_cRe_form ha hf) ht.1.le) hxs
    have dI : HasDerivAt (hLim a (cIm ha u)) (SumBound.lim (hSumD a (cIm ha u)) x) x :=
      hasDerivAt_of_tendstoUniformlyOn hs
        ((hI.tendstoUniformlyOn ha.le (x + 1)).mono Ioo_subset_Icc_self)
        (Eventually.of_forall fun N t _ => hasDerivAt_hSum ha.le _ _ t)
        (fun t ht => tendsto_hLim ha _ (summable_cIm ha u) (summable_cIm_form ha hf) ht.1.le) hxs
    exact (dR.ofReal_comp).add (dI.ofReal_comp.mul_const Complex.I)
  · intro x hx
    have hL := ((hermiteBasis ha).hasSum_repr (ouGen ha u)).tendsto_sum_nat
    have hμs := ouMeasure_Ioc_ne_top (a := a) ha.le x
    have hcont := Filter.Tendsto.inner (𝕜 := ℂ)
      (tendsto_const_nhds (x := (indicatorConstLp 2 measurableSet_Ioc hμs (1 : ℂ) :
        Lp ℂ 2 (ouMeasure a)))) hL
    simp only [L2.inner_indicatorConstLp_one] at hcont
    have hcont' := hcont.congr fun N => integral_partial_ouGen ha u N hx
    exact tendsto_nhds_unique ((tendsto_partial_sumD ha u hx).const_mul _) hcont'

end Domain

end ThermoBlowup
