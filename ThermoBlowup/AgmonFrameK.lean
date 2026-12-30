/-
# Task F, part 1: the weak derivative on the Gaussian form domain

For `u` in the form domain (`∑ 2an|cₙ|² < ∞`) the derivative partial sums `∑_{k<N} cₖhₖ'` converge
in `L²(m)`; their limit `wDer u` is the weak derivative of the continuous representative `û`:

* `norm_wDer_sq`: `‖wDer u‖² = formNormSq u` (`= ∑ 2an|cₙ|²`);
* `wDer_ftc`: for a `C¹` real weight `ρ`, `ρ(t)û(t) - ρ(s)û(s) = ∫_s^t (ρ'û + ρ·wDer u)` for
  `0 ≤ s ≤ t` (with `ρ = 1` this is the absolute continuity of `û`);
* `ae_eq_of_intervalIntegral_eq` (Lebesgue differentiation) and `wDer_mul_ae`: if `v` is in the
  form domain with `v̂ = ρû` on `[0, ∞)`, then `wDer v = ρ'û + ρ·wDer u` a.e.;
* `wDer_ouDomain`, `wDer_nice`: on the Hermite domain and for nice functions `wDer` is the
  classical derivative.

The tool is the representer `ivFun` of the functional `v ↦ ∫_s^t w v` (`inner_ivFun`), which makes
interval integrals continuous on `L²(m)`.
-/
import ThermoBlowup.AgmonCor2
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

open Complex Metric Set MeasureTheory Filter Topology
open scoped Real ComplexConjugate

namespace ThermoBlowup.AgmonScalar

section WeakDeriv

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-! ### Interval integrals as inner products -/

/-- `1/m(y) ≤ e^{at²/2}` for `0 ≤ y ≤ t`. -/
lemma inv_ouW_le (ha : 0 < a) {y t : ℝ} (hy : 0 ≤ y) (hyt : y ≤ t) :
    (ouW a y)⁻¹ ≤ Real.exp (a * t ^ 2 / 2) := by
  rw [ouW, ← Real.exp_neg, neg_neg]
  apply Real.exp_le_exp.mpr
  have : y ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hy hyt 2
  nlinarith

lemma continuous_inv_ouW (a : ℝ) : Continuous fun y => (ouW a y)⁻¹ :=
  (continuous_ouW a).inv₀ fun y => (ouW_pos a y).ne'

/-- The representer of `v ↦ ∫_s^t w v` lies in `L²(m)`. -/
lemma memLp_ivFun (ha : 0 < a) {s t : ℝ} (hs : 0 ≤ s) {w : ℝ → ℂ} (hw : Continuous w) :
    MemLp ((Ioc s t).indicator (fun y => conj (w y) * (((ouW a y)⁻¹ : ℝ) : ℂ))) 2
      (ouMeasure a) := by
  have := isFiniteMeasure_ouMeasure ha
  obtain ⟨C, hC⟩ : ∃ C, ∀ y ∈ Icc s t, ‖w y‖ ≤ C :=
    isCompact_Icc.exists_bound_of_continuousOn hw.continuousOn
  have hc : Continuous fun y => conj (w y) * (((ouW a y)⁻¹ : ℝ) : ℂ) :=
    (continuous_conj.comp hw).mul (continuous_ofReal.comp (continuous_inv_ouW a))
  refine MemLp.of_bound (hc.aestronglyMeasurable.indicator measurableSet_Ioc)
    (max C 0 * Real.exp (a * t ^ 2 / 2)) (ae_of_all _ fun y => ?_)
  by_cases hy : y ∈ Ioc s t
  · rw [indicator_of_mem hy, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (ouW_pos a y))]
    have h1 : ‖w y‖ ≤ max C 0 := (hC y (Ioc_subset_Icc_self hy)).trans (le_max_left _ _)
    have h2 := inv_ouW_le ha (hs.trans hy.1.le) hy.2
    exact mul_le_mul h1 h2 (inv_pos.mpr (ouW_pos a y)).le (le_max_right _ _)
  · rw [indicator_of_notMem hy, norm_zero]; positivity

/-- **The representer of an interval integral**: `⟨ivFun, v⟩ = ∫_s^t w v`. -/
noncomputable def ivFun (ha : 0 < a) {s : ℝ} (t : ℝ) (hs : 0 ≤ s) {w : ℝ → ℂ}
    (hw : Continuous w) : 𝓗 :=
  (memLp_ivFun ha (t := t) hs hw).toLp _

/-- Interval integrals over `[s, t] ⊆ [0, ∞)` only see the `m`-a.e. class. -/
lemma intervalIntegral_congr_ou {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) {f g : ℝ → ℂ}
    (h : f =ᵐ[ouMeasure a] g) : ∫ y in s..t, f y = ∫ y in s..t, g y := by
  refine intervalIntegral.integral_congr_ae ?_
  have h1 : ∀ᵐ y ∂(volume.restrict (Ioi 0)), f y = g y := (ouMeasure_ac a).ae_le h
  rw [ae_restrict_iff' measurableSet_Ioi] at h1
  filter_upwards [h1] with y hy hyst
  exact hy (lt_of_le_of_lt (le_min hs ht) hyst.1)

lemma inner_ivFun (ha : 0 < a) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {w : ℝ → ℂ}
    (hw : Continuous w) (v : 𝓗) :
    inner ℂ (ivFun ha t hs hw) v = ∫ y in s..t, w y * v y := by
  rw [L2.inner_def, intervalIntegral.integral_of_le hst]
  have h1 : ∫ y, inner ℂ ((ivFun ha t hs hw : 𝓗) y) (v y) ∂(ouMeasure a) =
      ∫ y, (Ioc s t).indicator (fun y => (((ouW a y)⁻¹ : ℝ) : ℂ) * (w y * v y)) y
        ∂(ouMeasure a) := by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_ivFun ha (t := t) hs hw).coeFn_toLp] with y hy
    rw [ivFun, hy, RCLike.inner_apply]
    by_cases h : y ∈ Ioc s t
    · rw [indicator_of_mem h, indicator_of_mem h, map_mul, Complex.conj_conj, Complex.conj_ofReal]
      ring
    · rw [indicator_of_notMem h, indicator_of_notMem h, map_zero, mul_zero]
  rw [h1, integral_ouMeasure]
  have h2 : (fun y => ouW a y • (Ioc s t).indicator
      (fun y => (((ouW a y)⁻¹ : ℝ) : ℂ) * (w y * v y)) y) =
      (Ioc s t).indicator (fun y => w y * v y) := by
    funext y
    by_cases h : y ∈ Ioc s t
    · rw [indicator_of_mem h, indicator_of_mem h, Complex.real_smul, ← mul_assoc,
        ← Complex.ofReal_mul, mul_inv_cancel₀ (ouW_pos a y).ne', Complex.ofReal_one, one_mul]
    · rw [indicator_of_notMem h, indicator_of_notMem h, smul_zero]
  have hsub : Ioc s t ⊆ Ioi 0 := fun y hy => lt_of_le_of_lt hs hy.1
  rw [h2, setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub]

/-- **Interval integrals are continuous on `L²(m)`.** -/
lemma tendsto_ivIntegral (ha : 0 < a) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {w : ℝ → ℂ}
    (hw : Continuous w) {v : ℕ → 𝓗} {v₀ : 𝓗} (h : Tendsto v atTop (𝓝 v₀)) :
    Tendsto (fun N => ∫ y in s..t, w y * v N y) atTop (𝓝 (∫ y in s..t, w y * v₀ y)) := by
  simp_rw [← inner_ivFun ha hs hst hw]
  exact tendsto_const_nhds.inner h

/-- Elements of `L²(m)` are interval integrable on `[s, t] ⊆ [0, ∞)` against continuous weights. -/
lemma intervalIntegrable_mul_Lp (ha : 0 < a) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {w : ℝ → ℂ}
    (hw : Continuous w) (v : 𝓗) : IntervalIntegrable (fun y => w y * v y) volume s t := by
  have := isFiniteMeasure_ouMeasure ha
  have hv1 : Integrable (v : ℝ → ℂ) (ouMeasure a) := (Lp.memLp v).integrable one_le_two
  have hmv : IntegrableOn (fun y => (ouW a y : ℂ) * v y) (Ioi 0) :=
    integrableOn_ouW_mul_complex ha hv1
  have hmv' : IntegrableOn (fun y => (ouW a y : ℂ) * v y) (Ioc s t) :=
    hmv.mono_set fun y hy => lt_of_le_of_lt hs hy.1
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
  have hc : ContinuousOn (fun y => w y * (((ouW a y)⁻¹ : ℝ) : ℂ)) (Icc s t) :=
    (hw.mul (continuous_ofReal.comp (continuous_inv_ouW a))).continuousOn
  have := IntegrableOn.continuousOn_mul_of_subset hc hmv' isCompact_Icc measurableSet_Ioc
    Ioc_subset_Icc_self
  refine this.congr_fun (fun y _ => ?_) measurableSet_Ioc
  have e : (((ouW a y)⁻¹ : ℝ) : ℂ) * (ouW a y : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ (ouW_pos a y).ne', Complex.ofReal_one]
  simp only []
  linear_combination (w y * v y) * e


/-! ### The weak derivative -/

/-- The derivative partial sums `∑_{k<N} cₖhₖ'` of `u` as elements of `𝓗`. -/
noncomputable def dPart (ha : 0 < a) (u : 𝓗) (N : ℕ) : 𝓗 :=
  (memLp_dSum ha ((hermiteBasis ha).repr u : ℕ → ℂ) (Finset.range N)).toLp
    (dSum a ((hermiteBasis ha).repr u : ℕ → ℂ) (Finset.range N))

lemma norm_dPart_sub_sq (ha : 0 < a) (u : 𝓗) {M N : ℕ} (h : M ≤ N) :
    ‖dPart ha u N - dPart ha u M‖ ^ 2 =
      ∑ k ∈ Finset.Ico M N, 2 * a * k * ‖((hermiteBasis ha).repr u : ℕ → ℂ) k‖ ^ 2 := by
  set c := ((hermiteBasis ha).repr u : ℕ → ℂ) with hc
  rw [norm_sq_eq_integral, ← integral_dSum_sq ha c (Finset.Ico M N)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (dPart ha u N) (dPart ha u M),
    (memLp_dSum ha c (Finset.range N)).coeFn_toLp,
    (memLp_dSum ha c (Finset.range M)).coeFn_toLp] with x h1 h2 h3
  rw [h1, Pi.sub_apply]
  simp only [dPart]
  rw [h2, h3]
  congr 2
  simp only [dSum]
  rw [← Finset.sum_range_add_sum_Ico _ h]
  ring

lemma norm_dPart_sq (ha : 0 < a) (u : 𝓗) (N : ℕ) :
    ‖dPart ha u N‖ ^ 2 =
      ∑ k ∈ Finset.range N, 2 * a * k * ‖((hermiteBasis ha).repr u : ℕ → ℂ) k‖ ^ 2 := by
  rw [dPart, norm_toLp_sq, integral_dSum_sq ha]

lemma cauchySeq_dPart (ha : 0 < a) {u : 𝓗} (hu : u ∈ formDomain ha) :
    CauchySeq (dPart ha u) := by
  set w : ℕ → ℝ := fun k => 2 * a * k * ‖((hermiteBasis ha).repr u : ℕ → ℂ) k‖ ^ 2 with hw
  have hw0 : ∀ k, 0 ≤ w k := fun k => by have := ha.le; positivity
  have hws : Summable w := hu
  have hd : ∀ M N, M ≤ N → ‖dPart ha u N - dPart ha u M‖ ^ 2 ≤ ∑' k, w (k + M) := by
    intro M N h
    rw [norm_dPart_sub_sq ha u h]
    exact sum_Ico_le_tail hw0 hws M N
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨M, hM⟩ := ((tendsto_sum_nat_add w).eventually
    (gt_mem_nhds (by positivity : (0 : ℝ) < ε ^ 2))).exists_forall_of_atTop
  refine ⟨M, fun N hN => ?_⟩
  rw [dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (lt_of_le_of_lt (hd M N hN) (hM M le_rfl))

/-- **The weak derivative** `û'` of an element of the form domain: the `L²(m)` limit of the
derivative partial sums. -/
noncomputable def wDer (ha : 0 < a) (u : 𝓗) : 𝓗 := limUnder atTop (dPart ha u)

lemma tendsto_wDer (ha : 0 < a) {u : 𝓗} (hu : u ∈ formDomain ha) :
    Tendsto (dPart ha u) atTop (𝓝 (wDer ha u)) :=
  (cauchySeq_dPart ha hu).tendsto_limUnder

/-- `‖û'‖² = ∑ 2an|cₙ|²`. -/
theorem norm_wDer_sq (ha : 0 < a) {u : 𝓗} (hu : u ∈ formDomain ha) :
    ‖wDer ha u‖ ^ 2 = formNormSq ha u := by
  have h1 : Tendsto (fun N => ‖dPart ha u N‖ ^ 2) atTop (𝓝 (‖wDer ha u‖ ^ 2)) :=
    ((continuous_norm.tendsto _).comp (tendsto_wDer ha hu)).pow 2
  simp_rw [norm_dPart_sq] at h1
  exact tendsto_nhds_unique h1 (show Summable _ from hu).hasSum.tendsto_sum_nat

/-- On the Hermite domain the weak derivative is the classical one. -/
theorem wDer_ouDomain (ha : 0 < a) (u : ouDomain ha) : wDer ha (u : 𝓗) = dLp ha u :=
  tendsto_nhds_unique (tendsto_wDer ha (mem_formDomain_of_ouDomain ha u)) (tendsto_dSum ha u)

/-- For a nice function the weak derivative is the classical one. -/
theorem wDer_nice (ha : 0 < a) {f f' : ℝ → ℂ} (hf : Nice a f f') :
    wDer ha (hf.memL.toLp f) = hf.memD.toLp f' :=
  tendsto_nhds_unique (tendsto_wDer ha (hf.mem_formDomain ha).1) (hf.tendsto_dSum ha)

/-- The Hermite truncations converge to `u`. -/
lemma tendsto_hTrunc (ha : 0 < a) (u : 𝓗) : Tendsto (hTrunc ha u) atTop (𝓝 u) :=
  ((hermiteBasis ha).hasSum_repr u).tendsto_sum_nat

/-- **The product rule in integrated form**: for `u` in the form domain and a `C¹` real `ρ`,
`ρ(t)û(t) - ρ(s)û(s) = ∫_s^t (ρ'û + ρ û')` for `0 ≤ s ≤ t`. -/
theorem wDer_ftc (ha : 0 < a) {u : 𝓗} (hu : u ∈ formDomain ha) {ρ ρ' : ℝ → ℝ}
    (hρ : ∀ y, HasDerivAt ρ (ρ' y) y) (hρ' : Continuous ρ') {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) :
    (ρ t : ℂ) * ouRep ha u t - (ρ s : ℂ) * ouRep ha u s =
      ∫ y in s..t, ((ρ' y : ℂ) * ouRep ha u y + (ρ y : ℂ) * wDer ha u y) := by
  have ht : 0 ≤ t := hs.trans hst
  set c := ((hermiteBasis ha).repr u : ℕ → ℂ) with hc
  set S : ℕ → ℝ → ℂ := fun N y => ∑ k ∈ Finset.range N, c k * (hermFun a k y : ℂ) with hS
  have hSd : ∀ N y, HasDerivAt (S N) (dSum a c (Finset.range N) y) y := by
    intro N y
    simp only [hS, dSum]
    exact HasDerivAt.fun_sum fun k _ => ((hasDerivAt_hermFun ha.le k y).ofReal_comp).const_mul (c k)
  have hρc : Continuous ρ := continuous_iff_continuousAt.mpr fun y => (hρ y).continuousAt
  have hScont : ∀ N, Continuous (S N) := fun N =>
    continuous_finsetSum _ fun k _ => continuous_const.mul
      (continuous_ofReal.comp (continuous_hermFun a k))
  have hDcont : ∀ N, Continuous (dSum a c (Finset.range N)) := fun N =>
    continuous_finsetSum _ fun k _ => continuous_const.mul
      (continuous_ofReal.comp (continuous_hermDeriv a k))
  have hρC : Continuous fun y => (ρ y : ℂ) := continuous_ofReal.comp hρc
  have hρ'C : Continuous fun y => (ρ' y : ℂ) := continuous_ofReal.comp hρ'
  -- FTC for the partial sums
  have hN : ∀ N, (ρ t : ℂ) * S N t - (ρ s : ℂ) * S N s = ∫ y in s..t,
      ((ρ' y : ℂ) * S N y + (ρ y : ℂ) * dSum a c (Finset.range N) y) := by
    intro N
    have hd : ∀ y ∈ uIcc s t, HasDerivAt (fun y => (ρ y : ℂ) * S N y)
        ((ρ' y : ℂ) * S N y + (ρ y : ℂ) * dSum a c (Finset.range N) y) y :=
      fun y _ => ((hρ y).ofReal_comp).mul (hSd N y)
    have hcont : Continuous fun y => (ρ' y : ℂ) * S N y + (ρ y : ℂ) * dSum a c (Finset.range N) y :=
      (hρ'C.mul (hScont N)).add (hρC.mul (hDcont N))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
  -- the left side converges
  have hL : Tendsto (fun N => (ρ t : ℂ) * S N t - (ρ s : ℂ) * S N s) atTop
      (𝓝 ((ρ t : ℂ) * ouRep ha u t - (ρ s : ℂ) * ouRep ha u s)) :=
    ((tendsto_partial_sum ha hu ht).const_mul _).sub ((tendsto_partial_sum ha hu hs).const_mul _)
  -- the right side converges
  have eS : ∀ N, ∫ y in s..t, (ρ' y : ℂ) * S N y = ∫ y in s..t, (ρ' y : ℂ) * hTrunc ha u N y := by
    intro N
    refine intervalIntegral_congr_ou (a := a) hs ht ?_
    filter_upwards [coeFn_partial_sum ha u N] with y hy
    simp only [hTrunc] at hy ⊢
    rw [hy]
  have eD : ∀ N, ∫ y in s..t, (ρ y : ℂ) * dSum a c (Finset.range N) y =
      ∫ y in s..t, (ρ y : ℂ) * dPart ha u N y := by
    intro N
    refine intervalIntegral_congr_ou (a := a) hs ht ?_
    filter_upwards [(memLp_dSum ha c (Finset.range N)).coeFn_toLp] with y hy
    simp only [dPart]
    rw [hy]
  have hsplit : ∀ N, ∫ y in s..t, ((ρ' y : ℂ) * S N y + (ρ y : ℂ) * dSum a c (Finset.range N) y) =
      (∫ y in s..t, (ρ' y : ℂ) * hTrunc ha u N y) + ∫ y in s..t, (ρ y : ℂ) * dPart ha u N y := by
    intro N
    have i1 : IntervalIntegrable (fun y => (ρ' y : ℂ) * S N y) volume s t :=
      (hρ'C.mul (hScont N)).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun y => (ρ y : ℂ) * dSum a c (Finset.range N) y) volume s t :=
      (hρC.mul (hDcont N)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add i1 i2, eS, eD]
  have hR : Tendsto (fun N => ∫ y in s..t,
      ((ρ' y : ℂ) * S N y + (ρ y : ℂ) * dSum a c (Finset.range N) y)) atTop
      (𝓝 ((∫ y in s..t, (ρ' y : ℂ) * u y) + ∫ y in s..t, (ρ y : ℂ) * wDer ha u y)) := by
    simp_rw [hsplit]
    exact (tendsto_ivIntegral ha hs hst hρ'C (tendsto_hTrunc ha u)).add
      (tendsto_ivIntegral ha hs hst hρC (tendsto_wDer ha hu))
  simp_rw [hN] at hL
  rw [tendsto_nhds_unique hL hR]
  have eu : ∫ y in s..t, (ρ' y : ℂ) * u y = ∫ y in s..t, (ρ' y : ℂ) * ouRep ha u y := by
    refine intervalIntegral_congr_ou (a := a) hs ht ?_
    filter_upwards [(ouRep_spec ha hu).2.1] with y hy
    rw [hy]
  have hi1 : IntervalIntegrable (fun y => (ρ' y : ℂ) * ouRep ha u y) volume s t := by
    have := intervalIntegrable_mul_Lp ha hs hst hρ'C u
    rw [intervalIntegrable_iff] at this ⊢
    refine this.congr ?_
    have h1 : ∀ᵐ y ∂(volume.restrict (Ioi 0)), (u : ℝ → ℂ) y = ouRep ha u y :=
      (ouMeasure_ac a).ae_le (ouRep_spec ha hu).2.1
    rw [ae_restrict_iff' measurableSet_Ioi] at h1
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [h1] with y hy hyst
    rw [hy (lt_of_le_of_lt (le_min hs ht) hyst.1)]
  have hi2 := intervalIntegrable_mul_Lp ha hs hst hρC (wDer ha u)
  rw [eu, ← intervalIntegral.integral_add hi1 hi2]

/-! ### Uniqueness of the weak derivative and the product rule -/

/-- **Lebesgue differentiation**: functions with the same integrals over all `[0, t]` agree a.e.
on `(0, ∞)`. -/
theorem ae_eq_of_intervalIntegral_eq {d₁ d₂ : ℝ → ℂ}
    (h1 : ∀ t, 0 ≤ t → IntervalIntegrable d₁ volume 0 t)
    (h2 : ∀ t, 0 ≤ t → IntervalIntegrable d₂ volume 0 t)
    (h : ∀ t, 0 ≤ t → ∫ y in (0 : ℝ)..t, d₁ y = ∫ y in (0 : ℝ)..t, d₂ y) :
    ∀ᵐ y ∂(volume.restrict (Ioi 0)), d₁ y = d₂ y := by
  have hn : ∀ n : ℕ, ∀ᵐ x, x ∈ Ioo (0 : ℝ) (n + 1) → d₁ x = d₂ x := by
    intro n
    have hT : (0 : ℝ) ≤ n + 1 := by positivity
    filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral (h1 _ hT),
      IntervalIntegrable.ae_hasDerivAt_integral (h2 _ hT)] with x hx1 hx2 hx
    have hxI : x ∈ uIcc (0 : ℝ) (n + 1) := by rw [uIcc_of_le hT]; exact Ioo_subset_Icc_self hx
    have h0I : (0 : ℝ) ∈ uIcc (0 : ℝ) (n + 1) := by rw [uIcc_of_le hT]; exact ⟨le_rfl, hT⟩
    have D1 := hx1 hxI 0 h0I
    have D2 := hx2 hxI 0 h0I
    have heq : (fun x => ∫ t in (0 : ℝ)..x, d₁ t) =ᶠ[𝓝 x] fun x => ∫ t in (0 : ℝ)..x, d₂ t := by
      filter_upwards [Ioi_mem_nhds hx.1] with y hy using h y (le_of_lt hy)
    exact D1.unique (D2.congr_of_eventuallyEq heq)
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [ae_all_iff.mpr hn] with x hx hx0
  obtain ⟨n, hn⟩ := exists_nat_gt x
  exact hx n ⟨hx0, by linarith⟩

lemma intervalIntegrable_Lp (ha : 0 < a) {t : ℝ} (ht : 0 ≤ t) (v : 𝓗) :
    IntervalIntegrable (v : ℝ → ℂ) volume 0 t := by
  have := intervalIntegrable_mul_Lp ha le_rfl ht (w := fun _ => 1) continuous_const v
  simpa using this

/-- **The product rule for the weak derivative**: if `v̂ = ρû` on `[0, ∞)` with `ρ` real and `C¹`,
then `wDer v = ρ'û + ρ·wDer u` a.e. -/
theorem wDer_mul_ae (ha : 0 < a) {u v : 𝓗} (hu : u ∈ formDomain ha) (hv : v ∈ formDomain ha)
    {ρ ρ' : ℝ → ℝ} (hρ : ∀ y, HasDerivAt ρ (ρ' y) y) (hρ' : Continuous ρ')
    (hrep : ∀ y, 0 ≤ y → ouRep ha v y = (ρ y : ℂ) * ouRep ha u y) :
    (wDer ha v : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun y => (ρ' y : ℂ) * ouRep ha u y + (ρ y : ℂ) * wDer ha u y := by
  have hρc : Continuous ρ := continuous_iff_continuousAt.mpr fun y => (hρ y).continuousAt
  have h1 : ∀ t, 0 ≤ t → ∫ y in (0 : ℝ)..t, (wDer ha v : ℝ → ℂ) y =
      ∫ y in (0 : ℝ)..t, ((ρ' y : ℂ) * ouRep ha u y + (ρ y : ℂ) * wDer ha u y) := by
    intro t ht
    have e1 := wDer_ftc ha hv (ρ := fun _ => 1) (ρ' := fun _ => 0)
      (fun y => hasDerivAt_const y 1) continuous_const le_rfl ht
    have e2 := wDer_ftc ha hu hρ hρ' le_rfl ht
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, zero_add] at e1
    rw [← e1, ← e2, hrep t ht, hrep 0 le_rfl]
  have hi2 : ∀ t, 0 ≤ t → IntervalIntegrable
      (fun y => (ρ' y : ℂ) * ouRep ha u y + (ρ y : ℂ) * wDer ha u y) volume 0 t := by
    intro t ht
    refine IntervalIntegrable.add ?_
      (intervalIntegrable_mul_Lp ha le_rfl ht (continuous_ofReal.comp hρc) (wDer ha u))
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht]
    exact ((continuous_ofReal.comp hρ').continuousOn).mul
      ((continuousOn_ouRep ha hu).mono Icc_subset_Ici_self)
  exact (ouMeasure_ac' a).ae_le (ae_eq_of_intervalIntegral_eq
    (fun t ht => intervalIntegrable_Lp ha ht _) hi2 h1)

/-! ### Moments on the form domain -/

/-- The continuous representative of a finite Hermite sum. -/
lemma ouRep_sum_hermite (ha : 0 < a) (s : Finset ℕ) (c : ℕ → ℂ) {x : ℝ} (hx : 0 ≤ x) :
    ouRep ha (∑ k ∈ s, c k • hermiteBasis ha k) x = ∑ k ∈ s, c k * (hermFun a k x : ℂ) := by
  have hmem : (∑ k ∈ s, c k • hermiteBasis ha k) ∈ formDomain ha := (formNormSq_sum ha s c).1
  refine tendsto_nhds_unique (tendsto_partial_sum ha hmem hx) ?_
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ k ∈ s, k < M := ⟨s.sup id + 1, fun k hk =>
    Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)⟩
  refine tendsto_atTop_of_eventually_const (i₀ := M) fun N hN => ?_
  simp_rw [repr_sum_hermite, ite_mul, zero_mul]
  rw [Finset.sum_ite_mem]
  congr 1
  ext k
  simp only [Finset.mem_inter, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨lt_of_lt_of_le (hM k h) hN, h⟩⟩

/-- **The moment bound for nice functions**: `∫m|xf|² ≤ (2/a)∫m|f|² + (4/a²)∫m|f'|²`. -/
theorem Nice.moment_bound (ha : 0 < a) {f f' : ℝ → ℂ} (hf : Nice a f f') :
    ∫ x, ‖(x : ℂ) * f x‖ ^ 2 ∂(ouMeasure a) ≤
      2 / a * ∫ x, ‖f x‖ ^ 2 ∂(ouMeasure a) + 4 / a ^ 2 * ∫ x, ‖f' x‖ ^ 2 ∂(ouMeasure a) := by
  have hid := hf.moment_identity ha
  have iX := integrable_sq_of_memLp hf.memX
  have iL := integrable_sq_of_memLp hf.memL
  have iD := integrable_sq_of_memLp hf.memD
  have hpt : ∀ x : ℝ, x * (2 * inner ℝ (f x) (f' x)) ≤
      a / 2 * ‖(x : ℂ) * f x‖ ^ 2 + 2 / a * ‖f' x‖ ^ 2 := by
    intro x
    rw [norm_ofReal_mul_sq]
    have h1 : x * (2 * inner ℝ (f x) (f' x)) ≤ |x| * (2 * (‖f x‖ * ‖f' x‖)) := by
      have := abs_real_inner_le (f x) (f' x)
      have h2 : x * (2 * inner ℝ (f x) (f' x)) ≤ |x * (2 * inner ℝ (f x) (f' x))| := le_abs_self _
      rw [abs_mul, abs_mul, abs_two] at h2
      nlinarith [abs_nonneg x]
    have h3 : |x| * (2 * (‖f x‖ * ‖f' x‖)) ≤ a / 2 * (x ^ 2 * ‖f x‖ ^ 2) + 2 / a * ‖f' x‖ ^ 2 := by
      have hsq : 0 ≤ (a / 2 * (|x| * ‖f x‖) - ‖f' x‖) ^ 2 := sq_nonneg _
      have e : a / 2 * (x ^ 2 * ‖f x‖ ^ 2) + 2 / a * ‖f' x‖ ^ 2 - |x| * (2 * (‖f x‖ * ‖f' x‖)) =
          (2 / a) * (a / 2 * (|x| * ‖f x‖) - ‖f' x‖) ^ 2 := by
        field_simp
        rw [← sq_abs x]
        ring
      have : 0 ≤ (2 / a) * (a / 2 * (|x| * ‖f x‖) - ‖f' x‖) ^ 2 := by positivity
      linarith
    linarith
  have hint1 : Integrable (fun x : ℝ => x * (2 * inner ℝ (f x) (f' x))) (ouMeasure a) := by
    refine Integrable.mono' (iX.add iD) ?_ (Eventually.of_forall fun x => ?_)
    · exact (aestronglyMeasurable_id.mul (aestronglyMeasurable_const.mul
        (hf.memL.aestronglyMeasurable.inner hf.memD.aestronglyMeasurable)))
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_two, Pi.add_apply, norm_ofReal_mul_sq]
      have := abs_real_inner_le (f x) (f' x)
      nlinarith [sq_nonneg (|x| * ‖f x‖ - ‖f' x‖), sq_abs x, abs_nonneg x, norm_nonneg (f x),
        norm_nonneg (f' x)]
  have hI : Integrable (fun x : ℝ => a / 2 * ‖(x : ℂ) * f x‖ ^ 2 + 2 / a * ‖f' x‖ ^ 2)
      (ouMeasure a) := (iX.const_mul (a / 2)).add (iD.const_mul (2 / a))
  have hmono : ∫ x, x * (2 * inner ℝ (f x) (f' x)) ∂(ouMeasure a) ≤
      ∫ x, (a / 2 * ‖(x : ℂ) * f x‖ ^ 2 + 2 / a * ‖f' x‖ ^ 2) ∂(ouMeasure a) :=
    integral_mono hint1 hI hpt
  rw [integral_add (iX.const_mul (a / 2)) (iD.const_mul (2 / a)), integral_const_mul,
    integral_const_mul, hid] at hmono
  have hX0 : 0 ≤ ∫ x, ‖(x : ℂ) * f x‖ ^ 2 ∂(ouMeasure a) := integral_nonneg fun x => by positivity
  have key : a / 2 * ∫ x, ‖(x : ℂ) * f x‖ ^ 2 ∂(ouMeasure a) ≤
      ∫ x, ‖f x‖ ^ 2 ∂(ouMeasure a) + 2 / a * ∫ x, ‖f' x‖ ^ 2 ∂(ouMeasure a) := by linarith
  have e : ∫ x, ‖(x : ℂ) * f x‖ ^ 2 ∂(ouMeasure a) =
      (2 / a) * (a / 2 * ∫ x, ‖(x : ℂ) * f x‖ ^ 2 ∂(ouMeasure a)) := by
    field_simp
  rw [e]
  calc (2 / a) * (a / 2 * ∫ x, ‖(x : ℂ) * f x‖ ^ 2 ∂(ouMeasure a)) ≤
      (2 / a) * (∫ x, ‖f x‖ ^ 2 ∂(ouMeasure a) + 2 / a * ∫ x, ‖f' x‖ ^ 2 ∂(ouMeasure a)) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by ring

/-- The moments `x·ŝ_N` of the Hermite truncations. -/
noncomputable def momTrunc (ha : 0 < a) (u : 𝓗) (N : ℕ) : 𝓗 :=
  (nice_ouRep ha ⟨hTrunc ha u N, hTrunc_mem ha u N⟩).memX.toLp
    (fun y => (y : ℂ) * ouRep ha (hTrunc ha u N) y)

lemma norm_sq_sum_hermite (ha : 0 < a) (s : Finset ℕ) (c : ℕ → ℂ) :
    ‖∑ k ∈ s, c k • hermiteBasis ha k‖ ^ 2 = ∑ k ∈ s, ‖c k‖ ^ 2 := by
  rw [norm_sq_eq_tsum_repr ha, tsum_eq_sum (s := s) (fun n hn => by
    rw [repr_sum_hermite, ite_eq_right hn, norm_zero]; norm_num)]
  exact Finset.sum_congr rfl fun n hn => by rw [repr_sum_hermite, ite_eq_left hn]

lemma formNormSq_sum_hermite (ha : 0 < a) (s : Finset ℕ) (c : ℕ → ℂ) :
    formNormSq ha (∑ k ∈ s, c k • hermiteBasis ha k) = ∑ k ∈ s, 2 * a * k * ‖c k‖ ^ 2 := by
  rw [formNormSq, tsum_eq_sum (s := s) (fun n hn => by
    rw [repr_sum_hermite, ite_eq_right hn, norm_zero]; ring)]
  exact Finset.sum_congr rfl fun n hn => by rw [repr_sum_hermite, ite_eq_left hn]

/-- The difference of two Hermite truncations is the Hermite block sum. -/
lemma ouRep_hTrunc_sub (ha : 0 < a) (u : 𝓗) {M N : ℕ} (h : M ≤ N) {x : ℝ} (hx : 0 ≤ x) :
    ouRep ha (hTrunc ha u N) x - ouRep ha (hTrunc ha u M) x =
      ouRep ha (∑ k ∈ Finset.Ico M N, ((hermiteBasis ha).repr u : ℕ → ℂ) k • hermiteBasis ha k)
        x := by
  rw [ouRep_hTrunc ha u N hx, ouRep_hTrunc ha u M hx, ouRep_sum_hermite ha _ _ hx,
    ← Finset.sum_range_add_sum_Ico _ h, add_sub_cancel_left]

/-- The moment bound for a Hermite block sum. -/
lemma moment_block (ha : 0 < a) (c : ℕ → ℂ) (M N : ℕ) :
    ∫ x, ‖(x : ℂ) * ouRep ha (∑ k ∈ Finset.Ico M N, c k • hermiteBasis ha k) x‖ ^ 2
        ∂(ouMeasure a) ≤
      2 / a * ∑ k ∈ Finset.Ico M N, ‖c k‖ ^ 2 +
        4 / a ^ 2 * ∑ k ∈ Finset.Ico M N, 2 * a * k * ‖c k‖ ^ 2 := by
  obtain ⟨D, hD⟩ : ∃ D : 𝓗, D = ∑ k ∈ Finset.Ico M N, c k • hermiteBasis ha k := ⟨_, rfl⟩
  rw [← hD]
  have hDm : D ∈ ouDomain ha := by
    rw [hD]
    exact Submodule.sum_mem _ fun k _ => (ouDomain ha).smul_mem _ (hermiteBasis_mem_ouDomain ha k)
  have hnD := (nice_ouRep ha (⟨D, hDm⟩ : ouDomain ha)).moment_bound ha
  have e1 : ∫ x, ‖ouRep ha D x‖ ^ 2 ∂(ouMeasure a) = ∑ k ∈ Finset.Ico M N, ‖c k‖ ^ 2 := by
    rw [← norm_sq_eq_integral_ouRep ha (mem_formDomain_of_ouDomain ha (⟨D, hDm⟩ : ouDomain ha))]
    show ‖D‖ ^ 2 = _
    rw [hD, norm_sq_sum_hermite]
  have e2 : ∫ x, ‖ouRepD ha (⟨D, hDm⟩ : ouDomain ha) x‖ ^ 2 ∂(ouMeasure a) =
      ∑ k ∈ Finset.Ico M N, 2 * a * k * ‖c k‖ ^ 2 := by
    rw [(ouRepD_L2 ha (⟨D, hDm⟩ : ouDomain ha)).2]
    show formNormSq ha D = _
    rw [hD, formNormSq_sum_hermite]
  have e1' : ∫ x, ‖ouRep ha ((⟨D, hDm⟩ : ouDomain ha) : 𝓗) x‖ ^ 2 ∂(ouMeasure a) =
      ∑ k ∈ Finset.Ico M N, ‖c k‖ ^ 2 := e1
  rw [e1', e2] at hnD
  exact hnD

/-- **Moments converge on the form domain**: `x·ŝ_N → xû` in `L²(m)`; in particular `xû ∈ L²(m)`. -/
theorem tendsto_momTrunc (ha : 0 < a) {u : 𝓗} (hu : u ∈ formDomain ha) :
    ∃ hm : MemLp (fun y : ℝ => (y : ℂ) * ouRep ha u y) 2 (ouMeasure a),
      Tendsto (momTrunc ha u) atTop (𝓝 (hm.toLp _)) := by
  set c := ((hermiteBasis ha).repr u : ℕ → ℂ) with hc
  set w1 : ℕ → ℝ := fun k => ‖c k‖ ^ 2 with hw1
  set w2 : ℕ → ℝ := fun k => 2 * a * k * ‖c k‖ ^ 2 with hw2
  have hw10 : ∀ k, 0 ≤ w1 k := fun k => by positivity
  have hw20 : ∀ k, 0 ≤ w2 k := fun k => by have := ha.le; positivity
  have hs1 : Summable w1 := summable_repr_sq ha u
  have hs2 : Summable w2 := hu
  set tM : ℕ → ℝ := fun M => 2 / a * ∑' k, w1 (k + M) + 4 / a ^ 2 * ∑' k, w2 (k + M) with htM
  have ht : Tendsto tM atTop (𝓝 0) := by
    have := ((tendsto_sum_nat_add w1).const_mul (2 / a)).add
      ((tendsto_sum_nat_add w2).const_mul (4 / a ^ 2))
    simpa using this
  have hdiff : ∀ M N, M ≤ N → ∫ x, ‖(x : ℂ) * ouRep ha (hTrunc ha u N) x -
      (x : ℂ) * ouRep ha (hTrunc ha u M) x‖ ^ 2 ∂(ouMeasure a) ≤ tM M := by
    intro M N hMN
    have e3 : ∫ x, ‖(x : ℂ) * ouRep ha (hTrunc ha u N) x -
        (x : ℂ) * ouRep ha (hTrunc ha u M) x‖ ^ 2 ∂(ouMeasure a) =
        ∫ x, ‖(x : ℂ) * ouRep ha (∑ k ∈ Finset.Ico M N, c k • hermiteBasis ha k) x‖ ^ 2
          ∂(ouMeasure a) := by
      refine integral_congr_ae (ae_ouMeasure_of_pos fun x hx => ?_)
      simp only []
      rw [← mul_sub, ouRep_hTrunc_sub ha u hMN hx.le]
    have b1 := sum_Ico_le_tail hw10 hs1 M N
    have b2 := sum_Ico_le_tail hw20 hs2 M N
    rw [e3]
    refine (moment_block ha c M N).trans ?_
    simp only [htM]
    gcongr
  have hpt : ∀ᵐ x : ℝ ∂(ouMeasure a), Tendsto (fun N => (x : ℂ) * ouRep ha (hTrunc ha u N) x) atTop
      (𝓝 ((x : ℂ) * ouRep ha u x)) := by
    refine ae_ouMeasure_of_pos fun x hx => ?_
    simp_rw [ouRep_hTrunc ha u _ hx.le]
    exact (tendsto_partial_sum ha hu hx.le).const_mul _
  obtain ⟨hG, hlim⟩ := L2_limit
    (fun N => (nice_ouRep ha ⟨hTrunc ha u N, hTrunc_mem ha u N⟩).memX) ht hdiff hpt
  exact ⟨hG, hlim⟩

/-- **The moment `xû` of an element of the form domain**, as an element of `𝓗`. -/
noncomputable def momLp (ha : 0 < a) (u : 𝓗) : 𝓗 := limUnder atTop (momTrunc ha u)

lemma tendsto_momLp (ha : 0 < a) {u : 𝓗} (hu : u ∈ formDomain ha) :
    Tendsto (momTrunc ha u) atTop (𝓝 (momLp ha u)) := by
  obtain ⟨hm, h⟩ := tendsto_momTrunc ha hu
  rw [momLp, h.limUnder_eq]
  exact h

lemma momLp_ae (ha : 0 < a) {u : 𝓗} (hu : u ∈ formDomain ha) :
    (momLp ha u : ℝ → ℂ) =ᵐ[ouMeasure a] fun y : ℝ => (y : ℂ) * ouRep ha u y := by
  obtain ⟨hm, h⟩ := tendsto_momTrunc ha hu
  rw [momLp, h.limUnder_eq]
  exact hm.coeFn_toLp

/-! ### Integration by parts against `x∂ₓ` -/

/-- Complex conjugation keeps nice functions nice. -/
theorem Nice.conj {f f' : ℝ → ℂ} (hf : Nice a f f') :
    Nice a (fun y => conj (f y)) (fun y => conj (f' y)) where
  cont := continuous_conj.comp_continuousOn hf.cont
  contD := continuous_conj.comp_continuousOn hf.contD
  deriv := fun x hx => (hf.deriv x hx).star
  memL := hf.memL.star
  memD := hf.memD.star
  memX := by
    refine hf.memX.star.ae_eq (ae_of_all _ fun x => ?_)
    simp only [Pi.star_apply, star_mul', Complex.star_def, Complex.conj_ofReal]

/-- **Integration by parts against `x∂ₓ` for nice functions** (bilinear form):
`∫m F·xY' = -∫m F'·xY - ∫m FY + a∫m (xF)(xY)`. -/
theorem Nice.ibp_moment (ha : 0 < a) {F F' Y Y' : ℝ → ℂ} (hF : Nice a F F') (hY : Nice a Y Y') :
    ∫ y, F y * ((y : ℂ) * Y' y) ∂(ouMeasure a) =
      -(∫ y, F' y * ((y : ℂ) * Y y) ∂(ouMeasure a)) - ∫ y, F y * Y y ∂(ouMeasure a) +
        (a : ℂ) * ∫ y, ((y : ℂ) * F y) * ((y : ℂ) * Y y) ∂(ouMeasure a) := by
  set g : ℝ → ℂ := fun y => (ouW a y : ℂ) * ((y : ℂ) * (F y * Y y)) with hg
  set g' : ℝ → ℂ := fun y => (ouW a y : ℂ) * (F y * Y y + F' y * ((y : ℂ) * Y y) +
    F y * ((y : ℂ) * Y' y) - (a : ℂ) * (((y : ℂ) * F y) * ((y : ℂ) * Y y))) with hg'
  have hgd : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt g (g' y) y := by
    intro y hy
    have h1 : HasDerivAt (fun y : ℝ => (ouW a y : ℂ)) ((-(a * y) * ouW a y : ℝ) : ℂ) y :=
      (hasDerivAt_ouW a y).ofReal_comp
    have h2 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 y := hasDerivAt_id y |>.ofReal_comp
    have h3 : HasDerivAt g _ y := h1.mul (h2.mul ((hF.deriv y hy).mul (hY.deriv y hy)))
    refine h3.congr_deriv ?_
    simp only [hg']
    push_cast
    ring
  -- integrability
  have iLF := hF.intOn_L ha
  have iLY := hY.intOn_L ha
  have iDF := hF.intOn_D ha
  have iDY := hY.intOn_D ha
  have iXF := hF.intOn_X ha
  have iXY := hY.intOn_X ha
  have cF : ContinuousOn F (Ioi 0) := hF.cont.mono Ioi_subset_Ici_self
  have cY : ContinuousOn Y (Ioi 0) := hY.cont.mono Ioi_subset_Ici_self
  have cF' : ContinuousOn F' (Ioi 0) := hF.contD.mono Ioi_subset_Ici_self
  have cY' : ContinuousOn Y' (Ioi 0) := hY.contD.mono Ioi_subset_Ici_self
  have cW : ContinuousOn (fun y : ℝ => (ouW a y : ℂ)) (Ioi 0) :=
    (continuous_ofReal.comp (continuous_ouW a)).continuousOn
  have cI : ContinuousOn (fun y : ℝ => (y : ℂ)) (Ioi 0) := continuous_ofReal.continuousOn
  have hW : ∀ y, ‖(ouW a y : ℂ)‖ = ouW a y := fun y => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ouW_pos a y)]
  have hI : ∀ y : ℝ, ‖(y : ℂ)‖ = |y| := fun y => by rw [Complex.norm_real, Real.norm_eq_abs]
  have t1 : IntegrableOn (fun y => (ouW a y : ℂ) * (F y * Y y)) (Ioi 0) := by
    refine Integrable.mono' (iLF.add iLY) ((cW.mul (cF.mul cY)).aestronglyMeasurable
      measurableSet_Ioi) (Eventually.of_forall fun y => ?_)
    rw [norm_mul, norm_mul, hW, Pi.add_apply]
    have hw := (ouW_pos a y).le
    nlinarith [sq_nonneg (‖F y‖ - ‖Y y‖), norm_nonneg (F y), norm_nonneg (Y y)]
  have t2 : IntegrableOn (fun y => (ouW a y : ℂ) * (F' y * ((y : ℂ) * Y y))) (Ioi 0) := by
    refine Integrable.mono' (iDF.add iXY) ((cW.mul (cF'.mul (cI.mul cY))).aestronglyMeasurable
      measurableSet_Ioi) (Eventually.of_forall fun y => ?_)
    rw [norm_mul, norm_mul, norm_mul, hW, hI, Pi.add_apply]
    have hw := (ouW_pos a y).le
    have : ‖F' y‖ * (|y| * ‖Y y‖) ≤ ‖F' y‖ ^ 2 + y ^ 2 * ‖Y y‖ ^ 2 := by
      nlinarith [sq_nonneg (‖F' y‖ - |y| * ‖Y y‖), sq_abs y, norm_nonneg (F' y), abs_nonneg y,
        norm_nonneg (Y y)]
    nlinarith
  have t3 : IntegrableOn (fun y => (ouW a y : ℂ) * (F y * ((y : ℂ) * Y' y))) (Ioi 0) := by
    refine Integrable.mono' (iXF.add iDY) ((cW.mul (cF.mul (cI.mul cY'))).aestronglyMeasurable
      measurableSet_Ioi) (Eventually.of_forall fun y => ?_)
    rw [norm_mul, norm_mul, norm_mul, hW, hI, Pi.add_apply]
    have hw := (ouW_pos a y).le
    have : ‖F y‖ * (|y| * ‖Y' y‖) ≤ y ^ 2 * ‖F y‖ ^ 2 + ‖Y' y‖ ^ 2 := by
      nlinarith [sq_nonneg (|y| * ‖F y‖ - ‖Y' y‖), sq_abs y, norm_nonneg (F y), abs_nonneg y,
        norm_nonneg (Y' y)]
    nlinarith
  have t4 : IntegrableOn (fun y => (ouW a y : ℂ) * (((y : ℂ) * F y) * ((y : ℂ) * Y y)))
      (Ioi 0) := by
    refine Integrable.mono' (iXF.add iXY) ((cW.mul ((cI.mul cF).mul (cI.mul cY))).aestronglyMeasurable
      measurableSet_Ioi) (Eventually.of_forall fun y => ?_)
    rw [norm_mul, norm_mul, norm_mul, norm_mul, hW, hI, Pi.add_apply]
    have hw := (ouW_pos a y).le
    have : |y| * ‖F y‖ * (|y| * ‖Y y‖) ≤ y ^ 2 * ‖F y‖ ^ 2 + y ^ 2 * ‖Y y‖ ^ 2 := by
      nlinarith [sq_nonneg (|y| * ‖F y‖ - |y| * ‖Y y‖), sq_abs y, norm_nonneg (F y),
        abs_nonneg y, norm_nonneg (Y y)]
    nlinarith
  have ig' : IntegrableOn g' (Ioi 0) := by
    have := ((t1.add t2).add t3).sub (t4.const_mul (a : ℂ))
    refine this.congr_fun (fun y _ => ?_) measurableSet_Ioi
    simp only [hg', Pi.add_apply, Pi.sub_apply]
    ring
  have ig : IntegrableOn g (Ioi 0) := by
    refine Integrable.mono' (iXF.add iLY) ((cW.mul (cI.mul (cF.mul cY))).aestronglyMeasurable
      measurableSet_Ioi) (Eventually.of_forall fun y => ?_)
    simp only [hg]
    rw [norm_mul, norm_mul, norm_mul, hW, hI, Pi.add_apply]
    have hw := (ouW_pos a y).le
    have : |y| * (‖F y‖ * ‖Y y‖) ≤ y ^ 2 * ‖F y‖ ^ 2 + ‖Y y‖ ^ 2 := by
      nlinarith [sq_nonneg (|y| * ‖F y‖ - ‖Y y‖), sq_abs y, norm_nonneg (F y), abs_nonneg y,
        norm_nonneg (Y y)]
    nlinarith
  have hlim := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hgd ig' ig
  have hcont : ContinuousWithinAt g (Ici 0) 0 := by
    have := ((continuous_ofReal.comp (continuous_ouW a)).continuousOn.mul
      (continuous_ofReal.continuousOn.mul (hF.cont.mul hY.cont))) 0 self_mem_Ici
    exact this
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont hgd ig' hlim
  have hg0 : g 0 = 0 := by simp [hg]
  rw [hg0, sub_zero] at hftc
  -- split the integral
  have h12 : IntegrableOn (fun y => (ouW a y : ℂ) * (F y * Y y) +
      (ouW a y : ℂ) * (F' y * ((y : ℂ) * Y y))) (Ioi 0) := t1.add t2
  have h123 : IntegrableOn (fun y => (ouW a y : ℂ) * (F y * Y y) +
      (ouW a y : ℂ) * (F' y * ((y : ℂ) * Y y)) + (ouW a y : ℂ) * (F y * ((y : ℂ) * Y' y)))
      (Ioi 0) := h12.add t3
  have h4 : IntegrableOn (fun y => (a : ℂ) * ((ouW a y : ℂ) * (((y : ℂ) * F y) * ((y : ℂ) * Y y))))
      (Ioi 0) := t4.const_mul (a : ℂ)
  have hsplit : ∫ y in Ioi 0, g' y = (∫ y in Ioi 0, (ouW a y : ℂ) * (F y * Y y)) +
      (∫ y in Ioi 0, (ouW a y : ℂ) * (F' y * ((y : ℂ) * Y y))) +
      (∫ y in Ioi 0, (ouW a y : ℂ) * (F y * ((y : ℂ) * Y' y))) -
      (a : ℂ) * ∫ y in Ioi 0, (ouW a y : ℂ) * (((y : ℂ) * F y) * ((y : ℂ) * Y y)) := by
    have e : ∫ y in Ioi 0, g' y = ∫ y in Ioi 0, ((ouW a y : ℂ) * (F y * Y y) +
        (ouW a y : ℂ) * (F' y * ((y : ℂ) * Y y)) + (ouW a y : ℂ) * (F y * ((y : ℂ) * Y' y)) -
        (a : ℂ) * ((ouW a y : ℂ) * (((y : ℂ) * F y) * ((y : ℂ) * Y y)))) := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun y _ => ?_)
      simp only [hg']
      ring
    rw [e, integral_sub h123 h4, integral_add h12 t3, integral_add t1 t2, integral_const_mul]
  rw [hsplit] at hftc
  have conv : ∀ G : ℝ → ℂ, ∫ y, G y ∂(ouMeasure a) = ∫ y in Ioi 0, (ouW a y : ℂ) * G y := by
    intro G
    rw [integral_ouMeasure]
    refine setIntegral_congr_fun measurableSet_Ioi (fun y _ => ?_)
    rw [Complex.real_smul]
  rw [conv, conv, conv, conv]
  linear_combination hftc

/-- The moment `xŶ` of a domain element, as an element of `𝓗`. -/
noncomputable def xLp (ha : 0 < a) (Y : ouDomain ha) : 𝓗 :=
  (nice_ouRep ha Y).memX.toLp (fun y => (y : ℂ) * ouRep ha (Y : 𝓗) y)

/-- Inner products through representatives. -/
lemma inner_eq_of_ae {v w : 𝓗} {f g : ℝ → ℂ} (hv : (v : ℝ → ℂ) =ᵐ[ouMeasure a] f)
    (hw : (w : ℝ → ℂ) =ᵐ[ouMeasure a] g) :
    inner ℂ v w = ∫ y, conj (f y) * g y ∂(ouMeasure a) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hv, hw] with y h1 h2
  rw [h1, h2, RCLike.inner_apply']

/-- **Integration by parts against `x∂ₓ` on the form domain**: for `r` in the form domain and `Y`
in the Hermite domain, `⟨r, x∂Y⟩ = -⟨r', xY⟩ - ⟨r, Y⟩ + a⟨xr, xY⟩`, i.e.
`∫m r̄ xY' = -∫m (r̄' x + r̄ - a x²r̄)Y` (the factor `x` removes the boundary term at `0`, the
Gaussian the one at infinity). -/
theorem inner_dilOp_form (ha : 0 < a) {r : 𝓗} (hr : r ∈ formDomain ha) (Y : ouDomain ha) :
    inner ℂ r (dilOp ha Y) = -inner ℂ (wDer ha r) (xLp ha Y) - inner ℂ r (Y : 𝓗) +
      (a : ℂ) * inner ℂ (momLp ha r) (xLp ha Y) := by
  have hN : ∀ N, inner ℂ (hTrunc ha r N) (dilOp ha Y) =
      -inner ℂ (dPart ha r N) (xLp ha Y) - inner ℂ (hTrunc ha r N) (Y : 𝓗) +
        (a : ℂ) * inner ℂ (momTrunc ha r N) (xLp ha Y) := by
    intro N
    set rN : ouDomain ha := ⟨hTrunc ha r N, hTrunc_mem ha r N⟩ with hrN
    have hn := (nice_ouRep ha rN).conj
    have hY := nice_ouRep ha Y
    have ibp := hn.ibp_moment ha hY
    have hrf := (ouRep_spec ha (mem_formDomain_of_ouDomain ha rN)).2.1
    have hYf := (ouRep_spec ha (mem_formDomain_of_ouDomain ha Y)).2.1
    have i1 : inner ℂ (hTrunc ha r N) (dilOp ha Y) = ∫ y, conj (ouRep ha (rN : 𝓗) y) *
        ((y : ℂ) * ouRepD ha Y y) ∂(ouMeasure a) := inner_eq_of_ae hrf (dilOp_ae ha Y)
    have i2 : inner ℂ (dPart ha r N) (xLp ha Y) = ∫ y, conj (ouRepD ha rN y) *
        ((y : ℂ) * ouRep ha (Y : 𝓗) y) ∂(ouMeasure a) := by
      rw [show dPart ha r N = dLp ha rN from (dLp_hTrunc (ha := ha) r N).symm]
      exact inner_eq_of_ae (dLp_ae ha rN) hY.memX.coeFn_toLp
    have i3 : inner ℂ (hTrunc ha r N) (Y : 𝓗) = ∫ y, conj (ouRep ha (rN : 𝓗) y) *
        ouRep ha (Y : 𝓗) y ∂(ouMeasure a) := inner_eq_of_ae hrf hYf
    have i4 : inner ℂ (momTrunc ha r N) (xLp ha Y) = ∫ y, ((y : ℂ) * conj (ouRep ha (rN : 𝓗) y)) *
        ((y : ℂ) * ouRep ha (Y : 𝓗) y) ∂(ouMeasure a) := by
      refine (inner_eq_of_ae (v := momTrunc ha r N) (w := xLp ha Y)
        (nice_ouRep ha rN).memX.coeFn_toLp hY.memX.coeFn_toLp).trans ?_
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [map_mul, Complex.conj_ofReal]
    rw [i1, i2, i3, i4]
    exact ibp
  have hL : Tendsto (fun N => inner ℂ (hTrunc ha r N) (dilOp ha Y)) atTop
      (𝓝 (inner ℂ r (dilOp ha Y))) := (tendsto_hTrunc ha r).inner tendsto_const_nhds
  have hR : Tendsto (fun N => -inner ℂ (dPart ha r N) (xLp ha Y) -
      inner ℂ (hTrunc ha r N) (Y : 𝓗) + (a : ℂ) * inner ℂ (momTrunc ha r N) (xLp ha Y)) atTop
      (𝓝 (-inner ℂ (wDer ha r) (xLp ha Y) - inner ℂ r (Y : 𝓗) +
        (a : ℂ) * inner ℂ (momLp ha r) (xLp ha Y))) :=
    ((((tendsto_wDer ha hr).inner tendsto_const_nhds).neg).sub
      ((tendsto_hTrunc ha r).inner tendsto_const_nhds)).add
      (((tendsto_momLp ha hr).inner tendsto_const_nhds).const_mul _)
  simp_rw [hN] at hL
  exact tendsto_nhds_unique hL hR

end WeakDeriv

end ThermoBlowup.AgmonScalar
