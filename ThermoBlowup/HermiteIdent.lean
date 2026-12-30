/-
# The Hermite realization in terms of the actual functions

For `u` in the Hermite domain `D(A₁)` with continuous representative `ŷ` (`ouRep`) and derivative
representative `ŷ'` (`ouRepD`), the abstract Hermite quantities are the actual weighted integrals
(the identifications used in the proof of Proposition `rc9:Qfree` and in the real-form identities of
`fuelcommonv4:realform`, `greenV4:scalar`, `highv4:formidentities`):

* `∫ m|ŷ'|² = ∑ 2ak|cₖ|²` (the form norm), and `ŷ' ∈ L²(m)`;
* `∫ m x²|ŷ|² = ‖B‖²/a`, with `B = (√(2k+1)cₖ + √(2k+2)cₖ₊₁)` the odd Hermite coefficients of
  `√a·xu`, and `xŷ ∈ L²(m)`;
* hence the real-form identity of the common fuel operator
  `Re⟨u, -T_mu⟩ = ν∫m|ŷ'|² + (1-ν)(a²/2)∫mx²|ŷ|² + ∫(μ - V)|ŷ|²m - ((1-ν)a/2 + μ)∫m|ŷ|²`,
  and `Re⟨v, -A₁v⟩ = ∫m|v̂'|²` for the thermal operator.

The limits are taken by a general `L²` limit lemma: partial sums with vanishing `L²` tails that
converge pointwise converge in `L²` to their pointwise limit. The moment identity uses the odd
Hermite functions on the half-line and `tHeₙ(t) = Heₙ₊₁(t) + nHeₙ₋₁(t)`.
-/
import ThermoBlowup.DomainFlux

open Real MeasureTheory Set Filter Topology Polynomial ComplexConjugate

namespace ThermoBlowup

/-! ### `L²` limits of partial sums -/

section Limit

lemma norm_toLp_sq {μ : Measure ℝ} {f : ℝ → ℂ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]

/-- **The `L²` limit of partial sums**: functions `F N ∈ L²(μ)` with `∫‖F N - F M‖² ≤ t M → 0`
for `M ≤ N`, converging a.e. to `G`, converge to `G` in `L²(μ)`. -/
theorem L2_limit {μ : Measure ℝ} {F : ℕ → ℝ → ℂ} {G : ℝ → ℂ} (hF : ∀ N, MemLp (F N) 2 μ)
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0))
    (hdiff : ∀ M N, M ≤ N → ∫ x, ‖F N x - F M x‖ ^ 2 ∂μ ≤ t M)
    (hpt : ∀ᵐ x ∂μ, Tendsto (fun N => F N x) atTop (𝓝 (G x))) :
    ∃ hG : MemLp G 2 μ, Tendsto (fun N => (hF N).toLp (F N)) atTop (𝓝 (hG.toLp G)) := by
  set Φ : ℕ → Lp ℂ 2 μ := fun N => (hF N).toLp (F N) with hΦ
  have hd : ∀ M N, M ≤ N → ‖Φ N - Φ M‖ ^ 2 ≤ t M := by
    intro M N h
    rw [norm_sq_eq_integral]
    have hae : (⇑(Φ N - Φ M)) =ᵐ[μ] fun x => F N x - F M x := by
      filter_upwards [Lp.coeFn_sub (Φ N) (Φ M), (hF N).coeFn_toLp, (hF M).coeFn_toLp]
        with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    rw [integral_congr_ae (hae.mono fun x hx => by rw [hx])]
    exact hdiff M N h
  have hc : CauchySeq Φ := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨M, hM⟩ := (ht.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε ^ 2))).exists_forall_of_atTop
    refine ⟨M, fun N hN => ?_⟩
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le (lt_of_le_of_lt (hd M N hN) (hM M le_rfl))
  obtain ⟨Fl, hFl⟩ := cauchySeq_tendsto_of_complete hc
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hFl).exists_seq_tendsto_ae
  have hall : ∀ᵐ x ∂μ, ∀ N, Φ N x = F N x := ae_all_iff.mpr fun N => (hF N).coeFn_toLp
  have hFG : (Fl : ℝ → ℂ) =ᵐ[μ] G := by
    filter_upwards [hae, hall, hpt] with x h1 h2 h3
    simp only [h2] at h1
    exact tendsto_nhds_unique h1 (h3.comp hns.tendsto_atTop)
  have hG : MemLp G 2 μ := (Lp.memLp Fl).ae_eq hFG
  refine ⟨hG, ?_⟩
  have e : hG.toLp G = Fl := by
    rw [MemLp.toLp_congr hG (Lp.memLp Fl) hFG.symm, Lp.toLp_coeFn]
  rw [e]
  exact hFl

/-- The squared norms converge along an `L²` limit. -/
theorem L2_limit_norm {μ : Measure ℝ} {F : ℕ → ℝ → ℂ} {G : ℝ → ℂ} (hF : ∀ N, MemLp (F N) 2 μ)
    (hG : MemLp G 2 μ) (hlim : Tendsto (fun N => (hF N).toLp (F N)) atTop (𝓝 (hG.toLp G))) :
    Tendsto (fun N => ∫ x, ‖F N x‖ ^ 2 ∂μ) atTop (𝓝 (∫ x, ‖G x‖ ^ 2 ∂μ)) := by
  have h := ((continuous_norm.tendsto _).comp hlim).pow 2
  simp only [Function.comp_apply, norm_toLp_sq] at h
  exact h

end Limit

/-! ### The derivative: `∫m|ŷ'|² = ∑2ak|cₖ|²` -/

section Deriv

variable {a : ℝ}

/-- The derivative partial sum `∑_{k ∈ s} cₖhₖ'`. -/
noncomputable def dSum (a : ℝ) (c : ℕ → ℂ) (s : Finset ℕ) (x : ℝ) : ℂ :=
  ∑ k ∈ s, c k * (hermDeriv a k x : ℂ)

lemma memLp_dSum (ha : 0 < a) (c : ℕ → ℂ) (s : Finset ℕ) :
    MemLp (dSum a c s) 2 (ouMeasure a) := by
  unfold dSum
  exact memLp_finsetSum s fun k _ => ((memLp_hermDeriv_real ha k).ofReal).const_mul (c k)

lemma integral_dSum_sq (ha : 0 < a) (c : ℕ → ℂ) (s : Finset ℕ) :
    ∫ x, ‖dSum a c s x‖ ^ 2 ∂(ouMeasure a) = ∑ k ∈ s, 2 * a * k * ‖c k‖ ^ 2 := by
  rw [integral_ouMeasure]
  simp only [smul_eq_mul]
  exact integral_norm_sq_hermDeriv_sum ha s c

/-- **The derivative representative is in `L²(m)` and its norm is the form norm**:
`∫ m|ŷ'|² = ∑ 2ak|cₖ|²` on the Hermite domain, with `ŷ' = lim ∑cₖhₖ'` in `L²(m)`. -/
theorem ouRepD_L2 (ha : 0 < a) (u : ouDomain ha) :
    MemLp (ouRepD ha u) 2 (ouMeasure a) ∧
      ∫ x, ‖ouRepD ha u x‖ ^ 2 ∂(ouMeasure a) = formNormSq ha (u : Lp ℂ 2 (ouMeasure a)) := by
  set c := ((hermiteBasis ha).repr (u : Lp ℂ 2 (ouMeasure a)) : ℕ → ℂ) with hc
  set w : ℕ → ℝ := fun k => 2 * a * k * ‖c k‖ ^ 2 with hw
  have hw0 : ∀ k, 0 ≤ w k := fun k => by have := ha.le; positivity
  have hws : Summable w := mem_formDomain_of_ouDomain ha u
  have hdiff : ∀ M N, M ≤ N → ∫ x, ‖dSum a c (Finset.range N) x - dSum a c (Finset.range M) x‖ ^ 2
      ∂(ouMeasure a) ≤ ∑' k, w (k + M) := by
    intro M N h
    have e : ∀ x, dSum a c (Finset.range N) x - dSum a c (Finset.range M) x =
        dSum a c (Finset.Ico M N) x := by
      intro x; simp only [dSum]; rw [← Finset.sum_range_add_sum_Ico _ h]; ring
    simp_rw [e]
    rw [integral_dSum_sq ha]
    exact sum_Ico_le_tail hw0 hws M N
  have hpt : ∀ᵐ x ∂(ouMeasure a), Tendsto (fun N => dSum a c (Finset.range N) x) atTop
      (𝓝 (ouRepD ha u x)) :=
    ae_ouMeasure_of_pos fun x hx => tendsto_partial_sumD ha u hx.le
  obtain ⟨hG, hlim⟩ := L2_limit (fun N => memLp_dSum ha c (Finset.range N))
    (tendsto_sum_nat_add w) hdiff hpt
  refine ⟨hG, ?_⟩
  have h2 := L2_limit_norm _ hG hlim
  simp only [integral_dSum_sq ha] at h2
  exact tendsto_nhds_unique h2 hws.hasSum.tendsto_sum_nat

end Deriv

/-! ### The moment: `∫ m x²|ŷ|² = ‖B‖²/a` -/

section Moment

variable {a : ℝ}

/-- The normalization ratio `rₖ = cₖ₊₁/((2k + 2)cₖ)` (which is `√((2k+1)/(2k+2))`). -/
noncomputable def hermRatio (a : ℝ) (k : ℕ) : ℝ := hermC a (k + 1) / ((2 * k + 2) * hermC a k)

/-- `tHe₂ₖ(t) = He₂ₖ₊₂'(t)/(2k + 2) + He₂ₖ'(t)`. -/
lemma hermite_X_even (k : ℕ) (t : ℝ) :
    t * aeval t (hermite (2 * k)) =
      aeval t (derivative (hermite (2 * (k + 1)))) / (2 * k + 2) +
        aeval t (derivative (hermite (2 * k))) := by
  have h1 := congrArg (aeval t) (hermite_succ (2 * k))
  have h2 := congrArg (aeval t) (hermite_derivative (2 * k + 1))
  simp only [map_sub, map_mul, aeval_X, map_add, map_natCast, map_one] at h1 h2
  have e : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
  rw [e, h2, h1]
  have hk : (2 * k + 2 : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- **`xhₖ = (rₖhₖ₊₁' + hₖ')/a`**. -/
lemma x_hermFun (ha : 0 < a) (k : ℕ) (x : ℝ) :
    x * hermFun a k x = (hermRatio a k * hermDeriv a (k + 1) x + hermDeriv a k x) / a := by
  have hsa : 0 < √a := Real.sqrt_pos.mpr ha
  have hC := (hermC_pos ha k).ne'
  have hC1 := (hermC_pos ha (k + 1)).ne'
  have h := hermite_X_even k (√a * x)
  have hsa2 : √a * √a = a := Real.mul_self_sqrt ha.le
  have hk : (2 * k + 2 : ℝ) ≠ 0 := by positivity
  unfold hermFun hermDeriv hermRatio
  set P := aeval (√a * x) (hermite (2 * k))
  set Q := aeval (√a * x) (derivative (hermite (2 * (k + 1))))
  set R := aeval (√a * x) (derivative (hermite (2 * k)))
  have e : (hermC a (k + 1) / ((2 * k + 2) * hermC a k) * (√a * Q / hermC a (k + 1)) +
      √a * R / hermC a k) / a = √a * (Q / (2 * k + 2) + R) / (a * hermC a k) := by
    field_simp
  rw [e, ← h, show √a * (√a * x * P) = a * (x * P) by linear_combination (x * P) * hsa2]
  field_simp

/-- The coefficients of `x∑cₖhₖ` in the derivative basis: `ξ₀ = c₀/a`,
`ξⱼ₊₁ = (cⱼ₊₁ + rⱼcⱼ)/a`. -/
noncomputable def xCoeff (a : ℝ) (c : ℕ → ℂ) : ℕ → ℂ
  | 0 => c 0 / a
  | j + 1 => (c (j + 1) + (hermRatio a j : ℂ) * c j) / a

/-- Truncation `c·1_{[0,N)}`. -/
noncomputable def trunc (c : ℕ → ℂ) (N : ℕ) : ℕ → ℂ := fun k => if k < N then c k else 0

/-- **`x∑_{k<N}cₖhₖ = ∑_{j≤N} ξⱼ(c·1_{[0,N)})hⱼ'`.** -/
lemma x_partial_sum (ha : 0 < a) (c : ℕ → ℂ) (N : ℕ) (x : ℝ) :
    (x : ℂ) * ∑ k ∈ Finset.range N, c k * (hermFun a k x : ℂ) =
      dSum a (xCoeff a (trunc c N)) (Finset.range (N + 1)) x := by
  induction N with
  | zero =>
    simp [dSum, hermDeriv_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hxh : (x : ℂ) * (c N * (hermFun a N x : ℂ)) =
        c N / a * (hermDeriv a N x : ℂ) + (hermRatio a N : ℂ) * c N / a *
          (hermDeriv a (N + 1) x : ℂ) := by
      have := congrArg (fun r : ℝ => (r : ℂ)) (x_hermFun ha N x)
      push_cast at this
      have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
      calc (x : ℂ) * (c N * (hermFun a N x : ℂ)) = c N * ((x : ℂ) * (hermFun a N x : ℂ)) := by ring
        _ = _ := by rw [this]; field_simp; ring
    rw [hxh]
    simp only [dSum]
    rw [Finset.sum_range_succ _ (N + 1)]
    -- the coefficients up to `N` change only at `N`
    have hdiff : ∀ j ∈ Finset.range (N + 1), xCoeff a (trunc c (N + 1)) j * (hermDeriv a j x : ℂ) =
        xCoeff a (trunc c N) j * (hermDeriv a j x : ℂ) +
          if j = N then c N / a * (hermDeriv a N x : ℂ) else 0 := by
      intro j hj
      rw [Finset.mem_range] at hj
      rcases j with _ | j
      · simp only [xCoeff, trunc]
        split_ifs with h1 h2 h3 <;> first | omega | (simp_all; try ring)
      · simp only [xCoeff, trunc]
        split_ifs <;> first | omega | (simp_all; try ring)
    rw [Finset.sum_congr rfl hdiff, Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range (N + 1)) N,
      if_pos (Finset.self_mem_range_succ N)]
    have hlast : xCoeff a (trunc c (N + 1)) (N + 1) = (hermRatio a N : ℂ) * c N / a := by
      simp only [xCoeff, trunc]
      split_ifs <;> first | omega | (simp_all; try ring)
    rw [hlast]
    ring

lemma hermC_succ (ha : 0 < a) (i : ℕ) :
    hermC a (i + 1) = √(2 * i + 2) * √(2 * i + 1) * hermC a i := by
  have h1 := hermC_sq ha (i + 1)
  have h0 := hermC_sq ha i
  have hf : ((2 * (i + 1)).factorial : ℝ) = (2 * i + 2) * (2 * i + 1) * (2 * i).factorial := by
    rw [show 2 * (i + 1) = (2 * i + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  have hpos : 0 ≤ √(2 * i + 2) * √(2 * i + 1) * hermC a i := by
    have := (hermC_pos ha i).le; positivity
  rw [← Real.sqrt_sq (hermC_pos ha (i + 1)).le, ← Real.sqrt_sq hpos]
  congr 1
  rw [h1, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), h0, hf]
  ring

lemma sqrt_mul_hermRatio (ha : 0 < a) (i : ℕ) : √(2 * i + 2) * hermRatio a i = √(2 * i + 1) := by
  unfold hermRatio
  rw [hermC_succ ha i]
  have hC := (hermC_pos ha i).ne'
  have h2 : (0 : ℝ) < 2 * i + 2 := by positivity
  have hs : √(2 * i + 2) * √(2 * i + 2) = 2 * i + 2 := Real.mul_self_sqrt h2.le
  rw [mul_div_assoc', div_eq_iff (by positivity)]
  linear_combination (√(2 * i + 1) * hermC a i) * hs

lemma hermRatio_nonneg (ha : 0 < a) (i : ℕ) : 0 ≤ hermRatio a i := by
  unfold hermRatio
  have := (hermC_pos ha i).le
  have := (hermC_pos ha (i + 1)).le
  positivity

lemma hermRatio_le_one (ha : 0 < a) (i : ℕ) : hermRatio a i ≤ 1 := by
  have h := sqrt_mul_hermRatio ha i
  have h2 : (0 : ℝ) < √(2 * i + 2) := Real.sqrt_pos.mpr (by positivity)
  have h3 : √(2 * i + 1) ≤ √(2 * i + 2) := Real.sqrt_le_sqrt (by linarith)
  by_contra hc
  push_neg at hc
  nlinarith

/-- `‖ξⱼ₊₁(d)‖² ≤ 2(‖dⱼ₊₁‖² + ‖dⱼ‖²)/a²`. -/
lemma norm_xCoeff_succ_sq (ha : 0 < a) (d : ℕ → ℂ) (i : ℕ) :
    ‖xCoeff a d (i + 1)‖ ^ 2 ≤ 2 * (‖d (i + 1)‖ ^ 2 + ‖d i‖ ^ 2) / a ^ 2 := by
  simp only [xCoeff]
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha, div_pow]
  gcongr
  have hr0 := hermRatio_nonneg ha i
  have hr1 := hermRatio_le_one ha i
  have h1 : ‖(hermRatio a i : ℂ) * d i‖ ≤ ‖d i‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
    exact mul_le_of_le_one_left (norm_nonneg _) hr1
  have h2 := norm_add_le (d (i + 1)) ((hermRatio a i : ℂ) * d i)
  have h3 : ‖d (i + 1) + (hermRatio a i : ℂ) * d i‖ ≤ ‖d (i + 1)‖ + ‖d i‖ := h2.trans (by linarith)
  nlinarith [sq_nonneg (‖d (i + 1)‖ - ‖d i‖), mul_self_le_mul_self (norm_nonneg _) h3,
    norm_nonneg (d (i + 1)), norm_nonneg (d i)]

/-- `2a(i+1)‖ξᵢ₊₁(c)‖² = ‖√(2i+1)cᵢ + √(2i+2)cᵢ₊₁‖²/a`. -/
lemma xCoeff_succ_norm (ha : 0 < a) (c : ℕ → ℂ) (i : ℕ) :
    2 * a * ((i + 1 : ℕ) : ℝ) * ‖xCoeff a c (i + 1)‖ ^ 2 =
      ‖((√(2 * i + 1) : ℝ) : ℂ) * c i + ((√(2 * i + 2) : ℝ) : ℂ) * c (i + 1)‖ ^ 2 / a := by
  have hB : ((√(2 * i + 1) : ℝ) : ℂ) * c i + ((√(2 * i + 2) : ℝ) : ℂ) * c (i + 1) =
      ((√(2 * i + 2) : ℝ) : ℂ) * (c (i + 1) + (hermRatio a i : ℂ) * c i) := by
    rw [← sqrt_mul_hermRatio ha i]; push_cast; ring
  rw [hB, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (by positivity)]
  simp only [xCoeff]
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha, div_pow]
  have ha' : a ≠ 0 := ha.ne'
  push_cast
  field_simp

/-- **The moment of the representative**: `xŷ ∈ L²(m)` and `∫ m x²|ŷ|² = ‖B‖²/a` on the
Hermite domain. -/
theorem ouRep_moment_L2 (ha : 0 < a) (u : ouDomain ha) :
    MemLp (fun x : ℝ => (x : ℂ) * ouRep ha (u : Lp ℂ 2 (ouMeasure a)) x) 2 (ouMeasure a) ∧
      ∫ x : ℝ, ‖(x : ℂ) * ouRep ha (u : Lp ℂ 2 (ouMeasure a)) x‖ ^ 2 ∂(ouMeasure a) =
        ‖seqB u‖ ^ 2 / a := by
  set c := ((hermiteBasis ha).repr (u : Lp ℂ 2 (ouMeasure a)) : ℕ → ℂ) with hc
  set F : ℕ → ℝ → ℂ := fun N x => (x : ℂ) * ∑ k ∈ Finset.range N, c k * (hermFun a k x : ℂ)
    with hF
  have hFd : ∀ N, F N = dSum a (xCoeff a (trunc c N)) (Finset.range (N + 1)) := fun N => by
    funext x; exact x_partial_sum ha c N x
  have hFm : ∀ N, MemLp (F N) 2 (ouMeasure a) := fun N => by
    rw [hFd]; exact memLp_dSum ha _ _
  -- weights `(k + 1)‖cₖ‖²`
  set w : ℕ → ℝ := fun k => ((k : ℝ) + 1) * ‖c k‖ ^ 2 with hw
  have hw0 : ∀ k, 0 ≤ w k := fun k => by positivity
  have hws : Summable w := by
    have h1 := (mem_formDomain_of_ouDomain ha u).mul_left (1 / (2 * a))
    have h2 := summable_repr_sq ha (u : Lp ℂ 2 (ouMeasure a))
    refine (h1.add h2).congr fun k => ?_
    simp only [hw, hc]
    field_simp
  -- the tails
  have hdiff : ∀ M N, M ≤ N → ∫ x, ‖F N x - F M x‖ ^ 2 ∂(ouMeasure a) ≤
      8 / a * ∑' k, w (k + M) := by
    intro M N hMN
    set d : ℕ → ℂ := fun k => if M ≤ k then c k else 0 with hd
    have e : ∀ x, F N x - F M x = dSum a (xCoeff a (trunc d N)) (Finset.range (N + 1)) x := by
      intro x
      rw [← x_partial_sum ha d N x]
      simp only [hF, ← mul_sub]
      congr 1
      rw [← Finset.sum_range_add_sum_Ico _ hMN, add_sub_cancel_left,
        Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le M) hMN]
      have h0 : ∑ k ∈ Finset.Ico 0 M, d k * (hermFun a k x : ℂ) = 0 :=
        Finset.sum_eq_zero fun k hk => by
          rw [Finset.mem_Ico] at hk; simp [hd, show ¬ M ≤ k by omega]
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_Ico] at hk; simp [hd, hk.1]
    simp_rw [e]
    rw [integral_dSum_sq ha, Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
    have hb : ∀ i ∈ Finset.range N, 2 * a * ((i + 1 : ℕ) : ℝ) * ‖xCoeff a (trunc d N) (i + 1)‖ ^ 2 ≤
        4 / a * (((i : ℝ) + 1) * (‖trunc d N (i + 1)‖ ^ 2 + ‖trunc d N i‖ ^ 2)) := by
      intro i _
      have := norm_xCoeff_succ_sq ha (trunc d N) i
      have hi : (0 : ℝ) ≤ 2 * a * ((i + 1 : ℕ) : ℝ) := by positivity
      calc 2 * a * ((i + 1 : ℕ) : ℝ) * ‖xCoeff a (trunc d N) (i + 1)‖ ^ 2 ≤
          2 * a * ((i + 1 : ℕ) : ℝ) * (2 * (‖trunc d N (i + 1)‖ ^ 2 + ‖trunc d N i‖ ^ 2) / a ^ 2) :=
            mul_le_mul_of_nonneg_left this hi
        _ = 4 / a * (((i : ℝ) + 1) * (‖trunc d N (i + 1)‖ ^ 2 + ‖trunc d N i‖ ^ 2)) := by
            push_cast; field_simp; ring
    refine (Finset.sum_le_sum hb).trans ?_
    rw [← Finset.mul_sum]
    have h8 : (8 : ℝ) / a = 4 / a * 2 := by ring
    rw [h8, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    -- `∑_{i<N} (i+1)(‖dᵢ₊₁‖² + ‖dᵢ‖²) ≤ 2∑_{k∈[M,N)} (k+1)‖cₖ‖²`
    have hpt : ∀ i ∈ Finset.range N, ((i : ℝ) + 1) * (‖trunc d N (i + 1)‖ ^ 2 + ‖trunc d N i‖ ^ 2) ≤
        (if M ≤ i + 1 ∧ i + 1 < N then w (i + 1) else 0) + (if M ≤ i then w i else 0) := by
      intro i hi
      rw [Finset.mem_range] at hi
      simp only [trunc, hd, hw]
      split_ifs <;> first | omega | (simp <;> nlinarith [norm_nonneg (c (i + 1)), norm_nonneg (c i)])
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [Finset.sum_add_distrib]
    have t1 : ∑ i ∈ Finset.range N, (if M ≤ i + 1 ∧ i + 1 < N then w (i + 1) else 0) ≤
        ∑ k ∈ Finset.Ico M N, w k := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      have hinj : ∀ i ∈ (Finset.range N).filter (fun i => M ≤ i + 1 ∧ i + 1 < N),
          ∀ j ∈ (Finset.range N).filter (fun i => M ≤ i + 1 ∧ i + 1 < N), i + 1 = j + 1 → i = j :=
        fun i _ j _ h => by omega
      rw [← Finset.sum_image hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => hw0 k
      intro k hk
      rw [Finset.mem_image] at hk
      obtain ⟨i, hi, rfl⟩ := hk
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_Ico]; omega
    have t2 : ∑ i ∈ Finset.range N, (if M ≤ i then w i else 0) ≤ ∑ k ∈ Finset.Ico M N, w k := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => hw0 k
      intro k hk
      rw [Finset.mem_filter, Finset.mem_range] at hk
      rw [Finset.mem_Ico]; omega
    have t3 := sum_Ico_le_tail hw0 hws M N
    linarith
  have ht : Tendsto (fun M => 8 / a * ∑' k, w (k + M)) atTop (𝓝 0) := by
    have := (tendsto_sum_nat_add w).const_mul (8 / a)
    rwa [mul_zero] at this
  have hpt : ∀ᵐ x ∂(ouMeasure a), Tendsto (fun N => F N x) atTop
      (𝓝 ((x : ℂ) * ouRep ha (u : Lp ℂ 2 (ouMeasure a)) x)) :=
    ae_ouMeasure_of_pos fun x hx =>
      ((ouRep_spec ha (mem_formDomain_of_ouDomain ha u)).2.2.2 x hx.le).const_mul _
  obtain ⟨hG, hlim⟩ := L2_limit hFm ht hdiff hpt
  refine ⟨hG, ?_⟩
  have h2 := L2_limit_norm hFm hG hlim
  -- the norms: `∫‖F (M+1)‖² = ∑_{i<M}‖Bᵢ‖²/a + 2(M+1)rₘ²‖cₘ‖²/a`
  have hB := lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal) (seqB u)
  rw [ENNReal.toReal_ofNat] at hB
  simp only [Real.rpow_two] at hB
  have hnorm : ∀ M : ℕ, ∫ x, ‖F (M + 1) x‖ ^ 2 ∂(ouMeasure a) =
      (∑ i ∈ Finset.range M, ‖(seqB u : ℕ → ℂ) i‖ ^ 2) / a +
        2 * a * ((M + 1 : ℕ) : ℝ) * ‖xCoeff a (trunc c (M + 1)) (M + 1)‖ ^ 2 := by
    intro M
    rw [hFd, integral_dSum_sq ha, Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
    congr 1
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have e1 : xCoeff a (trunc c (M + 1)) (i + 1) = xCoeff a c (i + 1) := by
      simp only [xCoeff, trunc, if_pos (show i + 1 < M + 1 by omega),
        if_pos (show i < M + 1 by omega)]
    rw [e1, xCoeff_succ_norm ha c i]
    rfl
  have hlast : Tendsto (fun M : ℕ => 2 * a * ((M + 1 : ℕ) : ℝ) *
      ‖xCoeff a (trunc c (M + 1)) (M + 1)‖ ^ 2) atTop (𝓝 0) := by
    have hle : ∀ M : ℕ, 2 * a * ((M + 1 : ℕ) : ℝ) * ‖xCoeff a (trunc c (M + 1)) (M + 1)‖ ^ 2 ≤
        4 / a * w M := by
      intro M
      have := norm_xCoeff_succ_sq ha (trunc c (M + 1)) M
      simp only [trunc, if_neg (show ¬ (M + 1 < M + 1) by omega),
        if_pos (show M < M + 1 by omega), norm_zero] at this
      have hM : (0 : ℝ) ≤ 2 * a * ((M + 1 : ℕ) : ℝ) := by positivity
      calc 2 * a * ((M + 1 : ℕ) : ℝ) * ‖xCoeff a (trunc c (M + 1)) (M + 1)‖ ^ 2 ≤
          2 * a * ((M + 1 : ℕ) : ℝ) * (2 * (0 ^ 2 + ‖c M‖ ^ 2) / a ^ 2) :=
            mul_le_mul_of_nonneg_left this hM
        _ = 4 / a * w M := by simp only [hw]; push_cast; field_simp; ring
    have hw' : Tendsto (fun M => 4 / a * w M) atTop (𝓝 0) := by
      have := hws.tendsto_atTop_zero.const_mul (4 / a)
      rwa [mul_zero] at this
    exact squeeze_zero (fun M => by positivity) hle hw'
  have h3 : Tendsto (fun M : ℕ => ∫ x, ‖F (M + 1) x‖ ^ 2 ∂(ouMeasure a)) atTop
      (𝓝 (‖seqB u‖ ^ 2 / a + 0)) := by
    simp_rw [hnorm]
    exact (hB.tendsto_sum_nat.div_const a).add hlast
  rw [add_zero] at h3
  exact tendsto_nhds_unique ((Filter.tendsto_add_atTop_iff_nat 1).mpr h2) h3

end Moment

/-! ### The real-form identities with the actual functions -/

section RealForm

variable {a : ℝ}

/-- `‖u‖² = ∫ m|ŷ|²` on the form domain. -/
lemma norm_sq_eq_integral_ouRep (ha : 0 < a) {u : Lp ℂ 2 (ouMeasure a)} (hu : u ∈ formDomain ha) :
    ‖u‖ ^ 2 = ∫ x, ‖ouRep ha u x‖ ^ 2 ∂(ouMeasure a) := by
  rw [norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [(ouRep_spec ha hu).2.1] with x hx
  rw [hx]

/-- **The thermal real-form identity** `Re⟨v, -A₁v⟩ = ∫ m|v̂'|²` on `D(A₁)`. -/
theorem ouGen_realform (ha : 0 < a) (v : ouDomain ha) :
    (inner ℂ (v : Lp ℂ 2 (ouMeasure a)) (-(ouGen ha v))).re =
      ∫ x, ‖ouRepD ha v x‖ ^ 2 ∂(ouMeasure a) := by
  rw [(ouRepD_L2 ha v).2, inner_eq_tsum_repr ha, formNormSq]
  have hs := mem_formDomain_of_ouDomain ha v
  have e : ∀ n : ℕ, conj (((hermiteBasis ha).repr (v : Lp ℂ 2 (ouMeasure a)) : ℕ → ℂ) n) *
      ((hermiteBasis ha).repr (-(ouGen ha v)) : ℕ → ℂ) n =
      ((2 * a * n * ‖((hermiteBasis ha).repr (v : Lp ℂ 2 (ouMeasure a)) : ℕ → ℂ) n‖ ^ 2 : ℝ) : ℂ) := by
    intro n
    rw [map_neg, lp.coeFn_neg, Pi.neg_apply, repr_ouGen, neg_neg, ← mul_assoc,
      mul_comm (conj _), mul_assoc, Complex.conj_mul']
    push_cast; ring
  rw [tsum_congr e, ← Complex.ofReal_tsum, Complex.ofReal_re]

/-- **The real-form identity of the common fuel operator with the actual functions**
(`fuelcommonv4:realform`, `highv4:formidentities`, the real form identity on the common operator
domain): for `u ∈ D(A₁)` with representative `ŷ`,
`Re⟨u, -T_mu⟩ = ν∫m|ŷ'|² + (1-ν)(a²/2)∫m x²|ŷ|² + ∫(μ - V)|ŷ|²m - ((1-ν)a/2 + μ)∫m|ŷ|²`. -/
theorem commonOp_realform_integral (ha : 0 < a) {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    {V : ℝ → ℝ} (hV : Measurable V) {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ x, |V x| ≤ K) (μ : ℝ)
    (u : ouDomain ha) :
    (inner ℂ (u : Lp ℂ 2 (ouMeasure a)) (-(commonOp ha hν1 hν2 V hV hK0 hK u))).re =
      ν * ∫ x, ‖ouRepD ha u x‖ ^ 2 ∂(ouMeasure a) +
        (1 - ν) * a ^ 2 / 2 * ∫ x : ℝ, ‖(x : ℂ) * ouRep ha (u : Lp ℂ 2 (ouMeasure a)) x‖ ^ 2
          ∂(ouMeasure a) +
        ∫ x, (μ - V x) * ‖ouRep ha (u : Lp ℂ 2 (ouMeasure a)) x‖ ^ 2 ∂(ouMeasure a) -
        ((1 - ν) * a / 2 + μ) * ∫ x, ‖ouRep ha (u : Lp ℂ 2 (ouMeasure a)) x‖ ^ 2 ∂(ouMeasure a) := by
  have hf := commonOp_realform (hν1 := hν1) (hν2 := hν2) (hV := hV) (hK0 := hK0) (hK := hK)
    ha (μ := μ) u
  have hform := mem_formDomain_of_ouDomain ha u
  have h1 : formD2 u = ∫ x, ‖ouRepD ha u x‖ ^ 2 ∂(ouMeasure a) := (ouRepD_L2 ha u).2.symm
  have h2 : ‖seqB u‖ ^ 2 / a = ∫ x : ℝ, ‖(x : ℂ) * ouRep ha (u : Lp ℂ 2 (ouMeasure a)) x‖ ^ 2
      ∂(ouMeasure a) := (ouRep_moment_L2 ha u).2.symm
  have h3 := norm_sq_eq_integral_ouRep ha hform
  -- `Re⟨u, M_Vu⟩ = ∫ V|ŷ|²`
  have hint : Integrable (fun x => ‖ouRep ha (u : Lp ℂ 2 (ouMeasure a)) x‖ ^ 2) (ouMeasure a) := by
    have := (Lp.memLp (u : Lp ℂ 2 (ouMeasure a))).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at this
    refine this.congr ?_
    filter_upwards [(ouRep_spec ha hform).2.1] with x hx
    rw [hx]
  have h4 : (inner ℂ (u : Lp ℂ 2 (ouMeasure a)) (mulOp V hV hK0 hK (u : Lp ℂ 2 (ouMeasure a)))).re =
      ∫ x, V x * ‖ouRep ha (u : Lp ℂ 2 (ouMeasure a)) x‖ ^ 2 ∂(ouMeasure a) := by
    rw [L2.inner_def]
    have e : (fun x => inner ℂ ((u : Lp ℂ 2 (ouMeasure a)) x)
        ((mulOp V hV hK0 hK (u : Lp ℂ 2 (ouMeasure a)) : Lp ℂ 2 (ouMeasure a)) x)) =ᵐ[ouMeasure a]
        fun x => ((V x * ‖ouRep ha (u : Lp ℂ 2 (ouMeasure a)) x‖ ^ 2 : ℝ) : ℂ) := by
      filter_upwards [mulOp_ae V hV hK0 hK (u : Lp ℂ 2 (ouMeasure a)), (ouRep_spec ha hform).2.1]
        with x h1 h2
      rw [h1, h2, RCLike.inner_apply, mul_assoc, Complex.mul_conj']
      push_cast; ring
    rw [integral_congr_ae e, integral_complex_ofReal, Complex.ofReal_re]
  have h5 : ∫ x, (μ - V x) * ‖ouRep ha (u : Lp ℂ 2 (ouMeasure a)) x‖ ^ 2 ∂(ouMeasure a) =
      μ * ∫ x, ‖ouRep ha (u : Lp ℂ 2 (ouMeasure a)) x‖ ^ 2 ∂(ouMeasure a) -
        ∫ x, V x * ‖ouRep ha (u : Lp ℂ 2 (ouMeasure a)) x‖ ^ 2 ∂(ouMeasure a) := by
    have hVint : Integrable (fun x => V x * ‖ouRep ha (u : Lp ℂ 2 (ouMeasure a)) x‖ ^ 2)
        (ouMeasure a) := by
      refine (hint.const_mul K).mono' ?_ (Eventually.of_forall fun x => ?_)
      · exact (hV.aestronglyMeasurable).mul hint.aestronglyMeasurable
      · have h0 : (0 : ℝ) ≤ ‖ouRep ha (u : Lp ℂ 2 (ouMeasure a)) x‖ ^ 2 := sq_nonneg _
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0]
        exact mul_le_mul_of_nonneg_right (hK x) h0
    rw [← integral_const_mul, ← integral_sub (hint.const_mul μ) hVint]
    congr 1; funext x; ring
  rw [hf, h1, h2, h3, h4, h5]

/-- **The imaginary part with the actual functions**:
`(Im⟨u, -T_mu⟩)² ≤ ((1-ν)a)²·∫m x²|ŷ|²·∫m|ŷ'|²`. -/
theorem commonOp_imag_integral (ha : 0 < a) {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    {V : ℝ → ℝ} (hV : Measurable V) {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ x, |V x| ≤ K)
    (u : ouDomain ha) :
    (inner ℂ (u : Lp ℂ 2 (ouMeasure a)) (-(commonOp ha hν1 hν2 V hV hK0 hK u))).im ^ 2 ≤
      ((1 - ν) * a) ^ 2 *
        (∫ x : ℝ, ‖(x : ℂ) * ouRep ha (u : Lp ℂ 2 (ouMeasure a)) x‖ ^ 2 ∂(ouMeasure a)) *
          ∫ x, ‖ouRepD ha u x‖ ^ 2 ∂(ouMeasure a) := by
  have h := commonOp_imag (hν1 := hν1) (hν2 := hν2) (hV := hV) (hK0 := hK0) (hK := hK) u
  rw [← (ouRep_moment_L2 ha u).2, show formD2 u = ∫ x, ‖ouRepD ha u x‖ ^ 2 ∂(ouMeasure a) from
    (ouRepD_L2 ha u).2.symm] at h
  exact h

end RealForm

end ThermoBlowup
