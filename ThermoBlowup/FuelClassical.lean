/-
# The common fuel operator acts classically

In Hermite coordinates the common fuel operator is `T_m = νA₁ - (1-ν)a·x∂ + M_V` with
`(x∂u)ₙ = 2ncₙ + √((2n+2)(2n+1))cₙ₊₁` (from `x hₖ₊₁' = (2k+2)hₖ₊₁ + √((2k+2)(2k+1))hₖ`). For
`u ∈ D(A₁)` the element `x∂u` is the actual function `xŷ'`; hence if `T_mu = f` a.e. with `f`
continuous and `V` continuous, the representative is a classical solution
`νŷ'' - axŷ' + Vŷ = f` on `(0, ∞)`. Together with the thermal component
(`coupled_thermal_classical`) every eigenvector of the realized coupled operator `𝓛` with
continuous coefficients is a classical solution of the coupled system: the identification of the
realizations needed in Lemma `outerrowsv4:C1`.
-/
import ThermoBlowup.OuterClassical

open Real MeasureTheory Set Filter Topology Polynomial

namespace ThermoBlowup

section Dilation

variable {a : ℝ}

/-- `XHe₂ⱼ₊₂' = (2j+2)He₂ⱼ₊₂ + (2j+2)(2j+1)He₂ⱼ`. -/
lemma hermite_X_deriv_even (j : ℕ) (t : ℝ) :
    t * aeval t (derivative (hermite (2 * (j + 1)))) =
      (2 * j + 2) * aeval t (hermite (2 * (j + 1))) +
        (2 * j + 2) * (2 * j + 1) * aeval t (hermite (2 * j)) := by
  have e : 2 * (j + 1) = 2 * j + 1 + 1 := by ring
  rw [e]
  have h1 := congrArg (aeval t) (hermite_derivative (2 * j + 1))
  have h2 := congrArg (aeval t) (hermite_succ (2 * j + 1))
  have h3 := congrArg (aeval t) (hermite_derivative (2 * j))
  simp only [map_sub, map_mul, aeval_X, map_add, map_natCast, map_one] at h1 h2 h3
  rw [h1, h2, h3]
  push_cast
  ring

/-- **`x hⱼ₊₁' = (2j+2)hⱼ₊₁ + √((2j+2)(2j+1))hⱼ`.** -/
lemma x_hermDeriv_succ (ha : 0 < a) (j : ℕ) (x : ℝ) :
    x * hermDeriv a (j + 1) x =
      (2 * j + 2) * hermFun a (j + 1) x + √((2 * j + 2) * (2 * j + 1)) * hermFun a j x := by
  have hC := (hermC_pos ha j).ne'
  have h := hermite_X_deriv_even j (√a * x)
  have hCs := hermC_succ ha j
  have hs1 : √(2 * (j : ℝ) + 2) * √(2 * j + 2) = 2 * j + 2 := Real.mul_self_sqrt (by positivity)
  have hs2 : √(2 * (j : ℝ) + 1) * √(2 * j + 1) = 2 * j + 1 := Real.mul_self_sqrt (by positivity)
  have hp1 : 0 < √(2 * (j : ℝ) + 2) := Real.sqrt_pos.mpr (by positivity)
  have hp2 : 0 < √(2 * (j : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  unfold hermDeriv hermFun
  rw [Real.sqrt_mul (by positivity), hCs]
  set P1 := aeval (√a * x) (hermite (2 * (j + 1)))
  set P0 := aeval (√a * x) (hermite (2 * j))
  set Q := aeval (√a * x) (derivative (hermite (2 * (j + 1))))
  have e1 : x * (√a * Q / (√(2 * j + 2) * √(2 * j + 1) * hermC a j)) =
      (√a * x * Q) / (√(2 * j + 2) * √(2 * j + 1) * hermC a j) := by ring
  rw [e1, h, add_div, mul_div_assoc]
  congr 1
  rw [mul_div_assoc', div_eq_div_iff (by positivity) hC]
  linear_combination (-(P0 * hermC a j) * (√(2 * (j : ℝ) + 1) * √(2 * j + 1))) * hs1 +
    (-(P0 * hermC a j) * (2 * (j : ℝ) + 2)) * hs2

/-- The coefficients of `x∂u`: `(x∂c)ₙ = 2ncₙ + √((2n+2)(2n+1))cₙ₊₁`. -/
noncomputable def dilCoeff (c : ℕ → ℂ) (n : ℕ) : ℂ :=
  (2 * n : ℂ) * c n + ((√((2 * n + 2) * (2 * n + 1)) : ℝ) : ℂ) * c (n + 1)

/-- **`x∑_{k<N}cₖhₖ' = ∑_{n<N}(x∂(c·1_{[0,N)}))ₙhₙ`.** -/
lemma x_dSum (ha : 0 < a) (c : ℕ → ℂ) (N : ℕ) (x : ℝ) :
    (x : ℂ) * dSum a c (Finset.range N) x =
      ∑ n ∈ Finset.range N, dilCoeff (trunc c N) n * (hermFun a n x : ℂ) := by
  induction N with
  | zero => simp [dSum]
  | succ N ih =>
    simp only [dSum] at ih ⊢
    rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ]
    rcases N with _ | M
    · simp [dilCoeff, trunc, hermDeriv_zero]
    · have hx : (x : ℂ) * (c (M + 1) * (hermDeriv a (M + 1) x : ℂ)) =
          c (M + 1) * ((2 * (M : ℂ) + 2) * (hermFun a (M + 1) x : ℂ) +
            ((√((2 * M + 2) * (2 * M + 1)) : ℝ) : ℂ) * (hermFun a M x : ℂ)) := by
        have := congrArg (fun r : ℝ => (r : ℂ)) (x_hermDeriv_succ ha M x)
        push_cast at this
        rw [← this]; ring
      rw [hx]
      have hd : ∀ n ∈ Finset.range (M + 1), dilCoeff (trunc c (M + 1 + 1)) n * (hermFun a n x : ℂ) =
          dilCoeff (trunc c (M + 1)) n * (hermFun a n x : ℂ) + if n = M then
            ((√((2 * M + 2) * (2 * M + 1)) : ℝ) : ℂ) * c (M + 1) * (hermFun a M x : ℂ) else 0 := by
        intro n hn
        rw [Finset.mem_range] at hn
        simp only [dilCoeff, trunc]
        split_ifs <;> first | omega | (simp_all; try ring) | (subst_vars; push_cast; ring)
      rw [Finset.sum_congr rfl hd, Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range (M + 1)) M,
        if_pos (Finset.self_mem_range_succ M)]
      have hl : dilCoeff (trunc c (M + 1 + 1)) (M + 1) = (2 * (M : ℂ) + 2) * c (M + 1) := by
        simp only [dilCoeff, trunc, if_pos (show M + 1 < M + 1 + 1 by omega),
          if_neg (show ¬ (M + 1 + 1 < M + 1 + 1) by omega), mul_zero, add_zero]
        push_cast; ring
      rw [hl]
      ring

/-- Finite Hermite sums are represented by the function sums. -/
lemma coeFn_hermite_sum (ha : 0 < a) (d : ℕ → ℂ) (N : ℕ) :
    ((∑ k ∈ Finset.range N, d k • hermiteBasis ha k : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun x => ∑ k ∈ Finset.range N, d k * (hermFun a k x : ℂ) := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact Lp.coeFn_zero _ _ _
  | succ N ih =>
    simp only [Finset.sum_range_succ]
    filter_upwards [Lp.coeFn_add (∑ k ∈ Finset.range N, d k • hermiteBasis ha k)
        (d N • hermiteBasis ha N), Lp.coeFn_smul (d N) (hermiteBasis ha N : Lp ℂ 2 _), ih,
      hermiteBasis_apply ha N] with x h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, smul_eq_mul]

/-- `Lp` limits and pointwise limits agree a.e. -/
lemma ae_eq_of_tendsto_Lp {μ : Measure ℝ} {Φ : ℕ → Lp ℂ 2 μ} {Ψ : Lp ℂ 2 μ} {F : ℕ → ℝ → ℂ}
    {G : ℝ → ℂ} (hΦ : Tendsto Φ atTop (𝓝 Ψ)) (hF : ∀ N, (Φ N : ℝ → ℂ) =ᵐ[μ] F N)
    (hpt : ∀ᵐ x ∂μ, Tendsto (fun N => F N x) atTop (𝓝 (G x))) : (Ψ : ℝ → ℂ) =ᵐ[μ] G := by
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hΦ).exists_seq_tendsto_ae
  filter_upwards [hae, ae_all_iff.mpr hF, hpt] with x h1 h2 h3
  simp only [h2] at h1
  exact tendsto_nhds_unique h1 (h3.comp hns.tendsto_atTop)

lemma norm_dilCoeff_sq_le (c : ℕ → ℂ) (n : ℕ) :
    ‖dilCoeff c n‖ ^ 2 ≤ 8 * ((n : ℝ) ^ 2 * ‖c n‖ ^ 2) +
      8 * (((n + 1 : ℕ) : ℝ) ^ 2 * ‖c (n + 1)‖ ^ 2) := by
  unfold dilCoeff
  have h1 : ‖(2 * n : ℂ) * c n‖ = 2 * n * ‖c n‖ := by
    rw [norm_mul]; norm_cast
  have hs : ‖(((√((2 * n + 2) * (2 * n + 1)) : ℝ) : ℂ))‖ ≤ 2 * ((n : ℝ) + 1) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have h2 : ‖(((√((2 * n + 2) * (2 * n + 1)) : ℝ) : ℂ)) * c (n + 1)‖ ≤
      2 * ((n : ℝ) + 1) * ‖c (n + 1)‖ := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right hs (norm_nonneg _)
  have h3 := norm_add_le ((2 * n : ℂ) * c n) ((((√((2 * n + 2) * (2 * n + 1)) : ℝ) : ℂ)) * c (n + 1))
  rw [h1] at h3
  have h4 : ‖(2 * n : ℂ) * c n + (((√((2 * n + 2) * (2 * n + 1)) : ℝ) : ℂ)) * c (n + 1)‖ ≤
      2 * n * ‖c n‖ + 2 * ((n : ℝ) + 1) * ‖c (n + 1)‖ := h3.trans (by linarith)
  push_cast
  nlinarith [sq_nonneg (2 * n * ‖c n‖ - 2 * ((n : ℝ) + 1) * ‖c (n + 1)‖),
    mul_self_le_mul_self (norm_nonneg _) h4, norm_nonneg (c n), norm_nonneg (c (n + 1)),
    (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

lemma dilCoeff_sub (c d : ℕ → ℂ) (n : ℕ) : dilCoeff c n - dilCoeff d n = dilCoeff (c - d) n := by
  simp only [dilCoeff, Pi.sub_apply]; ring

end Dilation

section DilOp

variable {a : ℝ}

lemma summable_nsq (ha : 0 < a) (u : ouDomain ha) :
    Summable fun n : ℕ => (n : ℝ) ^ 2 *
      ‖((hermiteBasis ha).repr (u : Lp ℂ 2 (ouMeasure a)) : ℕ → ℂ) n‖ ^ 2 := by
  have h := (summable_domain_sq ha u).mul_left (1 / (4 * a ^ 2))
  refine h.congr fun n => ?_
  have ha' : a ≠ 0 := ha.ne'
  field_simp
  ring

lemma memℓp_dilCoeff (ha : 0 < a) (u : ouDomain ha) :
    Memℓp (dilCoeff ((hermiteBasis ha).repr (u : Lp ℂ 2 (ouMeasure a)) : ℕ → ℂ)) 2 := by
  apply memℓp_gen
  rw [ENNReal.toReal_ofNat]
  simp only [Real.rpow_two]
  have hs := summable_nsq ha u
  have hs1 := (summable_nat_add_iff 1).mpr hs
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => norm_dilCoeff_sq_le _ n)
    ((hs.mul_left 8).add (hs1.mul_left 8))

/-- **`x∂u` as an element of `𝓗`** (Hermite coefficients `2ncₙ + √((2n+2)(2n+1))cₙ₊₁`). -/
noncomputable def dilOp (ha : 0 < a) (u : ouDomain ha) : Lp ℂ 2 (ouMeasure a) :=
  (hermiteBasis ha).repr.symm ⟨_, memℓp_dilCoeff ha u⟩

lemma repr_dilOp (ha : 0 < a) (u : ouDomain ha) (n : ℕ) :
    ((hermiteBasis ha).repr (dilOp ha u) : ℕ → ℂ) n =
      dilCoeff ((hermiteBasis ha).repr (u : Lp ℂ 2 (ouMeasure a)) : ℕ → ℂ) n := by
  rw [dilOp, LinearIsometryEquiv.apply_symm_apply]

/-- **`x∂u` is the actual function `xŷ'`.** -/
theorem dilOp_ae (ha : 0 < a) (u : ouDomain ha) :
    (dilOp ha u : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (x : ℂ) * ouRepD ha u x := by
  set c := ((hermiteBasis ha).repr (u : Lp ℂ 2 (ouMeasure a)) : ℕ → ℂ) with hc
  set E : ℕ → Lp ℂ 2 (ouMeasure a) := fun N =>
    ∑ n ∈ Finset.range N, dilCoeff (trunc c N) n • hermiteBasis ha n with hE
  -- the coefficients of `E N`
  have hrE : ∀ N n, ((hermiteBasis ha).repr (E N) : ℕ → ℂ) n = dilCoeff (trunc c N) n := by
    intro N n
    rw [hE, repr_sum_hermite]
    split_ifs with h
    · rfl
    · rw [Finset.mem_range, not_lt] at h
      simp only [dilCoeff, trunc, if_neg (show ¬ n < N by omega),
        if_neg (show ¬ n + 1 < N by omega), mul_zero, add_zero]
  -- `E N → x∂u`
  set w : ℕ → ℝ := fun n => (n : ℝ) ^ 2 * ‖c n‖ ^ 2 with hw
  have hws : Summable w := summable_nsq ha u
  have hw0 : ∀ n, 0 ≤ w n := fun n => by positivity
  have hconv : Tendsto E atTop (𝓝 (dilOp ha u)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound : ∀ N, ‖E N - dilOp ha u‖ ^ 2 ≤ 16 * ∑' k, w (k + N) := by
      intro N
      rw [norm_sq_eq_tsum_repr]
      set wN : ℕ → ℝ := fun n => if N ≤ n then w n else 0 with hwN
      have hwN0 : ∀ n, 0 ≤ wN n := fun n => by simp only [hwN]; split_ifs <;> simp [hw0]
      have hwNs : Summable wN :=
        Summable.of_nonneg_of_le hwN0 (fun n => by simp only [hwN]; split_ifs <;> simp [hw0]) hws
      have hpt : ∀ n, ‖((hermiteBasis ha).repr (E N - dilOp ha u) : ℕ → ℂ) n‖ ^ 2 ≤
          8 * wN n + 8 * wN (n + 1) := by
        intro n
        rw [map_sub, lp.coeFn_sub, Pi.sub_apply, hrE, repr_dilOp, dilCoeff_sub]
        refine (norm_dilCoeff_sq_le _ n).trans ?_
        have e1 : (n : ℝ) ^ 2 * ‖(trunc c N - c) n‖ ^ 2 = wN n := by
          simp only [hwN, hw, trunc, Pi.sub_apply]
          split_ifs with h1 h2 h2 <;> first | omega | simp
        have e2 : (((n + 1 : ℕ) : ℝ)) ^ 2 * ‖(trunc c N - c) (n + 1)‖ ^ 2 = wN (n + 1) := by
          simp only [hwN, hw, trunc, Pi.sub_apply]
          split_ifs with h1 h2 h2 <;> first | omega | simp
        rw [e1, e2]
      have hsum := (hwNs.mul_left 8).add (((summable_nat_add_iff 1).mpr hwNs).mul_left 8)
      have hs2 : Summable fun n => ‖((hermiteBasis ha).repr (E N - dilOp ha u) : ℕ → ℂ) n‖ ^ 2 :=
        summable_repr_sq ha _
      refine (hs2.tsum_le_tsum hpt hsum).trans ?_
      have hT : ∑' n, wN n = ∑' k, w (k + N) := by
        rw [← hwNs.sum_add_tsum_nat_add N]
        have h0 : ∑ i ∈ Finset.range N, wN i = 0 := Finset.sum_eq_zero fun i hi => by
          rw [Finset.mem_range] at hi; simp only [hwN, if_neg (show ¬ N ≤ i by omega)]
        rw [h0, zero_add]
        exact tsum_congr fun k => by simp only [hwN, if_pos (show N ≤ k + N by omega)]
      have hshift : ∑' n, wN (n + 1) ≤ ∑' n, wN n := by
        rw [hwNs.tsum_eq_zero_add]; linarith [hwN0 0]
      rw [Summable.tsum_add (hwNs.mul_left 8) (((summable_nat_add_iff 1).mpr hwNs).mul_left 8),
        tsum_mul_left, tsum_mul_left, ← hT]
      linarith
    have hT0 : Tendsto (fun N => 16 * ∑' k, w (k + N)) atTop (𝓝 0) := by
      have := (tendsto_sum_nat_add w).const_mul 16; rwa [mul_zero] at this
    have hsq : Tendsto (fun N => √(16 * ∑' k, w (k + N))) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp hT0; rwa [Real.sqrt_zero] at this
    refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_) hsq
    rw [← Real.sqrt_sq (norm_nonneg (E N - dilOp ha u))]
    exact Real.sqrt_le_sqrt (hbound N)
  refine ae_eq_of_tendsto_Lp hconv (F := fun N x => (x : ℂ) * dSum a c (Finset.range N) x)
    (fun N => ?_) ?_
  · filter_upwards [coeFn_hermite_sum ha (dilCoeff (trunc c N)) N] with x hx
    rw [hx]; exact (x_dSum ha c N x).symm
  · exact ae_ouMeasure_of_pos fun x hx => (tendsto_partial_sumD ha u hx.le).const_mul _

/-- **`T_m = νA₁ - (1-ν)a·x∂ + M_V`** (Hermite coordinates). -/
theorem commonOp_eq_dil (ha : 0 < a) {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) {V : ℝ → ℝ}
    (hV : Measurable V) {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ x, |V x| ≤ K) (u : ouDomain ha) :
    commonOp ha hν1 hν2 V hV hK0 hK u = (ν : ℂ) • ouGen ha u -
      (((1 - ν) * a : ℝ) : ℂ) • dilOp ha u + mulOp V hV hK0 hK (u : Lp ℂ 2 (ouMeasure a)) := by
  apply (hermiteBasis ha).repr.injective
  refine lp.ext (funext fun n => ?_)
  rw [repr_commonOp, map_add, map_sub, map_smul, map_smul, lp.coeFn_add, lp.coeFn_sub,
    lp.coeFn_smul, lp.coeFn_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply,
    repr_ouGen, repr_dilOp, smul_eq_mul, smul_eq_mul]
  simp only [dilCoeff]
  push_cast
  ring

/-- **The common fuel operator acts classically**: if `T_mu = f` a.e. with `f` continuous on
`[0, ∞)` and `V` continuous, then `νŷ'' - axŷ' + Vŷ = f` on `(0, ∞)`. -/
theorem commonOp_classical_ae (ha : 0 < a) {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) {V : ℝ → ℝ}
    (hV : Measurable V) {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ x, |V x| ≤ K) (hVc : Continuous V)
    (u : ouDomain ha) {f : ℝ → ℂ} (hf : ContinuousOn f (Ici 0))
    (hae : (commonOp ha hν1 hν2 V hV hK0 hK u : ℝ → ℂ) =ᵐ[ouMeasure a] f) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (ouRepD ha u) ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * ouRepD ha u x + f x -
      (V x : ℂ) * ouRep ha (u : Lp ℂ 2 (ouMeasure a)) x)) x := by
  have hν : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hform := mem_formDomain_of_ouDomain ha u
  have hgen : ouGen ha u = (ν : ℂ)⁻¹ • (commonOp ha hν1 hν2 V hV hK0 hK u +
      (((1 - ν) * a : ℝ) : ℂ) • dilOp ha u - mulOp V hV hK0 hK (u : Lp ℂ 2 (ouMeasure a))) := by
    rw [commonOp_eq_dil]
    rw [show (ν : ℂ) • ouGen ha u - (((1 - ν) * a : ℝ) : ℂ) • dilOp ha u +
        mulOp V hV hK0 hK (u : Lp ℂ 2 (ouMeasure a)) + (((1 - ν) * a : ℝ) : ℂ) • dilOp ha u -
        mulOp V hV hK0 hK (u : Lp ℂ 2 (ouMeasure a)) = (ν : ℂ) • ouGen ha u by abel,
      smul_smul, inv_mul_cancel₀ hν, one_smul]
  set g : ℝ → ℂ := fun t => (ν : ℂ)⁻¹ * (f t + (((1 - ν) * a : ℝ) : ℂ) * ((t : ℂ) * ouRepD ha u t) -
    (V t : ℂ) * ouRep ha (u : Lp ℂ 2 (ouMeasure a)) t) with hg
  have hae' : (ouGen ha u : ℝ → ℂ) =ᵐ[ouMeasure a] g := by
    rw [hgen]
    filter_upwards [Lp.coeFn_smul ((ν : ℂ)⁻¹) (commonOp ha hν1 hν2 V hV hK0 hK u +
        (((1 - ν) * a : ℝ) : ℂ) • dilOp ha u - mulOp V hV hK0 hK (u : Lp ℂ 2 (ouMeasure a))),
      Lp.coeFn_sub (commonOp ha hν1 hν2 V hV hK0 hK u + (((1 - ν) * a : ℝ) : ℂ) • dilOp ha u)
        (mulOp V hV hK0 hK (u : Lp ℂ 2 (ouMeasure a))),
      Lp.coeFn_add (commonOp ha hν1 hν2 V hV hK0 hK u) ((((1 - ν) * a : ℝ) : ℂ) • dilOp ha u),
      Lp.coeFn_smul ((((1 - ν) * a : ℝ) : ℂ)) (dilOp ha u), hae, dilOp_ae ha u,
      mulOp_ae V hV hK0 hK (u : Lp ℂ 2 (ouMeasure a)), (ouRep_spec ha hform).2.1]
      with t h1 h2 h3 h4 h5 h6 h7 h8
    rw [h1, Pi.smul_apply, h2, Pi.sub_apply, h3, Pi.add_apply, h4, Pi.smul_apply, h5, h6, h7, h8,
      smul_eq_mul, smul_eq_mul]
  have hgc : ContinuousOn g (Ici 0) := by
    have c1 := (ouRep_spec ha hform).1
    have c2 := (ouRep_domain ha u).1
    refine continuousOn_const.mul ((hf.add (continuousOn_const.mul
      ((Complex.continuous_ofReal.continuousOn).mul c2))).sub
      ((Complex.continuous_ofReal.comp hVc).continuousOn.mul c1))
  refine (ouGen_classical ha u hgc hae' hx).congr_deriv ?_
  simp only [hg]
  push_cast
  field_simp
  ring

/-- **The fuel component of an eigenvector of `𝓛` is classical**: if `𝓛(u, v) = λ(u, v)` with
`V, β` continuous, then `νû'' - axû' + Vû = λû - βv̂` on `(0, ∞)`. -/
theorem coupled_fuel_classical (ha : 0 < a) {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (Vm β γ ρ : Mult) (hVc : Continuous Vm.f) (hβc : Continuous β.f)
    (w : (ouDomain ha).prod (ouDomain ha)) {lam : ℂ}
    (hw : coupledOp ha hν1 hν2 Vm β γ ρ w =
      lam • (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (ouRepD ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1)
      ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * ouRepD ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x +
        (lam * ouRep ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x -
          (β.f x : ℂ) * ouRep ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x) -
        (Vm.f x : ℂ) * ouRep ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x)) x := by
  set W := (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) with hW
  set u : ouDomain ha := ⟨W.1, (Submodule.mem_prod.mp w.2).1⟩ with hu
  have h1 := congrArg Prod.fst hw
  simp only [coupledOp, blockOp, Prod.fst_add, couplingOp_apply, Prod.smul_fst] at h1
  have hT : commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound u = lam • W.1 - β.op W.2 := by
    rw [← h1]; abel
  have hf1 := mem_formDomain_of_ouDomain ha u
  have hf2 := mem_formDomain_of_ouDomain ha ⟨W.2, (Submodule.mem_prod.mp w.2).2⟩
  have hae : (commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound u : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun t => lam * ouRep ha W.1 t - (β.f t : ℂ) * ouRep ha W.2 t := by
    rw [hT]
    filter_upwards [Lp.coeFn_sub (lam • W.1) (β.op W.2), Lp.coeFn_smul lam W.1, β.op_ae W.2,
      (ouRep_spec ha hf1).2.1, (ouRep_spec ha hf2).2.1] with t h1 h2 h3 h4 h5
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, smul_eq_mul, h4, h5]
  have hfc : ContinuousOn (fun t => lam * ouRep ha W.1 t - (β.f t : ℂ) * ouRep ha W.2 t) (Ici 0) :=
    (continuousOn_const.mul (ouRep_spec ha hf1).1).sub
      ((Complex.continuous_ofReal.comp hβc).continuousOn.mul (ouRep_spec ha hf2).1)
  exact commonOp_classical_ae ha hν1 hν2 Vm.meas Vm.K0 Vm.bound hVc u hfc hae hx

end DilOp

end ThermoBlowup
