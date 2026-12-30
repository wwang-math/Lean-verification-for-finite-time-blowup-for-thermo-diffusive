/-
# Theorem `fuelv4:theorem`: compact resolvents and the Sturm comparison

* `(1 - 𝒜₁)⁻¹` (diagonal in the Hermite basis with entries `(1 + 2an)⁻¹ → 0`) is a compact
  operator: it is the norm limit of its finite-rank truncations. Consequently every bounded
  operator `R` mapping into the Hermite domain with `𝒜₁R` bounded is compact
  (`R = (1 - 𝒜₁)⁻¹(R - 𝒜₁R)`). Hence the resolvents of the natural realization `T_ν` on `X_ν`
  and of the common-weight realization `T_m` on `X` are compact (Theorem `fuelv4:theorem`: "have
  compact resolvent"), including the regular part `R_m(z)` and the residue `P_f`.
* The Sturm comparison `λ_n ≤ -2an + μ` (Theorem `fuelv4:theorem`): among any `n + 1` mutually
  orthogonal eigenvectors of `T_ν = ν𝒜 + V` (`V ≤ μ`), one has eigenvalue `≤ -(2νbn - μ)` (min–max:
  a nonzero combination with vanishing first `n` Hermite coefficients); for strictly decreasing
  eigenvalues `λ₀ > λ₁ > ⋯ > λₙ`, `λₙ ≤ -(2νbn - μ)`, i.e. `λₙ ≤ -2an + μ` for `b = a/ν`.
-/
import ThermoBlowup.FuelResidue

open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate

namespace ThermoBlowup

local notation "ℓ²" => lp (fun _ : ℕ => ℂ) 2

/-! ### Compactness of `(1 - 𝒜₁)⁻¹` -/

section Compact

variable {a : ℝ}

lemma one_re_ge (ha : 0 < a) : -(a / 8) ≤ (1 : ℂ).re := by
  rw [Complex.one_re]; linarith

/-- `Γ = (1 - 𝒜₁)⁻¹`, diagonal with entries `(1 + 2an)⁻¹`. -/
noncomputable def gamOne (ha : 0 < a) : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a) :=
  freeResolvent ha (one_re_ge ha) one_ne_zero

/-- The finite-rank truncations `Γ_Ng = ∑_{k<N}(1 + 2ak)⁻¹⟨h_k, g⟩h_k`. -/
noncomputable def gamTrunc (ha : 0 < a) (N : ℕ) :
    Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a) :=
  ∑ k ∈ Finset.range N, (innerSL ℂ (hermiteBasis ha k : Lp ℂ 2 (ouMeasure a))).smulRight
    (resCoeff a 1 k • (hermiteBasis ha k : Lp ℂ 2 (ouMeasure a)))

/-- Rank-one operators are compact. -/
lemma isCompactOperator_smulRight (φ : Lp ℂ 2 (ouMeasure a) →L[ℂ] ℂ)
    (v : Lp ℂ 2 (ouMeasure a)) : IsCompactOperator (φ.smulRight v) := by
  have h := (isCompactOperator_of_locallyCompactSpace_rng
    ((ContinuousLinearMap.id ℂ ℂ).smulRight v)).comp_clm φ
  convert h using 1
  funext g
  simp

lemma isCompactOperator_gamTrunc (ha : 0 < a) (N : ℕ) : IsCompactOperator (gamTrunc ha N) := by
  unfold gamTrunc
  refine Finset.sum_induction _
    (fun T : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a) => IsCompactOperator T)
    (fun A B hA hB => ?_) ?_ (fun k _ => isCompactOperator_smulRight _ _)
  · rw [ContinuousLinearMap.coe_add']; exact hA.add hB
  · rw [ContinuousLinearMap.coe_zero']; exact isCompactOperator_zero

lemma repr_gamTrunc (ha : 0 < a) (N : ℕ) (g : Lp ℂ 2 (ouMeasure a)) (n : ℕ) :
    ((hermiteBasis ha).repr (gamTrunc ha N g) : ℕ → ℂ) n =
      if n < N then resCoeff a 1 n * ((hermiteBasis ha).repr g : ℕ → ℂ) n else 0 := by
  have ho := orthonormal_iff_ite.mp (hermiteBasis ha).orthonormal
  rw [HilbertBasis.repr_apply_apply, gamTrunc, ContinuousLinearMap.sum_apply, inner_sum]
  simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_smul_right, ho n,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs
  · rw [HilbertBasis.repr_apply_apply]; ring
  · rfl

lemma norm_resCoeff_one (ha : 0 < a) (n : ℕ) : ‖resCoeff a 1 n‖ = (1 + 2 * a * n)⁻¹ := by
  rw [norm_resCoeff]
  congr 1
  have e : (1 : ℂ) + 2 * (a : ℂ) * (n : ℂ) = ((1 + 2 * a * n : ℝ) : ℂ) := by push_cast; ring
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]

lemma norm_gamOne_sub_trunc (ha : 0 < a) (N : ℕ) :
    ‖gamOne ha - gamTrunc ha N‖ ≤ (1 + 2 * a * N)⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
  have hsq : ‖(gamOne ha - gamTrunc ha N) g‖ ^ 2 ≤ ((1 + 2 * a * N)⁻¹ * ‖g‖) ^ 2 := by
    rw [norm_sq_eq_tsum_repr ha, mul_pow, norm_sq_eq_tsum_repr ha g, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun n => ?_) (summable_repr_sq ha _)
      ((summable_repr_sq ha g).mul_left _)
    rw [ContinuousLinearMap.sub_apply, map_sub, lp.coeFn_sub, Pi.sub_apply, gamOne,
      repr_freeResolvent, repr_gamTrunc]
    split_ifs with hn
    · rw [sub_self, norm_zero]
      have : 0 ≤ ‖((hermiteBasis ha).repr g : ℕ → ℂ) n‖ ^ 2 := by positivity
      have : 0 ≤ ((1 + 2 * a * N)⁻¹) ^ 2 := by positivity
      norm_num; positivity
    · push_neg at hn
      rw [sub_zero, norm_mul, mul_pow, norm_resCoeff_one ha]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hnN : (N : ℝ) ≤ n := by exact_mod_cast hn
      have h1 : (1 + 2 * a * n)⁻¹ ≤ (1 + 2 * a * N)⁻¹ :=
        inv_anti₀ (by positivity) (by nlinarith)
      exact pow_le_pow_left₀ (by positivity) h1 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

/-- **`(1 - 𝒜₁)⁻¹` is compact**. -/
theorem isCompactOperator_gamOne (ha : 0 < a) : IsCompactOperator (gamOne ha) := by
  refine isCompactOperator_of_tendsto (l := atTop) (F := gamTrunc ha) ?_
    (Eventually.of_forall (isCompactOperator_gamTrunc ha))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun N : ℕ => (1 + 2 * a * (N : ℝ))⁻¹) (fun N => norm_nonneg _)
    (fun N => ?_) ?_
  · rw [norm_sub_rev]; exact norm_gamOne_sub_trunc ha N
  · have h : Tendsto (fun N : ℕ => 1 + 2 * a * (N : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left _ _
        ((tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity : (0 : ℝ) < 2 * a))
    exact tendsto_inv_atTop_zero.comp h

/-- **An operator into the Hermite domain with `𝒜₁R` bounded is compact**:
`R = (1 - 𝒜₁)⁻¹(R - 𝒜₁R)`. -/
theorem isCompactOperator_of_domain (ha : 0 < a)
    (R B : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) (hR : ∀ g, R g ∈ ouDomain ha)
    (hB : ∀ g, ouGen ha ⟨R g, hR g⟩ = B g) : IsCompactOperator R := by
  have e : ⇑R = ⇑(gamOne ha) ∘ ⇑(R - B) := by
    funext g
    simp only [Function.comp_apply, ContinuousLinearMap.sub_apply]
    rw [← hB g]
    apply (hermiteBasis ha).repr.injective; apply lp.ext; funext n
    rw [gamOne, repr_freeResolvent, map_sub, lp.coeFn_sub, Pi.sub_apply, repr_ouGen]
    have h := resCoeff_mul ha (one_re_ge ha) one_ne_zero n
    linear_combination (-(((hermiteBasis ha).repr (R g) : ℕ → ℂ) n)) * h
  rw [e]
  exact (isCompactOperator_gamOne ha).comp_clm (R - B)

end Compact

/-! ### Compact resolvents -/

/-- Solving `Y - (cX + Z) = G` for `X`. -/
lemma solve_smul {E : Type*} [AddCommGroup E] [Module ℂ E] {c : ℂ} (hc : c ≠ 0) {X Y Z G : E}
    (h : Y - (c • X + Z) = G) : X = c⁻¹ • (Y - Z - G) := by
  rw [← h, show Y - Z - (Y - (c • X + Z)) = c • X by abel, smul_smul, inv_mul_cancel₀ hc,
    one_smul]

/-- Solving `Y - (AX + Z) = G` for `X` when `A` has a left inverse `B`. -/
lemma solve_op {E : Type*} [AddCommGroup E] {A B : E → E} (hBA : ∀ x, B (A x) = x) {X Y Z G : E}
    (h : Y - (A X + Z) = G) : X = B (Y - Z - G) := by
  rw [← h, show Y - Z - (Y - (A X + Z)) = A X by abel, hBA]


section CompactResolvent

variable {b : ℝ} {hb : 0 < b} {ν : ℝ} {V : ℝ → ℝ} {hV : Measurable V} {K : ℝ} {hK0 : 0 ≤ K}
  {hK : ∀ x, |V x| ≤ K} {μ : ℝ} {F : ouDomain hb}

/-- **The natural realization `T_ν` has compact resolvent** (Theorem `fuelv4:theorem`). -/
theorem FuelHyp.isCompactOperator_resolvent (H : FuelHyp hb ν V hV hK0 hK μ F) (z : ℂ)
    (hz : z ≠ 0) (hκ : 0 < z.re + 2 * ν * b - μ) :
    IsCompactOperator (H.resolvent z hz hκ) := by
  refine isCompactOperator_of_domain hb (H.resolvent z hz hκ)
    ((ν : ℂ)⁻¹ • (z • H.resolvent z hz hκ - ContinuousLinearMap.id ℂ _ -
      (mulOp V hV hK0 hK).comp (H.resolvent z hz hκ))) (H.resolvent_mem z hz hκ) (fun g => ?_)
  have h1 := H.shift_resolvent z hz hκ g
  rw [fuelShift_apply, fuelOp] at h1
  have hν : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr H.hν.ne'
  rw [solve_smul hν h1]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
  congr 1
  abel

end CompactResolvent

section CompactCommon

variable {a : ℝ} {ha : 0 < a} {ν : ℝ} {hν1 : 1 / 2 ≤ ν} {hν2 : ν ≤ 1} {V : ℝ → ℝ}
  {hV : Measurable V} {K : ℝ} {hK0 : 0 ≤ K} {hK : ∀ x, |V x| ≤ K} {μ : ℝ} {F : ouDomain ha}
  {hvec : Lp ℂ 2 (ouMeasure a)}

/-- The residue `P_f` is compact (rank one). -/
theorem isCompactOperator_commonProj (hvec F : Lp ℂ 2 (ouMeasure a)) :
    IsCompactOperator (commonProj hvec F) := by
  unfold commonProj
  exact isCompactOperator_smulRight _ _

/-- **The regular part `R_m(z)` of the common-weight resolvent is compact**. -/
theorem CommonHyp.isCompactOperator_regRes (H : CommonHyp ha hν1 hν2 V hV hK0 hK μ F hvec)
    (z : ℂ) (hz : -(a / 16) ≤ z.re) : IsCompactOperator (H.regRes z hz) := by
  set Λ : ℓ² →L[ℂ] ℓ² := ((lamUnit hν1 hν2 : (ℓ² →L[ℂ] ℓ²)ˣ) : ℓ² →L[ℂ] ℓ²) with hΛ
  set Λi : ℓ² →L[ℂ] ℓ² := (((lamUnit hν1 hν2)⁻¹ : (ℓ² →L[ℂ] ℓ²)ˣ) : ℓ² →L[ℂ] ℓ²) with hΛi
  refine isCompactOperator_of_domain ha (H.regRes z hz)
    ((hermOp ha Λi).comp (z • H.regRes z hz -
      (ContinuousLinearMap.id ℂ _ - commonProj hvec (F : Lp ℂ 2 (ouMeasure a))) -
        (mulOp V hV hK0 hK).comp (H.regRes z hz)))
    (fun g => (H.regRes_spec z hz g).fst) (fun g => ?_)
  obtain ⟨hmem, -, h1, -⟩ := H.regRes_spec z hz g
  rw [commonOp] at h1
  have hBA : ∀ x, hermOp ha Λi (hermOp ha Λ x) = x := by
    intro x
    rw [hermOp_hermOp, hΛi, hΛ, Units.inv_mul, hermOp_one]
  rw [solve_op (A := hermOp ha Λ) (B := hermOp ha Λi) hBA h1]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply]
  show hermOp ha Λi _ = hermOp ha Λi _
  congr 1
  abel

/-- **The common-weight realization `T_m` has compact resolvent**: `(z - T_m)⁻¹ = P_f/z + R_m(z)`
(the pole decomposition of Theorem `fuelcommonv4:resolvent`) is compact. -/
theorem CommonHyp.isCompactOperator_resolvent (H : CommonHyp ha hν1 hν2 V hV hK0 hK μ F hvec)
    (z : ℂ) (hz : -(a / 16) ≤ z.re) :
    IsCompactOperator (z⁻¹ • commonProj hvec (F : Lp ℂ 2 (ouMeasure a)) + H.regRes z hz) := by
  rw [ContinuousLinearMap.coe_add', ContinuousLinearMap.coe_smul']
  exact ((isCompactOperator_commonProj hvec _).smul z⁻¹).add (H.isCompactOperator_regRes z hz)

end CompactCommon

/-! ### The Sturm comparison `λₙ ≤ -2an + μ` -/

section Sturm

variable {b : ℝ} {hb : 0 < b} {ν : ℝ} {V : ℝ → ℝ} {hV : Measurable V} {K : ℝ} {hK0 : 0 ≤ K}
  {hK : ∀ x, |V x| ≤ K}

/-- The realization `T_ν` as a linear map on the Hermite domain. -/
noncomputable def fuelOpL (hb : 0 < b) (ν : ℝ) (V : ℝ → ℝ) (hV : Measurable V) {K : ℝ}
    (hK0 : 0 ≤ K) (hK : ∀ x, |V x| ≤ K) : ouDomain hb →ₗ[ℂ] Lp ℂ 2 (ouMeasure b) where
  toFun := fuelOp hb ν V hV hK0 hK
  map_add' := fuelOp_add hb ν V hV hK0 hK
  map_smul' := fuelOp_smul hb ν V hV hK0 hK

/-- The form of `-𝒜` on the span of `hₙ, hₙ₊₁, …` is at least `2bn`. -/
lemma tail_form (u : ouDomain hb) (n : ℕ)
    (hu : ∀ k < n, ((hermiteBasis hb).repr (u : Lp ℂ 2 (ouMeasure b)) : ℕ → ℂ) k = 0) :
    2 * b * n * ‖(u : Lp ℂ 2 (ouMeasure b))‖ ^ 2 ≤
      ∑' k : ℕ, 2 * b * k * ‖((hermiteBasis hb).repr (u : Lp ℂ 2 (ouMeasure b)) : ℕ → ℂ) k‖ ^ 2 := by
  rw [norm_sq_eq_tsum_repr hb, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun k => ?_) ((summable_repr_sq hb _).mul_left _)
    (summable_form hb u)
  by_cases hk : k < n
  · rw [hu k hk]; simp
  · push_neg at hk
    have : (n : ℝ) ≤ k := by exact_mod_cast hk
    have h0 : 0 ≤ 2 * b * ‖((hermiteBasis hb).repr (u : Lp ℂ 2 (ouMeasure b)) : ℕ → ℂ) k‖ ^ 2 := by
      have := hb.le; positivity
    calc 2 * b * n * ‖((hermiteBasis hb).repr (u : Lp ℂ 2 (ouMeasure b)) : ℕ → ℂ) k‖ ^ 2 =
          (2 * b * ‖((hermiteBasis hb).repr (u : Lp ℂ 2 (ouMeasure b)) : ℕ → ℂ) k‖ ^ 2) * n := by
          ring
      _ ≤ (2 * b * ‖((hermiteBasis hb).repr (u : Lp ℂ 2 (ouMeasure b)) : ℕ → ℂ) k‖ ^ 2) * k :=
          mul_le_mul_of_nonneg_left this h0
      _ = _ := by ring

/-- **The form bound on the tail**: `-Re⟨u, T_νu⟩ ≥ (2νbn - μ)‖u‖²` if the first `n` Hermite
coefficients of `u` vanish. -/
lemma fuelOp_form_tail {μ : ℝ} (hν : 0 ≤ ν) (hVμ : ∀ x, V x ≤ μ) (u : ouDomain hb) (n : ℕ)
    (hu : ∀ k < n, ((hermiteBasis hb).repr (u : Lp ℂ 2 (ouMeasure b)) : ℕ → ℂ) k = 0) :
    (2 * ν * b * n - μ) * ‖(u : Lp ℂ 2 (ouMeasure b))‖ ^ 2 ≤
      -(inner ℂ (u : Lp ℂ 2 (ouMeasure b)) (fuelOp hb ν V hV hK0 hK u)).re := by
  have h1 := re_inner_ouGen hb u
  have h2 := tail_form u n hu
  have h3 := re_inner_mulOp_le V hV hK0 hK hVμ (u : Lp ℂ 2 (ouMeasure b))
  simp only [fuelOp, inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul]
  nlinarith [mul_le_mul_of_nonneg_left h2 hν]

/-- **The Sturm comparison** (Theorem `fuelv4:theorem`, the min–max step): among any `n + 1`
mutually orthogonal eigenvectors of `T_ν = ν𝒜 + V` with `V ≤ μ`, one has eigenvalue
`≤ -(2νbn - μ)`. -/
theorem fuelOp_sturm {μ : ℝ} (hν : 0 ≤ ν) (hVμ : ∀ x, V x ≤ μ) (n : ℕ)
    (u : Fin (n + 1) → ouDomain hb) (hu0 : ∀ j, (u j : Lp ℂ 2 (ouMeasure b)) ≠ 0)
    (horth : ∀ i j, i ≠ j →
      inner ℂ (u i : Lp ℂ 2 (ouMeasure b)) (u j : Lp ℂ 2 (ouMeasure b)) = 0)
    (l : Fin (n + 1) → ℝ)
    (hl : ∀ j, fuelOp hb ν V hV hK0 hK (u j) = (l j : ℂ) • (u j : Lp ℂ 2 (ouMeasure b))) :
    ∃ j, l j ≤ -(2 * ν * b * n - μ) := by
  classical
  -- a nonzero combination with vanishing first `n` Hermite coefficients
  let L : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun c k => ∑ j, c j * ((hermiteBasis hb).repr (u j : Lp ℂ 2 (ouMeasure b)) :
        ℕ → ℂ) k
      map_add' := fun c d => by
        funext k; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        funext k
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  have hker : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨c, hcK, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  rw [LinearMap.mem_ker] at hcK
  set w : ouDomain hb := ∑ j, c j • u j with hw
  have hwe : (w : Lp ℂ 2 (ouMeasure b)) = ∑ j, c j • (u j : Lp ℂ 2 (ouMeasure b)) := by
    rw [hw, Submodule.coe_sum]; simp only [Submodule.coe_smul]
  have hwc : ∀ k < n, ((hermiteBasis hb).repr (w : Lp ℂ 2 (ouMeasure b)) : ℕ → ℂ) k = 0 := by
    intro k hk
    have := congrFun hcK ⟨k, hk⟩
    simp only [Pi.zero_apply] at this
    rw [HilbertBasis.repr_apply_apply, hwe, inner_sum]
    simp only [inner_smul_right, ← HilbertBasis.repr_apply_apply]
    exact this
  -- the inner products of combinations
  have hinner : ∀ d : Fin (n + 1) → ℂ,
      inner ℂ (∑ i, c i • (u i : Lp ℂ 2 (ouMeasure b))) (∑ j, d j • (u j : Lp ℂ 2 (ouMeasure b))) =
        ∑ j, conj (c j) * d j * ((‖(u j : Lp ℂ 2 (ouMeasure b))‖ ^ 2 : ℝ) : ℂ) := by
    intro d
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [inner_smul_left, inner_smul_right, inner_self_complex]; ring
    · intro j _ hji
      rw [inner_smul_left, inner_smul_right, horth i j (Ne.symm hji)]; ring
    · intro h; exact absurd (Finset.mem_univ i) h
  -- `T_νw = ∑ cⱼlⱼuⱼ`
  have hTw : fuelOp hb ν V hV hK0 hK w =
      ∑ j, (c j * l j) • (u j : Lp ℂ 2 (ouMeasure b)) := by
    have := map_sum (fuelOpL hb ν V hV hK0 hK) (fun j => c j • u j) Finset.univ
    rw [← hw] at this
    change fuelOp hb ν V hV hK0 hK w = _ at this
    rw [this]
    refine Finset.sum_congr rfl fun j _ => ?_
    change fuelOp hb ν V hV hK0 hK (c j • u j) = _
    rw [fuelOp_smul, hl j, smul_smul]
  -- the norm and the form in the coefficients
  have hnorm : ‖(w : Lp ℂ 2 (ouMeasure b))‖ ^ 2 =
      ∑ j, ‖c j‖ ^ 2 * ‖(u j : Lp ℂ 2 (ouMeasure b))‖ ^ 2 := by
    have h := hinner c
    rw [← hwe, inner_self_complex] at h
    have h' := congrArg Complex.re h
    rw [Complex.ofReal_re, Complex.re_sum] at h'
    rw [h']
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hform : (inner ℂ (w : Lp ℂ 2 (ouMeasure b)) (fuelOp hb ν V hV hK0 hK w)).re =
      ∑ j, ‖c j‖ ^ 2 * l j * ‖(u j : Lp ℂ 2 (ouMeasure b))‖ ^ 2 := by
    rw [hTw, hwe, hinner, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show conj (c j) * (c j * (l j : ℂ)) * ((‖(u j : Lp ℂ 2 (ouMeasure b))‖ ^ 2 : ℝ) : ℂ) =
        (conj (c j) * c j) * ((l j * ‖(u j : Lp ℂ 2 (ouMeasure b))‖ ^ 2 : ℝ) : ℂ) by
          push_cast; ring,
      Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  have hbound := fuelOp_form_tail (μ := μ) (hV := hV) (hK0 := hK0) (hK := hK) hν hVμ w n hwc
  rw [hform, hnorm] at hbound
  -- conclude by contradiction
  by_contra hcon
  push_neg at hcon
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hc0
  have hlt : ∑ j, ‖c j‖ ^ 2 * ‖(u j : Lp ℂ 2 (ouMeasure b))‖ ^ 2 * (-l j) <
      ∑ j, ‖c j‖ ^ 2 * ‖(u j : Lp ℂ 2 (ouMeasure b))‖ ^ 2 * (2 * ν * b * n - μ) := by
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨j₀, Finset.mem_univ _, ?_⟩
    · have := hcon j
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    · have hc : 0 < ‖c j₀‖ := norm_pos_iff.mpr hj₀
      have hu : 0 < ‖(u j₀ : Lp ℂ 2 (ouMeasure b))‖ := norm_pos_iff.mpr (hu0 j₀)
      have := hcon j₀
      exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
  have e1 : ∑ j, ‖c j‖ ^ 2 * ‖(u j : Lp ℂ 2 (ouMeasure b))‖ ^ 2 * (-l j) =
      -∑ j, ‖c j‖ ^ 2 * l j * ‖(u j : Lp ℂ 2 (ouMeasure b))‖ ^ 2 := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => ?_; ring
  have e2 : ∑ j, ‖c j‖ ^ 2 * ‖(u j : Lp ℂ 2 (ouMeasure b))‖ ^ 2 * (2 * ν * b * n - μ) =
      (2 * ν * b * n - μ) * ∑ j, ‖c j‖ ^ 2 * ‖(u j : Lp ℂ 2 (ouMeasure b))‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
  rw [e1, e2] at hlt
  linarith

/-- **`λₙ ≤ -(2νbn - μ)`** for strictly decreasing eigenvalues `λ₀ > λ₁ > ⋯ > λₙ` of `T_ν`
(eigenvectors of distinct eigenvalues of the symmetric `T_ν` are orthogonal); with `b = a/ν`,
`λₙ ≤ -2an + μ` (Theorem `fuelv4:theorem`). -/
theorem fuelOp_sturm_ordered {μ : ℝ} (hν : 0 ≤ ν) (hVμ : ∀ x, V x ≤ μ) (n : ℕ)
    (u : Fin (n + 1) → ouDomain hb) (hu0 : ∀ j, (u j : Lp ℂ 2 (ouMeasure b)) ≠ 0)
    (l : Fin (n + 1) → ℝ) (hanti : StrictAnti l)
    (hl : ∀ j, fuelOp hb ν V hV hK0 hK (u j) = (l j : ℂ) • (u j : Lp ℂ 2 (ouMeasure b))) :
    l (Fin.last n) ≤ -(2 * ν * b * n - μ) := by
  have horth : ∀ i j, i ≠ j →
      inner ℂ (u i : Lp ℂ 2 (ouMeasure b)) (u j : Lp ℂ 2 (ouMeasure b)) = 0 := by
    intro i j hij
    have hs := inner_fuelOp hb ν V hV hK0 hK (u i) (u j)
    rw [hl i, hl j, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at hs
    have hne : (l j : ℂ) - l i ≠ 0 := by
      rw [sub_ne_zero]; exact_mod_cast (hanti.injective.ne hij).symm
    have : ((l j : ℂ) - l i) *
        inner ℂ (u i : Lp ℂ 2 (ouMeasure b)) (u j : Lp ℂ 2 (ouMeasure b)) = 0 := by
      rw [sub_mul, hs, sub_self]
    exact (mul_eq_zero.mp this).resolve_left hne
  obtain ⟨j, hj⟩ := fuelOp_sturm hν hVμ n u hu0 horth l hl
  exact le_trans (hanti.antitone (Fin.le_last j)) hj

end Sturm

end ThermoBlowup
