/-
Copyright (c) 2026. All rights reserved.

# Corollary `greenV4:tails`: the Hilbert–Schmidt tails of the rescaled Birman–Schwinger operator

* `hs_sum_columns`: for an operator whose adjoint has pointwise columns
  `e^{-ay²/4}(A*g)(y) = ⟨J_y, g⟩` the Hilbert–Schmidt sum is `∫_0^∞‖J_y‖²dy`.
* `tail_hs`: `S = M_s𝒦M_s`, `‖S - 1_χS1_χ‖²_HS ≤ 2B²∫_0^∞s²∫_{(0, ∞) \ χ}s²` when the
  conjugated kernel of `𝒦` is bounded by `B`.
* `tail_hs_eta`, `eta_kernel`: the same statement and the kernel identity
  `Š(η, η') = s(x)K̂(x, y)s(y)/P` in the inner variable, for `Š = USU⁻¹` with the exact unitary
  `U : L²((0, ∞), m) ≃ L²(D_P)` (`HSTransport.lean`), for every Hilbert basis of `L²(D_P)`.
* `greenV4_tails_eta`: the corollary for the scalar bracket `𝒦_z = Γ_z(I - EΦ_z)` on
  `greenV4:region` with the kernel bound of `greenV4:bracket`.
-/
import ThermoBlowup.ThermalWide
import ThermoBlowup.HSTransport
import ThermoBlowup.BasisTrace
import ThermoBlowup.RedFamily
import ThermoBlowup.GreenTailsFamily

open Complex Metric Set MeasureTheory Filter Topology
open scoped Real ComplexConjugate ENNReal InnerProductSpace

namespace ThermoBlowup

section HSColumns

variable {a : ℝ}

/-- Parseval in the form `∑ᵢ ‖⟨bᵢ, x⟩‖² = ‖x‖²`. -/
lemma parseval_hasSum' {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (b : HilbertBasis ι ℂ H) (x : H) :
    HasSum (fun i => ‖⟪b i, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
  have h := Complex.reCLM.hasSum (b.hasSum_inner_mul_inner x x)
  have htgt : Complex.reCLM ⟪x, x⟫_ℂ = ‖x‖ ^ 2 := by
    rw [Complex.reCLM_apply, inner_self_eq_norm_sq_to_K]
    change (((‖x‖ : ℂ) ^ 2).re) = ‖x‖ ^ 2
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [htgt] at h
  refine h.congr_fun fun i => ?_
  rw [Complex.reCLM_apply, ← inner_conj_symm x (b i), RCLike.conj_mul]
  change ‖⟪b i, x⟫_ℂ‖ ^ 2 = (((‖⟪b i, x⟫_ℂ‖ : ℂ) ^ 2).re)
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

/-- An `L²(m)` class is a.e. measurable for Lebesgue measure on `(0, ∞)`. -/
lemma Lp_aestronglyMeasurable_restrict (u : Lp ℂ 2 (ouMeasure a)) :
    AEStronglyMeasurable (u : ℝ → ℂ) (volume.restrict (Ioi 0)) := by
  have h := Lp.aestronglyMeasurable u
  refine ⟨h.mk _, h.stronglyMeasurable_mk, ?_⟩
  exact ae_restrict_of_ae_ouMeasure h.ae_eq_mk

/-- **The Hilbert–Schmidt sum from an a.e. column representation**: if
`√m(y)(Ag)(y) = ⟨J_y, g⟩` for a.e. `y > 0`, for every `g`, then
`∑ₙ ‖Ahₙ‖² = ∫_0^∞ ‖J_y‖² dy` (in `[0, ∞]`). -/
theorem hs_sum_columns (ha : 0 < a) (A : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
    (J : ℝ → Lp ℂ 2 (ouMeasure a))
    (hJ : ∀ g, ∀ᵐ y ∂(volume.restrict (Ioi 0)),
      (Real.exp (-(a * y ^ 2) / 4) : ℂ) * (A g : ℝ → ℂ) y = inner ℂ (J y) g) :
    ∑' n, ENNReal.ofReal (‖A (hermiteBasis ha n)‖ ^ 2) =
      ∫⁻ y in Ioi 0, ENNReal.ofReal (‖J y‖ ^ 2) := by
  -- each term as a lintegral
  have hterm : ∀ n, ENNReal.ofReal (‖A (hermiteBasis ha n)‖ ^ 2) =
      ∫⁻ y in Ioi 0, ENNReal.ofReal (‖inner ℂ (J y) (hermiteBasis ha n)‖ ^ 2) := by
    intro n
    obtain ⟨hI, hE⟩ := conj_sq_integral (a := a) (A (hermiteBasis ha n))
    have hae : (fun y => (Real.exp (-(a * y ^ 2) / 4) * ‖(A (hermiteBasis ha n) : ℝ → ℂ) y‖) ^ 2)
        =ᵐ[volume.restrict (Ioi 0)] fun y => ‖inner ℂ (J y) (hermiteBasis ha n)‖ ^ 2 := by
      filter_upwards [hJ (hermiteBasis ha n)] with y hy
      rw [← hy, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [← hE, integral_congr_ae hae,
      ofReal_integral_eq_lintegral_ofReal (hI.congr hae) (ae_of_all _ fun y => by positivity)]
  simp_rw [hterm]
  rw [← lintegral_tsum]
  · refine lintegral_congr fun y => ?_
    have hs := parseval_hasSum' (hermiteBasis ha) (J y)
    have hs' : HasSum (fun n => ‖inner ℂ (J y) (hermiteBasis ha n)‖ ^ 2) (‖J y‖ ^ 2) := by
      refine hs.congr_fun fun n => ?_
      rw [norm_inner_symm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs'.summable, hs'.tsum_eq]
  · intro n
    have hm := (Lp_aestronglyMeasurable_restrict (a := a) (A (hermiteBasis ha n)))
    have hm2 : AEMeasurable (fun y => ENNReal.ofReal
        (‖(Real.exp (-(a * y ^ 2) / 4) : ℂ) * (A (hermiteBasis ha n) : ℝ → ℂ) y‖ ^ 2))
        (volume.restrict (Ioi 0)) := by
      have h1 : AEStronglyMeasurable (fun y => (Real.exp (-(a * y ^ 2) / 4) : ℂ) *
          (A (hermiteBasis ha n) : ℝ → ℂ) y) (volume.restrict (Ioi 0)) :=
        (Continuous.aestronglyMeasurable (by fun_prop)).mul hm
      exact (h1.norm.aemeasurable.pow_const 2).ennreal_ofReal
    refine hm2.congr ?_
    filter_upwards [hJ (hermiteBasis ha n)] with y hy
    rw [hy]

/-- From a finite bound on the Hermite sum: Hilbert–Schmidt with `‖A‖_HS ≤ √X`. -/
lemma isHS_of_sum_le (ha : 0 < a) (A : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) {X : ℝ}
    (hX : 0 ≤ X) (h : ∑' n, ENNReal.ofReal (‖A (hermiteBasis ha n)‖ ^ 2) ≤ ENNReal.ofReal X) :
    BasisTrace.IsHS (hermiteBasis ha) A ∧ BasisTrace.hsNorm (hermiteBasis ha) A ≤ √X := by
  have hne : ∑' n, ENNReal.ofReal (‖A (hermiteBasis ha n)‖ ^ 2) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hs : Summable fun n => ‖A (hermiteBasis ha n)‖ ^ 2 := by
    have := ENNReal.summable_toReal hne
    refine this.congr fun n => ?_
    exact ENNReal.toReal_ofReal (by positivity)
  refine ⟨hs, ?_⟩
  unfold BasisTrace.hsNorm
  apply Real.sqrt_le_sqrt
  have h1 := ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs
  rw [← h1] at h
  exact (ENNReal.ofReal_le_ofReal_iff hX).mp h

end HSColumns


section TailHS

variable {a : ℝ}

/-- A real multiplication operator is self-adjoint. -/
lemma adjoint_mulOp' (V : ℝ → ℝ) (hV : Measurable V) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ x, |V x| ≤ K) :
    ContinuousLinearMap.adjoint (mulOp (μ := ouMeasure a) V hV hK0 hK) = mulOp V hV hK0 hK := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro u v
  exact (inner_mulOp V hV hK0 hK u v).symm

/-- The indicator multiplier. -/
noncomputable def indOne (χ : Set ℝ) (x : ℝ) : ℝ := χ.indicator (fun _ => (1 : ℝ)) x

lemma indOne_measurable {χ : Set ℝ} (hχ : MeasurableSet χ) : Measurable (indOne χ) :=
  measurable_const.indicator hχ

lemma abs_indOne_le (χ : Set ℝ) (x : ℝ) : |indOne χ x| ≤ 1 := by
  unfold indOne; by_cases h : x ∈ χ <;> simp [h]

lemma indOne_mem01 (χ : Set ℝ) (x : ℝ) : indOne χ x = 0 ∨ indOne χ x = 1 := by
  unfold indOne; by_cases h : x ∈ χ <;> simp [h]

lemma one_sub_indOne_sq (χ : Set ℝ) (x y : ℝ) :
    (1 - indOne χ y * indOne χ x) ^ 2 = 1 - indOne χ y * indOne χ x := by
  rcases indOne_mem01 χ x with h | h <;> rcases indOne_mem01 χ y with h' | h' <;>
    simp [h, h']

lemma indOne_nonneg (χ : Set ℝ) (x : ℝ) : 0 ≤ indOne χ x := by
  rcases indOne_mem01 χ x with h | h <;> simp [h]

lemma indOne_le_one (χ : Set ℝ) (x : ℝ) : indOne χ x ≤ 1 := by
  rcases indOne_mem01 χ x with h | h <;> simp [h]


set_option maxHeartbeats 8000000 in
/-- **The Hilbert–Schmidt tail of `S = √r𝒦√r`** (Corollary `greenV4:tails`, equation
`greenV4:tail-HS`, in the physical picture): if `𝒦` has column representers `J_y` in the form domain
(`√m(y)(𝒦*g)^(y) = ⟨J_y, g⟩`) with `|K̂(x, y)| = |√m(x)Ĵ_y(x)| ≤ B`, and `s = √r ≥ 0` is bounded with
`r` integrable on `(0, ∞)`, then for every measurable set `χ`, `T = S - 1_χS1_χ` is
Hilbert–Schmidt with `‖T‖²_HS ≤ 2B²(∫_0^∞ r)(∫_{(0, ∞) \ χ} r)`. -/
theorem tail_hs (ha : 0 < a) (𝒦 : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
    (JK : ℝ → Lp ℂ 2 (ouMeasure a))
    (h𝒦 : ∀ g, ContinuousLinearMap.adjoint 𝒦 g ∈ formDomain ha)
    (hJK : ∀ y, 0 ≤ y → ∀ g, conjRep ha (ContinuousLinearMap.adjoint 𝒦 g) y = inner ℂ (JK y) g)
    (hJKf : ∀ y, 0 ≤ y → JK y ∈ formDomain ha)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ x y, 0 ≤ x → 0 ≤ y → ‖conjRep ha (JK y) x‖ ≤ B)
    (s : ℝ → ℝ) (hs : Measurable s) (hs0 : ∀ x, 0 ≤ s x) {Ks : ℝ} (hKs0 : 0 ≤ Ks)
    (hKs : ∀ x, |s x| ≤ Ks) (hsI : IntegrableOn (fun x => s x ^ 2) (Ioi 0))
    (χ : Set ℝ) (hχ : MeasurableSet χ) :
    BasisTrace.IsHS (hermiteBasis ha)
      ((mulOp s hs hKs0 hKs).comp (𝒦.comp (mulOp s hs hKs0 hKs)) -
        (mulOp (indOne χ) (indOne_measurable hχ) zero_le_one (abs_indOne_le χ)).comp
          (((mulOp s hs hKs0 hKs).comp (𝒦.comp (mulOp s hs hKs0 hKs))).comp
            (mulOp (indOne χ) (indOne_measurable hχ) zero_le_one (abs_indOne_le χ)))) ∧
    BasisTrace.hsNorm (hermiteBasis ha)
      ((mulOp s hs hKs0 hKs).comp (𝒦.comp (mulOp s hs hKs0 hKs)) -
        (mulOp (indOne χ) (indOne_measurable hχ) zero_le_one (abs_indOne_le χ)).comp
          (((mulOp s hs hKs0 hKs).comp (𝒦.comp (mulOp s hs hKs0 hKs))).comp
            (mulOp (indOne χ) (indOne_measurable hχ) zero_le_one (abs_indOne_le χ)))) ≤
      √(2 * B ^ 2 * (∫ x in Ioi 0, s x ^ 2) * (∫ x in Ioi 0 \ χ, s x ^ 2)) := by
  set Ms := mulOp (μ := ouMeasure a) s hs hKs0 hKs with hMsdef
  set Mχ := mulOp (μ := ouMeasure a) (indOne χ) (indOne_measurable hχ) zero_le_one
    (abs_indOne_le χ) with hMχdef
  set S := Ms.comp (𝒦.comp Ms) with hSdef
  set T := S - Mχ.comp (S.comp Mχ) with hTdef
  have hMsA : ContinuousLinearMap.adjoint Ms = Ms := adjoint_mulOp' s hs hKs0 hKs
  have hMχA : ContinuousLinearMap.adjoint Mχ = Mχ :=
    adjoint_mulOp' (indOne χ) (indOne_measurable hχ) zero_le_one (abs_indOne_le χ)
  -- `T* = Ms𝒦*Ms - MχMs𝒦*MsMχ`
  have hTA : ∀ g, ContinuousLinearMap.adjoint T g =
      Ms (ContinuousLinearMap.adjoint 𝒦 (Ms g)) -
        Mχ (Ms (ContinuousLinearMap.adjoint 𝒦 (Ms (Mχ g)))) := by
    intro g
    rw [hTdef, map_sub]
    simp only [hSdef, ContinuousLinearMap.adjoint_comp, hMsA, hMχA, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.comp_apply]
  -- the column of `T*` at `y`
  set J : ℝ → Lp ℂ 2 (ouMeasure a) := fun y =>
    (s y : ℂ) • (Ms (JK y) - (indOne χ y : ℂ) • Mχ (Ms (JK y))) with hJdef
  have hcol : ∀ g, ∀ᵐ y ∂(volume.restrict (Ioi 0)),
      (Real.exp (-(a * y ^ 2) / 4) : ℂ) * (ContinuousLinearMap.adjoint T g : ℝ → ℂ) y =
        inner ℂ (J y) g := by
    intro g
    set w₁ := ContinuousLinearMap.adjoint 𝒦 (Ms g) with hw₁
    set w₂ := ContinuousLinearMap.adjoint 𝒦 (Ms (Mχ g)) with hw₂
    obtain ⟨-, h₁, -⟩ := ouRep_spec ha (h𝒦 (Ms g))
    obtain ⟨-, h₂, -⟩ := ouRep_spec ha (h𝒦 (Ms (Mχ g)))
    have e1 := ae_restrict_of_ae_ouMeasure h₁
    have e2 := ae_restrict_of_ae_ouMeasure h₂
    have e3 := ae_restrict_of_ae_ouMeasure (mulOp_ae (μ := ouMeasure a) s hs hKs0 hKs w₁)
    have e4 := ae_restrict_of_ae_ouMeasure (mulOp_ae (μ := ouMeasure a) s hs hKs0 hKs w₂)
    have e5 := ae_restrict_of_ae_ouMeasure (mulOp_ae (μ := ouMeasure a) (indOne χ)
      (indOne_measurable hχ) zero_le_one (abs_indOne_le χ) (Ms w₂))
    have e6 := ae_restrict_of_ae_ouMeasure (Lp.coeFn_sub (Ms w₁) (Mχ (Ms w₂)))
    filter_upwards [e1, e2, e3, e4, e5, e6, ae_restrict_mem measurableSet_Ioi] with y h1 h2 h3 h4
      h5 h6 hy
    rw [hTA g, h6, Pi.sub_apply]
    rw [show (Ms w₁ : ℝ → ℂ) y = (s y : ℂ) * (w₁ : ℝ → ℂ) y from h3,
      show (Mχ (Ms w₂) : ℝ → ℂ) y = (indOne χ y : ℂ) * (Ms w₂ : ℝ → ℂ) y from h5,
      show (Ms w₂ : ℝ → ℂ) y = (s y : ℂ) * (w₂ : ℝ → ℂ) y from h4, h1, h2]
    have hy0 : 0 ≤ y := le_of_lt hy
    have c1 : (Real.exp (-(a * y ^ 2) / 4) : ℂ) * ouRep ha w₁ y = inner ℂ (Ms (JK y)) g := by
      have := hJK y hy0 (Ms g)
      unfold conjRep at this
      rw [this, hMsdef, inner_mulOp]
    have c2 : (Real.exp (-(a * y ^ 2) / 4) : ℂ) * ouRep ha w₂ y =
        inner ℂ (Mχ (Ms (JK y))) g := by
      have := hJK y hy0 (Ms (Mχ g))
      unfold conjRep at this
      rw [this, hMsdef, inner_mulOp, hMχdef, inner_mulOp]
    simp only [hJdef]
    rw [inner_smul_left, inner_sub_left, inner_smul_left, ← c1, ← c2]
    simp only [Complex.conj_ofReal]
    ring
  -- the norm of the column
  have hJn : ∀ y, 0 < y → ‖J y‖ ^ 2 ≤
      s y ^ 2 * B ^ 2 * ∫ x in Ioi 0, s x ^ 2 * (1 - indOne χ y * indOne χ x) := by
    intro y hy
    obtain ⟨hI, hE⟩ := conj_sq_integral (a := a) (J y)
    obtain ⟨-, hK, -⟩ := ouRep_spec ha (hJKf y (le_of_lt hy))
    have e1 := ae_restrict_of_ae_ouMeasure hK
    have e2 := ae_restrict_of_ae_ouMeasure (mulOp_ae (μ := ouMeasure a) s hs hKs0 hKs (JK y))
    have e3 := ae_restrict_of_ae_ouMeasure (mulOp_ae (μ := ouMeasure a) (indOne χ)
      (indOne_measurable hχ) zero_le_one (abs_indOne_le χ) (Ms (JK y)))
    have e4 := ae_restrict_of_ae_ouMeasure (Lp.coeFn_smul (s y : ℂ)
      (Ms (JK y) - (indOne χ y : ℂ) • Mχ (Ms (JK y))))
    have e5 := ae_restrict_of_ae_ouMeasure (Lp.coeFn_sub (Ms (JK y))
      ((indOne χ y : ℂ) • Mχ (Ms (JK y))))
    have e6 := ae_restrict_of_ae_ouMeasure (Lp.coeFn_smul (indOne χ y : ℂ) (Mχ (Ms (JK y))))
    have hpt : ∀ᵐ x ∂(volume.restrict (Ioi 0)),
        (Real.exp (-(a * x ^ 2) / 4) * ‖(J y : ℝ → ℂ) x‖) ^ 2 ≤
          s y ^ 2 * B ^ 2 * (s x ^ 2 * (1 - indOne χ y * indOne χ x)) := by
      filter_upwards [e1, e2, e3, e4, e5, e6, ae_restrict_mem measurableSet_Ioi] with x h1 h2 h3
        h4 h5 h6 hx
      have hval : (J y : ℝ → ℂ) x = ((s y * s x * (1 - indOne χ y * indOne χ x) : ℝ) : ℂ) *
          (JK y : ℝ → ℂ) x := by
        simp only [hJdef]
        rw [h4, Pi.smul_apply, h5, Pi.sub_apply, h6, Pi.smul_apply]
        rw [show (Mχ (Ms (JK y)) : ℝ → ℂ) x = (indOne χ x : ℂ) * (Ms (JK y) : ℝ → ℂ) x from h3,
          show (Ms (JK y) : ℝ → ℂ) x = (s x : ℂ) * (JK y : ℝ → ℂ) x from h2]
        simp only [smul_eq_mul]; push_cast; ring
      have hc : ‖(Real.exp (-(a * x ^ 2) / 4) : ℂ) * (JK y : ℝ → ℂ) x‖ ≤ B := by
        rw [h1]; exact hB x y (le_of_lt hx) (le_of_lt hy)
      have hnorm : Real.exp (-(a * x ^ 2) / 4) * ‖(J y : ℝ → ℂ) x‖ =
          |s y * s x * (1 - indOne χ y * indOne χ x)| *
            ‖(Real.exp (-(a * x ^ 2) / 4) : ℂ) * (JK y : ℝ → ℂ) x‖ := by
        rw [hval, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        ring
      rw [hnorm, mul_pow, sq_abs]
      have hq : (s y * s x * (1 - indOne χ y * indOne χ x)) ^ 2 =
          s y ^ 2 * (s x ^ 2 * (1 - indOne χ y * indOne χ x)) := by
        rw [mul_pow, mul_pow, one_sub_indOne_sq]; ring
      rw [hq]
      have h0 : 0 ≤ s y ^ 2 * (s x ^ 2 * (1 - indOne χ y * indOne χ x)) := by
        have := indOne_le_one χ y; have := indOne_le_one χ x
        have := indOne_nonneg χ y; have := indOne_nonneg χ x
        have : indOne χ y * indOne χ x ≤ 1 := by nlinarith
        positivity
      have hc2 : ‖(Real.exp (-(a * x ^ 2) / 4) : ℂ) * (JK y : ℝ → ℂ) x‖ ^ 2 ≤ B ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hc 2
      nlinarith
    have hint2 : IntegrableOn (fun x => s y ^ 2 * B ^ 2 *
        (s x ^ 2 * (1 - indOne χ y * indOne χ x))) (Ioi 0) := by
      have h1 : IntegrableOn (fun x => s x ^ 2 * (1 - indOne χ y * indOne χ x)) (Ioi 0) := by
        refine (hsI.mul_const 1).mono' ?_ ?_
        · exact (hsI.aestronglyMeasurable.mul (aestronglyMeasurable_const.sub
            (aestronglyMeasurable_const.mul (indOne_measurable hχ).aestronglyMeasurable)))
        · refine ae_of_all _ fun x => ?_
          have := indOne_le_one χ y; have := indOne_le_one χ x
          have := indOne_nonneg χ y; have := indOne_nonneg χ x
          have h01 : 0 ≤ 1 - indOne χ y * indOne χ x := by nlinarith
          have h11 : 1 - indOne χ y * indOne χ x ≤ 1 := by nlinarith
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) h01), mul_one]
          exact mul_le_of_le_one_right (sq_nonneg _) h11
      exact h1.const_mul _
    rw [← hE, ← integral_const_mul]
    exact integral_mono_ae hI hint2 hpt
  -- the integrals
  have hsum := hs_sum_columns ha (ContinuousLinearMap.adjoint T) J hcol
  obtain ⟨I, hIdef⟩ : ∃ I : ℝ, I = ∫ x in Ioi 0, s x ^ 2 := ⟨_, rfl⟩
  obtain ⟨Iχ, hIχdef⟩ : ∃ I : ℝ, I = ∫ x in Ioi 0, indOne χ x * s x ^ 2 := ⟨_, rfl⟩
  obtain ⟨Ic, hIcdef⟩ : ∃ I : ℝ, I = ∫ x in Ioi 0 \ χ, s x ^ 2 := ⟨_, rfl⟩
  have hχI : IntegrableOn (fun x => indOne χ x * s x ^ 2) (Ioi 0) := by
    refine hsI.mono' ((indOne_measurable hχ).aestronglyMeasurable.mul
      hsI.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (indOne_nonneg χ x) (sq_nonneg _))]
    exact mul_le_of_le_one_left (sq_nonneg _) (indOne_le_one χ x)
  have hinner : ∀ y, ∫ x in Ioi 0, s x ^ 2 * (1 - indOne χ y * indOne χ x) =
      I - indOne χ y * Iχ := by
    intro y
    calc ∫ x in Ioi 0, s x ^ 2 * (1 - indOne χ y * indOne χ x)
        = ∫ x in Ioi 0, (s x ^ 2 - indOne χ y * (indOne χ x * s x ^ 2)) := by
          congr 1; funext x; ring
      _ = I - indOne χ y * Iχ := by
          rw [integral_sub hsI (hχI.const_mul _), integral_const_mul, hIdef, hIχdef]
  have hI0 : 0 ≤ I := by
    rw [hIdef]; exact setIntegral_nonneg measurableSet_Ioi fun x _ => sq_nonneg _
  have hIχ0 : 0 ≤ Iχ := by
    rw [hIχdef]
    exact setIntegral_nonneg measurableSet_Ioi fun x _ =>
      mul_nonneg (indOne_nonneg χ x) (sq_nonneg _)
  have hIc : I - Iχ = Ic := by
    have h1 : ∫ x in Ioi 0, indOne χ x * s x ^ 2 = ∫ x in Ioi 0 ∩ χ, s x ^ 2 := by
      have e : (fun x => indOne χ x * s x ^ 2) = χ.indicator (fun x => s x ^ 2) := by
        funext x; unfold indOne; by_cases h : x ∈ χ <;> simp [h]
      rw [e, setIntegral_indicator hχ]
    have h2 := integral_inter_add_sdiff hχ hsI
    rw [hIcdef, hIdef, hIχdef, h1]
    linarith
  have hIc0 : 0 ≤ Ic := by
    rw [hIcdef]; exact setIntegral_nonneg (measurableSet_Ioi.diff hχ) fun x _ => sq_nonneg _
  have hIχI : Iχ ≤ I := by linarith
  have hY : ∀ᵐ y ∂(volume.restrict (Ioi 0)), ENNReal.ofReal (‖J y‖ ^ 2) ≤
      ENNReal.ofReal (s y ^ 2 * B ^ 2 * (I - indOne χ y * Iχ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    apply ENNReal.ofReal_le_ofReal
    rw [← hinner y]; exact hJn y hy
  have hint3 : IntegrableOn (fun y => s y ^ 2 * B ^ 2 * (I - indOne χ y * Iχ)) (Ioi 0) := by
    have e : (fun y => s y ^ 2 * B ^ 2 * (I - indOne χ y * Iχ)) =
        fun y => B ^ 2 * I * s y ^ 2 - B ^ 2 * Iχ * (indOne χ y * s y ^ 2) := by
      funext y; ring
    rw [e]
    exact (hsI.const_mul _).sub (hχI.const_mul _)
  have hval : ∫ y in Ioi 0, s y ^ 2 * B ^ 2 * (I - indOne χ y * Iχ) =
      B ^ 2 * (I * I - Iχ * Iχ) := by
    have e : (fun y => s y ^ 2 * B ^ 2 * (I - indOne χ y * Iχ)) =
        fun y => B ^ 2 * I * s y ^ 2 - B ^ 2 * Iχ * (indOne χ y * s y ^ 2) := by
      funext y; ring
    rw [e, integral_sub (hsI.const_mul _) (hχI.const_mul _), integral_const_mul,
      integral_const_mul, ← hIdef, ← hIχdef]
    ring
  have hnn : ∀ᵐ y ∂(volume.restrict (Ioi 0)), 0 ≤ s y ^ 2 * B ^ 2 * (I - indOne χ y * Iχ) := by
    refine ae_of_all _ fun y => ?_
    have h1 : indOne χ y * Iχ ≤ Iχ := mul_le_of_le_one_left hIχ0 (indOne_le_one χ y)
    have h2 : 0 ≤ I - indOne χ y * Iχ := by linarith
    positivity
  have hle : ∑' n, ENNReal.ofReal (‖ContinuousLinearMap.adjoint T (hermiteBasis ha n)‖ ^ 2) ≤
      ENNReal.ofReal (2 * B ^ 2 * I * Ic) := by
    rw [hsum]
    calc ∫⁻ y in Ioi 0, ENNReal.ofReal (‖J y‖ ^ 2)
        ≤ ∫⁻ y in Ioi 0, ENNReal.ofReal (s y ^ 2 * B ^ 2 * (I - indOne χ y * Iχ)) :=
          lintegral_mono_ae hY
      _ = ENNReal.ofReal (∫ y in Ioi 0, s y ^ 2 * B ^ 2 * (I - indOne χ y * Iχ)) :=
          (ofReal_integral_eq_lintegral_ofReal hint3 hnn).symm
      _ = ENNReal.ofReal (B ^ 2 * (I * I - Iχ * Iχ)) := by rw [hval]
      _ ≤ ENNReal.ofReal (2 * B ^ 2 * I * Ic) := by
          apply ENNReal.ofReal_le_ofReal
          rw [← hIc]
          have hB2 : 0 ≤ B ^ 2 := sq_nonneg B
          have : I * I - Iχ * Iχ ≤ 2 * I * (I - Iχ) := by nlinarith
          nlinarith
  obtain ⟨hHS, hnorm⟩ := isHS_of_sum_le ha (ContinuousLinearMap.adjoint T)
    (by positivity : (0 : ℝ) ≤ 2 * B ^ 2 * I * Ic) hle
  obtain ⟨hHS2, heq⟩ := BasisTrace.IsHS.adjoint (hermiteBasis ha) hHS
  rw [ContinuousLinearMap.adjoint_adjoint] at hHS2 heq
  refine ⟨hHS2, ?_⟩
  rw [heq, ← hIdef, ← hIcdef]
  exact hnorm

end TailHS


section BracketTail

variable {a : ℝ}

variable {ha : 0 < a} {ν : ℝ} {hν1 : 1 / 2 ≤ ν} {hν2 : ν ≤ 1} {V : ℝ → ℝ} {hV : Measurable V}
  {K : ℝ} {hK0 : 0 ≤ K} {hK : ∀ x, |V x| ≤ K} {μ : ℝ}

set_option maxHeartbeats 8000000 in
/-- **Corollary `greenV4:tails`, the operator bound** (physical picture): for the scalar bracket
`𝒦_z = Γ_z(I - EΦ_z)` on `greenV4:region`, `S = √r𝒦_z√r` and any measurable cut `χ`,
`S - 1_χS1_χ` is Hilbert–Schmidt with
`‖S - 1_χS1_χ‖²_HS ≤ 2B²(∫_0^∞ r)(∫_{(0, ∞) \ χ} r)`, `B = 6R^{-1/2} + 22‖E‖_∞R^{-3/2}`. -/
theorem bracket_tail_hs (hVμ : ∀ x, V x ≤ μ) (hμa : μ ≤ a) {c : ℝ} (hc : 0 ≤ c) {z : ℂ}
    (hzre : -(c * a) ≤ z.re) (hzR : (4 * c + 3) * a ≤ ‖z‖)
    (Φ : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
    (hm : ∀ g, Φ g ∈ ouDomain ha)
    (hΦ : ∀ g, z • Φ g - commonOp ha hν1 hν2 V hV hK0 hK ⟨Φ g, hm g⟩ = g) (E : ℝ → ℝ)
    (hE : Measurable E) {KE : ℝ} (hKE0 : 0 ≤ KE) (hKE : ∀ x, |E x| ≤ KE)
    (s : ℝ → ℝ) (hs : Measurable s) (hs0 : ∀ x, 0 ≤ s x) {Ks : ℝ} (hKs0 : 0 ≤ Ks)
    (hKs : ∀ x, |s x| ≤ Ks) (hsI : IntegrableOn (fun x => s x ^ 2) (Ioi 0))
    (χ : Set ℝ) (hχ : MeasurableSet χ) :
    BasisTrace.IsHS (hermiteBasis ha)
      ((mulOp s hs hKs0 hKs).comp ((freeResolventW ha ⟨c, hc, hzre, hzR⟩ -
          (freeResolventW ha ⟨c, hc, hzre, hzR⟩).comp ((mulOp E hE hKE0 hKE).comp Φ)).comp
            (mulOp s hs hKs0 hKs)) -
        (mulOp (indOne χ) (indOne_measurable hχ) zero_le_one (abs_indOne_le χ)).comp
          (((mulOp s hs hKs0 hKs).comp ((freeResolventW ha ⟨c, hc, hzre, hzR⟩ -
            (freeResolventW ha ⟨c, hc, hzre, hzR⟩).comp ((mulOp E hE hKE0 hKE).comp Φ)).comp
              (mulOp s hs hKs0 hKs))).comp
            (mulOp (indOne χ) (indOne_measurable hχ) zero_le_one (abs_indOne_le χ)))) ∧
    BasisTrace.hsNorm (hermiteBasis ha)
      ((mulOp s hs hKs0 hKs).comp ((freeResolventW ha ⟨c, hc, hzre, hzR⟩ -
          (freeResolventW ha ⟨c, hc, hzre, hzR⟩).comp ((mulOp E hE hKE0 hKE).comp Φ)).comp
            (mulOp s hs hKs0 hKs)) -
        (mulOp (indOne χ) (indOne_measurable hχ) zero_le_one (abs_indOne_le χ)).comp
          (((mulOp s hs hKs0 hKs).comp ((freeResolventW ha ⟨c, hc, hzre, hzR⟩ -
            (freeResolventW ha ⟨c, hc, hzre, hzR⟩).comp ((mulOp E hE hKE0 hKE).comp Φ)).comp
              (mulOp s hs hKs0 hKs))).comp
            (mulOp (indOne χ) (indOne_measurable hχ) zero_le_one (abs_indOne_le χ)))) ≤
      √(2 * (6 / √‖z‖ + 22 * KE / (‖z‖ * √‖z‖)) ^ 2 * (∫ x in Ioi 0, s x ^ 2) *
        (∫ x in Ioi 0 \ χ, s x ^ 2)) := by
  set hw : WideZ a z := ⟨c, hc, hzre, hzR⟩ with hwdef
  set Γ := freeResolventW ha hw with hΓdef
  set M := mulOp (μ := ouMeasure a) E hE hKE0 hKE with hMdef
  obtain ⟨JK, JΓ, JΦ, hJK, -, -, hpts⟩ := greenV4_bracket_wide (hν1 := hν1) (hν2 := hν2)
    (hV := hV) (hK0 := hK0) (hK := hK) hVμ hμa hc hzre hzR Φ hm hΦ E hE hKE0 hKE
  obtain ⟨hΦadj, -, -⟩ := green_adjoint_dual (hν1 := hν1) (hν2 := hν2) (hV := hV) (hK0 := hK0)
    (hK := hK) hVμ hμa hc hzre hzR Φ hm hΦ
  have hΓadj : ∀ g, ContinuousLinearMap.adjoint Γ g ∈ ouDomain ha := by
    intro g; rw [hΓdef, adjoint_freeResolventW]; exact freeResolventW_mem_ouDomain ha _ g
  have hadj : ∀ g, ContinuousLinearMap.adjoint (Γ - Γ.comp (M.comp Φ)) g =
      ContinuousLinearMap.adjoint Γ g -
        ContinuousLinearMap.adjoint Φ (M (ContinuousLinearMap.adjoint Γ g)) := by
    intro g
    refine ext_inner_left ℂ fun w => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, inner_sub_right,
      ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, inner_sub_left, ← ContinuousLinearMap.adjoint_inner_right Γ,
      ← ContinuousLinearMap.adjoint_inner_right Γ, hMdef, ← inner_mulOp]
  have h𝒦 : ∀ g, ContinuousLinearMap.adjoint (Γ - Γ.comp (M.comp Φ)) g ∈ formDomain ha := by
    intro g
    rw [hadj]
    exact mem_formDomain_of_ouDomain ha
      ⟨_, (ouDomain ha).sub_mem (hΓadj g) (hΦadj (M (ContinuousLinearMap.adjoint Γ g)))⟩
  have hB0 : 0 ≤ 6 / √‖z‖ + 22 * KE / (‖z‖ * √‖z‖) := by positivity
  exact tail_hs ha (Γ - Γ.comp (M.comp Φ)) JK h𝒦 (fun y hy => (hJK y hy).2)
    (fun y hy => (hJK y hy).1) hB0 (fun x y hx hy => (hpts x y hx hy).2.2.1) s hs hs0 hKs0 hKs hsI
    χ hχ

end BracketTail


variable {K K' : ℝ → ℝ → ℝ}

namespace AsmFacts

variable {β ν : ℝ} {y : V5}

set_option maxHeartbeats 4000000 in
/-- **The tail mass in the physical variable**: for the cut `J = [-L, L]` in
`η = c₀ + P(x - 1)`, `∫_{(0, ∞) \ J'} ν⁻¹e^wf dx = P(∫_{c₀ - P}^{-L} q_βf_β + ∫_L^∞ q_βf_β)`. -/
lemma tail_mass_cv (F : AsmFacts K K' β ν y) {P L : ℝ} (hP : 0 < P) (hL : 0 ≤ L)
    (hcut : innerC0 - P < -L) :
    ∫ x in Ioi 0 \ {x : ℝ | |innerC0 + P * (x - 1)| ≤ L}, ν⁻¹ * asmR K K' β ν y x =
      P * ((∫ η in (innerC0 - P)..(-L), momQ K K' β ν y P η * momF K K' β ν y P η) +
        ∫ η in Ioi L, momQ K K' β ν y P η * momF K K' β ν y P η) := by
  obtain ⟨xm, hxmdef⟩ : ∃ x : ℝ, x = 1 + (-L - innerC0) / P := ⟨_, rfl⟩
  obtain ⟨xp, hxpdef⟩ : ∃ x : ℝ, x = 1 + (L - innerC0) / P := ⟨_, rfl⟩
  have hηm : innerC0 + P * (xm - 1) = -L := by rw [hxmdef]; field_simp; ring
  have hηp : innerC0 + P * (xp - 1) = L := by rw [hxpdef]; field_simp; ring
  have hxm0 : 0 < xm := by
    have : innerC0 + P * (0 - 1) < innerC0 + P * (xm - 1) := by rw [hηm]; linarith
    nlinarith
  have hxmp : xm ≤ xp := by
    have : innerC0 + P * (xm - 1) ≤ innerC0 + P * (xp - 1) := by rw [hηm, hηp]; linarith
    nlinarith
  have hset : Ioi (0 : ℝ) \ {x : ℝ | |innerC0 + P * (x - 1)| ≤ L} = Ioo 0 xm ∪ Ioi xp := by
    ext x
    simp only [mem_diff, mem_Ioi, mem_setOf_eq, mem_union, mem_Ioo, not_le]
    constructor
    · rintro ⟨hx, h⟩
      rcases lt_abs.mp h with h | h
      · right
        have : innerC0 + P * (xp - 1) < innerC0 + P * (x - 1) := by rw [hηp]; exact h
        nlinarith
      · left
        refine ⟨hx, ?_⟩
        have : innerC0 + P * (x - 1) < innerC0 + P * (xm - 1) := by rw [hηm]; linarith
        nlinarith
    · rintro (⟨hx, h⟩ | h)
      · refine ⟨hx, lt_abs.mpr (Or.inr ?_)⟩
        have : innerC0 + P * (x - 1) < innerC0 + P * (xm - 1) := by nlinarith
        rw [hηm] at this; linarith
      · refine ⟨lt_of_lt_of_le hxm0 (hxmp.trans h.le), lt_abs.mpr (Or.inl ?_)⟩
        have : innerC0 + P * (xp - 1) < innerC0 + P * (x - 1) := by nlinarith
        rw [hηp] at this; exact this
  have hRI : IntegrableOn (fun x => ν⁻¹ * asmR K K' β ν y x) (Ioi 0) :=
    F.integrableOn_R_Ioi.const_mul _
  have hdisj : Disjoint (Ioo (0 : ℝ) xm) (Ioi xp) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    exact absurd (lt_of_lt_of_le hx1.2 hxmp) (not_lt.mpr (le_of_lt hx2))
  rw [hset, setIntegral_union hdisj measurableSet_Ioi (hRI.mono_set Ioo_subset_Ioi_self)
    (hRI.mono_set (Ioi_subset_Ioi (hxm0.le.trans hxmp)))]
  -- the hot piece
  have hqf : ∀ ξ, momQ K K' β ν y P (innerC0 + P * (ξ - 1)) * momF K K' β ν y P (innerC0 + P * (ξ - 1))
      = 1 / (ν * P ^ 2) * asmR K K' β ν y ξ := momQF_affine hP
  have hν0 : 0 < ν := by linarith [F.hν.1]
  have h2 : ∫ η in Ioi L, momQ K K' β ν y P η * momF K K' β ν y P η =
      1 / (ν * P) * ∫ ξ in Ioi xp, asmR K K' β ν y ξ := by
    have h := integral_Ioi_affine (fun η => momQ K K' β ν y P η * momF K K' β ν y P η) hP
      innerC0 xp
    rw [hηp] at h
    rw [h]
    simp only [hqf]
    rw [MeasureTheory.integral_const_mul]
    field_simp
  -- the cold piece
  have h1 : ∫ η in (innerC0 - P)..(-L), momQ K K' β ν y P η * momF K K' β ν y P η =
      1 / (ν * P) * ∫ ξ in Ioo 0 xm, asmR K K' β ν y ξ := by
    have h := intervalIntegral.smul_integral_comp_mul_add
      (f := fun η => momQ K K' β ν y P η * momF K K' β ν y P η) (a := 0) (b := xm) P
      (innerC0 - P)
    have e1 : P * 0 + (innerC0 - P) = innerC0 - P := by ring
    have e2 : P * xm + (innerC0 - P) = -L := by rw [← hηm]; ring
    rw [e1, e2] at h
    rw [← h]
    have e3 : ∀ x, momQ K K' β ν y P (P * x + (innerC0 - P)) *
        momF K K' β ν y P (P * x + (innerC0 - P)) = 1 / (ν * P ^ 2) * asmR K K' β ν y x := by
      intro x
      have : P * x + (innerC0 - P) = innerC0 + P * (x - 1) := by ring
      rw [this]; exact hqf x
    simp only [e3]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hxm0.le,
      integral_Ioc_eq_integral_Ioo, smul_eq_mul]
    field_simp
  rw [h1, h2, integral_const_mul, integral_const_mul]
  field_simp

end AsmFacts


section EtaPicture

variable {a : ℝ}

/-- The sandwich `S = M_sAM_s`. -/
noncomputable def sandOp {μ : Measure ℝ} (s : ℝ → ℝ) (hs : Measurable s) {Ks : ℝ} (hKs0 : 0 ≤ Ks)
    (hKs : ∀ x, |s x| ≤ Ks) (A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (mulOp s hs hKs0 hKs).comp (A.comp (mulOp s hs hKs0 hKs))

/-- The omitted part `A - 1_χA1_χ`. -/
noncomputable def cutOp {μ : Measure ℝ} (χ : Set ℝ) (hχ : MeasurableSet χ)
    (A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  A - (mulOp (indOne χ) (indOne_measurable hχ) zero_le_one (abs_indOne_le χ)).comp
    (A.comp (mulOp (indOne χ) (indOne_measurable hχ) zero_le_one (abs_indOne_le χ)))

lemma mulOp_congr_fun {μ : Measure ℝ} {f g : ℝ → ℝ} (hfg : f = g) (hf : Measurable f)
    (hg : Measurable g) {K K' : ℝ} (hK0 : 0 ≤ K) (hK0' : 0 ≤ K') (hK : ∀ x, |f x| ≤ K)
    (hK' : ∀ x, |g x| ≤ K') : mulOp (μ := μ) f hf hK0 hK = mulOp (μ := μ) g hg hK0' hK' := by
  subst hfg
  ext1 u
  apply Lp.ext
  filter_upwards [mulOp_ae (μ := μ) f hf hK0 hK u, mulOp_ae (μ := μ) f hg hK0' hK' u] with x h1 h2
  rw [h1, h2]

variable {P c₀ : ℝ}

lemma conjOp_sandOp (hP : 0 < P) (s : ℝ → ℝ) (hs : Measurable s) {Ks : ℝ} (hKs0 : 0 ≤ Ks)
    (hKs : ∀ x, |s x| ≤ Ks) (A : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) :
    conjOp (affU (a := a) (c₀ := c₀) hP) (sandOp s hs hKs0 hKs A) =
      sandOp (fun η => s (xIn P c₀ η)) (hs.comp measurable_xIn) hKs0 (fun η => hKs _)
        (conjOp (affU (a := a) (c₀ := c₀) hP) A) := by
  unfold sandOp
  rw [conjOp_comp, conjOp_comp, conjOp_mulOp]

lemma indOne_preimage_etaIn (hP : 0 < P) (J : Set ℝ) :
    (fun η => indOne (etaIn P c₀ ⁻¹' J) (xIn P c₀ η)) = indOne J := by
  funext η
  unfold indOne
  by_cases h : η ∈ J
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show xIn P c₀ η ∈ etaIn P c₀ ⁻¹' J by
      rw [mem_preimage, etaIn_xIn hP]; exact h)]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show xIn P c₀ η ∉ etaIn P c₀ ⁻¹' J by
      rw [mem_preimage, etaIn_xIn hP]; exact h)]

/-- **The cut is transported to the cut**: `U(S - 1_χS1_χ)U⁻¹ = Š - 1_JŠ1_J` for
`χ = x(J) = η⁻¹(J)`. -/
lemma conjOp_cutOp (hP : 0 < P) (J : Set ℝ) (hJ : MeasurableSet J)
    (A : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) :
    conjOp (affU (a := a) (c₀ := c₀) hP) (cutOp (etaIn P c₀ ⁻¹' J) (measurable_etaIn hJ) A) =
      cutOp J hJ (conjOp (affU (a := a) (c₀ := c₀) hP) A) := by
  unfold cutOp
  rw [conjOp_sub, conjOp_comp, conjOp_comp, conjOp_mulOp]
  rw [mulOp_congr_fun (indOne_preimage_etaIn hP J) _ (indOne_measurable hJ) zero_le_one zero_le_one
    _ (abs_indOne_le J)]

/-- **Corollary `greenV4:tails`, the tail bound in the inner variable**: for any measurable
`J`, with `Š = U(M_sKM_s)U⁻¹` on `L²(D_P)` and any Hilbert basis of `L²(D_P)`,
`‖Š - 1_JŠ1_J‖_HS ≤ (2B²∫_0^∞s²∫_{(0,∞)\x(J)}s²)^{1/2}`. -/
theorem tail_hs_eta (ha : 0 < a) (hP : 0 < P)
    (𝒦 : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) (JK : ℝ → Lp ℂ 2 (ouMeasure a))
    (h𝒦 : ∀ g, ContinuousLinearMap.adjoint 𝒦 g ∈ formDomain ha)
    (hJK : ∀ y, 0 ≤ y → ∀ g, conjRep ha (ContinuousLinearMap.adjoint 𝒦 g) y = inner ℂ (JK y) g)
    (hJKf : ∀ y, 0 ≤ y → JK y ∈ formDomain ha)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ x y, 0 ≤ x → 0 ≤ y → ‖conjRep ha (JK y) x‖ ≤ B)
    (s : ℝ → ℝ) (hs : Measurable s) (hs0 : ∀ x, 0 ≤ s x) {Ks : ℝ} (hKs0 : 0 ≤ Ks)
    (hKs : ∀ x, |s x| ≤ Ks) (hsI : IntegrableOn (fun x => s x ^ 2) (Ioi 0))
    (J : Set ℝ) (hJ : MeasurableSet J) {ι : Type*}
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (volume.restrict (Ioi (c₀ - P))))) :
    BasisTrace.IsHS b (cutOp J hJ (conjOp (affU (a := a) (c₀ := c₀) hP) (sandOp s hs hKs0 hKs 𝒦))) ∧
    BasisTrace.hsNorm b
        (cutOp J hJ (conjOp (affU (a := a) (c₀ := c₀) hP) (sandOp s hs hKs0 hKs 𝒦))) ≤
      √(2 * B ^ 2 * (∫ x in Ioi 0, s x ^ 2) * (∫ x in Ioi 0 \ etaIn P c₀ ⁻¹' J, s x ^ 2)) := by
  have h := tail_hs ha 𝒦 JK h𝒦 hJK hJKf hB0 hB s hs hs0 hKs0 hKs hsI (etaIn P c₀ ⁻¹' J)
    (measurable_etaIn hJ)
  rw [← conjOp_cutOp hP J hJ]
  refine ⟨?_, ?_⟩
  · rw [isHS_indep b (hbMap (hermiteBasis ha) (affU (a := a) (c₀ := c₀) hP)), isHS_conjOp]
    exact h.1
  · rw [hsNorm_indep b (hbMap (hermiteBasis ha) (affU (a := a) (c₀ := c₀) hP)), hsNorm_conjOp]
    exact h.2

/-- `∫_0^∞F = P⁻¹∫_{D_P}F(x(η))dη`. -/
lemma integral_Ioi_xIn (hP : 0 < P) (F : ℝ → ℂ) :
    ∫ t in Ioi 0, F t = (P : ℂ)⁻¹ * ∫ η in Ioi (c₀ - P), F (xIn P c₀ η) := by
  have h := integral_image_eq_integral_abs_deriv_smul (s := Ioi 0) (f := etaIn P c₀)
    (f' := fun _ => P) measurableSet_Ioi (fun x _ => (hasDerivAt_etaIn x).hasDerivWithinAt)
    (etaIn_injective hP).injOn (fun η => F (xIn P c₀ η))
  rw [etaIn_image hP] at h
  rw [h]
  simp only [abs_of_pos hP, xIn_etaIn hP]
  rw [integral_smul, Complex.real_smul, ← mul_assoc,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hP.ne'), one_mul]

lemma sqrt_ouW_div (hP : 0 < P) (x : ℝ) :
    √(ouW a x / P) = Real.exp (-(a * x ^ 2) / 4) / √P := by
  rw [Real.sqrt_div (ouW_pos a x).le, ouW, ← Real.exp_half]
  congr 2; ring

/-- **The kernel identity `greenV4:inner-kernel`** (column form): the adjoint of
`Š = U(M_sKM_s)U⁻¹` acts by `(Š*g)(η') = ∫_{D_P}\overline{Š(η, η')}g(η)dη` with
`Š(η, η') = s(x)K̂(x, y)s(y)/P`, `x = x(η)`, `y = x(η')`, `K̂(x, y)` the conjugated kernel. -/
theorem eta_kernel (ha : 0 < a) (hP : 0 < P)
    (𝒦 : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) (JK : ℝ → Lp ℂ 2 (ouMeasure a))
    (h𝒦 : ∀ g, ContinuousLinearMap.adjoint 𝒦 g ∈ formDomain ha)
    (hJK : ∀ y, 0 ≤ y → ∀ g, conjRep ha (ContinuousLinearMap.adjoint 𝒦 g) y = inner ℂ (JK y) g)
    (hJKf : ∀ y, 0 ≤ y → JK y ∈ formDomain ha)
    (s : ℝ → ℝ) (hs : Measurable s) {Ks : ℝ} (hKs0 : 0 ≤ Ks) (hKs : ∀ x, |s x| ≤ Ks)
    (g : Lp ℂ 2 (volume.restrict (Ioi (c₀ - P)))) :
    ∀ᵐ η' ∂(volume.restrict (Ioi (c₀ - P))),
      (ContinuousLinearMap.adjoint (conjOp (affU (a := a) (c₀ := c₀) hP) (sandOp s hs hKs0 hKs 𝒦))
          g : ℝ → ℂ) η' =
        ∫ η in Ioi (c₀ - P), conj (((s (xIn P c₀ η) * s (xIn P c₀ η') / P : ℝ) : ℂ) *
          conjRep ha (JK (xIn P c₀ η')) (xIn P c₀ η)) * (g : ℝ → ℂ) η := by
  set U := affU (a := a) (c₀ := c₀) hP with hUdef
  set Ms := mulOp (μ := ouMeasure a) s hs hKs0 hKs with hMsdef
  have hMsA : ContinuousLinearMap.adjoint Ms = Ms := adjoint_mulOp' s hs hKs0 hKs
  have hadj : ContinuousLinearMap.adjoint (conjOp U (sandOp s hs hKs0 hKs 𝒦)) g =
      U (Ms (ContinuousLinearMap.adjoint 𝒦 (Ms (U.symm g)))) := by
    rw [adjoint_conjOp, conjOp_apply]
    unfold sandOp
    simp only [ContinuousLinearMap.adjoint_comp, ← hMsdef, hMsA, ContinuousLinearMap.comp_apply]
  rw [hadj]
  set f := U.symm g with hfdef
  set h := Ms f with hhdef
  set k := ContinuousLinearMap.adjoint 𝒦 h with hkdef
  have hk : k ∈ formDomain ha := h𝒦 h
  obtain ⟨-, hkrep, -⟩ := ouRep_spec ha hk
  have e1 := affU_ae (c₀ := c₀) hP (Ms k)
  have e2 := ae_comp_xIn (c₀ := c₀) hP (mulOp_ae (μ := ouMeasure a) s hs hKs0 hKs k)
  have e3 := ae_comp_xIn (c₀ := c₀) hP hkrep
  have e4 : ∀ᵐ η ∂(volume.restrict (Ioi (c₀ - P))), η ∈ Ioi (c₀ - P) :=
    ae_restrict_mem measurableSet_Ioi
  -- the representative of `h = s·U⁻¹g` on `(0, ∞)`
  have e5 : ∀ᵐ t ∂(volume.restrict (Ioi 0)), (h : ℝ → ℂ) t = (s t : ℂ) * vAff P c₀ a g t := by
    refine ae_restrict_of_ae_ouMeasure (a := a) ?_
    filter_upwards [mulOp_ae (μ := ouMeasure a) s hs hKs0 hKs f,
      affU_symm_ae (a := a) (c₀ := c₀) hP g] with t ht1 ht2
    rw [hhdef, ht1, hfdef, ht2]
  filter_upwards [e1, e2, e3, e4] with η' h1 h2 h3 h4
  have hx'0 : 0 ≤ xIn P c₀ η' := ((xIn_pos_iff hP).mpr h4).le
  set x' := xIn P c₀ η' with hx'def
  rw [h1]
  unfold uAff
  rw [← hx'def, h2]
  rw [h3]
  -- `ouRep k(x') = e^{ax'²/4}·conjRep k(x')`
  have hrep : ouRep ha k x' = (Real.exp (a * x' ^ 2 / 4) : ℂ) * conjRep ha k x' := by
    unfold conjRep
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
      show a * x' ^ 2 / 4 + -(a * x' ^ 2) / 4 = 0 by ring, Real.exp_zero, Complex.ofReal_one,
      one_mul]
  rw [hrep, hJK _ hx'0 h, inner_eq_integral_conjRep ha (hJKf _ hx'0) h]
  -- substitute `h` and simplify the integrand
  have hint : ∫ t in Ioi 0, conj (conjRep ha (JK x') t) *
      ((Real.exp (-(a * t ^ 2) / 4) : ℂ) * (h : ℝ → ℂ) t) =
      ∫ t in Ioi 0, (√P : ℂ) * (conj (conjRep ha (JK x') t) * (s t : ℂ) *
        (g : ℝ → ℂ) (etaIn P c₀ t)) := by
    refine integral_congr_ae ?_
    filter_upwards [e5] with t ht
    rw [ht]
    unfold vAff
    rw [sqrt_ouW_div hP t]
    have hE : (Real.exp (-(a * t ^ 2) / 4) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    have hS : (√P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hP).ne'
    push_cast
    field_simp
  rw [hint, integral_const_mul, integral_Ioi_xIn (c₀ := c₀) hP]
  -- the integrand after the change of variables
  have hcv : ∀ η, conj (conjRep ha (JK x') (xIn P c₀ η)) * (s (xIn P c₀ η) : ℂ) *
      (g : ℝ → ℂ) (etaIn P c₀ (xIn P c₀ η)) =
      (P : ℂ) * (s x' : ℂ)⁻¹ * (conj (((s (xIn P c₀ η) * s x' / P : ℝ) : ℂ) *
        conjRep ha (JK x') (xIn P c₀ η)) * (g : ℝ → ℂ) η) ∨ s x' = 0 := by
    intro η
    by_cases hs0 : s x' = 0
    · exact Or.inr hs0
    left
    rw [etaIn_xIn hP, map_mul, Complex.conj_ofReal]
    have hP' : (P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP.ne'
    have hs' : (s x' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0
    push_cast
    field_simp
  by_cases hs0 : s x' = 0
  · rw [hs0]
    simp
  · have hcv' : ∀ η, conj (conjRep ha (JK x') (xIn P c₀ η)) * (s (xIn P c₀ η) : ℂ) *
        (g : ℝ → ℂ) (etaIn P c₀ (xIn P c₀ η)) =
        (P : ℂ) * (s x' : ℂ)⁻¹ * (conj (((s (xIn P c₀ η) * s x' / P : ℝ) : ℂ) *
          conjRep ha (JK x') (xIn P c₀ η)) * (g : ℝ → ℂ) η) := fun η =>
      (hcv η).resolve_right hs0
    simp_rw [hcv']
    rw [integral_const_mul]
    rw [sqrt_ouW_div hP x']
    have hE : (Real.exp (-(a * x' ^ 2) / 4) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    have hS : (√P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hP).ne'
    have hP' : (P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP.ne'
    have hs' : (s x' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0
    push_cast
    field_simp
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]

end EtaPicture


section BracketEta

variable {a : ℝ} {ha : 0 < a} {ν : ℝ} {hν1 : 1 / 2 ≤ ν} {hν2 : ν ≤ 1} {V : ℝ → ℝ}
  {hV : Measurable V} {K : ℝ} {hK0 : 0 ≤ K} {hK : ∀ x, |V x| ≤ K} {μ : ℝ}

set_option maxHeartbeats 8000000 in
/-- **Corollary `greenV4:tails`** (as stated, for any weight `s = √r`): on `greenV4:region`, the
conjugate `Š = U(M_s𝒦_zM_s)U⁻¹` on `L²(D_P)` of the scalar bracket `𝒦_z = Γ_z(I - EΦ_z)`
has the kernel `Š(η, η') = s(x)K̂_z(x, y)s(y)/P` (`x = x(η)`, `y = x(η')`, column form), with
`¦K̂_z¦ ≤ B = 6R^{-1/2} + 22‖E‖_∞R^{-3/2}`, and for every measurable `J` and every Hilbert basis
of `L²(D_P)`, `Š - 1_JŠ1_J` is Hilbert–Schmidt with
`‖Š - 1_JŠ1_J‖²_HS ≤ 2B²(∫_0^∞s²)(∫_{(0, ∞) \ x(J)}s²)`. -/
theorem greenV4_tails_eta (hVμ : ∀ x, V x ≤ μ) (hμa : μ ≤ a) {c : ℝ} (hc : 0 ≤ c) {z : ℂ}
    (hzre : -(c * a) ≤ z.re) (hzR : (4 * c + 3) * a ≤ ‖z‖)
    (Φ : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
    (hm : ∀ g, Φ g ∈ ouDomain ha)
    (hΦ : ∀ g, z • Φ g - commonOp ha hν1 hν2 V hV hK0 hK ⟨Φ g, hm g⟩ = g) (E : ℝ → ℝ)
    (hE : Measurable E) {KE : ℝ} (hKE0 : 0 ≤ KE) (hKE : ∀ x, |E x| ≤ KE)
    (s : ℝ → ℝ) (hs : Measurable s) (hs0 : ∀ x, 0 ≤ s x) {Ks : ℝ} (hKs0 : 0 ≤ Ks)
    (hKs : ∀ x, |s x| ≤ Ks) (hsI : IntegrableOn (fun x => s x ^ 2) (Ioi 0)) {P c₀ : ℝ}
    (hP : 0 < P) :
    ∃ JK : ℝ → Lp ℂ 2 (ouMeasure a),
      (∀ y, 0 ≤ y → JK y ∈ formDomain ha ∧ ∀ g, conjRep ha (ContinuousLinearMap.adjoint
        (freeResolventW ha ⟨c, hc, hzre, hzR⟩ - (freeResolventW ha ⟨c, hc, hzre, hzR⟩).comp
          ((mulOp E hE hKE0 hKE).comp Φ)) g) y = inner ℂ (JK y) g) ∧
      (∀ x y, 0 ≤ x → 0 ≤ y →
        ‖conjRep ha (JK y) x‖ ≤ 6 / √‖z‖ + 22 * KE / (‖z‖ * √‖z‖)) ∧
      (∀ g : Lp ℂ 2 (volume.restrict (Ioi (c₀ - P))),
        ∀ᵐ η' ∂(volume.restrict (Ioi (c₀ - P))),
        (ContinuousLinearMap.adjoint (conjOp (affU (a := a) (c₀ := c₀) hP)
          (sandOp s hs hKs0 hKs (freeResolventW ha ⟨c, hc, hzre, hzR⟩ -
            (freeResolventW ha ⟨c, hc, hzre, hzR⟩).comp ((mulOp E hE hKE0 hKE).comp Φ)))) g :
              ℝ → ℂ) η' =
          ∫ η in Ioi (c₀ - P), conj (((s (xIn P c₀ η) * s (xIn P c₀ η') / P : ℝ) : ℂ) *
            conjRep ha (JK (xIn P c₀ η')) (xIn P c₀ η)) * (g : ℝ → ℂ) η) ∧
      ∀ (J : Set ℝ) (hJ : MeasurableSet J) {ι : Type*}
        (b : HilbertBasis ι ℂ (Lp ℂ 2 (volume.restrict (Ioi (c₀ - P))))),
        BasisTrace.IsHS b (cutOp J hJ (conjOp (affU (a := a) (c₀ := c₀) hP)
          (sandOp s hs hKs0 hKs (freeResolventW ha ⟨c, hc, hzre, hzR⟩ -
            (freeResolventW ha ⟨c, hc, hzre, hzR⟩).comp ((mulOp E hE hKE0 hKE).comp Φ))))) ∧
        BasisTrace.hsNorm b (cutOp J hJ (conjOp (affU (a := a) (c₀ := c₀) hP)
          (sandOp s hs hKs0 hKs (freeResolventW ha ⟨c, hc, hzre, hzR⟩ -
            (freeResolventW ha ⟨c, hc, hzre, hzR⟩).comp ((mulOp E hE hKE0 hKE).comp Φ))))) ≤
        √(2 * (6 / √‖z‖ + 22 * KE / (‖z‖ * √‖z‖)) ^ 2 * (∫ x in Ioi 0, s x ^ 2) *
          (∫ x in Ioi 0 \ etaIn P c₀ ⁻¹' J, s x ^ 2)) := by
  set hw : WideZ a z := ⟨c, hc, hzre, hzR⟩ with hwdef
  set Γ := freeResolventW ha hw with hΓdef
  set M := mulOp (μ := ouMeasure a) E hE hKE0 hKE with hMdef
  obtain ⟨JK, JΓ, JΦ, hJK, -, -, hpts⟩ := greenV4_bracket_wide (hν1 := hν1) (hν2 := hν2)
    (hV := hV) (hK0 := hK0) (hK := hK) hVμ hμa hc hzre hzR Φ hm hΦ E hE hKE0 hKE
  obtain ⟨hΦadj, -, -⟩ := green_adjoint_dual (hν1 := hν1) (hν2 := hν2) (hV := hV) (hK0 := hK0)
    (hK := hK) hVμ hμa hc hzre hzR Φ hm hΦ
  have hΓadj : ∀ g, ContinuousLinearMap.adjoint Γ g ∈ ouDomain ha := by
    intro g; rw [hΓdef, adjoint_freeResolventW]; exact freeResolventW_mem_ouDomain ha _ g
  have hadj : ∀ g, ContinuousLinearMap.adjoint (Γ - Γ.comp (M.comp Φ)) g =
      ContinuousLinearMap.adjoint Γ g -
        ContinuousLinearMap.adjoint Φ (M (ContinuousLinearMap.adjoint Γ g)) := by
    intro g
    refine ext_inner_left ℂ fun w => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, inner_sub_right,
      ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, inner_sub_left, ← ContinuousLinearMap.adjoint_inner_right Γ,
      ← ContinuousLinearMap.adjoint_inner_right Γ, hMdef, ← inner_mulOp]
  have h𝒦 : ∀ g, ContinuousLinearMap.adjoint (Γ - Γ.comp (M.comp Φ)) g ∈ formDomain ha := by
    intro g
    rw [hadj]
    exact mem_formDomain_of_ouDomain ha
      ⟨_, (ouDomain ha).sub_mem (hΓadj g) (hΦadj (M (ContinuousLinearMap.adjoint Γ g)))⟩
  have hB0 : 0 ≤ 6 / √‖z‖ + 22 * KE / (‖z‖ * √‖z‖) := by positivity
  refine ⟨JK, hJK, fun x y hx hy => (hpts x y hx hy).2.2.1, fun g => ?_, fun J hJ ι b => ?_⟩
  · exact eta_kernel ha hP (Γ - Γ.comp (M.comp Φ)) JK h𝒦 (fun y hy => (hJK y hy).2)
      (fun y hy => (hJK y hy).1) s hs hKs0 hKs g
  · exact tail_hs_eta ha hP (Γ - Γ.comp (M.comp Φ)) JK h𝒦 (fun y hy => (hJK y hy).2)
      (fun y hy => (hJK y hy).1) hB0 (fun x y hx hy => (hpts x y hx hy).2.2.1) s hs hs0 hKs0 hKs
      hsI J hJ b

end BracketEta

end ThermoBlowup
