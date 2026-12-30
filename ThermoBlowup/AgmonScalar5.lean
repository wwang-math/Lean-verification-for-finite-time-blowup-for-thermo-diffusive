/-
# Task B, part 5: the odd Hermite basis, the adjoint weighted estimate and the weighted columns
(milestone M4, columns)

* `oddBasis`: the normalized derivatives `eₖ = h'_{k+1}/√(2a(k+1))` of the even Hermite functions
  form a Hilbert basis of `𝓗 = L²((0, ∞), m dx)` (orthonormality from `integral_hermDeriv_mul`,
  completeness from the odd moments and `gauss_even_poly_complete`).
* `Nice.mem_formDomain`: a nice function lies in the form domain with
  `formNormSq = ∫m|f'|²` (Parseval in the odd basis and `Nice.hermite_ibp`), and its continuous
  representative is itself; its Hermite truncations converge in the form norm
  (`Nice.tendsto_dSum`).
* `adjoint_weak`: if `w` is in the domain and `⟨(z - T)u, w⟩ = ⟨u, g⟩` for all `u` in the domain
  (`w = Φ_z*g`), then the weak equation holds for every nice test function.
* `weightedBounds_adj` (M2 for the adjoint): the adjoint inverse has the weighted energy bounds
  (Agmon's argument with the test function `e^{2φ}ŵ`; the commutator has the same bound).
* `weighted_col` (**M4, columns**): the kernel columns `j_{y₀}` (`√m(y₀)(Φ_z*g)^(y₀) = ⟨j_{y₀}, g⟩`,
  `Φ̂_z(·, y₀) = √m j_{y₀}` a.e.) satisfy `(∫e^{2c√R|x - y₀|}|j_{y₀}(x)|²m)² ≤ 2²⁴/R³`, `c = 1/65`.
-/
import ThermoBlowup.AgmonScalar4

open Complex Metric Set MeasureTheory Filter Topology Polynomial
open scoped Real ComplexConjugate

namespace ThermoBlowup.AgmonScalar

/-! ### The odd Hermite basis -/

section Odd

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- `eₖ = h'_{k+1}/√(2a(k+1))`. -/
noncomputable def oddFun (a : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  (√(2 * a * ((k : ℝ) + 1)))⁻¹ * hermDeriv a (k + 1) x

lemma oddFun_cont (a : ℝ) (k : ℕ) : Continuous (oddFun a k) :=
  continuous_const.mul (continuous_hermDeriv a (k + 1))

lemma memLp_oddFun (ha : 0 < a) (k : ℕ) :
    MemLp (fun x => (oddFun a k x : ℂ)) 2 (ouMeasure a) :=
  ((memLp_hermDeriv_real ha (k + 1)).const_mul _).ofReal

/-- The odd functions in `𝓗`. -/
noncomputable def oddLp (ha : 0 < a) (k : ℕ) : 𝓗 := (memLp_oddFun ha k).toLp _

lemma sqrt_two_a_pos (ha : 0 < a) (k : ℕ) : 0 < √(2 * a * ((k : ℝ) + 1)) :=
  Real.sqrt_pos.mpr (by positivity)

/-- **Orthonormality of `eₖ`.** -/
theorem orthonormal_oddLp (ha : 0 < a) : Orthonormal ℂ (oddLp ha) := by
  rw [orthonormal_iff_ite]
  intro j k
  rw [L2.inner_def]
  have e : ∫ x, inner ℂ ((oddLp ha j : ℝ → ℂ) x) ((oddLp ha k : ℝ → ℂ) x) ∂(ouMeasure a) =
      ∫ x, ((oddFun a j x * oddFun a k x : ℝ) : ℂ) ∂(ouMeasure a) := by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_oddFun ha j).coeFn_toLp, (memLp_oddFun ha k).coeFn_toLp] with x h1 h2
    simp only [oddLp] at h1 h2 ⊢
    rw [h1, h2, RCLike.inner_apply, Complex.conj_ofReal]; push_cast; ring
  rw [e, integral_complex_ofReal, integral_ouMeasure_real]
  have hj := sqrt_two_a_pos ha j
  have hk := sqrt_two_a_pos ha k
  have e2 : ∫ x in Ioi 0, ouW a x * (oddFun a j x * oddFun a k x) =
      (√(2 * a * ((j : ℝ) + 1)))⁻¹ * (√(2 * a * ((k : ℝ) + 1)))⁻¹ *
        ∫ x in Ioi 0, ouW a x * (hermDeriv a (j + 1) x * hermDeriv a (k + 1) x) := by
    rw [← integral_const_mul]; congr 1; funext x; simp only [oddFun]; ring
  rw [e2, integral_hermDeriv_mul ha]
  by_cases hjk : j = k
  · subst hjk
    rw [ite_eq_left rfl, ite_eq_left rfl]
    set s := √(2 * a * ((j : ℝ) + 1)) with hsdef
    have hs : s * s = 2 * a * ((j : ℝ) + 1) := Real.mul_self_sqrt (by positivity)
    have hne : s ≠ 0 := (sqrt_two_a_pos ha j).ne'
    have e3 : s⁻¹ * s⁻¹ * (2 * a * ((j + 1 : ℕ) : ℝ)) = 1 := by
      push_cast
      rw [← hs]
      field_simp
    rw [e3, Complex.ofReal_one]
  · have h1 : ¬(j + 1 = k + 1) := by omega
    rw [ite_eq_right h1, ite_eq_right hjk, mul_zero, Complex.ofReal_zero]

/-- A real `G ∈ L²(m)` orthogonal to every `h'_{k+1}` vanishes a.e. (the odd moments vanish, and
`xG(x)e^{-ax²/4}` is orthogonal to all even monomials in the weight `e^{-ax²/4}`). -/
theorem real_eq_zero_of_orth_odd (ha : 0 < a) {G : ℝ → ℝ} (hGm : Measurable G)
    (hG2 : Integrable (fun x => G x ^ 2) (ouMeasure a))
    (horth : ∀ k, ∫ x, G x * hermDeriv a (k + 1) x ∂(ouMeasure a) = 0) :
    G =ᵐ[ouMeasure a] 0 := by
  have hG2' : IntegrableOn (fun x => G x ^ 2 * Real.exp (-(a * x ^ 2 / 2))) (Ioi 0) := by
    refine (integrableOn_ouW_mul ha hG2).congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [ouW]; ring
  have hsa : 0 < √a := Real.sqrt_pos.mpr ha
  -- orthogonality to the odd Hermite polynomials
  have horth' : ∀ n : ℕ, ∫ x in Ioi 0, G x * aeval (√a * x) (hermite (2 * n + 1)) *
      Real.exp (-(a * x ^ 2 / 2)) = 0 := by
    intro n
    have h := horth n
    rw [integral_ouMeasure_real] at h
    have hc := hermC_pos ha (n + 1)
    have e : ∀ x, G x * aeval (√a * x) (hermite (2 * n + 1)) * Real.exp (-(a * x ^ 2 / 2)) =
        hermC a (n + 1) / (√a * (2 * (n : ℝ) + 2)) *
          (ouW a x * (G x * hermDeriv a (n + 1) x)) := by
      intro x
      have hd := hermite_deriv_eval (2 * n + 1) (√a * x)
      simp only [hermDeriv, ouW]
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, hd]
      push_cast
      field_simp
      ring
    simp_rw [e]
    rw [integral_const_mul, h, mul_zero]
  set I : ℕ → ℝ := fun j => ∫ x in Ioi 0, G x * (√a * x) ^ j * Real.exp (-(a * x ^ 2 / 2))
    with hI
  have hint := integrableOn_f_pow_gauss ha hGm hG2'
  have hexp : ∀ n : ℕ, ∫ x in Ioi 0, G x * aeval (√a * x) (hermite (2 * n + 1)) *
      Real.exp (-(a * x ^ 2 / 2)) =
      ∑ i ∈ Finset.range (2 * n + 1 + 1), ((hermite (2 * n + 1)).coeff i : ℝ) * I i := by
    intro n
    have e : ∀ x, G x * aeval (√a * x) (hermite (2 * n + 1)) * Real.exp (-(a * x ^ 2 / 2)) =
        ∑ i ∈ Finset.range (2 * n + 1 + 1), ((hermite (2 * n + 1)).coeff i : ℝ) *
          (G x * (√a * x) ^ i * Real.exp (-(a * x ^ 2 / 2))) := by
      intro x
      rw [aeval_eq_sum_range, natDegree_hermite, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [zsmul_eq_mul]; ring
    simp_rw [e]
    rw [integral_finsetSum _ fun i _ => (hint i).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul]
  have hmom : ∀ n : ℕ, I (2 * n + 1) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have h0 := horth' n
      rw [hexp n, Finset.sum_range_succ, coeff_hermite_self] at h0
      have hrest : ∑ i ∈ Finset.range (2 * n + 1), ((hermite (2 * n + 1)).coeff i : ℝ) * I i = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hi' : i < 2 * n + 1 := Finset.mem_range.mp hi
        rcases Nat.even_or_odd i with hev | ⟨k, hk⟩
        · rw [coeff_hermite_of_odd_add (Odd.add_even (by exact odd_two_mul_add_one n) hev)]
          simp
        · have hkn : k < n := by omega
          rw [hk, ih k hkn, mul_zero]
      rw [hrest, zero_add] at h0
      simpa using h0
  -- the function `xG(x)e^{-ax²/4}`
  set g₂ : ℝ → ℝ := fun x => x * G x * Real.exp (-(a / 4 * x ^ 2)) with hg₂
  have hg₂m : Measurable g₂ := by
    simp only [hg₂]; exact (measurable_id.mul hGm).mul (by fun_prop)
  have hg₂2 : IntegrableOn (fun x => g₂ x ^ 2 * Real.exp (-(a / 4 * x ^ 2))) (Ioi 0) := by
    refine (hG2'.const_mul (4 / a)).mono' ?_ ?_
    · exact ((hg₂m.pow_const 2).mul (by fun_prop)).aestronglyMeasurable
    · refine ae_of_all _ fun x => ?_
      have hb : x ^ 2 * Real.exp (-(a / 4 * x ^ 2)) ≤ 4 / a := by
        have h1 := Real.add_one_le_exp (a / 4 * x ^ 2)
        have h2 : 0 < Real.exp (a / 4 * x ^ 2) := Real.exp_pos _
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ h2 ha]
        nlinarith [sq_nonneg x]
      have hG0 : 0 ≤ G x ^ 2 * Real.exp (-(a * x ^ 2 / 2)) := by positivity
      have e : g₂ x ^ 2 * Real.exp (-(a / 4 * x ^ 2)) =
          (x ^ 2 * Real.exp (-(a / 4 * x ^ 2))) * (G x ^ 2 * Real.exp (-(a * x ^ 2 / 2))) := by
        simp only [hg₂]
        rw [mul_pow, mul_pow, ← Real.exp_nat_mul]
        rw [show x ^ 2 * G x ^ 2 * Real.exp (((2 : ℕ) : ℝ) * -(a / 4 * x ^ 2)) *
          Real.exp (-(a / 4 * x ^ 2)) = x ^ 2 * Real.exp (-(a / 4 * x ^ 2)) *
            (G x ^ 2 * (Real.exp (((2 : ℕ) : ℝ) * -(a / 4 * x ^ 2)))) by ring]
        congr 2
        push_cast; ring_nf
      rw [Real.norm_eq_abs, e, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right hb hG0
  have hg₂orth : ∀ n : ℕ, ∫ x in Ioi 0, g₂ x * x ^ (2 * n) * Real.exp (-(a / 4 * x ^ 2)) = 0 := by
    intro n
    have h1 := hmom n
    have e : ∀ x, G x * (√a * x) ^ (2 * n + 1) * Real.exp (-(a * x ^ 2 / 2)) =
        √a ^ (2 * n + 1) * (g₂ x * x ^ (2 * n) * Real.exp (-(a / 4 * x ^ 2))) := by
      intro x
      simp only [hg₂]
      have hexp : Real.exp (-(a * x ^ 2 / 2)) =
          Real.exp (-(a / 4 * x ^ 2)) * Real.exp (-(a / 4 * x ^ 2)) := by
        rw [← Real.exp_add]; ring_nf
      rw [hexp, mul_pow]
      ring
    simp only [hI] at h1
    simp_rw [e] at h1
    rw [integral_const_mul] at h1
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact absurd h2 (pow_ne_zero _ hsa.ne')
    · exact h2
  have hz := gauss_even_poly_complete (c := a / 4) (by positivity) hg₂m hg₂2 hg₂orth
  have hz' : ∀ᵐ x ∂(volume.restrict (Ioi 0)), G x = 0 := by
    filter_upwards [hz, ae_restrict_mem measurableSet_Ioi] with x hx hxpos
    simp only [hg₂] at hx
    have hx0 : (x : ℝ) ≠ 0 := (mem_Ioi.mp hxpos).ne'
    have he : Real.exp (-(a / 4 * x ^ 2)) ≠ 0 := (Real.exp_pos _).ne'
    rcases mul_eq_zero.mp hx with h | h
    · rcases mul_eq_zero.mp h with h' | h'
      · exact absurd h' hx0
      · exact h'
    · exact absurd h he
  exact (ouMeasure_ac' a).ae_le hz'

/-- **Completeness of the odd functions** `eₖ` in `𝓗`. -/
theorem oddLp_orthogonal_eq_bot (ha : 0 < a) :
    (Submodule.span ℂ (Set.range (oddLp ha)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  have horth : ∀ k, inner ℂ (oddLp ha k) f = 0 := fun k =>
    Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self k)) hf
  set F : ℝ → ℂ := (Lp.aestronglyMeasurable f).mk (f : ℝ → ℂ) with hFdef
  have hFm : StronglyMeasurable F := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk
  have hfF : (f : ℝ → ℂ) =ᵐ[ouMeasure a] F := (Lp.aestronglyMeasurable f).ae_eq_mk
  have hFL : MemLp F 2 (ouMeasure a) := (Lp.memLp f).ae_eq hfF
  have hF2 : Integrable (fun x => ‖F x‖ ^ 2) (ouMeasure a) :=
    (memLp_two_iff_integrable_sq_norm hFm.aestronglyMeasurable).mp hFL
  have hcoef : ∀ k : ℕ, (√(2 * a * ((k : ℝ) + 1)))⁻¹ *
      ∫ x, F x * (hermDeriv a (k + 1) x : ℂ) ∂(ouMeasure a) = 0 := by
    intro k
    have h := horth k
    rw [L2.inner_def] at h
    rw [← h, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_oddFun ha k).coeFn_toLp, hfF] with x hx1 hx2
    simp only [oddLp] at hx1 ⊢
    rw [hx1, ← hx2, RCLike.inner_apply, Complex.conj_ofReal, oddFun]; push_cast; ring
  have hint : ∀ k, ∫ x, F x * (hermDeriv a (k + 1) x : ℂ) ∂(ouMeasure a) = 0 := by
    intro k
    have h := hcoef k
    rcases mul_eq_zero.mp h with h1 | h1
    · exact absurd h1 (by
        rw [Complex.ofReal_inv, inv_eq_zero, Complex.ofReal_eq_zero]
        exact (sqrt_two_a_pos ha k).ne')
    · exact h1
  have hFh : ∀ k, Integrable (fun x => F x * (hermDeriv a (k + 1) x : ℂ)) (ouMeasure a) :=
    fun k => hFL.integrable_mul ((memLp_hermDeriv_real ha (k + 1)).ofReal (K := ℂ))
  have hre : (fun x => (F x).re) =ᵐ[ouMeasure a] 0 := by
    refine real_eq_zero_of_orth_odd ha (Complex.measurable_re.comp hFm.measurable) ?_ ?_
    · refine hF2.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 := Complex.abs_re_le_norm (F x)
      have h2 : |(F x).re| ^ 2 ≤ ‖F x‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rwa [sq_abs] at h2
    · intro k
      have h2 : ∫ x, (F x * (hermDeriv a (k + 1) x : ℂ)).re ∂(ouMeasure a) =
          (∫ x, F x * (hermDeriv a (k + 1) x : ℂ) ∂(ouMeasure a)).re := integral_re (hFh k)
      rw [hint k] at h2
      simpa using h2
  have him : (fun x => (F x).im) =ᵐ[ouMeasure a] 0 := by
    refine real_eq_zero_of_orth_odd ha (Complex.measurable_im.comp hFm.measurable) ?_ ?_
    · refine hF2.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 := Complex.abs_im_le_norm (F x)
      have h2 : |(F x).im| ^ 2 ≤ ‖F x‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rwa [sq_abs] at h2
    · intro k
      have h2 : ∫ x, (F x * (hermDeriv a (k + 1) x : ℂ)).im ∂(ouMeasure a) =
          (∫ x, F x * (hermDeriv a (k + 1) x : ℂ) ∂(ouMeasure a)).im := integral_im (hFh k)
      rw [hint k] at h2
      simpa using h2
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [hfF, hre, him] with x hx hx1 hx2
  rw [hx]
  exact Complex.ext hx1 hx2

/-- **The odd Hermite Hilbert basis** `(h'_{k+1}/√(2a(k+1)))` of `𝓗`. -/
noncomputable def oddBasis (ha : 0 < a) : HilbertBasis ℕ ℂ 𝓗 :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_oddLp ha) (oddLp_orthogonal_eq_bot ha)

lemma oddBasis_apply (ha : 0 < a) (k : ℕ) :
    (oddBasis ha k : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (oddFun a k x : ℂ) := by
  rw [oddBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact (memLp_oddFun ha k).coeFn_toLp

end Odd

/-! ### Nice functions in the form domain -/

section NiceForm

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- Finite sums in the odd basis are represented by the function sums. -/
lemma coeFn_odd_sum (ha : 0 < a) (d : ℕ → ℂ) (N : ℕ) :
    ((∑ k ∈ Finset.range N, d k • oddBasis ha k : 𝓗) : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun x => ∑ k ∈ Finset.range N, d k * (oddFun a k x : ℂ) := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact Lp.coeFn_zero _ _ _
  | succ N ih =>
    simp only [Finset.sum_range_succ]
    filter_upwards [Lp.coeFn_add (∑ k ∈ Finset.range N, d k • oddBasis ha k)
        (d N • oddBasis ha N), Lp.coeFn_smul (d N) (oddBasis ha N : 𝓗), ih,
      oddBasis_apply ha N] with x h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, smul_eq_mul]

namespace Nice

variable {f f' : ℝ → ℂ}

/-- The Hermite coefficients of a nice function: `cₙ = ∫m f hₙ`. -/
lemma repr_eq (ha : 0 < a) (hf : Nice a f f') (n : ℕ) :
    ((hermiteBasis ha).repr (hf.memL.toLp f) : ℕ → ℂ) n =
      ∫ x, f x * (hermFun a n x : ℂ) ∂(ouMeasure a) := by
  rw [HilbertBasis.repr_apply_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hermiteBasis_apply ha n, hf.memL.coeFn_toLp] with x h1 h2
  rw [h1, h2, RCLike.inner_apply, Complex.conj_ofReal]

/-- The odd coefficients of `f'`: `⟨eₖ, f'⟩ = √(2a(k+1))c_{k+1}`. -/
lemma oddRepr_eq (ha : 0 < a) (hf : Nice a f f') (k : ℕ) :
    ((oddBasis ha).repr (hf.memD.toLp f') : ℕ → ℂ) k =
      (√(2 * a * ((k : ℝ) + 1)) : ℂ) * ((hermiteBasis ha).repr (hf.memL.toLp f) : ℕ → ℂ) (k + 1) := by
  rw [HilbertBasis.repr_apply_apply, L2.inner_def, repr_eq ha hf]
  have e : ∫ x, inner ℂ ((oddBasis ha k : 𝓗) x) ((hf.memD.toLp f' : 𝓗) x) ∂(ouMeasure a) =
      (((√(2 * a * ((k : ℝ) + 1)))⁻¹ : ℝ) : ℂ) *
        ∫ x, f' x * (hermDeriv a (k + 1) x : ℂ) ∂(ouMeasure a) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [oddBasis_apply ha k, hf.memD.coeFn_toLp] with x h1 h2
    rw [h1, h2, RCLike.inner_apply, Complex.conj_ofReal, oddFun]; push_cast; ring
  rw [e, hf.hermite_ibp ha (k + 1)]
  have hs := sqrt_two_a_pos ha k
  have hs2 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 * a * ((k : ℝ) + 1) by positivity)
  have hsC : (2 * (a : ℂ) * (((k + 1 : ℕ) : ℝ) : ℂ)) = (√(2 * a * ((k : ℝ) + 1)) : ℂ) *
      (√(2 * a * ((k : ℝ) + 1)) : ℂ) := by
    rw [← Complex.ofReal_mul, hs2]; push_cast; ring
  have e2 : (2 * (a : ℂ) * ((k + 1 : ℕ) : ℂ)) = (2 * (a : ℂ) * (((k + 1 : ℕ) : ℝ) : ℂ)) := by
    push_cast; ring
  rw [e2, hsC]
  have hne : (√(2 * a * ((k : ℝ) + 1)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  push_cast
  field_simp

/-- **A nice function lies in the form domain**, with `formNormSq = ∫m|f'|²`. -/
theorem mem_formDomain (ha : 0 < a) (hf : Nice a f f') :
    hf.memL.toLp f ∈ formDomain ha ∧
      formNormSq ha (hf.memL.toLp f) = ∫ x, ‖f' x‖ ^ 2 ∂(ouMeasure a) := by
  set c := ((hermiteBasis ha).repr (hf.memL.toLp f) : ℕ → ℂ) with hc
  have hP : HasSum (fun k => ‖((oddBasis ha).repr (hf.memD.toLp f') : ℕ → ℂ) k‖ ^ 2)
      (‖hf.memD.toLp f'‖ ^ 2) := by
    have h := lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal)
      ((oddBasis ha).repr (hf.memD.toLp f'))
    rw [two_toReal] at h
    simp only [Real.rpow_two] at h
    rwa [LinearIsometryEquiv.norm_map] at h
  have e : ∀ k : ℕ, ‖((oddBasis ha).repr (hf.memD.toLp f') : ℕ → ℂ) k‖ ^ 2 =
      2 * a * ((k + 1 : ℕ) : ℝ) * ‖c (k + 1)‖ ^ 2 := by
    intro k
    rw [hf.oddRepr_eq ha k, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (sqrt_two_a_pos ha k), mul_pow, Real.sq_sqrt (by positivity)]
    push_cast; ring
  simp_rw [e] at hP
  have hP' : HasSum (fun n : ℕ => 2 * a * n * ‖c n‖ ^ 2) (‖hf.memD.toLp f'‖ ^ 2) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa using hP
  refine ⟨hP'.summable, ?_⟩
  rw [formNormSq, hP'.tsum_eq, norm_toLp_sq]

/-- The continuous representative of a nice function is the function itself on `[0, ∞)`. -/
lemma ouRep_eq (ha : 0 < a) (hf : Nice a f f') {x : ℝ} (hx : 0 ≤ x) :
    ouRep ha (hf.memL.toLp f) x = f x := by
  have hform := (hf.mem_formDomain ha).1
  obtain ⟨hc, hae, -, -⟩ := ouRep_spec ha hform
  have h1 : ouRep ha (hf.memL.toLp f) =ᵐ[ouMeasure a] f := hae.symm.trans hf.memL.coeFn_toLp
  exact eqOn_Ici_of_ae hc hf.cont ((ouMeasure_ac a).ae_le h1) x hx

/-- **The derivative partial sums of a nice function converge to `f'` in `L²(m)`**. -/
theorem tendsto_dSum (ha : 0 < a) (hf : Nice a f f') :
    Tendsto (fun N => (memLp_dSum ha ((hermiteBasis ha).repr (hf.memL.toLp f) : ℕ → ℂ)
      (Finset.range N)).toLp (dSum a ((hermiteBasis ha).repr (hf.memL.toLp f) : ℕ → ℂ)
        (Finset.range N))) atTop (𝓝 (hf.memD.toLp f')) := by
  set c := ((hermiteBasis ha).repr (hf.memL.toLp f) : ℕ → ℂ) with hc
  set d := ((oddBasis ha).repr (hf.memD.toLp f') : ℕ → ℂ) with hd
  have h := ((oddBasis ha).hasSum_repr (hf.memD.toLp f')).tendsto_sum_nat
  have e : ∀ N, (memLp_dSum ha c (Finset.range (N + 1))).toLp (dSum a c (Finset.range (N + 1))) =
      ∑ k ∈ Finset.range N, d k • oddBasis ha k := by
    intro N
    apply Lp.ext
    filter_upwards [(memLp_dSum ha c (Finset.range (N + 1))).coeFn_toLp,
      coeFn_odd_sum ha d N] with x h1 h2
    rw [h1, h2, dSum, Finset.sum_range_succ']
    simp only [hermDeriv]
    rw [show (2 * 0 : ℕ) = 0 from rfl]
    have h0 : aeval (√a * x) (derivative (hermite 0)) = 0 := by simp
    rw [h0, mul_zero, zero_div, Complex.ofReal_zero, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hd, hf.oddRepr_eq ha k, oddFun]
    have hs := sqrt_two_a_pos ha k
    have hne : (√(2 * a * ((k : ℝ) + 1)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    simp only [hermDeriv]
    push_cast
    field_simp
    rw [hc]
    ring
  rw [← tendsto_add_atTop_iff_nat 1]
  simp_rw [e]
  exact h

end Nice

end NiceForm

/-! ### The adjoint weak equation and the adjoint weighted estimate -/

section Adjoint

variable {a : ℝ} {ha : 0 < a} {ν : ℝ} {hν1 : 1 / 2 ≤ ν} {hν2 : ν ≤ 1} {V : ℝ → ℝ}
  {hV : Measurable V} {K : ℝ} {hK0 : 0 ≤ K} {hK : ∀ x, |V x| ≤ K} {μ : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)
local notation "𝐓" => commonOp ha hν1 hν2 V hV hK0 hK

/-- The class of the representative of a domain element is the element. -/
lemma toLp_ouRep (u : ouDomain ha) : (memLp_ouRep ha u).toLp (ouRep ha (u : 𝓗)) = (u : 𝓗) := by
  apply Lp.ext
  filter_upwards [(memLp_ouRep ha u).coeFn_toLp,
    (ouRep_spec ha (mem_formDomain_of_ouDomain ha u)).2.1] with x h1 h2
  rw [h1, h2]

/-- The derivative representative of a Hermite truncation is the derivative partial sum. -/
lemma ouRepD_hTrunc (u : 𝓗) (N : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ouRepD ha (hTrunc ha u N) x =
      dSum a ((hermiteBasis ha).repr u : ℕ → ℂ) (Finset.range N) x := by
  have h := tendsto_partial_sumD ha ⟨hTrunc ha u N, hTrunc_mem ha u N⟩ hx
  refine tendsto_nhds_unique h (tendsto_atTop_of_eventually_const (i₀ := N) fun M hM => ?_)
  simp only []
  simp_rw [repr_hTrunc, ite_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.range_mono hM)]
  rfl

lemma dLp_hTrunc (u : 𝓗) (N : ℕ) :
    dLp ha ⟨hTrunc ha u N, hTrunc_mem ha u N⟩ =
      (memLp_dSum ha ((hermiteBasis ha).repr u : ℕ → ℂ) (Finset.range N)).toLp
        (dSum a ((hermiteBasis ha).repr u : ℕ → ℂ) (Finset.range N)) := by
  apply Lp.ext
  filter_upwards [dLp_ae ha ⟨hTrunc ha u N, hTrunc_mem ha u N⟩,
    (memLp_dSum ha ((hermiteBasis ha).repr u : ℕ → ℂ) (Finset.range N)).coeFn_toLp,
    ae_ouMeasure_of_pos (b := a) fun x hx => ouRepD_hTrunc (ha := ha) u N hx.le] with x h1 h2 h3
  rw [h1, h2, h3]

/-- `⟨w, x∂u⟩ = ⟨xŵ, û'⟩` for domain elements. -/
lemma inner_dilOp (w u : ouDomain ha) :
    inner ℂ (w : 𝓗) (dilOp ha u) =
      inner ℂ ((ouRep_moment_L2 ha w).1.toLp fun x : ℝ => (x : ℂ) * ouRep ha (w : 𝓗) x) (dLp ha u) := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [dilOp_ae ha u, dLp_ae ha u, (ouRep_moment_L2 ha w).1.coeFn_toLp,
    (ouRep_spec ha (mem_formDomain_of_ouDomain ha w)).2.1] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

/-- **The adjoint weak equation**: if `w` is in the domain and `⟨(z - T)u, w⟩ = ⟨u, g⟩` for every
`u` in the domain (i.e. `w = Φ_z*g`), then for every nice `ψ`
`⟨ψ, g⟩ = conj(z⟨w, ψ⟩ + ν⟨ŵ', ψ'⟩ + (1 - ν)a⟨xŵ, ψ'⟩ - ⟨w, Vψ⟩)`
(through the Hermite truncations of `ψ`, which converge in the form norm). -/
theorem adjoint_weak {z : ℂ} {w : 𝓗} (hw : w ∈ ouDomain ha) {g : 𝓗}
    (hadj : ∀ u : ouDomain ha, inner ℂ (z • (u : 𝓗) - 𝐓 u) w = inner ℂ (u : 𝓗) g)
    {ψ ψ' : ℝ → ℂ} (hψ : Nice a ψ ψ') :
    inner ℂ (hψ.memL.toLp ψ) g = conj (z * inner ℂ w (hψ.memL.toLp ψ) +
      ν * inner ℂ (dLp ha ⟨w, hw⟩) (hψ.memD.toLp ψ') +
      (((1 - ν) * a : ℝ) : ℂ) * inner ℂ ((ouRep_moment_L2 ha ⟨w, hw⟩).1.toLp
        fun x : ℝ => (x : ℂ) * ouRep ha w x) (hψ.memD.toLp ψ') -
      inner ℂ w (mulOp V hV hK0 hK (hψ.memL.toLp ψ))) := by
  set Ψ := hψ.memL.toLp ψ with hΨ
  set Ψ' := hψ.memD.toLp ψ' with hΨ'
  obtain ⟨XW, hXW⟩ : ∃ XW : 𝓗,
      XW = (ouRep_moment_L2 ha (⟨w, hw⟩ : ouDomain ha)).1.toLp fun x : ℝ => (x : ℂ) * ouRep ha w x := ⟨_, rfl⟩
  rw [← hXW]
  set c := ((hermiteBasis ha).repr Ψ : ℕ → ℂ) with hc
  set ψN : ℕ → ouDomain ha := fun N => ⟨hTrunc ha Ψ N, hTrunc_mem ha Ψ N⟩ with hψN
  have hdil : ∀ N, inner ℂ w (dilOp ha (ψN N)) = inner ℂ XW (dLp ha (ψN N)) := by
    intro N
    rw [hXW]
    exact inner_dilOp (⟨w, hw⟩ : ouDomain ha) (ψN N)
  have hwrep : (nice_ouRep ha (⟨w, hw⟩ : ouDomain ha)).memL.toLp (ouRep ha ((⟨w, hw⟩ : ouDomain ha) : 𝓗)) = w := toLp_ouRep (⟨w, hw⟩ : ouDomain ha)
  -- the identity for the truncations
  have hN : ∀ N, inner ℂ ((ψN N : ouDomain ha) : 𝓗) g = conj (z * inner ℂ w (ψN N : 𝓗) +
      ν * inner ℂ (dLp ha (⟨w, hw⟩ : ouDomain ha)) (dLp ha (ψN N)) + (((1 - ν) * a : ℝ) : ℂ) * inner ℂ XW (dLp ha (ψN N)) -
      inner ℂ w (mulOp V hV hK0 hK (ψN N : 𝓗))) := by
    intro N
    rw [← hadj (ψN N), ← inner_conj_symm]
    congr 1
    have hweak := inner_commonOp_weak ha hν1 hν2 V hV hK0 hK (ψN N) (nice_ouRep ha (⟨w, hw⟩ : ouDomain ha))
    rw [hwrep] at hweak
    have hd : (nice_ouRep ha (⟨w, hw⟩ : ouDomain ha)).memD.toLp (ouRepD ha (⟨w, hw⟩ : ouDomain ha)) = dLp ha (⟨w, hw⟩ : ouDomain ha) := rfl
    rw [hd] at hweak
    rw [inner_sub_right, inner_smul_right, hweak, hdil N]
    ring
  -- the limits
  have hT : Tendsto (fun N => ((ψN N : ouDomain ha) : 𝓗)) atTop (𝓝 Ψ) :=
    ((hermiteBasis ha).hasSum_repr Ψ).tendsto_sum_nat
  have hD : Tendsto (fun N => dLp ha (ψN N)) atTop (𝓝 Ψ') := by
    have h := hψ.tendsto_dSum ha
    refine h.congr fun N => ?_
    exact (dLp_hTrunc (ha := ha) Ψ N).symm
  have hL : Tendsto (fun N => inner ℂ ((ψN N : ouDomain ha) : 𝓗) g) atTop (𝓝 (inner ℂ Ψ g)) :=
    hT.inner tendsto_const_nhds
  have hR : Tendsto (fun N => conj (z * inner ℂ w (ψN N : 𝓗) +
      ν * inner ℂ (dLp ha (⟨w, hw⟩ : ouDomain ha)) (dLp ha (ψN N)) + (((1 - ν) * a : ℝ) : ℂ) * inner ℂ XW (dLp ha (ψN N)) -
      inner ℂ w (mulOp V hV hK0 hK (ψN N : 𝓗)))) atTop
      (𝓝 (conj (z * inner ℂ w Ψ + ν * inner ℂ (dLp ha (⟨w, hw⟩ : ouDomain ha)) Ψ' +
        (((1 - ν) * a : ℝ) : ℂ) * inner ℂ XW Ψ' - inner ℂ w (mulOp V hV hK0 hK Ψ)))) := by
    have h1 : Tendsto (fun N => inner ℂ w ((ψN N : ouDomain ha) : 𝓗)) atTop
        (𝓝 (inner ℂ w Ψ)) := tendsto_const_nhds.inner hT
    have h2 : Tendsto (fun N => inner ℂ (dLp ha (⟨w, hw⟩ : ouDomain ha)) (dLp ha (ψN N))) atTop
        (𝓝 (inner ℂ (dLp ha (⟨w, hw⟩ : ouDomain ha)) Ψ')) := tendsto_const_nhds.inner hD
    have h3 : Tendsto (fun N => inner ℂ XW (dLp ha (ψN N))) atTop (𝓝 (inner ℂ XW Ψ')) :=
      tendsto_const_nhds.inner hD
    have h4 : Tendsto (fun N => inner ℂ w (mulOp V hV hK0 hK ((ψN N : ouDomain ha) : 𝓗))) atTop
        (𝓝 (inner ℂ w (mulOp V hV hK0 hK Ψ))) :=
      tendsto_const_nhds.inner (((mulOp V hV hK0 hK).continuous.tendsto Ψ).comp hT)
    exact (Complex.continuous_conj.tendsto _).comp
      ((((h1.const_mul z).add (h2.const_mul (ν : ℂ))).add
        (h3.const_mul (((1 - ν) * a : ℝ) : ℂ))).sub h4)
  exact tendsto_nhds_unique (hL.congr fun N => hN N) hR

/-- The commutator bound for the adjoint form. -/
lemma err_bound_adj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ν a L : ℝ}
    (hν0 : 0 ≤ ν) (h1ν : 0 ≤ 1 - ν) (ha : 0 ≤ a) {v d x Φv : E}
    (hΦv : ‖Φv‖ ≤ L * ‖v‖) :
    ‖(ν : ℂ) * (inner ℂ d Φv - inner ℂ Φv d - inner ℂ Φv Φv) +
      (((1 - ν) * a : ℝ) : ℂ) * inner ℂ x Φv‖ ≤
        ν * (2 * L * ‖v‖ * ‖d‖ + L ^ 2 * ‖v‖ ^ 2) + (1 - ν) * a * L * ‖v‖ * ‖x‖ := by
  have hv0 := norm_nonneg v
  have hd0 := norm_nonneg d
  have k1 : ‖inner ℂ d Φv‖ ≤ ‖d‖ * (L * ‖v‖) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hΦv hd0)
  have k2 : ‖inner ℂ Φv d‖ ≤ L * ‖v‖ * ‖d‖ :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hΦv hd0)
  have k3 : ‖inner ℂ Φv Φv‖ ≤ (L * ‖v‖) ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) hΦv 2
  have k4 : ‖inner ℂ x Φv‖ ≤ ‖x‖ * (L * ‖v‖) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hΦv (norm_nonneg _))
  have hνn : ‖(ν : ℂ)‖ = ν := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hν0]
  have hνa : ‖(((1 - ν) * a : ℝ) : ℂ)‖ = (1 - ν) * a := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1ν ha)]
  have k5 : ‖inner ℂ d Φv - inner ℂ Φv d - inner ℂ Φv Φv‖ ≤
      ‖d‖ * (L * ‖v‖) + L * ‖v‖ * ‖d‖ + (L * ‖v‖) ^ 2 := by
    calc ‖inner ℂ d Φv - inner ℂ Φv d - inner ℂ Φv Φv‖ ≤
        ‖inner ℂ d Φv - inner ℂ Φv d‖ + ‖inner ℂ Φv Φv‖ := norm_sub_le _ _
      _ ≤ (‖inner ℂ d Φv‖ + ‖inner ℂ Φv d‖) + ‖inner ℂ Φv Φv‖ := by
          gcongr; exact norm_sub_le _ _
      _ ≤ _ := by linarith
  calc _ ≤ ‖(ν : ℂ) * (inner ℂ d Φv - inner ℂ Φv d - inner ℂ Φv Φv)‖ +
        ‖(((1 - ν) * a : ℝ) : ℂ) * inner ℂ x Φv‖ := norm_add_le _ _
    _ ≤ ν * (‖d‖ * (L * ‖v‖) + L * ‖v‖ * ‖d‖ + (L * ‖v‖) ^ 2) +
        (1 - ν) * a * (‖x‖ * (L * ‖v‖)) := by
        rw [norm_mul, norm_mul, hνn, hνa]
        exact add_le_add (mul_le_mul_of_nonneg_left k5 hν0)
          (mul_le_mul_of_nonneg_left k4 (mul_nonneg h1ν ha))
    _ = _ := by ring

/-- The moment identity in `L²` form: `2Re⟨xv, v'⟩ = a‖xv‖² - ‖v‖²`. -/
lemma Nice.moment_inner (ha : 0 < a) {f f' : ℝ → ℂ} (hf : Nice a f f') :
    2 * (inner ℂ (hf.memX.toLp fun x : ℝ => (x : ℂ) * f x) (hf.memD.toLp f')).re =
      a * ‖hf.memX.toLp fun x : ℝ => (x : ℂ) * f x‖ ^ 2 - ‖hf.memL.toLp f‖ ^ 2 := by
  have hm := hf.moment_identity ha
  set XF : 𝓗 := hf.memX.toLp fun x : ℝ => (x : ℂ) * f x with hXF
  set DF : 𝓗 := hf.memD.toLp f' with hDF
  have hre : (∫ x, inner ℂ ((XF : ℝ → ℂ) x) ((DF : ℝ → ℂ) x) ∂(ouMeasure a)).re =
      ∫ x, (inner ℂ ((XF : ℝ → ℂ) x) ((DF : ℝ → ℂ) x)).re ∂(ouMeasure a) := by
    have hi : Integrable (fun x => inner ℂ ((XF : ℝ → ℂ) x) ((DF : ℝ → ℂ) x)) (ouMeasure a) :=
      L2.integrable_inner XF DF
    have h' := Complex.reCLM.integral_comp_comm hi
    simpa only [Complex.reCLM_apply] using h'.symm
  rw [norm_toLp_sq hf.memX, norm_toLp_sq hf.memL, ← hm, L2.inner_def, hre, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hf.memX.coeFn_toLp, hf.memD.coeFn_toLp] with x h1 h2
  rw [h1, h2, RCLike.inner_apply, real_inner_eq, map_mul, Complex.conj_ofReal]
  rw [show f' x * ((x : ℂ) * conj (f x)) = (x : ℂ) * (conj (f x) * f' x) by ring,
    Complex.re_ofReal_mul]
  ring

/-- The adjoint inverse maps into the domain and solves the adjoint equation. -/
theorem adj_facts (hVμ : ∀ x, V x ≤ μ) (hμa : μ ≤ a) {z : ℂ}
    (hz : -(11 / 20 * ‖z‖) ≤ z.re) (hzR : 10 * a ≤ ‖z‖) (hz0 : z ≠ 0) (Φ : 𝓗 →L[ℂ] 𝓗)
    (hm : ∀ g, Φ g ∈ ouDomain ha) (hΦ : ∀ g, z • Φ g - 𝐓 ⟨Φ g, hm g⟩ = g) :
    (∀ g, ContinuousLinearMap.adjoint Φ g ∈ ouDomain ha) ∧
      ∀ g, ∀ u : ouDomain ha, inner ℂ (z • (u : 𝓗) - 𝐓 u) (ContinuousLinearMap.adjoint Φ g) =
        inner ℂ (u : 𝓗) g := by
  have hleft := sector_left_inverse (hν1 := hν1) (hν2 := hν2) (hK0 := hK0) (hK := hK) hVμ hμa hz
    hzR hz0 Φ hm hΦ
  have hadj : ∀ g, ∀ u : ouDomain ha, inner ℂ (z • (u : 𝓗) - 𝐓 u)
      (ContinuousLinearMap.adjoint Φ g) = inner ℂ (u : 𝓗) g := by
    intro g u
    rw [ContinuousLinearMap.adjoint_inner_right, hleft]
  have hrel : ∀ g, ∀ u : ouDomain ha, inner ℂ (𝐓 u) (ContinuousLinearMap.adjoint Φ g) =
      inner ℂ (u : 𝓗) (conj z • ContinuousLinearMap.adjoint Φ g - g) := by
    intro g u
    have h1 := hadj g u
    rw [inner_sub_left, inner_smul_left] at h1
    rw [inner_sub_right, inner_smul_right]
    linear_combination -h1
  exact ⟨fun g => adjoint_mem_ouDomain _ _ (hrel g), hadj⟩

/-- **The adjoint tested form** (Agmon's argument for `Φ_z*`): for `w = Φ_z*g`, an admissible
weight `φ` and `v = e^φŵ`, the tested form `B = conj⟨e^{2φ}ŵ, g⟩ = conj⟨e^φv, g⟩` differs from the
formal form of `v` by at most the commutator bound; `v` is in the form domain with
`formNormSq v = ‖v'‖²`. -/
theorem adj_tested (hVμ : ∀ x, V x ≤ μ) {z : ℂ} {S : 𝓗 →L[ℂ] 𝓗}
    (hS : ∀ g, S g ∈ ouDomain ha)
    (hadj : ∀ g, ∀ u : ouDomain ha, inner ℂ (z • (u : 𝓗) - 𝐓 u) (S g) = inner ℂ (u : 𝓗) g)
    {φ φ' : ℝ → ℝ} {L B : ℝ} (hφ : AgmonWeight φ φ' L B) (g : 𝓗) :
    ∃ (Vv Vd XV : 𝓗) (P Bv : ℂ),
      Vv = mulOp (fun x => Real.exp (φ x)) hφ.exp_meas (Real.exp_pos B).le hφ.exp_bound (S g) ∧
      ‖Vv‖ ^ 2 = ∫ x, ‖wfun φ (ouRep ha (S g)) x‖ ^ 2 ∂(ouMeasure a) ∧
      ‖Vd‖ ^ 2 = ∫ x, ‖wfunD φ φ' (ouRep ha (S g)) (ouRepD ha (S g)) x‖ ^ 2 ∂(ouMeasure a) ∧
      Vv ∈ formDomain ha ∧ formNormSq ha Vv = ‖Vd‖ ^ 2 ∧
      2 * (inner ℂ XV Vd).re = a * ‖XV‖ ^ 2 - ‖Vv‖ ^ 2 ∧ P.im = 0 ∧ P.re ≤ μ * ‖Vv‖ ^ 2 ∧
      ‖Bv - (z * ((‖Vv‖ ^ 2 : ℝ) : ℂ) + ν * ((‖Vd‖ ^ 2 : ℝ) : ℂ) +
        (((1 - ν) * a : ℝ) : ℂ) * inner ℂ XV Vd - P)‖ ≤
          ν * (2 * L * ‖Vv‖ * ‖Vd‖ + L ^ 2 * ‖Vv‖ ^ 2) + (1 - ν) * a * L * ‖Vv‖ * ‖XV‖ ∧
      Bv = conj (inner ℂ (mulOp (fun x => Real.exp (φ x)) hφ.exp_meas (Real.exp_pos B).le
        hφ.exp_bound Vv) g) := by
  have hL0 := hφ.L_nonneg
  set w : 𝓗 := S g with hwdef
  set W : ouDomain ha := ⟨w, hS g⟩ with hW
  have hy := nice_ouRep ha W
  set y := ouRep ha (W : 𝓗) with hydef
  set y' := ouRepD ha W with hy'def
  have hv := hφ.nice hy
  set v := wfun φ y with hvdef
  set v' := wfunD φ φ' y y' with hv'def
  have hψ := hφ.nice hv
  set Mρ : 𝓗 →L[ℂ] 𝓗 := mulOp (fun x => Real.exp (φ x)) hφ.exp_meas (Real.exp_pos B).le
    hφ.exp_bound with hMρ
  set MΦ : 𝓗 →L[ℂ] 𝓗 := mulOp φ' hφ.contD.measurable hL0 hφ.bound with hMΦ
  set MV : 𝓗 →L[ℂ] 𝓗 := mulOp V hV hK0 hK with hMV
  set Vv : 𝓗 := hv.memL.toLp v with hVv
  set Vd : 𝓗 := hv.memD.toLp v' with hVd
  set XV : 𝓗 := hv.memX.toLp (fun x : ℝ => (x : ℂ) * v x) with hXV
  set Ψ : 𝓗 := hψ.memL.toLp (wfun φ v) with hΨ
  set Ψ' : 𝓗 := hψ.memD.toLp (wfunD φ φ' v v') with hΨ'
  set XW : 𝓗 := (ouRep_moment_L2 ha W).1.toLp fun x : ℝ => (x : ℂ) * ouRep ha w x with hXW
  have hwy : (w : ℝ → ℂ) =ᵐ[ouMeasure a] y :=
    (ouRep_spec ha (mem_formDomain_of_ouDomain ha W)).2.1
  have i1 : Vv = Mρ w := by
    apply Lp.ext
    filter_upwards [hv.memL.coeFn_toLp, mulOp_ae (fun x => Real.exp (φ x)) hφ.exp_meas
      (Real.exp_pos B).le hφ.exp_bound w, hwy] with x h1 h2 h3
    rw [h1, h2, h3]; rfl
  have i2 : Ψ = Mρ Vv := by
    apply Lp.ext
    filter_upwards [hψ.memL.coeFn_toLp, mulOp_ae (fun x => Real.exp (φ x)) hφ.exp_meas
      (Real.exp_pos B).le hφ.exp_bound Vv, hv.memL.coeFn_toLp] with x h1 h2 h3
    rw [h1, h2, h3]; rfl
  have i3 : Ψ' = Mρ (Vd + MΦ Vv) := by
    apply Lp.ext
    filter_upwards [hψ.memD.coeFn_toLp, mulOp_ae (fun x => Real.exp (φ x)) hφ.exp_meas
      (Real.exp_pos B).le hφ.exp_bound (Vd + MΦ Vv), Lp.coeFn_add Vd (MΦ Vv),
      hv.memD.coeFn_toLp, mulOp_ae φ' hφ.contD.measurable hL0 hφ.bound Vv, hv.memL.coeFn_toLp]
      with x h1 h2 h3 h4 h5 h6
    rw [h1, h2, h3, Pi.add_apply, h4, h5, h6]
    simp only [wfunD, wfun, hvdef, hv'def]
    push_cast; ring
  have i4 : Mρ (dLp ha W) = Vd - MΦ Vv := by
    apply Lp.ext
    filter_upwards [mulOp_ae (fun x => Real.exp (φ x)) hφ.exp_meas (Real.exp_pos B).le
      hφ.exp_bound (dLp ha W), dLp_ae ha W, Lp.coeFn_sub Vd (MΦ Vv), hv.memD.coeFn_toLp,
      mulOp_ae φ' hφ.contD.measurable hL0 hφ.bound Vv, hv.memL.coeFn_toLp]
      with x h1 h2 h3 h4 h5 h6
    rw [h1, h2, h3, Pi.sub_apply, h4, h5, h6]
    simp only [wfunD, wfun, hvdef, hv'def, hy'def]
    push_cast; ring
  have i5 : Mρ XW = XV := by
    apply Lp.ext
    filter_upwards [mulOp_ae (fun x => Real.exp (φ x)) hφ.exp_meas (Real.exp_pos B).le
      hφ.exp_bound XW, (ouRep_moment_L2 ha W).1.coeFn_toLp, hv.memX.coeFn_toLp] with x h1 h2 h3
    rw [h1, h2, h3]
    simp only [wfun, hvdef, hydef]
    ring
  have i6 : MV (Mρ Vv) = Mρ (MV Vv) := by
    apply Lp.ext
    filter_upwards [mulOp_ae V hV hK0 hK (Mρ Vv), mulOp_ae (fun x => Real.exp (φ x)) hφ.exp_meas
      (Real.exp_pos B).le hφ.exp_bound Vv, mulOp_ae (fun x => Real.exp (φ x)) hφ.exp_meas
      (Real.exp_pos B).le hφ.exp_bound (MV Vv), mulOp_ae V hV hK0 hK Vv] with x h1 h2 h3 h4
    rw [h1, h2, h3, h4]; ring
  -- the adjoint weak equation with `ψ = e^{2φ}ŵ`
  have hweak := adjoint_weak (hν1 := hν1) (hν2 := hν2) (hK0 := hK0) (hK := hK) (hS g)
    (hadj g) hψ
  set Bv := z * inner ℂ w Ψ + ν * inner ℂ (dLp ha W) Ψ' +
      (((1 - ν) * a : ℝ) : ℂ) * inner ℂ XW Ψ' - inner ℂ w (MV Ψ) with hBv
  have hBe : Bv = z * ((‖Vv‖ ^ 2 : ℝ) : ℂ) + ν * inner ℂ (Vd - MΦ Vv) (Vd + MΦ Vv) +
      (((1 - ν) * a : ℝ) : ℂ) * inner ℂ XV (Vd + MΦ Vv) - inner ℂ Vv (MV Vv) := by
    have e1 : inner ℂ w Ψ = ((‖Vv‖ ^ 2 : ℝ) : ℂ) := by
      rw [i2, ← inner_mulOp_left, ← i1, inner_self_ofReal]
    have e2 : inner ℂ (dLp ha W) Ψ' = inner ℂ (Vd - MΦ Vv) (Vd + MΦ Vv) := by
      rw [i3, ← inner_mulOp_left, i4]
    have e3 : inner ℂ XW Ψ' = inner ℂ XV (Vd + MΦ Vv) := by
      rw [i3, ← inner_mulOp_left, i5]
    have e4 : inner ℂ w (MV Ψ) = inner ℂ Vv (MV Vv) := by
      rw [i2, i6, ← inner_mulOp_left, ← i1]
    rw [hBv, e1, e2, e3, e4]
  have hMΦV : ‖MΦ Vv‖ ≤ L * ‖Vv‖ := norm_mulOp_apply_le φ' hφ.contD.measurable hL0 hφ.bound Vv
  have hν0 : 0 ≤ ν := by linarith
  have h1ν : 0 ≤ 1 - ν := by linarith
  have herr : ‖Bv - (z * ((‖Vv‖ ^ 2 : ℝ) : ℂ) + ν * ((‖Vd‖ ^ 2 : ℝ) : ℂ) +
      (((1 - ν) * a : ℝ) : ℂ) * inner ℂ XV Vd - inner ℂ Vv (MV Vv))‖ ≤
        ν * (2 * L * ‖Vv‖ * ‖Vd‖ + L ^ 2 * ‖Vv‖ ^ 2) + (1 - ν) * a * L * ‖Vv‖ * ‖XV‖ := by
    have e : Bv - (z * ((‖Vv‖ ^ 2 : ℝ) : ℂ) + ν * ((‖Vd‖ ^ 2 : ℝ) : ℂ) +
        (((1 - ν) * a : ℝ) : ℂ) * inner ℂ XV Vd - inner ℂ Vv (MV Vv)) =
        (ν : ℂ) * (inner ℂ Vd (MΦ Vv) - inner ℂ (MΦ Vv) Vd - inner ℂ (MΦ Vv) (MΦ Vv)) +
          (((1 - ν) * a : ℝ) : ℂ) * inner ℂ XV (MΦ Vv) := by
      rw [hBe, inner_sub_left, inner_add_right, inner_add_right, inner_add_right,
        inner_self_ofReal Vd]
      ring
    rw [e]
    exact err_bound_adj hν0 h1ν ha.le hMΦV
  have hPi : (inner ℂ Vv (MV Vv)).im = 0 :=
    mulOp_inner_self_im (V := V) (hV := hV) (hK0 := hK0) (hK := hK) Vv
  have hPμ : (inner ℂ Vv (MV Vv)).re ≤ μ * ‖Vv‖ ^ 2 := re_inner_mulOp_le V hV hK0 hK hVμ Vv
  obtain ⟨hform, hformeq⟩ := hv.mem_formDomain ha
  refine ⟨Vv, Vd, XV, inner ℂ Vv (MV Vv), Bv, i1, norm_toLp_sq hv.memL, norm_toLp_sq hv.memD,
    hform, ?_, hv.moment_inner ha, hPi, hPμ, herr, ?_⟩
  · rw [hformeq, ← norm_toLp_sq hv.memD]
  · rw [← i2, hweak, Complex.conj_conj]

/-- **M2 for the adjoint**: the adjoint inverse `Φ_z*` maps into the domain and has the weighted
energy bounds (test the adjoint weak equation with `e^{2φ}ŵ`). -/
theorem weightedBounds_adj (hVμ : ∀ x, V x ≤ μ) (hμa : μ ≤ a) {z : ℂ}
    (hz : -(11 / 20 * ‖z‖) ≤ z.re) (hzR : 10 * a ≤ ‖z‖) (hz0 : z ≠ 0) (Φ : 𝓗 →L[ℂ] 𝓗)
    (hm : ∀ g, Φ g ∈ ouDomain ha) (hΦ : ∀ g, z • Φ g - 𝐓 ⟨Φ g, hm g⟩ = g) :
    ∃ hS : ∀ g, ContinuousLinearMap.adjoint Φ g ∈ ouDomain ha,
      (∀ g, ∀ u : ouDomain ha, inner ℂ (z • (u : 𝓗) - 𝐓 u) (ContinuousLinearMap.adjoint Φ g) =
        inner ℂ (u : 𝓗) g) ∧
      WeightedBounds ha (ContinuousLinearMap.adjoint Φ) hS ‖z‖ := by
  have hzpos : 0 < ‖z‖ := by nlinarith
  obtain ⟨hS, hadj⟩ := adj_facts (hν1 := hν1) (hν2 := hν2) (hK0 := hK0) (hK := hK) hVμ hμa hz
    hzR hz0 Φ hm hΦ
  refine ⟨hS, hadj, ?_⟩
  intro φ φ' L B hφ hLz g
  obtain ⟨Vv, Vd, XV, P, Bv, -, nV, nD, -, -, hmom, hPi, hPμ, herr, hBv⟩ :=
    adj_tested (hν1 := hν1) (hν2 := hν2) (hK0 := hK0) (hK := hK) hVμ hS hadj hφ g
  set Mρ : 𝓗 →L[ℂ] 𝓗 := mulOp (fun x => Real.exp (φ x)) hφ.exp_meas (Real.exp_pos B).le
    hφ.exp_bound with hMρ
  have hBb : ‖Bv‖ ≤ ‖Vv‖ * ‖Mρ g‖ := by
    rw [hBv, Complex.norm_conj, inner_mulOp_left]
    exact norm_inner_le_norm _ _
  obtain ⟨hcore, -⟩ := agmon_core ha hν1 hν2 hμa hz hzR hLz hmom hPi hPμ herr hBb (norm_nonneg _)
  have hF2 : ‖Mρ g‖ ^ 2 = ∫ x, Real.exp (2 * φ x) * ‖g x‖ ^ 2 ∂(ouMeasure a) := by
    rw [hMρ, norm_mulOp_sq]
    congr 1; funext x
    rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have hX0 : 0 ≤ (1 - ν) * (a ^ 2 / 2) * ‖XV‖ ^ 2 := by
    have : 0 ≤ 1 - ν := by linarith
    positivity
  have hP0 : 0 ≤ μ * ‖Vv‖ ^ 2 - P.re := by linarith
  have hD0 : 0 ≤ ‖Vd‖ ^ 2 := sq_nonneg _
  rw [← nV, ← nD, ← hF2]
  constructor
  · have h2 : ‖z‖ * ‖Vv‖ ^ 2 ≤ 1024 / ‖z‖ * ‖Mρ g‖ ^ 2 := by nlinarith
    calc ‖Vv‖ ^ 2 = (‖z‖ * ‖Vv‖ ^ 2) / ‖z‖ := by field_simp
      _ ≤ (1024 / ‖z‖ * ‖Mρ g‖ ^ 2) / ‖z‖ := div_le_div_of_nonneg_right h2 hzpos.le
      _ = 1024 / ‖z‖ ^ 2 * ‖Mρ g‖ ^ 2 := by field_simp
  · have h2 : ν * ‖Vd‖ ^ 2 ≤ 1024 / ‖z‖ * ‖Mρ g‖ ^ 2 := by nlinarith
    have h3 : 1 / 2 * ‖Vd‖ ^ 2 ≤ ν * ‖Vd‖ ^ 2 := mul_le_mul_of_nonneg_right hν1 hD0
    have e : 2048 / ‖z‖ * ‖Mρ g‖ ^ 2 = 2 * (1024 / ‖z‖ * ‖Mρ g‖ ^ 2) := by ring
    rw [e]; linarith

/-- **M4, the weighted columns** (equation `agmonv4:row-column`, columns): the column representer
`j_{y₀}` (`√m(y₀)(Φ_z*g)^(y₀) = ⟨j_{y₀}, g⟩`, the conjugated kernel column `Φ̂_z(·, y₀)`) satisfies
`‖j_{y₀}‖⁴ ≤ 2²⁴/R³` and `(∫e^{2c√R|x - y₀|}|j_{y₀}(x)|²m(x)dx)² ≤ 2²⁴/R³`, `c = 1/65`. -/
theorem weighted_col (hVμ : ∀ x, V x ≤ μ) (hμa : μ ≤ a) {z : ℂ}
    (hz : -(11 / 20 * ‖z‖) ≤ z.re) (hzR : 10 * a ≤ ‖z‖) (hz0 : z ≠ 0) (Φ : 𝓗 →L[ℂ] 𝓗)
    (hm : ∀ g, Φ g ∈ ouDomain ha) (hΦ : ∀ g, z • Φ g - 𝐓 ⟨Φ g, hm g⟩ = g) {y₀ : ℝ}
    (hy₀ : 0 ≤ y₀) :
    ∃ j : 𝓗, ‖j‖ ^ 4 ≤ 2 ^ 24 / ‖z‖ ^ 3 ∧
      (∀ g, conjRep ha (ContinuousLinearMap.adjoint Φ g) y₀ = inner ℂ j g) ∧
      Integrable (fun x => Real.exp (2 * (√‖z‖ / 65) * |x - y₀|) * ‖j x‖ ^ 2) (ouMeasure a) ∧
      (∫ x, Real.exp (2 * (√‖z‖ / 65) * |x - y₀|) * ‖j x‖ ^ 2 ∂(ouMeasure a)) ^ 2 ≤
        2 ^ 24 / ‖z‖ ^ 3 := by
  have hzpos : 0 < ‖z‖ := by nlinarith
  obtain ⟨hS, -, hW⟩ := weightedBounds_adj (hν1 := hν1) (hν2 := hν2) (hK0 := hK0) (hK := hK) hVμ
    hμa hz hzR hz0 Φ hm hΦ
  exact row_of_weighted hzpos hzR hW hy₀

end Adjoint

end ThermoBlowup.AgmonScalar
