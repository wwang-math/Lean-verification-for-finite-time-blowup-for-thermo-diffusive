/-
# Theorem `fuelv4:theorem` in the natural fuel space

The natural fuel space `X_ν = L²((0, ∞), e^{-ax²/(2ν)}dx)` is `Lp ℂ 2 (ouMeasure b)` with
`b = a/ν`, and `ν∂² - ax∂ = ν(∂² - bx∂)` is `ν` times the Neumann Ornstein–Uhlenbeck operator of
parameter `b`, realized in the Hermite basis (`ouGen`, eigenvalues `-2bn`, so `-2an` after the
factor `ν`). This file:
* identifies classical `C²` functions on `[0, ∞)` with Neumann condition and polynomial growth
  as elements of the domain, with `ouGen φ = φ'' - bxφ'` (integration by parts against the
  Hermite functions, `classical_mem_ouDomain`);
* realizes the scalar fuel operator `T_ν = ν∂² - ax∂ + μ - E` as `ν·ouGen + (μ - E)`
  (`fuelOp`), symmetric, with `T_νf = 0` for the profile;
* proves the spectral gap on `f^⊥` by the two-dimensional min-max argument
  (`fuel_gap`: `-Re⟨u, T_νu⟩ ≥ (2a - μ)‖u‖²`), the eigenvalue statements, and the pole
  decomposition `(z - T_ν)⁻¹ = z⁻¹P_f + R_ν(z)` with `‖R_ν(z)‖ ≤ a⁻¹` on `0 < |z| ≤ a/2`.
-/
import ThermoBlowup.FrameSplit

open Polynomial Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate

namespace ThermoBlowup

variable {b : ℝ}

/-! ### Functions in `L²((0, ∞), e^{-bx²/2})` -/

lemma ae_ouMeasure_of_pos {P : ℝ → Prop} (h : ∀ x, 0 < x → P x) : ∀ᵐ x ∂(ouMeasure b), P x :=
  (ouMeasure_ac' b).ae_le (ae_restrict_of_forall_mem measurableSet_Ioi h)

lemma integrableOn_ouW_mul (hb : 0 < b) {g : ℝ → ℝ} (hg : Integrable g (ouMeasure b)) :
    IntegrableOn (fun x => ouW b x * g x) (Ioi 0) := by
  unfold ouMeasure at hg
  rw [integrable_withDensity_iff (measurable_ouDensity b)
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)] at hg
  refine hg.congr (ae_of_all _ fun x => ?_)
  simp only [ENNReal.toReal_ofReal (ouW_pos b x).le]; ring

lemma integral_ouMeasure_real (b : ℝ) (g : ℝ → ℝ) :
    ∫ x, g x ∂(ouMeasure b) = ∫ x in Ioi 0, ouW b x * g x := by
  rw [integral_ouMeasure]; rfl

/-- Polynomials in `√b x` lie in `L²(m)`. -/
lemma memLp_aeval_scaled (hb : 0 < b) (p : ℤ[X]) :
    MemLp (fun x => aeval (√b * x) p) 2 (ouMeasure b) := by
  have hm : AEStronglyMeasurable (fun x => aeval (√b * x) p) (ouMeasure b) :=
    ((Polynomial.continuous_aeval p).comp (by fun_prop)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hm]
  have e : (fun x => ‖aeval (√b * x) p‖ ^ 2) = fun x => aeval (√b * x) (p ^ 2) := by
    funext x; rw [Real.norm_eq_abs, sq_abs, map_pow]
  rw [e]
  unfold ouMeasure
  rw [integrable_withDensity_iff (measurable_ouDensity b)
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  have hF := integrable_aeval_gamma (p ^ 2)
  have hF' := hF.comp_mul_left' (R := √b) (Real.sqrt_pos.mpr hb).ne'
  refine hF'.integrableOn.congr_fun (fun x _ => ?_) measurableSet_Ioi
  simp only [ENNReal.toReal_ofReal (ouW_pos b x).le]
  unfold ouW
  rw [gauss_scale hb.le]

lemma memLp_hermFun_real (hb : 0 < b) (n : ℕ) : MemLp (hermFun b n) 2 (ouMeasure b) := by
  have := MemLp.mul_const (memLp_aeval_scaled hb (hermite (2 * n))) (hermC b n)⁻¹
  convert this using 1
  funext x; simp only [hermFun, div_eq_mul_inv]

lemma memLp_hermDeriv_real (hb : 0 < b) (n : ℕ) : MemLp (hermDeriv b n) 2 (ouMeasure b) := by
  have := MemLp.mul_const (MemLp.const_mul (memLp_aeval_scaled hb
    (derivative (hermite (2 * n)))) √b) (hermC b n)⁻¹
  convert this using 1
  funext x; simp only [hermDeriv, div_eq_mul_inv]

/-- Functions of polynomial growth lie in `L²(m)`. -/
lemma memLp_of_poly_growth (hb : 0 < b) {g : ℝ → ℝ} (hg : AEStronglyMeasurable g (ouMeasure b))
    {C : ℝ} {k : ℕ} (hC : ∀ x, 0 < x → |g x| ≤ C * (1 + x) ^ k) : MemLp g 2 (ouMeasure b) := by
  have hsb : 0 < √b := Real.sqrt_pos.mpr hb
  have hP := memLp_aeval_scaled hb ((1 + X) ^ k)
  refine MemLp.of_le_mul hP hg (c := |C| * (1 + 1 / √b) ^ k) (ae_ouMeasure_of_pos fun x hx => ?_)
  have h1 : 1 + x ≤ (1 + 1 / √b) * (1 + √b * x) := by
    have : (1 + 1 / √b) * (1 + √b * x) = 1 + √b * x + 1 / √b + x := by field_simp; ring
    rw [this]
    have : 0 ≤ √b * x := by positivity
    have : 0 ≤ 1 / √b := by positivity
    linarith
  have h2 : (1 + x) ^ k ≤ (1 + 1 / √b) ^ k * (1 + √b * x) ^ k := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) h1 k
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  simp only [map_pow, map_add, map_one, aeval_X]
  rw [abs_pow, abs_of_pos (by positivity : 0 < 1 + √b * x)]
  calc |g x| ≤ C * (1 + x) ^ k := hC x hx
    _ ≤ |C| * (1 + x) ^ k := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    _ ≤ |C| * ((1 + 1 / √b) ^ k * (1 + √b * x) ^ k) :=
        mul_le_mul_of_nonneg_left h2 (abs_nonneg C)
    _ = |C| * (1 + 1 / √b) ^ k * (1 + √b * x) ^ k := by ring

lemma integrableOn_ouW_mul_of_memLp (hb : 0 < b) {g h : ℝ → ℝ} (hg : MemLp g 2 (ouMeasure b))
    (hh : MemLp h 2 (ouMeasure b)) : IntegrableOn (fun x => ouW b x * (g x * h x)) (Ioi 0) :=
  integrableOn_ouW_mul hb (hg.integrable_mul hh)

lemma hermDeriv_at_zero (n : ℕ) : hermDeriv b n 0 = 0 := by
  have h := hermite_deriv_odd_neg n 0
  rw [neg_zero] at h
  have h0 : aeval (0 : ℝ) (derivative (hermite (2 * n))) = 0 := by linarith
  simp [hermDeriv, h0]

lemma hasDerivAt_ouW (b x : ℝ) : HasDerivAt (ouW b) (-(b * x) * ouW b x) x := by
  have h1 : HasDerivAt (fun y : ℝ => -(b * y ^ 2 / 2)) (-(b * x)) x := by
    have := (((hasDerivAt_pow 2 x).const_mul b).div_const 2).neg
    convert this using 1
    rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]; push_cast; ring
  have h2 := h1.exp
  unfold ouW
  convert h2 using 1; ring

/-! ### Integration by parts against the Hermite functions -/

/-- Standing hypotheses on a classical function `φ` on `[0, ∞)`: `C²` with derivatives `φ₁, φ₂`,
Neumann condition `φ'(0) = 0`, and polynomial growth. -/
structure ClassicalNeumann (φ φ₁ φ₂ : ℝ → ℝ) : Prop where
  deriv1 : ∀ x, 0 < x → HasDerivAt φ (φ₁ x) x
  deriv2 : ∀ x, 0 < x → HasDerivAt φ₁ (φ₂ x) x
  cont0 : ContinuousOn φ (Ici 0)
  cont1 : ContinuousOn φ₁ (Ici 0)
  cont2 : ContinuousOn φ₂ (Ici 0)
  neumann : φ₁ 0 = 0
  growth : ∃ C : ℝ, ∃ k : ℕ, ∀ x, 0 < x →
    |φ x| ≤ C * (1 + x) ^ k ∧ |φ₁ x| ≤ C * (1 + x) ^ k ∧ |φ₂ x| ≤ C * (1 + x) ^ k

lemma aestronglyMeasurable_ouMeasure_of_continuousOn {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0)) :
    AEStronglyMeasurable g (ouMeasure b) := by
  have h1 : AEStronglyMeasurable g (volume.restrict (Ioi (0 : ℝ))) :=
    (hg.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  exact h1.mono_ac (ouMeasure_ac' b)

namespace ClassicalNeumann

variable {φ φ₁ φ₂ : ℝ → ℝ}

lemma memLp0 (hb : 0 < b) (h : ClassicalNeumann φ φ₁ φ₂) : MemLp φ 2 (ouMeasure b) := by
  obtain ⟨C, k, hC⟩ := h.growth
  exact memLp_of_poly_growth hb (aestronglyMeasurable_ouMeasure_of_continuousOn h.cont0)
    (fun x hx => (hC x hx).1)

lemma memLp1 (hb : 0 < b) (h : ClassicalNeumann φ φ₁ φ₂) : MemLp φ₁ 2 (ouMeasure b) := by
  obtain ⟨C, k, hC⟩ := h.growth
  exact memLp_of_poly_growth hb (aestronglyMeasurable_ouMeasure_of_continuousOn h.cont1)
    (fun x hx => (hC x hx).2.1)

/-- The classical Ornstein–Uhlenbeck expression `φ'' - bxφ'` lies in `L²(m)`. -/
lemma memLpOU (hb : 0 < b) (h : ClassicalNeumann φ φ₁ φ₂) :
    MemLp (fun x => φ₂ x - b * x * φ₁ x) 2 (ouMeasure b) := by
  obtain ⟨C, k, hC⟩ := h.growth
  have hm : ContinuousOn (fun x => φ₂ x - b * x * φ₁ x) (Ici 0) :=
    h.cont2.sub ((continuousOn_const.mul continuousOn_id).mul h.cont1)
  refine memLp_of_poly_growth hb (aestronglyMeasurable_ouMeasure_of_continuousOn hm)
    (C := C * (1 + |b|)) (k := k + 1) (fun x hx => ?_)
  obtain ⟨_, h1, h2⟩ := hC x hx
  have hx1 : x ≤ 1 + x := by linarith
  have hpow : (1 + x) ^ k ≤ (1 + x) ^ (k + 1) := pow_le_pow_right₀ (by linarith) (by omega)
  have hp : 0 < (1 + x) ^ k := by positivity
  have hC0 : 0 ≤ C := by
    by_contra hneg
    push_neg at hneg
    have : C * (1 + x) ^ k < 0 := mul_neg_of_neg_of_pos hneg hp
    linarith [abs_nonneg (φ₁ x)]
  calc |φ₂ x - b * x * φ₁ x| ≤ |φ₂ x| + |b| * x * |φ₁ x| := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos hx]
    _ ≤ C * (1 + x) ^ k + |b| * (1 + x) * (C * (1 + x) ^ k) := by
        gcongr
    _ = C * (1 + x) ^ k + |b| * C * (1 + x) ^ (k + 1) := by ring
    _ ≤ C * (1 + x) ^ (k + 1) + |b| * C * (1 + x) ^ (k + 1) := by gcongr
    _ = C * (1 + |b|) * (1 + x) ^ (k + 1) := by ring

/-- **Integration by parts against the Hermite functions**:
`∫_0^∞ (φ'' - bxφ')hₙ m = -2bn∫_0^∞ φhₙ m` (Neumann condition at `0`, Gaussian decay at `∞`). -/
theorem ibp_hermite (hb : 0 < b) (h : ClassicalNeumann φ φ₁ φ₂) (n : ℕ) :
    ∫ x in Ioi 0, ouW b x * ((φ₂ x - b * x * φ₁ x) * hermFun b n x) =
      -(2 * b * n) * ∫ x in Ioi 0, ouW b x * (φ x * hermFun b n x) := by
  have hψ := memLp_hermFun_real hb n
  have hψ1 := memLp_hermDeriv_real hb n
  have h0 := h.memLp0 hb
  have h1 := h.memLp1 hb
  have hA := h.memLpOU hb
  -- F = m φ₁ ψ
  have hF : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun x => ouW b x * (φ₁ x * hermFun b n x))
      (ouW b x * ((φ₂ x - b * x * φ₁ x) * hermFun b n x + φ₁ x * hermDeriv b n x)) x := by
    intro x hx
    have := (hasDerivAt_ouW b x).fun_mul ((h.deriv2 x hx).fun_mul (hasDerivAt_hermFun hb.le n x))
    convert this using 1; ring
  have hG : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun x => ouW b x * (φ x * hermDeriv b n x))
      (ouW b x * (φ₁ x * hermDeriv b n x - 2 * b * n * (φ x * hermFun b n x))) x := by
    intro x hx
    have := (hasDerivAt_ouW b x).fun_mul ((h.deriv1 x hx).fun_mul (hasDerivAt_hermDeriv hb.le n x))
    convert this using 1
    have hou := hermFun_ou hb.le n x
    linear_combination (-(ouW b x * φ x)) * hou
  have iF : IntegrableOn (fun x => ouW b x * (φ₁ x * hermFun b n x)) (Ioi 0) :=
    integrableOn_ouW_mul_of_memLp hb h1 hψ
  have iG : IntegrableOn (fun x => ouW b x * (φ x * hermDeriv b n x)) (Ioi 0) :=
    integrableOn_ouW_mul_of_memLp hb h0 hψ1
  have iA : IntegrableOn (fun x => ouW b x * ((φ₂ x - b * x * φ₁ x) * hermFun b n x)) (Ioi 0) :=
    integrableOn_ouW_mul_of_memLp hb hA hψ
  have iB : IntegrableOn (fun x => ouW b x * (φ₁ x * hermDeriv b n x)) (Ioi 0) :=
    integrableOn_ouW_mul_of_memLp hb h1 hψ1
  have iC : IntegrableOn (fun x => ouW b x * (φ x * hermFun b n x)) (Ioi 0) :=
    integrableOn_ouW_mul_of_memLp hb h0 hψ
  have iF' : IntegrableOn (fun x => ouW b x * ((φ₂ x - b * x * φ₁ x) * hermFun b n x +
      φ₁ x * hermDeriv b n x)) (Ioi 0) := by
    have := iA.add iB
    refine this.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [Pi.add_apply]; ring
  have iG' : IntegrableOn (fun x => ouW b x * (φ₁ x * hermDeriv b n x -
      2 * b * n * (φ x * hermFun b n x))) (Ioi 0) := by
    have := iB.sub (iC.const_mul (2 * b * n))
    refine this.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [Pi.sub_apply]; ring
  have tF := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hF iF' iF
  have tG := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hG iG' iG
  have cF : ContinuousWithinAt (fun x => ouW b x * (φ₁ x * hermFun b n x)) (Ici 0) 0 :=
    ((continuous_ouW b).continuousWithinAt).mul ((h.cont1 0 self_mem_Ici).mul
      (continuous_hermFun b n).continuousWithinAt)
  have cG : ContinuousWithinAt (fun x => ouW b x * (φ x * hermDeriv b n x)) (Ici 0) 0 :=
    ((continuous_ouW b).continuousWithinAt).mul ((h.cont0 0 self_mem_Ici).mul
      (continuous_hermDeriv b n).continuousWithinAt)
  have eF := integral_Ioi_of_hasDerivAt_of_tendsto cF hF iF' tF
  have eG := integral_Ioi_of_hasDerivAt_of_tendsto cG hG iG' tG
  simp only [h.neumann, zero_mul, mul_zero, sub_zero, hermDeriv_at_zero] at eF eG
  have e3 : ∫ x in Ioi 0, ouW b x * (φ₁ x * hermDeriv b n x - 2 * b * n * (φ x * hermFun b n x)) =
      ∫ x in Ioi 0, (ouW b x * (φ₁ x * hermDeriv b n x) -
        2 * b * n * (ouW b x * (φ x * hermFun b n x))) := by
    congr 1; funext x; ring
  have e4 : ∫ x in Ioi 0, ouW b x * ((φ₂ x - b * x * φ₁ x) * hermFun b n x +
      φ₁ x * hermDeriv b n x) = ∫ x in Ioi 0, (ouW b x * ((φ₂ x - b * x * φ₁ x) *
        hermFun b n x) + ouW b x * (φ₁ x * hermDeriv b n x)) := by
    congr 1; funext x; ring
  rw [e4, integral_add iA iB] at eF
  rw [e3, integral_sub iB (iC.const_mul (2 * b * n)), integral_const_mul] at eG
  linarith

end ClassicalNeumann

/-! ### Classical functions in the domain of `𝒜₁` -/

/-- The Hermite coefficients of a real `L²(m)` function. -/
lemma repr_toLp_real (hb : 0 < b) {g : ℝ → ℝ} (hg : MemLp (fun x => (g x : ℂ)) 2 (ouMeasure b))
    (n : ℕ) : ((hermiteBasis hb).repr (hg.toLp _) : ℕ → ℂ) n =
      ((∫ x in Ioi 0, ouW b x * (hermFun b n x * g x) : ℝ) : ℂ) := by
  rw [HilbertBasis.repr_apply_apply, L2.inner_def]
  have e : (fun x => inner ℂ (((hermiteBasis hb n : Lp ℂ 2 (ouMeasure b)) : ℝ → ℂ) x)
      ((hg.toLp _ : Lp ℂ 2 (ouMeasure b)) x)) =ᵐ[ouMeasure b]
        fun x => ((hermFun b n x * g x : ℝ) : ℂ) := by
    filter_upwards [hermiteBasis_apply hb n, hg.coeFn_toLp] with x h1 h2
    rw [h1, h2, RCLike.inner_apply, Complex.conj_ofReal]; push_cast; ring
  rw [integral_congr_ae e, integral_complex_ofReal, integral_ouMeasure_real]

lemma memLp_complex {μ : Measure ℝ} {g : ℝ → ℝ} (hg : MemLp g 2 μ) :
    MemLp (fun x => (g x : ℂ)) 2 μ := hg.ofReal

namespace ClassicalNeumann

variable {φ φ₁ φ₂ : ℝ → ℝ}

/-- `φ` as an element of `𝓗`. -/
noncomputable def toH (hb : 0 < b) (h : ClassicalNeumann φ φ₁ φ₂) : Lp ℂ 2 (ouMeasure b) :=
  (memLp_complex (h.memLp0 hb)).toLp _

/-- `φ'' - bxφ'` as an element of `𝓗`. -/
noncomputable def ouH (hb : 0 < b) (h : ClassicalNeumann φ φ₁ φ₂) : Lp ℂ 2 (ouMeasure b) :=
  (memLp_complex (h.memLpOU hb)).toLp _

lemma repr_toH (hb : 0 < b) (h : ClassicalNeumann φ φ₁ φ₂) (n : ℕ) :
    ((hermiteBasis hb).repr (h.toH hb) : ℕ → ℂ) n =
      ((∫ x in Ioi 0, ouW b x * (φ x * hermFun b n x) : ℝ) : ℂ) := by
  refine (repr_toLp_real hb (memLp_complex (h.memLp0 hb)) n).trans ?_
  congr 2; funext x; ring

lemma repr_ouH (hb : 0 < b) (h : ClassicalNeumann φ φ₁ φ₂) (n : ℕ) :
    ((hermiteBasis hb).repr (h.ouH hb) : ℕ → ℂ) n =
      -(2 * b * n : ℂ) * ((hermiteBasis hb).repr (h.toH hb) : ℕ → ℂ) n := by
  refine (repr_toLp_real hb (memLp_complex (h.memLpOU hb)) n).trans ?_
  rw [repr_toH]
  have e := h.ibp_hermite hb n
  have e2 : ∫ x in Ioi 0, ouW b x * (hermFun b n x * (φ₂ x - b * x * φ₁ x)) =
      ∫ x in Ioi 0, ouW b x * ((φ₂ x - b * x * φ₁ x) * hermFun b n x) := by
    congr 1; funext x; ring
  rw [e2, e]; push_cast; ring

/-- **Classical Neumann functions lie in the domain of `𝒜₁`**. -/
theorem mem_ouDomain (hb : 0 < b) (h : ClassicalNeumann φ φ₁ φ₂) : h.toH hb ∈ ouDomain hb := by
  show Memℓp _ 2
  have := (((hermiteBasis hb).repr (h.ouH hb)).2 : Memℓp _ 2).neg
  convert this using 1
  funext n
  show _ = -(((hermiteBasis hb).repr (h.ouH hb) : ℕ → ℂ) n)
  rw [repr_ouH]; ring

/-- **`𝒜₁φ = φ'' - bxφ'`** for classical Neumann functions. -/
theorem ouGen_eq (hb : 0 < b) (h : ClassicalNeumann φ φ₁ φ₂) :
    ouGen hb ⟨_, h.mem_ouDomain hb⟩ = h.ouH hb := by
  apply (hermiteBasis hb).repr.injective; apply lp.ext; funext n
  rw [repr_ouGen, repr_ouH]; ring

end ClassicalNeumann

/-! ### Multiplication by a bounded real function -/

lemma mulOp_memLp {μ : Measure ℝ} (V : ℝ → ℝ) (hV : Measurable V) {K : ℝ}
    (hK : ∀ x, |V x| ≤ K) (u : Lp ℂ 2 μ) : MemLp (fun x => (V x : ℂ) * u x) 2 μ :=
  MemLp.of_le_mul (Lp.memLp u)
    ((Complex.measurable_ofReal.comp hV).aestronglyMeasurable.mul (Lp.aestronglyMeasurable u))
    (ae_of_all _ fun x => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hK x) (norm_nonneg _))

/-- **Multiplication by a bounded measurable real function** `V`, `‖M_V‖ ≤ K`. -/
noncomputable def mulOp {μ : Measure ℝ} (V : ℝ → ℝ) (hV : Measurable V) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ x, |V x| ≤ K) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun u => (mulOp_memLp V hV hK u).toLp _
      map_add' := fun u v => by
        apply Lp.ext
        filter_upwards [(mulOp_memLp V hV hK (u + v)).coeFn_toLp,
          (mulOp_memLp V hV hK u).coeFn_toLp, (mulOp_memLp V hV hK v).coeFn_toLp,
          Lp.coeFn_add ((mulOp_memLp V hV hK u).toLp _) ((mulOp_memLp V hV hK v).toLp _),
          Lp.coeFn_add u v] with x h1 h2 h3 h4 h5
        rw [h1, h4, Pi.add_apply, h2, h3, h5, Pi.add_apply, mul_add]
      map_smul' := fun c u => by
        apply Lp.ext
        filter_upwards [(mulOp_memLp V hV hK (c • u)).coeFn_toLp,
          (mulOp_memLp V hV hK u).coeFn_toLp,
          Lp.coeFn_smul c ((mulOp_memLp V hV hK u).toLp _), Lp.coeFn_smul c u] with x h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h3, Pi.smul_apply, h2, h4, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul]
        ring }
    K (fun u => by
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [(mulOp_memLp V hV hK u).coeFn_toLp] with x hx
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hK x) (norm_nonneg _))

lemma mulOp_ae {μ : Measure ℝ} (V : ℝ → ℝ) (hV : Measurable V) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ x, |V x| ≤ K) (u : Lp ℂ 2 μ) :
    ((mulOp V hV hK0 hK u : Lp ℂ 2 μ) : ℝ → ℂ) =ᵐ[μ] fun x => (V x : ℂ) * u x :=
  (mulOp_memLp V hV hK u).coeFn_toLp

/-- `M_V` is symmetric. -/
lemma inner_mulOp {μ : Measure ℝ} (V : ℝ → ℝ) (hV : Measurable V) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ x, |V x| ≤ K) (u v : Lp ℂ 2 μ) :
    inner ℂ u (mulOp V hV hK0 hK v) = inner ℂ (mulOp V hV hK0 hK u) v := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mulOp_ae V hV hK0 hK u, mulOp_ae V hV hK0 hK v] with x h1 h2
  rw [h1, h2, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

lemma norm_sq_eq_integral {μ : Measure ℝ} (u : Lp ℂ 2 μ) : ‖u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂μ := by
  have h := L2.inner_def (𝕜 := ℂ) u u
  have e : (fun x => inner ℂ (u x) (u x)) = fun x => ((‖u x‖ ^ 2 : ℝ) : ℂ) := by
    funext x
    rw [RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [e, integral_complex_ofReal] at h
  rw [@norm_sq_eq_re_inner ℂ, h]
  exact Complex.ofReal_re _

/-- `Re⟨u, M_Vu⟩ = ∫V|u|²`. -/
lemma re_inner_mulOp_self {μ : Measure ℝ} (V : ℝ → ℝ) (hV : Measurable V) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ x, |V x| ≤ K) (u : Lp ℂ 2 μ) :
    (inner ℂ u (mulOp V hV hK0 hK u)).re = ∫ x, V x * ‖u x‖ ^ 2 ∂μ := by
  rw [L2.inner_def]
  have e : (fun x => inner ℂ (u x) ((mulOp V hV hK0 hK u : Lp ℂ 2 μ) x)) =ᵐ[μ]
      fun x => ((V x * ‖u x‖ ^ 2 : ℝ) : ℂ) := by
    filter_upwards [mulOp_ae V hV hK0 hK u] with x h1
    rw [h1, RCLike.inner_apply, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  rw [integral_congr_ae e, integral_complex_ofReal, Complex.ofReal_re]

/-- If `V ≤ c` then `Re⟨u, M_Vu⟩ ≤ c‖u‖²`. -/
lemma re_inner_mulOp_le {μ : Measure ℝ} (V : ℝ → ℝ) (hV : Measurable V) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ x, |V x| ≤ K) {c : ℝ} (hc : ∀ x, V x ≤ c) (u : Lp ℂ 2 μ) :
    (inner ℂ u (mulOp V hV hK0 hK u)).re ≤ c * ‖u‖ ^ 2 := by
  rw [re_inner_mulOp_self, norm_sq_eq_integral, ← integral_const_mul]
  have hi : Integrable (fun x => ‖u x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  have hi2 : Integrable (fun x => V x * ‖u x‖ ^ 2) μ := by
    refine Integrable.mono' (hi.const_mul K) ?_ (ae_of_all _ fun x => ?_)
    · exact (hV.aestronglyMeasurable).mul hi.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖u x‖ ^ 2)]
      exact mul_le_mul_of_nonneg_right (hK x) (by positivity)
  exact integral_mono hi2 (hi.const_mul c) fun x =>
    mul_le_mul_of_nonneg_right (hc x) (by positivity)

/-! ### Hermite coordinates of inner products and norms -/

lemma inner_self_complex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x : E) :
    inner ℂ x x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl

lemma inner_eq_tsum_repr (hb : 0 < b) (u v : Lp ℂ 2 (ouMeasure b)) :
    inner ℂ u v = ∑' n, conj (((hermiteBasis hb).repr u : ℕ → ℂ) n) *
      ((hermiteBasis hb).repr v : ℕ → ℂ) n := by
  rw [← LinearIsometryEquiv.inner_map_map (hermiteBasis hb).repr, lp.inner_eq_tsum]
  congr 1; funext n; rw [RCLike.inner_apply]; ring

lemma norm_sq_eq_tsum_repr (hb : 0 < b) (u : Lp ℂ 2 (ouMeasure b)) :
    ‖u‖ ^ 2 = ∑' n, ‖((hermiteBasis hb).repr u : ℕ → ℂ) n‖ ^ 2 := by
  rw [← LinearIsometryEquiv.norm_map (hermiteBasis hb).repr u]
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) ((hermiteBasis hb).repr u)
  rw [two_toReal] at h
  simp only [Real.rpow_two] at h
  exact h

lemma summable_repr_sq (hb : 0 < b) (u : Lp ℂ 2 (ouMeasure b)) :
    Summable fun n => ‖((hermiteBasis hb).repr u : ℕ → ℂ) n‖ ^ 2 := by
  have h := (lp.memℓp ((hermiteBasis hb).repr u)).summable
    (by norm_num : 0 < (2 : ENNReal).toReal)
  rw [two_toReal] at h
  simpa only [Real.rpow_two] using h

/-- `𝒜₁` is symmetric. -/
lemma inner_ouGen (hb : 0 < b) (u v : ouDomain hb) :
    inner ℂ (u : Lp ℂ 2 (ouMeasure b)) (ouGen hb v) = inner ℂ (ouGen hb u) (v : Lp ℂ 2 (ouMeasure b)) := by
  rw [inner_eq_tsum_repr hb, inner_eq_tsum_repr hb]
  congr 1; funext n
  rw [repr_ouGen, repr_ouGen, map_neg, map_mul]
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, map_natCast]
  ring

lemma summable_form (hb : 0 < b) (u : ouDomain hb) :
    Summable fun n : ℕ => 2 * b * n * ‖((hermiteBasis hb).repr u : ℕ → ℂ) n‖ ^ 2 := by
  have h1 := summable_repr_sq hb (u : Lp ℂ 2 (ouMeasure b))
  have h2 := (show Memℓp _ 2 from u.2).summable (by norm_num : 0 < (2 : ENNReal).toReal)
  rw [two_toReal] at h2
  simp only [Real.rpow_two] at h2
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) ((h1.add h2).div_const 2)
  have e : ‖(2 * b * n : ℂ) * ((hermiteBasis hb).repr u : ℕ → ℂ) n‖ =
      2 * b * n * ‖((hermiteBasis hb).repr u : ℕ → ℂ) n‖ := by
    rw [norm_mul, show (2 * b * n : ℂ) = ((2 * b * n : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  simp only [Pi.add_apply]
  rw [e]
  nlinarith [sq_nonneg (2 * b * n * ‖((hermiteBasis hb).repr u : ℕ → ℂ) n‖ -
    ‖((hermiteBasis hb).repr u : ℕ → ℂ) n‖), norm_nonneg (((hermiteBasis hb).repr u : ℕ → ℂ) n)]

/-- `-Re⟨u, 𝒜₁u⟩ = ∑ 2bn|cₙ|²`. -/
lemma re_inner_ouGen (hb : 0 < b) (u : ouDomain hb) :
    -(inner ℂ (u : Lp ℂ 2 (ouMeasure b)) (ouGen hb u)).re =
      ∑' n : ℕ, 2 * b * n * ‖((hermiteBasis hb).repr u : ℕ → ℂ) n‖ ^ 2 := by
  rw [inner_eq_tsum_repr hb]
  have e : (fun n => conj (((hermiteBasis hb).repr u : ℕ → ℂ) n) *
      ((hermiteBasis hb).repr (ouGen hb u) : ℕ → ℂ) n) =
      fun n : ℕ => ((-(2 * b * n * ‖((hermiteBasis hb).repr u : ℕ → ℂ) n‖ ^ 2) : ℝ) : ℂ) := by
    funext n
    rw [repr_ouGen]
    have := Complex.conj_mul' (((hermiteBasis hb).repr u : ℕ → ℂ) n)
    push_cast
    linear_combination (-(2 * (b : ℂ) * n)) * this
  rw [e, ← Complex.ofReal_tsum, Complex.ofReal_re, tsum_neg, neg_neg]

/-- **The Hermite form bound** `∑ 2bn|cₙ|² ≥ 2b(‖u‖² - |c₀|²)`. -/
lemma form_ge (hb : 0 < b) (u : ouDomain hb) :
    2 * b * (‖(u : Lp ℂ 2 (ouMeasure b))‖ ^ 2 - ‖((hermiteBasis hb).repr u : ℕ → ℂ) 0‖ ^ 2) ≤
      ∑' n : ℕ, 2 * b * n * ‖((hermiteBasis hb).repr u : ℕ → ℂ) n‖ ^ 2 := by
  set c : ℕ → ℂ := ((hermiteBasis hb).repr u : ℕ → ℂ) with hc
  have h1 := summable_repr_sq hb (u : Lp ℂ 2 (ouMeasure b))
  have hs := summable_form hb u
  have hle : ∀ n : ℕ, 2 * b * ‖c n‖ ^ 2 - (if n = 0 then 2 * b * ‖c 0‖ ^ 2 else 0) ≤
      2 * b * n * ‖c n‖ ^ 2 := by
    intro n
    split_ifs with hn
    · subst hn; simp
    · have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      have h0 : 0 ≤ 2 * b * ‖c n‖ ^ 2 := by positivity
      nlinarith
  have hsi : Summable fun n : ℕ => (if n = 0 then 2 * b * ‖c 0‖ ^ 2 else 0) :=
    summable_of_ne_finset_zero (s := {0}) (fun n hn => by
      rw [Finset.mem_singleton] at hn; simp [hn])
  have h2 := Summable.tsum_le_tsum hle ((h1.mul_left (2 * b)).sub hsi) hs
  rw [(h1.mul_left (2 * b)).tsum_sub hsi, tsum_mul_left, tsum_ite_eq] at h2
  rw [norm_sq_eq_tsum_repr hb]
  linarith

/-! ### The scalar fuel operator `T_ν = ν𝒜 + V` -/

section FuelOp

variable (hb : 0 < b) (ν : ℝ) (V : ℝ → ℝ) (hV : Measurable V) {K : ℝ} (hK0 : 0 ≤ K)
  (hK : ∀ x, |V x| ≤ K)

/-- **The scalar fuel operator** `T = ν(∂² - bx∂) + V` on the domain of `𝒜₁`
(with `b = a/ν`, `V = μ - E`: `T = ν∂² - ax∂ + μ - E`). -/
noncomputable def fuelOp (u : ouDomain hb) : Lp ℂ 2 (ouMeasure b) :=
  (ν : ℂ) • ouGen hb u + mulOp V hV hK0 hK (u : Lp ℂ 2 (ouMeasure b))

lemma fuelOp_add (u v : ouDomain hb) :
    fuelOp hb ν V hV hK0 hK (u + v) = fuelOp hb ν V hV hK0 hK u + fuelOp hb ν V hV hK0 hK v := by
  simp only [fuelOp, ouGen_add, smul_add, Submodule.coe_add, map_add]; abel

lemma fuelOp_smul (c : ℂ) (u : ouDomain hb) :
    fuelOp hb ν V hV hK0 hK (c • u) = c • fuelOp hb ν V hV hK0 hK u := by
  simp only [fuelOp, ouGen_smul, Submodule.coe_smul, map_smul, smul_add, smul_comm c (ν : ℂ)]

/-- `T` is symmetric. -/
lemma inner_fuelOp (u v : ouDomain hb) :
    inner ℂ (u : Lp ℂ 2 (ouMeasure b)) (fuelOp hb ν V hV hK0 hK v) =
      inner ℂ (fuelOp hb ν V hV hK0 hK u) (v : Lp ℂ 2 (ouMeasure b)) := by
  simp only [fuelOp, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, inner_ouGen hb u v, inner_mulOp]

/-- **The form bound**: if `V ≤ μ` (i.e. `E ≥ 0`), `ν ≥ 0`, then
`-Re⟨u, Tu⟩ ≥ 2νb(‖u‖² - |c₀|²) - μ‖u‖²`. -/
lemma fuelOp_form_ge {μ : ℝ} (hν : 0 ≤ ν) (hVμ : ∀ x, V x ≤ μ) (u : ouDomain hb) :
    2 * ν * b * (‖(u : Lp ℂ 2 (ouMeasure b))‖ ^ 2 - ‖((hermiteBasis hb).repr u : ℕ → ℂ) 0‖ ^ 2) -
        μ * ‖(u : Lp ℂ 2 (ouMeasure b))‖ ^ 2 ≤
      -(inner ℂ (u : Lp ℂ 2 (ouMeasure b)) (fuelOp hb ν V hV hK0 hK u)).re := by
  have h1 := re_inner_ouGen hb u
  have h2 := form_ge hb u
  have h3 := re_inner_mulOp_le V hV hK0 hK hVμ (u : Lp ℂ 2 (ouMeasure b))
  simp only [fuelOp, inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul]
  nlinarith [mul_le_mul_of_nonneg_left h2 hν]

/-- **The spectral gap on `F^⊥`** (Theorem `fuelv4:theorem`, the two-dimensional min-max step):
if `TF = 0` with `⟨h₀, F⟩ ≠ 0`, `V ≤ μ` and `2νb ≥ μ`, then `-Re⟨u, Tu⟩ ≥ (2νb - μ)‖u‖²` for every
`u` in the domain with `⟨F, u⟩ = 0`. -/
theorem fuelOp_gap {μ : ℝ} (hν : 0 ≤ ν) (hVμ : ∀ x, V x ≤ μ) (hgap : μ ≤ 2 * ν * b)
    (F : ouDomain hb) (hF : fuelOp hb ν V hV hK0 hK F = 0)
    (hF0 : ((hermiteBasis hb).repr F : ℕ → ℂ) 0 ≠ 0) (u : ouDomain hb)
    (hu : inner ℂ (F : Lp ℂ 2 (ouMeasure b)) (u : Lp ℂ 2 (ouMeasure b)) = 0) :
    (2 * ν * b - μ) * ‖(u : Lp ℂ 2 (ouMeasure b))‖ ^ 2 ≤
      -(inner ℂ (u : Lp ℂ 2 (ouMeasure b)) (fuelOp hb ν V hV hK0 hK u)).re := by
  set s : ℂ := ((hermiteBasis hb).repr u : ℕ → ℂ) 0 with hs
  set t : ℂ := -((hermiteBasis hb).repr F : ℕ → ℂ) 0 with ht
  set v : ouDomain hb := s • F + t • u with hv
  have hv0 : ((hermiteBasis hb).repr v : ℕ → ℂ) 0 = 0 := by
    rw [hv, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul, map_add, map_smul,
      map_smul, lp.coeFn_add, lp.coeFn_smul, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul, hs, ht]
    ring
  have hTv : fuelOp hb ν V hV hK0 hK v = t • fuelOp hb ν V hV hK0 hK u := by
    rw [hv, fuelOp_add, fuelOp_smul, fuelOp_smul, hF, smul_zero, zero_add]
  have hFu : inner ℂ (F : Lp ℂ 2 (ouMeasure b)) (fuelOp hb ν V hV hK0 hK u) = 0 := by
    rw [inner_fuelOp, hF, inner_zero_left]
  have hq : (inner ℂ (v : Lp ℂ 2 (ouMeasure b)) (fuelOp hb ν V hV hK0 hK v)).re =
      ‖t‖ ^ 2 * (inner ℂ (u : Lp ℂ 2 (ouMeasure b)) (fuelOp hb ν V hV hK0 hK u)).re := by
    rw [hTv, hv, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul, inner_add_left,
      inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, hFu, mul_zero,
      mul_zero, zero_add, ← mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.re_ofReal_mul]
  have hnorm : ‖(v : Lp ℂ 2 (ouMeasure b))‖ ^ 2 =
      ‖s‖ ^ 2 * ‖(F : Lp ℂ 2 (ouMeasure b))‖ ^ 2 + ‖t‖ ^ 2 * ‖(u : Lp ℂ 2 (ouMeasure b))‖ ^ 2 := by
    have horth : inner ℂ (s • (F : Lp ℂ 2 (ouMeasure b))) (t • (u : Lp ℂ 2 (ouMeasure b))) = 0 := by
      rw [inner_smul_left, inner_smul_right, hu, mul_zero, mul_zero]
    have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    rw [hv, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul, sq, this, norm_smul,
      norm_smul]
    ring
  have hform := fuelOp_form_ge hb ν V hV hK0 hK hν hVμ v
  rw [hv0, norm_zero, zero_pow two_ne_zero, sub_zero, hnorm, hq] at hform
  have ht0 : 0 < ‖t‖ ^ 2 := by
    have : t ≠ 0 := neg_ne_zero.mpr hF0
    positivity
  have hF2 : 0 ≤ ‖s‖ ^ 2 * ‖(F : Lp ℂ 2 (ouMeasure b))‖ ^ 2 := by positivity
  have hc : 0 ≤ 2 * ν * b - μ := by linarith
  have key : ‖t‖ ^ 2 * ((2 * ν * b - μ) * ‖(u : Lp ℂ 2 (ouMeasure b))‖ ^ 2) ≤
      ‖t‖ ^ 2 * (-(inner ℂ (u : Lp ℂ 2 (ouMeasure b)) (fuelOp hb ν V hV hK0 hK u)).re) := by
    nlinarith [mul_nonneg hc hF2]
  exact le_of_mul_le_mul_left key ht0

end FuelOp

section FuelSpectrum

variable {hb : 0 < b} {ν : ℝ} {V : ℝ → ℝ} {hV : Measurable V} {K : ℝ} {hK0 : 0 ≤ K}
  {hK : ∀ x, |V x| ≤ K}

local notation "𝐓" => fuelOp hb ν V hV hK0 hK

lemma fuelOp_inner_self_im (u : ouDomain hb) :
    (inner ℂ (u : Lp ℂ 2 (ouMeasure b)) (𝐓 u)).im = 0 := by
  have h := inner_fuelOp hb ν V hV hK0 hK u u
  rw [← inner_conj_symm (𝐓 u)] at h
  have := congrArg Complex.im h
  rw [Complex.conj_im] at this
  linarith

/-- **The eigenvalues of `T`** (Theorem `fuelv4:theorem`): every eigenvalue is real; the kernel is
`ℂF`; every other eigenvalue is `≤ -(2νb - μ)`. -/
theorem fuelOp_eigen {μ : ℝ} (hν : 0 ≤ ν) (hVμ : ∀ x, V x ≤ μ) (hgap : μ < 2 * ν * b)
    (F : ouDomain hb) (hF : 𝐓 F = 0) (hF0 : ((hermiteBasis hb).repr F : ℕ → ℂ) 0 ≠ 0)
    (u : ouDomain hb) (hu0 : (u : Lp ℂ 2 (ouMeasure b)) ≠ 0) (l : ℂ)
    (hl : 𝐓 u = l • (u : Lp ℂ 2 (ouMeasure b))) :
    l.im = 0 ∧ (l = 0 → ∃ c : ℂ, (u : Lp ℂ 2 (ouMeasure b)) = c • (F : Lp ℂ 2 (ouMeasure b))) ∧
      (l ≠ 0 → l.re ≤ -(2 * ν * b - μ)) := by
  have hn : 0 < ‖(u : Lp ℂ 2 (ouMeasure b))‖ := norm_pos_iff.mpr hu0
  have hself : inner ℂ (u : Lp ℂ 2 (ouMeasure b)) (𝐓 u) =
      l * ((‖(u : Lp ℂ 2 (ouMeasure b))‖ ^ 2 : ℝ) : ℂ) := by
    rw [hl, inner_smul_right, inner_self_complex]
  have him := fuelOp_inner_self_im (hb := hb) (ν := ν) (hV := hV) (hK0 := hK0) (hK := hK) u
  rw [hself] at him
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add] at him
  have hlim : l.im = 0 := by
    rcases mul_eq_zero.mp him with h | h
    · exact h
    · exfalso; have : 0 < ‖(u : Lp ℂ 2 (ouMeasure b))‖ ^ 2 := by positivity
      linarith
  refine ⟨hlim, ?_, ?_⟩
  · intro hl0
    rw [hl0, zero_smul] at hl
    have hFne : (F : Lp ℂ 2 (ouMeasure b)) ≠ 0 := by
      intro h0; apply hF0; rw [h0, map_zero]; rfl
    have hFn : 0 < ‖(F : Lp ℂ 2 (ouMeasure b))‖ := norm_pos_iff.mpr hFne
    set c : ℂ := inner ℂ (F : Lp ℂ 2 (ouMeasure b)) (u : Lp ℂ 2 (ouMeasure b)) /
      ((‖(F : Lp ℂ 2 (ouMeasure b))‖ ^ 2 : ℝ) : ℂ) with hc
    set w : ouDomain hb := u - c • F with hw
    have hFw : inner ℂ (F : Lp ℂ 2 (ouMeasure b)) (w : Lp ℂ 2 (ouMeasure b)) = 0 := by
      rw [hw, Submodule.coe_sub, Submodule.coe_smul, inner_sub_right, inner_smul_right,
        inner_self_complex, hc]
      have : ((‖(F : Lp ℂ 2 (ouMeasure b))‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
        have : (0 : ℝ) < ‖(F : Lp ℂ 2 (ouMeasure b))‖ ^ 2 := by positivity
        exact_mod_cast this.ne'
      field_simp
      push_cast; ring
    have hTw : 𝐓 w = 0 := by
      have e : w = u + (-c) • F := by
        apply Subtype.ext
        simp only [hw, Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul, neg_smul,
          sub_eq_add_neg, Submodule.coe_neg]
      rw [e, fuelOp_add, fuelOp_smul, hl, hF, smul_zero, add_zero]
    have hg := fuelOp_gap hb ν V hV hK0 hK hν hVμ hgap.le F hF hF0 w hFw
    rw [hTw, inner_zero_right, Complex.zero_re, neg_zero] at hg
    have hpos : 0 < 2 * ν * b - μ := by linarith
    have hw0 : ‖(w : Lp ℂ 2 (ouMeasure b))‖ ^ 2 ≤ 0 := by
      by_contra hcon; push_neg at hcon; nlinarith
    have hw00 : (w : Lp ℂ 2 (ouMeasure b)) = 0 := by
      have : ‖(w : Lp ℂ 2 (ouMeasure b))‖ = 0 := by nlinarith [norm_nonneg (w : Lp ℂ 2 (ouMeasure b))]
      exact norm_eq_zero.mp this
    refine ⟨c, ?_⟩
    rw [hw, Submodule.coe_sub, Submodule.coe_smul] at hw00
    exact sub_eq_zero.mp hw00
  · intro hl0
    have hFu : inner ℂ (F : Lp ℂ 2 (ouMeasure b)) (u : Lp ℂ 2 (ouMeasure b)) = 0 := by
      have h1 : inner ℂ (F : Lp ℂ 2 (ouMeasure b)) (𝐓 u) = 0 := by
        rw [inner_fuelOp, hF, inner_zero_left]
      rw [hl, inner_smul_right] at h1
      exact (mul_eq_zero.mp h1).resolve_left hl0
    have hg := fuelOp_gap hb ν V hV hK0 hK hν hVμ hgap.le F hF hF0 u hFu
    rw [hself, Complex.re_mul_ofReal] at hg
    have : 0 < ‖(u : Lp ℂ 2 (ouMeasure b))‖ ^ 2 := by positivity
    nlinarith

/-- **The lower bound on `F^⊥`**: `(Re z + 2νb - μ)‖u‖ ≤ ‖(z - T)u‖` for `⟨F, u⟩ = 0`. -/
lemma fuelOp_lower_perp {μ : ℝ} (hν : 0 ≤ ν) (hVμ : ∀ x, V x ≤ μ) (hgap : μ ≤ 2 * ν * b)
    (F : ouDomain hb) (hF : 𝐓 F = 0) (hF0 : ((hermiteBasis hb).repr F : ℕ → ℂ) 0 ≠ 0)
    (z : ℂ) (u : ouDomain hb)
    (hu : inner ℂ (F : Lp ℂ 2 (ouMeasure b)) (u : Lp ℂ 2 (ouMeasure b)) = 0) :
    (z.re + 2 * ν * b - μ) * ‖(u : Lp ℂ 2 (ouMeasure b))‖ ≤
      ‖z • (u : Lp ℂ 2 (ouMeasure b)) - 𝐓 u‖ := by
  have hg := fuelOp_gap hb ν V hV hK0 hK hν hVμ hgap F hF hF0 u hu
  have hre : (inner ℂ (u : Lp ℂ 2 (ouMeasure b)) (z • (u : Lp ℂ 2 (ouMeasure b)) - 𝐓 u)).re =
      z.re * ‖(u : Lp ℂ 2 (ouMeasure b))‖ ^ 2 -
        (inner ℂ (u : Lp ℂ 2 (ouMeasure b)) (𝐓 u)).re := by
    rw [inner_sub_right, inner_smul_right, inner_self_complex, Complex.sub_re]
    congr 1
    rw [Complex.re_mul_ofReal]
  have hcs : (inner ℂ (u : Lp ℂ 2 (ouMeasure b)) (z • (u : Lp ℂ 2 (ouMeasure b)) - 𝐓 u)).re ≤
      ‖(u : Lp ℂ 2 (ouMeasure b))‖ * ‖z • (u : Lp ℂ 2 (ouMeasure b)) - 𝐓 u‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  rcases (norm_nonneg (u : Lp ℂ 2 (ouMeasure b))).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]; exact norm_nonneg _
  · have key : (z.re + 2 * ν * b - μ) * ‖(u : Lp ℂ 2 (ouMeasure b))‖ ^ 2 ≤
        ‖(u : Lp ℂ 2 (ouMeasure b))‖ * ‖z • (u : Lp ℂ 2 (ouMeasure b)) - 𝐓 u‖ := by nlinarith
    rw [sq, ← mul_assoc] at key
    nlinarith

end FuelSpectrum

/-! ### The resolvent of `T` -/

section FuelResolvent

variable {hb : 0 < b} {ν : ℝ} {V : ℝ → ℝ} {hV : Measurable V} {K : ℝ} {hK0 : 0 ≤ K}
  {hK : ∀ x, |V x| ≤ K}

local notation "𝐓" => fuelOp hb ν V hV hK0 hK
local notation "𝓗" => Lp ℂ 2 (ouMeasure b)

/-- The standing hypotheses: `ν > 0`, `V ≤ μ < 2νb`, `TF = 0` with `⟨h₀, F⟩ ≠ 0`. -/
structure FuelHyp (hb : 0 < b) (ν : ℝ) (V : ℝ → ℝ) (hV : Measurable V) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ x, |V x| ≤ K) (μ : ℝ) (F : ouDomain hb) : Prop where
  hν : 0 < ν
  hμ0 : 0 ≤ μ
  hVμ : ∀ x, V x ≤ μ
  hgap : μ < 2 * ν * b
  hF : fuelOp hb ν V hV hK0 hK F = 0
  hF0 : ((hermiteBasis hb).repr F : ℕ → ℂ) 0 ≠ 0

namespace FuelHyp

variable {μ : ℝ} {F : ouDomain hb}

lemma F_ne (H : FuelHyp hb ν V hV hK0 hK μ F) : (F : 𝓗) ≠ 0 := by
  intro h0; apply H.hF0; rw [h0, map_zero]; rfl

/-- The orthogonal decomposition `u = αF + w`, `⟨F, w⟩ = 0`, in the domain. -/
lemma decomp (H : FuelHyp hb ν V hV hK0 hK μ F) (u : ouDomain hb) :
    ∃ (α : ℂ) (w : ouDomain hb), u = α • F + w ∧ inner ℂ (F : 𝓗) (w : 𝓗) = 0 := by
  have hFn : 0 < ‖(F : 𝓗)‖ := norm_pos_iff.mpr H.F_ne
  set α : ℂ := inner ℂ (F : 𝓗) (u : 𝓗) / ((‖(F : 𝓗)‖ ^ 2 : ℝ) : ℂ) with hα
  refine ⟨α, u - α • F, by abel, ?_⟩
  rw [Submodule.coe_sub, Submodule.coe_smul, inner_sub_right, inner_smul_right,
    inner_self_complex, hα]
  have : ((‖(F : 𝓗)‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < ‖(F : 𝓗)‖ ^ 2 := by positivity
    exact_mod_cast this.ne'
  field_simp; ring

lemma inner_F_shift (H : FuelHyp hb ν V hV hK0 hK μ F) (z : ℂ) (w : ouDomain hb)
    (hw : inner ℂ (F : 𝓗) (w : 𝓗) = 0) : inner ℂ (F : 𝓗) (z • (w : 𝓗) - 𝐓 w) = 0 := by
  rw [inner_sub_right, inner_smul_right, hw, mul_zero, inner_fuelOp, H.hF, inner_zero_left,
    sub_zero]

/-- **Injectivity with a lower bound**: `min(|z|, κ)‖u‖ ≤ ‖(z - T)u‖`, `κ = Re z + 2νb - μ ≥ 0`. -/
lemma lower (H : FuelHyp hb ν V hV hK0 hK μ F) (z : ℂ) (hκ : 0 ≤ z.re + 2 * ν * b - μ)
    (u : ouDomain hb) :
    min ‖z‖ (z.re + 2 * ν * b - μ) * ‖(u : 𝓗)‖ ≤ ‖z • (u : 𝓗) - 𝐓 u‖ := by
  obtain ⟨α, w, rfl, hw⟩ := H.decomp u
  have h1 := fuelOp_lower_perp (hb := hb) (hV := hV) (hK0 := hK0) (hK := hK) H.hν.le H.hVμ
    H.hgap.le F H.hF H.hF0 z w hw
  have hsplit : z • ((α • F + w : ouDomain hb) : 𝓗) - 𝐓 (α • F + w) =
      (α * z) • (F : 𝓗) + (z • (w : 𝓗) - 𝐓 w) := by
    rw [fuelOp_add, fuelOp_smul, H.hF, smul_zero, zero_add, Submodule.coe_add,
      Submodule.coe_smul, smul_add, smul_smul, mul_comm z α]
    abel
  have horth1 : inner ℂ ((α * z) • (F : 𝓗)) (z • (w : 𝓗) - 𝐓 w) = 0 := by
    rw [inner_smul_left, H.inner_F_shift z w hw, mul_zero]
  have horth2 : inner ℂ (α • (F : 𝓗)) (w : 𝓗) = 0 := by
    rw [inner_smul_left, hw, mul_zero]
  have n1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth1
  have n2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth2
  rw [hsplit]
  rw [Submodule.coe_add, Submodule.coe_smul]
  set m := min ‖z‖ (z.re + 2 * ν * b - μ) with hm
  have hm0 : 0 ≤ m := le_min (norm_nonneg _) hκ
  have hm1 : m ≤ ‖z‖ := min_le_left _ _
  have hm2 : m ≤ z.re + 2 * ν * b - μ := min_le_right _ _
  have e1 : ‖(α * z) • (F : 𝓗)‖ = ‖z‖ * ‖α • (F : 𝓗)‖ := by
    rw [norm_smul, norm_smul, norm_mul]; ring
  have hA : m * ‖α • (F : 𝓗)‖ ≤ ‖(α * z) • (F : 𝓗)‖ := by
    rw [e1]; exact mul_le_mul_of_nonneg_right hm1 (norm_nonneg _)
  have hB : m * ‖(w : 𝓗)‖ ≤ ‖z • (w : 𝓗) - 𝐓 w‖ :=
    (mul_le_mul_of_nonneg_right hm2 (norm_nonneg _)).trans h1
  have hsq : (m * ‖α • (F : 𝓗) + (w : 𝓗)‖) ^ 2 ≤
      ‖(α * z) • (F : 𝓗) + (z • (w : 𝓗) - 𝐓 w)‖ ^ 2 := by
    rw [mul_pow, sq, sq, sq, n1, n2]
    have hA2 : (m * ‖α • (F : 𝓗)‖) ^ 2 ≤ ‖(α * z) • (F : 𝓗)‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hA 2
    have hB2 : (m * ‖(w : 𝓗)‖) ^ 2 ≤ ‖z • (w : 𝓗) - 𝐓 w‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hB 2
    nlinarith
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp hsq

/-- **`T` is closed**. -/
lemma closed (H : FuelHyp hb ν V hV hK0 hK μ F) {u : ℕ → ouDomain hb} {x y : 𝓗}
    (hu : Tendsto (fun k => (u k : 𝓗)) atTop (𝓝 x))
    (hT : Tendsto (fun k => 𝐓 (u k)) atTop (𝓝 y)) :
    ∃ hx : x ∈ ouDomain hb, 𝐓 ⟨x, hx⟩ = y := by
  have hν0 : (ν : ℂ) ≠ 0 := by exact_mod_cast H.hν.ne'
  set M := mulOp V hV hK0 hK (μ := ouMeasure b) with hM
  have hMu : Tendsto (fun k => M (u k : 𝓗)) atTop (𝓝 (M x)) := (M.continuous.tendsto x).comp hu
  set w : 𝓗 := (ν : ℂ)⁻¹ • (y - M x) with hw
  have hG : Tendsto (fun k => ouGen hb (u k)) atTop (𝓝 w) := by
    have h1 := (hT.sub hMu).const_smul (ν : ℂ)⁻¹
    refine h1.congr (fun k => ?_)
    simp only [fuelOp, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hν0, one_smul, hM]
  have hcoef : ∀ n : ℕ, ((hermiteBasis hb).repr w : ℕ → ℂ) n =
      -((2 * b * n : ℂ) * ((hermiteBasis hb).repr x : ℕ → ℂ) n) := by
    intro n
    have c1 : Tendsto (fun k => ((hermiteBasis hb).repr (ouGen hb (u k)) : ℕ → ℂ) n) atTop
        (𝓝 (((hermiteBasis hb).repr w : ℕ → ℂ) n)) := by
      simp only [HilbertBasis.repr_apply_apply]
      exact ((innerSL ℂ (hermiteBasis hb n)).continuous.tendsto w).comp hG
    have c2 : Tendsto (fun k => ((hermiteBasis hb).repr (ouGen hb (u k)) : ℕ → ℂ) n) atTop
        (𝓝 (-((2 * b * n : ℂ) * ((hermiteBasis hb).repr x : ℕ → ℂ) n))) := by
      simp only [repr_ouGen]
      refine ((continuous_const.mul continuous_id).neg.tendsto _).comp ?_
      simp only [HilbertBasis.repr_apply_apply]
      exact ((innerSL ℂ (hermiteBasis hb n)).continuous.tendsto x).comp hu
    exact tendsto_nhds_unique c1 c2
  have hx : x ∈ ouDomain hb := by
    show Memℓp _ 2
    have := (((hermiteBasis hb).repr w).2 : Memℓp _ 2).neg
    convert this using 1
    funext n
    show _ = -(((hermiteBasis hb).repr w : ℕ → ℂ) n)
    rw [hcoef]; ring
  refine ⟨hx, ?_⟩
  have hgen : ouGen hb ⟨x, hx⟩ = w := by
    apply (hermiteBasis hb).repr.injective; apply lp.ext; funext n
    rw [repr_ouGen, hcoef]
  simp only [fuelOp, hgen, hw, smul_smul, mul_inv_cancel₀ hν0, one_smul, hM]
  abel

end FuelHyp

end FuelResolvent

/-! ### Surjectivity of `z - T` and the resolvent -/

section FuelResolvent2

local notation "𝓗" => Lp ℂ 2 (ouMeasure b)

/-- `z - T` as a linear map on the domain of `T`. -/
noncomputable def fuelShift (hb : 0 < b) (ν : ℝ) (V : ℝ → ℝ) (hV : Measurable V) {K : ℝ}
    (hK0 : 0 ≤ K) (hK : ∀ x, |V x| ≤ K) (z : ℂ) : ouDomain hb →ₗ[ℂ] 𝓗 where
  toFun u := z • (u : 𝓗) - fuelOp hb ν V hV hK0 hK u
  map_add' u v := by simp only [fuelOp_add, Submodule.coe_add, smul_add]; abel
  map_smul' c u := by
    simp only [fuelOp_smul, Submodule.coe_smul, RingHom.id_apply, smul_sub, smul_comm z c]

variable {hb : 0 < b} {ν : ℝ} {V : ℝ → ℝ} {hV : Measurable V} {K : ℝ} {hK0 : 0 ≤ K}
  {hK : ∀ x, |V x| ≤ K} {μ : ℝ} {F : ouDomain hb}

local notation "𝐓" => fuelOp hb ν V hV hK0 hK
local notation "𝐋" => fuelShift hb ν V hV hK0 hK

lemma fuelShift_apply (z : ℂ) (u : ouDomain hb) : 𝐋 z u = z • (u : 𝓗) - 𝐓 u := rfl

namespace FuelHyp

lemma min_pos (z : ℂ) (hz : z ≠ 0) (hκ : 0 < z.re + 2 * ν * b - μ) :
    0 < min ‖z‖ (z.re + 2 * ν * b - μ) := lt_min (norm_pos_iff.mpr hz) hκ

lemma shift_injective (H : FuelHyp hb ν V hV hK0 hK μ F) (z : ℂ) (hz : z ≠ 0)
    (hκ : 0 < z.re + 2 * ν * b - μ) : Function.Injective (𝐋 z) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro u hu
  rw [LinearMap.mem_ker, fuelShift_apply] at hu
  have h := H.lower z hκ.le u
  rw [hu, norm_zero] at h
  have hm := min_pos (b := b) (ν := ν) (μ := μ) z hz hκ
  have : ‖(u : 𝓗)‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (u : 𝓗)]) (norm_nonneg _)
  exact Subtype.ext (norm_eq_zero.mp this)

lemma range_closed (H : FuelHyp hb ν V hV hK0 hK μ F) (z : ℂ) (hz : z ≠ 0)
    (hκ : 0 < z.re + 2 * ν * b - μ) : IsClosed ((LinearMap.range (𝐋 z) : Submodule ℂ 𝓗) : Set 𝓗) := by
  apply IsSeqClosed.isClosed
  intro x g hx hlim
  choose u hu using hx
  set m := min ‖z‖ (z.re + 2 * ν * b - μ) with hm
  have hm0 : 0 < m := min_pos z hz hκ
  have hcs : CauchySeq (fun k => (u k : 𝓗)) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hlim.cauchySeq (m * ε) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have hl := H.lower z hκ.le (u n - u N)
    have e : 𝐋 z (u n - u N) = x n - x N := by rw [map_sub, hu n, hu N]
    rw [← fuelShift_apply, e, Submodule.coe_sub] at hl
    rw [dist_eq_norm]
    have h2 := hN n hn
    rw [dist_eq_norm] at h2
    by_contra hcon
    push_neg at hcon
    have : m * ε ≤ m * ‖(u n : 𝓗) - (u N : 𝓗)‖ := mul_le_mul_of_nonneg_left hcon hm0.le
    linarith
  obtain ⟨ub, hub⟩ := cauchySeq_tendsto_of_complete hcs
  have hT : Tendsto (fun k => 𝐓 (u k)) atTop (𝓝 (z • ub - g)) := by
    have e : ∀ k, 𝐓 (u k) = z • (u k : 𝓗) - x k := by
      intro k; rw [← hu k, fuelShift_apply]; abel
    simp_rw [e]
    exact (hub.const_smul z).sub hlim
  obtain ⟨hmem, hTu⟩ := H.closed hub hT
  refine ⟨⟨ub, hmem⟩, ?_⟩
  rw [fuelShift_apply, hTu]
  abel

lemma range_dense (H : FuelHyp hb ν V hV hK0 hK μ F) (z : ℂ) (hz : z ≠ 0)
    (hκ : 0 < z.re + 2 * ν * b - μ) : (LinearMap.range (𝐋 z) : Submodule ℂ 𝓗)ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro w hw
  rw [Submodule.mem_orthogonal] at hw
  have hL : ∀ u : ouDomain hb, inner ℂ (𝐋 z u) w = 0 := fun u => hw _ (LinearMap.mem_range_self _ u)
  set M := mulOp V hV hK0 hK (μ := ouMeasure b) with hM
  set c : ℕ → ℂ := fun n => ((hermiteBasis hb).repr w : ℕ → ℂ) n with hc
  set d : ℕ → ℂ := fun n => ((hermiteBasis hb).repr (M w) : ℕ → ℂ) n with hd
  -- the coefficient relation
  have hrel : ∀ n : ℕ, conj (z + 2 * ν * b * n) * c n = d n := by
    intro n
    have h := hL ⟨_, hermiteBasis_mem_ouDomain hb n⟩
    have hT : 𝐓 ⟨_, hermiteBasis_mem_ouDomain hb n⟩ =
        (-(2 * ν * b * n : ℂ)) • hermiteBasis hb n + M (hermiteBasis hb n) := by
      rw [fuelOp, ouGen_hermite, smul_smul]; congr 2; ring
    rw [fuelShift_apply, hT, inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left,
      hM, ← inner_mulOp V hV hK0 hK] at h
    simp only [hc, hd, HilbertBasis.repr_apply_apply]
    rw [← sub_eq_zero, ← h]
    simp only [map_neg, map_mul, map_ofNat, Complex.conj_ofReal, map_natCast, map_add]
    ring
  -- `w` lies in the domain
  have hδ : 0 < min (2 * ν * b) (z.re + 2 * ν * b) := by
    have := H.hν; have := H.hμ0
    exact lt_min (by positivity) (by linarith)
  set δ := min (2 * ν * b) (z.re + 2 * ν * b) with hδdef
  have hbound : ∀ n : ℕ, ‖(2 * b * n : ℂ) * c n‖ ≤ (2 * b / δ) * ‖d n‖ := by
    intro n
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp only [Nat.cast_zero, mul_zero, zero_mul, norm_zero]; positivity
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hre : δ * n ≤ (z + 2 * ν * b * n).re := by
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.natCast_re, Complex.natCast_im, Complex.re_ofNat, Complex.im_ofNat]
      rcases le_or_gt 0 z.re with hz0 | hz0
      · have : δ ≤ 2 * ν * b := min_le_left _ _
        nlinarith
      · have : δ ≤ z.re + 2 * ν * b := min_le_right _ _
        nlinarith
    have hnorm : δ * n ≤ ‖conj (z + 2 * ν * b * n)‖ := by
      rw [Complex.norm_conj]; exact hre.trans (Complex.re_le_norm _)
    have hpos : 0 < δ * n := by positivity
    have h1 : ‖conj (z + 2 * ν * b * n)‖ * ‖c n‖ = ‖d n‖ := by rw [← norm_mul, hrel n]
    have e : ‖(2 * b * n : ℂ) * c n‖ = 2 * b * n * ‖c n‖ := by
      rw [norm_mul, show (2 * b * n : ℂ) = ((2 * b * n : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [e, div_mul_eq_mul_div, le_div_iff₀ hδ]
    have h2 : δ * n * ‖c n‖ ≤ ‖d n‖ := by
      rw [← h1]; exact mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
    nlinarith [norm_nonneg (c n)]
  have hwD : w ∈ ouDomain hb := by
    show Memℓp _ 2
    apply memℓp_gen
    rw [two_toReal]
    have hs := summable_repr_sq hb (M w)
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      (hs.mul_left ((2 * b / δ) ^ 2))
    rw [Real.rpow_two]
    calc ‖(2 * b * n : ℂ) * c n‖ ^ 2 ≤ ((2 * b / δ) * ‖d n‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hbound n) 2
      _ = (2 * b / δ) ^ 2 * ‖d n‖ ^ 2 := by ring
  -- `(conj z - T)w = 0`
  set wD : ouDomain hb := ⟨w, hwD⟩ with hwDdef
  have hadj : ∀ u : ouDomain hb, inner ℂ (u : 𝓗) (conj z • w - 𝐓 wD) = 0 := by
    intro u
    have h := hL u
    rw [fuelShift_apply, inner_sub_left, inner_smul_left,
      show inner ℂ (𝐓 u) w = inner ℂ (u : 𝓗) (𝐓 wD) from
        (inner_fuelOp hb ν V hV hK0 hK u wD).symm] at h
    rw [inner_sub_right, inner_smul_right]
    exact h
  have hzero : conj z • w - 𝐓 wD = 0 := by
    apply (hermiteBasis hb).repr.injective; apply lp.ext; funext n
    rw [map_zero, HilbertBasis.repr_apply_apply]
    exact hadj ⟨_, hermiteBasis_mem_ouDomain hb n⟩
  have hl := H.lower (conj z) (by rw [Complex.conj_re]; exact hκ.le) wD
  rw [show (wD : 𝓗) = w from rfl, hzero, norm_zero] at hl
  have hm := min_pos (b := b) (ν := ν) (μ := μ) (conj z) (by simpa using hz)
    (by rw [Complex.conj_re]; exact hκ)
  have : ‖w‖ = 0 := le_antisymm (by nlinarith [norm_nonneg w]) (norm_nonneg _)
  exact norm_eq_zero.mp this

/-- **`z - T` is surjective** (closed range with trivial orthogonal complement). -/
theorem shift_surjective (H : FuelHyp hb ν V hV hK0 hK μ F) (z : ℂ) (hz : z ≠ 0)
    (hκ : 0 < z.re + 2 * ν * b - μ) : Function.Surjective (𝐋 z) := by
  rw [← LinearMap.range_eq_top]
  have hcl := H.range_closed z hz hκ
  haveI : IsClosed ((LinearMap.range (𝐋 z) : Submodule ℂ 𝓗) : Set 𝓗) := hcl
  haveI : CompleteSpace (LinearMap.range (𝐋 z)) := IsClosed.completeSpace_coe
  exact Submodule.orthogonal_eq_bot_iff.mp (H.range_dense z hz hκ)

end FuelHyp

end FuelResolvent2

/-! ### The resolvent and the pole decomposition -/

section FuelResolvent3

local notation "𝓗" => Lp ℂ 2 (ouMeasure b)

/-- The rank-one projection `P_fg = (⟨F, g⟩/‖F‖²)F` (equation `fuelv4:residue` in the natural
space). -/
noncomputable def fuelProj (F : 𝓗) : 𝓗 →L[ℂ] 𝓗 :=
  ((((‖F‖ ^ 2 : ℝ) : ℂ))⁻¹ • innerSL ℂ F).smulRight F

lemma fuelProj_apply (F g : 𝓗) :
    fuelProj F g = (inner ℂ F g / ((‖F‖ ^ 2 : ℝ) : ℂ)) • F := by
  rw [fuelProj, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply,
    innerSL_apply_apply, smul_eq_mul, div_eq_inv_mul]

lemma inner_sub_fuelProj (F g : 𝓗) (hF : F ≠ 0) : inner ℂ F (g - fuelProj F g) = 0 := by
  rw [fuelProj_apply, inner_sub_right, inner_smul_right, inner_self_complex]
  have : ((‖F‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < ‖F‖ ^ 2 := by have := norm_pos_iff.mpr hF; positivity
    exact_mod_cast this.ne'
  field_simp; ring

lemma norm_sub_fuelProj_le (F g : 𝓗) (hF : F ≠ 0) : ‖g - fuelProj F g‖ ≤ ‖g‖ := by
  have horth : inner ℂ (fuelProj F g) (g - fuelProj F g) = 0 := by
    nth_rewrite 1 [fuelProj_apply]
    rw [inner_smul_left, inner_sub_fuelProj F g hF, mul_zero]
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [add_sub_cancel] at h
  have : ‖g - fuelProj F g‖ * ‖g - fuelProj F g‖ ≤ ‖g‖ * ‖g‖ := by
    nlinarith [mul_self_nonneg ‖fuelProj F g‖]
  nlinarith [norm_nonneg (g - fuelProj F g), norm_nonneg g]

variable {hb : 0 < b} {ν : ℝ} {V : ℝ → ℝ} {hV : Measurable V} {K : ℝ} {hK0 : 0 ≤ K}
  {hK : ∀ x, |V x| ≤ K} {μ : ℝ} {F : ouDomain hb}

local notation "𝐓" => fuelOp hb ν V hV hK0 hK
local notation "𝐋" => fuelShift hb ν V hV hK0 hK

namespace FuelHyp

/-- The domain isomorphism `z - T : D ≃ 𝓗`. -/
noncomputable def shiftEquiv (H : FuelHyp hb ν V hV hK0 hK μ F) (z : ℂ) (hz : z ≠ 0)
    (hκ : 0 < z.re + 2 * ν * b - μ) : ouDomain hb ≃ₗ[ℂ] 𝓗 :=
  LinearEquiv.ofBijective (𝐋 z) ⟨H.shift_injective z hz hκ, H.shift_surjective z hz hκ⟩

/-- **The resolvent** `(z - T)⁻¹` as a bounded operator on `𝓗`. -/
noncomputable def resolvent (H : FuelHyp hb ν V hV hK0 hK μ F) (z : ℂ) (hz : z ≠ 0)
    (hκ : 0 < z.re + 2 * ν * b - μ) : 𝓗 →L[ℂ] 𝓗 :=
  LinearMap.mkContinuous ((ouDomain hb).subtype ∘ₗ (H.shiftEquiv z hz hκ).symm.toLinearMap)
    (min ‖z‖ (z.re + 2 * ν * b - μ))⁻¹ (fun g => by
      have hm := min_pos (b := b) (ν := ν) (μ := μ) z hz hκ
      have hl := H.lower z hκ.le ((H.shiftEquiv z hz hκ).symm g)
      have e : 𝐋 z ((H.shiftEquiv z hz hκ).symm g) = g :=
        (H.shiftEquiv z hz hκ).apply_symm_apply g
      rw [← fuelShift_apply, e] at hl
      simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
        LinearEquiv.coe_coe]
      rw [inv_mul_eq_div, le_div_iff₀ hm]
      linarith)

lemma resolvent_mem (H : FuelHyp hb ν V hV hK0 hK μ F) (z : ℂ) (hz : z ≠ 0)
    (hκ : 0 < z.re + 2 * ν * b - μ) (g : 𝓗) : H.resolvent z hz hκ g ∈ ouDomain hb :=
  ((H.shiftEquiv z hz hκ).symm g).2

/-- `(z - T)(z - T)⁻¹ = I`. -/
lemma shift_resolvent (H : FuelHyp hb ν V hV hK0 hK μ F) (z : ℂ) (hz : z ≠ 0)
    (hκ : 0 < z.re + 2 * ν * b - μ) (g : 𝓗) :
    𝐋 z ⟨_, H.resolvent_mem z hz hκ g⟩ = g :=
  (H.shiftEquiv z hz hκ).apply_symm_apply g

/-- `(z - T)⁻¹(z - T) = I` on the domain. -/
lemma resolvent_shift (H : FuelHyp hb ν V hV hK0 hK μ F) (z : ℂ) (hz : z ≠ 0)
    (hκ : 0 < z.re + 2 * ν * b - μ) (u : ouDomain hb) :
    H.resolvent z hz hκ (𝐋 z u) = u := by
  show (((H.shiftEquiv z hz hκ).symm (𝐋 z u) : ouDomain hb) : 𝓗) = u
  congr 1
  exact (H.shiftEquiv z hz hκ).symm_apply_apply u

lemma norm_resolvent_le (H : FuelHyp hb ν V hV hK0 hK μ F) (z : ℂ) (hz : z ≠ 0)
    (hκ : 0 < z.re + 2 * ν * b - μ) :
    ‖H.resolvent z hz hκ‖ ≤ (min ‖z‖ (z.re + 2 * ν * b - μ))⁻¹ :=
  LinearMap.mkContinuous_norm_le _ (inv_nonneg.mpr (min_pos (b := b) (ν := ν) (μ := μ) z hz hκ).le) _

/-- `(z - T)⁻¹F = z⁻¹F`. -/
lemma resolvent_F (H : FuelHyp hb ν V hV hK0 hK μ F) (z : ℂ) (hz : z ≠ 0)
    (hκ : 0 < z.re + 2 * ν * b - μ) (c : ℂ) :
    H.resolvent z hz hκ (c • (F : 𝓗)) = (z⁻¹ * c) • (F : 𝓗) := by
  have e : 𝐋 z ((z⁻¹ * c) • F) = c • (F : 𝓗) := by
    rw [fuelShift_apply, fuelOp_smul, H.hF, smul_zero, sub_zero, Submodule.coe_smul, smul_smul,
      ← mul_assoc, mul_inv_cancel₀ hz, one_mul]
  rw [← e, H.resolvent_shift, Submodule.coe_smul]

/-- **The regular part maps into `F^⊥`** with `(Re z + 2νb - μ)‖R(z)g‖ ≤ ‖g‖` for `g ⊥ F`. -/
lemma resolvent_perp (H : FuelHyp hb ν V hV hK0 hK μ F) (z : ℂ) (hz : z ≠ 0)
    (hκ : 0 < z.re + 2 * ν * b - μ) (g : 𝓗) (hg : inner ℂ (F : 𝓗) g = 0) :
    inner ℂ (F : 𝓗) (H.resolvent z hz hκ g) = 0 ∧
      (z.re + 2 * ν * b - μ) * ‖H.resolvent z hz hκ g‖ ≤ ‖g‖ := by
  set u : ouDomain hb := ⟨_, H.resolvent_mem z hz hκ g⟩ with hu
  have hLu := H.shift_resolvent z hz hκ g
  have hperp : inner ℂ (F : 𝓗) (u : 𝓗) = 0 := by
    have h1 : inner ℂ (F : 𝓗) (𝐋 z u) = z * inner ℂ (F : 𝓗) (u : 𝓗) := by
      rw [fuelShift_apply, inner_sub_right, inner_smul_right, inner_fuelOp, H.hF,
        inner_zero_left, sub_zero]
    rw [hLu, hg] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left hz
  refine ⟨hperp, ?_⟩
  have hl := fuelOp_lower_perp (hb := hb) (hV := hV) (hK0 := hK0) (hK := hK) H.hν.le H.hVμ
    H.hgap.le F H.hF H.hF0 z u hperp
  rw [← fuelShift_apply, hLu] at hl
  exact hl

/-- **The pole decomposition** (Theorem `fuelv4:theorem`, equation `fuelv4:natural-resolvent`):
`(z - T)⁻¹ = z⁻¹P_f + R(z)` with `R(z) = (z - T)⁻¹(I - P_f)` mapping into `F^⊥` and
`‖R(z)‖ ≤ 1/(Re z + 2νb - μ)`. -/
theorem pole_decomposition (H : FuelHyp hb ν V hV hK0 hK μ F) (z : ℂ) (hz : z ≠ 0)
    (hκ : 0 < z.re + 2 * ν * b - μ) :
    H.resolvent z hz hκ = z⁻¹ • fuelProj (F : 𝓗) +
        (H.resolvent z hz hκ).comp (ContinuousLinearMap.id ℂ 𝓗 - fuelProj (F : 𝓗)) ∧
      (∀ g, inner ℂ (F : 𝓗) ((H.resolvent z hz hκ).comp
        (ContinuousLinearMap.id ℂ 𝓗 - fuelProj (F : 𝓗)) g) = 0) ∧
      ‖(H.resolvent z hz hκ).comp (ContinuousLinearMap.id ℂ 𝓗 - fuelProj (F : 𝓗))‖ ≤
        (z.re + 2 * ν * b - μ)⁻¹ := by
  have hFne := H.F_ne
  refine ⟨?_, ?_, ?_⟩
  · ext g : 1
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply,
      map_sub]
    rw [fuelProj_apply, H.resolvent_F z hz hκ, smul_smul]
    abel
  · intro g
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.id_apply]
    exact (H.resolvent_perp z hz hκ _ (inner_sub_fuelProj _ g hFne)).1
  · refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hκ.le) fun g => ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.id_apply]
    have h := (H.resolvent_perp z hz hκ _ (inner_sub_fuelProj _ g hFne)).2
    have h2 := norm_sub_fuelProj_le (F : 𝓗) g hFne
    rw [inv_mul_eq_div, le_div_iff₀ hκ]
    linarith

/-- **Theorem `fuelv4:theorem`, the natural-space resolvent bound**: with `a = νb` and
`0 ≤ μ ≤ a/2`, for `0 < |z| ≤ a/2`: `(z - T)⁻¹ = z⁻¹P_f + R(z)`, `‖R(z)‖ ≤ a⁻¹`. -/
theorem natural_resolvent (H : FuelHyp hb ν V hV hK0 hK μ F) (hμ : μ ≤ ν * b / 2) (z : ℂ)
    (hz : z ≠ 0) (hzs : ‖z‖ ≤ ν * b / 2) :
    ∃ hκ : 0 < z.re + 2 * ν * b - μ,
      H.resolvent z hz hκ = z⁻¹ • fuelProj (F : 𝓗) +
        (H.resolvent z hz hκ).comp (ContinuousLinearMap.id ℂ 𝓗 - fuelProj (F : 𝓗)) ∧
      ‖(H.resolvent z hz hκ).comp (ContinuousLinearMap.id ℂ 𝓗 - fuelProj (F : 𝓗))‖ ≤
        (ν * b)⁻¹ := by
  have hνb : 0 < ν * b := mul_pos H.hν hb
  have h1 := Complex.abs_re_le_norm z
  have h2 := neg_abs_le z.re
  have hκa : ν * b ≤ z.re + 2 * ν * b - μ := by linarith
  have hκ : 0 < z.re + 2 * ν * b - μ := by linarith
  obtain ⟨hd, -, hn⟩ := H.pole_decomposition z hz hκ
  exact ⟨hκ, hd, hn.trans (inv_anti₀ hνb hκa)⟩

end FuelHyp

end FuelResolvent3

/-! ### The fuel profile: Theorem `fuelv4:theorem` in the natural space -/

section Profile

variable {a ν μ KE : ℝ} {E f f₁ f₂ : ℝ → ℝ}

/-- The fuel coefficient `V = μ - E` is bounded by `|μ| + K_E`. -/
lemma fuel_V_bound (hE0 : ∀ x, 0 ≤ E x) (hEK : ∀ x, E x ≤ KE) (x : ℝ) :
    |μ - E x| ≤ |μ| + KE := by
  have h1 := hE0 x; have h2 := hEK x
  rw [abs_le]; constructor
  · have := neg_abs_le μ; linarith
  · have := le_abs_self μ; linarith

lemma fuel_K_nonneg (hE0 : ∀ x, 0 ≤ E x) (hEK : ∀ x, E x ≤ KE) : 0 ≤ |μ| + KE := by
  have := hE0 0; have := hEK 0; have := abs_nonneg μ; linarith

/-- **The fuel profile satisfies the standing hypotheses** (Theorem `fuelv4:theorem`): for a
positive classical Neumann solution `f` of `νf'' - axf' + (μ - E)f = 0` with polynomial growth,
`0 ≤ E ≤ K_E`, `0 ≤ μ < 2a`, the element `F = f` of `X_ν = L²(e^{-ax²/(2ν)})` lies in the domain,
`T_νF = 0`, and `⟨h₀, F⟩ > 0`. -/
theorem fuelHyp_of_profile (ha : 0 < a) (hν : 0 < ν) (hμ0 : 0 ≤ μ) (hμ : μ < 2 * a)
    (hEm : Measurable E) (hE0 : ∀ x, 0 ≤ E x) (hEK : ∀ x, E x ≤ KE)
    (h : ClassicalNeumann f f₁ f₂)
    (hode : ∀ x, 0 < x → ν * f₂ x - a * x * f₁ x + (μ - E x) * f x = 0)
    (hpos : ∀ x, 0 < x → 0 < f x) :
    FuelHyp (div_pos ha hν) ν (fun x => μ - E x) (measurable_const.sub hEm)
      (fuel_K_nonneg hE0 hEK) (fuel_V_bound hE0 hEK) μ
      ⟨h.toH (div_pos ha hν), h.mem_ouDomain (div_pos ha hν)⟩ := by
  set b := a / ν with hbdef
  have hb : 0 < b := div_pos ha hν
  have hνb : ν * b = a := by rw [hbdef]; field_simp
  refine ⟨hν, hμ0, fun x => by linarith [hE0 x], by linarith, ?_, ?_⟩
  · -- `T_νF = 0`
    rw [fuelOp]
    simp only []
    rw [h.ouGen_eq hb, Lp.eq_zero_iff_ae_eq_zero]
    filter_upwards [Lp.coeFn_add ((ν : ℂ) • h.ouH hb) (mulOp (fun x => μ - E x)
        (measurable_const.sub hEm) (fuel_K_nonneg hE0 hEK) (fuel_V_bound hE0 hEK) (h.toH hb)),
      Lp.coeFn_smul (ν : ℂ) (h.ouH hb), mulOp_ae (fun x => μ - E x) (measurable_const.sub hEm)
        (fuel_K_nonneg hE0 hEK) (fuel_V_bound hE0 hEK) (h.toH hb),
      (memLp_complex (h.memLp0 hb)).coeFn_toLp, (memLp_complex (h.memLpOU hb)).coeFn_toLp,
      ae_ouMeasure_of_pos (b := b) fun x hx => hode x hx] with x h1 h2 h3 h4 h5 h6
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, smul_eq_mul]
    rw [show ((h.ouH hb : Lp ℂ 2 (ouMeasure b)) : ℝ → ℂ) x = ((f₂ x - b * x * f₁ x : ℝ) : ℂ)
      from h5, show ((h.toH hb : Lp ℂ 2 (ouMeasure b)) : ℝ → ℂ) x = ((f x : ℝ) : ℂ) from h4]
    simp only [Pi.zero_apply]
    have e : ν * (f₂ x - b * x * f₁ x) + (μ - E x) * f x = 0 := by
      rw [← h6]; rw [← hνb]; ring
    have e2 : ((ν : ℂ) * ((f₂ x - b * x * f₁ x : ℝ) : ℂ) + ((μ - E x : ℝ) : ℂ) * ((f x : ℝ) : ℂ)) =
        ((ν * (f₂ x - b * x * f₁ x) + (μ - E x) * f x : ℝ) : ℂ) := by push_cast; ring
    rw [e2, e, Complex.ofReal_zero]
  · -- `⟨h₀, F⟩ > 0`
    show ((hermiteBasis hb).repr (h.toH hb) : ℕ → ℂ) 0 ≠ 0
    rw [h.repr_toH hb]
    have hint : IntegrableOn (fun x => ouW b x * (f x * hermFun b 0 x)) (Ioi 0) :=
      integrableOn_ouW_mul_of_memLp hb (h.memLp0 hb) (memLp_hermFun_real hb 0)
    have hc := hermC_pos hb 0
    have hpos' : ∀ x ∈ Ioi (0 : ℝ), 0 < ouW b x * (f x * hermFun b 0 x) := by
      intro x hx
      rw [hermFun_zero]
      have := hpos x hx
      have := ouW_pos b x
      positivity
    have hI : 0 < ∫ x in Ioi 0, ouW b x * (f x * hermFun b 0 x) := by
      rw [integral_pos_iff_support_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => (hpos' x hx).le) hint]
      have hsub : Ioi (0 : ℝ) ⊆ Function.support (fun x => ouW b x * (f x * hermFun b 0 x)) :=
        fun x hx => (hpos' x hx).ne'
      calc (0 : ENNReal) < volume.restrict (Ioi (0 : ℝ)) (Ioi 0) := by
            rw [Measure.restrict_apply measurableSet_Ioi, Set.inter_self, Real.volume_Ioi]
            exact ENNReal.zero_lt_top
        _ ≤ _ := measure_mono hsub
    exact Complex.ofReal_ne_zero.mpr hI.ne'

/-- **Theorem `fuelv4:theorem` in the natural fuel space `X_ν`** (packaged): the realization
`T_ν = ν∂² - ax∂ + μ - E` (Hermite domain of the Ornstein–Uhlenbeck operator of parameter `a/ν`)
is symmetric, `T_νf = 0`, every eigenvalue is real, the kernel is `ℂf`, every other eigenvalue
is `≤ -(2a - μ)`; for `0 < |z| ≤ a/2` (and `μ ≤ a/2`), `z - T_ν` is invertible and
`(z - T_ν)⁻¹ = z⁻¹P_f + R_ν(z)` with `‖R_ν(z)‖ ≤ a⁻¹`. -/
theorem fuelv4_natural (ha : 0 < a) (hν : 0 < ν) (hμ0 : 0 ≤ μ) (hμ : μ ≤ a / 2)
    (hEm : Measurable E) (hE0 : ∀ x, 0 ≤ E x) (hEK : ∀ x, E x ≤ KE)
    (h : ClassicalNeumann f f₁ f₂)
    (hode : ∀ x, 0 < x → ν * f₂ x - a * x * f₁ x + (μ - E x) * f x = 0)
    (hpos : ∀ x, 0 < x → 0 < f x) (z : ℂ) (hz : z ≠ 0) (hzs : ‖z‖ ≤ a / 2) :
    let hb := div_pos ha hν
    let F : ouDomain hb := ⟨h.toH hb, h.mem_ouDomain hb⟩
    let T := fuelOp hb ν (fun x => μ - E x) (measurable_const.sub hEm)
      (fuel_K_nonneg hE0 hEK) (fuel_V_bound hE0 hEK)
    T F = 0 ∧
    (∀ (u : ouDomain hb), (u : Lp ℂ 2 (ouMeasure (a / ν))) ≠ 0 → ∀ l : ℂ,
      T u = l • (u : Lp ℂ 2 (ouMeasure (a / ν))) →
        l.im = 0 ∧ (l = 0 → ∃ c : ℂ, (u : Lp ℂ 2 (ouMeasure (a / ν))) =
          c • (F : Lp ℂ 2 (ouMeasure (a / ν)))) ∧ (l ≠ 0 → l.re ≤ -(2 * a - μ))) ∧
    ∃ H : FuelHyp hb ν (fun x => μ - E x) (measurable_const.sub hEm) (fuel_K_nonneg hE0 hEK)
        (fuel_V_bound hE0 hEK) μ F,
      ∃ hκ : 0 < z.re + 2 * ν * (a / ν) - μ,
        H.resolvent z hz hκ = z⁻¹ • fuelProj (F : Lp ℂ 2 (ouMeasure (a / ν))) +
          (H.resolvent z hz hκ).comp (ContinuousLinearMap.id ℂ _ -
            fuelProj (F : Lp ℂ 2 (ouMeasure (a / ν)))) ∧
        ‖(H.resolvent z hz hκ).comp (ContinuousLinearMap.id ℂ _ -
            fuelProj (F : Lp ℂ 2 (ouMeasure (a / ν))))‖ ≤ a⁻¹ := by
  intro hb F T
  have hνb : ν * (a / ν) = a := by field_simp
  have hνb2 : 2 * ν * (a / ν) = 2 * a := by field_simp
  have H := fuelHyp_of_profile ha hν hμ0 (by linarith) hEm hE0 hEK h hode hpos
  refine ⟨H.hF, ?_, H, ?_⟩
  · intro u hu l hl
    have := fuelOp_eigen (hb := hb) H.hν.le H.hVμ H.hgap F H.hF H.hF0 u hu l hl
    rw [hνb2] at this
    exact this
  · obtain ⟨hκ, hd, hn⟩ := H.natural_resolvent (by rw [hνb]; exact hμ) z hz (by rw [hνb]; exact hzs)
    rw [hνb] at hn
    exact ⟨hκ, hd, hn⟩

end Profile

end ThermoBlowup
