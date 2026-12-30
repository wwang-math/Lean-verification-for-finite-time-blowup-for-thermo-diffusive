/-
# Theorem `fuelcommonv4:resolvent` for the constructed profile: the hypotheses `CommonHyp`

For a classical profile `f` (`C²` on `[0, ∞)`, `f'(0) = 0`, polynomial growth, `f > 0`) solving
`νf'' - axf' + (μ - E)f = 0` with `0 ≤ E` bounded, this file verifies, in the Hermite realization
of `T_m = ν∂² - ax∂ + μ - E` on `X = L²((0, ∞), e^{-ax²/2})`:
* `T_mf = 0`: classical functions lie in the Hermite domain and `T_m` acts on them by the
  classical expression; the dilation `x∂` has Hermite coefficients
  `(xφ')ₖ = 2kcₖ + √((2k+2)(2k+1))cₖ₊₁` (integration by parts against `xhₖm`, with the Hermite
  identity `X²Heₙ - Heₙ - XHeₙ' = Heₙ₊₂ + nHeₙ`);
* `h = fm_ν/m` is a left null vector: `⟨h, T_mu⟩ = ∑ cₙ⟨h, T_mhₙ⟩` on the domain, and
  `⟨h, T_mhₙ⟩ = ∫(T_mhₙ)fm_ν = 0` by the symmetric integration by parts in the weight `m_ν`;
* `⟨h, f⟩ = ∫f²m_ν > 0`;
* `C_h ≤ 2` in the `L²` normalization is the constraint constant of Lemma `fuelcommonv4:core`.
-/
import ThermoBlowup.FuelCommon
import ThermoBlowup.CoreConstraint

open Polynomial Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate

namespace ThermoBlowup

/-! ### The adjoint dilation identity for the Hermite functions -/

/-- **`X²Heₙ - Heₙ - XHeₙ' = Heₙ₊₂ + nHeₙ`**. -/
theorem hermite_adj_dilation (n : ℕ) :
    X ^ 2 * hermite n - hermite n - X * derivative (hermite n) =
      hermite (n + 2) + (n : ℤ[X]) * hermite n := by
  rw [hermite_rec n, hermite_succ n]; ring

/-- **The adjoint dilation identity** `ax²hₙ - hₙ - xhₙ' = 2nhₙ + √((2n+2)(2n+1))hₙ₊₁`
(`(x∂)^*hₙ = -(xmhₙ)'/m`). -/
theorem hermFun_adj_dilation {a : ℝ} (ha : 0 < a) (n : ℕ) (x : ℝ) :
    a * x ^ 2 * hermFun a n x - hermFun a n x - x * hermDeriv a n x =
      2 * n * hermFun a n x + √((2 * (n : ℝ) + 2) * (2 * n + 1)) * hermFun a (n + 1) x := by
  have hp := congrArg (aeval (√a * x)) (hermite_adj_dilation (2 * n))
  simp only [map_sub, map_add, map_mul, map_pow, aeval_X, map_natCast] at hp
  have hc := hermC_shift ha n
  have hc0 := hermC_pos ha n
  have hc1 := hermC_pos ha (n + 1)
  have hsa : √a * √a = a := Real.mul_self_sqrt ha.le
  set s := √((2 * (n : ℝ) + 2) * (2 * n + 1)) with hs
  have hs2 : s * s = (2 * (n : ℝ) + 2) * (2 * n + 1) := Real.mul_self_sqrt (by positivity)
  have hspos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hcs : hermC a (n + 1) = s * hermC a n := by
    have h1 : (2 * (n : ℝ) + 2) * (2 * n + 1) * hermC a n = s * hermC a (n + 1) := by
      rw [← hc]; field_simp
    have h2 : s * (s * hermC a n) = s * hermC a (n + 1) := by rw [← mul_assoc, hs2]; exact h1
    exact (mul_left_cancel₀ hspos.ne' h2).symm
  unfold hermFun hermDeriv
  rw [hcs, show 2 * (n + 1) = 2 * n + 2 by ring]
  have hsq : (√a * x) ^ 2 = a * x ^ 2 := by rw [mul_pow, Real.sq_sqrt ha.le]
  rw [hsq] at hp
  push_cast at hp
  set P := aeval (√a * x) (hermite (2 * n)) with hP
  set D := aeval (√a * x) (derivative (hermite (2 * n))) with hD
  set Q := aeval (√a * x) (hermite (2 * n + 2)) with hQ
  have hc0' := hc0.ne'
  have hs0 := hspos.ne'
  field_simp
  linear_combination hp

/-! ### The dilation `x∂` on classical functions -/

namespace ClassicalNeumann

variable {b : ℝ} {φ φ₁ φ₂ : ℝ → ℝ}

lemma growth_x (h : ClassicalNeumann φ φ₁ φ₂) :
    ∃ C : ℝ, ∃ k : ℕ, ∀ x, 0 < x → |x * φ x| ≤ C * (1 + x) ^ k ∧ |x * φ₁ x| ≤ C * (1 + x) ^ k := by
  obtain ⟨C, k, hC⟩ := h.growth
  refine ⟨C, k + 1, fun x hx => ?_⟩
  obtain ⟨h0, h1, -⟩ := hC x hx
  have hx1 : x ≤ 1 + x := by linarith
  constructor
  · rw [abs_mul, abs_of_pos hx]
    calc x * |φ x| ≤ (1 + x) * (C * (1 + x) ^ k) :=
          mul_le_mul hx1 h0 (abs_nonneg _) (by linarith)
      _ = C * (1 + x) ^ (k + 1) := by ring
  · rw [abs_mul, abs_of_pos hx]
    calc x * |φ₁ x| ≤ (1 + x) * (C * (1 + x) ^ k) :=
          mul_le_mul hx1 h1 (abs_nonneg _) (by linarith)
      _ = C * (1 + x) ^ (k + 1) := by ring

lemma memLpX0 (hb : 0 < b) (h : ClassicalNeumann φ φ₁ φ₂) :
    MemLp (fun x => x * φ x) 2 (ouMeasure b) := by
  obtain ⟨C, k, hC⟩ := h.growth_x
  exact memLp_of_poly_growth hb (aestronglyMeasurable_ouMeasure_of_continuousOn
    (continuousOn_id.mul h.cont0)) (fun x hx => (hC x hx).1)

lemma memLpX1 (hb : 0 < b) (h : ClassicalNeumann φ φ₁ φ₂) :
    MemLp (fun x => x * φ₁ x) 2 (ouMeasure b) := by
  obtain ⟨C, k, hC⟩ := h.growth_x
  exact memLp_of_poly_growth hb (aestronglyMeasurable_ouMeasure_of_continuousOn
    (continuousOn_id.mul h.cont1)) (fun x hx => (hC x hx).2)

/-- **Integration by parts for the dilation**:
`∫_0^∞ xφ'hₙm = 2n∫_0^∞ φhₙm + √((2n+2)(2n+1))∫_0^∞ φhₙ₊₁m`. -/
theorem ibp_dilation (hb : 0 < b) (h : ClassicalNeumann φ φ₁ φ₂) (n : ℕ) :
    ∫ x in Ioi 0, ouW b x * ((x * φ₁ x) * hermFun b n x) =
      2 * n * (∫ x in Ioi 0, ouW b x * (φ x * hermFun b n x)) +
        √((2 * (n : ℝ) + 2) * (2 * n + 1)) *
          ∫ x in Ioi 0, ouW b x * (φ x * hermFun b (n + 1) x) := by
  set s := √((2 * (n : ℝ) + 2) * (2 * n + 1)) with hs
  have hψ := memLp_hermFun_real hb n
  have hψ' := memLp_hermFun_real hb (n + 1)
  have h0 := h.memLp0 hb
  have hx0 := h.memLpX0 hb
  have hx1 := h.memLpX1 hb
  have hF : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun x => ouW b x * ((x * φ x) * hermFun b n x))
      (ouW b x * ((x * φ₁ x) * hermFun b n x) -
        (2 * n * (ouW b x * (φ x * hermFun b n x)) +
          s * (ouW b x * (φ x * hermFun b (n + 1) x)))) x := by
    intro x hx
    have := (hasDerivAt_ouW b x).fun_mul (((hasDerivAt_id' x).fun_mul (h.deriv1 x hx)).fun_mul
      (hasDerivAt_hermFun hb.le n x))
    have hd := hermFun_adj_dilation hb n x
    refine this.congr_deriv ?_
    linear_combination (-(ouW b x * φ x)) * hd
  have iF : IntegrableOn (fun x => ouW b x * ((x * φ x) * hermFun b n x)) (Ioi 0) :=
    integrableOn_ouW_mul_of_memLp hb hx0 hψ
  have iA : IntegrableOn (fun x => ouW b x * ((x * φ₁ x) * hermFun b n x)) (Ioi 0) :=
    integrableOn_ouW_mul_of_memLp hb hx1 hψ
  have iC : IntegrableOn (fun x => ouW b x * (φ x * hermFun b n x)) (Ioi 0) :=
    integrableOn_ouW_mul_of_memLp hb h0 hψ
  have iD : IntegrableOn (fun x => ouW b x * (φ x * hermFun b (n + 1) x)) (Ioi 0) :=
    integrableOn_ouW_mul_of_memLp hb h0 hψ'
  have iCD : IntegrableOn (fun x => 2 * n * (ouW b x * (φ x * hermFun b n x)) +
      s * (ouW b x * (φ x * hermFun b (n + 1) x))) (Ioi 0) :=
    (iC.const_mul (2 * n)).add (iD.const_mul s)
  have iF' := iA.sub iCD
  have tF := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hF iF' iF
  have cF : ContinuousWithinAt (fun x => ouW b x * ((x * φ x) * hermFun b n x)) (Ici 0) 0 :=
    ((continuous_ouW b).continuousWithinAt).mul ((continuousWithinAt_id.mul
      (h.cont0 0 self_mem_Ici)).mul (continuous_hermFun b n).continuousWithinAt)
  have eF := integral_Ioi_of_hasDerivAt_of_tendsto cF hF iF' tF
  simp only [zero_mul, mul_zero, sub_zero] at eF
  rw [integral_sub iA iCD, integral_add (iC.const_mul _) (iD.const_mul _), integral_const_mul,
    integral_const_mul] at eF
  linarith

/-- `xφ'` as an element of `𝓗`. -/
noncomputable def dilH (hb : 0 < b) (h : ClassicalNeumann φ φ₁ φ₂) : Lp ℂ 2 (ouMeasure b) :=
  (memLp_complex (h.memLpX1 hb)).toLp _

/-- **The Hermite coefficients of the dilation**: `(xφ')ₙ = 2ncₙ + √((2n+2)(2n+1))cₙ₊₁`. -/
lemma repr_dilH (hb : 0 < b) (h : ClassicalNeumann φ φ₁ φ₂) (n : ℕ) :
    ((hermiteBasis hb).repr (h.dilH hb) : ℕ → ℂ) n =
      (2 * n : ℂ) * ((hermiteBasis hb).repr (h.toH hb) : ℕ → ℂ) n +
        ((√((2 * (n : ℝ) + 2) * (2 * n + 1)) : ℝ) : ℂ) *
          ((hermiteBasis hb).repr (h.toH hb) : ℕ → ℂ) (n + 1) := by
  refine (repr_toLp_real hb (memLp_complex (h.memLpX1 hb)) n).trans ?_
  rw [repr_toH, repr_toH]
  have e := h.ibp_dilation hb n
  have e2 : ∫ x in Ioi 0, ouW b x * (hermFun b n x * (x * φ₁ x)) =
      ∫ x in Ioi 0, ouW b x * ((x * φ₁ x) * hermFun b n x) := by
    congr 1; funext x; ring
  rw [e2, e]; push_cast; ring

end ClassicalNeumann

/-! ### The common-weight operator on classical functions -/

section Classical

variable {a : ℝ} (ha : 0 < a) {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (V : ℝ → ℝ)
  (hV : Measurable V) {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ x, |V x| ≤ K)
  {φ φ₁ φ₂ : ℝ → ℝ}

/-- **`T_mφ = ν(φ'' - axφ') - (1 - ν)a·xφ' + Vφ`** for classical Neumann functions. -/
theorem commonOp_classical (h : ClassicalNeumann φ φ₁ φ₂) :
    commonOp ha hν1 hν2 V hV hK0 hK ⟨h.toH ha, h.mem_ouDomain ha⟩ =
      (ν : ℂ) • h.ouH ha - (((1 - ν) * a : ℝ) : ℂ) • h.dilH ha +
        mulOp V hV hK0 hK (h.toH ha) := by
  apply (hermiteBasis ha).repr.injective; apply lp.ext; funext n
  rw [repr_commonOp]
  simp only [map_add, map_sub, map_smul, lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [h.repr_ouH, h.repr_dilH]
  change -(2 * a * n : ℂ) * ((hermiteBasis ha).repr (h.toH ha) : ℕ → ℂ) n - _ * _ * _ *
    ((hermiteBasis ha).repr (h.toH ha) : ℕ → ℂ) (n + 1) + _ = _
  push_cast; ring

end Classical


/-! ### Classical functions: the Lebesgue form of `T_m` -/

namespace ClassicalNeumann

variable {b : ℝ} {φ φ₁ φ₂ : ℝ → ℝ}

lemma memLpV (hb : 0 < b) (h : ClassicalNeumann φ φ₁ φ₂) {V : ℝ → ℝ} (hV : Measurable V)
    {K : ℝ} (hK : ∀ x, |V x| ≤ K) : MemLp (fun x => V x * φ x) 2 (ouMeasure b) :=
  MemLp.of_le_mul (h.memLp0 hb) (hV.aestronglyMeasurable.mul (h.memLp0 hb).aestronglyMeasurable)
    (ae_of_all _ fun x => by
      rw [norm_mul, Real.norm_eq_abs (V x)]
      exact mul_le_mul_of_nonneg_right (hK x) (norm_nonneg _))

lemma memLpT (hb : 0 < b) (h : ClassicalNeumann φ φ₁ φ₂) {V : ℝ → ℝ} (hV : Measurable V)
    {K : ℝ} (hK : ∀ x, |V x| ≤ K) (ν : ℝ) :
    MemLp (fun x => ν * φ₂ x - b * x * φ₁ x + V x * φ x) 2 (ouMeasure b) := by
  have h1 := (h.memLpOU hb).const_mul ν
  have h2 := (h.memLpX1 hb).const_mul ((1 - ν) * b)
  have := (h1.sub h2).add (h.memLpV hb hV hK)
  convert this using 1
  funext x; simp only [Pi.add_apply, Pi.sub_apply]; ring

/-- **Symmetric integration by parts in the weight `e^{-bx²/2}`**: for two classical Neumann
functions, `∫_0^∞ (φ'' - bxφ')ψm = ∫_0^∞ φ(ψ'' - bxψ')m`. -/
theorem ibp_symm (hb : 0 < b) {ψ ψ₁ ψ₂ : ℝ → ℝ} (hφ : ClassicalNeumann φ φ₁ φ₂)
    (hψ : ClassicalNeumann ψ ψ₁ ψ₂) :
    ∫ x in Ioi 0, ouW b x * ((φ₂ x - b * x * φ₁ x) * ψ x) =
      ∫ x in Ioi 0, ouW b x * (φ x * (ψ₂ x - b * x * ψ₁ x)) := by
  have a0 := hφ.memLp0 hb
  have a1 := hφ.memLp1 hb
  have aA := hφ.memLpOU hb
  have b0 := hψ.memLp0 hb
  have b1 := hψ.memLp1 hb
  have bA := hψ.memLpOU hb
  have hF : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun x => ouW b x * (φ₁ x * ψ x))
      (ouW b x * ((φ₂ x - b * x * φ₁ x) * ψ x) + ouW b x * (φ₁ x * ψ₁ x)) x := by
    intro x hx
    have := (hasDerivAt_ouW b x).fun_mul ((hφ.deriv2 x hx).fun_mul (hψ.deriv1 x hx))
    refine this.congr_deriv ?_; ring
  have hG : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun x => ouW b x * (φ x * ψ₁ x))
      (ouW b x * (φ₁ x * ψ₁ x) + ouW b x * (φ x * (ψ₂ x - b * x * ψ₁ x))) x := by
    intro x hx
    have := (hasDerivAt_ouW b x).fun_mul ((hφ.deriv1 x hx).fun_mul (hψ.deriv2 x hx))
    refine this.congr_deriv ?_; ring
  have iF := integrableOn_ouW_mul_of_memLp hb a1 b0
  have iG := integrableOn_ouW_mul_of_memLp hb a0 b1
  have iA := integrableOn_ouW_mul_of_memLp hb aA b0
  have iB := integrableOn_ouW_mul_of_memLp hb a1 b1
  have iC := integrableOn_ouW_mul_of_memLp hb a0 bA
  have iF' : IntegrableOn (fun x => ouW b x * ((φ₂ x - b * x * φ₁ x) * ψ x) +
      ouW b x * (φ₁ x * ψ₁ x)) (Ioi 0) := iA.add iB
  have iG' : IntegrableOn (fun x => ouW b x * (φ₁ x * ψ₁ x) +
      ouW b x * (φ x * (ψ₂ x - b * x * ψ₁ x))) (Ioi 0) := iB.add iC
  have tF := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hF iF' iF
  have tG := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hG iG' iG
  have cF : ContinuousWithinAt (fun x => ouW b x * (φ₁ x * ψ x)) (Ici 0) 0 :=
    ((continuous_ouW b).continuousWithinAt).mul ((hφ.cont1 0 self_mem_Ici).mul
      (hψ.cont0 0 self_mem_Ici))
  have cG : ContinuousWithinAt (fun x => ouW b x * (φ x * ψ₁ x)) (Ici 0) 0 :=
    ((continuous_ouW b).continuousWithinAt).mul ((hφ.cont0 0 self_mem_Ici).mul
      (hψ.cont1 0 self_mem_Ici))
  have eF := integral_Ioi_of_hasDerivAt_of_tendsto cF hF iF' tF
  have eG := integral_Ioi_of_hasDerivAt_of_tendsto cG hG iG' tG
  simp only [hφ.neumann, hψ.neumann, zero_mul, mul_zero, sub_zero] at eF eG
  rw [integral_add iA iB] at eF
  rw [integral_add iB iC] at eG
  linarith

end ClassicalNeumann

/-- **The inner product of two real `L²(m)` functions** is `∫_0^∞ g₁g₂m`. -/
lemma inner_toLp_real {b : ℝ} {g₁ g₂ : ℝ → ℝ} (h1 : MemLp g₁ 2 (ouMeasure b))
    (h2 : MemLp g₂ 2 (ouMeasure b)) :
    inner ℂ ((memLp_complex h1).toLp _ : Lp ℂ 2 (ouMeasure b)) ((memLp_complex h2).toLp _) =
      ((∫ x in Ioi 0, ouW b x * (g₁ x * g₂ x) : ℝ) : ℂ) := by
  rw [L2.inner_def]
  have e : (fun x => inner ℂ (((memLp_complex h1).toLp _ : Lp ℂ 2 (ouMeasure b)) x)
      (((memLp_complex h2).toLp _ : Lp ℂ 2 (ouMeasure b)) x)) =ᵐ[ouMeasure b]
        fun x => ((g₁ x * g₂ x : ℝ) : ℂ) := by
    filter_upwards [(memLp_complex h1).coeFn_toLp, (memLp_complex h2).coeFn_toLp] with x e1 e2
    rw [e1, e2, RCLike.inner_apply, Complex.conj_ofReal]; push_cast; ring
  rw [integral_congr_ae e, integral_complex_ofReal, integral_ouMeasure_real]

section Classical2

variable {a : ℝ} (ha : 0 < a) {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (V : ℝ → ℝ)
  (hV : Measurable V) {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ x, |V x| ≤ K)
  {φ φ₁ φ₂ : ℝ → ℝ}

/-- **`T_mφ` is the classical expression** `νφ'' - axφ' + Vφ`, as an element of `𝓗`. -/
theorem commonOp_classical_toLp (h : ClassicalNeumann φ φ₁ φ₂) :
    commonOp ha hν1 hν2 V hV hK0 hK ⟨h.toH ha, h.mem_ouDomain ha⟩ =
      (memLp_complex (h.memLpT ha hV hK ν)).toLp _ := by
  rw [commonOp_classical]
  apply Lp.ext
  filter_upwards [Lp.coeFn_add ((ν : ℂ) • h.ouH ha - (((1 - ν) * a : ℝ) : ℂ) • h.dilH ha)
      (mulOp V hV hK0 hK (h.toH ha)),
    Lp.coeFn_sub ((ν : ℂ) • h.ouH ha) ((((1 - ν) * a : ℝ) : ℂ) • h.dilH ha),
    Lp.coeFn_smul (ν : ℂ) (h.ouH ha), Lp.coeFn_smul (((1 - ν) * a : ℝ) : ℂ) (h.dilH ha),
    mulOp_ae V hV hK0 hK (h.toH ha),
    (memLp_complex (h.memLp0 ha)).coeFn_toLp, (memLp_complex (h.memLpOU ha)).coeFn_toLp,
    (memLp_complex (h.memLpX1 ha)).coeFn_toLp,
    (memLp_complex (h.memLpT ha hV hK ν)).coeFn_toLp] with x h1 h2 h3 h4 h5 h6 h7 h8 h9
  rw [h1, Pi.add_apply, h2, Pi.sub_apply, h3, h4, Pi.smul_apply, Pi.smul_apply, h5, h9]
  rw [show ((h.ouH ha : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) x = ((φ₂ x - a * x * φ₁ x : ℝ) : ℂ) from h7,
    show ((h.dilH ha : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) x = ((x * φ₁ x : ℝ) : ℂ) from h8,
    show ((h.toH ha : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) x = ((φ x : ℝ) : ℂ) from h6]
  simp only [smul_eq_mul]
  push_cast; ring

end Classical2

/-! ### The left null vector: reduction to the Hermite functions -/

section LeftNull

local notation "ℓ²" => lp (fun _ : ℕ => ℂ) 2

variable {a : ℝ} (ha : 0 < a) {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (V : ℝ → ℝ)
  (hV : Measurable V) {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ x, |V x| ≤ K)

/-- **`⟨h, T_mu⟩ = ∑ₙ cₙ⟨h, T_mhₙ⟩`** on the Hermite domain (the series converges). -/
theorem hasSum_inner_commonOp (hvec : Lp ℂ 2 (ouMeasure a)) (u : ouDomain ha) :
    HasSum (fun n => ((hermiteBasis ha).repr (u : Lp ℂ 2 (ouMeasure a)) : ℕ → ℂ) n *
      inner ℂ hvec (commonOp ha hν1 hν2 V hV hK0 hK ⟨_, hermiteBasis_mem_ouDomain ha n⟩))
      (inner ℂ hvec (commonOp ha hν1 hν2 V hV hK0 hK u)) := by
  set A : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a) :=
    hermOp ha ((lamUnit hν1 hν2 : (ℓ² →L[ℂ] ℓ²)ˣ) : ℓ² →L[ℂ] ℓ²) with hA
  set M : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a) := mulOp V hV hK0 hK with hM
  have h1 := ((hermiteBasis ha).hasSum_repr (ouGen ha u)).mapL ((innerSL ℂ hvec).comp A)
  have h2 := ((hermiteBasis ha).hasSum_repr (u : Lp ℂ 2 (ouMeasure a))).mapL
    ((innerSL ℂ hvec).comp M)
  have h3 := h1.add h2
  have e : inner ℂ hvec (commonOp ha hν1 hν2 V hV hK0 hK u) =
      (innerSL ℂ hvec).comp A (ouGen ha u) + (innerSL ℂ hvec).comp M (u : Lp ℂ 2 (ouMeasure a)) := by
    simp only [commonOp, inner_add_right, ContinuousLinearMap.comp_apply, innerSL_apply_apply, hA,
      hM]
  rw [e]
  convert h3 using 1
  funext n
  simp only [commonOp, ouGen_hermite, map_smul, inner_add_right, inner_smul_right,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, repr_ouGen, smul_eq_mul, hA, hM]
  ring

/-- **A vector orthogonal to `T_mhₙ` for every `n` is a left null vector of `T_m`**. -/
theorem left_null_of_basis (hvec : Lp ℂ 2 (ouMeasure a))
    (h : ∀ n, inner ℂ hvec (commonOp ha hν1 hν2 V hV hK0 hK ⟨_, hermiteBasis_mem_ouDomain ha n⟩) = 0)
    (u : ouDomain ha) : inner ℂ hvec (commonOp ha hν1 hν2 V hV hK0 hK u) = 0 := by
  have := hasSum_inner_commonOp ha hν1 hν2 V hV hK0 hK hvec u
  simp only [h, mul_zero] at this
  exact this.unique hasSum_zero

end LeftNull


/-! ### The Hermite functions are classical Neumann functions -/

/-- Polynomials grow polynomially: `|p(t)| ≤ C(1 + |t|)^{deg p}`. -/
lemma abs_aeval_le (p : ℤ[X]) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |aeval t p| ≤ C * (1 + |t|) ^ p.natDegree := by
  refine ⟨∑ i ∈ Finset.range (p.natDegree + 1), |((p.coeff i : ℤ) : ℝ)|,
    Finset.sum_nonneg fun i _ => abs_nonneg _, fun t => ?_⟩
  rw [aeval_eq_sum_range, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [zsmul_eq_mul, abs_mul, abs_pow]
  have hi' : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h1 : |t| ^ i ≤ (1 + |t|) ^ p.natDegree :=
    (pow_le_pow_left₀ (abs_nonneg t) (by linarith) i).trans
      (pow_le_pow_right₀ (by linarith [abs_nonneg t]) hi')
  exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

/-- `|c·p(√ax)| ≤ C(1 + x)^{deg p}` for `x > 0`. -/
lemma scaled_poly_growth {a : ℝ} (ha : 0 ≤ a) (p : ℤ[X]) (c : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, 0 < x → |c * aeval (√a * x) p| ≤ C * (1 + x) ^ p.natDegree := by
  obtain ⟨C, hC0, hC⟩ := abs_aeval_le p
  refine ⟨|c| * C * (1 + √a) ^ p.natDegree, by positivity, fun x hx => ?_⟩
  have hsa := Real.sqrt_nonneg a
  have h1 : 1 + |√a * x| ≤ (1 + √a) * (1 + x) := by
    rw [abs_of_nonneg (by positivity)]; nlinarith
  rw [abs_mul]
  calc |c| * |aeval (√a * x) p| ≤ |c| * (C * (1 + |√a * x|) ^ p.natDegree) :=
        mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)
    _ ≤ |c| * (C * ((1 + √a) * (1 + x)) ^ p.natDegree) := by
        gcongr
    _ = |c| * C * (1 + √a) ^ p.natDegree * (1 + x) ^ p.natDegree := by rw [mul_pow]; ring

lemma pow_le_pow_add {x : ℝ} (hx : 0 < x) {d k : ℕ} (hd : d ≤ k) : (1 + x) ^ d ≤ (1 + x) ^ k :=
  pow_le_pow_right₀ (by linarith) hd

lemma continuous_hermDeriv2 (a : ℝ) (n : ℕ) : Continuous (hermDeriv2 a n) := by
  unfold hermDeriv2
  exact (continuous_const.mul ((Polynomial.continuous_aeval _).comp (by fun_prop))).div_const _

/-- **The Hermite functions `hₙ` are classical Neumann functions** (`C²`, `hₙ'(0) = 0`,
polynomial growth). -/
theorem hermClassical {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ClassicalNeumann (hermFun a n) (hermDeriv a n) (hermDeriv2 a n) where
  deriv1 x _ := hasDerivAt_hermFun ha.le n x
  deriv2 x _ := hasDerivAt_hermDeriv ha.le n x
  cont0 := (continuous_hermFun a n).continuousOn
  cont1 := (continuous_hermDeriv a n).continuousOn
  cont2 := (continuous_hermDeriv2 a n).continuousOn
  neumann := hermDeriv_at_zero n
  growth := by
    obtain ⟨C0, hC0, h0⟩ := scaled_poly_growth ha.le (hermite (2 * n)) (hermC a n)⁻¹
    obtain ⟨C1, hC1, h1⟩ := scaled_poly_growth ha.le (derivative (hermite (2 * n)))
      (√a / hermC a n)
    obtain ⟨C2, hC2, h2⟩ := scaled_poly_growth ha.le (derivative (derivative (hermite (2 * n))))
      (a / hermC a n)
    set d0 := (hermite (2 * n)).natDegree
    set d1 := (derivative (hermite (2 * n))).natDegree
    set d2 := (derivative (derivative (hermite (2 * n)))).natDegree
    refine ⟨C0 + C1 + C2, d0 + d1 + d2, fun x hx => ⟨?_, ?_, ?_⟩⟩
    · have e : hermFun a n x = (hermC a n)⁻¹ * aeval (√a * x) (hermite (2 * n)) := by
        unfold hermFun; ring
      rw [e]
      calc _ ≤ C0 * (1 + x) ^ d0 := h0 x hx
        _ ≤ C0 * (1 + x) ^ (d0 + d1 + d2) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_add hx (by omega)) hC0
        _ ≤ (C0 + C1 + C2) * (1 + x) ^ (d0 + d1 + d2) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · have e : hermDeriv a n x = √a / hermC a n * aeval (√a * x) (derivative (hermite (2 * n))) := by
        unfold hermDeriv; ring
      rw [e]
      calc _ ≤ C1 * (1 + x) ^ d1 := h1 x hx
        _ ≤ C1 * (1 + x) ^ (d0 + d1 + d2) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_add hx (by omega)) hC1
        _ ≤ (C0 + C1 + C2) * (1 + x) ^ (d0 + d1 + d2) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · have e : hermDeriv2 a n x =
          a / hermC a n * aeval (√a * x) (derivative (derivative (hermite (2 * n)))) := by
        unfold hermDeriv2; ring
      rw [e]
      calc _ ≤ C2 * (1 + x) ^ d2 := h2 x hx
        _ ≤ C2 * (1 + x) ^ (d0 + d1 + d2) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_add hx (by omega)) hC2
        _ ≤ (C0 + C1 + C2) * (1 + x) ^ (d0 + d1 + d2) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)

lemma hermClassical_toH {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (hermClassical ha n).toH ha = hermiteBasis ha n := by
  apply Lp.ext
  filter_upwards [(memLp_complex ((hermClassical ha n).memLp0 ha)).coeFn_toLp,
    hermiteBasis_apply ha n] with x h1 h2
  rw [h2]; exact h1


/-! ### The profile: `T_mf = 0`, the left null vector `h = fm_ν/m`, `⟨h, f⟩ > 0`, `C_h ≤ 2` -/

/-- A positive integrable function on `(0, ∞)` has positive integral. -/
lemma integral_Ioi_pos {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0)) (hpos : ∀ x, 0 < x → 0 < g x) :
    0 < ∫ x in Ioi 0, g x := by
  rw [integral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem (s := Ioi (0 : ℝ)) measurableSet_Ioi
      fun x hx => (hpos x (mem_Ioi.mp hx)).le) hg]
  have hsub : Ioi (0 : ℝ) ⊆ Function.support g := fun x hx => (hpos x hx).ne'
  calc (0 : ENNReal) < volume.restrict (Ioi (0 : ℝ)) (Ioi 0) := by
        rw [Measure.restrict_apply measurableSet_Ioi, Set.inter_self, Real.volume_Ioi]
        exact ENNReal.zero_lt_top
    _ ≤ _ := measure_mono hsub

/-- `h₀ = (∫_0^∞ m)^{-1/2}`: `hermC a 0 ^ 2 = ∫_0^∞ e^{-ax²/2}`. -/
lemma hermC_zero_sq {a : ℝ} (ha : 0 < a) : hermC a 0 ^ 2 = ∫ x in Ioi 0, ouW a x := by
  have h := integral_hermFun_mul ha 0 0
  simp only [ite_true, hermFun_zero] at h
  rw [integral_mul_const] at h
  have hc := (hermC_pos ha 0).ne'
  field_simp at h
  linarith

section Profile

variable {a ν μ KE : ℝ} {E f f₁ f₂ : ℝ → ℝ}

/-- `h = fm_ν/m` (the representative in `X` of `g ↦ ∫gfm_ν`). -/
noncomputable def nullFun (a ν : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f x * exp (-(a * x ^ 2) / (2 * ν)) / exp (-(a * x ^ 2) / 2)

lemma ouW_eq_exp (a x : ℝ) : ouW a x = exp (-(a * x ^ 2) / 2) := by
  unfold ouW; congr 1; ring

lemma ouW_div_eq_exp (hν : 0 < ν) (x : ℝ) : ouW (a / ν) x = exp (-(a * x ^ 2) / (2 * ν)) := by
  unfold ouW; congr 1; field_simp

lemma ouW_mul_nullFun (hν : 0 < ν) (x : ℝ) :
    ouW a x * nullFun a ν f x = f x * ouW (a / ν) x := by
  rw [nullFun, ouW_eq_exp, ouW_div_eq_exp hν]
  have := exp_pos (-(a * x ^ 2) / 2)
  field_simp

lemma nullFun_ratio_le (ha : 0 ≤ a) (hν : 0 < ν) (hν1 : ν ≤ 1) (x : ℝ) :
    exp (-(a * x ^ 2) / (2 * ν)) / exp (-(a * x ^ 2) / 2) ≤ 1 := by
  rw [div_le_one (exp_pos _), exp_le_exp]
  have h1 : a * x ^ 2 / 2 ≤ a * x ^ 2 / (2 * ν) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have e1 : -(a * x ^ 2) / (2 * ν) = -(a * x ^ 2 / (2 * ν)) := by ring
  have e2 : -(a * x ^ 2) / 2 = -(a * x ^ 2 / 2) := by ring
  rw [e1, e2]; linarith

lemma abs_nullFun_le (ha : 0 ≤ a) (hν : 0 < ν) (hν1 : ν ≤ 1) (x : ℝ) :
    |nullFun a ν f x| ≤ |f x| := by
  have h := nullFun_ratio_le ha hν hν1 x
  have h0 : 0 ≤ exp (-(a * x ^ 2) / (2 * ν)) / exp (-(a * x ^ 2) / 2) := by positivity
  rw [nullFun, mul_div_assoc, abs_mul, abs_of_nonneg h0]
  exact mul_le_of_le_one_right (abs_nonneg _) h

lemma memLp_nullFun (ha : 0 < a) (hν : 0 < ν) (hν1 : ν ≤ 1) (h : ClassicalNeumann f f₁ f₂) :
    MemLp (nullFun a ν f) 2 (ouMeasure a) := by
  obtain ⟨C, k, hC⟩ := h.growth
  have hc : ContinuousOn (nullFun a ν f) (Ici 0) := by
    unfold nullFun
    exact (h.cont0.mul (by fun_prop)).div (by fun_prop) (fun x _ => (exp_pos _).ne')
  exact memLp_of_poly_growth ha (aestronglyMeasurable_ouMeasure_of_continuousOn hc)
    (fun x hx => (abs_nullFun_le ha.le hν hν1 x).trans (hC x hx).1)

/-- **The left null vector `h = fm_ν/m`** as an element of `X = L²(m)`. -/
noncomputable def nullH (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (h : ClassicalNeumann f f₁ f₂) : Lp ℂ 2 (ouMeasure a) :=
  (memLp_complex (memLp_nullFun ha (by linarith) hν2 h)).toLp _

/-- **`T_mf = 0`** in the Hermite realization. -/
theorem commonOp_profile_zero (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (hEm : Measurable E) (hE0 : ∀ x, 0 ≤ E x) (hEK : ∀ x, E x ≤ KE)
    (h : ClassicalNeumann f f₁ f₂)
    (hode : ∀ x, 0 < x → ν * f₂ x - a * x * f₁ x + (μ - E x) * f x = 0) :
    commonOp ha hν1 hν2 (fun x => μ - E x) (measurable_const.sub hEm) (fuel_K_nonneg hE0 hEK)
      (fuel_V_bound hE0 hEK) ⟨h.toH ha, h.mem_ouDomain ha⟩ = 0 := by
  rw [commonOp_classical_toLp, Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [(memLp_complex (h.memLpT ha (V := fun x => μ - E x) (measurable_const.sub hEm)
      (fuel_V_bound hE0 hEK) ν)).coeFn_toLp,
    ae_ouMeasure_of_pos (b := a) fun x hx => hode x hx] with x h1 h2
  rw [h1, Pi.zero_apply]
  exact_mod_cast h2

/-- **`⟨h, T_mhₙ⟩ = ∫(T_mhₙ)fm_ν = 0`**: the symmetric integration by parts in the natural weight
`m_ν = e^{-ax²/(2ν)}` moves `ν∂² - ax∂` onto `f`. -/
theorem inner_nullH_commonOp_basis (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (hEm : Measurable E) (hE0 : ∀ x, 0 ≤ E x) (hEK : ∀ x, E x ≤ KE)
    (h : ClassicalNeumann f f₁ f₂)
    (hode : ∀ x, 0 < x → ν * f₂ x - a * x * f₁ x + (μ - E x) * f x = 0) (n : ℕ) :
    inner ℂ (nullH ha hν1 hν2 h) (commonOp ha hν1 hν2 (fun x => μ - E x)
      (measurable_const.sub hEm) (fuel_K_nonneg hE0 hEK) (fuel_V_bound hE0 hEK)
        ⟨_, hermiteBasis_mem_ouDomain ha n⟩) = 0 := by
  have hν0 : 0 < ν := by linarith
  have hcn := hermClassical ha n
  have hsub : (⟨hermiteBasis ha n, hermiteBasis_mem_ouDomain ha n⟩ : ouDomain ha) =
      ⟨hcn.toH ha, hcn.mem_ouDomain ha⟩ := Subtype.ext (hermClassical_toH ha n).symm
  have hb : 0 < a / ν := div_pos ha hν0
  have hVm : Measurable (fun x => μ - E x) := measurable_const.sub hEm
  have hVK : ∀ x, |μ - E x| ≤ |μ| + KE := fuel_V_bound hE0 hEK
  rw [hsub, commonOp_classical_toLp, nullH,
    inner_toLp_real (memLp_nullFun ha hν0 hν2 h) (hcn.memLpT ha hVm hVK ν), Complex.ofReal_eq_zero]
  have e1 : ∀ x, ouW a x * (nullFun a ν f x * (ν * hermDeriv2 a n x - a * x * hermDeriv a n x +
      (μ - E x) * hermFun a n x)) =
      ν * (ouW (a / ν) x * (f x * (hermDeriv2 a n x - a / ν * x * hermDeriv a n x))) +
        ouW (a / ν) x * (((μ - E x) * f x) * hermFun a n x) := by
    intro x
    rw [← mul_assoc, ouW_mul_nullFun hν0]
    field_simp <;> ring
  have e2 : ∀ x, ouW (a / ν) x * ((ν * f₂ x - a * x * f₁ x + (μ - E x) * f x) * hermFun a n x) =
      ν * (ouW (a / ν) x * ((f₂ x - a / ν * x * f₁ x) * hermFun a n x)) +
        ouW (a / ν) x * (((μ - E x) * f x) * hermFun a n x) := by
    intro x
    field_simp <;> ring
  simp_rw [e1]
  have i1 := integrableOn_ouW_mul_of_memLp hb (h.memLp0 hb) (hcn.memLpOU hb)
  have i2 := integrableOn_ouW_mul_of_memLp hb (h.memLpV hb hVm hVK) (hcn.memLp0 hb)
  have i3 := integrableOn_ouW_mul_of_memLp hb (h.memLpOU hb) (hcn.memLp0 hb)
  have hsym := h.ibp_symm hb hcn
  have hzero : ∫ x in Ioi 0, ouW (a / ν) x *
      ((ν * f₂ x - a * x * f₁ x + (μ - E x) * f x) * hermFun a n x) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx => by rw [hode x hx]; ring
  simp_rw [e2] at hzero
  rw [integral_add (i1.const_mul ν) i2, integral_const_mul]
  rw [integral_add (i3.const_mul ν) i2, integral_const_mul] at hzero
  rw [← hsym]
  linarith

/-- **`⟨h, f⟩ = ∫_0^∞ f²m_ν`**. -/
lemma inner_nullH_toH (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (h : ClassicalNeumann f f₁ f₂) :
    inner ℂ (nullH ha hν1 hν2 h) (h.toH ha) =
      ((∫ x in Ioi 0, ouW (a / ν) x * (f x * f x) : ℝ) : ℂ) := by
  have hν0 : 0 < ν := by linarith
  rw [nullH, ClassicalNeumann.toH, inner_toLp_real (memLp_nullFun ha hν0 hν2 h) (h.memLp0 ha)]
  congr 2; funext x; rw [← mul_assoc, ouW_mul_nullFun hν0]; ring

lemma integral_f_sq_pos (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (h : ClassicalNeumann f f₁ f₂)
    (hpos : ∀ x, 0 < x → 0 < f x) :
    0 < ∫ x in Ioi 0, ouW (a / ν) x * (f x * f x) := by
  have hb : 0 < a / ν := div_pos ha (by linarith)
  exact integral_Ioi_pos (integrableOn_ouW_mul_of_memLp hb (h.memLp0 hb) (h.memLp0 hb))
    fun x hx => by have := hpos x hx; have := ouW_pos (a / ν) x; positivity

/-- **`C_h ≤ 2` in the `L²` normalization**: `‖h‖² ≤ 2|⟨h₀, h⟩|²` from `C_h ≤ 2` in the
normalization of Lemma `fuelcommonv4:core`. -/
theorem nullH_Ch (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (h : ClassicalNeumann f f₁ f₂)
    (hpos : ∀ x, 0 < x → 0 < f x) (hC : constraintConst a (nullFun a ν f) ≤ 2) :
    ‖nullH ha hν1 hν2 h‖ ^ 2 ≤
      2 * ‖inner ℂ (hermiteBasis ha 0 : Lp ℂ 2 (ouMeasure a)) (nullH ha hν1 hν2 h)‖ ^ 2 := by
  have hν0 : 0 < ν := by linarith
  have hc := hermC_pos ha 0
  have hm := memLp_nullFun ha hν0 hν2 h
  -- the coefficient on `h₀`
  have hcoef : inner ℂ (hermiteBasis ha 0 : Lp ℂ 2 (ouMeasure a)) (nullH ha hν1 hν2 h) =
      ((∫ x in Ioi 0, ouW a x * (hermFun a 0 x * nullFun a ν f x) : ℝ) : ℂ) := by
    rw [← HilbertBasis.repr_apply_apply, nullH, repr_toLp_real]
  have hJ : 0 < ∫ x in Ioi 0, ouW a x * (hermFun a 0 x * nullFun a ν f x) := by
    refine integral_Ioi_pos (integrableOn_ouW_mul_of_memLp ha (memLp_hermFun_real ha 0) hm)
      fun x hx => ?_
    rw [← mul_left_comm, ouW_mul_nullFun hν0, hermFun_zero]
    have := hpos x hx; have := ouW_pos (a / ν) x
    positivity
  -- `‖h‖² = ∫h²m`
  have hnorm : ‖nullH ha hν1 hν2 h‖ ^ 2 =
      ∫ x in Ioi 0, ouW a x * (nullFun a ν f x * nullFun a ν f x) := by
    have := inner_self_complex (nullH ha hν1 hν2 h)
    rw [nullH, inner_toLp_real hm hm] at this
    exact_mod_cast this.symm
  -- the constraint constant
  have hI1 : ∫ x in Ioi 0, nullFun a ν f x * exp (-(a * x ^ 2) / 2) =
      hermC a 0 * ∫ x in Ioi 0, ouW a x * (hermFun a 0 x * nullFun a ν f x) := by
    rw [← integral_const_mul]
    congr 1; funext x
    rw [hermFun_zero, ← ouW_eq_exp]
    field_simp
  have hI2 : ∫ x in Ioi 0, nullFun a ν f x ^ 2 * exp (-(a * x ^ 2) / 2) =
      ∫ x in Ioi 0, ouW a x * (nullFun a ν f x * nullFun a ν f x) := by
    congr 1; funext x; rw [← ouW_eq_exp]; ring
  have hM : ∫ x in Ioi 0, exp (-(a * x ^ 2) / 2) = hermC a 0 ^ 2 := by
    rw [hermC_zero_sq ha]; congr 1; funext x; rw [ouW_eq_exp]
  unfold constraintConst at hC
  rw [hI1, hI2, hM] at hC
  rw [hcoef, hnorm, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  set J := ∫ x in Ioi 0, ouW a x * (hermFun a 0 x * nullFun a ν f x)
  set I := ∫ x in Ioi 0, ouW a x * (nullFun a ν f x * nullFun a ν f x)
  have hden : 0 < (hermC a 0 * J) ^ 2 := by positivity
  rw [div_le_iff₀ hden] at hC
  have hc2 : 0 < hermC a 0 ^ 2 := by positivity
  nlinarith

/-- **The standing hypotheses of Theorem `fuelcommonv4:resolvent` hold for the profile**: for a
positive classical Neumann solution `f` of `νf'' - axf' + (μ - E)f = 0` (`0 ≤ E ≤ K_E`,
`ν ∈ [1/2, 1]`, `μ ≤ a/20`) with constraint constant `C_h ≤ 2` for `h = fm_ν/m`, the Hermite
realization of `T_m = ν∂² - ax∂ + μ - E` on `X = L²(e^{-ax²/2})` has `T_mf = 0`, `h` is a left
null vector with `⟨h, f⟩ = ∫f²m_ν > 0`, and `‖h‖² ≤ 2|⟨h₀, h⟩|²`. -/
theorem commonHyp_of_profile (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (hEm : Measurable E) (hE0 : ∀ x, 0 ≤ E x) (hEK : ∀ x, E x ≤ KE)
    (h : ClassicalNeumann f f₁ f₂)
    (hode : ∀ x, 0 < x → ν * f₂ x - a * x * f₁ x + (μ - E x) * f x = 0)
    (hμ : μ ≤ a / 20) (hpos : ∀ x, 0 < x → 0 < f x)
    (hC : constraintConst a (nullFun a ν f) ≤ 2) :
    CommonHyp ha hν1 hν2 (fun x => μ - E x) (measurable_const.sub hEm) (fuel_K_nonneg hE0 hEK)
      (fuel_V_bound hE0 hEK) μ ⟨h.toH ha, h.mem_ouDomain ha⟩ (nullH ha hν1 hν2 h) where
  hμ := hμ
  hVμ x := by linarith [hE0 x]
  hF := commonOp_profile_zero ha hν1 hν2 hEm hE0 hEK h hode
  hleft := left_null_of_basis ha hν1 hν2 _ _ _ _ _
    (inner_nullH_commonOp_basis ha hν1 hν2 hEm hE0 hEK h hode)
  hhF := by
    show inner ℂ (nullH ha hν1 hν2 h) (h.toH ha) ≠ 0
    rw [inner_nullH_toH]
    exact Complex.ofReal_ne_zero.mpr (integral_f_sq_pos ha hν1 h hpos).ne'
  hCh := nullH_Ch ha hν1 hν2 h hpos hC

end Profile


/-! ### The conclusions of Theorem `fuelcommonv4:resolvent` as a predicate -/

section Conclusions

variable {a : ℝ} {ha : 0 < a} {ν : ℝ} {hν1 : 1 / 2 ≤ ν} {hν2 : ν ≤ 1} {V : ℝ → ℝ}
  {hV : Measurable V} {K : ℝ} {hK0 : 0 ≤ K} {hK : ∀ x, |V x| ≤ K} {μ : ℝ} {F : ouDomain ha}
  {hvec : Lp ℂ 2 (ouMeasure a)}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- **The conclusions of Theorem `fuelcommonv4:resolvent`** for the operator of `H`: coercivity on
`Y_f = h^⊥`, the regular resolvent bound and its injectivity estimate on `h^⊥`, the pole
decomposition with uniqueness, holomorphy, and the derivative bounds. -/
def CommonHyp.Conclusions (H : CommonHyp ha hν1 hν2 V hV hK0 hK μ F hvec) : Prop :=
  (∀ u : ouDomain ha, inner ℂ hvec (u : 𝓗) = 0 →
      a / 5 * ‖(u : 𝓗)‖ ^ 2 ≤ (inner ℂ (u : 𝓗) (-(commonOp ha hν1 hν2 V hV hK0 hK u))).re) ∧
    (∀ z : ℂ, -(a / 16) ≤ z.re →
      ‖H.Rm z‖ ≤ 12 * ‖ContinuousLinearMap.id ℂ 𝓗 - commonProj hvec (F : 𝓗)‖ / (a + ‖z‖) ∧
      ∀ g : 𝓗, inner ℂ hvec g = 0 → (a + ‖z‖) / 12 * ‖H.Rm z g‖ ≤ ‖g‖) ∧
    (∀ z : ℂ, z ≠ 0 → -(a / 16) ≤ z.re → ∀ g : 𝓗,
      ∃ hmem : z⁻¹ • commonProj hvec (F : 𝓗) g + H.Rm z g ∈ ouDomain ha,
        z • (z⁻¹ • commonProj hvec (F : 𝓗) g + H.Rm z g) -
            commonOp ha hν1 hν2 V hV hK0 hK ⟨_, hmem⟩ = g ∧
        ∀ u : ouDomain ha, z • (u : 𝓗) - commonOp ha hν1 hν2 V hV hK0 hK u = g →
          (u : 𝓗) = z⁻¹ • commonProj hvec (F : 𝓗) g + H.Rm z g) ∧
    (∀ z : ℂ, -(a / 16) < z.re → HasDerivAt H.Rm (-(H.Rm z * H.Rm z)) z) ∧
    (∀ (j : ℕ) (z : ℂ), -(a / 16) < z.re →
      ‖iteratedDeriv j H.Rm z‖ ≤ j.factorial * 12 ^ (j + 1) *
        ‖ContinuousLinearMap.id ℂ 𝓗 - commonProj hvec (F : 𝓗)‖ / (a + ‖z‖) ^ (j + 1))

theorem CommonHyp.conclusions (H : CommonHyp ha hν1 hν2 V hV hK0 hK μ F hvec) : H.Conclusions :=
  fuelcommonv4_resolvent H

end Conclusions

end ThermoBlowup
