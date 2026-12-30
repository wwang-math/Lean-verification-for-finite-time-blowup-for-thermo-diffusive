/-
Copyright (c) 2026. All rights reserved.

# The fuel zero eigenvector in the frame (Lemmas `centralprojv4:profile`, `centralprojv4:frame`)

* The energy of a classical Neumann function is its classical Dirichlet integral:
  `D(φ) = ∫_0^∞ m φ'²` (`ClassicalNeumann.formNormSq_toH`; integration by parts of `(mφφ')'`,
  with the Neumann condition at `0` and Gaussian decay at infinity).
* **The double pole** (equation `centralprojv4:doublepole`): for the zero eigenvector `F` of the
  common fuel operator `T = 𝒜_ν + M_V` (`TF = 0`), the residue `D = h₀[(1 - ν)a√2⟨h₁,·⟩ - μ⟨h₀,·⟩]`
  of the frame multiplier satisfies `DF = (⟨h₀, VF⟩ - μ⟨h₀, F⟩)h₀` (`frameD_null`); with `V = μ - E`
  this is `DF = -⟨h₀, EF⟩h₀ = -P_tEF`.
-/
import ThermoBlowup.FuelCommon
import ThermoBlowup.FrameSplit

open MeasureTheory Set Filter Topology Complex
open scoped ComplexConjugate InnerProductSpace

namespace ThermoBlowup

namespace ClassicalNeumann

variable {b : ℝ} {φ φ₁ φ₂ : ℝ → ℝ}

set_option maxHeartbeats 1000000 in
/-- `∫_0^∞ mφ(φ'' - bxφ') = -∫_0^∞ mφ'²`. -/
theorem ibp_self (hb : 0 < b) (h : ClassicalNeumann φ φ₁ φ₂) :
    ∫ x in Ioi 0, ouW b x * (φ x * (φ₂ x - b * x * φ₁ x)) =
      -∫ x in Ioi 0, ouW b x * φ₁ x ^ 2 := by
  have h0 := h.memLp0 hb
  have h1 := h.memLp1 hb
  have hA := h.memLpOU hb
  have hF : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun x => ouW b x * (φ x * φ₁ x))
      (ouW b x * (φ₁ x ^ 2 + φ x * (φ₂ x - b * x * φ₁ x))) x := by
    intro x hx
    have := (hasDerivAt_ouW b x).fun_mul ((h.deriv1 x hx).fun_mul (h.deriv2 x hx))
    convert this using 1; ring
  have iA : IntegrableOn (fun x => ouW b x * (φ x * (φ₂ x - b * x * φ₁ x))) (Ioi 0) :=
    integrableOn_ouW_mul_of_memLp hb h0 hA
  have iB : IntegrableOn (fun x => ouW b x * (φ₁ x * φ₁ x)) (Ioi 0) :=
    integrableOn_ouW_mul_of_memLp hb h1 h1
  have iC : IntegrableOn (fun x => ouW b x * (φ x * φ₁ x)) (Ioi 0) :=
    integrableOn_ouW_mul_of_memLp hb h0 h1
  have iF' : IntegrableOn (fun x => ouW b x * (φ₁ x ^ 2 + φ x * (φ₂ x - b * x * φ₁ x)))
      (Ioi 0) := by
    have := iB.add iA
    refine this.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [Pi.add_apply]; ring
  have tF := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hF iF' iC
  have cF : ContinuousWithinAt (fun x => ouW b x * (φ x * φ₁ x)) (Ici 0) 0 :=
    ((continuous_ouW b).continuousWithinAt).mul ((h.cont0 0 self_mem_Ici).mul
      (h.cont1 0 self_mem_Ici))
  have eF := integral_Ioi_of_hasDerivAt_of_tendsto cF hF iF' tF
  simp only [h.neumann, mul_zero, sub_zero] at eF
  have e4 : ∫ x in Ioi 0, ouW b x * (φ₁ x ^ 2 + φ x * (φ₂ x - b * x * φ₁ x)) =
      ∫ x in Ioi 0, (ouW b x * (φ₁ x * φ₁ x) + ouW b x * (φ x * (φ₂ x - b * x * φ₁ x))) := by
    congr 1; funext x; ring
  rw [e4, integral_add iB iA] at eF
  have e5 : ∫ x in Ioi 0, ouW b x * (φ₁ x * φ₁ x) = ∫ x in Ioi 0, ouW b x * φ₁ x ^ 2 := by
    congr 1; funext x; ring
  rw [e5] at eF
  linarith

/-- **The energy of a classical Neumann function**: `D(φ) = ∫_0^∞ mφ'²`. -/
theorem formNormSq_toH (hb : 0 < b) (h : ClassicalNeumann φ φ₁ φ₂) :
    formNormSq hb (h.toH hb) = ∫ x in Ioi 0, ouW b x * φ₁ x ^ 2 := by
  have hre := re_inner_ouGen hb ⟨_, h.mem_ouDomain hb⟩
  rw [ouGen_eq] at hre
  have hinner : inner ℂ (h.toH hb) (h.ouH hb) =
      ((∫ x in Ioi 0, ouW b x * (φ x * (φ₂ x - b * x * φ₁ x)) : ℝ) : ℂ) := by
    rw [L2.inner_def]
    have e : (fun x => inner ℂ (((h.toH hb : Lp ℂ 2 (ouMeasure b)) : ℝ → ℂ) x)
        (((h.ouH hb : Lp ℂ 2 (ouMeasure b)) : ℝ → ℂ) x)) =ᵐ[ouMeasure b]
          fun x => ((φ x * (φ₂ x - b * x * φ₁ x) : ℝ) : ℂ) := by
      filter_upwards [(memLp_complex (h.memLp0 hb)).coeFn_toLp,
        (memLp_complex (h.memLpOU hb)).coeFn_toLp] with x h1 h2
      rw [show ((h.toH hb : Lp ℂ 2 (ouMeasure b)) : ℝ → ℂ) x = (φ x : ℂ) from h1,
        show ((h.ouH hb : Lp ℂ 2 (ouMeasure b)) : ℝ → ℂ) x = ((φ₂ x - b * x * φ₁ x : ℝ) : ℂ)
          from h2, RCLike.inner_apply, Complex.conj_ofReal]
      push_cast; ring
    rw [integral_congr_ae e, integral_complex_ofReal, integral_ouMeasure_real]
  have hfs : formNormSq hb (h.toH hb) =
      ∑' n : ℕ, 2 * b * n * ‖((hermiteBasis hb).repr (h.toH hb) : ℕ → ℂ) n‖ ^ 2 := rfl
  rw [hfs, ← hre]
  show -(inner ℂ (h.toH hb) (h.ouH hb)).re = _
  rw [hinner, Complex.ofReal_re, ibp_self hb h, neg_neg]

end ClassicalNeumann

section NullFrame

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- **The residue on the zero eigenvector** (equation `centralprojv4:doublepole`): if
`T u = 𝒜_νu + M_Vu = 0`, then `Du = (⟨h₀, M_Vu⟩ - μ⟨h₀, u⟩)h₀`. -/
theorem frameD_null (ha : 0 < a) {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (V : ℝ → ℝ)
    (hV : Measurable V) {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ x, |V x| ≤ K) (μ : ℝ) (u : ouDomain ha)
    (hu : commonOp ha hν1 hν2 V hV hK0 hK u = 0) :
    frameD ha ν μ (u : 𝓗) = (⟪(hermiteBasis ha 0 : 𝓗), mulOp V hV hK0 hK (u : 𝓗)⟫_ℂ -
      (μ : ℂ) * ⟪(hermiteBasis ha 0 : 𝓗), (u : 𝓗)⟫_ℂ) • (hermiteBasis ha 0 : 𝓗) := by
  have h0 := congrArg (fun w : 𝓗 => ((hermiteBasis ha).repr w : ℕ → ℂ) 0) hu
  simp only [commonOp, map_add, lp.coeFn_add, Pi.add_apply, repr_hermOp, lamUnit_apply,
    repr_ouGen, map_zero, lp.coeFn_zero, Pi.zero_apply] at h0
  have hθ : thetaC 0 = ((√2 / 2 : ℝ) : ℂ) := by
    simp only [thetaC]; norm_num
  rw [hθ] at h0
  rw [frameD_apply, ← HilbertBasis.repr_apply_apply, ← HilbertBasis.repr_apply_apply]
  congr 1
  push_cast at h0 ⊢
  linear_combination (-1 : ℂ) * h0

end NullFrame

end ThermoBlowup
