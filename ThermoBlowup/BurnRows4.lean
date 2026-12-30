/-
Copyright (c) 2026. All rights reserved.

# Track B, Part 4: Theorem `burninterv4:theorem` (Intermediate burning bounds and spectral derivatives)

This file proves the complete **Theorem `burninterv4:theorem`** (paper lines 13164–13199) for the
constructed family (`hF : ColdFamily K K'`), together with reusable exterior Cauchy subtraction,
profile/resolvent unification, reference-column/pin packaging, and holomorphic spectral derivative
transfer lemmas used in `BurnRows5.lean` (`burntransitionv4:rows`, `burncompactv4:rows`) and
`BurnRows6*.lean` (`preinterv4:*`, `upperbridgev4:*`, `filteredkernelv4:theorem`):

1. **Profile/resolvent unification & reference-column packaging** (`ProfileUnify`):
   - `mult_op_eq`, `profile_SE_eq`, `profile_Sr_eq`, `common_resolvent_eq`, `thermal_resolvent_eq`,
     `coupled_resolvent_eq`: unify operators and resolvents for equal `CoupledProfile` fields;
   - `obsStrip_Pstar_subset_Ps_pub` & `refCol_y0_pin_family`: reusable family package supplying
     `F_a ∈ pairFormDomain`, `‖F_a‖_{Y₀} ≤ C_Fa P`, pin normalization `|pinNormDenom| ≥ 1/2`,
     strip inclusion `obsStrip P M₁ ⊆ obsStrip Ps (M₁ + 1)`, and `Ps/2 ≤ P ≤ 2 Ps`.
2. **Exact sector burning elimination & point bounds** (`SectorBurnElim`):
   - `burning_elim_eq_sector`: exact burning elimination using `frameOp ha z hΓ.ne_zero ν Pr.μ`
     on all of `(thermalData ha).Good z`;
   - `burninter_point_at`: point-level ambient (`X²`), `pairFormDomain`, `stripSup`, weighted fuel
     (`a^{-1/4}‖√E ·‖`), and `y0Norm` bounds from `burninterv4_scalar_family` and
     `sectorcoupledv4_reduction_family`.
3. **Exterior Cauchy subtraction** (`ExteriorCauchy`):
   - `cauchyRes_T_out`, `resolvent_mul_rieszP_out`, `resolvent_mul_one_sub_rieszP_out`:
     for `r < dist z c` and `z ∈ nonEig T`, `R z * (1 - rieszP R c r) = R z + cauchyRes R c r z`;
   - `ouRep_cauchyRes_out_fst`, `ouRep_cauchyRes_out_snd`, `cauchy_ext_norm_le`,
     `cauchyRes_out_bounds`: transfers contour bounds on `sphere 0 r` to `cauchyRes R 0 r z g`
     for `2 r ≤ ‖z‖` with factor `2 r / ‖z‖` across all four norms (`X²`, `stripSup`, `√E`, `pinX`).
4. **Holomorphic CLM commutation and Cauchy spectral derivatives** (`SpectralDerivs`):
   - `clm_iteratedDeriv`: `L (iteratedDeriv j f z) = iteratedDeriv j (L ∘ f) z` for every
     continuous linear map `L` and holomorphic `f` on an open set `U`;
   - `iteratedDeriv_resolvent_pairFormDomain`, `iteratedDeriv_ouRep_resolvent_fst/snd`,
     `iteratedDeriv_SE_resolvent`, `iteratedDeriv_pinX_resolvent`;
   - `resolvent_cauchy_deriv_bounds` & `filtered_cauchy_deriv_bounds`: Banach-valued Cauchy
     estimates for all `j : ℕ` on `closedBall z r ⊆ U` for both unfiltered resolvent rows `R · g`
     and filtered rows `(W, k, v)` with burning cancellation retained inside `W(w)` before taking
     norms;
   - `sector_shifted_norm_lower` (`-(1/4)‖w‖ ≤ w.re → (P + ‖w‖)/2 ≤ ‖w + P‖`) and
     `closedBall_subset_sector_open`.
5. **Theorem `burninterv4_theorem_family`**: complete family theorem matching paper lines
   13164–13199 on both the wider sector (`Re z ≥ -(1/192)|z|`, `A₀ a² ≤ |z| ≤ P_s² / a¹²`) and the
   smaller sector (`Re z ≥ -(1/384)|z|`, `2 A₀ a² ≤ |z| ≤ P_s² / (2 a¹²)`) for all `j : ℕ`.
-/
import ThermoBlowup.BurnRows4a
import ThermoBlowup.BurnRows2
import ThermoBlowup.SpecChain3
import ThermoBlowup.BurnInter

open MeasureTheory Set Filter Topology Complex Metric
open scoped Real ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup.BurnRows

open SectorGreen SectorGreen.Robin SectorGreen.Native CutIdent AgmonScalar SectorFrame GreenIdent
  SectorRed TransRed TransRedW SpecChain

/-! ### Section 1: Profile/resolvent unification and reference-column packaging -/

section ProfileUnify

variable {a ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- Two bounded multipliers with the same pointwise function define the same CLM on `𝓗`. -/
lemma mult_op_eq {m₁ m₂ : Mult} (hm : m₁.f = m₂.f) :
    (m₁.op : 𝓗 →L[ℂ] 𝓗) = m₂.op := by
  ext1 g
  apply Lp.ext
  filter_upwards [m₁.op_ae g, m₂.op_ae g] with x h1 h2
  rw [h1, h2, hm]

/-- Two `CoupledProfile`s with the same `E` define the same `√E` multiplier. -/
lemma profile_SE_eq {P₁ P₂ : CoupledProfile} (hE : P₁.E = P₂.E) :
    (P₁.SE.op : 𝓗 →L[ℂ] 𝓗) = P₂.SE.op :=
  mult_op_eq (funext fun x => by show Real.sqrt (P₁.E x) = Real.sqrt (P₂.E x); rw [hE])

/-- Two `CoupledProfile`s with the same `F` define the same `√r` multiplier. -/
lemma profile_Sr_eq (hν0 : 0 < ν) {P₁ P₂ : CoupledProfile} (hF : P₁.F = P₂.F) :
    ((P₁.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) = (P₂.Sr hν0).op :=
  mult_op_eq (funext fun x => by
    show Real.sqrt (ν⁻¹ * P₁.F x) = Real.sqrt (ν⁻¹ * P₂.F x); rw [hF])

/-- Unification of common-operator resolvents for equal potential functions. -/
lemma common_resolvent_eq (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    {V₁ V₂ : Mult} {Φ₁ Φ₂ : ℂ → 𝓗 →L[ℂ] 𝓗} (hV : V₁.f = V₂.f)
    (H₁ : IsResolventOn (commonLin ha hν1 hν2 V₁) (nonEig (commonLin ha hν1 hν2 V₁)) Φ₁)
    (H₂ : IsResolventOn (commonLin ha hν1 hν2 V₂) (nonEig (commonLin ha hν1 hν2 V₂)) Φ₂) :
    commonLin ha hν1 hν2 V₁ = commonLin ha hν1 hν2 V₂ ∧
    ∀ z ∈ nonEig (commonLin ha hν1 hν2 V₂), Φ₁ z = Φ₂ z := by
  have hlin : commonLin ha hν1 hν2 V₁ = commonLin ha hν1 hν2 V₂ := by
    apply LinearMap.ext; rintro ⟨u, hu⟩
    show commonOp ha hν1 hν2 V₁.f V₁.meas V₁.K0 V₁.bound ⟨u, hu⟩ =
      commonOp ha hν1 hν2 V₂.f V₂.meas V₂.K0 V₂.bound ⟨u, hu⟩
    unfold commonOp; congr 1
    exact congrArg (fun T : 𝓗 →L[ℂ] 𝓗 => T u) (mult_op_eq hV)
  refine ⟨hlin, fun z hz => ?_⟩
  have hz1 : z ∈ nonEig (commonLin ha hν1 hν2 V₁) := by rwa [hlin]
  apply ContinuousLinearMap.ext; intro g
  have hmem := H₁.mem z hz1 g
  have h1 := H₂.left z hz ⟨Φ₁ z g, hmem⟩
  have h2 : z • Φ₁ z g - (commonLin ha hν1 hν2 V₂) ⟨Φ₁ z g, hmem⟩ = g := by
    have h2' := H₁.right z hz1 g
    have heq := congrArg (fun L => L ⟨Φ₁ z g, hmem⟩) hlin
    rwa [heq] at h2'
  rw [h2] at h1
  exact h1.symm

/-- Unification of thermal-operator resolvents on `nonEig (ouGenLin ha)`. -/
lemma thermal_resolvent_eq (ha : 0 < a) {Γ₁ Γ₂ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (H₁ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ₁)
    (H₂ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ₂)
    {z : ℂ} (hz : z ∈ nonEig (ouGenLin ha)) : Γ₁ z = Γ₂ z := by
  apply ContinuousLinearMap.ext; intro g
  have hmem := H₁.mem z hz g
  have h1 := H₂.left z hz ⟨Γ₁ z g, hmem⟩
  rw [H₁.right z hz g] at h1
  exact h1.symm

/-- Unification of coupled operators and their resolvents for `CoupledProfile`s with identical
`E`, `μ`, and `F`. -/
lemma coupled_resolvent_eq (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hν0 : 0 < ν)
    {P₁ P₂ : CoupledProfile} (hE : P₁.E = P₂.E) (hμ : P₁.μ = P₂.μ) (hF : P₁.F = P₂.F)
    {R₁ R₂ : ℂ → 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗}
    (H₁ : IsResolventOn (coupledLin ha hν1 hν2 P₁.Vm P₁.Bm (P₁.Cm hν0) (P₁.Rm hν0))
      (nonEig (coupledLin ha hν1 hν2 P₁.Vm P₁.Bm (P₁.Cm hν0) (P₁.Rm hν0))) R₁)
    (H₂ : IsResolventOn (coupledLin ha hν1 hν2 P₂.Vm P₂.Bm (P₂.Cm hν0) (P₂.Rm hν0))
      (nonEig (coupledLin ha hν1 hν2 P₂.Vm P₂.Bm (P₂.Cm hν0) (P₂.Rm hν0))) R₂) :
    coupledLin ha hν1 hν2 P₁.Vm P₁.Bm (P₁.Cm hν0) (P₁.Rm hν0) =
      coupledLin ha hν1 hν2 P₂.Vm P₂.Bm (P₂.Cm hν0) (P₂.Rm hν0) ∧
    (∀ z ∈ nonEig (coupledLin ha hν1 hν2 P₂.Vm P₂.Bm (P₂.Cm hν0) (P₂.Rm hν0)), R₁ z = R₂ z) := by
  have hV : P₁.Vm.f = P₂.Vm.f := funext fun x => by show P₁.μ - P₁.E x = P₂.μ - P₂.E x; rw [hE, hμ]
  have hB : P₁.Bm.f = P₂.Bm.f := funext fun x => by show -P₁.F x = -P₂.F x; rw [hF]
  have hC : (P₁.Cm hν0).f = (P₂.Cm hν0).f := funext fun x => by
    show ν⁻¹ * P₁.E x = ν⁻¹ * P₂.E x; rw [hE]
  have hRm : (P₁.Rm hν0).f = (P₂.Rm hν0).f := funext fun x => by
    show ν⁻¹ * P₁.F x = ν⁻¹ * P₂.F x; rw [hF]
  have hlin : coupledLin ha hν1 hν2 P₁.Vm P₁.Bm (P₁.Cm hν0) (P₁.Rm hν0) =
      coupledLin ha hν1 hν2 P₂.Vm P₂.Bm (P₂.Cm hν0) (P₂.Rm hν0) := by
    apply LinearMap.ext; rintro ⟨u, hu⟩
    apply Prod.ext
    · show commonOp ha hν1 hν2 P₁.Vm.f P₁.Vm.meas P₁.Vm.K0 P₁.Vm.bound
          ⟨u.1, (Submodule.mem_prod.mp hu).1⟩ + (P₁.Bm.op : 𝓗 →L[ℂ] 𝓗) u.2 =
        commonOp ha hν1 hν2 P₂.Vm.f P₂.Vm.meas P₂.Vm.K0 P₂.Vm.bound
          ⟨u.1, (Submodule.mem_prod.mp hu).1⟩ + (P₂.Bm.op : 𝓗 →L[ℂ] 𝓗) u.2
      have hc1 : commonOp ha hν1 hν2 P₁.Vm.f P₁.Vm.meas P₁.Vm.K0 P₁.Vm.bound
            ⟨u.1, (Submodule.mem_prod.mp hu).1⟩ =
          commonOp ha hν1 hν2 P₂.Vm.f P₂.Vm.meas P₂.Vm.K0 P₂.Vm.bound
            ⟨u.1, (Submodule.mem_prod.mp hu).1⟩ := by
        unfold commonOp; congr 1
        exact congrArg (fun T : 𝓗 →L[ℂ] 𝓗 => T u.1) (mult_op_eq hV)
      have hb1 : (P₁.Bm.op : 𝓗 →L[ℂ] 𝓗) u.2 = P₂.Bm.op u.2 :=
        congrArg (fun T : 𝓗 →L[ℂ] 𝓗 => T u.2) (mult_op_eq hB)
      rw [hc1, hb1]
    · show ouGen ha ⟨u.2, (Submodule.mem_prod.mp hu).2⟩ +
          (((P₁.Cm hν0).op : 𝓗 →L[ℂ] 𝓗) u.1 + ((P₁.Rm hν0).op : 𝓗 →L[ℂ] 𝓗) u.2) =
        ouGen ha ⟨u.2, (Submodule.mem_prod.mp hu).2⟩ +
          (((P₂.Cm hν0).op : 𝓗 →L[ℂ] 𝓗) u.1 + ((P₂.Rm hν0).op : 𝓗 →L[ℂ] 𝓗) u.2)
      have hc2 : ((P₁.Cm hν0).op : 𝓗 →L[ℂ] 𝓗) u.1 = (P₂.Cm hν0).op u.1 :=
        congrArg (fun T : 𝓗 →L[ℂ] 𝓗 => T u.1) (mult_op_eq hC)
      have hr2 : ((P₁.Rm hν0).op : 𝓗 →L[ℂ] 𝓗) u.2 = (P₂.Rm hν0).op u.2 :=
        congrArg (fun T : 𝓗 →L[ℂ] 𝓗 => T u.2) (mult_op_eq hRm)
      rw [hc2, hr2]
  refine ⟨hlin, fun z hz => ?_⟩
  have hz1 : z ∈ nonEig (coupledLin ha hν1 hν2 P₁.Vm P₁.Bm (P₁.Cm hν0) (P₁.Rm hν0)) := by
    rwa [hlin]
  apply ContinuousLinearMap.ext; intro g
  have hmem := H₁.mem z hz1 g
  have h1 := H₂.left z hz ⟨R₁ z g, hmem⟩
  have h2 : z • R₁ z g - (coupledLin ha hν1 hν2 P₂.Vm P₂.Bm (P₂.Cm hν0) (P₂.Rm hν0))
      ⟨R₁ z g, hmem⟩ = g := by
    have h2' := H₁.right z hz1 g
    have heq := congrArg (fun L => L ⟨R₁ z g, hmem⟩) hlin
    rwa [heq] at h2'
  rw [h2] at h1
  exact h1.symm

/-- Scale-change inclusion `obsStrip (Pstar a) M ⊆ obsStrip Ps (M + 1)` once
`|Ps / Pstar a - 1| ≤ 1 / (8 * (M + 1))`, `Pstar a ≤ 2 * Ps`, and `Pstar a, Ps ≥ 16`. -/
lemma obsStrip_Pstar_subset_Ps_pub {P Ps M : ℝ} (hP : 16 ≤ P) (hPs : 16 ≤ Ps)
    (hM : 1 ≤ M) (hPlo : P ≤ 2 * Ps)
    (hrat : |Ps / P - 1| ≤ 1 / (8 * (M + 1))) :
    R10.obsStrip P M ⊆ R10.obsStrip Ps (M + 1) := by
  have hP0 : 0 < P := by linarith
  have hPs0 : 0 < Ps := by linarith
  have hc0 : |innerC0| ≤ 2 :=
    abs_le.mpr ⟨by linarith only [innerC0_bounds.1], by linarith only [innerC0_bounds.2]⟩
  have hexp2 : Real.exp 2 ≤ 16 := by
    have e2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [e2]; nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have hlogP : 2 ≤ Real.log P := (Real.le_log_iff_exp_le hP0).mpr (by linarith)
  have hlogPs : 2 ≤ Real.log Ps := (Real.le_log_iff_exp_le hPs0).mpr (by linarith)
  have hlog_diff : Real.log P ≤ Real.log Ps + 1 := by
    have h1 : Real.log P ≤ Real.log (2 * Ps) := Real.log_le_log hP0 hPlo
    rw [Real.log_mul two_ne_zero hPs0.ne'] at h1
    have h2 : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp zero_lt_two]; linarith [Real.add_one_le_exp (1 : ℝ)]
    linarith
  intro x hx
  refine ⟨hx.1, ?_⟩
  have hPx : |P * (x - 1)| ≤ M * Real.log P + 2 := by
    have h1 : |P * (x - 1)| ≤ |innerC0 + P * (x - 1)| + |innerC0| := by
      simpa only [add_sub_cancel_left] using abs_sub (innerC0 + P * (x - 1)) innerC0
    linarith [hx.2, hc0]
  have hdiff : |(Ps - P) * (x - 1)| ≤ (1 / 2) * Real.log Ps := by
    have e : (Ps - P) * (x - 1) = (Ps / P - 1) * (P * (x - 1)) := by field_simp
    rw [e, abs_mul]
    have h1 : |Ps / P - 1| * |P * (x - 1)| ≤ (1 / (8 * (M + 1))) * (M * Real.log P + 2) :=
      mul_le_mul hrat hPx (abs_nonneg _) (by positivity)
    have h2 : M * Real.log P + 2 ≤ 4 * (M + 1) * Real.log Ps := by
      have hM0 : 0 ≤ M := by linarith
      nlinarith [hlog_diff, hlogPs, hM]
    calc |Ps / P - 1| * |P * (x - 1)|
        ≤ (1 / (8 * (M + 1))) * (4 * (M + 1) * Real.log Ps) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = (1 / 2) * Real.log Ps := by field_simp; ring
  have htri : |innerC0 + Ps * (x - 1)| ≤ |innerC0 + P * (x - 1)| + |(Ps - P) * (x - 1)| := by
    have e : innerC0 + Ps * (x - 1) = (innerC0 + P * (x - 1)) + (Ps - P) * (x - 1) := by ring
    rw [e]; exact abs_add_le _ _
  have hlog_tight : Real.log P - Real.log Ps ≤ 1 / (4 * (M + 1)) := by
    have hsub : Real.log P - Real.log Ps = Real.log (P / Ps) := (Real.log_div hP0.ne' hPs0.ne').symm
    rw [hsub]
    have h1 : Real.log (P / Ps) ≤ P / Ps - 1 := Real.log_le_sub_one_of_pos (div_pos hP0 hPs0)
    have h2 : P / Ps - 1 = (P / Ps) * (1 - Ps / P) := by field_simp
    have h3 : |1 - Ps / P| = |Ps / P - 1| := abs_sub_comm 1 (Ps / P)
    have h4 : P / Ps ≤ 2 := (div_le_iff₀ hPs0).mpr hPlo
    have h5 : P / Ps - 1 ≤ 2 * |Ps / P - 1| := by
      rw [h2]
      calc (P / Ps) * (1 - Ps / P) ≤ (P / Ps) * |1 - Ps / P| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (div_pos hP0 hPs0).le
        _ = (P / Ps) * |Ps / P - 1| := by rw [h3]
        _ ≤ 2 * |Ps / P - 1| := mul_le_mul_of_nonneg_right h4 (abs_nonneg _)
    calc Real.log (P / Ps) ≤ P / Ps - 1 := h1
      _ ≤ 2 * |Ps / P - 1| := h5
      _ ≤ 2 * (1 / (8 * (M + 1))) := mul_le_mul_of_nonneg_left hrat zero_le_two
      _ = 1 / (4 * (M + 1)) := by field_simp; ring
  have hMlog : M * Real.log P ≤ M * Real.log Ps + 1 / 4 := by
    have h1 : M * (Real.log P - Real.log Ps) ≤ M * (1 / (4 * (M + 1))) :=
      mul_le_mul_of_nonneg_left hlog_tight (by linarith)
    have h2 : M * (1 / (4 * (M + 1))) ≤ 1 / 4 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  linarith [hx.2, htri, hdiff, hMlog, hlogPs]

/-- Reusable family package for the reference column `F_a`, pin normalization, and `P = P_*(a)`
vs exact maximizer scale `P_s` comparisons. -/
theorem refCol_y0_pin_family {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') {ν M₁ : ℝ} {ω : ℝ → ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hM₁ : 1 ≤ M₁)
    (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ C_Fa C_pin_c β₀ : ℝ, 0 < C_Fa ∧ 0 ≤ C_pin_c ∧
      ∀ β ≥ β₀,
        let y := mZero K K' β ν
        let a := y.2.2.2.1
        let P := Pstar a
        let Fa := R10.refCol a (asmF' K K' β ν y) (asmW' K K' β ν y)
        ∃ (ha : 0 < a) (Ps : ℝ) (_ : 0 < Ps),
          (∃ ξm ≥ 0,
            (∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξm) ∧
            Ps = asmP K K' β ν y ξm) ∧
          50000 ≤ a ∧ 16 ≤ P ∧ 16 ≤ Ps ∧ P ≤ 2 * Ps ∧ Ps ≤ 2 * P ∧
          a ≤ P ∧ a ≤ 3 * Real.log Ps ∧
          R10.obsStrip P M₁ ⊆ R10.obsStrip Ps (M₁ + 1) ∧
          R10.pinNormDenom ω P (asmW' K K' β ν y) ≠ 0 ∧
          1 / 2 ≤ |R10.pinNormDenom ω P (asmW' K K' β ν y)| ∧
          (∀ x, |innerC0 + P * (x - 1)| ≤ 1 → 0 < x ∧ x ∈ R10.obsStrip P M₁) ∧
          (|R10.pinNormDenom ω P (asmW' K K' β ν y)|⁻¹ *
            |∫ η, ω η * deriv innerTheta η|⁻¹ * (∫ η, |ω η|) ≤ C_pin_c) ∧
          R10.pairFormDomain ha Fa ∧
          (∀ Pr : CoupledProfile, Pr.E = profE K K' β ν y →
            R10.y0Norm ha Pr P M₁ Fa ≤ C_Fa * P) := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2⟩
  obtain ⟨C_hc, hChc0, hhc_eps⟩ := highv4_coefficients_family hF hω hωs hd₀ (M := M₁) (by linarith)
  obtain ⟨β_hc, hhc⟩ := hhc_eps (1 / 2) (by norm_num)
  obtain ⟨_, _, β_Fa, hFa_fam⟩ := Fa_family hF
  obtain ⟨_, _, β_DFa, hDFa_fam⟩ := DFa_family hF
  obtain ⟨β_Z, hZ_fam⟩ := mZero_spec hF
  obtain ⟨β_R, hR_fam⟩ := rel_facts hF
  obtain ⟨KN, _, hdata⟩ := family_scale_data hF 40 (by norm_num)
  obtain ⟨_, _, β_dat, hdat⟩ := hdata KN le_rfl
  obtain ⟨β_sc, hsc⟩ := asm_scale hF
  have hδ_pos : (0 : ℝ) < min (1 / (8 * (M₁ + 1))) (1 / 2) := lt_min (by positivity) (by norm_num)
  obtain ⟨β_rat, hrat_ev⟩ := scale_error_eventually hδ_pos
  obtain ⟨C_Fa, hCFa⟩ : ∃ x : ℝ, x = 2 * C_hc + 1 := ⟨_, rfl⟩
  obtain ⟨C_pin_c, hCpinc⟩ : ∃ x : ℝ,
      x = 2 * |∫ η, ω η * deriv innerTheta η|⁻¹ * (∫ η, |ω η|) := ⟨_, rfl⟩
  refine ⟨C_Fa, C_pin_c,
    max (max (max β_hc β_Fa) (max β_DFa β_Z)) (max (max β_R β_dat) (max (max β_sc β_rat) 32)),
    by rw [hCFa]; positivity,
    (by
      rw [hCpinc]
      exact mul_nonneg (mul_nonneg zero_le_two (inv_nonneg.mpr (abs_nonneg _)))
        (integral_nonneg fun _ => abs_nonneg _)),
    fun β hβ => ?_⟩
  have hβ1 : max (max β_hc β_Fa) (max β_DFa β_Z) ≤ β := (le_max_left _ _).trans hβ
  have hβ2 : max (max β_R β_dat) (max (max β_sc β_rat) 32) ≤ β := (le_max_right _ _).trans hβ
  have hβ_hc : β_hc ≤ β := ((le_max_left _ _).trans (le_max_left _ _)).trans hβ1
  have hβ_Fa : β_Fa ≤ β := ((le_max_right _ _).trans (le_max_left _ _)).trans hβ1
  have hβ_DFa : β_DFa ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans hβ1
  have hβ_Z : β_Z ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans hβ1
  have hβ_R : β_R ≤ β := ((le_max_left _ _).trans (le_max_left _ _)).trans hβ2
  have hβ_dat : β_dat ≤ β := ((le_max_right _ _).trans (le_max_left _ _)).trans hβ2
  have hβ_sc : β_sc ≤ β := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hβ2
  have hβ_rat : β_rat ≤ β := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hβ2
  have hβ_32 : 32 ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans hβ2
  let y := mZero K K' β ν
  let a := y.2.2.2.1
  let P := Pstar a
  obtain ⟨_, _, hpin_in, hpin_nz, hpin_close, _, hFa_strip, hFa_Eint, hFa_Ebd⟩ :=
    hhc β hβ_hc ν hνI
  obtain ⟨hFa_pt, _, _⟩ := hFa_fam β hβ_Fa ν hνI
  obtain ⟨hDFa_int, _⟩ := hDFa_fam β hβ_DFa ν hνI
  obtain ⟨hybox, hyGt⟩ := hZ_fam β hβ_Z ν hνI
  obtain ⟨Fa_facts, _⟩ := hR_fam β hβ_R ν hνI y hybox hyGt
  obtain ⟨ξmD, hξmD, hmaxD, _, _, _, _, hβPD, h5e4, _, ha3D, hPstarD, _, _, _, _, _⟩ :=
    hdat β hβ_dat ν hνI
  obtain ⟨_, ξmS, hξmS, hmaxS, _, hratioS⟩ := hsc β hβ_sc ν hνI y hybox hyGt
  have ha : 0 < a := by linarith only [h5e4]
  have ha1 : 1 ≤ a := by linarith only [h5e4]
  let Ps := asmP K K' β ν y ξmD
  have hPs_S : asmP K K' β ν y ξmS = Ps := by
    have heq : asmW K K' β ν y ξmS = asmW K K' β ν y ξmD :=
      le_antisymm (hmaxD ξmS hξmS) (hmaxS ξmD hξmD)
    change asmP K K' β ν y ξmS = asmP K K' β ν y ξmD
    unfold asmP; rw [heq]
  have hPs_32 : 32 ≤ Ps := by linarith only [hβ_32, hβPD]
  have hPs0 : 0 < Ps := by linarith only [hPs_32]
  have hPs_16 : 16 ≤ Ps := by linarith only [hPs_32]
  have hratio_Ps : |Ps / P - 1| ≤ min (1 / (8 * (M₁ + 1))) (1 / 2) := by
    rw [← hPs_S]
    exact hratioS.trans
      ((mul_le_mul_of_nonneg_left Fa_facts.hεβ (by positivity)).trans (hrat_ev β hβ_rat))
  have hratio_M : |Ps / P - 1| ≤ 1 / (8 * (M₁ + 1)) := hratio_Ps.trans (min_le_left _ _)
  have hratio_half : |Ps / P - 1| ≤ 1 / 2 := hratio_Ps.trans (min_le_right _ _)
  have hP0 : 0 < P := Fa_facts.Pb_pos
  have hPs_le_2P : Ps ≤ 2 * P := by
    have h1 := (abs_le.mp hratio_half).2
    have h2 : Ps / P ≤ 2 := by linarith only [h1]
    exact (div_le_iff₀ hP0).mp h2
  have hP_16 : 16 ≤ P := by linarith only [hPs_32, hPs_le_2P]
  have ha_le_P : a ≤ P := by
    obtain ⟨hPlo, _⟩ := Pstar_bounds ha1
    have hexp : a ≤ Real.exp (a / 2) := by
      have h2 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ a / 2 by positivity)
      nlinarith only [h2, h5e4]
    have hsa : 1 ≤ Real.sqrt a := Real.one_le_sqrt.mpr ha1
    have : a ≤ Real.sqrt a * Real.exp (a / 2) := by nlinarith only [hexp, hsa, ha1]
    linarith only [hPlo, this]
  have hstrip_sub : R10.obsStrip P M₁ ⊆ R10.obsStrip Ps (M₁ + 1) :=
    obsStrip_Pstar_subset_Ps_pub hP_16 hPs_16 hM₁ hPstarD hratio_M
  have hpin_half : 1 / 2 ≤ |R10.pinNormDenom ω P (asmW' K K' β ν y)| := by
    have h1 := (abs_le.mp hpin_close).1
    have h2 : 1 / 2 ≤ R10.pinNormDenom ω P (asmW' K K' β ν y) := by
      show 1 / 2 ≤ pinRaw ω P (fun x => -(x * asmW' K K' β ν y x) - 2); linarith only [h1]
    exact h2.trans (le_abs_self _)
  have hpin_c_le : |R10.pinNormDenom ω P (asmW' K K' β ν y)|⁻¹ *
      |∫ η, ω η * deriv innerTheta η|⁻¹ * (∫ η, |ω η|) ≤ C_pin_c := by
    have hinv_le : |R10.pinNormDenom ω P (asmW' K K' β ν y)|⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith only [hpin_half]) two_pos]; linarith only [hpin_half]
    rw [hCpinc, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right hinv_le
      (mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (integral_nonneg fun _ => abs_nonneg _))
  obtain ⟨hFa_dom, hFa_rep1, hFa_rep2⟩ := refCol_pairFormDomain Fa_facts hFa_pt hDFa_int
  refine ⟨ha, Ps, hPs0, ⟨ξmD, hξmD, hmaxD, rfl⟩, h5e4, hP_16, hPs_16, hPstarD, hPs_le_2P,
    ha_le_P, ha3D, hstrip_sub, hpin_nz, hpin_half,
    fun x hx => ⟨(hpin_in x hx).1, ⟨(hpin_in x hx).1.le, (hpin_in x hx).2⟩⟩,
    hpin_c_le, hFa_dom, fun Pr hPE => ?_⟩
  have h1 := refCol_y0Norm_le Pr Fa_facts hChc0 hPE hFa_dom hFa_rep1 hFa_rep2
    hFa_strip hFa_Eint hFa_Ebd
  have h2 : 2 * C_hc * P ≤ C_Fa * P := by rw [hCFa]; nlinarith only [hP0]
  exact h1.trans h2

end ProfileUnify

/-! ### Section 2: Exact sector burning elimination and point-level bounds -/

section SectorBurnElim

variable {a ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- **Exact burning elimination identity on the sector** (paper lines 13202–13210):
same algebraic elimination as `burning_elim_eq`, using `frameOp ha z hΓ.ne_zero ν Pr.μ` on
`(thermalData ha).Good z`. -/
theorem burning_elim_eq_sector (Pr : CoupledProfile) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (hν0 : 0 < ν) {z : ℂ} (hΓ : (thermalData ha).Good z)
    {Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2 Pr.Vm) (nonEig (commonLin ha hν1 hν2 Pr.Vm)) Φ)
    {R : ℂ → 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗}
    (HR : IsResolventOn (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))
      (nonEig (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))) R)
    (hzΓ : z ∈ nonEig (ouGenLin ha))
    (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2 Pr.Vm))
    (hzR : z ∈ nonEig (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)))
    (hu : IsUnit (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z)))
    (hbr : ∀ g : 𝓗, Γ z (g - (Pr.ME.op : 𝓗 →L[ℂ] 𝓗) (Φ z g)) =
      frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z g))
    (h : 𝓗) :
    let Y : 𝓗 := Φ z ((Pr.SE.op : 𝓗 →L[ℂ] 𝓗) h)
    let W : 𝓗 →L[ℂ] 𝓗 := Ring.inverse (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z))
    let p : 𝓗 := ((ν : ℂ)⁻¹) • W (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗)
      (frameOp ha z hΓ.ne_zero ν Pr.μ Y))
    (R z (R10.burnSource ν Pr h)).1 = -Y - (ν : ℂ) • Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p) ∧
    (R z (R10.burnSource ν Pr h)).2 =
      ((ν : ℂ)⁻¹) • frameOp ha z hΓ.ne_zero ν Pr.μ Y +
        frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p)) := by
  intro Y W p
  have hR_eq := coupled_eq_elimSol Pr ha hν1 hν2 hν0 HΓ HΦ HR hzΓ hzΦ hzR hu
  let g : 𝓗 × 𝓗 := R10.burnSource ν Pr h
  let s : 𝓗 := (Pr.SE.op : 𝓗 →L[ℂ] 𝓗) h
  have hx0 : elimX0 ν Pr.ME (Φ z) g = ((ν : ℂ)⁻¹) • (s - (Pr.ME.op : 𝓗 →L[ℂ] 𝓗) (Φ z s)) := by
    change g.2 + ((ν : ℂ)⁻¹) • (Pr.ME.op : 𝓗 →L[ℂ] 𝓗) (Φ z g.1) = _
    have hg1 : g.1 = -s := rfl
    have hg2 : g.2 = ((ν : ℂ)⁻¹) • s := rfl
    rw [hg1, hg2, map_neg, map_neg, smul_neg, ← sub_eq_add_neg, ← smul_sub]
  have hΓx0 : Γ z (elimX0 ν Pr.ME (Φ z) g) =
      ((ν : ℂ)⁻¹) • frameOp ha z hΓ.ne_zero ν Pr.μ Y := by
    rw [hx0, map_smul, hbr s]
  have hp_eq : elimH ν (Pr.Sr hν0) Pr.ME (Γ z) (Φ z) W g = p := by
    show W (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) (Γ z (elimX0 ν Pr.ME (Φ z) g))) = p
    rw [hΓx0, map_smul, map_smul]
  rw [hR_eq]
  constructor
  · show Φ z (g.1 - (ν : ℂ) • ((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗)
        (elimH ν (Pr.Sr hν0) Pr.ME (Γ z) (Φ z) W g)) = _
    rw [hp_eq]
    have hg1 : g.1 = -s := rfl
    rw [hg1, map_sub, map_neg, map_smul]
  · show Γ z (elimX0 ν Pr.ME (Φ z) g +
        (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) (elimH ν (Pr.Sr hν0) Pr.ME (Γ z) (Φ z) W g) -
          (Pr.ME.op : 𝓗 →L[ℂ] 𝓗) (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗)
            (elimH ν (Pr.Sr hν0) Pr.ME (Γ z) (Φ z) W g))))) = _
    rw [hp_eq, map_add, hΓx0, hbr]

/-- Point-level sector/transition burning bounds at a single `z ∈ (thermalData ha).Good`:
combines `burning_elim_eq_sector` with the scalar energy, `√r` operator norm, local `I_M`,
frame operator norm (`≤ C_B`), and Schur inverse (`≤ C_W`) bounds to control `‖R z (C_r h)‖`,
`pairFormDomain`, `stripSup`, and `a^{-1/4} ‖√E (R z (C_r h)).1‖`. -/
theorem burninter_point_at (Pr : CoupledProfile) {ha : 0 < a} (ha1 : 1 ≤ a)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hν0 : 0 < ν) {P M : ℝ}
    {z : ℂ} (hΓ : (thermalData ha).Good z)
    {Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2 Pr.Vm) (nonEig (commonLin ha hν1 hν2 Pr.Vm)) Φ)
    {R : ℂ → 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗}
    (HR : IsResolventOn (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))
      (nonEig (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))) R)
    (hzΓ : z ∈ nonEig (ouGenLin ha))
    (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2 Pr.Vm))
    (hzR : z ∈ nonEig (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)))
    (hu : IsUnit (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z)))
    (hbr : ∀ g : 𝓗, Γ z (g - (Pr.ME.op : 𝓗 →L[ℂ] 𝓗) (Φ z g)) =
      frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z g))
    {CB CW CE CrCol CrE CLocE CLocr Cfb : ℝ}
    (hCB0 : 0 ≤ CB) (hB : ‖frameOp ha z hΓ.ne_zero ν Pr.μ‖ ≤ CB)
    (hCW0 : 0 ≤ CW) (hW : ‖Ring.inverse (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z))‖ ≤ CW)
    (_hCE0 : 0 ≤ CE)
    (hΦE : ‖(Φ z).comp (Pr.SE.op : 𝓗 →L[ℂ] 𝓗)‖ ≤ CE / Real.sqrt ‖z‖)
    (hEΦE : ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗).comp ((Φ z).comp (Pr.SE.op : 𝓗 →L[ℂ] 𝓗))‖ ≤ CE)
    (hCrCol0 : 0 ≤ CrCol)
    (hΦr : ‖(Φ z).comp ((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗)‖ ≤ CrCol / Real.sqrt ‖z‖)
    (hCrE0 : 0 ≤ CrE)
    (hEΦr : ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗).comp ((Φ z).comp ((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗))‖ ≤ CrE)
    (hCLocE0 : 0 ≤ CLocE)
    (hlocE : ∀ h : 𝓗, ∀ x ∈ R10.obsStrip P M,
      ‖ouRep ha (Φ z ((Pr.SE.op : 𝓗 →L[ℂ] 𝓗) h)) x‖ +
        ‖ouRep ha (frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z ((Pr.SE.op : 𝓗 →L[ℂ] 𝓗) h))) x‖ ≤
        CLocE * ‖h‖)
    (hCLocr0 : 0 ≤ CLocr)
    (hlocr : ∀ h : 𝓗, ∀ x ∈ R10.obsStrip P M,
      ‖ouRep ha (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) h)) x‖ +
        ‖ouRep ha (frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) h))) x‖ ≤
        CLocr * ‖h‖)
    (hCfb0 : 0 ≤ Cfb)
    (hfb : ‖(((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗).comp
      ((frameOp ha z hΓ.ne_zero ν Pr.μ).comp ((Φ z).comp (Pr.SE.op : 𝓗 →L[ℂ] 𝓗))))‖ ≤ Cfb)
    (h : 𝓗) :
    let U := R z (R10.burnSource ν Pr h)
    let Cp := 2 * CW * Cfb
    ‖U‖ ≤ max (CE + CrCol * Cp) (CB * (2 * CE + CrCol * Cp)) * ‖z‖ ^ (-(1 / 2 : ℝ)) * ‖h‖ ∧
    R10.pairFormDomain ha U ∧
    R10.stripSup ha P M U ≤ (2 * CLocE + CLocr * Cp) * ‖h‖ ∧
    a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) U.1‖ ≤ (CE + CrE * Cp) * ‖h‖ := by
  intro U Cp
  have hU_mem : R10.pairFormDomain ha U := R10.pairFormDomain.of_ouDomain (HR.mem z hzR _)
  obtain ⟨hU1, hU2⟩ := burning_elim_eq_sector Pr ha hν1 hν2 hν0 hΓ HΓ HΦ HR hzΓ hzΦ hzR hu hbr h
  let Y : 𝓗 := Φ z ((Pr.SE.op : 𝓗 →L[ℂ] 𝓗) h)
  let W : 𝓗 →L[ℂ] 𝓗 := Ring.inverse (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z))
  let p : 𝓗 := ((ν : ℂ)⁻¹) • W (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) (frameOp ha z hΓ.ne_zero ν Pr.μ Y))
  have hν_norm : ‖(ν : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν0]; exact hν2
  have hνi_norm : ‖((ν : ℂ)⁻¹)‖ ≤ 2 := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν0,
      inv_le_comm₀ hν0 two_pos]; linarith
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hΓ.ne_zero
  have hsq_eq : ‖z‖ ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt ‖z‖ := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hz_pos.le, one_div, one_div]
  have hp_norm : ‖p‖ ≤ Cp * ‖h‖ := by
    dsimp only [p]
    rw [norm_smul]
    have h1 : ‖W (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) (frameOp ha z hΓ.ne_zero ν Pr.μ Y))‖ ≤
        CW * (Cfb * ‖h‖) := by
      have h2 := (W.le_opNorm (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) (frameOp ha z hΓ.ne_zero ν Pr.μ Y))).trans
        (mul_le_mul_of_nonneg_right hW (norm_nonneg _))
      have h3 : ‖((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) (frameOp ha z hΓ.ne_zero ν Pr.μ Y)‖ ≤ Cfb * ‖h‖ :=
        ((((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗).comp
          ((frameOp ha z hΓ.ne_zero ν Pr.μ).comp ((Φ z).comp (Pr.SE.op : 𝓗 →L[ℂ] 𝓗)))).le_opNorm h).trans
          (mul_le_mul_of_nonneg_right hfb (norm_nonneg h))
      exact h2.trans (mul_le_mul_of_nonneg_left h3 hCW0)
    calc ‖((ν : ℂ)⁻¹)‖ * ‖W (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) (frameOp ha z hΓ.ne_zero ν Pr.μ Y))‖
        ≤ 2 * (CW * (Cfb * ‖h‖)) := mul_le_mul hνi_norm h1 (norm_nonneg _) zero_le_two
      _ = Cp * ‖h‖ := by ring
  have hY_norm : ‖Y‖ ≤ CE / Real.sqrt ‖z‖ * ‖h‖ :=
    (((Φ z).comp (Pr.SE.op : 𝓗 →L[ℂ] 𝓗)).le_opNorm h).trans
      (mul_le_mul_of_nonneg_right hΦE (norm_nonneg h))
  have hΦrp_norm : ‖Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p)‖ ≤
      CrCol * Cp / Real.sqrt ‖z‖ * ‖h‖ := by
    have h1 : ‖Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p)‖ ≤ CrCol / Real.sqrt ‖z‖ * ‖p‖ :=
      (((Φ z).comp ((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗)).le_opNorm p).trans
        (mul_le_mul_of_nonneg_right hΦr (norm_nonneg p))
    calc _ ≤ CrCol / Real.sqrt ‖z‖ * (Cp * ‖h‖) :=
          h1.trans (mul_le_mul_of_nonneg_left hp_norm (by positivity))
      _ = CrCol * Cp / Real.sqrt ‖z‖ * ‖h‖ := by ring
  -- 1. Ambient norm `‖U‖`
  have hamb : ‖U‖ ≤ max (CE + CrCol * Cp) (CB * (2 * CE + CrCol * Cp)) *
      ‖z‖ ^ (-(1 / 2 : ℝ)) * ‖h‖ := by
    rw [hsq_eq, Prod.norm_def]
    refine max_le ?_ ?_
    · have hu1 : ‖U.1‖ ≤ (CE + CrCol * Cp) * (1 / Real.sqrt ‖z‖) * ‖h‖ := by
        rw [hU1]
        calc ‖-Y - (ν : ℂ) • Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p)‖
            ≤ ‖-Y‖ + ‖(ν : ℂ) • Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p)‖ := norm_sub_le _ _
          _ = ‖Y‖ + ‖(ν : ℂ)‖ * ‖Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p)‖ := by
              rw [norm_neg, norm_smul]
          _ ≤ CE / Real.sqrt ‖z‖ * ‖h‖ + 1 * (CrCol * Cp / Real.sqrt ‖z‖ * ‖h‖) :=
              add_le_add hY_norm (mul_le_mul hν_norm hΦrp_norm (norm_nonneg _) zero_le_one)
          _ = (CE + CrCol * Cp) * (1 / Real.sqrt ‖z‖) * ‖h‖ := by ring
      exact hu1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (norm_nonneg h))
    · have hu2 : ‖U.2‖ ≤ CB * (2 * CE + CrCol * Cp) * (1 / Real.sqrt ‖z‖) * ‖h‖ := by
        rw [hU2]
        have hBY : ‖frameOp ha z hΓ.ne_zero ν Pr.μ Y‖ ≤ CB * (CE / Real.sqrt ‖z‖ * ‖h‖) :=
          ((frameOp ha z hΓ.ne_zero ν Pr.μ).le_opNorm Y).trans
            (mul_le_mul hB hY_norm (norm_nonneg Y) hCB0)
        have hBp : ‖frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p))‖ ≤
            CB * (CrCol * Cp / Real.sqrt ‖z‖ * ‖h‖) :=
          ((frameOp ha z hΓ.ne_zero ν Pr.μ).le_opNorm _).trans
            (mul_le_mul hB hΦrp_norm (norm_nonneg _) hCB0)
        calc ‖((ν : ℂ)⁻¹) • frameOp ha z hΓ.ne_zero ν Pr.μ Y +
              frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p))‖
            ≤ ‖((ν : ℂ)⁻¹)‖ * ‖frameOp ha z hΓ.ne_zero ν Pr.μ Y‖ +
              ‖frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p))‖ := by
              refine (norm_add_le _ _).trans (le_of_eq ?_); rw [norm_smul]
          _ ≤ 2 * (CB * (CE / Real.sqrt ‖z‖ * ‖h‖)) +
              CB * (CrCol * Cp / Real.sqrt ‖z‖ * ‖h‖) :=
              add_le_add (mul_le_mul hνi_norm hBY (norm_nonneg _) zero_le_two) hBp
          _ = CB * (2 * CE + CrCol * Cp) * (1 / Real.sqrt ‖z‖) * ‖h‖ := by ring
      exact hu2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (norm_nonneg h))
  -- 2. Strip supremum on `obsStrip P M`
  have hsup : R10.stripSup ha P M U ≤ (2 * CLocE + CLocr * Cp) * ‖h‖ := by
    have hY_mem : Y ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, HΦ.mem z hzΦ _⟩
    have hΦrp_mem : Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p) ∈ formDomain ha :=
      mem_formDomain_of_ouDomain ha ⟨_, HΦ.mem z hzΦ _⟩
    have hBY_mem : frameOp ha z hΓ.ne_zero ν Pr.μ Y ∈ formDomain ha := by
      rw [← hbr]; exact mem_formDomain_of_ouDomain ha ⟨_, HΓ.mem z hzΓ _⟩
    have hBp_mem : frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p)) ∈
        formDomain ha := by
      rw [← hbr]; exact mem_formDomain_of_ouDomain ha ⟨_, HΓ.mem z hzΓ _⟩
    refine R10.stripSup_le (by positivity) fun x hx => ?_
    have hx0 : 0 ≤ x := hx.1
    have hlocE_x := hlocE h x hx
    have hlocr_p := hlocr p x hx
    have hY_x : ‖ouRep ha Y x‖ ≤ CLocE * ‖h‖ := by linarith [norm_nonneg (ouRep ha (frameOp ha z hΓ.ne_zero ν Pr.μ Y) x)]
    have hBY_x : ‖ouRep ha (frameOp ha z hΓ.ne_zero ν Pr.μ Y) x‖ ≤ CLocE * ‖h‖ := by
      linarith [norm_nonneg (ouRep ha Y x)]
    have hΦrp_x : ‖ouRep ha (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p)) x‖ ≤ CLocr * Cp * ‖h‖ := by
      have h1 : ‖ouRep ha (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p)) x‖ ≤ CLocr * ‖p‖ := by
        linarith [norm_nonneg (ouRep ha (frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p))) x)]
      calc _ ≤ CLocr * (Cp * ‖h‖) := h1.trans (mul_le_mul_of_nonneg_left hp_norm hCLocr0)
        _ = CLocr * Cp * ‖h‖ := by ring
    have hBp_x : ‖ouRep ha (frameOp ha z hΓ.ne_zero ν Pr.μ
        (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p))) x‖ ≤ CLocr * Cp * ‖h‖ := by
      have h1 : ‖ouRep ha (frameOp ha z hΓ.ne_zero ν Pr.μ
          (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p))) x‖ ≤ CLocr * ‖p‖ := by
        linarith [norm_nonneg (ouRep ha (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p)) x)]
      calc _ ≤ CLocr * (Cp * ‖h‖) := h1.trans (mul_le_mul_of_nonneg_left hp_norm hCLocr0)
        _ = CLocr * Cp * ‖h‖ := by ring
    constructor
    · have h1 : ouRep ha U.1 x = -ouRep ha Y x -
          (ν : ℂ) * ouRep ha (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p)) x := by
        have hneg : -Y ∈ formDomain ha := by
          have := smul_mem_formDomain ha (-1 : ℂ) hY_mem; rwa [neg_one_smul] at this
        have hsm : (ν : ℂ) • Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p) ∈ formDomain ha :=
          smul_mem_formDomain ha (ν : ℂ) hΦrp_mem
        have hneg_sm : -((ν : ℂ) • Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p)) ∈ formDomain ha := by
          have := smul_mem_formDomain ha (-1 : ℂ) hsm; rwa [neg_one_smul] at this
        have hadd : U.1 = -Y + -((ν : ℂ) • Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p)) := by
          rw [hU1, sub_eq_add_neg]
        have hu1' : -Y + -((ν : ℂ) • Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p)) ∈ formDomain ha := by
          rw [← hadd]; exact hU_mem.1
        rw [hadd, ouRep_add_of_mem ha hneg hneg_sm hu1' hx0]
        have he1 : ouRep ha (-Y) x = -ouRep ha Y x := by
          have := ouRep_smul_of_mem ha (-1 : ℂ) hY_mem (by rwa [neg_one_smul]) hx0
          simpa only [neg_one_smul, neg_one_mul] using this
        have he2 : ouRep ha (-((ν : ℂ) • Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p))) x =
            -((ν : ℂ) * ouRep ha (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p)) x) := by
          have := ouRep_smul_of_mem ha (-(ν : ℂ)) hΦrp_mem (by rwa [neg_smul]) hx0
          simpa only [neg_smul, neg_mul] using this
        rw [he1, he2, sub_eq_add_neg]
      rw [h1]
      calc ‖-ouRep ha Y x - (ν : ℂ) * ouRep ha (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p)) x‖
          ≤ ‖-ouRep ha Y x‖ +
            ‖(ν : ℂ) * ouRep ha (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p)) x‖ := norm_sub_le _ _
        _ = ‖ouRep ha Y x‖ +
            ‖(ν : ℂ)‖ * ‖ouRep ha (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p)) x‖ := by
            rw [norm_neg, norm_mul]
        _ ≤ CLocE * ‖h‖ + 1 * (CLocr * Cp * ‖h‖) :=
            add_le_add hY_x (mul_le_mul hν_norm hΦrp_x (norm_nonneg _) zero_le_one)
        _ ≤ (2 * CLocE + CLocr * Cp) * ‖h‖ := by nlinarith [hCLocE0, norm_nonneg h]
    · have h2 : ouRep ha U.2 x =
          ((ν : ℂ)⁻¹) * ouRep ha (frameOp ha z hΓ.ne_zero ν Pr.μ Y) x +
            ouRep ha (frameOp ha z hΓ.ne_zero ν Pr.μ
              (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p))) x := by
        have hsm : ((ν : ℂ)⁻¹) • frameOp ha z hΓ.ne_zero ν Pr.μ Y ∈ formDomain ha :=
          smul_mem_formDomain ha ((ν : ℂ)⁻¹) hBY_mem
        have hu2' : ((ν : ℂ)⁻¹) • frameOp ha z hΓ.ne_zero ν Pr.μ Y +
            frameOp ha z hΓ.ne_zero ν Pr.μ (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p)) ∈
            formDomain ha := by
          rw [← hU2]; exact hU_mem.2
        rw [hU2, ouRep_add_of_mem ha hsm hBp_mem hu2' hx0,
          ouRep_smul_of_mem ha ((ν : ℂ)⁻¹) hBY_mem hsm hx0]
      rw [h2]
      calc ‖((ν : ℂ)⁻¹) * ouRep ha (frameOp ha z hΓ.ne_zero ν Pr.μ Y) x +
            ouRep ha (frameOp ha z hΓ.ne_zero ν Pr.μ
              (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p))) x‖
          ≤ ‖((ν : ℂ)⁻¹)‖ * ‖ouRep ha (frameOp ha z hΓ.ne_zero ν Pr.μ Y) x‖ +
            ‖ouRep ha (frameOp ha z hΓ.ne_zero ν Pr.μ
              (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p))) x‖ := by
            refine (norm_add_le _ _).trans (le_of_eq ?_); rw [norm_mul]
        _ ≤ 2 * (CLocE * ‖h‖) + CLocr * Cp * ‖h‖ :=
            add_le_add (mul_le_mul hνi_norm hBY_x (norm_nonneg _) zero_le_two) hBp_x
        _ = (2 * CLocE + CLocr * Cp) * ‖h‖ := by ring
  -- 3. Weighted fuel energy `a^{-1/4} ‖√E U.1‖`
  have hE : a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) U.1‖ ≤ (CE + CrE * Cp) * ‖h‖ := by
    have ha4 : a ^ (-(1 / 4 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ha1 (by norm_num)
    have hSE_u1 : ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) U.1‖ ≤ (CE + CrE * Cp) * ‖h‖ := by
      rw [hU1, map_sub, map_neg, map_smul]
      have h1 : ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) Y‖ ≤ CE * ‖h‖ :=
        (((Pr.SE.op : 𝓗 →L[ℂ] 𝓗).comp ((Φ z).comp (Pr.SE.op : 𝓗 →L[ℂ] 𝓗))).le_opNorm h).trans
          (mul_le_mul_of_nonneg_right hEΦE (norm_nonneg h))
      have h2 : ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p))‖ ≤
          CrE * Cp * ‖h‖ := by
        have h2a : ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p))‖ ≤ CrE * ‖p‖ :=
          (((Pr.SE.op : 𝓗 →L[ℂ] 𝓗).comp ((Φ z).comp ((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗))).le_opNorm p).trans
            (mul_le_mul_of_nonneg_right hEΦr (norm_nonneg p))
        calc _ ≤ CrE * (Cp * ‖h‖) := h2a.trans (mul_le_mul_of_nonneg_left hp_norm hCrE0)
          _ = CrE * Cp * ‖h‖ := by ring
      calc ‖-((Pr.SE.op : 𝓗 →L[ℂ] 𝓗) Y) -
            (ν : ℂ) • (Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p))‖
          ≤ ‖-((Pr.SE.op : 𝓗 →L[ℂ] 𝓗) Y)‖ +
            ‖(ν : ℂ) • (Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p))‖ :=
            norm_sub_le _ _
        _ = ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) Y‖ +
            ‖(ν : ℂ)‖ * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) p))‖ := by
            rw [norm_neg, norm_smul]
        _ ≤ CE * ‖h‖ + 1 * (CrE * Cp * ‖h‖) :=
            add_le_add h1 (mul_le_mul hν_norm h2 (norm_nonneg _) zero_le_one)
        _ = (CE + CrE * Cp) * ‖h‖ := by ring
    calc a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) U.1‖
        ≤ 1 * ((CE + CrE * Cp) * ‖h‖) :=
          mul_le_mul ha4 hSE_u1 (norm_nonneg _) zero_le_one
      _ = (CE + CrE * Cp) * ‖h‖ := one_mul _
  exact ⟨hamb, hU_mem, hsup, hE⟩

end SectorBurnElim

/-! ### Section 3: Exterior Cauchy subtraction (`z` outside `C(0, r)`) -/

section ExteriorCauchy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {U : Set ℂ} {R : ℂ → E →L[ℂ] E}

/-- Exterior Cauchy identity: `(z - T) (cauchyRes R c r z g) = -(rieszP R c r g)` for `r < dist z c`. -/
theorem cauchyRes_T_out (H : IsResolventOn T U R) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hS : sphere c r ⊆ U) (hRc : ContinuousOn R (sphere c r)) {z : ℂ} (hz : r < dist z c) (g : E) :
    ∃ h : cauchyRes R c r z g ∈ D,
      z • cauchyRes R c r z g - T ⟨cauchyRes R c r z g, h⟩ = -(rieszP R c r g) := by
  have hne : ∀ ζ ∈ sphere c r, ζ - z ≠ 0 := by
    intro ζ hζ h; rw [sub_eq_zero] at h; subst h; rw [mem_sphere] at hζ; linarith
  have hφ : ContinuousOn (fun ζ => (ζ - z)⁻¹) (sphere c r) :=
    (continuousOn_id.sub continuousOn_const).inv₀ hne
  obtain ⟨hD, hT⟩ := cInt_mem_T H hr.le (hS (circleMap_mem_sphere c hr.le 0)) hS hRc hφ g
  have e1 : cInt R (fun ζ => (ζ - z)⁻¹ * ζ) c r =
      cInt R (fun _ => 1) c r + z • cInt R (fun ζ => (ζ - z)⁻¹) c r := by
    rw [← cInt_smul]
    unfold cInt
    rw [← circleIntegral.integral_add (cInt_integrable hr.le hRc continuousOn_const)
      (cInt_integrable (φ := fun ζ => z * (ζ - z)⁻¹) hr.le hRc (continuousOn_const.mul hφ))]
    refine circleIntegral.integral_congr hr.le fun ζ hζ => ?_
    beta_reduce
    rw [← add_smul]
    congr 1
    field_simp [hne ζ hζ]
    ring
  rw [e1, circleIntegral_sub_inv_out hr.le hz, zero_smul, sub_zero] at hT
  have hD' : cauchyRes R c r z g ∈ D := by
    rw [cauchyRes_eq, smul_apply]; exact D.smul_mem _ hD
  refine ⟨hD', ?_⟩
  have e : (⟨cauchyRes R c r z g, hD'⟩ : D) =
      (2 * π * I : ℂ)⁻¹ • (⟨cInt R (fun ζ => (ζ - z)⁻¹) c r g, hD⟩ : D) := by
    ext; simp [cauchyRes_eq]
  rw [e, map_smul, hT]
  simp only [cauchyRes_eq, rieszP, smul_apply, add_apply,
    smul_add, smul_smul, mul_comm z (2 * π * I : ℂ)⁻¹]
  abel

/-- **`R(z) Π = -cauchyRes R c r z`** for every non-eigenvalue `z` outside the circle `C(c, r)`. -/
theorem resolvent_mul_rieszP_out (H : IsResolventOn T U R) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hS : sphere c r ⊆ U) (hRc : ContinuousOn R (sphere c r)) {z : ℂ} (hz : r < dist z c)
    (hzU : z ∈ U) : R z * rieszP R c r = -cauchyRes R c r z := by
  ext g
  obtain ⟨hD, h⟩ := cauchyRes_T_out H hr hS hRc hz g
  have hl := H.left z hzU ⟨cauchyRes R c r z g, hD⟩
  rw [h, map_neg] at hl
  simp only [mul_apply_eq_comp, neg_apply]
  exact neg_eq_iff_eq_neg.mp hl

/-- **`R(z)(I - Π) = R(z) + cauchyRes R c r z`** for every non-eigenvalue `z` outside `C(c, r)`. -/
theorem resolvent_mul_one_sub_rieszP_out (H : IsResolventOn T U R) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hS : sphere c r ⊆ U) (hRc : ContinuousOn R (sphere c r)) {z : ℂ} (hz : r < dist z c)
    (hzU : z ∈ U) : R z * (1 - rieszP R c r) = R z + cauchyRes R c r z := by
  rw [mul_sub, mul_one, resolvent_mul_rieszP_out H hr hS hRc hz hzU, sub_neg_eq_add]

section ExteriorCoupled

variable {a ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- Commutation of `ouRep` (first component) with `cauchyRes R 0 r z` for any `z ∉ sphere 0 r`. -/
theorem ouRep_cauchyRes_out_fst (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (Vm β γ ρ : Mult)
    {R : ℂ → 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗}
    (HR : IsResolventOn (coupledLin ha hν1 hν2 Vm β γ ρ)
      (nonEig (coupledLin ha hν1 hν2 Vm β γ ρ)) R)
    {r : ℝ} (hr : 0 < r)
    (hS : sphere (0 : ℂ) r ⊆ nonEig (coupledLin ha hν1 hν2 Vm β γ ρ))
    (hRc : ContinuousOn R (sphere (0 : ℂ) r))
    {z : ℂ} (hz : z ∉ sphere (0 : ℂ) r) {x : ℝ} (hx : 0 ≤ x) (g : 𝓗 × 𝓗) :
    ouRep ha (cauchyRes R 0 r z g).1 x =
      (2 * π * I : ℂ)⁻¹ * ∮ w in C(0, r), (w - z)⁻¹ * ouRep ha (R w g).1 x := by
  have hne : ∀ w ∈ sphere (0 : ℂ) r, w - z ≠ 0 := by
    intro w hw h; rw [sub_eq_zero] at h; subst h; exact hz hw
  have hφ : ContinuousOn (fun w => (w - z)⁻¹) (sphere (0 : ℂ) r) :=
    (continuousOn_id.sub continuousOn_const).inv₀ hne
  have hw₀ : circleMap (0 : ℂ) r 0 ∈ nonEig (coupledLin ha hν1 hν2 Vm β γ ρ) :=
    hS (circleMap_mem_sphere 0 hr.le 0)
  let w₀ : ℂ := circleMap (0 : ℂ) r 0
  let ev : 𝓗 × 𝓗 →L[ℂ] ℂ := resEvalFst ha hν1 hν2 Vm β γ ρ HR hw₀ hx
  have hfac := cInt_factor HR hr.le hw₀ hS hRc hφ
  let M : 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗 :=
    (∮ w in C(0, r), (w - z)⁻¹) • (1 : 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗) +
      cInt R (fun w => (w - z)⁻¹ * (w₀ - w)) 0 r
  have hsq_eq : cauchyRes R 0 r z g = (2 * π * I : ℂ)⁻¹ • R w₀ (M g) := by
    rw [cauchyRes_eq, smul_apply, hfac]; rfl
  have hRmem : (R w₀ (M g)).1 ∈ formDomain ha :=
    (R10.pairFormDomain.of_ouDomain (HR.mem w₀ hw₀ (M g))).1
  have hsm_mem : ((2 * π * I : ℂ)⁻¹ • R w₀ (M g)).1 ∈ formDomain ha := by
    rw [Prod.smul_fst]; exact smul_mem_formDomain ha _ hRmem
  rw [hsq_eq, Prod.smul_fst,
    ouRep_smul_of_mem ha _ hRmem (by simpa only [Prod.smul_fst] using hsm_mem) hx]
  congr 1
  change ev (M g) = _
  have hi2 : CircleIntegrable (fun w => ((w - z)⁻¹ * (w₀ - w)) • R w) 0 r :=
    cInt_integrable hr.le hRc (hφ.mul (continuousOn_const.sub continuousOn_id))
  have hRg : ContinuousOn (fun w => R w g) (sphere (0 : ℂ) r) :=
    (ContinuousLinearMap.apply ℂ (𝓗 × 𝓗) g).continuous.comp_continuousOn hRc
  have hi2g : CircleIntegrable (fun w => ((w - z)⁻¹ * (w₀ - w)) • R w g) 0 r :=
    ((hφ.mul (continuousOn_const.sub continuousOn_id)).smul hRg).circleIntegrable hr.le
  have hi1c : CircleIntegrable (fun w => (w - z)⁻¹ * ev g) 0 r :=
    (hφ.mul continuousOn_const).circleIntegrable hr.le
  have hi2c : CircleIntegrable (fun w => ev (((w - z)⁻¹ * (w₀ - w)) • R w g)) 0 r :=
    (ev.continuous.comp_continuousOn
      ((hφ.mul (continuousOn_const.sub continuousOn_id)).smul hRg)).circleIntegrable hr.le
  have hMg : M g = (∮ w in C(0, r), (w - z)⁻¹) • g +
      ∮ w in C(0, r), ((w - z)⁻¹ * (w₀ - w)) • R w g := by
    dsimp only [M]
    rw [add_apply, smul_apply, one_apply_eq_self, cInt_apply hi2 g]
  have hmul1 : (∮ w in C(0, r), (w - z)⁻¹) * ev g = ∮ w in C(0, r), (w - z)⁻¹ * ev g := by
    simpa only [smul_eq_mul] using
      (circleIntegral.integral_smul_const (ev g) (f := fun w => (w - z)⁻¹) (c := (0 : ℂ)) (R := r)).symm
  rw [hMg, map_add, map_smul, smul_eq_mul, ← clm_circleIntegral ev hi2g,
    hmul1, ← circleIntegral.integral_add hi1c hi2c]
  refine circleIntegral.integral_congr hr.le fun w hw => ?_
  have hwf := HR.factor hw₀ (hS hw)
  have heq : R w g = R w₀ (g + (w₀ - w) • R w g) := by
    have h1 := congrArg (fun T : 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗 => T g) hwf
    simpa only [add_apply, smul_apply, mul_apply_eq_comp, map_add, map_smul] using h1
  have hev_w : ouRep ha (R w g).1 x = ev g + (w₀ - w) * ev (R w g) := by
    conv_lhs => rw [heq]
    change ev (g + (w₀ - w) • R w g) = _
    rw [map_add, map_smul, smul_eq_mul]
  rw [hev_w, map_smul, smul_eq_mul]
  ring

/-- Commutation of `ouRep` (second component) with `cauchyRes R 0 r z` for any `z ∉ sphere 0 r`. -/
theorem ouRep_cauchyRes_out_snd (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (Vm β γ ρ : Mult)
    {R : ℂ → 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗}
    (HR : IsResolventOn (coupledLin ha hν1 hν2 Vm β γ ρ)
      (nonEig (coupledLin ha hν1 hν2 Vm β γ ρ)) R)
    {r : ℝ} (hr : 0 < r)
    (hS : sphere (0 : ℂ) r ⊆ nonEig (coupledLin ha hν1 hν2 Vm β γ ρ))
    (hRc : ContinuousOn R (sphere (0 : ℂ) r))
    {z : ℂ} (hz : z ∉ sphere (0 : ℂ) r) {x : ℝ} (hx : 0 ≤ x) (g : 𝓗 × 𝓗) :
    ouRep ha (cauchyRes R 0 r z g).2 x =
      (2 * π * I : ℂ)⁻¹ * ∮ w in C(0, r), (w - z)⁻¹ * ouRep ha (R w g).2 x := by
  have hne : ∀ w ∈ sphere (0 : ℂ) r, w - z ≠ 0 := by
    intro w hw h; rw [sub_eq_zero] at h; subst h; exact hz hw
  have hφ : ContinuousOn (fun w => (w - z)⁻¹) (sphere (0 : ℂ) r) :=
    (continuousOn_id.sub continuousOn_const).inv₀ hne
  have hw₀ : circleMap (0 : ℂ) r 0 ∈ nonEig (coupledLin ha hν1 hν2 Vm β γ ρ) :=
    hS (circleMap_mem_sphere 0 hr.le 0)
  let w₀ : ℂ := circleMap (0 : ℂ) r 0
  let ev : 𝓗 × 𝓗 →L[ℂ] ℂ := resEvalSnd ha hν1 hν2 Vm β γ ρ HR hw₀ hx
  have hfac := cInt_factor HR hr.le hw₀ hS hRc hφ
  let M : 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗 :=
    (∮ w in C(0, r), (w - z)⁻¹) • (1 : 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗) +
      cInt R (fun w => (w - z)⁻¹ * (w₀ - w)) 0 r
  have hsq_eq : cauchyRes R 0 r z g = (2 * π * I : ℂ)⁻¹ • R w₀ (M g) := by
    rw [cauchyRes_eq, smul_apply, hfac]; rfl
  have hRmem : (R w₀ (M g)).2 ∈ formDomain ha :=
    (R10.pairFormDomain.of_ouDomain (HR.mem w₀ hw₀ (M g))).2
  have hsm_mem : ((2 * π * I : ℂ)⁻¹ • R w₀ (M g)).2 ∈ formDomain ha := by
    rw [Prod.smul_snd]; exact smul_mem_formDomain ha _ hRmem
  rw [hsq_eq, Prod.smul_snd,
    ouRep_smul_of_mem ha _ hRmem (by simpa only [Prod.smul_snd] using hsm_mem) hx]
  congr 1
  change ev (M g) = _
  have hi2 : CircleIntegrable (fun w => ((w - z)⁻¹ * (w₀ - w)) • R w) 0 r :=
    cInt_integrable hr.le hRc (hφ.mul (continuousOn_const.sub continuousOn_id))
  have hRg : ContinuousOn (fun w => R w g) (sphere (0 : ℂ) r) :=
    (ContinuousLinearMap.apply ℂ (𝓗 × 𝓗) g).continuous.comp_continuousOn hRc
  have hi2g : CircleIntegrable (fun w => ((w - z)⁻¹ * (w₀ - w)) • R w g) 0 r :=
    ((hφ.mul (continuousOn_const.sub continuousOn_id)).smul hRg).circleIntegrable hr.le
  have hi1c : CircleIntegrable (fun w => (w - z)⁻¹ * ev g) 0 r :=
    (hφ.mul continuousOn_const).circleIntegrable hr.le
  have hi2c : CircleIntegrable (fun w => ev (((w - z)⁻¹ * (w₀ - w)) • R w g)) 0 r :=
    (ev.continuous.comp_continuousOn
      ((hφ.mul (continuousOn_const.sub continuousOn_id)).smul hRg)).circleIntegrable hr.le
  have hMg : M g = (∮ w in C(0, r), (w - z)⁻¹) • g +
      ∮ w in C(0, r), ((w - z)⁻¹ * (w₀ - w)) • R w g := by
    dsimp only [M]
    rw [add_apply, smul_apply, one_apply_eq_self, cInt_apply hi2 g]
  have hmul1 : (∮ w in C(0, r), (w - z)⁻¹) * ev g = ∮ w in C(0, r), (w - z)⁻¹ * ev g := by
    simpa only [smul_eq_mul] using
      (circleIntegral.integral_smul_const (ev g) (f := fun w => (w - z)⁻¹) (c := (0 : ℂ)) (R := r)).symm
  rw [hMg, map_add, map_smul, smul_eq_mul, ← clm_circleIntegral ev hi2g,
    hmul1, ← circleIntegral.integral_add hi1c hi2c]
  refine circleIntegral.integral_congr hr.le fun w hw => ?_
  have hwf := HR.factor hw₀ (hS hw)
  have heq : R w g = R w₀ (g + (w₀ - w) • R w g) := by
    have h1 := congrArg (fun T : 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗 => T g) hwf
    simpa only [add_apply, smul_apply, mul_apply_eq_comp, map_add, map_smul] using h1
  have hev_w : ouRep ha (R w g).2 x = ev g + (w₀ - w) * ev (R w g) := by
    conv_lhs => rw [heq]
    change ev (g + (w₀ - w) • R w g) = _
    rw [map_add, map_smul, smul_eq_mul]
  rw [hev_w, map_smul, smul_eq_mul]
  ring

/-- Norm bound for an exterior Cauchy integral (`2 * r ≤ ‖z‖`):
`‖(2πi)⁻¹ • ∮_{C(0, r)} (w - z)⁻¹ • f(w) dw‖ ≤ (2 * r / ‖z‖) * B` when `‖f(w)‖ ≤ B` on `|w| = r`. -/
lemma cauchy_ext_norm_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {r B : ℝ} (hr : 0 < r) (_ : 0 ≤ B) {z : ℂ} (hz : 2 * r ≤ ‖z‖)
    {f : ℂ → F} (hf : ∀ w ∈ sphere (0 : ℂ) r, ‖f w‖ ≤ B) :
    ‖(2 * π * I : ℂ)⁻¹ • ∮ w in C(0, r), (w - z)⁻¹ • f w‖ ≤ (2 * r / ‖z‖) * B := by
  have hz0 : 0 < ‖z‖ := by linarith
  rw [norm_smul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  have hbd : ∀ w ∈ sphere (0 : ℂ) r, ‖(w - z)⁻¹ • f w‖ ≤ (2 / ‖z‖) * B := by
    intro w hw
    have hwn : ‖w‖ = r := mem_sphere_zero_iff_norm.mp hw
    have hsub : ‖z‖ / 2 ≤ ‖w - z‖ := by
      have h1 := norm_sub_norm_le z w
      rw [norm_sub_rev] at h1
      linarith
    have hinv : ‖(w - z)⁻¹‖ ≤ 2 / ‖z‖ := by
      rw [norm_inv]
      have hz2 : 0 < ‖z‖ / 2 := by positivity
      calc ‖w - z‖⁻¹ ≤ (‖z‖ / 2)⁻¹ := inv_anti₀ hz2 hsub
        _ = 2 / ‖z‖ := by field_simp
    rw [norm_smul]
    exact mul_le_mul hinv (hf w hw) (norm_nonneg _) (by positivity)
  have hint := circleIntegral.norm_integral_le_of_norm_le_const hr.le hbd
  calc (2 * π)⁻¹ * ‖∮ w in C(0, r), (w - z)⁻¹ • f w‖
      ≤ (2 * π)⁻¹ * (2 * π * r * ((2 / ‖z‖) * B)) :=
        mul_le_mul_of_nonneg_left hint (by positivity)
    _ = (2 * r / ‖z‖) * B := by field_simp [Real.pi_pos.ne', hz0.ne']

/-- Scalar complex specialization of `cauchy_ext_norm_le`. -/
lemma cauchy_ext_norm_le_complex {r B : ℝ} (hr : 0 < r) (hB : 0 ≤ B) {z : ℂ}
    (hz : 2 * r ≤ ‖z‖) {f : ℂ → ℂ} (hf : ∀ w ∈ sphere (0 : ℂ) r, ‖f w‖ ≤ B) :
    ‖(2 * π * I : ℂ)⁻¹ * ∮ w in C(0, r), (w - z)⁻¹ * f w‖ ≤ (2 * r / ‖z‖) * B :=
  cauchy_ext_norm_le hr hB hz hf

/-- **Exterior contour transfer of all four norms (`X²`, `stripSup`, `√E`, `pinX`)**:
if `R w g` obeys bounds `B_amb`, `B_sup`, `B_E`, `B_pin` uniformly on `sphere 0 r`, then for every
`z` with `2 * r ≤ ‖z‖`, `cauchyRes R 0 r z g` lies in `pairFormDomain ha` and obeys the same four
bounds multiplied by `2 * r / ‖z‖`. -/
theorem cauchyRes_out_bounds (Pr : CoupledProfile) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν)
    (hν2 : ν ≤ 1) (hν0 : 0 < ν) {ω w' : ℝ → ℝ} {P M r : ℝ}
    (hP0 : 0 < P) (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0) (hr : 0 < r)
    {R : ℂ → 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗}
    (HR : IsResolventOn (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))
      (nonEig (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))) R)
    (hS : sphere (0 : ℂ) r ⊆ nonEig (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)))
    (hRc : ContinuousOn R (sphere (0 : ℂ) r))
    {g : 𝓗 × 𝓗} {B_amb B_sup B_E B_pin : ℝ}
    (hBamb0 : 0 ≤ B_amb) (hBsup0 : 0 ≤ B_sup) (hBE0 : 0 ≤ B_E) (hBpin0 : 0 ≤ B_pin)
    (hamb : ∀ w ∈ sphere (0 : ℂ) r, ‖R w g‖ ≤ B_amb)
    (hsup : ∀ w ∈ sphere (0 : ℂ) r, R10.stripSup ha P M (R w g) ≤ B_sup)
    (hE : ∀ w ∈ sphere (0 : ℂ) r, a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (R w g).1‖ ≤ B_E)
    (hpin : ∀ w ∈ sphere (0 : ℂ) r, ‖R10.pinX ha ω P w' (R w g)‖ ≤ B_pin)
    {z : ℂ} (hz : 2 * r ≤ ‖z‖) :
    ‖cauchyRes R 0 r z g‖ ≤ (2 * r / ‖z‖) * B_amb ∧
    R10.pairFormDomain ha (cauchyRes R 0 r z g) ∧
    R10.stripSup ha P M (cauchyRes R 0 r z g) ≤ (2 * r / ‖z‖) * B_sup ∧
    a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (cauchyRes R 0 r z g).1‖ ≤ (2 * r / ‖z‖) * B_E ∧
    R10.y0Norm ha Pr P M (cauchyRes R 0 r z g) ≤ (2 * r / ‖z‖) * (B_sup + B_E) ∧
    ‖R10.pinX ha ω P w' (cauchyRes R 0 r z g)‖ ≤ (2 * r / ‖z‖) * B_pin := by
  have hz_out : r < dist z 0 := by rw [dist_zero_right]; linarith
  have hz_ns : z ∉ sphere (0 : ℂ) r := by
    intro h; rw [mem_sphere_zero_iff_norm] at h; linarith
  have hne : ∀ w ∈ sphere (0 : ℂ) r, w - z ≠ 0 := by
    intro w hw h; rw [sub_eq_zero] at h; subst h; exact hz_ns hw
  have hφ : ContinuousOn (fun w => (w - z)⁻¹) (sphere (0 : ℂ) r) :=
    (continuousOn_id.sub continuousOn_const).inv₀ hne
  have hiR : CircleIntegrable (fun w => (w - z)⁻¹ • R w) 0 r := cInt_integrable hr.le hRc hφ
  have hRg : ContinuousOn (fun w => R w g) (sphere (0 : ℂ) r) :=
    (ContinuousLinearMap.apply ℂ (𝓗 × 𝓗) g).continuous.comp_continuousOn hRc
  have hiRg : CircleIntegrable (fun w => (w - z)⁻¹ • R w g) 0 r :=
    (hφ.smul hRg).circleIntegrable hr.le
  have hdom : R10.pairFormDomain ha (cauchyRes R 0 r z g) :=
    R10.pairFormDomain.of_ouDomain (cauchyRes_T_out HR hr hS hRc hz_out g).1
  have hSq_int : cauchyRes R 0 r z g =
      (2 * π * I : ℂ)⁻¹ • ∮ w in C(0, r), (w - z)⁻¹ • R w g := by
    rw [cauchyRes_eq, smul_apply, cInt_apply hiR g]
  have h1 : ‖cauchyRes R 0 r z g‖ ≤ (2 * r / ‖z‖) * B_amb := by
    rw [hSq_int]; exact cauchy_ext_norm_le hr hBamb0 hz hamb
  have h2 : R10.stripSup ha P M (cauchyRes R 0 r z g) ≤ (2 * r / ‖z‖) * B_sup := by
    refine R10.stripSup_le (by positivity) fun x hx => ?_
    have hx0 : 0 ≤ x := hx.1
    constructor
    · rw [ouRep_cauchyRes_out_fst ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) HR hr hS hRc
        hz_ns hx0 g]
      exact cauchy_ext_norm_le_complex hr hBsup0 hz fun w hw =>
        (R10.norm_ouRep_fst_le_stripSup hP0
          (R10.pairFormDomain.of_ouDomain (HR.mem w (hS hw) g)) hx).trans (hsup w hw)
    · rw [ouRep_cauchyRes_out_snd ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) HR hr hS hRc
        hz_ns hx0 g]
      exact cauchy_ext_norm_le_complex hr hBsup0 hz fun w hw =>
        (R10.norm_ouRep_snd_le_stripSup hP0
          (R10.pairFormDomain.of_ouDomain (HR.mem w (hS hw) g)) hx).trans (hsup w hw)
  have h3 : a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (cauchyRes R 0 r z g).1‖ ≤
      (2 * r / ‖z‖) * B_E := by
    let L : 𝓗 × 𝓗 →L[ℂ] 𝓗 :=
      ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) •
        ((Pr.SE.op : 𝓗 →L[ℂ] 𝓗).comp (ContinuousLinearMap.fst ℂ 𝓗 𝓗))
    have hL_norm : ∀ U : 𝓗 × 𝓗, ‖L U‖ = a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) U.1‖ := by
      intro U
      dsimp only [L]
      rw [smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg ha.le _)]
    rw [← hL_norm, hSq_int, map_smul, ← clm_circleIntegral L hiRg]
    have hcongr : (∮ w in C(0, r), L ((w - z)⁻¹ • R w g)) =
        ∮ w in C(0, r), (w - z)⁻¹ • L (R w g) :=
      circleIntegral.integral_congr hr.le fun w _ => map_smul L _ _
    rw [hcongr]
    exact cauchy_ext_norm_le hr hBE0 hz fun w hw => by rw [hL_norm]; exact hE w hw
  have h4 : ‖R10.pinX ha ω P w' (cauchyRes R 0 r z g)‖ ≤ (2 * r / ‖z‖) * B_pin := by
    let Lpin := R10.pinCLM a ω P w' hP0 hω hωs
    rw [R10.pinX_eq_pinCLM hP0 hω hωs hdom.2, hSq_int, map_smul, ← clm_circleIntegral Lpin hiRg]
    have hcongr : (∮ w in C(0, r), Lpin ((w - z)⁻¹ • R w g)) =
        ∮ w in C(0, r), (w - z)⁻¹ • Lpin (R w g) :=
      circleIntegral.integral_congr hr.le fun w _ => map_smul Lpin _ _
    rw [hcongr]
    exact cauchy_ext_norm_le hr hBpin0 hz fun w hw => by
      have hwm := (R10.pairFormDomain.of_ouDomain (HR.mem w (hS hw) g)).2
      rw [← R10.pinX_eq_pinCLM hP0 hω hωs hwm]
      exact hpin w hw
  have hy0 : R10.y0Norm ha Pr P M (cauchyRes R 0 r z g) ≤ (2 * r / ‖z‖) * (B_sup + B_E) := by
    unfold R10.y0Norm; linarith
  exact ⟨h1, hdom, h2, h3, hy0, h4⟩

end ExteriorCoupled

end ExteriorCauchy

/-! ### Section 4: Holomorphic CLM commutation and Cauchy spectral derivatives -/

section SpectralDerivs

/-- Holomorphy of every iterated complex derivative on an open set. -/
lemma differentiableOn_iteratedDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {U : Set ℂ} (hU : IsOpen U) {f : ℂ → E} (hf : DifferentiableOn ℂ f U) :
    ∀ j : ℕ, DifferentiableOn ℂ (iteratedDeriv j f) U
  | 0 => by simpa only [iteratedDeriv_zero] using hf
  | j + 1 => by
    rw [iteratedDeriv_succ]
    exact (differentiableOn_iteratedDeriv hU hf j).deriv hU

/-- Every continuous linear map commutes with complex `iteratedDeriv` on an open set where
`f : ℂ → E` is holomorphic. -/
theorem clm_iteratedDeriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (L : E →L[ℂ] F) {U : Set ℂ} (hU : IsOpen U) {f : ℂ → E} (hf : DifferentiableOn ℂ f U) :
    ∀ (j : ℕ) (z : ℂ), z ∈ U → iteratedDeriv j (fun w => L (f w)) z = L (iteratedDeriv j f z) := by
  intro j
  induction j with
  | zero =>
    intro z _; simp only [iteratedDeriv_zero]
  | succ j ih =>
    intro z hz
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hev : iteratedDeriv j (fun w => L (f w)) =ᶠ[𝓝 z] fun w => L (iteratedDeriv j f w) := by
      filter_upwards [hU.mem_nhds hz] with w hw
      exact ih w hw
    rw [hev.deriv_eq]
    have hdj : DifferentiableAt ℂ (iteratedDeriv j f) z :=
      (differentiableOn_iteratedDeriv hU hf j).differentiableAt (hU.mem_nhds hz)
    exact (L.hasFDerivAt.comp_hasDerivAt z hdj.hasDerivAt).deriv

/-- Holomorphy of `w ↦ R w g` on an open subset of `nonEig`. -/
lemma differentiableOn_resolvent_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {R : ℂ → E →L[ℂ] E} {U : Set ℂ} (hRd : DifferentiableOn ℂ R U) (g : E) :
    DifferentiableOn ℂ (fun w => R w g) U :=
  fun w hw => (ContinuousLinearMap.apply ℂ E g).differentiableAt.comp_differentiableWithinAt w (hRd w hw)

section ResolventDerivs

variable {a ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- Factor representation of `iteratedDeriv j (fun w => R w g) z` through `R w₀` (showing in
particular that every spectral derivative stays in the operator domain `(ouDomain ha)²` and
commutes with `ouRep`). -/
lemma iteratedDeriv_resolvent_factor (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (Vm β γ ρ : Mult) {R : ℂ → 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗}
    (HR : IsResolventOn (coupledLin ha hν1 hν2 Vm β γ ρ)
      (nonEig (coupledLin ha hν1 hν2 Vm β γ ρ)) R)
    {U : Set ℂ} (hU : IsOpen U) (hUn : U ⊆ nonEig (coupledLin ha hν1 hν2 Vm β γ ρ))
    (hRd : DifferentiableOn ℂ R U)
    {w₀ z : ℂ} (hw₀ : w₀ ∈ U) (hz : z ∈ U) (g : 𝓗 × 𝓗) (j : ℕ) :
    let F : ℂ → 𝓗 × 𝓗 := fun w => g + (w₀ - w) • R w g
    DifferentiableOn ℂ F U ∧
    (∀ w ∈ U, R w g = R w₀ (F w)) ∧
    iteratedDeriv j (fun w => R w g) z = R w₀ (iteratedDeriv j F z) := by
  let F : ℂ → 𝓗 × 𝓗 := fun w => g + (w₀ - w) • R w g
  have hF_diff : DifferentiableOn ℂ F U := by
    refine (differentiableOn_const g).add ?_
    exact ((differentiableOn_const w₀).sub differentiableOn_id).smul
      (differentiableOn_resolvent_apply hRd g)
  have hfac : ∀ w ∈ U, R w g = R w₀ (F w) := by
    intro w hw
    have h1 := congrArg (fun T : 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗 => T g) (HR.factor (hUn hw₀) (hUn hw))
    simpa only [F, add_apply, smul_apply, mul_apply_eq_comp, map_add, map_smul] using h1
  have hev : (fun w => R w g) =ᶠ[𝓝 z] fun w => R w₀ (F w) := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact hfac w hw
  have hder : iteratedDeriv j (fun w => R w g) z = R w₀ (iteratedDeriv j F z) := by
    rw [hev.iteratedDeriv_eq j]
    exact clm_iteratedDeriv (R w₀) hU hF_diff j z hz
  exact ⟨hF_diff, hfac, hder⟩

/-- Every spectral derivative `∂_z^j (R(z) g)` lies in `pairFormDomain ha` and commutes with
`ouRep`, `Pr.SE.op`, and `R10.pinX`. -/
theorem iteratedDeriv_resolvent_props (Pr : CoupledProfile) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν)
    (hν2 : ν ≤ 1) (hν0 : 0 < ν) {ω w' : ℝ → ℝ} {P : ℝ}
    (hP0 : 0 < P) (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    {R : ℂ → 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗}
    (HR : IsResolventOn (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))
      (nonEig (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))) R)
    {U : Set ℂ} (hU : IsOpen U)
    (hUn : U ⊆ nonEig (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)))
    (hRd : DifferentiableOn ℂ R U)
    {z : ℂ} (hz : z ∈ U) (g : 𝓗 × 𝓗) (j : ℕ) :
    R10.pairFormDomain ha (iteratedDeriv j (fun w => R w g) z) ∧
    (∀ x, 0 ≤ x →
      DifferentiableOn ℂ (fun w => ouRep ha (R w g).1 x) U ∧
      ouRep ha (iteratedDeriv j (fun w => R w g) z).1 x =
        iteratedDeriv j (fun w => ouRep ha (R w g).1 x) z) ∧
    (∀ x, 0 ≤ x →
      DifferentiableOn ℂ (fun w => ouRep ha (R w g).2 x) U ∧
      ouRep ha (iteratedDeriv j (fun w => R w g) z).2 x =
        iteratedDeriv j (fun w => ouRep ha (R w g).2 x) z) ∧
    ((Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (iteratedDeriv j (fun w => R w g) z).1 =
      iteratedDeriv j (fun w => (Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (R w g).1) z) ∧
    (R10.pinX ha ω P w' (iteratedDeriv j (fun w => R w g) z) =
      iteratedDeriv j (fun w => R10.pinX ha ω P w' (R w g)) z) := by
  obtain ⟨hF_diff, hfac, hder⟩ :=
    iteratedDeriv_resolvent_factor ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)
      HR hU hUn hRd hz hz g j
  let F : ℂ → 𝓗 × 𝓗 := fun w => g + (z - w) • R w g
  have hdom : R10.pairFormDomain ha (iteratedDeriv j (fun w => R w g) z) := by
    rw [hder]; exact R10.pairFormDomain.of_ouDomain (HR.mem z (hUn hz) _)
  have hRg_diff : DifferentiableOn ℂ (fun w => R w g) U := differentiableOn_resolvent_apply hRd g
  refine ⟨hdom, fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · let ev := resEvalFst ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) HR (hUn hz) hx
    have hcongr : ∀ w ∈ U, ouRep ha (R w g).1 x = ev (F w) := fun w hw => by
      rw [hfac w hw]; rfl
    have hev_diff : DifferentiableOn ℂ (fun w => ev (F w)) U :=
      fun w hw => ev.differentiableAt.comp_differentiableWithinAt w (hF_diff w hw)
    have hd1 : DifferentiableOn ℂ (fun w => ouRep ha (R w g).1 x) U := hev_diff.congr hcongr
    have heq : (fun w => ouRep ha (R w g).1 x) =ᶠ[𝓝 z] fun w => ev (F w) := by
      filter_upwards [hU.mem_nhds hz] with w hw; exact hcongr w hw
    refine ⟨hd1, ?_⟩
    rw [heq.iteratedDeriv_eq j, clm_iteratedDeriv ev hU hF_diff j z hz, hder]
    rfl
  · let ev := resEvalSnd ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) HR (hUn hz) hx
    have hcongr : ∀ w ∈ U, ouRep ha (R w g).2 x = ev (F w) := fun w hw => by
      rw [hfac w hw]; rfl
    have hev_diff : DifferentiableOn ℂ (fun w => ev (F w)) U :=
      fun w hw => ev.differentiableAt.comp_differentiableWithinAt w (hF_diff w hw)
    have hd2 : DifferentiableOn ℂ (fun w => ouRep ha (R w g).2 x) U := hev_diff.congr hcongr
    have heq : (fun w => ouRep ha (R w g).2 x) =ᶠ[𝓝 z] fun w => ev (F w) := by
      filter_upwards [hU.mem_nhds hz] with w hw; exact hcongr w hw
    refine ⟨hd2, ?_⟩
    rw [heq.iteratedDeriv_eq j, clm_iteratedDeriv ev hU hF_diff j z hz, hder]
    rfl
  · let LSE : 𝓗 × 𝓗 →L[ℂ] 𝓗 := (Pr.SE.op : 𝓗 →L[ℂ] 𝓗).comp (ContinuousLinearMap.fst ℂ 𝓗 𝓗)
    exact (clm_iteratedDeriv LSE hU hRg_diff j z hz).symm
  · let Lpin := R10.pinCLM a ω P w' hP0 hω hωs
    have hcongr : (fun w => R10.pinX ha ω P w' (R w g)) =ᶠ[𝓝 z] fun w => Lpin (R w g) := by
      filter_upwards [hU.mem_nhds hz] with w hw
      exact R10.pinX_eq_pinCLM hP0 hω hωs
        (R10.pairFormDomain.of_ouDomain (HR.mem w (hUn hw) g)).2
    rw [R10.pinX_eq_pinCLM hP0 hω hωs hdom.2, hcongr.iteratedDeriv_eq j]
    exact (clm_iteratedDeriv Lpin hU hRg_diff j z hz).symm

/-- **Cauchy spectral derivative transfer for unfiltered resolvent rows `R · g`**:
if `closedBall z r ⊆ U` (`U ⊆ nonEig 𝓛` open) and `R w g` obeys `B_amb, B_sup, B_E, B_pin` on
`sphere z r`, then for every `j : ℕ`, `iteratedDeriv j (fun w => R w g) z` lies in
`pairFormDomain ha` and obeys the same four bounds multiplied by `j! / r^j`. -/
theorem resolvent_cauchy_deriv_bounds (Pr : CoupledProfile) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν)
    (hν2 : ν ≤ 1) (hν0 : 0 < ν) {ω w' : ℝ → ℝ} {P M r : ℝ}
    (hP0 : 0 < P) (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0) (hr : 0 < r)
    {R : ℂ → 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗}
    (HR : IsResolventOn (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))
      (nonEig (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))) R)
    {U : Set ℂ} (hU : IsOpen U)
    (hUn : U ⊆ nonEig (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)))
    (hRd : DifferentiableOn ℂ R U)
    {z : ℂ} (hball : closedBall z r ⊆ U)
    {g : 𝓗 × 𝓗} {B_amb B_sup B_E B_pin : ℝ}
    (_hBamb0 : 0 ≤ B_amb) (hBsup0 : 0 ≤ B_sup) (_hBE0 : 0 ≤ B_E) (_hBpin0 : 0 ≤ B_pin)
    (hamb : ∀ w ∈ sphere z r, ‖R w g‖ ≤ B_amb)
    (hsup : ∀ w ∈ sphere z r, R10.stripSup ha P M (R w g) ≤ B_sup)
    (hE : ∀ w ∈ sphere z r, a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (R w g).1‖ ≤ B_E)
    (hpin : ∀ w ∈ sphere z r, ‖R10.pinX ha ω P w' (R w g)‖ ≤ B_pin)
    (j : ℕ) :
    ‖iteratedDeriv j (fun w => R w g) z‖ ≤ (j.factorial : ℝ) * B_amb / r ^ j ∧
    R10.pairFormDomain ha (iteratedDeriv j (fun w => R w g) z) ∧
    R10.stripSup ha P M (iteratedDeriv j (fun w => R w g) z) ≤ (j.factorial : ℝ) * B_sup / r ^ j ∧
    a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (iteratedDeriv j (fun w => R w g) z).1‖ ≤
      (j.factorial : ℝ) * B_E / r ^ j ∧
    R10.y0Norm ha Pr P M (iteratedDeriv j (fun w => R w g) z) ≤
      (j.factorial : ℝ) * (B_sup + B_E) / r ^ j ∧
    ‖R10.pinX ha ω P w' (iteratedDeriv j (fun w => R w g) z)‖ ≤ (j.factorial : ℝ) * B_pin / r ^ j ∧
    R10.pinX ha ω P w' (iteratedDeriv j (fun w => R w g) z) =
      iteratedDeriv j (fun w => R10.pinX ha ω P w' (R w g)) z := by
  have hzU : z ∈ U := hball (mem_closedBall_self hr.le)
  have hRg_diff : DifferentiableOn ℂ (fun w => R w g) U := differentiableOn_resolvent_apply hRd g
  obtain ⟨hdom, hrep1, hrep2, hSE_eq, hpin_eq⟩ :=
    iteratedDeriv_resolvent_props Pr ha hν1 hν2 hν0 hP0 hω hωs HR hU hUn hRd hzU g j
  have hmk_dc : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : ℂ → F},
      DifferentiableOn ℂ f U → DiffContOnCl ℂ f (ball z r) := fun hf =>
    DifferentiableOn.diffContOnCl (by rw [closure_ball z hr.ne']; exact hf.mono hball)
  have h1 : ‖iteratedDeriv j (fun w => R w g) z‖ ≤ (j.factorial : ℝ) * B_amb / r ^ j :=
    Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr (hmk_dc hRg_diff) hamb
  have h2 : R10.stripSup ha P M (iteratedDeriv j (fun w => R w g) z) ≤
      (j.factorial : ℝ) * B_sup / r ^ j := by
    refine R10.stripSup_le (by positivity) fun x hx => ?_
    have hx0 : 0 ≤ x := hx.1
    obtain ⟨hd1, he1⟩ := hrep1 x hx0
    obtain ⟨hd2, he2⟩ := hrep2 x hx0
    constructor
    · rw [he1]
      exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr (hmk_dc hd1)
        fun w hw => (R10.norm_ouRep_fst_le_stripSup hP0
          (R10.pairFormDomain.of_ouDomain (HR.mem w (hUn (hball (sphere_subset_closedBall hw))) g))
          hx).trans (hsup w hw)
    · rw [he2]
      exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr (hmk_dc hd2)
        fun w hw => (R10.norm_ouRep_snd_le_stripSup hP0
          (R10.pairFormDomain.of_ouDomain (HR.mem w (hUn (hball (sphere_subset_closedBall hw))) g))
          hx).trans (hsup w hw)
  have h3 : a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (iteratedDeriv j (fun w => R w g) z).1‖ ≤
      (j.factorial : ℝ) * B_E / r ^ j := by
    let LSE : 𝓗 × 𝓗 →L[ℂ] 𝓗 :=
      ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) •
        ((Pr.SE.op : 𝓗 →L[ℂ] 𝓗).comp (ContinuousLinearMap.fst ℂ 𝓗 𝓗))
    have hL_norm : ∀ V : 𝓗 × 𝓗, ‖LSE V‖ = a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) V.1‖ := by
      intro V; dsimp only [LSE]
      rw [smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg ha.le _)]
    have hL_diff : DifferentiableOn ℂ (fun w => LSE (R w g)) U :=
      fun w hw => LSE.differentiableAt.comp_differentiableWithinAt w (hRg_diff w hw)
    rw [← hL_norm, ← clm_iteratedDeriv LSE hU hRg_diff j z hzU]
    exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr (hmk_dc hL_diff)
      fun w hw => by rw [hL_norm]; exact hE w hw
  have h4 : ‖R10.pinX ha ω P w' (iteratedDeriv j (fun w => R w g) z)‖ ≤
      (j.factorial : ℝ) * B_pin / r ^ j := by
    let Lpin := R10.pinCLM a ω P w' hP0 hω hωs
    have hL_diff : DifferentiableOn ℂ (fun w => Lpin (R w g)) U :=
      fun w hw => Lpin.differentiableAt.comp_differentiableWithinAt w (hRg_diff w hw)
    rw [R10.pinX_eq_pinCLM hP0 hω hωs hdom.2, ← clm_iteratedDeriv Lpin hU hRg_diff j z hzU]
    exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr (hmk_dc hL_diff)
      fun w hw => by
        rw [← R10.pinX_eq_pinCLM hP0 hω hωs
          (R10.pairFormDomain.of_ouDomain (HR.mem w (hUn (hball (sphere_subset_closedBall hw))) g)).2]
        exact hpin w hw
  have hy0 : R10.y0Norm ha Pr P M (iteratedDeriv j (fun w => R w g) z) ≤
      (j.factorial : ℝ) * (B_sup + B_E) / r ^ j := by
    unfold R10.y0Norm
    have : (j.factorial : ℝ) * B_sup / r ^ j + (j.factorial : ℝ) * B_E / r ^ j =
        (j.factorial : ℝ) * (B_sup + B_E) / r ^ j := by ring
    linarith
  exact ⟨h1, hdom, h2, h3, hy0, h4, hpin_eq⟩

/-- **Cauchy spectral derivative transfer for the filtered outputs `(W, k, v)`**:
with cancellation retained inside `W(w) = R w g - k(w) • F_a` BEFORE taking norms, if on
`sphere z r` (with `closedBall z r ⊆ U ⊆ nonEig 𝓛` and `w + P ≠ 0` on `U`) we have
`stripSup (W w) ≤ B_Wsup`, `a^{-1/4} ‖SE (W w).1‖ ≤ B_WE`, `‖k w‖ ≤ B_k`, `‖v w‖ ≤ B_v`,
then for every `j : ℕ`, `iteratedDeriv j W z ∈ pairFormDomain ha` and
`‖∂^j W z‖_{Y₀} + ‖∂^j k z‖ + ‖∂^j v z‖ ≤ j! * (B_Wsup + B_WE + B_k + B_v) / r^j`. -/
theorem filtered_cauchy_deriv_bounds (Pr : CoupledProfile) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν)
    (hν2 : ν ≤ 1) (hν0 : 0 < ν) {ω w' : ℝ → ℝ} {P M r : ℝ}
    (hP0 : 0 < P) (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0) (hr : 0 < r)
    {R : ℂ → 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗}
    (HR : IsResolventOn (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))
      (nonEig (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))) R)
    {U : Set ℂ} (hU : IsOpen U)
    (hUn : U ⊆ nonEig (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)))
    (hRd : DifferentiableOn ℂ R U)
    (hPne : ∀ w ∈ U, w + (P : ℂ) ≠ 0)
    {Fa : 𝓗 × 𝓗} (hFa : R10.pairFormDomain ha Fa)
    {z : ℂ} (hball : closedBall z r ⊆ U)
    {g : 𝓗 × 𝓗} {B_Wsup B_WE B_k B_v : ℝ}
    (hBWsup0 : 0 ≤ B_Wsup) (_hBWE0 : 0 ≤ B_WE) (_hBk0 : 0 ≤ B_k) (_hBv0 : 0 ≤ B_v)
    (hWsup : ∀ w ∈ sphere z r,
      R10.stripSup ha P M (R10.filterW ha ω P w' Fa w (R w g)) ≤ B_Wsup)
    (hWE : ∀ w ∈ sphere z r,
      a ^ (-(1 / 4 : ℝ)) *
        ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (R10.filterW ha ω P w' Fa w (R w g)).1‖ ≤ B_WE)
    (hk : ∀ w ∈ sphere z r, ‖R10.filterK ha ω P w' w (R w g)‖ ≤ B_k)
    (hv : ∀ w ∈ sphere z r, ‖R10.filterV ha ω P w' w (R w g)‖ ≤ B_v)
    (j : ℕ) :
    let kf : ℂ → ℂ := fun w => R10.filterK ha ω P w' w (R w g)
    let Wf : ℂ → 𝓗 × 𝓗 := fun w => R10.filterW ha ω P w' Fa w (R w g)
    let vf : ℂ → ℂ := fun w => R10.filterV ha ω P w' w (R w g)
    R10.pairFormDomain ha (iteratedDeriv j Wf z) ∧
    R10.stripSup ha P M (iteratedDeriv j Wf z) ≤ (j.factorial : ℝ) * B_Wsup / r ^ j ∧
    a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (iteratedDeriv j Wf z).1‖ ≤
      (j.factorial : ℝ) * B_WE / r ^ j ∧
    R10.y0Norm ha Pr P M (iteratedDeriv j Wf z) ≤
      (j.factorial : ℝ) * (B_Wsup + B_WE) / r ^ j ∧
    ‖iteratedDeriv j kf z‖ ≤ (j.factorial : ℝ) * B_k / r ^ j ∧
    ‖iteratedDeriv j vf z‖ ≤ (j.factorial : ℝ) * B_v / r ^ j ∧
    R10.y0Norm ha Pr P M (iteratedDeriv j Wf z) + ‖iteratedDeriv j kf z‖ + ‖iteratedDeriv j vf z‖ ≤
      (j.factorial : ℝ) * (B_Wsup + B_WE + B_k + B_v) / r ^ j := by
  intro kf Wf vf
  have hzU : z ∈ U := hball (mem_closedBall_self hr.le)
  have hRg_diff : DifferentiableOn ℂ (fun w => R w g) U := differentiableOn_resolvent_apply hRd g
  let Lpin := R10.pinCLM a ω P w' hP0 hω hωs
  have hpin_eq : ∀ w ∈ U, R10.pinX ha ω P w' (R w g) = Lpin (R w g) := fun w hw =>
    R10.pinX_eq_pinCLM hP0 hω hωs (R10.pairFormDomain.of_ouDomain (HR.mem w (hUn hw) g)).2
  have hpin_diff : DifferentiableOn ℂ (fun w => R10.pinX ha ω P w' (R w g)) U := by
    have hLpin_diff : DifferentiableOn ℂ (fun w => Lpin (R w g)) U :=
      fun w hw => Lpin.differentiableAt.comp_differentiableWithinAt w (hRg_diff w hw)
    exact hLpin_diff.congr hpin_eq
  have hk_diff : DifferentiableOn ℂ kf U := by
    refine ((differentiableOn_const (P : ℂ)).div
      (differentiableOn_id.add (differentiableOn_const (P : ℂ))) hPne).mul hpin_diff
  have hv_diff : DifferentiableOn ℂ vf U := differentiableOn_id.mul hk_diff
  have hWf_diff : DifferentiableOn ℂ Wf U :=
    hRg_diff.sub (hk_diff.smul (differentiableOn_const Fa))
  -- Exact identity `∂^j Wf z = ∂^j (R · g) z - (∂^j kf z) • Fa`
  let LW : (𝓗 × 𝓗) × ℂ →L[ℂ] 𝓗 × 𝓗 :=
    ContinuousLinearMap.fst ℂ (𝓗 × 𝓗) ℂ -
      (ContinuousLinearMap.toSpanSingleton ℂ Fa).comp (ContinuousLinearMap.snd ℂ (𝓗 × 𝓗) ℂ)
  have hpair_diff : DifferentiableOn ℂ (fun w => (R w g, kf w)) U := hRg_diff.prodMk hk_diff
  have hWf_der : iteratedDeriv j Wf z =
      iteratedDeriv j (fun w => R w g) z - (iteratedDeriv j kf z) • Fa := by
    have h1 := clm_iteratedDeriv LW hU hpair_diff j z hzU
    have hfst := clm_iteratedDeriv (ContinuousLinearMap.fst ℂ (𝓗 × 𝓗) ℂ) hU hpair_diff j z hzU
    have hsnd := clm_iteratedDeriv (ContinuousLinearMap.snd ℂ (𝓗 × 𝓗) ℂ) hU hpair_diff j z hzU
    change iteratedDeriv j (fun w => LW (R w g, kf w)) z = _
    rw [h1]
    change (ContinuousLinearMap.fst ℂ (𝓗 × 𝓗) ℂ) (iteratedDeriv j (fun w => (R w g, kf w)) z) -
      (ContinuousLinearMap.snd ℂ (𝓗 × 𝓗) ℂ) (iteratedDeriv j (fun w => (R w g, kf w)) z) • Fa = _
    rw [← hfst, ← hsnd]; rfl
  obtain ⟨hRdom, hrep1, hrep2, -, -⟩ :=
    iteratedDeriv_resolvent_props Pr ha hν1 hν2 hν0 (w' := w') hP0 hω hωs HR hU hUn hRd hzU g j
  have hWdom : R10.pairFormDomain ha (iteratedDeriv j Wf z) := by
    rw [hWf_der]; exact hRdom.sub (hFa.smul _)
  have hmk_dc : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : ℂ → F},
      DifferentiableOn ℂ f U → DiffContOnCl ℂ f (ball z r) := fun hf =>
    DifferentiableOn.diffContOnCl (by rw [closure_ball z hr.ne']; exact hf.mono hball)
  have hou_sub : ∀ {u v : 𝓗}, u ∈ formDomain ha → v ∈ formDomain ha → ∀ {x : ℝ}, 0 ≤ x →
      ouRep ha (u - v) x = ouRep ha u x - ouRep ha v x := fun {u v} hu hv {x} hx0 => by
    have hnv : -v ∈ formDomain ha := by
      have := smul_mem_formDomain ha (-1 : ℂ) hv; rwa [neg_one_smul] at this
    have huv : u + -v ∈ formDomain ha := add_mem_formDomain ha hu hnv
    rw [sub_eq_add_neg, ouRep_add_of_mem ha hu hnv huv hx0]
    have h1 : ouRep ha (-v) x = -ouRep ha v x := by
      have := ouRep_smul_of_mem ha (-1 : ℂ) hv (by rwa [neg_one_smul]) hx0
      simpa only [neg_one_smul, neg_one_mul] using this
    rw [h1, sub_eq_add_neg]
  -- `stripSup` of `∂^j Wf z`
  have hWsup_bd : R10.stripSup ha P M (iteratedDeriv j Wf z) ≤
      (j.factorial : ℝ) * B_Wsup / r ^ j := by
    refine R10.stripSup_le (by positivity) fun x hx => ?_
    have hx0 : 0 ≤ x := hx.1
    obtain ⟨hd1, he1⟩ := hrep1 x hx0
    obtain ⟨hd2, he2⟩ := hrep2 x hx0
    constructor
    · -- First component
      have hsub_pt : ∀ w ∈ U, ouRep ha (Wf w).1 x =
          ouRep ha (R w g).1 x - kf w * ouRep ha Fa.1 x := fun w hw => by
        have hRm := (R10.pairFormDomain.of_ouDomain (HR.mem w (hUn hw) g)).1
        have hsm := smul_mem_formDomain ha (kf w) hFa.1
        show ouRep ha ((R w g).1 - kf w • Fa.1) x = _
        rw [hou_sub hRm hsm hx0, ouRep_smul_of_mem ha (kf w) hFa.1 hsm hx0]
      have hsub_der : ouRep ha (iteratedDeriv j Wf z).1 x =
          iteratedDeriv j (fun w => ouRep ha (Wf w).1 x) z := by
        have hsm := smul_mem_formDomain ha (iteratedDeriv j kf z) hFa.1
        have heq1 : (iteratedDeriv j Wf z).1 =
            (iteratedDeriv j (fun w => R w g) z).1 - (iteratedDeriv j kf z) • Fa.1 := by
          rw [hWf_der]; rfl
        rw [heq1, hou_sub hRdom.1 hsm hx0,
          ouRep_smul_of_mem ha (iteratedDeriv j kf z) hFa.1 hsm hx0, he1]
        let L1 : ℂ × ℂ →L[ℂ] ℂ :=
          ContinuousLinearMap.fst ℂ ℂ ℂ -
            (ouRep ha Fa.1 x) • ContinuousLinearMap.snd ℂ ℂ ℂ
        have hpd : DifferentiableOn ℂ (fun w => (ouRep ha (R w g).1 x, kf w)) U :=
          hd1.prodMk hk_diff
        have hL1 := clm_iteratedDeriv L1 hU hpd j z hzU
        have hfst := clm_iteratedDeriv (ContinuousLinearMap.fst ℂ ℂ ℂ) hU hpd j z hzU
        have hsnd := clm_iteratedDeriv (ContinuousLinearMap.snd ℂ ℂ ℂ) hU hpd j z hzU
        have hcongr : (fun w => L1 (ouRep ha (R w g).1 x, kf w)) =ᶠ[𝓝 z]
            fun w => ouRep ha (Wf w).1 x := by
          filter_upwards [hU.mem_nhds hzU] with w hw
          rw [hsub_pt w hw]
          show ouRep ha (R w g).1 x - ouRep ha Fa.1 x * kf w = _
          ring
        rw [← hcongr.iteratedDeriv_eq j, hL1]
        change _ = (ContinuousLinearMap.fst ℂ ℂ ℂ) (iteratedDeriv j (fun w => (ouRep ha (R w g).1 x, kf w)) z) -
          ouRep ha Fa.1 x * (ContinuousLinearMap.snd ℂ ℂ ℂ)
            (iteratedDeriv j (fun w => (ouRep ha (R w g).1 x, kf w)) z)
        rw [← hfst, ← hsnd]
        show iteratedDeriv j (fun w => ouRep ha (R w g).1 x) z -
            iteratedDeriv j kf z * ouRep ha Fa.1 x =
          iteratedDeriv j (fun w => ouRep ha (R w g).1 x) z -
            ouRep ha Fa.1 x * iteratedDeriv j kf z
        ring
      have hdW1 : DifferentiableOn ℂ (fun w => ouRep ha (Wf w).1 x) U :=
        (hd1.sub (hk_diff.mul (differentiableOn_const _))).congr hsub_pt
      rw [hsub_der]
      exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr (hmk_dc hdW1)
        fun w hw => by
          have hwU : w ∈ U := hball (sphere_subset_closedBall hw)
          have hWdom_w : R10.pairFormDomain ha (Wf w) :=
            (R10.pairFormDomain.of_ouDomain (HR.mem w (hUn hwU) g)).sub (hFa.smul _)
          exact (R10.norm_ouRep_fst_le_stripSup hP0 hWdom_w hx).trans (hWsup w hw)
    · -- Second component
      have hsub_pt : ∀ w ∈ U, ouRep ha (Wf w).2 x =
          ouRep ha (R w g).2 x - kf w * ouRep ha Fa.2 x := fun w hw => by
        have hRm := (R10.pairFormDomain.of_ouDomain (HR.mem w (hUn hw) g)).2
        have hsm := smul_mem_formDomain ha (kf w) hFa.2
        show ouRep ha ((R w g).2 - kf w • Fa.2) x = _
        rw [hou_sub hRm hsm hx0, ouRep_smul_of_mem ha (kf w) hFa.2 hsm hx0]
      have hsub_der : ouRep ha (iteratedDeriv j Wf z).2 x =
          iteratedDeriv j (fun w => ouRep ha (Wf w).2 x) z := by
        have hsm := smul_mem_formDomain ha (iteratedDeriv j kf z) hFa.2
        have heq2 : (iteratedDeriv j Wf z).2 =
            (iteratedDeriv j (fun w => R w g) z).2 - (iteratedDeriv j kf z) • Fa.2 := by
          rw [hWf_der]; rfl
        rw [heq2, hou_sub hRdom.2 hsm hx0,
          ouRep_smul_of_mem ha (iteratedDeriv j kf z) hFa.2 hsm hx0, he2]
        let L2 : ℂ × ℂ →L[ℂ] ℂ :=
          ContinuousLinearMap.fst ℂ ℂ ℂ -
            (ouRep ha Fa.2 x) • ContinuousLinearMap.snd ℂ ℂ ℂ
        have hpd : DifferentiableOn ℂ (fun w => (ouRep ha (R w g).2 x, kf w)) U :=
          hd2.prodMk hk_diff
        have hL2 := clm_iteratedDeriv L2 hU hpd j z hzU
        have hfst := clm_iteratedDeriv (ContinuousLinearMap.fst ℂ ℂ ℂ) hU hpd j z hzU
        have hsnd := clm_iteratedDeriv (ContinuousLinearMap.snd ℂ ℂ ℂ) hU hpd j z hzU
        have hcongr : (fun w => L2 (ouRep ha (R w g).2 x, kf w)) =ᶠ[𝓝 z]
            fun w => ouRep ha (Wf w).2 x := by
          filter_upwards [hU.mem_nhds hzU] with w hw
          rw [hsub_pt w hw]
          show ouRep ha (R w g).2 x - ouRep ha Fa.2 x * kf w = _
          ring
        rw [← hcongr.iteratedDeriv_eq j, hL2]
        change _ = (ContinuousLinearMap.fst ℂ ℂ ℂ) (iteratedDeriv j (fun w => (ouRep ha (R w g).2 x, kf w)) z) -
          ouRep ha Fa.2 x * (ContinuousLinearMap.snd ℂ ℂ ℂ)
            (iteratedDeriv j (fun w => (ouRep ha (R w g).2 x, kf w)) z)
        rw [← hfst, ← hsnd]
        show iteratedDeriv j (fun w => ouRep ha (R w g).2 x) z -
            iteratedDeriv j kf z * ouRep ha Fa.2 x =
          iteratedDeriv j (fun w => ouRep ha (R w g).2 x) z -
            ouRep ha Fa.2 x * iteratedDeriv j kf z
        ring
      have hdW2 : DifferentiableOn ℂ (fun w => ouRep ha (Wf w).2 x) U :=
        (hd2.sub (hk_diff.mul (differentiableOn_const _))).congr hsub_pt
      rw [hsub_der]
      exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr (hmk_dc hdW2)
        fun w hw => by
          have hwU : w ∈ U := hball (sphere_subset_closedBall hw)
          have hWdom_w : R10.pairFormDomain ha (Wf w) :=
            (R10.pairFormDomain.of_ouDomain (HR.mem w (hUn hwU) g)).sub (hFa.smul _)
          exact (R10.norm_ouRep_snd_le_stripSup hP0 hWdom_w hx).trans (hWsup w hw)
  -- Weighted fuel energy of `∂^j Wf z`
  have hWE_bd : a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (iteratedDeriv j Wf z).1‖ ≤
      (j.factorial : ℝ) * B_WE / r ^ j := by
    let LSE : 𝓗 × 𝓗 →L[ℂ] 𝓗 :=
      ((a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) •
        ((Pr.SE.op : 𝓗 →L[ℂ] 𝓗).comp (ContinuousLinearMap.fst ℂ 𝓗 𝓗))
    have hL_norm : ∀ V : 𝓗 × 𝓗, ‖LSE V‖ = a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) V.1‖ := by
      intro V; dsimp only [LSE]
      rw [smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg ha.le _)]
    have hL_diff : DifferentiableOn ℂ (fun w => LSE (Wf w)) U :=
      fun w hw => LSE.differentiableAt.comp_differentiableWithinAt w (hWf_diff w hw)
    rw [← hL_norm, ← clm_iteratedDeriv LSE hU hWf_diff j z hzU]
    exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr (hmk_dc hL_diff)
      fun w hw => by rw [hL_norm]; exact hWE w hw
  have hWy0_bd : R10.y0Norm ha Pr P M (iteratedDeriv j Wf z) ≤
      (j.factorial : ℝ) * (B_Wsup + B_WE) / r ^ j := by
    unfold R10.y0Norm
    have : (j.factorial : ℝ) * B_Wsup / r ^ j + (j.factorial : ℝ) * B_WE / r ^ j =
        (j.factorial : ℝ) * (B_Wsup + B_WE) / r ^ j := by ring
    linarith
  have hk_bd : ‖iteratedDeriv j kf z‖ ≤ (j.factorial : ℝ) * B_k / r ^ j :=
    Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr (hmk_dc hk_diff) hk
  have hv_bd : ‖iteratedDeriv j vf z‖ ≤ (j.factorial : ℝ) * B_v / r ^ j :=
    Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr (hmk_dc hv_diff) hv
  have hsum : R10.y0Norm ha Pr P M (iteratedDeriv j Wf z) + ‖iteratedDeriv j kf z‖ +
      ‖iteratedDeriv j vf z‖ ≤ (j.factorial : ℝ) * (B_Wsup + B_WE + B_k + B_v) / r ^ j := by
    have : (j.factorial : ℝ) * (B_Wsup + B_WE) / r ^ j + (j.factorial : ℝ) * B_k / r ^ j +
        (j.factorial : ℝ) * B_v / r ^ j =
        (j.factorial : ℝ) * (B_Wsup + B_WE + B_k + B_v) / r ^ j := by ring
    linarith
  exact ⟨hWdom, hWsup_bd, hWE_bd, hWy0_bd, hk_bd, hv_bd, hsum⟩

end ResolventDerivs

/-- Sector filter denominator lower bound (paper line 13235): on `Re w ≥ -(1/4)|w|` with `P > 0`,
`(P + |w|) / 2 ≤ |w + P|`. -/
lemma sector_shifted_norm_lower {w : ℂ} {P : ℝ} (hP : 0 < P) (hre : -(1 / 4 * ‖w‖) ≤ w.re) :
    (P + ‖w‖) / 2 ≤ ‖w + (P : ℂ)‖ := by
  have hsq : ((P + ‖w‖) / 2) ^ 2 ≤ ‖w + (P : ℂ)‖ ^ 2 := by
    have hns : ‖w + (P : ℂ)‖ ^ 2 = ‖w‖ ^ 2 + 2 * P * w.re + P ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
      ring
    rw [hns]
    nlinarith [sq_nonneg (P - ‖w‖), norm_nonneg w, hP, hre]
  exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (norm_nonneg _) hsq

/-- Open interior of the wider sector region `{-(1/192)‖w‖ < w.re ∧ R_lo < ‖w‖ ∧ ‖w‖ < R_hi}`. -/
def sectorOpen (R_lo R_hi : ℝ) : Set ℂ :=
  {w : ℂ | -(1 / 192 * ‖w‖) < w.re ∧ R_lo < ‖w‖ ∧ ‖w‖ < R_hi}

lemma isOpen_sectorOpen (R_lo R_hi : ℝ) : IsOpen (sectorOpen R_lo R_hi) := by
  have h1 : IsOpen {w : ℂ | -(1 / 192 * ‖w‖) < w.re} :=
    isOpen_lt ((continuous_const.mul continuous_norm).neg) Complex.continuous_re
  have h2 : IsOpen {w : ℂ | R_lo < ‖w‖} := isOpen_lt continuous_const continuous_norm
  have h3 : IsOpen {w : ℂ | ‖w‖ < R_hi} := isOpen_lt continuous_norm continuous_const
  exact h1.inter (h2.inter h3)

/-- Every point of the smaller sector/radius range (`-(1/384)|z| ≤ Re z`,
`2 R_lo ≤ |z| ≤ R_hi / 2`, `R_lo > 0`) has `closedBall z (|z| / 1000) ⊆ sectorOpen R_lo R_hi`,
with comparable modulus `|z| / 2 ≤ |w|` on the ball. -/
lemma closedBall_subset_sectorOpen {R_lo R_hi : ℝ} (hlo : 0 < R_lo) {z : ℂ}
    (hre : -(1 / 384 * ‖z‖) ≤ z.re) (hzlo : 2 * R_lo ≤ ‖z‖) (hzhi : ‖z‖ ≤ R_hi / 2) :
    closedBall z (‖z‖ / 1000) ⊆ sectorOpen R_lo R_hi ∧
    ∀ w ∈ closedBall z (‖z‖ / 1000), ‖z‖ / 2 ≤ ‖w‖ := by
  have hz0 : 0 < ‖z‖ := by linarith
  have hmod : ∀ w ∈ closedBall z (‖z‖ / 1000),
      (999 / 1000) * ‖z‖ ≤ ‖w‖ ∧ ‖w‖ ≤ (1001 / 1000) * ‖z‖ := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    have h1 := norm_sub_norm_le z w
    rw [norm_sub_rev] at h1
    have h2 : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by
      have := norm_add_le (w - z) z; simpa only [sub_add_cancel] using this
    constructor <;> linarith
  refine ⟨fun w hw => ?_, fun w hw => by linarith [(hmod w hw).1]⟩
  obtain ⟨hwlo, hwhi⟩ := hmod w hw
  rw [mem_closedBall, dist_eq_norm] at hw
  have hre_diff : z.re - ‖w - z‖ ≤ w.re := by
    have h1 := Complex.abs_re_le_norm (w - z)
    rw [Complex.sub_re] at h1
    have h2 := neg_abs_le (w.re - z.re)
    linarith
  refine ⟨?_, by linarith, by linarith⟩
  nlinarith

end SpectralDerivs

/-! ### Section 5: Theorem `burninterv4:theorem` for the constructed family -/

section BurnInterTheoremFamily

variable {K K' : ℝ → ℝ → ℝ}

private structure BurnInterConsts where
  A₀ : ℝ
  C_N0 : ℝ
  C_N : ℝ
  D_N : ℝ
  C_d : ℝ

set_option maxHeartbeats 4000000 in
/-- **Theorem `burninterv4:theorem` for the constructed family** (paper lines 13164–13199):
for every fixed `ν ∈ [1/2, 1)`, every central contour radius `ρ ∈ (0, 1/32]`, every observation
width `M ≥ 0`, and every continuous compactly supported pin weight `ω` (`supp ω ⊆ [-1, 1]`,
`∫ ω θ' ≠ 0`), there exist `A₀ ≥ 2`, `C_N > 0`, `D_N ≥ 0`, `C_d > 0`, and `β₀` such that for all
`β ≥ β₀`, setting `y = mZero K K' β ν`, `a = y.2.2.2.1`, `P = P_*(a)`, `P_s = asmP … ξ_m`,
`F_a = R10.refCol a (asmF' …) (asmW' …)`, `Π_c = rieszP R 0 (ρ a) = Π_s + Π_amp`, and
`Q_c = 1 - Π_c`:

1. **Wider sector region** (`Re z ≥ -(1/192)|z|`, `A₀ a² ≤ |z| ≤ P_s² / a¹²`):
   - `z ∈ nonEig 𝓛`, and `R z * Q_c = R z + cauchyRes R 0 (ρ a) z`;
   - for BOTH `U = R z (C_r h)` and `U = R z (Q_c (C_r h))`:
     `‖U‖_{X²} ≤ C_N a^{D_N} |z|^{-1/2} ‖h‖` (`burninterv4:ambient`),
     `U ∈ pairFormDomain`, `‖U‖_{Y₀} ≤ C_N a^{D_N} ‖h‖` (`burninterv4:mixed`),
     and `|ℓ U| ≤ C_N a^{D_N} P⁻¹ ‖h‖` (`burninterv4:mixed`);
   - for the filtered triple `(W(z), k(z), v(z))` of `R z (Q_c (C_r h))`:
     `|k(z)| ≤ C_N a^{D_N} / (P + |z|) · ‖h‖`, `|v(z)| ≤ C_N a^{D_N} |z| / (P + |z|) · ‖h‖`,
     and `‖(W(z), k(z), v(z))‖_{Y₀ × ℂ²} ≤ C_N a^{D_N} ‖h‖`.
2. **Smaller sector and radius range** (`Re z ≥ -(1/384)|z|`, `2 A₀ a² ≤ |z| ≤ P_s² / (2 a¹²)`),
   for EVERY integer `j : ℕ` and every `h ∈ X`:
   - for BOTH `f(w) = R w (C_r h)` and `f(w) = R w (Q_c (C_r h))`:
     `‖∂_z^j f(z)‖_{X²} ≤ j! C_d^j (C_N a^{D_N}) |z|^{-1/2} / |z|^j · ‖h‖`,
     `∂_z^j f(z) ∈ pairFormDomain`,
     `‖∂_z^j f(z)‖_{Y₀} ≤ j! C_d^j (C_N a^{D_N}) / |z|^j · ‖h‖`,
     `|ℓ (∂_z^j f(z))| ≤ j! C_d^j (C_N a^{D_N} / P) / |z|^j · ‖h‖`, and
     `ℓ (∂_z^j f(z)) = ∂_z^j (ℓ ∘ f)(z)`;
   - for the filtered outputs `k(w) = filterK … w (R w (Q_c (C_r h)))`,
     `W(w) = filterW … w (R w (Q_c (C_r h)))`, `v(w) = filterV … w (R w (Q_c (C_r h)))`
     (with burning cancellation retained before taking norms):
     `∂_z^j W(z) ∈ pairFormDomain` and
     `‖∂_z^j W(z)‖_{Y₀} + |∂_z^j k(z)| + |∂_z^j v(z)| ≤ j! C_d^j (C_N a^{D_N}) / |z|^j · ‖h‖`. -/
theorem burninterv4_theorem_family (hF : ColdFamily K K') {ν ρ M : ℝ} {ω : ℝ → ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 32) (_hM : 0 ≤ M)
    (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ A₀ C_N D_N C_d β₀ : ℝ,
      2 ≤ A₀ ∧ 0 < C_N ∧ 0 ≤ D_N ∧ 0 < C_d ∧
      ∀ β ≥ β₀,
        let y := mZero K K' β ν
        let a := y.2.2.2.1
        let P := Pstar a
        let Fa := R10.refCol a (asmF' K K' β ν y) (asmW' K K' β ν y)
        ∃ (ha : 0 < a) (Pr : CoupledProfile)
          (R : ℂ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
            (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
          (Ps : ℝ) (_ : 0 < Ps)
          (projS projA : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
            (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))),
          let 𝓛 := coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm
            (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1))
            (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1))
          let projC := rieszP R 0 (ρ * a)
          let Qc := (1 : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
            (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))) - projC
          Pr.E = profE K K' β ν y ∧
          Pr.μ = mMu K ν a y.2.2.1 ∧
          (∀ x, Pr.F x = profE K K' β ν y x * asmF K K' β ν y (max x 0)) ∧
          IsResolventOn 𝓛 (nonEig 𝓛) R ∧
          DifferentiableOn ℂ R (nonEig 𝓛) ∧
          IsOpen (nonEig 𝓛) ∧
          (∃ ξm ≥ 0,
            (∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξm) ∧
            Ps = asmP K K' β ν y ξm) ∧
          Ps / 2 ≤ P ∧ P ≤ 2 * Ps ∧
          sphere (0 : ℂ) (ρ * a) ⊆ nonEig 𝓛 ∧
          projC = projS + projA ∧
          Module.finrank ℂ (LinearMap.range (projS :
            (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →ₗ[ℂ]
              (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))) = 1 ∧
          Module.finrank ℂ (LinearMap.range (projA :
            (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →ₗ[ℂ]
              (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))) = 1 ∧
          R10.pinNormDenom ω P (asmW' K K' β ν y) ≠ 0 ∧
          R10.pairFormDomain ha Fa ∧
          R10.y0Norm ha Pr P M Fa ≤ C_N * a ^ D_N * P ∧
          -- 1. Wider sector region bounds
          (∀ z : ℂ, -(1 / 192 * ‖z‖) ≤ z.re → A₀ * a ^ 2 ≤ ‖z‖ → ‖z‖ ≤ Ps ^ 2 / a ^ 12 →
            z ∈ nonEig 𝓛 ∧
            R z * Qc = R z + cauchyRes R 0 (ρ * a) z ∧
            ∀ h : Lp ℂ 2 (ouMeasure a),
              let U := R z (R10.burnSource ν Pr h)
              let UQ := R z (Qc (R10.burnSource ν Pr h))
              let kf := R10.filterK ha ω P (asmW' K K' β ν y) z UQ
              let Wf := R10.filterW ha ω P (asmW' K K' β ν y) Fa z UQ
              let vf := R10.filterV ha ω P (asmW' K K' β ν y) z UQ
              -- Unsubtracted burning row
              (‖U‖ ≤ C_N * a ^ D_N * ‖z‖ ^ (-(1 / 2 : ℝ)) * ‖h‖ ∧
               R10.pairFormDomain ha U ∧
               R10.y0Norm ha Pr P M U ≤ C_N * a ^ D_N * ‖h‖ ∧
               ‖R10.pinX ha ω P (asmW' K K' β ν y) U‖ ≤ C_N * a ^ D_N / P * ‖h‖) ∧
              -- Central-complement burning row
              (‖UQ‖ ≤ C_N * a ^ D_N * ‖z‖ ^ (-(1 / 2 : ℝ)) * ‖h‖ ∧
               R10.pairFormDomain ha UQ ∧
               R10.y0Norm ha Pr P M UQ ≤ C_N * a ^ D_N * ‖h‖ ∧
               ‖R10.pinX ha ω P (asmW' K K' β ν y) UQ‖ ≤ C_N * a ^ D_N / P * ‖h‖) ∧
              -- Filtered outputs on the wider sector
              (‖kf‖ ≤ C_N * a ^ D_N / (P + ‖z‖) * ‖h‖ ∧
               ‖vf‖ ≤ C_N * a ^ D_N * ‖z‖ / (P + ‖z‖) * ‖h‖ ∧
               R10.y0C2Norm ha Pr P M (Wf, kf, vf) ≤ C_N * a ^ D_N * ‖h‖)) ∧
          -- 2. Smaller sector and radius range: all `j : ℕ` spectral derivatives
          (∀ z : ℂ, -(1 / 384 * ‖z‖) ≤ z.re →
            2 * A₀ * a ^ 2 ≤ ‖z‖ → ‖z‖ ≤ Ps ^ 2 / (2 * a ^ 12) →
            ∀ (j : ℕ) (h : Lp ℂ 2 (ouMeasure a)),
              let f : ℂ → Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a) :=
                fun w => R w (R10.burnSource ν Pr h)
              let fQ : ℂ → Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a) :=
                fun w => R w (Qc (R10.burnSource ν Pr h))
              let kf : ℂ → ℂ := fun w => R10.filterK ha ω P (asmW' K K' β ν y) w (fQ w)
              let Wf : ℂ → Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a) :=
                fun w => R10.filterW ha ω P (asmW' K K' β ν y) Fa w (fQ w)
              let vf : ℂ → ℂ := fun w => R10.filterV ha ω P (asmW' K K' β ν y) w (fQ w)
              -- Derivatives of `R(·) C_r h`
              (‖iteratedDeriv j f z‖ ≤
                (j.factorial : ℝ) * C_d ^ j * (C_N * a ^ D_N) *
                  ‖z‖ ^ (-(1 / 2 : ℝ)) / ‖z‖ ^ j * ‖h‖ ∧
               R10.pairFormDomain ha (iteratedDeriv j f z) ∧
               R10.y0Norm ha Pr P M (iteratedDeriv j f z) ≤
                (j.factorial : ℝ) * C_d ^ j * (C_N * a ^ D_N) / ‖z‖ ^ j * ‖h‖ ∧
               ‖R10.pinX ha ω P (asmW' K K' β ν y) (iteratedDeriv j f z)‖ ≤
                (j.factorial : ℝ) * C_d ^ j * (C_N * a ^ D_N / P) / ‖z‖ ^ j * ‖h‖ ∧
               R10.pinX ha ω P (asmW' K K' β ν y) (iteratedDeriv j f z) =
                iteratedDeriv j (fun w => R10.pinX ha ω P (asmW' K K' β ν y) (f w)) z) ∧
              -- Derivatives of `R(·) Q_c C_r h`
              (‖iteratedDeriv j fQ z‖ ≤
                (j.factorial : ℝ) * C_d ^ j * (C_N * a ^ D_N) *
                  ‖z‖ ^ (-(1 / 2 : ℝ)) / ‖z‖ ^ j * ‖h‖ ∧
               R10.pairFormDomain ha (iteratedDeriv j fQ z) ∧
               R10.y0Norm ha Pr P M (iteratedDeriv j fQ z) ≤
                (j.factorial : ℝ) * C_d ^ j * (C_N * a ^ D_N) / ‖z‖ ^ j * ‖h‖ ∧
               ‖R10.pinX ha ω P (asmW' K K' β ν y) (iteratedDeriv j fQ z)‖ ≤
                (j.factorial : ℝ) * C_d ^ j * (C_N * a ^ D_N / P) / ‖z‖ ^ j * ‖h‖ ∧
               R10.pinX ha ω P (asmW' K K' β ν y) (iteratedDeriv j fQ z) =
                iteratedDeriv j (fun w => R10.pinX ha ω P (asmW' K K' β ν y) (fQ w)) z) ∧
              -- Derivatives of filtered outputs `(W, k, v)` (cancellation retained!)
              (R10.pairFormDomain ha (iteratedDeriv j Wf z) ∧
               R10.y0Norm ha Pr P M (iteratedDeriv j Wf z) +
                  ‖iteratedDeriv j kf z‖ + ‖iteratedDeriv j vf z‖ ≤
                (j.factorial : ℝ) * C_d ^ j * (C_N * a ^ D_N) / ‖z‖ ^ j * ‖h‖)) := by
  have hν0 : 0 < ν := by linarith
  obtain ⟨M₁, hM₁def⟩ : ∃ x : ℝ, x = max M 1 := ⟨_, rfl⟩
  have hM₁_ge1 : 1 ≤ M₁ := by rw [hM₁def]; exact le_max_right M 1
  have hM_le_M₁ : M ≤ M₁ := by rw [hM₁def]; exact le_max_left M 1
  -- Gather the four upstream family theorems
  obtain ⟨A₀_sc, β_sc, C_sc, hA₀_sc, hC_sc0, hsc_fam⟩ :=
    burninterv4_scalar_family hF hν1 hν2 (Cstar := 1) (M := M₁ + 1) one_pos (by linarith)
  obtain ⟨A₀_sec, β_sec, _, _, C_inv, hA₀_sec, _, _, hC_inv0, hsec_fam⟩ :=
    sectorcoupledv4_reduction_family hF hν1 hν2
  obtain ⟨C_amb_low, C_mix_low, D_mix_low, C_pin_low, _, _,
      hCamb_low0, hCmix_low0, hDmix_low0, hCpin_low0, _, _, β_low, hlow_fam⟩ :=
    burnlowv4_theorem_family hF hν1 hν2 hρ0 hρ1 (M := M₁) (by linarith) hω hωs hd₀
  obtain ⟨C_Fa, C_pin_c, β_ref, hCFa0, hCpinc0, href_fam⟩ :=
    refCol_y0_pin_family hF hν1 hν2.le hM₁_ge1 hω hωs hd₀
  -- Bundle opaque β-independent constants
  obtain ⟨Cp_c, hCp_c⟩ : ∃ x : ℝ, x = 2 * C_inv * C_sc := ⟨_, rfl⟩
  obtain ⟨C_amb0, hCamb0⟩ : ∃ x : ℝ,
      x = max (16 + C_sc * Cp_c) ((7 / 2) * (32 + C_sc * Cp_c)) + 2 * ρ * C_amb_low := ⟨_, rfl⟩
  obtain ⟨C_sup0, hCsup0⟩ : ∃ x : ℝ,
      x = (2 * C_sc + C_sc * Cp_c) + C_mix_low := ⟨_, rfl⟩
  obtain ⟨C_E0, hCE0⟩ : ∃ x : ℝ,
      x = (16 + C_sc * Cp_c) + C_mix_low := ⟨_, rfl⟩
  obtain ⟨C_pin0, hCpin0⟩ : ∃ x : ℝ,
      x = C_pin_c * (2 * C_sc + C_sc * Cp_c) + C_pin_low := ⟨_, rfl⟩
  obtain ⟨C_filt0, hCfilt0⟩ : ∃ x : ℝ,
      x = (C_sup0 + C_E0) + 2 * C_pin0 * (C_Fa + 2) := ⟨_, rfl⟩
  obtain ⟨cs, hcsA₀, hcsN0, hcsN, hcsD, hcsd⟩ : ∃ cs : BurnInterConsts,
      cs.A₀ = max A₀_sc A₀_sec ∧
      cs.C_N0 = max (max (max C_amb0 (C_sup0 + C_E0)) (max C_pin0 C_filt0)) C_Fa ∧
      cs.C_N = 4 * max (max (max C_amb0 (C_sup0 + C_E0)) (max C_pin0 C_filt0)) C_Fa ∧
      cs.D_N = max D_mix_low 4 ∧
      cs.C_d = 1000 :=
    ⟨⟨max A₀_sc A₀_sec,
      max (max (max C_amb0 (C_sup0 + C_E0)) (max C_pin0 C_filt0)) C_Fa,
      4 * max (max (max C_amb0 (C_sup0 + C_E0)) (max C_pin0 C_filt0)) C_Fa,
      max D_mix_low 4, 1000⟩, rfl, rfl, rfl, rfl, rfl⟩
  have hCp_c0 : 0 ≤ Cp_c := by rw [hCp_c]; positivity
  have hCamb0_pos : 0 < C_amb0 := by
    rw [hCamb0]
    have h1 : (16 : ℝ) ≤ max (16 + C_sc * Cp_c) ((7 / 2) * (32 + C_sc * Cp_c)) :=
      (by nlinarith only [hC_sc0, hCp_c0] : (16 : ℝ) ≤ 16 + C_sc * Cp_c).trans (le_max_left _ _)
    have h2 : 0 ≤ 2 * ρ * C_amb_low := by positivity
    linarith only [h1, h2]
  have hCsup0_nn : 0 ≤ C_sup0 := by rw [hCsup0]; positivity
  have hCE0_nn : 0 ≤ C_E0 := by rw [hCE0]; positivity
  have hCpin0_nn : 0 ≤ C_pin0 := by rw [hCpin0]; positivity
  have hCfilt0_nn : 0 ≤ C_filt0 := by rw [hCfilt0]; positivity
  have hA₀_ge2 : 2 ≤ cs.A₀ := by rw [hcsA₀]; exact hA₀_sc.trans (le_max_left _ _)
  have hCN0_pos : 0 < cs.C_N0 := by
    rw [hcsN0]
    exact lt_of_lt_of_le hCamb0_pos
      ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hCN_pos : 0 < cs.C_N := by rw [hcsN, ← hcsN0]; linarith only [hCN0_pos]
  have hDN_nn : 0 ≤ cs.D_N := by rw [hcsD]; exact le_trans (by norm_num) (le_max_right _ _)
  have hCd_pos : 0 < cs.C_d := by rw [hcsd]; norm_num
  have hCN_eq : cs.C_N = 4 * cs.C_N0 := by rw [hcsN, hcsN0]
  have hCamb0_le : C_amb0 ≤ cs.C_N0 := by
    rw [hcsN0]; exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hCy0_le : C_sup0 + C_E0 ≤ cs.C_N0 := by
    rw [hcsN0]; exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hCpin0_le : C_pin0 ≤ cs.C_N0 := by
    rw [hcsN0]; exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hCfilt0_le : C_filt0 ≤ cs.C_N0 := by
    rw [hcsN0]; exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hCFa_le : C_Fa ≤ cs.C_N0 := by rw [hcsN0]; exact le_max_right _ _
  refine ⟨cs.A₀, cs.C_N, cs.D_N, cs.C_d, max (max β_sc β_sec) (max β_low β_ref),
    hA₀_ge2, hCN_pos, hDN_nn, hCd_pos, fun β hβ => ?_⟩
  have hβ_sc : β_sc ≤ β := ((le_max_left _ _).trans (le_max_left _ _)).trans hβ
  have hβ_sec : β_sec ≤ β := ((le_max_right _ _).trans (le_max_left _ _)).trans hβ
  have hβ_low : β_low ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans hβ
  have hβ_ref : β_ref ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans hβ
  let y := mZero K K' β ν
  let a := y.2.2.2.1
  let P := Pstar a
  let Fa := R10.refCol a (asmF' K K' β ν y) (asmW' K K' β ν y)
  -- Instantiate all four upstream family results at `β`
  obtain ⟨ha, Pr_sc, Γ_sc, Φ_sc, Ps_sc, hPs_sc0, hPE_sc, hPμ_sc, _, hPF_sc,
    HΓ_sc, HΦ_sc, ⟨ξm_sc, hξm_sc, hmax_sc, hPs_sc_def⟩, hsc_at⟩ := hsc_fam β hβ_sc
  obtain ⟨_, Pr_sec, Γ_sec, Φ_sec, R_sec, Ps_sec, hPs_sec0, hPE_sec, hPμ_sec, _, hPF_sec,
    HΓ_sec, HΦ_sec, HR_sec, ⟨ξm_sec, hξm_sec, hmax_sec, hPs_sec_def⟩, hsec_at⟩ :=
    hsec_fam β hβ_sec
  obtain ⟨_, Pr_low, R_low, _, _, projS_low, projA_low, hPE_low, hPμ_low, hPF_low, HR_low,
    hS_low, _, _, _, hP_split_low, hrankS_low, hrankA_low, _, _, _, _, _, _, _,
    _, _, hcontour_low, _, _, _⟩ := hlow_fam β hβ_low
  obtain ⟨_, Ps, hPs0, ⟨ξm, hξm, hmax, hPs_def⟩, h5e4, hP_16, hPs_16, hP_le_2Ps, hPs_le_2P,
    ha_le_P, _, hstrip_sub, hpin_nz, _, hpin_in, hpin_c_le, hFa_dom, hFa_y0_all⟩ :=
    href_fam β hβ_ref
  have ha1 : 1 ≤ a := by linarith only [h5e4]
  have hP0 : 0 < P := by linarith only [hP_16]
  have hP1 : 1 ≤ P := by linarith only [hP_16]
  have hPs_half : Ps / 2 ≤ P := by linarith only [hPs_le_2P]
  -- Unify `Ps_sc = Ps` and `Ps_sec = Ps`
  have hPs_sc_eq : Ps_sc = Ps := by
    have heq : asmW K K' β ν y ξm_sc = asmW K K' β ν y ξm :=
      le_antisymm (hmax ξm_sc hξm_sc) (hmax_sc ξm hξm)
    rw [hPs_sc_def, hPs_def]; unfold asmP; rw [heq]
  have hPs_sec_eq : Ps_sec = Ps := by
    have heq : asmW K K' β ν y ξm_sec = asmW K K' β ν y ξm :=
      le_antisymm (hmax ξm_sec hξm_sec) (hmax_sec ξm hξm)
    rw [hPs_sec_def, hPs_def]; unfold asmP; rw [heq]
  -- Canonical holomorphic compact coupled resolvent `R` for `Pr_sc`
  obtain ⟨R, HR, hRd, hRo, _⟩ :=
    coupled_resolvent ha hν1 hν2.le Pr_sc.Vm Pr_sc.Bm (Pr_sc.Cm hν0) (Pr_sc.Rm hν0)
  -- Unify `Pr_sec`, `Pr_low`, `Γ_sec`, `Φ_sec`, `R_sec`, `R_low` with `(Pr_sc, Γ_sc, Φ_sc, R)`
  have hE_sec_eq : Pr_sec.E = Pr_sc.E := hPE_sec.trans hPE_sc.symm
  have hμ_sec_eq : Pr_sec.μ = Pr_sc.μ := hPμ_sec.trans hPμ_sc.symm
  have hF_sec_eq : Pr_sec.F = Pr_sc.F := funext fun x => (hPF_sec x).trans (hPF_sc x).symm
  have hE_low_eq : Pr_low.E = Pr_sc.E := hPE_low.trans hPE_sc.symm
  have hμ_low_eq : Pr_low.μ = Pr_sc.μ := hPμ_low.trans hPμ_sc.symm
  have hF_low_eq : Pr_low.F = Pr_sc.F := funext fun x => (hPF_low x).trans (hPF_sc x).symm
  have hV_sec_eq : Pr_sec.Vm.f = Pr_sc.Vm.f := funext fun x => by
    show Pr_sec.μ - Pr_sec.E x = Pr_sc.μ - Pr_sc.E x; rw [hE_sec_eq, hμ_sec_eq]
  obtain ⟨hcom_sec, hΦ_sec_eq⟩ := common_resolvent_eq ha hν1 hν2.le hV_sec_eq HΦ_sec HΦ_sc
  obtain ⟨h𝓛_sec, hR_sec_eq⟩ :=
    coupled_resolvent_eq ha hν1 hν2.le hν0 hE_sec_eq hμ_sec_eq hF_sec_eq HR_sec HR
  obtain ⟨h𝓛_low, hR_low_eq⟩ :=
    coupled_resolvent_eq ha hν1 hν2.le hν0 hE_low_eq hμ_low_eq hF_low_eq HR_low HR
  have hS_sub : sphere (0 : ℂ) (ρ * a) ⊆
      nonEig (coupledLin ha hν1 hν2.le Pr_sc.Vm Pr_sc.Bm (Pr_sc.Cm hν0) (Pr_sc.Rm hν0)) := by
    intro w hw; have := hS_low hw; rwa [h𝓛_low] at this
  have hρa_pos : 0 < ρ * a := by positivity
  have hriesz_eq : rieszP R 0 (ρ * a) = rieszP R_low 0 (ρ * a) := by
    unfold rieszP cInt
    congr 1
    refine circleIntegral.integral_congr hρa_pos.le fun w hw => ?_
    rw [hR_low_eq w (hS_sub hw)]
  have hP_split : rieszP R 0 (ρ * a) = projS_low + projA_low := hriesz_eq.trans hP_split_low
  have hburn_low_eq : ∀ h : Lp ℂ 2 (ouMeasure a),
      R10.burnSource ν Pr_low h = R10.burnSource ν Pr_sc h := fun h => by
    unfold R10.burnSource; rw [profile_SE_eq hE_low_eq]
  have hM_mono : ∀ {U : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)},
      R10.pairFormDomain ha U → R10.y0Norm ha Pr_sc P M U ≤ R10.y0Norm ha Pr_sc P M₁ U := by
    intro U hU
    unfold R10.y0Norm
    have hs : R10.stripSup ha P M U ≤ R10.stripSup ha P M₁ U :=
      R10.stripSup_le (R10.stripSup_nonneg _ _ _ _) fun x hx =>
        ⟨R10.norm_ouRep_fst_le_stripSup hP0 hU (R10.obsStrip_mono hP1 hM_le_M₁ hx),
         R10.norm_ouRep_snd_le_stripSup hP0 hU (R10.obsStrip_mono hP1 hM_le_M₁ hx)⟩
    linarith only [hs]
  have hFa_y0_M1 : R10.y0Norm ha Pr_sc P M₁ Fa ≤ C_Fa * P := hFa_y0_all Pr_sc hPE_sc
  have hFa_y0_M : R10.y0Norm ha Pr_sc P M Fa ≤ cs.C_N * a ^ cs.D_N * P := by
    have haD : 1 ≤ a ^ cs.D_N := Real.one_le_rpow ha1 hDN_nn
    have h1 : C_Fa ≤ cs.C_N := by linarith only [hCFa_le, hCN_eq, hCN0_pos]
    have h2 : C_Fa * P ≤ cs.C_N * a ^ cs.D_N * P := by
      have h3 : C_Fa ≤ cs.C_N * a ^ cs.D_N := by
        calc C_Fa ≤ cs.C_N * 1 := by linarith only [h1]
          _ ≤ cs.C_N * a ^ cs.D_N := mul_le_mul_of_nonneg_left haD hCN_pos.le
      exact mul_le_mul_of_nonneg_right h3 hP0.le
    exact (hM_mono hFa_dom).trans (hFa_y0_M1.trans h2)
  -- Helper powers of `a`
  have ha2_le_4 : a ^ 2 ≤ a ^ (4 : ℝ) := by
    rw [show a ^ 2 = a ^ (2 : ℝ) by norm_cast]
    exact Real.rpow_le_rpow_of_exponent_le ha1 (by norm_num)
  have ha4_le_DN : a ^ (4 : ℝ) ≤ a ^ cs.D_N :=
    Real.rpow_le_rpow_of_exponent_le ha1 (by rw [hcsD]; exact le_max_right _ _)
  have haDmix_le_DN : a ^ D_mix_low ≤ a ^ cs.D_N :=
    Real.rpow_le_rpow_of_exponent_le ha1 (by rw [hcsD]; exact le_max_left _ _)
  have h1_le_aDN : 1 ≤ a ^ cs.D_N := Real.one_le_rpow ha1 hDN_nn
  have ha2_le_DN : a ^ 2 ≤ a ^ cs.D_N := ha2_le_4.trans ha4_le_DN
  have ha4_nat : (a ^ 2) * (a ^ 2) = a ^ (4 : ℝ) := by
    rw [show a ^ (4 : ℝ) = a ^ (4 : ℕ) by norm_cast]; ring
  -- Contour bounds on `sphere 0 (ρ * a)` transferred to `(Pr_sc, R)` at strip width `M₁`
  have hcontour_M1 : ∀ w ∈ sphere (0 : ℂ) (ρ * a), ∀ h : Lp ℂ 2 (ouMeasure a),
      ‖R w (R10.burnSource ν Pr_sc h)‖ ≤ C_amb_low * a ^ (-(1 / 2 : ℝ)) * ‖h‖ ∧
      R10.stripSup ha P M₁ (R w (R10.burnSource ν Pr_sc h)) ≤ C_mix_low * a ^ D_mix_low * ‖h‖ ∧
      a ^ (-(1 / 4 : ℝ)) * ‖(Pr_sc.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
        (R w (R10.burnSource ν Pr_sc h)).1‖ ≤ C_mix_low * a ^ D_mix_low * ‖h‖ ∧
      ‖R10.pinX ha ω P (asmW' K K' β ν y) (R w (R10.burnSource ν Pr_sc h))‖ ≤
        C_pin_low * a ^ D_mix_low / P * ‖h‖ := by
    intro w hw h
    obtain ⟨h1, _, h3, h4⟩ := hcontour_low w hw h
    have hRw : R_low w (R10.burnSource ν Pr_low h) = R w (R10.burnSource ν Pr_sc h) := by
      rw [hburn_low_eq h, hR_low_eq w (hS_sub hw)]
    rw [hRw] at h1 h3 h4
    have hSE_eq : (Pr_low.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) = Pr_sc.SE.op :=
      profile_SE_eq hE_low_eq
    have hy0_eq : R10.y0Norm ha Pr_low P M₁ (R w (R10.burnSource ν Pr_sc h)) =
        R10.y0Norm ha Pr_sc P M₁ (R w (R10.burnSource ν Pr_sc h)) := by
      unfold R10.y0Norm; rw [hSE_eq]
    rw [hy0_eq] at h3
    unfold R10.y0Norm at h3
    have hs_nn := R10.stripSup_nonneg ha P M₁ (R w (R10.burnSource ν Pr_sc h))
    have hE_nn : 0 ≤ a ^ (-(1 / 4 : ℝ)) *
        ‖(Pr_sc.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
          (R w (R10.burnSource ν Pr_sc h)).1‖ := by positivity
    exact ⟨h1, by linarith only [h3, hE_nn], by linarith only [h3, hs_nn], h4⟩
  -- Core sharper bounds (with `C_N0`) throughout the wider sector region
  let 𝓛 := coupledLin ha hν1 hν2.le Pr_sc.Vm Pr_sc.Bm (Pr_sc.Cm hν0) (Pr_sc.Rm hν0)
  let Qc : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) := 1 - rieszP R 0 (ρ * a)
  have hwider_core : ∀ z : ℂ, -(1 / 192 * ‖z‖) ≤ z.re →
      cs.A₀ * a ^ 2 ≤ ‖z‖ → ‖z‖ ≤ Ps ^ 2 / a ^ 12 →
      z ∈ nonEig 𝓛 ∧
      R z * Qc = R z + cauchyRes R 0 (ρ * a) z ∧
      ∀ h : Lp ℂ 2 (ouMeasure a),
        let U := R z (R10.burnSource ν Pr_sc h)
        let UQ := R z (Qc (R10.burnSource ν Pr_sc h))
        let kf := R10.filterK ha ω P (asmW' K K' β ν y) z UQ
        let Wf := R10.filterW ha ω P (asmW' K K' β ν y) Fa z UQ
        let vf := R10.filterV ha ω P (asmW' K K' β ν y) z UQ
        (‖U‖ ≤ C_amb0 * a ^ cs.D_N * ‖z‖ ^ (-(1 / 2 : ℝ)) * ‖h‖ ∧
         R10.pairFormDomain ha U ∧
         R10.stripSup ha P M₁ U ≤ C_sup0 * a ^ cs.D_N * ‖h‖ ∧
         a ^ (-(1 / 4 : ℝ)) * ‖(Pr_sc.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) U.1‖ ≤
           C_E0 * a ^ cs.D_N * ‖h‖ ∧
         ‖R10.pinX ha ω P (asmW' K K' β ν y) U‖ ≤ C_pin0 * a ^ cs.D_N / P * ‖h‖) ∧
        (‖UQ‖ ≤ C_amb0 * a ^ cs.D_N * ‖z‖ ^ (-(1 / 2 : ℝ)) * ‖h‖ ∧
         R10.pairFormDomain ha UQ ∧
         R10.stripSup ha P M₁ UQ ≤ C_sup0 * a ^ cs.D_N * ‖h‖ ∧
         a ^ (-(1 / 4 : ℝ)) * ‖(Pr_sc.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) UQ.1‖ ≤
           C_E0 * a ^ cs.D_N * ‖h‖ ∧
         ‖R10.pinX ha ω P (asmW' K K' β ν y) UQ‖ ≤ C_pin0 * a ^ cs.D_N / P * ‖h‖) ∧
        (‖kf‖ ≤ 2 * C_pin0 * a ^ cs.D_N / (P + ‖z‖) * ‖h‖ ∧
         ‖vf‖ ≤ 2 * C_pin0 * a ^ cs.D_N * ‖z‖ / (P + ‖z‖) * ‖h‖ ∧
         R10.stripSup ha P M₁ Wf ≤ (C_sup0 + 2 * C_pin0 * C_Fa) * a ^ cs.D_N * ‖h‖ ∧
         a ^ (-(1 / 4 : ℝ)) * ‖(Pr_sc.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Wf.1‖ ≤
           (C_E0 + 2 * C_pin0 * C_Fa) * a ^ cs.D_N * ‖h‖ ∧
         R10.y0C2Norm ha Pr_sc P M₁ (Wf, kf, vf) ≤ C_filt0 * a ^ cs.D_N * ‖h‖) := by
    intro z hre hzlo hzhi
    have hA₀_sc_le : A₀_sc * a ^ 2 ≤ ‖z‖ := by
      have : A₀_sc ≤ cs.A₀ := by rw [hcsA₀]; exact le_max_left _ _
      nlinarith only [this, hzlo, sq_nonneg a]
    have hA₀_sec_le : A₀_sec * a ^ 2 ≤ ‖z‖ := by
      have : A₀_sec ≤ cs.A₀ := by rw [hcsA₀]; exact le_max_right _ _
      nlinarith only [this, hzlo, sq_nonneg a]
    have ha12_ge1 : 1 ≤ a ^ 12 := one_le_pow₀ ha1
    have hzhi_sc : ‖z‖ ≤ 1 * Ps_sc ^ 2 := by
      rw [hPs_sc_eq, one_mul]
      exact hzhi.trans (div_le_self (sq_nonneg Ps) ha12_ge1)
    have hzhi_sec : ‖z‖ ≤ Ps_sec ^ 2 / a ^ 12 := by rwa [hPs_sec_eq]
    obtain ⟨hΓ, hzΓ, hzΦ, hB_norm, hbr, hΦE, hEΦE, ⟨hHS_r, hHS_rb⟩, ⟨hHS_Er, hHS_Erb⟩,
      hlocE, hlocr, hfb⟩ :=
      hsc_at (1 / 192) (by norm_num) le_rfl z hre hA₀_sc_le hzhi_sc
    obtain ⟨_, _, hzL_sec, _, _, huS_sec, _, hinvS_sec⟩ :=
      hsec_at (1 / 192) (by norm_num) le_rfl z hre hA₀_sec_le hzhi_sec
    have hzL : z ∈ nonEig 𝓛 := by rwa [h𝓛_sec] at hzL_sec
    have hschur_eq : schurOp (Pr_sec.Sr hν0) Pr_sec.ME (Γ_sec z) (Φ_sec z) =
        schurOp (Pr_sc.Sr hν0) Pr_sc.ME (Γ_sc z) (Φ_sc z) := by
      have hME_eq : (Pr_sec.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) = Pr_sc.ME.op :=
        mult_op_eq hE_sec_eq
      unfold schurOp
      rw [profile_Sr_eq hν0 hF_sec_eq, hME_eq,
        thermal_resolvent_eq ha HΓ_sec HΓ_sc hzΓ, hΦ_sec_eq z hzΦ]
    have huS : IsUnit (1 - schurOp (Pr_sc.Sr hν0) Pr_sc.ME (Γ_sc z) (Φ_sc z)) := by
      rwa [← hschur_eq]
    have hinvS : ‖Ring.inverse (1 - schurOp (Pr_sc.Sr hν0) Pr_sc.ME (Γ_sc z) (Φ_sc z))‖ ≤ C_inv := by
      rwa [← hschur_eq]
    have h2ρa_le : 2 * (ρ * a) ≤ ‖z‖ := by
      have ha_sq : a ≤ a ^ 2 := by nlinarith only [ha1]
      nlinarith only [hA₀_ge2, hzlo, ha_sq, hρ1, ha]
    have ha_le_z : a ≤ ‖z‖ := by nlinarith only [hA₀_ge2, hzlo, ha1]
    have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le ha ha_le_z
    have hz_out : ρ * a < dist z 0 := by rw [dist_zero_right]; linarith only [h2ρa_le, hρa_pos]
    have hQc_eq : R z * Qc = R z + cauchyRes R 0 (ρ * a) z :=
      resolvent_mul_one_sub_rieszP_out HR hρa_pos hS_sub (hRd.continuousOn.mono hS_sub) hz_out hzL
    refine ⟨hzL, hQc_eq, fun h => ?_⟩
    -- 1. Unsubtracted burning row via `burninter_point_at`
    have hΦr_op : ‖(Φ_sc z).comp ((Pr_sc.Sr hν0).op :
        Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))‖ ≤ C_sc * a ^ 2 / Real.sqrt ‖z‖ :=
      (hHS_r.norm_le).trans hHS_rb
    have hEΦr_op : ‖(Pr_sc.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp
        ((Φ_sc z).comp ((Pr_sc.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)))‖ ≤
        C_sc * a ^ 2 :=
      (hHS_Er.norm_le).trans hHS_Erb
    have hlocE_P : ∀ h' : Lp ℂ 2 (ouMeasure a), ∀ x ∈ R10.obsStrip P M₁,
        ‖ouRep ha (Φ_sc z ((Pr_sc.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h')) x‖ +
          ‖ouRep ha (frameOp ha z hΓ.ne_zero ν Pr_sc.μ
            (Φ_sc z ((Pr_sc.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h'))) x‖ ≤
          C_sc * a ^ 2 * ‖h'‖ := fun h' x hx => by
      have hx' : x ∈ R10.obsStrip Ps_sc (M₁ + 1) := by rw [hPs_sc_eq]; exact hstrip_sub hx
      exact hlocE h' x hx'
    have hlocr_P : ∀ h' : Lp ℂ 2 (ouMeasure a), ∀ x ∈ R10.obsStrip P M₁,
        ‖ouRep ha (Φ_sc z (((Pr_sc.Sr hν0).op :
            Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h')) x‖ +
          ‖ouRep ha (frameOp ha z hΓ.ne_zero ν Pr_sc.μ
            (Φ_sc z (((Pr_sc.Sr hν0).op :
              Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h'))) x‖ ≤
          C_sc * a ^ 2 * ‖h'‖ := fun h' x hx => by
      have hx' : x ∈ R10.obsStrip Ps_sc (M₁ + 1) := by rw [hPs_sc_eq]; exact hstrip_sub hx
      exact hlocr h' x hx'
    obtain ⟨hU_amb0, hU_dom, hU_sup0, hU_E0⟩ :=
      burninter_point_at Pr_sc ha1 hν1 hν2.le hν0 hΓ HΓ_sc HΦ_sc HR hzΓ hzΦ hzL huS hbr
        (by norm_num) hB_norm hC_inv0.le hinvS (by norm_num) hΦE hEΦE
        (by positivity) hΦr_op (by positivity) hEΦr_op
        (by positivity) hlocE_P (by positivity) hlocr_P (by positivity) hfb h
    -- Simplify polynomial powers `a²`, `a⁴` ≤ `a^{D_N}`
    have hCp_eq : 2 * C_inv * (C_sc * a ^ 2) = Cp_c * a ^ 2 := by rw [hCp_c]; ring
    have hU_amb_le : max (16 + C_sc * a ^ 2 * (2 * C_inv * (C_sc * a ^ 2)))
        (7 / 2 * (2 * 16 + C_sc * a ^ 2 * (2 * C_inv * (C_sc * a ^ 2)))) ≤
        max (16 + C_sc * Cp_c) ((7 / 2) * (32 + C_sc * Cp_c)) * a ^ cs.D_N := by
      rw [hCp_eq]
      have ha4_prod : C_sc * a ^ 2 * (Cp_c * a ^ 2) = C_sc * Cp_c * a ^ (4 : ℝ) := by
        rw [← ha4_nat]; ring
      rw [ha4_prod]
      have h1 : 16 + C_sc * Cp_c * a ^ (4 : ℝ) ≤ (16 + C_sc * Cp_c) * a ^ cs.D_N := by
        have h1a : C_sc * Cp_c * a ^ (4 : ℝ) ≤ C_sc * Cp_c * a ^ cs.D_N :=
          mul_le_mul_of_nonneg_left ha4_le_DN (by positivity)
        nlinarith only [h1_le_aDN, h1a]
      have h2 : 7 / 2 * (2 * 16 + C_sc * Cp_c * a ^ (4 : ℝ)) ≤
          (7 / 2) * (32 + C_sc * Cp_c) * a ^ cs.D_N := by
        have h2a : C_sc * Cp_c * a ^ (4 : ℝ) ≤ C_sc * Cp_c * a ^ cs.D_N :=
          mul_le_mul_of_nonneg_left ha4_le_DN (by positivity)
        nlinarith only [h1_le_aDN, h2a]
      exact max_le
        (h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
        (h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
    have hU_amb : ‖R z (R10.burnSource ν Pr_sc h)‖ ≤
        max (16 + C_sc * Cp_c) ((7 / 2) * (32 + C_sc * Cp_c)) * a ^ cs.D_N *
          ‖z‖ ^ (-(1 / 2 : ℝ)) * ‖h‖ :=
      hU_amb0.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hU_amb_le (Real.rpow_nonneg hz_pos.le _)) (norm_nonneg h))
    have hU_sup_c : 2 * (C_sc * a ^ 2) + C_sc * a ^ 2 * (2 * C_inv * (C_sc * a ^ 2)) ≤
        (2 * C_sc + C_sc * Cp_c) * a ^ cs.D_N := by
      rw [hCp_eq]
      have ha4_prod : C_sc * a ^ 2 * (Cp_c * a ^ 2) = C_sc * Cp_c * a ^ (4 : ℝ) := by
        rw [← ha4_nat]; ring
      rw [ha4_prod]
      have h1 : C_sc * a ^ 2 ≤ C_sc * a ^ cs.D_N :=
        mul_le_mul_of_nonneg_left ha2_le_DN hC_sc0.le
      have h2 : C_sc * Cp_c * a ^ (4 : ℝ) ≤ C_sc * Cp_c * a ^ cs.D_N :=
        mul_le_mul_of_nonneg_left ha4_le_DN (by positivity)
      linarith only [h1, h2]
    have hU_sup : R10.stripSup ha P M₁ (R z (R10.burnSource ν Pr_sc h)) ≤
        (2 * C_sc + C_sc * Cp_c) * a ^ cs.D_N * ‖h‖ :=
      hU_sup0.trans (mul_le_mul_of_nonneg_right hU_sup_c (norm_nonneg h))
    have hU_E_c : 16 + C_sc * a ^ 2 * (2 * C_inv * (C_sc * a ^ 2)) ≤
        (16 + C_sc * Cp_c) * a ^ cs.D_N := by
      rw [hCp_eq]
      have ha4_prod : C_sc * a ^ 2 * (Cp_c * a ^ 2) = C_sc * Cp_c * a ^ (4 : ℝ) := by
        rw [← ha4_nat]; ring
      rw [ha4_prod]
      have h2 : C_sc * Cp_c * a ^ (4 : ℝ) ≤ C_sc * Cp_c * a ^ cs.D_N :=
        mul_le_mul_of_nonneg_left ha4_le_DN (by positivity)
      nlinarith only [h1_le_aDN, h2]
    have hU_E : a ^ (-(1 / 4 : ℝ)) *
        ‖(Pr_sc.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
          (R z (R10.burnSource ν Pr_sc h)).1‖ ≤ (16 + C_sc * Cp_c) * a ^ cs.D_N * ‖h‖ :=
      hU_E0.trans (mul_le_mul_of_nonneg_right hU_E_c (norm_nonneg h))
    have hU_pin : ‖R10.pinX ha ω P (asmW' K K' β ν y) (R z (R10.burnSource ν Pr_sc h))‖ ≤
        C_pin_c * (2 * C_sc + C_sc * Cp_c) * a ^ cs.D_N / P * ‖h‖ := by
      have hpb := R10.pinX_bound_of_stripSup (ha := ha) (ω := ω) (w' := asmW' K K' β ν y)
        (P := P) (M := M₁) hP0 hω hωs (fun x hx => (hpin_in x hx).1)
        (fun x hx => (hpin_in x hx).2) hU_dom
      calc ‖R10.pinX ha ω P (asmW' K K' β ν y) (R z (R10.burnSource ν Pr_sc h))‖
          ≤ (C_pin_c / P) * ((2 * C_sc + C_sc * Cp_c) * a ^ cs.D_N * ‖h‖) :=
            hpb.trans (mul_le_mul (div_le_div_of_nonneg_right hpin_c_le hP0.le) hU_sup
              (R10.stripSup_nonneg _ _ _ _) (by positivity))
        _ = C_pin_c * (2 * C_sc + C_sc * Cp_c) * a ^ cs.D_N / P * ‖h‖ := by ring
    -- 2. Exterior Cauchy subtraction term `cauchyRes R 0 (ρ * a) z (C_r h)`
    obtain ⟨hC_amb0, hC_dom, hC_sup0, hC_E0, _, hC_pin0⟩ :=
      cauchyRes_out_bounds Pr_sc ha hν1 hν2.le hν0 hP0 hω hωs hρa_pos HR hS_sub
        (hRd.continuousOn.mono hS_sub)
        (by positivity) (by positivity) (by positivity) (by positivity)
        (fun w hw => (hcontour_M1 w hw h).1)
        (fun w hw => (hcontour_M1 w hw h).2.1)
        (fun w hw => (hcontour_M1 w hw h).2.2.1)
        (fun w hw => (hcontour_M1 w hw h).2.2.2) h2ρa_le
    have hfac_le1 : 2 * (ρ * a) / ‖z‖ ≤ 1 := (div_le_one hz_pos).mpr h2ρa_le
    have hC_amb : ‖cauchyRes R 0 (ρ * a) z (R10.burnSource ν Pr_sc h)‖ ≤
        2 * ρ * C_amb_low * a ^ cs.D_N * ‖z‖ ^ (-(1 / 2 : ℝ)) * ‖h‖ := by
      have ha_rpow : a * a ^ (-(1 / 2 : ℝ)) = Real.sqrt a := by
        rw [Real.sqrt_eq_rpow]
        have := Real.rpow_add ha (1 : ℝ) (-(1 / 2 : ℝ))
        norm_num at this
        exact this.symm
      have hz_rpow : 1 / Real.sqrt ‖z‖ = ‖z‖ ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_neg hz_pos.le, one_div, one_div]
      have hsub := central_subtraction_small ha ha_le_z
      have h1 : 2 * (ρ * a) / ‖z‖ * (C_amb_low * a ^ (-(1 / 2 : ℝ)) * ‖h‖) =
          2 * ρ * C_amb_low * (Real.sqrt a / ‖z‖) * ‖h‖ := by
        calc 2 * (ρ * a) / ‖z‖ * (C_amb_low * a ^ (-(1 / 2 : ℝ)) * ‖h‖)
            = 2 * ρ * C_amb_low * ((a * a ^ (-(1 / 2 : ℝ))) / ‖z‖) * ‖h‖ := by ring
          _ = 2 * ρ * C_amb_low * (Real.sqrt a / ‖z‖) * ‖h‖ := by rw [ha_rpow]
      have h2 : 2 * ρ * C_amb_low * (Real.sqrt a / ‖z‖) * ‖h‖ ≤
          2 * ρ * C_amb_low * ‖z‖ ^ (-(1 / 2 : ℝ)) * ‖h‖ := by
        rw [← hz_rpow]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsub (by positivity)) (norm_nonneg h)
      have h3 : 2 * ρ * C_amb_low * ‖z‖ ^ (-(1 / 2 : ℝ)) * ‖h‖ ≤
          2 * ρ * C_amb_low * a ^ cs.D_N * ‖z‖ ^ (-(1 / 2 : ℝ)) * ‖h‖ := by
        have h3a : 2 * ρ * C_amb_low ≤ 2 * ρ * C_amb_low * a ^ cs.D_N := by
          calc 2 * ρ * C_amb_low = 2 * ρ * C_amb_low * 1 := (mul_one _).symm
            _ ≤ 2 * ρ * C_amb_low * a ^ cs.D_N := mul_le_mul_of_nonneg_left h1_le_aDN (by positivity)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h3a (Real.rpow_nonneg hz_pos.le _)) (norm_nonneg h)
      exact hC_amb0.trans ((le_of_eq h1).trans (h2.trans h3))
    have hC_sup : R10.stripSup ha P M₁ (cauchyRes R 0 (ρ * a) z (R10.burnSource ν Pr_sc h)) ≤
        C_mix_low * a ^ cs.D_N * ‖h‖ := by
      have h1 : (2 * (ρ * a) / ‖z‖) * (C_mix_low * a ^ D_mix_low * ‖h‖) ≤
          1 * (C_mix_low * a ^ cs.D_N * ‖h‖) :=
        mul_le_mul hfac_le1 (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left haDmix_le_DN hCmix_low0) (norm_nonneg h))
          (by positivity) zero_le_one
      rw [one_mul] at h1
      exact hC_sup0.trans h1
    have hC_E : a ^ (-(1 / 4 : ℝ)) *
        ‖(Pr_sc.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
          (cauchyRes R 0 (ρ * a) z (R10.burnSource ν Pr_sc h)).1‖ ≤
        C_mix_low * a ^ cs.D_N * ‖h‖ := by
      have h1 : (2 * (ρ * a) / ‖z‖) * (C_mix_low * a ^ D_mix_low * ‖h‖) ≤
          1 * (C_mix_low * a ^ cs.D_N * ‖h‖) :=
        mul_le_mul hfac_le1 (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left haDmix_le_DN hCmix_low0) (norm_nonneg h))
          (by positivity) zero_le_one
      rw [one_mul] at h1
      exact hC_E0.trans h1
    have hC_pin : ‖R10.pinX ha ω P (asmW' K K' β ν y)
        (cauchyRes R 0 (ρ * a) z (R10.burnSource ν Pr_sc h))‖ ≤
        C_pin_low * a ^ cs.D_N / P * ‖h‖ := by
      have h1 : (2 * (ρ * a) / ‖z‖) * (C_pin_low * a ^ D_mix_low / P * ‖h‖) ≤
          1 * (C_pin_low * a ^ cs.D_N / P * ‖h‖) :=
        mul_le_mul hfac_le1 (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left haDmix_le_DN hCpin_low0) hP0.le) (norm_nonneg h))
          (by positivity) zero_le_one
      rw [one_mul] at h1
      exact hC_pin0.trans h1
    -- 3. Combine into `UQ = R z (Qc (C_r h)) = U + cauchyRes R 0 (ρa) z (C_r h)`
    have hUQ_eq : R z (Qc (R10.burnSource ν Pr_sc h)) =
        R z (R10.burnSource ν Pr_sc h) + cauchyRes R 0 (ρ * a) z (R10.burnSource ν Pr_sc h) := by
      have := congrArg (fun T : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
          (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) => T (R10.burnSource ν Pr_sc h)) hQc_eq
      simpa only [mul_apply_eq_comp, add_apply] using this
    have hUQ_dom : R10.pairFormDomain ha (R z (Qc (R10.burnSource ν Pr_sc h))) := by
      rw [hUQ_eq]; exact hU_dom.add hC_dom
    have hUQ_amb : ‖R z (Qc (R10.burnSource ν Pr_sc h))‖ ≤
        C_amb0 * a ^ cs.D_N * ‖z‖ ^ (-(1 / 2 : ℝ)) * ‖h‖ := by
      rw [hUQ_eq]
      calc ‖R z (R10.burnSource ν Pr_sc h) + cauchyRes R 0 (ρ * a) z (R10.burnSource ν Pr_sc h)‖
          ≤ ‖R z (R10.burnSource ν Pr_sc h)‖ +
            ‖cauchyRes R 0 (ρ * a) z (R10.burnSource ν Pr_sc h)‖ := norm_add_le _ _
        _ ≤ max (16 + C_sc * Cp_c) ((7 / 2) * (32 + C_sc * Cp_c)) * a ^ cs.D_N *
              ‖z‖ ^ (-(1 / 2 : ℝ)) * ‖h‖ +
            2 * ρ * C_amb_low * a ^ cs.D_N * ‖z‖ ^ (-(1 / 2 : ℝ)) * ‖h‖ := add_le_add hU_amb hC_amb
        _ = C_amb0 * a ^ cs.D_N * ‖z‖ ^ (-(1 / 2 : ℝ)) * ‖h‖ := by rw [hCamb0]; ring
    have hUQ_sup : R10.stripSup ha P M₁ (R z (Qc (R10.burnSource ν Pr_sc h))) ≤
        C_sup0 * a ^ cs.D_N * ‖h‖ := by
      rw [hUQ_eq]
      calc R10.stripSup ha P M₁ (R z (R10.burnSource ν Pr_sc h) +
              cauchyRes R 0 (ρ * a) z (R10.burnSource ν Pr_sc h))
          ≤ R10.stripSup ha P M₁ (R z (R10.burnSource ν Pr_sc h)) +
            R10.stripSup ha P M₁ (cauchyRes R 0 (ρ * a) z (R10.burnSource ν Pr_sc h)) :=
            R10.stripSup_add_le hP0 hU_dom hC_dom
        _ ≤ (2 * C_sc + C_sc * Cp_c) * a ^ cs.D_N * ‖h‖ + C_mix_low * a ^ cs.D_N * ‖h‖ :=
            add_le_add hU_sup hC_sup
        _ = C_sup0 * a ^ cs.D_N * ‖h‖ := by rw [hCsup0]; ring
    have hUQ_E : a ^ (-(1 / 4 : ℝ)) *
        ‖(Pr_sc.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
          (R z (Qc (R10.burnSource ν Pr_sc h))).1‖ ≤ C_E0 * a ^ cs.D_N * ‖h‖ := by
      rw [hUQ_eq, Prod.fst_add, map_add]
      have htri := norm_add_le
        ((Pr_sc.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
          (R z (R10.burnSource ν Pr_sc h)).1)
        ((Pr_sc.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
          (cauchyRes R 0 (ρ * a) z (R10.burnSource ν Pr_sc h)).1)
      have ha4_nn : 0 ≤ a ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg ha.le _
      calc a ^ (-(1 / 4 : ℝ)) * ‖(Pr_sc.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
              (R z (R10.burnSource ν Pr_sc h)).1 +
            (Pr_sc.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
              (cauchyRes R 0 (ρ * a) z (R10.burnSource ν Pr_sc h)).1‖
          ≤ a ^ (-(1 / 4 : ℝ)) * ‖(Pr_sc.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
              (R z (R10.burnSource ν Pr_sc h)).1‖ +
            a ^ (-(1 / 4 : ℝ)) * ‖(Pr_sc.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
              (cauchyRes R 0 (ρ * a) z (R10.burnSource ν Pr_sc h)).1‖ := by
            have := mul_le_mul_of_nonneg_left htri ha4_nn; linarith only [this]
        _ ≤ (16 + C_sc * Cp_c) * a ^ cs.D_N * ‖h‖ + C_mix_low * a ^ cs.D_N * ‖h‖ :=
            add_le_add hU_E hC_E
        _ = C_E0 * a ^ cs.D_N * ‖h‖ := by rw [hCE0]; ring
    have hUQ_pin : ‖R10.pinX ha ω P (asmW' K K' β ν y) (R z (Qc (R10.burnSource ν Pr_sc h)))‖ ≤
        C_pin0 * a ^ cs.D_N / P * ‖h‖ := by
      rw [hUQ_eq, R10.pinX_add hP0 hω hωs hU_dom.2 hC_dom.2]
      calc ‖R10.pinX ha ω P (asmW' K K' β ν y) (R z (R10.burnSource ν Pr_sc h)) +
            R10.pinX ha ω P (asmW' K K' β ν y)
              (cauchyRes R 0 (ρ * a) z (R10.burnSource ν Pr_sc h))‖
          ≤ ‖R10.pinX ha ω P (asmW' K K' β ν y) (R z (R10.burnSource ν Pr_sc h))‖ +
            ‖R10.pinX ha ω P (asmW' K K' β ν y)
              (cauchyRes R 0 (ρ * a) z (R10.burnSource ν Pr_sc h))‖ := norm_add_le _ _
        _ ≤ C_pin_c * (2 * C_sc + C_sc * Cp_c) * a ^ cs.D_N / P * ‖h‖ +
            C_pin_low * a ^ cs.D_N / P * ‖h‖ := add_le_add hU_pin hC_pin
        _ = C_pin0 * a ^ cs.D_N / P * ‖h‖ := by rw [hCpin0]; ring
    -- Also raise `U` bounds cleanly to `C_amb0, C_sup0, C_E0, C_pin0`
    have hU_amb' : ‖R z (R10.burnSource ν Pr_sc h)‖ ≤
        C_amb0 * a ^ cs.D_N * ‖z‖ ^ (-(1 / 2 : ℝ)) * ‖h‖ := by
      have h1 : max (16 + C_sc * Cp_c) ((7 / 2) * (32 + C_sc * Cp_c)) ≤ C_amb0 := by
        rw [hCamb0]; linarith only [show 0 ≤ 2 * ρ * C_amb_low by positivity]
      exact hU_amb.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg ha.le _))
          (Real.rpow_nonneg hz_pos.le _)) (norm_nonneg h))
    have hU_sup' : R10.stripSup ha P M₁ (R z (R10.burnSource ν Pr_sc h)) ≤
        C_sup0 * a ^ cs.D_N * ‖h‖ := by
      have h1 : 2 * C_sc + C_sc * Cp_c ≤ C_sup0 := by rw [hCsup0]; linarith only [hCmix_low0]
      exact hU_sup.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg ha.le _)) (norm_nonneg h))
    have hU_E' : a ^ (-(1 / 4 : ℝ)) *
        ‖(Pr_sc.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
          (R z (R10.burnSource ν Pr_sc h)).1‖ ≤ C_E0 * a ^ cs.D_N * ‖h‖ := by
      have h1 : 16 + C_sc * Cp_c ≤ C_E0 := by rw [hCE0]; linarith only [hCmix_low0]
      exact hU_E.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg ha.le _)) (norm_nonneg h))
    have hU_pin' : ‖R10.pinX ha ω P (asmW' K K' β ν y) (R z (R10.burnSource ν Pr_sc h))‖ ≤
        C_pin0 * a ^ cs.D_N / P * ‖h‖ := by
      have h1 : C_pin_c * (2 * C_sc + C_sc * Cp_c) ≤ C_pin0 := by
        rw [hCpin0]; linarith only [hCpin_low0]
      exact hU_pin.trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg ha.le _)) hP0.le) (norm_nonneg h))
    -- 4. Filtered outputs `(W, k, v)` on the wider sector
    have hre4 : -(1 / 4 * ‖z‖) ≤ z.re := by linarith only [hre, hz_pos]
    have hden : (P + ‖z‖) / 2 ≤ ‖z + (P : ℂ)‖ := sector_shifted_norm_lower hP0 hre4
    have hPz_pos : 0 < P + ‖z‖ := by linarith only [hP0, hz_pos]
    have hden_pos : 0 < ‖z + (P : ℂ)‖ := by linarith only [hden, hPz_pos]
    have hrat_P : ‖(P : ℂ) / (z + (P : ℂ))‖ ≤ 2 * P / (P + ‖z‖) := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hP0,
        div_le_div_iff₀ hden_pos hPz_pos]
      nlinarith only [hden, hP0]
    have hk_bd : ‖R10.filterK ha ω P (asmW' K K' β ν y) z
        (R z (Qc (R10.burnSource ν Pr_sc h)))‖ ≤
        2 * C_pin0 * a ^ cs.D_N / (P + ‖z‖) * ‖h‖ := by
      unfold R10.filterK
      rw [norm_mul]
      calc ‖(P : ℂ) / (z + (P : ℂ))‖ *
            ‖R10.pinX ha ω P (asmW' K K' β ν y) (R z (Qc (R10.burnSource ν Pr_sc h)))‖
          ≤ (2 * P / (P + ‖z‖)) * (C_pin0 * a ^ cs.D_N / P * ‖h‖) :=
            mul_le_mul hrat_P hUQ_pin (norm_nonneg _) (by positivity)
        _ = 2 * C_pin0 * a ^ cs.D_N / (P + ‖z‖) * ‖h‖ := by field_simp [hP0.ne', hPz_pos.ne']
    have hv_bd : ‖R10.filterV ha ω P (asmW' K K' β ν y) z
        (R z (Qc (R10.burnSource ν Pr_sc h)))‖ ≤
        2 * C_pin0 * a ^ cs.D_N * ‖z‖ / (P + ‖z‖) * ‖h‖ := by
      unfold R10.filterV
      rw [norm_mul]
      calc ‖z‖ * ‖R10.filterK ha ω P (asmW' K K' β ν y) z
              (R z (Qc (R10.burnSource ν Pr_sc h)))‖
          ≤ ‖z‖ * (2 * C_pin0 * a ^ cs.D_N / (P + ‖z‖) * ‖h‖) :=
            mul_le_mul_of_nonneg_left hk_bd (norm_nonneg z)
        _ = 2 * C_pin0 * a ^ cs.D_N * ‖z‖ / (P + ‖z‖) * ‖h‖ := by ring
    have hP_div : P / (P + ‖z‖) ≤ 1 := (div_le_one hPz_pos).mpr (by linarith only [hz_pos])
    have hz_div : ‖z‖ / (P + ‖z‖) ≤ 1 := (div_le_one hPz_pos).mpr (by linarith only [hP0])
    have h1_div : 1 / (P + ‖z‖) ≤ 1 := (div_le_one hPz_pos).mpr (by linarith only [hP1, hz_pos])
    have hkP_bd : ‖R10.filterK ha ω P (asmW' K K' β ν y) z
        (R z (Qc (R10.burnSource ν Pr_sc h)))‖ * (C_Fa * P) ≤
        2 * C_pin0 * C_Fa * a ^ cs.D_N * ‖h‖ := by
      calc _ ≤ (2 * C_pin0 * a ^ cs.D_N / (P + ‖z‖) * ‖h‖) * (C_Fa * P) :=
            mul_le_mul_of_nonneg_right hk_bd (by positivity)
        _ = 2 * C_pin0 * C_Fa * a ^ cs.D_N * (P / (P + ‖z‖)) * ‖h‖ := by ring
        _ ≤ 2 * C_pin0 * C_Fa * a ^ cs.D_N * 1 * ‖h‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hP_div (by positivity)) (norm_nonneg h)
        _ = 2 * C_pin0 * C_Fa * a ^ cs.D_N * ‖h‖ := by ring
    have hFa_sup : R10.stripSup ha P M₁ Fa ≤ C_Fa * P := by
      have h0 : 0 ≤ a ^ (-(1 / 4 : ℝ)) *
          ‖(Pr_sc.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Fa.1‖ := by positivity
      unfold R10.y0Norm at hFa_y0_M1; linarith only [hFa_y0_M1, h0]
    have hFa_E : a ^ (-(1 / 4 : ℝ)) *
        ‖(Pr_sc.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Fa.1‖ ≤ C_Fa * P := by
      have h0 := R10.stripSup_nonneg ha P M₁ Fa
      unfold R10.y0Norm at hFa_y0_M1; linarith only [hFa_y0_M1, h0]
    have hW_sup : R10.stripSup ha P M₁ (R10.filterW ha ω P (asmW' K K' β ν y) Fa z
        (R z (Qc (R10.burnSource ν Pr_sc h)))) ≤
        (C_sup0 + 2 * C_pin0 * C_Fa) * a ^ cs.D_N * ‖h‖ := by
      unfold R10.filterW
      have h1 := R10.stripSup_sub_le (M := M₁) hP0 hUQ_dom
        (hFa_dom.smul (R10.filterK ha ω P (asmW' K K' β ν y) z (R z (Qc (R10.burnSource ν Pr_sc h)))))
      have h2 := R10.stripSup_smul_le (M := M₁) hP0
        (R10.filterK ha ω P (asmW' K K' β ν y) z (R z (Qc (R10.burnSource ν Pr_sc h)))) hFa_dom
      have h3 : ‖R10.filterK ha ω P (asmW' K K' β ν y) z
          (R z (Qc (R10.burnSource ν Pr_sc h)))‖ * R10.stripSup ha P M₁ Fa ≤
          2 * C_pin0 * C_Fa * a ^ cs.D_N * ‖h‖ :=
        (mul_le_mul_of_nonneg_left hFa_sup (norm_nonneg _)).trans hkP_bd
      linarith only [h1, h2, hUQ_sup, h3]
    have hW_E : a ^ (-(1 / 4 : ℝ)) *
        ‖(Pr_sc.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
          (R10.filterW ha ω P (asmW' K K' β ν y) Fa z
            (R z (Qc (R10.burnSource ν Pr_sc h)))).1‖ ≤
        (C_E0 + 2 * C_pin0 * C_Fa) * a ^ cs.D_N * ‖h‖ := by
      unfold R10.filterW
      rw [Prod.fst_sub, Prod.smul_fst, map_sub, map_smul]
      have htri := norm_sub_le
        ((Pr_sc.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
          (R z (Qc (R10.burnSource ν Pr_sc h))).1)
        (R10.filterK ha ω P (asmW' K K' β ν y) z (R z (Qc (R10.burnSource ν Pr_sc h))) •
          (Pr_sc.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Fa.1)
      rw [norm_smul] at htri
      have ha4_nn : 0 ≤ a ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg ha.le _
      have h1 : a ^ (-(1 / 4 : ℝ)) *
          ‖(Pr_sc.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
              (R z (Qc (R10.burnSource ν Pr_sc h))).1 -
            R10.filterK ha ω P (asmW' K K' β ν y) z (R z (Qc (R10.burnSource ν Pr_sc h))) •
              (Pr_sc.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Fa.1‖ ≤
          a ^ (-(1 / 4 : ℝ)) *
            ‖(Pr_sc.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
              (R z (Qc (R10.burnSource ν Pr_sc h))).1‖ +
          ‖R10.filterK ha ω P (asmW' K K' β ν y) z (R z (Qc (R10.burnSource ν Pr_sc h)))‖ *
            (a ^ (-(1 / 4 : ℝ)) *
              ‖(Pr_sc.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Fa.1‖) := by
        have := mul_le_mul_of_nonneg_left htri ha4_nn; linarith only [this]
      have h2 : ‖R10.filterK ha ω P (asmW' K K' β ν y) z (R z (Qc (R10.burnSource ν Pr_sc h)))‖ *
          (a ^ (-(1 / 4 : ℝ)) *
            ‖(Pr_sc.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) Fa.1‖) ≤
          2 * C_pin0 * C_Fa * a ^ cs.D_N * ‖h‖ :=
        (mul_le_mul_of_nonneg_left hFa_E (norm_nonneg _)).trans hkP_bd
      linarith only [h1, hUQ_E, h2]
    have hflt_bd : R10.y0C2Norm ha Pr_sc P M₁
        (R10.filterW ha ω P (asmW' K K' β ν y) Fa z (R z (Qc (R10.burnSource ν Pr_sc h))),
         R10.filterK ha ω P (asmW' K K' β ν y) z (R z (Qc (R10.burnSource ν Pr_sc h))),
         R10.filterV ha ω P (asmW' K K' β ν y) z (R z (Qc (R10.burnSource ν Pr_sc h)))) ≤
        C_filt0 * a ^ cs.D_N * ‖h‖ := by
      have hk1 : 2 * C_pin0 * a ^ cs.D_N / (P + ‖z‖) * ‖h‖ ≤ 2 * C_pin0 * a ^ cs.D_N * ‖h‖ := by
        calc _ = 2 * C_pin0 * a ^ cs.D_N * (1 / (P + ‖z‖)) * ‖h‖ := by ring
          _ ≤ 2 * C_pin0 * a ^ cs.D_N * 1 * ‖h‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h1_div (by positivity)) (norm_nonneg h)
          _ = 2 * C_pin0 * a ^ cs.D_N * ‖h‖ := by ring
      have hv1 : 2 * C_pin0 * a ^ cs.D_N * ‖z‖ / (P + ‖z‖) * ‖h‖ ≤
          2 * C_pin0 * a ^ cs.D_N * ‖h‖ := by
        calc _ = 2 * C_pin0 * a ^ cs.D_N * (‖z‖ / (P + ‖z‖)) * ‖h‖ := by ring
          _ ≤ 2 * C_pin0 * a ^ cs.D_N * 1 * ‖h‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hz_div (by positivity)) (norm_nonneg h)
          _ = 2 * C_pin0 * a ^ cs.D_N * ‖h‖ := by ring
      have hW_y0 : R10.y0Norm ha Pr_sc P M₁ (R10.filterW ha ω P (asmW' K K' β ν y) Fa z
            (R z (Qc (R10.burnSource ν Pr_sc h)))) ≤
          (C_sup0 + C_E0 + 2 * C_pin0 * C_Fa) * a ^ cs.D_N * ‖h‖ := by
        have hsub : R10.y0Norm ha Pr_sc P M₁ (R10.filterW ha ω P (asmW' K K' β ν y) Fa z
              (R z (Qc (R10.burnSource ν Pr_sc h)))) ≤
            R10.y0Norm ha Pr_sc P M₁ (R z (Qc (R10.burnSource ν Pr_sc h))) +
            R10.y0Norm ha Pr_sc P M₁
              (R10.filterK ha ω P (asmW' K K' β ν y) z (R z (Qc (R10.burnSource ν Pr_sc h))) • Fa) :=
          R10.y0Norm_sub_le (Pr := Pr_sc) (P := P) (M := M₁) hP0 hUQ_dom (hFa_dom.smul _)
        have hsm : R10.y0Norm ha Pr_sc P M₁
              (R10.filterK ha ω P (asmW' K K' β ν y) z (R z (Qc (R10.burnSource ν Pr_sc h))) • Fa) ≤
            ‖R10.filterK ha ω P (asmW' K K' β ν y) z (R z (Qc (R10.burnSource ν Pr_sc h)))‖ *
              R10.y0Norm ha Pr_sc P M₁ Fa :=
          R10.y0Norm_smul_le (ha := ha) (Pr := Pr_sc) (P := P) (M := M₁) hP0 _ hFa_dom
        have hUQ_y0 : R10.y0Norm ha Pr_sc P M₁ (R z (Qc (R10.burnSource ν Pr_sc h))) ≤
            (C_sup0 + C_E0) * a ^ cs.D_N * ‖h‖ := by
          unfold R10.y0Norm
          have : C_sup0 * a ^ cs.D_N * ‖h‖ + C_E0 * a ^ cs.D_N * ‖h‖ =
              (C_sup0 + C_E0) * a ^ cs.D_N * ‖h‖ := by ring
          linarith only [hUQ_sup, hUQ_E, this]
        have h3 : ‖R10.filterK ha ω P (asmW' K K' β ν y) z
            (R z (Qc (R10.burnSource ν Pr_sc h)))‖ * R10.y0Norm ha Pr_sc P M₁ Fa ≤
            2 * C_pin0 * C_Fa * a ^ cs.D_N * ‖h‖ :=
          (mul_le_mul_of_nonneg_left hFa_y0_M1 (norm_nonneg _)).trans hkP_bd
        have hcomb1 : (C_sup0 + C_E0) * a ^ cs.D_N * ‖h‖ + 2 * C_pin0 * C_Fa * a ^ cs.D_N * ‖h‖ =
            (C_sup0 + C_E0 + 2 * C_pin0 * C_Fa) * a ^ cs.D_N * ‖h‖ := by ring
        linarith only [hsub, hsm, hUQ_y0, h3, hcomb1]
      unfold R10.y0C2Norm
      dsimp only
      have hcomb : (C_sup0 + C_E0 + 2 * C_pin0 * C_Fa) * a ^ cs.D_N * ‖h‖ +
          2 * C_pin0 * a ^ cs.D_N * ‖h‖ + 2 * C_pin0 * a ^ cs.D_N * ‖h‖ =
          C_filt0 * a ^ cs.D_N * ‖h‖ := by rw [hCfilt0]; ring
      linarith only [hW_y0, hk_bd, hk1, hv_bd, hv1, hcomb]
    exact ⟨⟨hU_amb', hU_dom, hU_sup', hU_E', hU_pin'⟩,
      ⟨hUQ_amb, hUQ_dom, hUQ_sup, hUQ_E, hUQ_pin⟩,
      ⟨hk_bd, hv_bd, hW_sup, hW_E, hflt_bd⟩⟩
  -- Assemble the complete theorem witness!
  refine ⟨ha, Pr_sc, R, Ps, hPs0, projS_low, projA_low,
    hPE_sc, hPμ_sc, hPF_sc, HR, hRd, hRo, ⟨ξm, hξm, hmax, hPs_def⟩,
    hPs_half, hP_le_2Ps, hS_sub, hP_split, hrankS_low, hrankA_low,
    hpin_nz, hFa_dom, hFa_y0_M, ?_, ?_⟩
  · -- Part 1: Wider sector region
    intro z hre hzlo hzhi
    obtain ⟨hzL, hQc_eq, hpt⟩ := hwider_core z hre hzlo hzhi
    refine ⟨hzL, hQc_eq, fun h => ?_⟩
    obtain ⟨⟨hU1, hU2, hU3, hU4, hU5⟩, ⟨hQ1, hQ2, hQ3, hQ4, hQ5⟩, ⟨hk1, hv1, _, _, hflt1⟩⟩ := hpt h
    have hz_pos : 0 < ‖z‖ := by nlinarith only [hA₀_ge2, hzlo, ha1]
    have hPz_pos : 0 < P + ‖z‖ := by linarith only [hP0, hz_pos]
    have hCN0_le_CN : cs.C_N0 ≤ cs.C_N := by linarith only [hCN_eq, hCN0_pos]
    have h2pin_le : 2 * C_pin0 ≤ cs.C_N := by linarith only [hCpin0_le, hCN_eq, hCN0_pos]
    have hW_dom : R10.pairFormDomain ha (R10.filterW ha ω P (asmW' K K' β ν y) Fa z
        (R z (Qc (R10.burnSource ν Pr_sc h)))) := hQ2.sub (hFa_dom.smul _)
    refine ⟨⟨?_, hU2, ?_, ?_⟩, ⟨?_, hQ2, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
    · exact hU1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hCamb0_le.trans hCN0_le_CN) (Real.rpow_nonneg ha.le _))
          (Real.rpow_nonneg hz_pos.le _)) (norm_nonneg h))
    · refine (hM_mono hU2).trans ?_
      unfold R10.y0Norm
      have hsum : C_sup0 * a ^ cs.D_N * ‖h‖ + C_E0 * a ^ cs.D_N * ‖h‖ =
          (C_sup0 + C_E0) * a ^ cs.D_N * ‖h‖ := by ring
      have hle : (C_sup0 + C_E0) * a ^ cs.D_N * ‖h‖ ≤ cs.C_N * a ^ cs.D_N * ‖h‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hCy0_le.trans hCN0_le_CN) (Real.rpow_nonneg ha.le _))
          (norm_nonneg h)
      linarith only [hU3, hU4, hsum, hle]
    · exact hU5.trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hCpin0_le.trans hCN0_le_CN) (Real.rpow_nonneg ha.le _))
          hP0.le) (norm_nonneg h))
    · exact hQ1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hCamb0_le.trans hCN0_le_CN) (Real.rpow_nonneg ha.le _))
          (Real.rpow_nonneg hz_pos.le _)) (norm_nonneg h))
    · refine (hM_mono hQ2).trans ?_
      unfold R10.y0Norm
      have hsum : C_sup0 * a ^ cs.D_N * ‖h‖ + C_E0 * a ^ cs.D_N * ‖h‖ =
          (C_sup0 + C_E0) * a ^ cs.D_N * ‖h‖ := by ring
      have hle : (C_sup0 + C_E0) * a ^ cs.D_N * ‖h‖ ≤ cs.C_N * a ^ cs.D_N * ‖h‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hCy0_le.trans hCN0_le_CN) (Real.rpow_nonneg ha.le _))
          (norm_nonneg h)
      linarith only [hQ3, hQ4, hsum, hle]
    · exact hQ5.trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hCpin0_le.trans hCN0_le_CN) (Real.rpow_nonneg ha.le _))
          hP0.le) (norm_nonneg h))
    · exact hk1.trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right h2pin_le (Real.rpow_nonneg ha.le _))
          hPz_pos.le) (norm_nonneg h))
    · exact hv1.trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h2pin_le (Real.rpow_nonneg ha.le _)) (norm_nonneg z))
          hPz_pos.le) (norm_nonneg h))
    · have hflt_mono : R10.y0C2Norm ha Pr_sc P M
          (R10.filterW ha ω P (asmW' K K' β ν y) Fa z (R z (Qc (R10.burnSource ν Pr_sc h))),
           R10.filterK ha ω P (asmW' K K' β ν y) z (R z (Qc (R10.burnSource ν Pr_sc h))),
           R10.filterV ha ω P (asmW' K K' β ν y) z (R z (Qc (R10.burnSource ν Pr_sc h)))) ≤
          R10.y0C2Norm ha Pr_sc P M₁
          (R10.filterW ha ω P (asmW' K K' β ν y) Fa z (R z (Qc (R10.burnSource ν Pr_sc h))),
           R10.filterK ha ω P (asmW' K K' β ν y) z (R z (Qc (R10.burnSource ν Pr_sc h))),
           R10.filterV ha ω P (asmW' K K' β ν y) z (R z (Qc (R10.burnSource ν Pr_sc h)))) := by
        unfold R10.y0C2Norm; dsimp only; linarith only [hM_mono hW_dom]
      exact hflt_mono.trans (hflt1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hCfilt0_le.trans hCN0_le_CN) (Real.rpow_nonneg ha.le _))
        (norm_nonneg h)))
  · -- Part 2: Smaller sector and radius range: all `j : ℕ` spectral derivatives
    intro z hre hzlo hzhi j h
    let Uopen : Set ℂ := sectorOpen (cs.A₀ * a ^ 2) (Ps ^ 2 / a ^ 12)
    have hUopen : IsOpen Uopen := isOpen_sectorOpen _ _
    have hUn : Uopen ⊆ nonEig 𝓛 := fun w hw =>
      (hwider_core w hw.1.le hw.2.1.le hw.2.2.le).1
    have hPne : ∀ w ∈ Uopen, w + (P : ℂ) ≠ 0 := fun w hw => by
      have hw_pos : 0 < ‖w‖ := by nlinarith only [hA₀_ge2, hw.2.1, ha1]
      have hre4 : -(1 / 4 * ‖w‖) ≤ w.re := by linarith only [hw.1, hw_pos]
      have hden := sector_shifted_norm_lower hP0 hre4
      exact norm_pos_iff.mp (by linarith only [hden, hP0, hw_pos])
    have hlo_pos : 0 < cs.A₀ * a ^ 2 := by positivity
    have hz_pos : 0 < ‖z‖ := by linarith only [hzlo, hlo_pos]
    have hzhi' : ‖z‖ ≤ (Ps ^ 2 / a ^ 12) / 2 := by
      have : Ps ^ 2 / (2 * a ^ 12) = (Ps ^ 2 / a ^ 12) / 2 := by ring
      linarith only [hzhi, this]
    obtain ⟨hball, hmod⟩ := closedBall_subset_sectorOpen hlo_pos hre (by linarith only [hzlo]) hzhi'
    let rd : ℝ := ‖z‖ / 1000
    have hrd : 0 < rd := by dsimp only [rd]; positivity
    have hrd_pow : ∀ B : ℝ, (j.factorial : ℝ) * B / rd ^ j =
        (j.factorial : ℝ) * cs.C_d ^ j * B / ‖z‖ ^ j := fun B => by
      rw [hcsd]; dsimp only [rd]; rw [div_pow]; field_simp [hz_pos.ne']
    have hw_rpow : ∀ w ∈ sphere z rd, ‖w‖ ^ (-(1 / 2 : ℝ)) ≤ 2 * ‖z‖ ^ (-(1 / 2 : ℝ)) := fun w hw => by
      have hw2 : ‖z‖ / 2 ≤ ‖w‖ := hmod w (sphere_subset_closedBall hw)
      have hw0 : 0 < ‖w‖ := by linarith only [hw2, hz_pos]
      have h1 : ‖w‖ ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt ‖w‖ := by
        rw [Real.sqrt_eq_rpow, Real.rpow_neg hw0.le, one_div, one_div]
      have h2 : ‖z‖ ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt ‖z‖ := by
        rw [Real.sqrt_eq_rpow, Real.rpow_neg hz_pos.le, one_div, one_div]
      rw [h1, h2]
      have hs : Real.sqrt ‖z‖ ≤ 2 * Real.sqrt ‖w‖ := by
        have hsq : (Real.sqrt ‖z‖) ^ 2 ≤ (2 * Real.sqrt ‖w‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hz_pos.le, Real.sq_sqrt hw0.le]
          have h22 : (2 : ℝ) ^ 2 = 4 := by norm_num
          rw [h22]
          linarith only [hw2, hw0]
        exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) hsq
      rw [mul_one_div, div_le_div_iff₀ (Real.sqrt_pos.mpr hw0) (Real.sqrt_pos.mpr hz_pos), one_mul]
      exact hs
    -- Sphere bounds for `f(w) = R w (C_r h)` and `fQ(w) = R w (Qc (C_r h))`
    have hRdU : DifferentiableOn ℂ R Uopen := hRd.mono hUn
    have hball_w : ∀ w ∈ sphere z rd, -(1 / 192 * ‖w‖) ≤ w.re ∧
        cs.A₀ * a ^ 2 ≤ ‖w‖ ∧ ‖w‖ ≤ Ps ^ 2 / a ^ 12 := fun w hw => by
      have hmem := hball (sphere_subset_closedBall hw)
      exact ⟨hmem.1.le, hmem.2.1.le, hmem.2.2.le⟩
    -- 2a. Derivatives of `f(w) = R w (C_r h)`
    obtain ⟨hf_amb, hf_dom, _, _, hf_y0, hf_pin, hf_pin_eq⟩ :=
      resolvent_cauchy_deriv_bounds Pr_sc ha hν1 hν2.le hν0 hP0 hω hωs hrd HR hUopen hUn hRdU hball
        (B_amb := 2 * C_amb0 * a ^ cs.D_N * ‖z‖ ^ (-(1 / 2 : ℝ)) * ‖h‖)
        (B_sup := C_sup0 * a ^ cs.D_N * ‖h‖)
        (B_E := C_E0 * a ^ cs.D_N * ‖h‖)
        (B_pin := C_pin0 * a ^ cs.D_N / P * ‖h‖)
        (by positivity) (by positivity) (by positivity) (by positivity)
        (fun w hw => by
          obtain ⟨h1, h2, h3⟩ := hball_w w hw
          have hb := ((hwider_core w h1 h2 h3).2.2 h).1.1
          calc ‖R w (R10.burnSource ν Pr_sc h)‖
              ≤ C_amb0 * a ^ cs.D_N * ‖w‖ ^ (-(1 / 2 : ℝ)) * ‖h‖ := hb
            _ ≤ C_amb0 * a ^ cs.D_N * (2 * ‖z‖ ^ (-(1 / 2 : ℝ))) * ‖h‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (hw_rpow w hw) (by positivity)) (norm_nonneg h)
            _ = 2 * C_amb0 * a ^ cs.D_N * ‖z‖ ^ (-(1 / 2 : ℝ)) * ‖h‖ := by ring)
        (fun w hw => by
          obtain ⟨h1, h2, h3⟩ := hball_w w hw; exact ((hwider_core w h1 h2 h3).2.2 h).1.2.2.1)
        (fun w hw => by
          obtain ⟨h1, h2, h3⟩ := hball_w w hw; exact ((hwider_core w h1 h2 h3).2.2 h).1.2.2.2.1)
        (fun w hw => by
          obtain ⟨h1, h2, h3⟩ := hball_w w hw; exact ((hwider_core w h1 h2 h3).2.2 h).1.2.2.2.2)
        j
    -- 2b. Derivatives of `fQ(w) = R w (Qc (C_r h))`
    obtain ⟨hfQ_amb, hfQ_dom, _, _, hfQ_y0, hfQ_pin, hfQ_pin_eq⟩ :=
      resolvent_cauchy_deriv_bounds Pr_sc ha hν1 hν2.le hν0 hP0 hω hωs hrd HR hUopen hUn hRdU hball
        (B_amb := 2 * C_amb0 * a ^ cs.D_N * ‖z‖ ^ (-(1 / 2 : ℝ)) * ‖h‖)
        (B_sup := C_sup0 * a ^ cs.D_N * ‖h‖)
        (B_E := C_E0 * a ^ cs.D_N * ‖h‖)
        (B_pin := C_pin0 * a ^ cs.D_N / P * ‖h‖)
        (by positivity) (by positivity) (by positivity) (by positivity)
        (fun w hw => by
          obtain ⟨h1, h2, h3⟩ := hball_w w hw
          have hb := ((hwider_core w h1 h2 h3).2.2 h).2.1.1
          calc ‖R w (Qc (R10.burnSource ν Pr_sc h))‖
              ≤ C_amb0 * a ^ cs.D_N * ‖w‖ ^ (-(1 / 2 : ℝ)) * ‖h‖ := hb
            _ ≤ C_amb0 * a ^ cs.D_N * (2 * ‖z‖ ^ (-(1 / 2 : ℝ))) * ‖h‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (hw_rpow w hw) (by positivity)) (norm_nonneg h)
            _ = 2 * C_amb0 * a ^ cs.D_N * ‖z‖ ^ (-(1 / 2 : ℝ)) * ‖h‖ := by ring)
        (fun w hw => by
          obtain ⟨h1, h2, h3⟩ := hball_w w hw; exact ((hwider_core w h1 h2 h3).2.2 h).2.1.2.2.1)
        (fun w hw => by
          obtain ⟨h1, h2, h3⟩ := hball_w w hw; exact ((hwider_core w h1 h2 h3).2.2 h).2.1.2.2.2.1)
        (fun w hw => by
          obtain ⟨h1, h2, h3⟩ := hball_w w hw; exact ((hwider_core w h1 h2 h3).2.2 h).2.1.2.2.2.2)
        j
    -- 2c. Derivatives of filtered outputs `(Wf, kf, vf)` (cancellation retained!)
    obtain ⟨hW_dom, _, _, _, _, _, hW_sum⟩ :=
      filtered_cauchy_deriv_bounds Pr_sc ha hν1 hν2.le hν0 hP0 hω hωs hrd HR hUopen hUn hRdU hPne
        hFa_dom hball
        (B_Wsup := (C_sup0 + 2 * C_pin0 * C_Fa) * a ^ cs.D_N * ‖h‖)
        (B_WE := (C_E0 + 2 * C_pin0 * C_Fa) * a ^ cs.D_N * ‖h‖)
        (B_k := 2 * C_pin0 * a ^ cs.D_N * ‖h‖)
        (B_v := 2 * C_pin0 * a ^ cs.D_N * ‖h‖)
        (by positivity) (by positivity) (by positivity) (by positivity)
        (fun w hw => by
          obtain ⟨h1, h2, h3⟩ := hball_w w hw; exact ((hwider_core w h1 h2 h3).2.2 h).2.2.2.2.1)
        (fun w hw => by
          obtain ⟨h1, h2, h3⟩ := hball_w w hw; exact ((hwider_core w h1 h2 h3).2.2 h).2.2.2.2.2.1)
        (fun w hw => by
          obtain ⟨h1, h2, h3⟩ := hball_w w hw
          have hk0 := ((hwider_core w h1 h2 h3).2.2 h).2.2.1
          have hw0 : 0 < ‖w‖ := by nlinarith only [hA₀_ge2, h2, ha1]
          have hPw : 0 < P + ‖w‖ := by linarith only [hP0, hw0]
          have h1d : 1 / (P + ‖w‖) ≤ 1 := (div_le_one hPw).mpr (by linarith only [hP1, hw0])
          calc _ ≤ 2 * C_pin0 * a ^ cs.D_N / (P + ‖w‖) * ‖h‖ := hk0
            _ = 2 * C_pin0 * a ^ cs.D_N * (1 / (P + ‖w‖)) * ‖h‖ := by ring
            _ ≤ 2 * C_pin0 * a ^ cs.D_N * 1 * ‖h‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left h1d (by positivity)) (norm_nonneg h)
            _ = 2 * C_pin0 * a ^ cs.D_N * ‖h‖ := by ring)
        (fun w hw => by
          obtain ⟨h1, h2, h3⟩ := hball_w w hw
          have hv0 := ((hwider_core w h1 h2 h3).2.2 h).2.2.2.1
          have hw0 : 0 < ‖w‖ := by nlinarith only [hA₀_ge2, h2, ha1]
          have hPw : 0 < P + ‖w‖ := by linarith only [hP0, hw0]
          have hwd : ‖w‖ / (P + ‖w‖) ≤ 1 := (div_le_one hPw).mpr (by linarith only [hP0])
          calc _ ≤ 2 * C_pin0 * a ^ cs.D_N * ‖w‖ / (P + ‖w‖) * ‖h‖ := hv0
            _ = 2 * C_pin0 * a ^ cs.D_N * (‖w‖ / (P + ‖w‖)) * ‖h‖ := by ring
            _ ≤ 2 * C_pin0 * a ^ cs.D_N * 1 * ‖h‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hwd (by positivity)) (norm_nonneg h)
            _ = 2 * C_pin0 * a ^ cs.D_N * ‖h‖ := by ring)
        j
    -- Rewrite `rd ^ j` in terms of `cs.C_d ^ j / ‖z‖ ^ j` and bound constants by `cs.C_N`
    have h2amb : 2 * C_amb0 ≤ cs.C_N := by linarith only [hCamb0_le, hCN_eq, hCN0_pos]
    have hy0_le : C_sup0 + C_E0 ≤ cs.C_N := by linarith only [hCy0_le, hCN_eq, hCN0_pos]
    have hpin_le : C_pin0 ≤ cs.C_N := by linarith only [hCpin0_le, hCN_eq, hCN0_pos]
    have hfilt_sum_le : (C_sup0 + 2 * C_pin0 * C_Fa) + (C_E0 + 2 * C_pin0 * C_Fa) +
        2 * C_pin0 + 2 * C_pin0 ≤ cs.C_N := by
      have h1 : (C_sup0 + 2 * C_pin0 * C_Fa) + (C_E0 + 2 * C_pin0 * C_Fa) +
          2 * C_pin0 + 2 * C_pin0 ≤ 2 * C_filt0 := by
        rw [hCfilt0]
        have : 0 ≤ C_sup0 + C_E0 := by linarith only [hCsup0_nn, hCE0_nn]
        have : 0 ≤ C_pin0 := hCpin0_nn
        nlinarith only [this, hCsup0_nn, hCE0_nn, hCFa0]
      linarith only [h1, hCfilt0_le, hCN_eq, hCN0_pos]
    have hfac_nn : 0 ≤ (j.factorial : ℝ) * cs.C_d ^ j / ‖z‖ ^ j := by positivity
    refine ⟨⟨?_, hf_dom, ?_, ?_, hf_pin_eq⟩, ⟨?_, hfQ_dom, ?_, ?_, hfQ_pin_eq⟩, ⟨hW_dom, ?_⟩⟩
    · rw [hrd_pow] at hf_amb
      calc ‖iteratedDeriv j (fun w => R w (R10.burnSource ν Pr_sc h)) z‖
          ≤ (j.factorial : ℝ) * cs.C_d ^ j * (2 * C_amb0 * a ^ cs.D_N * ‖z‖ ^ (-(1 / 2 : ℝ)) * ‖h‖) / ‖z‖ ^ j := hf_amb
        _ = (j.factorial : ℝ) * cs.C_d ^ j / ‖z‖ ^ j * (2 * C_amb0 * a ^ cs.D_N * ‖z‖ ^ (-(1 / 2 : ℝ)) * ‖h‖) := by ring
        _ ≤ (j.factorial : ℝ) * cs.C_d ^ j / ‖z‖ ^ j * (cs.C_N * a ^ cs.D_N * ‖z‖ ^ (-(1 / 2 : ℝ)) * ‖h‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right h2amb (Real.rpow_nonneg ha.le _))
                  (Real.rpow_nonneg hz_pos.le _)) (norm_nonneg h)) hfac_nn
        _ = (j.factorial : ℝ) * cs.C_d ^ j * (cs.C_N * a ^ cs.D_N) * ‖z‖ ^ (-(1 / 2 : ℝ)) / ‖z‖ ^ j * ‖h‖ := by ring
    · rw [hrd_pow] at hf_y0
      refine (hM_mono hf_dom).trans (hf_y0.trans ?_)
      calc (j.factorial : ℝ) * cs.C_d ^ j * (C_sup0 * a ^ cs.D_N * ‖h‖ + C_E0 * a ^ cs.D_N * ‖h‖) / ‖z‖ ^ j
          = (j.factorial : ℝ) * cs.C_d ^ j / ‖z‖ ^ j * ((C_sup0 + C_E0) * a ^ cs.D_N * ‖h‖) := by ring
        _ ≤ (j.factorial : ℝ) * cs.C_d ^ j / ‖z‖ ^ j * (cs.C_N * a ^ cs.D_N * ‖h‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hy0_le (Real.rpow_nonneg ha.le _))
                (norm_nonneg h)) hfac_nn
        _ = (j.factorial : ℝ) * cs.C_d ^ j * (cs.C_N * a ^ cs.D_N) / ‖z‖ ^ j * ‖h‖ := by ring
    · rw [hrd_pow] at hf_pin
      calc ‖R10.pinX ha ω P (asmW' K K' β ν y)
            (iteratedDeriv j (fun w => R w (R10.burnSource ν Pr_sc h)) z)‖
          ≤ (j.factorial : ℝ) * cs.C_d ^ j * (C_pin0 * a ^ cs.D_N / P * ‖h‖) / ‖z‖ ^ j := hf_pin
        _ = (j.factorial : ℝ) * cs.C_d ^ j / ‖z‖ ^ j * (C_pin0 * a ^ cs.D_N / P * ‖h‖) := by ring
        _ ≤ (j.factorial : ℝ) * cs.C_d ^ j / ‖z‖ ^ j * (cs.C_N * a ^ cs.D_N / P * ‖h‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hpin_le (Real.rpow_nonneg ha.le _)) hP0.le)
                (norm_nonneg h)) hfac_nn
        _ = (j.factorial : ℝ) * cs.C_d ^ j * (cs.C_N * a ^ cs.D_N / P) / ‖z‖ ^ j * ‖h‖ := by ring
    · rw [hrd_pow] at hfQ_amb
      calc ‖iteratedDeriv j (fun w => R w (Qc (R10.burnSource ν Pr_sc h))) z‖
          ≤ (j.factorial : ℝ) * cs.C_d ^ j * (2 * C_amb0 * a ^ cs.D_N * ‖z‖ ^ (-(1 / 2 : ℝ)) * ‖h‖) / ‖z‖ ^ j := hfQ_amb
        _ = (j.factorial : ℝ) * cs.C_d ^ j / ‖z‖ ^ j * (2 * C_amb0 * a ^ cs.D_N * ‖z‖ ^ (-(1 / 2 : ℝ)) * ‖h‖) := by ring
        _ ≤ (j.factorial : ℝ) * cs.C_d ^ j / ‖z‖ ^ j * (cs.C_N * a ^ cs.D_N * ‖z‖ ^ (-(1 / 2 : ℝ)) * ‖h‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right h2amb (Real.rpow_nonneg ha.le _))
                  (Real.rpow_nonneg hz_pos.le _)) (norm_nonneg h)) hfac_nn
        _ = (j.factorial : ℝ) * cs.C_d ^ j * (cs.C_N * a ^ cs.D_N) * ‖z‖ ^ (-(1 / 2 : ℝ)) / ‖z‖ ^ j * ‖h‖ := by ring
    · rw [hrd_pow] at hfQ_y0
      refine (hM_mono hfQ_dom).trans (hfQ_y0.trans ?_)
      calc (j.factorial : ℝ) * cs.C_d ^ j * (C_sup0 * a ^ cs.D_N * ‖h‖ + C_E0 * a ^ cs.D_N * ‖h‖) / ‖z‖ ^ j
          = (j.factorial : ℝ) * cs.C_d ^ j / ‖z‖ ^ j * ((C_sup0 + C_E0) * a ^ cs.D_N * ‖h‖) := by ring
        _ ≤ (j.factorial : ℝ) * cs.C_d ^ j / ‖z‖ ^ j * (cs.C_N * a ^ cs.D_N * ‖h‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hy0_le (Real.rpow_nonneg ha.le _))
                (norm_nonneg h)) hfac_nn
        _ = (j.factorial : ℝ) * cs.C_d ^ j * (cs.C_N * a ^ cs.D_N) / ‖z‖ ^ j * ‖h‖ := by ring
    · rw [hrd_pow] at hfQ_pin
      calc ‖R10.pinX ha ω P (asmW' K K' β ν y)
            (iteratedDeriv j (fun w => R w (Qc (R10.burnSource ν Pr_sc h))) z)‖
          ≤ (j.factorial : ℝ) * cs.C_d ^ j * (C_pin0 * a ^ cs.D_N / P * ‖h‖) / ‖z‖ ^ j := hfQ_pin
        _ = (j.factorial : ℝ) * cs.C_d ^ j / ‖z‖ ^ j * (C_pin0 * a ^ cs.D_N / P * ‖h‖) := by ring
        _ ≤ (j.factorial : ℝ) * cs.C_d ^ j / ‖z‖ ^ j * (cs.C_N * a ^ cs.D_N / P * ‖h‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hpin_le (Real.rpow_nonneg ha.le _)) hP0.le)
                (norm_nonneg h)) hfac_nn
        _ = (j.factorial : ℝ) * cs.C_d ^ j * (cs.C_N * a ^ cs.D_N / P) / ‖z‖ ^ j * ‖h‖ := by ring
    · rw [hrd_pow] at hW_sum
      have hM_W : R10.y0Norm ha Pr_sc P M
          (iteratedDeriv j (fun w => R10.filterW ha ω P (asmW' K K' β ν y) Fa w
            (R w (Qc (R10.burnSource ν Pr_sc h)))) z) ≤
          R10.y0Norm ha Pr_sc P M₁
          (iteratedDeriv j (fun w => R10.filterW ha ω P (asmW' K K' β ν y) Fa w
            (R w (Qc (R10.burnSource ν Pr_sc h)))) z) := hM_mono hW_dom
      have hW_step : R10.y0Norm ha Pr_sc P M
          (iteratedDeriv j (fun w => R10.filterW ha ω P (asmW' K K' β ν y) Fa w
            (R w (Qc (R10.burnSource ν Pr_sc h)))) z) +
          ‖iteratedDeriv j (fun w => R10.filterK ha ω P (asmW' K K' β ν y) w
            (R w (Qc (R10.burnSource ν Pr_sc h)))) z‖ +
          ‖iteratedDeriv j (fun w => R10.filterV ha ω P (asmW' K K' β ν y) w
            (R w (Qc (R10.burnSource ν Pr_sc h)))) z‖ ≤
          (j.factorial : ℝ) * cs.C_d ^ j *
            ((C_sup0 + 2 * C_pin0 * C_Fa) * a ^ cs.D_N * ‖h‖ +
              (C_E0 + 2 * C_pin0 * C_Fa) * a ^ cs.D_N * ‖h‖ +
              2 * C_pin0 * a ^ cs.D_N * ‖h‖ + 2 * C_pin0 * a ^ cs.D_N * ‖h‖) / ‖z‖ ^ j := by
        linarith only [hM_W, hW_sum]
      refine hW_step.trans ?_
      calc (j.factorial : ℝ) * cs.C_d ^ j *
            ((C_sup0 + 2 * C_pin0 * C_Fa) * a ^ cs.D_N * ‖h‖ +
              (C_E0 + 2 * C_pin0 * C_Fa) * a ^ cs.D_N * ‖h‖ +
              2 * C_pin0 * a ^ cs.D_N * ‖h‖ + 2 * C_pin0 * a ^ cs.D_N * ‖h‖) / ‖z‖ ^ j
          = (j.factorial : ℝ) * cs.C_d ^ j / ‖z‖ ^ j *
              (((C_sup0 + 2 * C_pin0 * C_Fa) + (C_E0 + 2 * C_pin0 * C_Fa) +
                2 * C_pin0 + 2 * C_pin0) * a ^ cs.D_N * ‖h‖) := by ring
        _ ≤ (j.factorial : ℝ) * cs.C_d ^ j / ‖z‖ ^ j * (cs.C_N * a ^ cs.D_N * ‖h‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hfilt_sum_le (Real.rpow_nonneg ha.le _))
                (norm_nonneg h)) hfac_nn
        _ = (j.factorial : ℝ) * cs.C_d ^ j * (cs.C_N * a ^ cs.D_N) / ‖z‖ ^ j * ‖h‖ := by ring

end BurnInterTheoremFamily

end ThermoBlowup.BurnRows
