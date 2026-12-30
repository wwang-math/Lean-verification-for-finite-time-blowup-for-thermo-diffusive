/-
Copyright (c) 2026. All rights reserved.

# Round 11, Track X, Item 1: Lemma `interframev4:kernel` (complete pointwise + integrated form)

Formalizes the complete statement of Lemma `interframev4:kernel` (paper lines 12275–12306),
including the pointwise spatial derivative estimate `interframev4:derivative` (line 12325), the
pointwise global kernel bound `interframev4:globalkernel` (line 12287), both halves (pointwise and
`L¹` integral) of the compact bound `interframev4:compact` (line 12293), the Gaussian weighted `L²`
row bound `interframev4:weighted` (line 12299) for every real `s ≥ 0`, and its exponentially
separated form on `y > B > x`.

## Named kernel definitions and characterization
The project's `AgmonScalar.frameKernel` is defined using the `Lp`-class weak derivative `wDer`,
whose pointwise values are determined only almost everywhere in `y`. Here we introduce the
canonical pointwise derivative `thermalGDExact`, physical derivative `thermalPhysDExact`, and
frame kernel `frameKernelExact`:
* `thermalGDExact ha z x y = ∫_0^y (z + a²u²/4 - a/2) Ĝ_z(x, u) du - 1_{(x, ∞)}(y)`
* `thermal_row_weak_eq`: for every `W ∈ formDomain ha`,
  `conjRep W x = z ⟨row z x, W⟩ + ⟨wDer (row z x), wDer W⟩`.
* `thermalGD_ae_eq_exact` and `frameKernel_ae_eq_exact`: `thermalGD = thermalGDExact` and
  `AgmonScalar.frameKernel = frameKernelExact` a.e. on `(0, ∞)`.
* `hasDerivAt_thermalG_exact`, `hasDerivAt_y_mul_thermalPhys_exact`, `frameKernelExact_eq_deriv`:
  for every `y > 0`, `y ≠ x`, `thermalGDExact` is the genuine classical derivative `∂_y Ĝ_z(x, y)`
  and `frameKernelExact ha ν μ z x y = ((1 - ν)z - μ) Γ_z^{phys} - (1 - ν)a ∂_y(y Γ_z^{phys})`.
* `frameKernelExact_unique_of_frame_identity`: any locally integrable kernel satisfying the frame
  identity for all `Y ∈ ouDomain ha` agrees with `frameKernelExact` a.e. on `(0, ∞)`.
* `interframev4_kernel_full`: headline theorem combining every display of Lemma `interframev4:kernel`
  (pointwise everywhere for `frameKernelExact`, and a.e. pointwise + exact integrals for
  `AgmonScalar.frameKernel`), with explicit positive constants and zero existential binders.
-/
import ThermoBlowup.AgmonFrameK5
import ThermoBlowup.AgmonScalar8

open Complex Metric Set MeasureTheory Filter Topology
open scoped Real ComplexConjugate Nat

namespace ThermoBlowup.Left

open AgmonScalar

section InterFrameKernelExact

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-! ### Section 1: Weak equation for the thermal kernel row `k_x` -/

/-- Left inverse property for the thermal resolvent on `ouDomain ha`:
`Γ_z (z u - 𝒜₁ u) = u`. -/
lemma thermal_inv_left (ha : 0 < a) {z : ℂ} (h : (thermalData ha).Good z) (u : ouDomain ha) :
    (thermalData ha).inv z (z • (u : 𝓗) - ouGen ha u) = (u : 𝓗) := by
  let v : ouDomain ha := ⟨(thermalData ha).inv z (z • (u : 𝓗) - ouGen ha u), ScalarData.inv_mem h _⟩
  have hv : z • (v : 𝓗) - ouGen ha v = z • (u : 𝓗) - ouGen ha u := by
    rw [← thermal_op ha v]; exact ScalarData.inv_eq h _
  have hsub : z • ((v - u : ouDomain ha) : 𝓗) -
      commonOp (thermalData ha).ha (thermalData ha).hν1 (thermalData ha).hν2
        (thermalData ha).V (thermalData ha).hV (thermalData ha).hK0 (thermalData ha).hK (v - u) = 0 := by
    rw [commonOp_sub, thermal_op ha v, thermal_op ha u, Submodule.coe_sub, smul_sub]
    calc (z • (v : 𝓗) - z • (u : 𝓗)) - (ouGen ha v - ouGen ha u)
        = (z • (v : 𝓗) - ouGen ha v) - (z • (u : 𝓗) - ouGen ha u) := by abel
      _ = 0 := by rw [hv, sub_self]
  have h0 := ScalarData.inj h (v - u) hsub
  rw [Submodule.coe_sub, sub_eq_zero] at h0
  exact h0

/-- Weak form of `𝒜₁` between any `r ∈ formDomain ha` and any `u ∈ ouDomain ha`:
`⟨r, 𝒜₁ u⟩ = -⟨wDer r, dLp u⟩`. -/
lemma inner_formDomain_ouGen (ha : 0 < a) {r : 𝓗} (hr : r ∈ formDomain ha) (u : ouDomain ha) :
    inner ℂ r (ouGen ha u) = -inner ℂ (wDer ha r) (dLp ha u) := by
  have hM : ∀ M : ℕ, inner ℂ (hTrunc ha r M) (ouGen ha u) =
      -inner ℂ (dPart ha r M) (dLp ha u) := by
    intro M
    let rM : ouDomain ha := ⟨hTrunc ha r M, hTrunc_mem ha r M⟩
    have hn := nice_ouRep ha rM
    have hweak := inner_ouGen_weak ha u hn
    have hL : hn.memL.toLp (ouRep ha (rM : 𝓗)) = hTrunc ha r M := toLp_ouRep (ha := ha) rM
    have hD : hn.memD.toLp (ouRepD ha rM) = dPart ha r M := by
      rw [show hn.memD.toLp (ouRepD ha rM) = dLp ha rM from rfl,
        dLp_hTrunc (ha := ha) r M]
      rfl
    rw [hL, hD] at hweak
    exact hweak
  have h1 : Tendsto (fun M => inner ℂ (hTrunc ha r M) (ouGen ha u)) atTop
      (𝓝 (inner ℂ r (ouGen ha u))) :=
    (tendsto_hTrunc ha r).inner tendsto_const_nhds
  have h2 : Tendsto (fun M => -inner ℂ (dPart ha r M) (dLp ha u)) atTop
      (𝓝 (-inner ℂ (wDer ha r) (dLp ha u))) :=
    ((tendsto_wDer ha hr).inner tendsto_const_nhds).neg
  simp_rw [hM] at h1
  exact tendsto_nhds_unique h1 h2

/-- **Weak PDE for the thermal row** `r = (thermalData ha).row z x`: for every `W ∈ formDomain ha`,
`conjRep W x = z ⟨r, W⟩ + ⟨wDer r, wDer W⟩`. -/
theorem thermal_row_weak_eq (ha : 0 < a) {z : ℂ} (h : (thermalData ha).Good z) {x : ℝ}
    (hx : 0 ≤ x) {W : 𝓗} (hW : W ∈ formDomain ha) :
    conjRep ha W x = z * inner ℂ ((thermalData ha).row z x) W +
      inner ℂ (wDer ha ((thermalData ha).row z x)) (wDer ha W) := by
  have hr := thermal_row_form ha h hx
  have hN : ∀ N : ℕ, conjRep ha (hTrunc ha W N) x =
      z * inner ℂ ((thermalData ha).row z x) (hTrunc ha W N) +
        inner ℂ (wDer ha ((thermalData ha).row z x)) (dPart ha W N) := by
    intro N
    let WN : ouDomain ha := ⟨hTrunc ha W N, hTrunc_mem ha W N⟩
    have h1 := (ScalarData.row_spec h hx).2.1 (z • (WN : 𝓗) - ouGen ha WN)
    rw [thermal_inv_left ha h WN, inner_sub_right, inner_smul_right,
      inner_formDomain_ouGen ha hr WN, sub_neg_eq_add,
      show dLp ha WN = dPart ha W N from dLp_hTrunc (ha := ha) W N] at h1
    exact h1
  have hL : Tendsto (fun N => conjRep ha (hTrunc ha W N) x) atTop (𝓝 (conjRep ha W x)) := by
    have hpart := tendsto_partial_sum ha hW hx
    have hconv : Tendsto (fun N => ouRep ha (hTrunc ha W N) x) atTop (𝓝 (ouRep ha W x)) := by
      refine hpart.congr fun N => ?_
      exact (ouRep_hTrunc ha W N hx).symm
    exact hconv.const_mul _
  have hR : Tendsto (fun N => z * inner ℂ ((thermalData ha).row z x) (hTrunc ha W N) +
      inner ℂ (wDer ha ((thermalData ha).row z x)) (dPart ha W N)) atTop
      (𝓝 (z * inner ℂ ((thermalData ha).row z x) W +
        inner ℂ (wDer ha ((thermalData ha).row z x)) (wDer ha W))) :=
    ((tendsto_const_nhds.inner (tendsto_hTrunc ha W)).const_mul z).add
      (tendsto_const_nhds.inner (tendsto_wDer ha hW))
  simp_rw [hN] at hL
  exact tendsto_nhds_unique hL hR

/-! ### Section 2: Named pointwise derivative and exact frame kernel -/

/-- The potential factor `(z + a²u²/4 - a/2) Ĝ_z(x, u)` in the conjugated thermal ODE. -/
noncomputable def thermalQ (ha : 0 < a) (z : ℂ) (x u : ℝ) : ℂ :=
  (z + (((a ^ 2 * u ^ 2 / 4 - a / 2 : ℝ) : ℂ))) * thermalG ha z x u

/-- **Canonical pointwise `y`-derivative** of `Ĝ_z(x, y)`:
`∂_y^{exact} Ĝ_z(x, y) = ∫_0^y (z + a²u²/4 - a/2) Ĝ_z(x, u) du - 1_{(x, ∞)}(y)`. -/
noncomputable def thermalGDExact (ha : 0 < a) (z : ℂ) (x y : ℝ) : ℂ :=
  (∫ u in (0 : ℝ)..y, thermalQ ha z x u) - if x < y then 1 else 0

/-- **Canonical pointwise `y`-derivative** of `Γ_z^{phys}(x, y)`:
`∂_y^{exact} Γ_z^{phys}(x, y) = √(m(y)/m(x)) (∂_y^{exact} Ĝ_z(x, y) - (ay/2) Ĝ_z(x, y))`. -/
noncomputable def thermalPhysDExact (ha : 0 < a) (z : ℂ) (x y : ℝ) : ℂ :=
  (Real.exp (a * x ^ 2 / 4) : ℂ) * (Real.exp (-(a * y ^ 2) / 4) : ℂ) *
    (thermalGDExact ha z x y - ((a * y / 2 : ℝ) : ℂ) * thermalG ha z x y)

/-- **Canonical pointwise frame kernel** `𝓕_z^{exact}(x, y)`:
`((1 - ν)z - μ) Γ_z^{phys}(x, y) - (1 - ν)a (Γ_z^{phys}(x, y) + y ∂_y^{exact} Γ_z^{phys}(x, y))`. -/
noncomputable def frameKernelExact (ha : 0 < a) (ν μ : ℝ) (z : ℂ) (x y : ℝ) : ℂ :=
  ((1 - ν) * z - μ) * thermalPhys ha z x y -
    (((1 - ν) * a : ℝ) : ℂ) * (thermalPhys ha z x y + (y : ℂ) * thermalPhysDExact ha z x y)

/-- Continuity of `y ↦ thermalG ha z x y` on `[0, ∞)`. -/
lemma continuousOn_thermalG (ha : 0 < a) {z : ℂ} (h : (thermalData ha).Good z) {x : ℝ}
    (hx : 0 ≤ x) : ContinuousOn (thermalG ha z x) (Ici 0) := by
  have hr := thermal_row_form ha h hx
  unfold thermalG conjRep
  refine continuous_conj.comp_continuousOn ?_
  exact (continuous_ofReal.comp (Real.continuous_exp.comp
    (by fun_prop))).continuousOn.mul (ouRep_spec ha hr).1

/-- Continuity of `u ↦ thermalQ ha z x u` on `[0, ∞)`. -/
lemma continuousOn_thermalQ (ha : 0 < a) {z : ℂ} (h : (thermalData ha).Good z) {x : ℝ}
    (hx : 0 ≤ x) : ContinuousOn (thermalQ ha z x) (Ici 0) := by
  unfold thermalQ
  exact ((continuous_const.add (continuous_ofReal.comp (by fun_prop))).continuousOn).mul
    (continuousOn_thermalG ha h hx)

/-- `thermalG` equals `conj (kernel (conj z) y x)` everywhere for `x ≥ 0`. -/
lemma thermalG_eq_conj_kernel (ha : 0 < a) {z : ℂ} (h : (thermalData ha).Good z) {x y : ℝ}
    (hx : 0 ≤ x) :
    thermalG ha z x y = conj ((thermalData ha).kernel (conj z) y x) := by
  unfold thermalG ScalarData.kernel
  rw [thermal_row_eq_col ha h hx]

/-- Exact Agmon point bound for `thermalG` at EVERY `x ≥ 0, y ≥ 0`. -/
lemma norm_thermalG_le (ha : 0 < a) {z : ℂ} (h : (thermalData ha).Good z) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ‖thermalG ha z x y‖ ≤ 128 / √‖z‖ * Real.exp (-(√‖z‖ / 65 * |x - y|)) := by
  rw [thermalG_eq_conj_kernel ha h hx, Complex.norm_conj]
  have hb := ScalarData.kernel_bound' h.conj hy hx
  rwa [Complex.norm_conj, abs_sub_comm y x] at hb

/-! ### Section 3: Testing the weak equation with compactly supported `C¹` functions -/

/-- For a real `C¹` function `ψ` supported in `(-∞, T]`, `w(y) = e^{ay²/4} ψ(y)` is `Nice`. -/
private lemma nice_exp_mul_c1 (ha : 0 < a) {T : ℝ} (_hT : 0 ≤ T) {ψ ψ' : ℝ → ℝ}
    (hψd : ∀ y, HasDerivAt ψ (ψ' y) y) (hψ'c : Continuous ψ')
    (hsupp : ∀ y, T ≤ y → ψ y = 0) :
    Nice a (fun y => (Real.exp (a * y ^ 2 / 4) : ℂ) * (ψ y : ℂ))
      (fun y => (Real.exp (a * y ^ 2 / 4) : ℂ) * ((ψ' y : ℂ) + ((a * y / 2 : ℝ) : ℂ) * (ψ y : ℂ))) := by
  have hψc : Continuous ψ := continuous_iff_continuousAt.mpr fun y => (hψd y).continuousAt
  have hψ'0 : ∀ y, T < y → ψ' y = 0 := by
    intro y hy
    have hev : ψ =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hy] with t ht using hsupp t (le_of_lt ht)
    exact (hψd y).unique ((hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq hev)
  have hfin := isFiniteMeasure_ouMeasure ha
  have mem_of_supp : ∀ {g : ℝ → ℂ}, Continuous g → (∀ y, T < y → g y = 0) →
      MemLp g 2 (ouMeasure a) := by
    intro g hgc hg0
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
      hgc.continuousOn
    refine MemLp.of_bound hgc.aestronglyMeasurable (max C 0) (ae_ouMeasure_of_pos fun y hy => ?_)
    by_cases hyT : y ≤ T
    · exact (hC y ⟨hy.le, hyT⟩).trans (le_max_left _ _)
    · rw [hg0 y (not_le.mp hyT), norm_zero]; exact le_max_right _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (continuous_ofReal.comp (Real.continuous_exp.comp (by fun_prop))).continuousOn.mul
      (continuous_ofReal.comp hψc).continuousOn
  · exact (continuous_ofReal.comp (Real.continuous_exp.comp (by fun_prop))).continuousOn.mul
      ((continuous_ofReal.comp hψ'c).continuousOn.add
        ((continuous_ofReal.comp (by fun_prop)).continuousOn.mul
          (continuous_ofReal.comp hψc).continuousOn))
  · intro y _
    have h1 : HasDerivAt (fun y : ℝ => Real.exp (a * y ^ 2 / 4))
        ((a * y / 2) * Real.exp (a * y ^ 2 / 4)) y := by
      have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
      have harg : HasDerivAt (fun y : ℝ => a * y ^ 2 / 4) (a * (2 * y) / 4) y :=
        (hsq.const_mul a).div_const 4
      refine harg.exp.congr_deriv ?_; ring
    refine (h1.ofReal_comp.mul (hψd y).ofReal_comp).congr_deriv ?_
    push_cast; ring
  · exact mem_of_supp (by fun_prop) fun y hy => by rw [hsupp y hy.le]; simp
  · exact mem_of_supp (by fun_prop) fun y hy => by rw [hsupp y hy.le, hψ'0 y hy]; simp
  · exact mem_of_supp (by fun_prop) fun y hy => by rw [hsupp y hy.le]; simp

/-- Testing the weak equation against any real `C¹` function `ψ` vanishing on `[T, ∞)` gives
`∫_0^T (thermalGD - thermalGDExact) * ψ' = 0`. -/
lemma integral_thermalGD_sub_exact_mul_deriv (ha : 0 < a) {z : ℂ} (h : (thermalData ha).Good z)
    {x T : ℝ} (hx : 0 ≤ x) (hxT : x ≤ T) {ψ ψ' : ℝ → ℝ}
    (hψd : ∀ y, HasDerivAt ψ (ψ' y) y) (hψ'c : Continuous ψ')
    (hsupp : ∀ y, T ≤ y → ψ y = 0) :
    ∫ y in (0 : ℝ)..T, (thermalGD ha z x y - thermalGDExact ha z x y) * (ψ' y : ℂ) = 0 := by
  have hT : 0 ≤ T := hx.trans hxT
  have hr := thermal_row_form ha h hx
  have hψc : Continuous ψ := continuous_iff_continuousAt.mpr fun y => (hψd y).continuousAt
  have hψ'0 : ∀ y, T < y → ψ' y = 0 := by
    intro y hy
    have hev : ψ =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hy] with t ht using hsupp t (le_of_lt ht)
    exact (hψd y).unique ((hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq hev)
  let w : ℝ → ℂ := fun y => (Real.exp (a * y ^ 2 / 4) : ℂ) * (ψ y : ℂ)
  let w' : ℝ → ℂ := fun y => (Real.exp (a * y ^ 2 / 4) : ℂ) *
    ((ψ' y : ℂ) + ((a * y / 2 : ℝ) : ℂ) * (ψ y : ℂ))
  have hw : Nice a w w' := nice_exp_mul_c1 ha hT hψd hψ'c hsupp
  let W : 𝓗 := hw.memL.toLp w
  have hWf : W ∈ formDomain ha := (hw.mem_formDomain ha).1
  have hWder : wDer ha W = hw.memD.toLp w' := wDer_nice ha hw
  -- `ouRep W = w` on `[0, ∞)`
  have hWrep : ∀ y, 0 ≤ y → ouRep ha W y = w y := by
    have hae : ouRep ha W =ᵐ[volume.restrict (Ioi 0)] w := by
      refine (ouMeasure_ac a).ae_le ?_
      filter_upwards [(ouRep_spec ha hWf).2.1, hw.memL.coeFn_toLp] with y h1 h2
      rw [← h1, h2]
    exact eqOn_Ici_of_ae (ouRep_spec ha hWf).1 hw.cont hae
  have hconjW : conjRep ha W x = (ψ x : ℂ) := by
    unfold conjRep
    rw [hWrep x hx]
    simp only [w]
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
      show -(a * x ^ 2) / 4 + a * x ^ 2 / 4 = 0 by ring, Real.exp_zero, Complex.ofReal_one, one_mul]
  -- Evaluate the two inner products as interval integrals on `[0, T]`
  have hI1 : inner ℂ ((thermalData ha).row z x) W =
      ∫ y in (0 : ℝ)..T, thermalG ha z x y * (ψ y : ℂ) := by
    rw [inner_eq_of_ae (ouRep_spec ha hr).2.1 hw.memL.coeFn_toLp, integral_ouMeasure_complex,
      intervalIntegral.integral_of_le hT]
    have hsplit : Ioi (0 : ℝ) = Ioc 0 T ∪ Ioi T := (Set.Ioc_union_Ioi_eq_Ioi hT).symm
    have hEq : ∀ y ∈ Ioi (0 : ℝ), (ouW a y : ℂ) * (conj (ouRep ha ((thermalData ha).row z x) y) * w y) =
        thermalG ha z x y * (ψ y : ℂ) := by
      intro y _
      simp only [thermalG, conjRep, w, map_mul, Complex.conj_ofReal]
      have hexp : (ouW a y : ℂ) * ((Real.exp (a * y ^ 2 / 4) : ℂ)) =
          (Real.exp (-(a * y ^ 2) / 4) : ℂ) := by
        rw [← Complex.ofReal_mul, ouW, ← Real.exp_add]; congr 2; ring
      linear_combination (conj (ouRep ha ((thermalData ha).row z x) y) * (ψ y : ℂ)) * hexp
    have hInt : IntegrableOn (fun y => (ouW a y : ℂ) *
        (conj (ouRep ha ((thermalData ha).row z x) y) * w y)) (Ioi 0) := by
      refine integrableOn_ouW_mul_complex ha ?_
      refine (L2.integrable_inner (𝕜 := ℂ) ((thermalData ha).row z x) W).congr ?_
      filter_upwards [(ouRep_spec ha hr).2.1, hw.memL.coeFn_toLp] with y h1 h2
      rw [h1, h2, RCLike.inner_apply']
    rw [setIntegral_congr_fun measurableSet_Ioi hEq]
    have hInt' : IntegrableOn (fun y => thermalG ha z x y * (ψ y : ℂ)) (Ioi 0) :=
      hInt.congr_fun hEq measurableSet_Ioi
    rw [hsplit, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hInt'.mono_set Ioc_subset_Ioi_self) (hInt'.mono_set (Ioi_subset_Ioi hT))]
    have hzero : ∫ y in Ioi T, thermalG ha z x y * (ψ y : ℂ) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
      rw [hsupp y (le_of_lt hy), Complex.ofReal_zero, mul_zero]
    rw [hzero, add_zero]
  have hI2 : inner ℂ (wDer ha ((thermalData ha).row z x)) (wDer ha W) =
      ∫ y in (0 : ℝ)..T, (thermalGD ha z x y + ((a * y / 2 : ℝ) : ℂ) * thermalG ha z x y) *
        ((ψ' y : ℂ) + ((a * y / 2 : ℝ) : ℂ) * (ψ y : ℂ)) := by
    rw [hWder, inner_eq_of_ae (ae_eq_refl _) hw.memD.coeFn_toLp, integral_ouMeasure_complex,
      intervalIntegral.integral_of_le hT]
    have hEq : ∀ y ∈ Ioi (0 : ℝ),
        (ouW a y : ℂ) * (conj ((wDer ha ((thermalData ha).row z x) : ℝ → ℂ) y) * w' y) =
        (thermalGD ha z x y + ((a * y / 2 : ℝ) : ℂ) * thermalG ha z x y) *
          ((ψ' y : ℂ) + ((a * y / 2 : ℝ) : ℂ) * (ψ y : ℂ)) := by
      intro y _
      simp only [thermalGD, thermalG, conjRep, w', map_mul, map_sub, Complex.conj_ofReal]
      have hexp : (ouW a y : ℂ) * (Real.exp (a * y ^ 2 / 4) : ℂ) =
          (Real.exp (-(a * y ^ 2) / 4) : ℂ) := by
        rw [← Complex.ofReal_mul, ouW, ← Real.exp_add]; congr 2; ring
      linear_combination (conj ((wDer ha ((thermalData ha).row z x) : ℝ → ℂ) y) *
        ((ψ' y : ℂ) + ((a * y / 2 : ℝ) : ℂ) * (ψ y : ℂ))) * hexp
    have hInt : IntegrableOn (fun y => (ouW a y : ℂ) *
        (conj ((wDer ha ((thermalData ha).row z x) : ℝ → ℂ) y) * w' y)) (Ioi 0) := by
      refine integrableOn_ouW_mul_complex ha ?_
      refine (L2.integrable_inner (𝕜 := ℂ) (wDer ha ((thermalData ha).row z x)) (wDer ha W)).congr ?_
      filter_upwards [hw.memD.coeFn_toLp] with y h2
      rw [hWder, h2, RCLike.inner_apply']
    rw [setIntegral_congr_fun measurableSet_Ioi hEq]
    have hInt' := hInt.congr_fun hEq measurableSet_Ioi
    rw [← Set.Ioc_union_Ioi_eq_Ioi hT, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl)
      measurableSet_Ioi (hInt'.mono_set Ioc_subset_Ioi_self) (hInt'.mono_set (Ioi_subset_Ioi hT))]
    have hzero : ∫ y in Ioi T, (thermalGD ha z x y + ((a * y / 2 : ℝ) : ℂ) * thermalG ha z x y) *
        ((ψ' y : ℂ) + ((a * y / 2 : ℝ) : ℂ) * (ψ y : ℂ)) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
      rw [hsupp y (le_of_lt hy), hψ'0 y hy]; simp
    rw [hzero, add_zero]
  -- Apply `wDer_ftc` with `ρ(y) = (ay/2) e^{-ay²/4} ψ(y)` to integrate by parts the cross term
  let ρ : ℝ → ℝ := fun y => (a * y / 2) * Real.exp (-(a * y ^ 2) / 4) * ψ y
  let ρ' : ℝ → ℝ := fun y => (a / 2 - a ^ 2 * y ^ 2 / 4) * Real.exp (-(a * y ^ 2) / 4) * ψ y +
    (a * y / 2) * Real.exp (-(a * y ^ 2) / 4) * ψ' y
  have hρd : ∀ y, HasDerivAt ρ (ρ' y) y := by
    intro y
    have h1 : HasDerivAt (fun y : ℝ => a * y / 2) (a / 2) y := by
      simpa using ((hasDerivAt_id y).const_mul a).div_const 2
    have h2 : HasDerivAt (fun y : ℝ => Real.exp (-(a * y ^ 2) / 4))
        (-(a * y / 2) * Real.exp (-(a * y ^ 2) / 4)) y := by
      have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
      have harg : HasDerivAt (fun y : ℝ => -(a * y ^ 2) / 4) (-(a * (2 * y)) / 4) y :=
        ((hsq.const_mul a).neg).div_const 4
      refine harg.exp.congr_deriv ?_; ring
    refine ((h1.mul h2).mul (hψd y)).congr_deriv ?_
    simp only [ρ', Pi.mul_apply]; ring
  have hρ'c : Continuous ρ' := by simp only [ρ']; fun_prop
  have hftc := wDer_ftc ha hr hρd hρ'c le_rfl hT
  have hρ0 : ρ 0 = 0 := by simp [ρ]
  have hρT : ρ T = 0 := by simp [ρ, hsupp T le_rfl]
  rw [hρ0, hρT] at hftc
  simp only [Complex.ofReal_zero, zero_mul, sub_self] at hftc
  have hftc_conj : ∫ y in (0 : ℝ)..T,
      (((a / 2 : ℝ) : ℂ) * thermalG ha z x y * (ψ y : ℂ) +
        ((a * y / 2 : ℝ) : ℂ) * thermalG ha z x y * (ψ' y : ℂ) +
        ((a * y / 2 : ℝ) : ℂ) * thermalGD ha z x y * (ψ y : ℂ)) = 0 := by
    have h0 := congr_arg conj hftc
    rw [map_zero, intervalIntegral.integral_of_le hT, ← integral_conj] at h0
    rw [intervalIntegral.integral_of_le hT]
    refine (setIntegral_congr_fun measurableSet_Ioc fun y _ => ?_).trans h0.symm
    simp only [ρ, ρ', thermalGD, thermalG, conjRep, map_add, map_mul, map_sub, Complex.conj_ofReal]
    push_cast; ring
  -- Interval integrability of each piece on `[0, T]`
  have hiG : ∀ g : ℝ → ℂ, Continuous g →
      IntervalIntegrable (fun y => g y * thermalG ha z x y) volume 0 T := fun g hg => by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hT]
    exact hg.continuousOn.mul ((continuousOn_thermalG ha h hx).mono Icc_subset_Ici_self)
  have ii_congr : ∀ {f₁ f₂ : ℝ → ℂ}, IntervalIntegrable f₁ volume 0 T →
      (∀ y, f₁ y = f₂ y) → IntervalIntegrable f₂ volume 0 T := fun {f₁ f₂} hf heq => by
    have hfun : f₁ = f₂ := funext heq
    rwa [← hfun]
  have ii_conj : ∀ {f₁ : ℝ → ℂ}, IntervalIntegrable f₁ volume 0 T →
      IntervalIntegrable (fun y => conj (f₁ y)) volume 0 T := fun hf =>
    ⟨Complex.conjCLE.toContinuousLinearMap.integrable_comp hf.1,
      Complex.conjCLE.toContinuousLinearMap.integrable_comp hf.2⟩
  have hiGD : ∀ g : ℝ → ℂ, Continuous g →
      IntervalIntegrable (fun y => g y * thermalGD ha z x y) volume 0 T := fun g hg => by
    have h1' : IntervalIntegrable (fun y =>
        g y * ((Real.exp (-(a * y ^ 2) / 4) : ℂ) *
          conj ((wDer ha ((thermalData ha).row z x) : ℝ → ℂ) y))) volume 0 T := by
      have hconj := ii_conj (intervalIntegrable_mul_Lp ha le_rfl hT
        (w := fun y => conj (g y) * (Real.exp (-(a * y ^ 2) / 4) : ℂ))
        ((continuous_conj.comp hg).mul (by fun_prop))
        (wDer ha ((thermalData ha).row z x)))
      refine ii_congr hconj fun y => ?_
      simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]
      ring
    have h2 := hiG (fun y => g y * ((a * y / 2 : ℝ) : ℂ)) (hg.mul (by fun_prop))
    refine ii_congr (h1'.sub h2) fun y => ?_
    simp only [thermalGD, thermalG, conjRep, map_mul, map_sub, Complex.conj_ofReal]
    ring
  -- Combine weak equation and `hftc_conj`: `ψ(x) = ∫_0^T (G' ψ' + q ψ)`
  have hweak := thermal_row_weak_eq ha h hx hWf
  rw [hconjW, hI1, hI2] at hweak
  have hcombine : (ψ x : ℂ) = ∫ y in (0 : ℝ)..T,
      (thermalGD ha z x y * (ψ' y : ℂ) + thermalQ ha z x y * (ψ y : ℂ)) := by
    have ha1 := hiGD (fun y => (ψ' y : ℂ)) (continuous_ofReal.comp hψ'c)
    have ha2 := hiG (fun y => ((a * y / 2 : ℝ) : ℂ) * (ψ' y : ℂ)) (by fun_prop)
    have ha3 := hiGD (fun y => ((a * y / 2 : ℝ) : ℂ) * (ψ y : ℂ)) (by fun_prop)
    have ha4 := hiG (fun y => (((a * y / 2 : ℝ) : ℂ) ^ 2) * (ψ y : ℂ)) (by fun_prop)
    have ha5 := hiG (fun y => z * (ψ y : ℂ)) (by fun_prop)
    have ha6 := hiG (fun y => ((a / 2 : ℝ) : ℂ) * (ψ y : ℂ)) (by fun_prop)
    have hI2_eq : ∫ y in (0 : ℝ)..T,
        (thermalGD ha z x y + ((a * y / 2 : ℝ) : ℂ) * thermalG ha z x y) *
          ((ψ' y : ℂ) + ((a * y / 2 : ℝ) : ℂ) * (ψ y : ℂ)) =
        ∫ y in (0 : ℝ)..T,
          ((ψ' y : ℂ) * thermalGD ha z x y +
            ((a * y / 2 : ℝ) : ℂ) * (ψ' y : ℂ) * thermalG ha z x y +
            ((a * y / 2 : ℝ) : ℂ) * (ψ y : ℂ) * thermalGD ha z x y +
            (((a * y / 2 : ℝ) : ℂ) ^ 2) * (ψ y : ℂ) * thermalG ha z x y) := by
      refine intervalIntegral.integral_congr fun y _ => ?_; ring
    have hintL1 : IntervalIntegrable (fun y => z * (thermalG ha z x y * (ψ y : ℂ))) volume 0 T :=
      ii_congr ha5 fun y => by ring
    have hintL2 : IntervalIntegrable (fun y =>
        (ψ' y : ℂ) * thermalGD ha z x y +
          ((a * y / 2 : ℝ) : ℂ) * (ψ' y : ℂ) * thermalG ha z x y +
          ((a * y / 2 : ℝ) : ℂ) * (ψ y : ℂ) * thermalGD ha z x y +
          (((a * y / 2 : ℝ) : ℂ) ^ 2) * (ψ y : ℂ) * thermalG ha z x y) volume 0 T :=
      ((ha1.add ha2).add ha3).add ha4
    have hintR : IntervalIntegrable (fun y =>
        ((a / 2 : ℝ) : ℂ) * thermalG ha z x y * (ψ y : ℂ) +
          ((a * y / 2 : ℝ) : ℂ) * thermalG ha z x y * (ψ' y : ℂ) +
          ((a * y / 2 : ℝ) : ℂ) * thermalGD ha z x y * (ψ y : ℂ)) volume 0 T :=
      ((ii_congr ha6 fun y => by ring).add (ii_congr ha2 fun y => by ring)).add
        (ii_congr ha3 fun y => by ring)
    have hweak' : (ψ x : ℂ) = (∫ y in (0 : ℝ)..T,
        (z * (thermalG ha z x y * (ψ y : ℂ)) +
          ((ψ' y : ℂ) * thermalGD ha z x y +
            ((a * y / 2 : ℝ) : ℂ) * (ψ' y : ℂ) * thermalG ha z x y +
            ((a * y / 2 : ℝ) : ℂ) * (ψ y : ℂ) * thermalGD ha z x y +
            (((a * y / 2 : ℝ) : ℂ) ^ 2) * (ψ y : ℂ) * thermalG ha z x y))) -
        ∫ y in (0 : ℝ)..T,
          (((a / 2 : ℝ) : ℂ) * thermalG ha z x y * (ψ y : ℂ) +
            ((a * y / 2 : ℝ) : ℂ) * thermalG ha z x y * (ψ' y : ℂ) +
            ((a * y / 2 : ℝ) : ℂ) * thermalGD ha z x y * (ψ y : ℂ)) := by
      rw [hftc_conj, sub_zero, intervalIntegral.integral_add hintL1 hintL2,
        intervalIntegral.integral_const_mul, ← hI2_eq]
      exact hweak
    rw [hweak', ← intervalIntegral.integral_sub (hintL1.add hintL2) hintR]
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [thermalQ]; push_cast; ring
  -- Now integrate `thermalGDExact * ψ'` on `[0, T]` using FTC
  let Q : ℝ → ℂ := fun y => ∫ u in (0 : ℝ)..y, thermalQ ha z x u
  have hQcont : ContinuousOn (thermalQ ha z x) (Icc 0 T) :=
    (continuousOn_thermalQ ha h hx).mono Icc_subset_Ici_self
  have hQd : ∀ y ∈ Ioo 0 T, HasDerivAt Q (thermalQ ha z x y) y := by
    intro y hy
    have hsi : IntervalIntegrable (thermalQ ha z x) volume 0 y :=
      (hQcont.mono (by rw [uIcc_of_le hy.1.le]; exact Icc_subset_Icc_right hy.2.le)).intervalIntegrable
    have hmeas : StronglyMeasurableAtFilter (thermalQ ha z x) (𝓝 y) volume :=
      ⟨Ioo 0 T, isOpen_Ioo.mem_nhds hy,
        (hQcont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
    have hcontAt : ContinuousAt (thermalQ ha z x) y :=
      hQcont.continuousAt (Icc_mem_nhds hy.1 hy.2)
    exact intervalIntegral.integral_hasDerivAt_right hsi hmeas hcontAt
  have hQcont_Icc : ContinuousOn Q (Icc 0 T) := by
    have h1 : IntegrableOn (thermalQ ha z x) (uIcc 0 T) volume := by
      rw [uIcc_of_le hT]; exact hQcont.integrableOn_Icc
    have h2 := intervalIntegral.continuousOn_primitive_interval h1
    rwa [uIcc_of_le hT] at h2
  have hQψ : ∫ y in (0 : ℝ)..T, (Q y * (ψ' y : ℂ) + thermalQ ha z x y * (ψ y : ℂ)) = 0 := by
    have hcont : ContinuousOn (fun y => Q y * (ψ y : ℂ)) (Icc 0 T) :=
      hQcont_Icc.mul (continuous_ofReal.comp hψc).continuousOn
    have hderiv : ∀ y ∈ Ioo 0 T, HasDerivAt (fun y => Q y * (ψ y : ℂ))
        (Q y * (ψ' y : ℂ) + thermalQ ha z x y * (ψ y : ℂ)) y := fun y hy => by
      have hd := (hQd y hy).mul (hψd y).ofReal_comp
      refine hd.congr_deriv ?_; ring
    have hint : IntervalIntegrable (fun y => Q y * (ψ' y : ℂ) + thermalQ ha z x y * (ψ y : ℂ))
        volume 0 T := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hT]
      exact (hQcont_Icc.mul (continuous_ofReal.comp hψ'c).continuousOn).add
        (hQcont.mul (continuous_ofReal.comp hψc).continuousOn)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hcont hderiv hint]
    simp [Q, hsupp T le_rfl]
  have hind : ∫ y in (0 : ℝ)..T, (if x < y then (1 : ℂ) else 0) * (ψ' y : ℂ) = -(ψ x : ℂ) := by
    rw [intervalIntegral.integral_of_le hT]
    have hEq : (fun y => (if x < y then (1 : ℂ) else 0) * (ψ' y : ℂ)) =
        (Ioi x).indicator (fun y => (ψ' y : ℂ)) := by
      funext y; simp [Set.indicator]
    rw [hEq, setIntegral_indicator measurableSet_Ioi]
    have hinter : Ioc (0 : ℝ) T ∩ Ioi x = Ioc x T := by
      ext y; simp only [mem_inter_iff, mem_Ioc, mem_Ioi]; constructor
      · rintro ⟨⟨_, hyT⟩, hxy⟩; exact ⟨hxy, hyT⟩
      · rintro ⟨hxy, hyT⟩; exact ⟨⟨lt_of_le_of_lt hx hxy, hyT⟩, hxy⟩
    rw [hinter, ← intervalIntegral.integral_of_le hxT,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => (hψd y).ofReal_comp)
        ((continuous_ofReal.comp hψ'c).intervalIntegrable _ _)]
    simp [hsupp T le_rfl]
  have hHψ : ∫ y in (0 : ℝ)..T, thermalGDExact ha z x y * (ψ' y : ℂ) =
      (ψ x : ℂ) - ∫ y in (0 : ℝ)..T, thermalQ ha z x y * (ψ y : ℂ) := by
    have iQ1 : IntervalIntegrable (fun y => Q y * (ψ' y : ℂ)) volume 0 T := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hT]
      exact hQcont_Icc.mul (continuous_ofReal.comp hψ'c).continuousOn
    have iQ2 : IntervalIntegrable (fun y => thermalQ ha z x y * (ψ y : ℂ)) volume 0 T := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hT]
      exact hQcont.mul (continuous_ofReal.comp hψc).continuousOn
    have iInd : IntervalIntegrable (fun y => (if x < y then (1 : ℂ) else 0) * (ψ' y : ℂ))
        volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
      have hEq : (fun y => (if x < y then (1 : ℂ) else 0) * (ψ' y : ℂ)) =
          (Ioi x).indicator (fun y => (ψ' y : ℂ)) := by funext y; simp [Set.indicator]
      rw [hEq]
      exact ((continuous_ofReal.comp hψ'c).integrableOn_Ioc).indicator measurableSet_Ioi
    have e1 : ∫ y in (0 : ℝ)..T, Q y * (ψ' y : ℂ) =
        -∫ y in (0 : ℝ)..T, thermalQ ha z x y * (ψ y : ℂ) := by
      rw [intervalIntegral.integral_add iQ1 iQ2] at hQψ
      linear_combination hQψ
    have e2 : ∫ y in (0 : ℝ)..T, thermalGDExact ha z x y * (ψ' y : ℂ) =
        (∫ y in (0 : ℝ)..T, Q y * (ψ' y : ℂ)) -
          ∫ y in (0 : ℝ)..T, (if x < y then (1 : ℂ) else 0) * (ψ' y : ℂ) := by
      rw [← intervalIntegral.integral_sub iQ1 iInd]
      refine intervalIntegral.integral_congr fun y _ => ?_
      simp only [thermalGDExact, Q]; ring
    rw [e2, e1, hind]; ring
  -- Subtract `hHψ` from `hcombine`
  have iGD : IntervalIntegrable (fun y => thermalGD ha z x y * (ψ' y : ℂ)) volume 0 T :=
    ii_congr (hiGD (fun y => (ψ' y : ℂ)) (continuous_ofReal.comp hψ'c)) fun y => mul_comm _ _
  have iQ2 : IntervalIntegrable (fun y => thermalQ ha z x y * (ψ y : ℂ)) volume 0 T := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hT]
    exact hQcont.mul (continuous_ofReal.comp hψc).continuousOn
  have iH : IntervalIntegrable (fun y => thermalGDExact ha z x y * (ψ' y : ℂ)) volume 0 T := by
    have iQ1 : IntervalIntegrable (fun y => Q y * (ψ' y : ℂ)) volume 0 T := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hT]
      exact hQcont_Icc.mul (continuous_ofReal.comp hψ'c).continuousOn
    have iInd : IntervalIntegrable (fun y => (if x < y then (1 : ℂ) else 0) * (ψ' y : ℂ))
        volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
      have hEq : (fun y => (if x < y then (1 : ℂ) else 0) * (ψ' y : ℂ)) =
          (Ioi x).indicator (fun y => (ψ' y : ℂ)) := by funext y; simp [Set.indicator]
      rw [hEq]
      exact ((continuous_ofReal.comp hψ'c).integrableOn_Ioc).indicator measurableSet_Ioi
    exact ii_congr (iQ1.sub iInd) fun y => by simp only [thermalGDExact, Q]; ring
  rw [intervalIntegral.integral_add iGD iQ2] at hcombine
  have heq : ∫ y in (0 : ℝ)..T, thermalGD ha z x y * (ψ' y : ℂ) =
      ∫ y in (0 : ℝ)..T, thermalGDExact ha z x y * (ψ' y : ℂ) := by
    rw [hHψ]; linear_combination -hcombine
  have hsub : ∫ y in (0 : ℝ)..T, (thermalGD ha z x y - thermalGDExact ha z x y) * (ψ' y : ℂ) =
      (∫ y in (0 : ℝ)..T, thermalGD ha z x y * (ψ' y : ℂ)) -
        ∫ y in (0 : ℝ)..T, thermalGDExact ha z x y * (ψ' y : ℂ) := by
    rw [← intervalIntegral.integral_sub iGD iH]
    refine intervalIntegral.integral_congr fun y _ => ?_; ring
  rw [hsub, heq, sub_self]

/-- **A.e. identification of `thermalGD` with `thermalGDExact`**:
for `z ∈ Good` and `x ≥ 0`, `thermalGD ha z x y = thermalGDExact ha z x y` for a.e. `y > 0`. -/
theorem thermalGD_ae_eq_exact (ha : 0 < a) {z : ℂ} (h : (thermalData ha).Good z) {x : ℝ}
    (hx : 0 ≤ x) :
    ∀ᵐ y ∂(volume.restrict (Ioi 0)), thermalGD ha z x y = thermalGDExact ha z x y := by
  have hr := thermal_row_form ha h hx
  -- First show `IntervalIntegrable` on `[0, b]` for both
  have hi1 : ∀ b : ℝ, 0 ≤ b → IntervalIntegrable (thermalGD ha z x) volume 0 b := by
    intro b hb
    have h0 := intervalIntegrable_mul_Lp ha le_rfl hb
      (w := fun y => (Real.exp (-(a * y ^ 2) / 4) : ℂ)) (by fun_prop)
      (wDer ha ((thermalData ha).row z x))
    have h1 : IntervalIntegrable (fun y => conj ((Real.exp (-(a * y ^ 2) / 4) : ℂ) *
        (wDer ha ((thermalData ha).row z x) : ℝ → ℂ) y)) volume 0 b :=
      ⟨Complex.conjCLE.toContinuousLinearMap.integrable_comp h0.1,
        Complex.conjCLE.toContinuousLinearMap.integrable_comp h0.2⟩
    have h2 : IntervalIntegrable (fun y => ((a * y / 2 : ℝ) : ℂ) * thermalG ha z x y)
        volume 0 b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hb]
      exact (continuous_ofReal.comp (by fun_prop)).continuousOn.mul
        ((continuousOn_thermalG ha h hx).mono Icc_subset_Ici_self)
    have hfun : (fun y => conj ((Real.exp (-(a * y ^ 2) / 4) : ℂ) *
          (wDer ha ((thermalData ha).row z x) : ℝ → ℂ) y) -
        ((a * y / 2 : ℝ) : ℂ) * thermalG ha z x y) = thermalGD ha z x := by
      funext y
      simp only [thermalGD, thermalG, conjRep, map_mul, map_sub, Complex.conj_ofReal]
      ring
    rw [← hfun]
    exact h1.sub h2
  have hi2 : ∀ b : ℝ, 0 ≤ b → IntervalIntegrable (thermalGDExact ha z x) volume 0 b := by
    intro b hb
    have hQcont : ContinuousOn (thermalQ ha z x) (Icc 0 b) :=
      (continuousOn_thermalQ ha h hx).mono Icc_subset_Ici_self
    have hQint : IntegrableOn (thermalQ ha z x) (uIcc 0 b) volume := by
      rw [uIcc_of_le hb]; exact hQcont.integrableOn_Icc
    have hPcont : ContinuousOn (fun y => ∫ u in (0 : ℝ)..y, thermalQ ha z x u) (Icc 0 b) := by
      have := intervalIntegral.continuousOn_primitive_interval hQint
      rwa [uIcc_of_le hb] at this
    have iP : IntervalIntegrable (fun y => ∫ u in (0 : ℝ)..y, thermalQ ha z x u) volume 0 b := by
      refine ContinuousOn.intervalIntegrable ?_
      rwa [uIcc_of_le hb]
    have iInd : IntervalIntegrable (fun y => if x < y then (1 : ℂ) else 0) volume 0 b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb]
      have hEq : (fun y => if x < y then (1 : ℂ) else 0) = (Ioi x).indicator (fun _ => (1 : ℂ)) := by
        funext y; simp [Set.indicator]
      rw [hEq]
      exact (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Ioi
    exact iP.sub iInd
  -- Show `∫_0^b thermalGD = ∫_0^b thermalGDExact` for every `b ≥ 0`
  have hint_eq : ∀ b : ℝ, 0 ≤ b →
      ∫ y in (0 : ℝ)..b, thermalGD ha z x y = ∫ y in (0 : ℝ)..b, thermalGDExact ha z x y := by
    intro b hb
    let T : ℝ := max x b + 2
    have hxT : x ≤ T := by dsimp only [T]; linarith [le_max_left x b]
    have hbT : b ≤ T := by dsimp only [T]; linarith [le_max_right x b]
    have hT0 : 0 ≤ T := hx.trans hxT
    let f : ℝ → ℂ := fun y => thermalGD ha z x y - thermalGDExact ha z x y
    have hfInt : IntegrableOn f (Ioc 0 T) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT0).mp ((hi1 T hT0).sub (hi2 T hT0))
    -- Continuous ramp `χ_n(y) = max 0 (min 1 (1 - (n+1)*(y - b)))`
    let χ : ℕ → ℝ → ℝ := fun n y => max 0 (min 1 (1 - ((n : ℝ) + 1) * (y - b)))
    have hχc : ∀ n, Continuous (χ n) := fun n => by
      dsimp only [χ]; fun_prop
    have hχ0 : ∀ n y, 0 ≤ χ n y := fun n y => le_max_left _ _
    have hχ1 : ∀ n y, χ n y ≤ 1 := fun n y => max_le zero_le_one (min_le_left _ _)
    have hχ_zero : ∀ n y, b + 1 ≤ y → χ n y = 0 := by
      intro n y hy
      dsimp only [χ]
      have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have h1 : 1 - ((n : ℝ) + 1) * (y - b) ≤ 0 := by nlinarith
      rw [min_eq_right (by linarith), max_eq_left h1]
    have hzero_n : ∀ n : ℕ, ∫ y in Ioc 0 T, f y * (χ n y : ℂ) = 0 := by
      intro n
      let ψ : ℝ → ℝ := fun y => ∫ u in y..T, χ n u
      have hψd : ∀ y, HasDerivAt ψ (-χ n y) y := fun y =>
        intervalIntegral.integral_hasDerivAt_left ((hχc n).intervalIntegrable _ _)
          ((hχc n).stronglyMeasurableAtFilter _ _) (hχc n).continuousAt
      have hsupp : ∀ y, T ≤ y → ψ y = 0 := by
        intro y hy
        dsimp only [ψ]
        have hT1 : b + 1 ≤ T := by dsimp only [T]; linarith [le_max_right x b]
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun u hu => by
          rw [uIcc_of_ge hy] at hu; exact hχ_zero n u (hT1.trans hu.1)),
          intervalIntegral.integral_zero]
      have key := integral_thermalGD_sub_exact_mul_deriv ha h hx hxT hψd (hχc n).neg hsupp
      rw [intervalIntegral.integral_of_le hT0] at key
      have hneg : ∫ y in Ioc 0 T, f y * ((-χ n y : ℝ) : ℂ) =
          -(∫ y in Ioc 0 T, f y * (χ n y : ℂ)) := by
        rw [← integral_neg]
        refine setIntegral_congr_fun measurableSet_Ioc fun y _ => ?_
        dsimp only [f]; push_cast; ring
      rw [hneg] at key
      exact neg_eq_zero.mp key
    -- Dominated convergence as `n → ∞`
    have hlim : Tendsto (fun n => ∫ y in Ioc 0 T, f y * (χ n y : ℂ)) atTop
        (𝓝 (∫ y in Ioc 0 T, f y * (if y ≤ b then (1 : ℂ) else 0))) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun y => ‖f y‖)
        (fun n => hfInt.aestronglyMeasurable.mul (continuous_ofReal.comp (hχc n)).aestronglyMeasurable)
        hfInt.norm (fun n => ae_of_all _ fun y => ?_) (ae_of_all _ fun y => ?_)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hχ0 n y)]
        exact mul_le_of_le_one_right (norm_nonneg _) (hχ1 n y)
      · by_cases hyb : y ≤ b
        · simp only [hyb, ↓reduceIte]
          have hconst : ∀ n, χ n y = 1 := fun n => by
            dsimp only [χ]
            have : 1 ≤ 1 - ((n : ℝ) + 1) * (y - b) := by
              have : (0 : ℝ) ≤ ((n : ℝ) + 1) * (b - y) := by positivity
              linarith
            rw [min_eq_left this, max_eq_right zero_le_one]
          simp only [hconst, Complex.ofReal_one]
          exact tendsto_const_nhds
        · simp only [hyb, ↓reduceIte, mul_zero]
          have hgt : 0 < y - b := sub_pos.mpr (not_le.mp hyb)
          obtain ⟨N, hN⟩ := exists_nat_gt (1 / (y - b))
          refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
          have hle : 1 - ((n : ℝ) + 1) * (y - b) ≤ 0 := by
            have hn' : 1 / (y - b) < (n : ℝ) + 1 := by
              have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
              linarith
            have hmul := (div_lt_iff₀ hgt).mp hn'
            linarith
          have hχ0' : χ n y = 0 := by
            dsimp only [χ]; rw [min_eq_right (by linarith), max_eq_left hle]
          rw [hχ0', Complex.ofReal_zero, mul_zero]
    have h0 : ∫ y in Ioc 0 T, f y * (if y ≤ b then (1 : ℂ) else 0) = 0 := by
      have hconst : Tendsto (fun n => ∫ y in Ioc 0 T, f y * (χ n y : ℂ)) atTop (𝓝 0) := by
        simp_rw [hzero_n]; exact tendsto_const_nhds
      exact tendsto_nhds_unique hlim hconst
    have heq_Ioc : ∫ y in Ioc 0 T, f y * (if y ≤ b then (1 : ℂ) else 0) =
        ∫ y in (0 : ℝ)..b, f y := by
      have hEq : (fun y => f y * (if y ≤ b then (1 : ℂ) else 0)) = (Iic b).indicator f := by
        funext y; by_cases h : y ≤ b <;> simp [Set.indicator, h]
      rw [hEq, setIntegral_indicator measurableSet_Iic, intervalIntegral.integral_of_le hb]
      congr 2
      ext y; simp only [mem_inter_iff, mem_Ioc, mem_Iic]; constructor
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.trans hbT⟩, h2⟩
    rw [heq_Ioc] at h0
    have hsub := intervalIntegral.integral_sub (hi1 b hb) (hi2 b hb)
    exact sub_eq_zero.mp (hsub.symm.trans h0)
  exact ae_eq_of_intervalIntegral_eq hi1 hi2 hint_eq

/-- **A.e. identification of `frameKernel` with `frameKernelExact`** on `(0, ∞)`. -/
theorem frameKernel_ae_eq_exact (ha : 0 < a) (ν μ : ℝ) {z : ℂ} (h : (thermalData ha).Good z)
    {x : ℝ} (hx : 0 ≤ x) :
    ∀ᵐ y ∂(volume.restrict (Ioi 0)),
      frameKernel ha ν μ z x y = frameKernelExact ha ν μ z x y := by
  filter_upwards [thermalGD_ae_eq_exact ha h hx] with y hy
  simp only [frameKernel, frameKernelExact, thermalPhysD, thermalPhysDExact, hy]

/-- **FTC for `thermalG` with `thermalGDExact`**: `Ĝ_z(x, t) - Ĝ_z(x, s) = ∫_s^t ∂_y^{exact} Ĝ_z`. -/
theorem thermalG_ftc_exact (ha : 0 < a) {z : ℂ} (h : (thermalData ha).Good z) {x : ℝ}
    (hx : 0 ≤ x) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    thermalG ha z x t - thermalG ha z x s = ∫ y in s..t, thermalGDExact ha z x y := by
  rw [thermalG_ftc ha h hx hs hst, intervalIntegral.integral_of_le hst,
    intervalIntegral.integral_of_le hst]
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  have hsubIoc : Ioc s t ⊆ Ioi (0 : ℝ) := fun y hy => lt_of_le_of_lt hs hy.1
  have hae := ae_restrict_of_ae_restrict_of_subset hsubIoc (thermalGD_ae_eq_exact ha h hx)
  rw [ae_restrict_iff' measurableSet_Ioc] at hae
  exact hae

/-! ### Section 4: Classical differentiability off `y = x` and uniqueness -/

/-- **Classical differentiability of `y ↦ Ĝ_z(x, y)`** for every `y > 0`, `y ≠ x`:
`thermalGDExact ha z x y` is the genuine classical derivative `∂_y Ĝ_z(x, y)`. -/
theorem hasDerivAt_thermalG_exact (ha : 0 < a) {z : ℂ} (h : (thermalData ha).Good z) {x : ℝ}
    (hx : 0 ≤ x) {y : ℝ} (hy : 0 < y) (hyx : y ≠ x) :
    HasDerivAt (thermalG ha z x) (thermalGDExact ha z x y) y := by
  have hQcont := continuousOn_thermalQ ha h hx
  have hPcont : ContinuousAt (fun t => ∫ u in (0 : ℝ)..t, thermalQ ha z x u) y := by
    have hInt : IntegrableOn (thermalQ ha z x) (uIcc 0 (y + 1)) volume := by
      rw [uIcc_of_le (by linarith)]
      exact (hQcont.mono Icc_subset_Ici_self).integrableOn_Icc
    have hc := intervalIntegral.continuousOn_primitive_interval hInt
    rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ y + 1)] at hc
    exact hc.continuousAt (Icc_mem_nhds hy (by linarith))
  have hHcont : ContinuousAt (thermalGDExact ha z x) y := by
    unfold thermalGDExact
    refine hPcont.sub ?_
    rcases lt_or_gt_of_ne hyx with hlt | hgt
    · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [Iio_mem_nhds hlt] with t ht
      rw [ite_eq_right (not_lt.mpr (le_of_lt (show t < x from ht)))]
    · refine (continuousAt_const (y := (1 : ℂ))).congr ?_
      filter_upwards [Ioi_mem_nhds hgt] with t ht
      rw [ite_eq_left (show x < t from ht)]
  have hInt : IntervalIntegrable (thermalGDExact ha z x) volume 0 y := by
    have hQint : IntegrableOn (thermalQ ha z x) (uIcc 0 y) volume := by
      rw [uIcc_of_le hy.le]
      exact (hQcont.mono Icc_subset_Ici_self).integrableOn_Icc
    have iP : IntervalIntegrable (fun t => ∫ u in (0 : ℝ)..t, thermalQ ha z x u) volume 0 y :=
      (intervalIntegral.continuousOn_primitive_interval hQint).intervalIntegrable
    have iInd : IntervalIntegrable (fun t => if x < t then (1 : ℂ) else 0) volume 0 y := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hy.le]
      have hEq : (fun t => if x < t then (1 : ℂ) else 0) = (Ioi x).indicator (fun _ => (1 : ℂ)) := by
        funext t; simp [Set.indicator]
      rw [hEq]
      exact (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Ioi
    exact iP.sub iInd
  have hmeas : StronglyMeasurableAtFilter (thermalGDExact ha z x) (𝓝 y) volume := by
    have hopen : IsOpen (Ioi (0 : ℝ) \ {x}) := isOpen_Ioi.sdiff isClosed_singleton
    have hcontOn : ContinuousOn (thermalGDExact ha z x) (Ioi (0 : ℝ) \ {x}) := by
      intro t ht
      have ht0 : 0 < t := ht.1
      have hQt : ContinuousAt (fun s => ∫ u in (0 : ℝ)..s, thermalQ ha z x u) t := by
        have hI : IntegrableOn (thermalQ ha z x) (uIcc 0 (t + 1)) volume := by
          rw [uIcc_of_le (by linarith)]
          exact (hQcont.mono Icc_subset_Ici_self).integrableOn_Icc
        have hc := intervalIntegral.continuousOn_primitive_interval hI
        rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ t + 1)] at hc
        exact hc.continuousAt (Icc_mem_nhds ht0 (by linarith))
      refine (hQt.sub ?_).continuousWithinAt
      rcases lt_or_gt_of_ne (show t ≠ x from ht.2) with hlt | hgt
      · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
        filter_upwards [Iio_mem_nhds hlt] with s hs
        rw [ite_eq_right (not_lt.mpr (le_of_lt (show s < x from hs)))]
      · refine (continuousAt_const (y := (1 : ℂ))).congr ?_
        filter_upwards [Ioi_mem_nhds hgt] with s hs
        rw [ite_eq_left (show x < s from hs)]
    exact ⟨Ioi (0 : ℝ) \ {x}, hopen.mem_nhds ⟨hy, hyx⟩,
      hcontOn.aestronglyMeasurable hopen.measurableSet⟩
  have hd := intervalIntegral.integral_hasDerivAt_right hInt hmeas hHcont
  have hev : (fun t => thermalG ha z x 0 + ∫ u in (0 : ℝ)..t, thermalGDExact ha z x u) =ᶠ[𝓝 y]
      thermalG ha z x := by
    filter_upwards [Ioi_mem_nhds hy] with t ht
    rw [← thermalG_ftc_exact ha h hx le_rfl (le_of_lt ht)]; ring
  exact ((hd.const_add (thermalG ha z x 0)).congr_of_eventuallyEq hev.symm)

/-- **Classical differentiability of `y ↦ y Γ_z^{phys}(x, y)`** for `y > 0`, `y ≠ x`. -/
theorem hasDerivAt_y_mul_thermalPhys_exact (ha : 0 < a) {z : ℂ} (h : (thermalData ha).Good z)
    {x : ℝ} (hx : 0 ≤ x) {y : ℝ} (hy : 0 < y) (hyx : y ≠ x) :
    HasDerivAt (fun t : ℝ => (t : ℂ) * thermalPhys ha z x t)
      (thermalPhys ha z x y + (y : ℂ) * thermalPhysDExact ha z x y) y := by
  have hG := hasDerivAt_thermalG_exact ha h hx hy hyx
  have hE : HasDerivAt (fun t : ℝ => Real.exp (-(a * t ^ 2) / 4))
      (-(a * y / 2) * Real.exp (-(a * y ^ 2) / 4)) y := by
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
    have harg : HasDerivAt (fun t : ℝ => -(a * t ^ 2) / 4) (-(a * (2 * y)) / 4) y :=
      ((hsq.const_mul a).neg).div_const 4
    refine harg.exp.congr_deriv ?_; ring
  have hP : HasDerivAt (thermalPhys ha z x) (thermalPhysDExact ha z x y) y := by
    have h1 := ((hE.ofReal_comp).mul hG).const_mul (Real.exp (a * x ^ 2 / 4) : ℂ)
    have heq : (fun t : ℝ => (Real.exp (a * x ^ 2 / 4) : ℂ) *
        ((fun t => (Real.exp (-(a * t ^ 2) / 4) : ℂ)) * thermalG ha z x) t) =
        thermalPhys ha z x := by
      funext t; simp only [Pi.mul_apply, thermalPhys]; ring
    rw [heq] at h1
    refine h1.congr_deriv ?_
    unfold thermalPhysDExact; push_cast; ring
  have hid : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 y := (hasDerivAt_id y).ofReal_comp
  refine (hid.mul hP).congr_deriv ?_
  ring

/-- **Exact classical formula** for `frameKernelExact` at every `y > 0`, `y ≠ x`:
`𝓕_z^{exact}(x, y) = ((1 - ν)z - μ) Γ_z^{phys}(x, y) - (1 - ν)a ∂_y(y Γ_z^{phys}(x, y))`. -/
theorem frameKernelExact_eq_deriv (ha : 0 < a) (ν μ : ℝ) {z : ℂ} (h : (thermalData ha).Good z)
    {x : ℝ} (hx : 0 ≤ x) {y : ℝ} (hy : 0 < y) (hyx : y ≠ x) :
    frameKernelExact ha ν μ z x y =
      ((1 - ν) * z - μ) * thermalPhys ha z x y -
        (((1 - ν) * a : ℝ) : ℂ) * deriv (fun t : ℝ => (t : ℂ) * thermalPhys ha z x t) y := by
  rw [(hasDerivAt_y_mul_thermalPhys_exact ha h hx hy hyx).deriv]
  rfl

/-- **Exact frame identity** for `frameKernelExact` on `ouDomain ha`. -/
theorem frame_identity_exact (ha : 0 < a) (ν μ : ℝ) {z : ℂ} (h : (thermalData ha).Good z)
    {x : ℝ} (hx : 0 ≤ x) (Y : ouDomain ha) :
    ouRep ha (frameOp ha z h.ne_zero ν μ (Y : 𝓗)) x =
      (ν : ℂ) * ouRep ha (Y : 𝓗) x +
        ∫ y in Ioi 0, frameKernelExact ha ν μ z x y * ouRep ha (Y : 𝓗) y := by
  have hid := frame_identity ha h hx Y ν μ
  have hint : ∫ y in Ioi 0, frameKernel ha ν μ z x y * ouRep ha (Y : 𝓗) y =
      ∫ y in Ioi 0, frameKernelExact ha ν μ z x y * ouRep ha (Y : 𝓗) y := by
    refine setIntegral_congr_ae measurableSet_Ioi ?_
    have hae := frameKernel_ae_eq_exact ha ν μ h hx
    rw [ae_restrict_iff' measurableSet_Ioi] at hae
    filter_upwards [hae] with y hy hy0
    rw [hy hy0]
  rw [← hint]
  exact hid

/-- **Uniqueness of the frame kernel**: if `F : ℝ → ℂ` satisfies `F · / √m ∈ L²(0, ∞)` (i.e.
`F / m ∈ L²(m)`) and realizes the same frame identity as `frameKernelExact` for all
`Y ∈ ouDomain ha`, then `F = frameKernelExact` a.e. on `(0, ∞)`. -/
theorem frameKernelExact_unique (ha : 0 < a) {ν μ : ℝ} {z : ℂ} (_h : (thermalData ha).Good z)
    {x : ℝ} (_hx : 0 ≤ x) {F : ℝ → ℂ}
    (hFm : MemLp (fun y => conj (F y * (((ouW a y)⁻¹ : ℝ) : ℂ))) 2 (ouMeasure a))
    (hFm_ex : MemLp (fun y => conj (frameKernelExact ha ν μ z x y * (((ouW a y)⁻¹ : ℝ) : ℂ))) 2
      (ouMeasure a))
    (hid : ∀ Y : ouDomain ha,
      ∫ y in Ioi 0, F y * ouRep ha (Y : 𝓗) y =
        ∫ y in Ioi 0, frameKernelExact ha ν μ z x y * ouRep ha (Y : 𝓗) y) :
    ∀ᵐ y ∂(volume.restrict (Ioi 0)), F y = frameKernelExact ha ν μ z x y := by
  let u1 : 𝓗 := hFm.toLp _
  let u2 : 𝓗 := hFm_ex.toLp _
  have hinner : ∀ n : ℕ, inner ℂ u1 (hermiteBasis ha n) = inner ℂ u2 (hermiteBasis ha n) := by
    intro n
    let Y : ouDomain ha := ⟨hermiteBasis ha n, hermiteBasis_mem_ouDomain ha n⟩
    have hconv : ∀ (G : ℝ → ℂ) (hG : MemLp (fun y => conj (G y * (((ouW a y)⁻¹ : ℝ) : ℂ))) 2
        (ouMeasure a)),
        inner ℂ (hG.toLp _) (Y : 𝓗) = ∫ y in Ioi 0, G y * ouRep ha (Y : 𝓗) y := by
      intro G hG
      rw [inner_eq_of_ae hG.coeFn_toLp (ouRep_spec ha (mem_formDomain_of_ouDomain ha Y)).2.1,
        integral_ouMeasure_complex]
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
      simp only [Complex.conj_conj]
      have hpos := (ouW_pos a y).ne'
      have e : (ouW a y : ℂ) * (((ouW a y)⁻¹ : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ hpos, Complex.ofReal_one]
      linear_combination (G y * ouRep ha (Y : 𝓗) y) * e
    rw [hconv F hFm, hconv (frameKernelExact ha ν μ z x) hFm_ex]
    exact hid Y
  have hu : u1 = u2 := by
    apply (hermiteBasis ha).repr.injective
    refine lp.ext (funext fun n => ?_)
    rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply]
    have h := congr_arg conj (hinner n)
    rwa [inner_conj_symm, inner_conj_symm] at h
  have hae : (fun y => conj (F y * (((ouW a y)⁻¹ : ℝ) : ℂ))) =ᵐ[ouMeasure a]
      fun y => conj (frameKernelExact ha ν μ z x y * (((ouW a y)⁻¹ : ℝ) : ℂ)) := by
    have hu' : (hFm.toLp _ : 𝓗) = hFm_ex.toLp _ := hu
    filter_upwards [hFm.coeFn_toLp, hFm_ex.coeFn_toLp] with y h1 h2
    rw [← h1, ← h2, hu']
  filter_upwards [(ouMeasure_ac a).ae_le hae, ae_restrict_mem measurableSet_Ioi] with y hy _
  have h1 := congr_arg conj hy
  simp only [Complex.conj_conj] at h1
  have hne : (((ouW a y)⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (ouW_pos a y).ne')
  exact mul_right_cancel₀ hne h1

/-! ### Section 5: Pointwise derivative bound `interframev4:derivative` -/

/-- **Equation `interframev4:derivative`** (paper line 12325), pointwise for ALL `x ≥ 0, y ≥ 0`:
for `a ≥ 1`, `z ∈ Good`, `R = |z| ≥ 4225 a²`,
`|∂_y^{exact} Ĝ_z(x, y)| ≤ 1155 (1 + a(1 + y)/√R) e^{-(√R/65)|x - y|}`. -/
theorem thermalGDExact_pointwise (ha1 : 1 ≤ a) {z : ℂ}
    (h : (thermalData (lt_of_lt_of_le zero_lt_one ha1)).Good z)
    (hR : 4225 * a ^ 2 ≤ ‖z‖) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ‖thermalGDExact (lt_of_lt_of_le zero_lt_one ha1) z x y‖ ≤
      1155 * (1 + a * (1 + y) / √‖z‖) * Real.exp (-(√‖z‖ / 65 * |x - y|)) := by
  have ha : 0 < a := lt_of_lt_of_le zero_lt_one ha1
  set R := ‖z‖ with hRdef
  have hR4225 : 4225 ≤ R := by nlinarith
  have hRpos : 0 < R := by linarith
  have hsR : 65 ≤ √R := by
    rw [show (65 : ℝ) = √4225 by rw [show (4225 : ℝ) = 65 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hR4225
  have hsRpos : 0 < √R := by linarith
  set H := thermalGDExact ha z x with hHdef
  set G := thermalG ha z x with hGdef
  set q := thermalQ ha z x with hqdef
  set hstep : ℝ := 1 / (√R + a * (1 + y)) with hhdef
  have hden_pos : 0 < √R + a * (1 + y) := by positivity
  have hh_pos : 0 < hstep := by positivity
  have hh_le_inv : hstep ≤ 1 / √R := by
    rw [hhdef]; exact one_div_le_one_div_of_le hsRpos (by linarith [mul_nonneg ha.le (by linarith : (0 : ℝ) ≤ 1 + y)])
  have hh_le_one : hstep ≤ 1 := hh_le_inv.trans (by rw [div_le_one hsRpos]; linarith)
  have hh_mul_sR : √R * hstep ≤ 1 := by
    calc √R * hstep ≤ √R * (1 / √R) := mul_le_mul_of_nonneg_left hh_le_inv hsRpos.le
      _ = 1 := by field_simp
  -- Uniform bound on `|G(t)|` for `t ∈ [y, y + hstep]`
  set MG : ℝ := 384 / √R * Real.exp (-(√R / 65 * |x - y|)) with hMGdef
  have hMG0 : 0 ≤ MG := by positivity
  have hexp_1_65 : Real.exp (1 / 65) ≤ 3 := by
    calc Real.exp (1 / 65) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
      _ ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
  have hG_unif : ∀ t ∈ Icc y (y + hstep), ‖G t‖ ≤ MG := by
    intro t ht
    have ht0 : 0 ≤ t := hy.trans ht.1
    have h1 := norm_thermalG_le ha h hx ht0
    have htri : |x - y| ≤ |x - t| + hstep := by
      have hty : |t - y| ≤ hstep := by
        rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2]
      calc |x - y| = |(x - t) + (t - y)| := by ring_nf
        _ ≤ |x - t| + |t - y| := abs_add_le _ _
        _ ≤ |x - t| + hstep := by linarith
    have hexp : Real.exp (-(√R / 65 * |x - t|)) ≤
        3 * Real.exp (-(√R / 65 * |x - y|)) := by
      calc Real.exp (-(√R / 65 * |x - t|))
          ≤ Real.exp (1 / 65) * Real.exp (-(√R / 65 * |x - y|)) := by
            rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
            have := mul_le_mul_of_nonneg_left htri (by positivity : (0 : ℝ) ≤ √R / 65)
            nlinarith
        _ ≤ 3 * Real.exp (-(√R / 65 * |x - y|)) :=
            mul_le_mul_of_nonneg_right hexp_1_65 (Real.exp_pos _).le
    calc ‖G t‖ ≤ 128 / √R * Real.exp (-(√R / 65 * |x - t|)) := h1
      _ ≤ 128 / √R * (3 * Real.exp (-(√R / 65 * |x - y|))) := by gcongr
      _ = MG := by simp only [hMGdef]; ring
  -- Uniform bound on `|q(t)|` for `t ∈ [y, y + hstep]`
  have hq_unif : ∀ t ∈ Icc y (y + hstep), ‖q t‖ ≤ (√R + a * (1 + y)) ^ 2 * MG := by
    intro t ht
    have ht0 : 0 ≤ t := hy.trans ht.1
    have ht1 : t ≤ 1 + y := by linarith [ht.2]
    have htsq : t ^ 2 ≤ (1 + y) ^ 2 := pow_le_pow_left₀ ht0 ht1 2
    have hcoeff : ‖z + (((a ^ 2 * t ^ 2 / 4 - a / 2 : ℝ) : ℂ))‖ ≤ (√R + a * (1 + y)) ^ 2 := by
      have h1 : ‖z + (((a ^ 2 * t ^ 2 / 4 - a / 2 : ℝ) : ℂ))‖ ≤
          R + |a ^ 2 * t ^ 2 / 4 - a / 2| := by
        calc _ ≤ ‖z‖ + ‖(((a ^ 2 * t ^ 2 / 4 - a / 2 : ℝ) : ℂ))‖ := norm_add_le _ _
          _ = R + |a ^ 2 * t ^ 2 / 4 - a / 2| := by rw [Complex.norm_real, Real.norm_eq_abs]
      have h2 : |a ^ 2 * t ^ 2 / 4 - a / 2| ≤ a ^ 2 * t ^ 2 / 4 + a / 2 := by
        calc |a ^ 2 * t ^ 2 / 4 - a / 2| ≤ |a ^ 2 * t ^ 2 / 4| + |a / 2| := abs_sub _ _
          _ = a ^ 2 * t ^ 2 / 4 + a / 2 := by
              rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      have hsq : (√R + a * (1 + y)) ^ 2 = R + 2 * √R * a * (1 + y) + a ^ 2 * (1 + y) ^ 2 := by
        rw [add_sq, Real.sq_sqrt hRpos.le]; ring
      rw [hsq]
      have h3 : a / 2 ≤ 2 * √R * a * (1 + y) := by
        have h1 : 1 ≤ √R * (1 + y) := by nlinarith
        nlinarith
      have h4 : a ^ 2 * t ^ 2 / 4 ≤ a ^ 2 * (1 + y) ^ 2 := by nlinarith [sq_nonneg a]
      linarith
    calc ‖q t‖ = ‖z + (((a ^ 2 * t ^ 2 / 4 - a / 2 : ℝ) : ℂ))‖ * ‖G t‖ := norm_mul _ _
      _ ≤ (√R + a * (1 + y)) ^ 2 * MG := mul_le_mul hcoeff (hG_unif t ht) (norm_nonneg _) (by positivity)
  -- Integral identity: `G(y + hstep) - G(y) = hstep * H(y) + I_q - I_jump`
  have hQcont : ContinuousOn q (Icc 0 (y + hstep)) :=
    (continuousOn_thermalQ ha h hx).mono Icc_subset_Ici_self
  have hHdiff : ∀ u ∈ Icc y (y + hstep),
      H u - H y = (∫ t in y..u, q t) -
        ((if x < u then (1 : ℂ) else 0) - (if x < y then (1 : ℂ) else 0)) := by
    intro u hu
    have h0y : IntervalIntegrable q volume 0 y := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hy]
      exact (hQcont.mono (Icc_subset_Icc_right (by linarith))).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hyu : IntervalIntegrable q volume y u := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hu.1]
      exact (hQcont.mono (Icc_subset_Icc hy hu.2)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hadd := intervalIntegral.integral_add_adjacent_intervals h0y hyu
    simp only [H, thermalGDExact]
    linear_combination -hadd
  let Iq : ℝ → ℂ := fun u => ∫ t in y..u, q t
  let Ij : ℝ → ℂ := fun u => (if x < u then (1 : ℂ) else 0) - (if x < y then (1 : ℂ) else 0)
  have hIq_cont : ContinuousOn Iq (Icc y (y + hstep)) := by
    have hI : IntegrableOn q (uIcc y (y + hstep)) volume := by
      rw [uIcc_of_le (by linarith)]
      exact (hQcont.mono (Icc_subset_Icc_left hy)).integrableOn_Icc
    have hc := intervalIntegral.continuousOn_primitive_interval hI
    rwa [uIcc_of_le (by linarith : y ≤ y + hstep)] at hc
  have hIq_int : IntervalIntegrable Iq volume y (y + hstep) := by
    refine ContinuousOn.intervalIntegrable ?_
    rwa [uIcc_of_le (by linarith : y ≤ y + hstep)]
  have hIj_int : IntervalIntegrable Ij volume y (y + hstep) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    have hEq : (fun u => if x < u then (1 : ℂ) else 0) = (Ioi x).indicator (fun _ => (1 : ℂ)) := by
      funext u; simp [Set.indicator]
    have h1 : IntegrableOn (fun u => if x < u then (1 : ℂ) else 0) (Ioc y (y + hstep)) := by
      rw [hEq]
      exact (integrableOn_const (C := (1 : ℂ)) (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Ioi
    exact h1.sub (integrableOn_const (hs := measure_Ioc_lt_top.ne))
  have hftc := thermalG_ftc_exact ha h hx hy (by linarith : y ≤ y + hstep)
  have hsplit : G (y + hstep) - G y =
      (hstep : ℂ) * H y + (∫ u in y..(y + hstep), Iq u) - ∫ u in y..(y + hstep), Ij u := by
    have hconst : ∫ _u in y..(y + hstep), H y = (hstep : ℂ) * H y := by
      rw [intervalIntegral.integral_const, show y + hstep - y = hstep by ring, Complex.real_smul]
    have hEq : ∫ u in y..(y + hstep), H u =
        ∫ u in y..(y + hstep), (H y + Iq u - Ij u) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le (by linarith : y ≤ y + hstep)] at hu
      have := hHdiff u hu
      linear_combination this
    rw [hftc, hEq, intervalIntegral.integral_sub (intervalIntegrable_const.add hIq_int) hIj_int,
      intervalIntegral.integral_add intervalIntegrable_const hIq_int, hconst]
  -- Bound the three terms
  have hT1 : ‖G (y + hstep) - G y‖ ≤ 2 * MG :=
    (norm_sub_le _ _).trans (by
      linarith [hG_unif (y + hstep) ⟨by linarith, le_rfl⟩, hG_unif y ⟨le_rfl, by linarith⟩])
  have hT2 : ‖∫ u in y..(y + hstep), Iq u‖ ≤ MG := by
    have hIq_le : ∀ u ∈ Icc y (y + hstep), ‖Iq u‖ ≤ (√R + a * (1 + y)) * MG := by
      intro u hu
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := u)
        (C := (√R + a * (1 + y)) ^ 2 * MG) fun t ht => by
        rw [uIoc_of_le hu.1] at ht
        exact hq_unif t ⟨ht.1.le, ht.2.trans hu.2⟩
      have hub : |u - y| ≤ hstep := by
        rw [abs_of_nonneg (sub_nonneg.mpr hu.1)]; linarith [hu.2]
      calc ‖Iq u‖ ≤ (√R + a * (1 + y)) ^ 2 * MG * |u - y| := hb
        _ ≤ (√R + a * (1 + y)) ^ 2 * MG * hstep := by gcongr
        _ = (√R + a * (1 + y)) * MG := by rw [hhdef]; field_simp
    have hb2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := y + hstep)
      (C := (√R + a * (1 + y)) * MG) fun u hu => by
      rw [uIoc_of_le (by linarith)] at hu
      exact hIq_le u ⟨hu.1.le, hu.2⟩
    rw [show y + hstep - y = hstep by ring, abs_of_pos hh_pos] at hb2
    calc ‖∫ u in y..(y + hstep), Iq u‖ ≤ (√R + a * (1 + y)) * MG * hstep := hb2
      _ = MG := by rw [hhdef]; field_simp
  have hT3 : ‖∫ u in y..(y + hstep), Ij u‖ ≤
      hstep * (3 * Real.exp (-(√R / 65 * |x - y|))) := by
    by_cases hcross : y ≤ x ∧ x < y + hstep
    · have hIj_le : ∀ u ∈ Ioc y (y + hstep), ‖Ij u‖ ≤ 1 := by
        intro u _
        simp only [Ij]
        split_ifs <;> norm_num
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := y + hstep)
        (C := 1) fun u hu => by
        rw [uIoc_of_le (by linarith)] at hu
        exact hIj_le u hu
      rw [show y + hstep - y = hstep by ring, abs_of_pos hh_pos, one_mul] at hb
      have hxy : |x - y| ≤ hstep := by
        rw [abs_of_nonneg (sub_nonneg.mpr hcross.1)]; linarith [hcross.2]
      have h1_le : 1 ≤ 3 * Real.exp (-(√R / 65 * |x - y|)) := by
        have hstep1 : √R / 65 * |x - y| ≤ 1 / 65 := by
          have := mul_le_mul_of_nonneg_left hxy (by positivity : (0 : ℝ) ≤ √R / 65)
          nlinarith
        have h1 : Real.exp (√R / 65 * |x - y|) ≤ 3 :=
          (Real.exp_le_exp.mpr hstep1).trans hexp_1_65
        calc (1 : ℝ) = Real.exp (√R / 65 * |x - y|) * Real.exp (-(√R / 65 * |x - y|)) := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          _ ≤ 3 * Real.exp (-(√R / 65 * |x - y|)) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      calc ‖∫ u in y..(y + hstep), Ij u‖ ≤ hstep := hb
        _ = hstep * 1 := (mul_one _).symm
        _ ≤ hstep * (3 * Real.exp (-(√R / 65 * |x - y|))) :=
            mul_le_mul_of_nonneg_left h1_le hh_pos.le
    · have hzero : ∫ u in y..(y + hstep), Ij u = 0 := by
        rw [intervalIntegral.integral_of_le (by linarith)]
        refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
        simp only [Ij]
        by_cases hxy : x < y
        · have hxu : x < u := lt_trans hxy hu.1
          simp [hxy, hxu]
        · have hyx' : y ≤ x := not_lt.mp hxy
          have hux : ¬(x < u) := by
            have : y + hstep ≤ x := by
              by_contra hlt; exact hcross ⟨hyx', not_le.mp hlt⟩
            linarith [hu.2]
          simp [hxy, hux]
      rw [hzero, norm_zero]
      positivity
  -- Combine all three terms and divide by `hstep`
  have hmul : hstep * ‖H y‖ ≤ 3 * MG + hstep * (3 * Real.exp (-(√R / 65 * |x - y|))) := by
    have heq : (hstep : ℂ) * H y =
        (G (y + hstep) - G y) - (∫ u in y..(y + hstep), Iq u) + ∫ u in y..(y + hstep), Ij u := by
      linear_combination -hsplit
    have hnorm : hstep * ‖H y‖ = ‖(hstep : ℂ) * H y‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh_pos]
    rw [hnorm, heq]
    calc ‖(G (y + hstep) - G y) - (∫ u in y..(y + hstep), Iq u) + ∫ u in y..(y + hstep), Ij u‖
        ≤ ‖(G (y + hstep) - G y) - (∫ u in y..(y + hstep), Iq u)‖ +
            ‖∫ u in y..(y + hstep), Ij u‖ := norm_add_le _ _
      _ ≤ ‖G (y + hstep) - G y‖ + ‖∫ u in y..(y + hstep), Iq u‖ +
            ‖∫ u in y..(y + hstep), Ij u‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ 2 * MG + MG + hstep * (3 * Real.exp (-(√R / 65 * |x - y|))) := by linarith
      _ = 3 * MG + hstep * (3 * Real.exp (-(√R / 65 * |x - y|))) := by ring
  have hdiv : ‖H y‖ ≤ (3 * MG) / hstep + 3 * Real.exp (-(√R / 65 * |x - y|)) := by
    rw [← le_div_iff₀' hh_pos] at hmul
    refine hmul.trans (le_of_eq ?_)
    field_simp
  have hterm1 : (3 * MG) / hstep =
      1152 * (1 + a * (1 + y) / √R) * Real.exp (-(√R / 65 * |x - y|)) := by
    rw [hMGdef, hhdef]
    field_simp
    ring
  have hterm2 : 3 * Real.exp (-(√R / 65 * |x - y|)) ≤
      3 * (1 + a * (1 + y) / √R) * Real.exp (-(√R / 65 * |x - y|)) := by
    have h1 : (1 : ℝ) ≤ 1 + a * (1 + y) / √R := by
      have : 0 ≤ a * (1 + y) / √R := by positivity
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(√R / 65 * |x - y|))).le
    linarith
  calc ‖H y‖ ≤ (3 * MG) / hstep + 3 * Real.exp (-(√R / 65 * |x - y|)) := hdiv
    _ ≤ 1152 * (1 + a * (1 + y) / √R) * Real.exp (-(√R / 65 * |x - y|)) +
          3 * (1 + a * (1 + y) / √R) * Real.exp (-(√R / 65 * |x - y|)) := by
        rw [hterm1]; linarith
    _ = 1155 * (1 + a * (1 + y) / √R) * Real.exp (-(√R / 65 * |x - y|)) := by ring

/-! ### Section 6: Pointwise global, compact, and weighted bounds for `frameKernelExact` -/

/-- Exact algebra: `e^{ax²/4} e^{-ay²/4} = √(m(y)/m(x))`. -/
lemma exp_ratio_eq_sqrt_ouW (a x y : ℝ) :
    Real.exp (a * x ^ 2 / 4) * Real.exp (-(a * y ^ 2) / 4) = √(ouW a y / ouW a x) := by
  rw [ouW, ouW, ← Real.exp_sub, ← Real.exp_add, Real.sqrt_eq_rpow, ← Real.exp_mul]
  congr 1; ring

/-- Exact expanded form of `frameKernelExact` in terms of `thermalG` and `thermalGDExact`. -/
lemma frameKernelExact_eq_expanded (ha : 0 < a) (ν μ : ℝ) (z : ℂ) (x y : ℝ) :
    frameKernelExact ha ν μ z x y =
      ((Real.exp (a * x ^ 2 / 4) * Real.exp (-(a * y ^ 2) / 4) : ℝ) : ℂ) *
        ((((1 - ν) * z - μ - (((1 - ν) * a : ℝ) : ℂ) +
            (((1 - ν) * a ^ 2 * y ^ 2 / 2 : ℝ) : ℂ)) * thermalG ha z x y) -
          (((1 - ν) * a * y : ℝ) : ℂ) * thermalGDExact ha z x y) := by
  unfold frameKernelExact thermalPhys thermalPhysDExact
  push_cast; ring

/-- **Equation `interframev4:globalkernel`** (paper line 12287), pointwise for ALL `x ≥ 0, y ≥ 0`:
`|𝓕_z^{exact}(x, y)| ≤ 150 √R (1 + y)² √(m(y)/m(x)) e^{-(√R/65)|x - y|}`. -/
theorem frameKernelExact_global_pointwise (ha1 : 1 ≤ a) {ν μ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hμ0 : 0 ≤ μ) (hμa : μ ≤ a)
    {z : ℂ} (h : (thermalData (lt_of_lt_of_le zero_lt_one ha1)).Good z)
    (hR : 4225 * a ^ 2 ≤ ‖z‖) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ‖frameKernelExact (lt_of_lt_of_le zero_lt_one ha1) ν μ z x y‖ ≤
      150 * √‖z‖ * (1 + y) ^ 2 * √(ouW a y / ouW a x) *
        Real.exp (-(√‖z‖ / 65 * |x - y|)) := by
  have ha : 0 < a := lt_of_lt_of_le zero_lt_one ha1
  set R := ‖z‖ with hRdef
  have hR4225 : 4225 ≤ R := by nlinarith
  have hRpos : 0 < R := by linarith
  have hsRpos : 0 < √R := Real.sqrt_pos.mpr hRpos
  have h65a : 65 * a ≤ √R := by
    have := Real.sqrt_le_sqrt hR
    rwa [show 4225 * a ^ 2 = (65 * a) ^ 2 by ring, Real.sqrt_sq (by positivity)] at this
  have h1ν0 : 0 ≤ 1 - ν := by linarith
  have h1ν : 1 - ν ≤ 1 / 2 := by linarith
  have hG : ‖thermalG ha z x y‖ ≤ 128 / √R * Real.exp (-(√R / 65 * |x - y|)) :=
    norm_thermalG_le ha h hx hy
  have hH : ‖thermalGDExact ha z x y‖ ≤
      1155 * (1 + a * (1 + y) / √R) * Real.exp (-(√R / 65 * |x - y|)) :=
    thermalGDExact_pointwise ha1 h hR hx hy
  -- Bound the coefficient of `thermalG`
  have hcG : ‖(1 - (ν : ℂ)) * z - (μ : ℂ) - (((1 - ν) * a : ℝ) : ℂ) +
      (((1 - ν) * a ^ 2 * y ^ 2 / 2 : ℝ) : ℂ)‖ ≤ R * (1 + y) ^ 2 := by
    have h1 : ‖(1 - (ν : ℂ)) * z‖ = (1 - ν) * R := by
      rw [norm_mul, show (1 - (ν : ℂ)) = ((1 - ν : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg h1ν0]
    have h2 : ‖(μ : ℂ)‖ = μ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ0]
    have h3 : ‖(((1 - ν) * a : ℝ) : ℂ)‖ = (1 - ν) * a := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h4 : ‖(((1 - ν) * a ^ 2 * y ^ 2 / 2 : ℝ) : ℂ)‖ = (1 - ν) * a ^ 2 * y ^ 2 / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have htri : ‖(1 - (ν : ℂ)) * z - (μ : ℂ) - (((1 - ν) * a : ℝ) : ℂ) +
        (((1 - ν) * a ^ 2 * y ^ 2 / 2 : ℝ) : ℂ)‖ ≤
        (1 - ν) * R + μ + (1 - ν) * a + (1 - ν) * a ^ 2 * y ^ 2 / 2 := by
      calc _ ≤ ‖(1 - (ν : ℂ)) * z - (μ : ℂ) - (((1 - ν) * a : ℝ) : ℂ)‖ +
              ‖(((1 - ν) * a ^ 2 * y ^ 2 / 2 : ℝ) : ℂ)‖ := norm_add_le _ _
        _ ≤ ‖(1 - (ν : ℂ)) * z - (μ : ℂ)‖ + ‖(((1 - ν) * a : ℝ) : ℂ)‖ +
              ‖(((1 - ν) * a ^ 2 * y ^ 2 / 2 : ℝ) : ℂ)‖ := by gcongr; exact norm_sub_le _ _
        _ ≤ ‖(1 - (ν : ℂ)) * z‖ + ‖(μ : ℂ)‖ + ‖(((1 - ν) * a : ℝ) : ℂ)‖ +
              ‖(((1 - ν) * a ^ 2 * y ^ 2 / 2 : ℝ) : ℂ)‖ := by gcongr; exact norm_sub_le _ _
        _ = _ := by rw [h1, h2, h3, h4]
    have hy2 : y ^ 2 ≤ (1 + y) ^ 2 := by nlinarith
    have haR : a ≤ R / 4225 := by nlinarith
    have ha2R : a ^ 2 ≤ R / 4225 := by linarith
    have hterm1 : (1 - ν) * R + μ + (1 - ν) * a ≤ R := by nlinarith
    have hterm2 : (1 - ν) * a ^ 2 * y ^ 2 / 2 ≤ R * (y ^ 2 + 2 * y) := by
      have h1 : (1 - ν) * a ^ 2 / 2 ≤ R := by nlinarith
      have h2 : (1 - ν) * a ^ 2 * y ^ 2 / 2 ≤ R * y ^ 2 := by nlinarith [sq_nonneg y]
      nlinarith
    nlinarith
  have hTerm1 : ‖((1 - (ν : ℂ)) * z - (μ : ℂ) - (((1 - ν) * a : ℝ) : ℂ) +
      (((1 - ν) * a ^ 2 * y ^ 2 / 2 : ℝ) : ℂ)) * thermalG ha z x y‖ ≤
      128 * √R * (1 + y) ^ 2 * Real.exp (-(√R / 65 * |x - y|)) := by
    rw [norm_mul]
    calc _ ≤ (R * (1 + y) ^ 2) * (128 / √R * Real.exp (-(√R / 65 * |x - y|))) :=
          mul_le_mul hcG hG (norm_nonneg _) (by positivity)
      _ = 128 * (R / √R) * (1 + y) ^ 2 * Real.exp (-(√R / 65 * |x - y|)) := by ring
      _ = 128 * √R * (1 + y) ^ 2 * Real.exp (-(√R / 65 * |x - y|)) := by
          rw [Real.div_sqrt]
  -- Bound the second term `(1 - ν) a y * H(y)`
  have hTerm2 : ‖(((1 - ν) * a * y : ℝ) : ℂ) * thermalGDExact ha z x y‖ ≤
      22 * √R * (1 + y) ^ 2 * Real.exp (-(√R / 65 * |x - y|)) := by
    have h1νay : 0 ≤ (1 - ν) * a * y := mul_nonneg (mul_nonneg h1ν0 ha.le) hy
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1νay]
    have ha_div : a / √R ≤ 1 / 65 := by
      rw [div_le_div_iff₀ hsRpos (by norm_num)]; linarith
    have h1a : 1 + a * (1 + y) / √R ≤ 2 * (1 + y) := by
      have h1 : a * (1 + y) / √R ≤ (1 / 65) * (1 + y) := by
        rw [show a * (1 + y) / √R = (a / √R) * (1 + y) by ring]
        exact mul_le_mul_of_nonneg_right ha_div (by linarith)
      linarith
    have hcoeff : (1 - ν) * a * y * (1155 * (1 + a * (1 + y) / √R)) ≤
        22 * √R * (1 + y) ^ 2 := by
      have h1 : (1 - ν) * a * y ≤ (1 / 2) * (√R / 65) * (1 + y) := by
        have ha_le : a ≤ √R / 65 := by linarith
        have h1a' : (1 - ν) * a ≤ (1 / 2) * (√R / 65) :=
          mul_le_mul h1ν ha_le ha.le (by norm_num)
        exact mul_le_mul h1a' (by linarith) hy (by positivity)
      have hpos1 : 0 ≤ 1155 * (1 + a * (1 + y) / √R) :=
        mul_nonneg (by norm_num) (by linarith [div_nonneg (mul_nonneg ha.le (by linarith : (0 : ℝ) ≤ 1 + y)) hsRpos.le])
      have hpos2 : 0 ≤ (1 / 2) * (√R / 65) * (1 + y) := by positivity
      calc (1 - ν) * a * y * (1155 * (1 + a * (1 + y) / √R))
          ≤ ((1 / 2) * (√R / 65) * (1 + y)) * (1155 * (2 * (1 + y))) :=
            mul_le_mul h1 (mul_le_mul_of_nonneg_left h1a (by norm_num)) hpos1 hpos2
        _ = (1155 / 65) * (√R * (1 + y) ^ 2) := by ring
        _ ≤ 22 * (√R * (1 + y) ^ 2) :=
            mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hsRpos.le (sq_nonneg _))
        _ = 22 * √R * (1 + y) ^ 2 := by ring
    calc (1 - ν) * a * y * ‖thermalGDExact ha z x y‖
        ≤ (1 - ν) * a * y * (1155 * (1 + a * (1 + y) / √R) * Real.exp (-(√R / 65 * |x - y|))) :=
          mul_le_mul_of_nonneg_left hH h1νay
      _ = ((1 - ν) * a * y * (1155 * (1 + a * (1 + y) / √R))) * Real.exp (-(√R / 65 * |x - y|)) := by ring
      _ ≤ (22 * √R * (1 + y) ^ 2) * Real.exp (-(√R / 65 * |x - y|)) :=
          mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le
  rw [frameKernelExact_eq_expanded, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity), exp_ratio_eq_sqrt_ouW]
  have hbr : ‖(((1 - (ν : ℂ)) * z - (μ : ℂ) - (((1 - ν) * a : ℝ) : ℂ) +
      (((1 - ν) * a ^ 2 * y ^ 2 / 2 : ℝ) : ℂ)) * thermalG ha z x y) -
      (((1 - ν) * a * y : ℝ) : ℂ) * thermalGDExact ha z x y‖ ≤
      150 * √R * (1 + y) ^ 2 * Real.exp (-(√R / 65 * |x - y|)) := by
    calc _ ≤ ‖((1 - (ν : ℂ)) * z - (μ : ℂ) - (((1 - ν) * a : ℝ) : ℂ) +
            (((1 - ν) * a ^ 2 * y ^ 2 / 2 : ℝ) : ℂ)) * thermalG ha z x y‖ +
            ‖(((1 - ν) * a * y : ℝ) : ℂ) * thermalGDExact ha z x y‖ := norm_sub_le _ _
      _ ≤ 128 * √R * (1 + y) ^ 2 * Real.exp (-(√R / 65 * |x - y|)) +
            22 * √R * (1 + y) ^ 2 * Real.exp (-(√R / 65 * |x - y|)) := add_le_add hTerm1 hTerm2
      _ = 150 * √R * (1 + y) ^ 2 * Real.exp (-(√R / 65 * |x - y|)) := by ring
  calc √(ouW a y / ouW a x) * _
      ≤ √(ouW a y / ouW a x) * (150 * √R * (1 + y) ^ 2 * Real.exp (-(√R / 65 * |x - y|))) :=
        mul_le_mul_of_nonneg_left hbr (Real.sqrt_nonneg _)
    _ = 150 * √R * (1 + y) ^ 2 * √(ouW a y / ouW a x) * Real.exp (-(√R / 65 * |x - y|)) := by ring

/-- **Equation `interframev4:compact` (pointwise half)** (paper line 12293):
for `B > 3/2`, `R ≥ 4225 B² a²`, `x ∈ [1/2, 3/2]`, and EVERY `y ∈ [0, B]`,
`|𝓕_z^{exact}(x, y)| ≤ 150 (1 + B)² √R e^{-(√R/130)|x - y|}`. -/
theorem frameKernelExact_compact_pointwise (ha1 : 1 ≤ a) {ν μ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hμ0 : 0 ≤ μ) (hμa : μ ≤ a)
    {z : ℂ} (h : (thermalData (lt_of_lt_of_le zero_lt_one ha1)).Good z)
    {B : ℝ} (hB : 3 / 2 < B) (hRB : 4225 * B ^ 2 * a ^ 2 ≤ ‖z‖)
    {x y : ℝ} (hx : x ∈ Icc (1 / 2 : ℝ) (3 / 2)) (hy : y ∈ Icc (0 : ℝ) B) :
    ‖frameKernelExact (lt_of_lt_of_le zero_lt_one ha1) ν μ z x y‖ ≤
      150 * (1 + B) ^ 2 * √‖z‖ * Real.exp (-(√‖z‖ / 130 * |x - y|)) := by
  have ha : 0 < a := lt_of_lt_of_le zero_lt_one ha1
  have hB1 : 1 ≤ B := by linarith
  have hB2 : 1 ≤ B ^ 2 := by nlinarith
  have hR : 4225 * a ^ 2 ≤ ‖z‖ := by nlinarith [sq_nonneg a]
  have hglob := frameKernelExact_global_pointwise ha1 hν1 hν2 hμ0 hμa h hR
    (x := x) (y := y) (by linarith [hx.1]) hy.1
  have haB : a * B ≤ √‖z‖ / 65 := by
    have h1 := Real.sqrt_le_sqrt hRB
    rw [show 4225 * B ^ 2 * a ^ 2 = (65 * (a * B)) ^ 2 by ring,
      Real.sqrt_sq (by positivity)] at h1
    linarith
  have habs : √(ouW a y / ouW a x) * Real.exp (-(√‖z‖ / 65 * |x - y|)) ≤
      Real.exp (-(√‖z‖ / 130 * |x - y|)) := by
    rw [← exp_ratio_eq_sqrt_ouW, ← Real.exp_add, ← Real.exp_add]
    have hg := gauss_absorb (x := x) (y := y) ha.le (by linarith [hx.1]) (by linarith [hx.2])
      hy.1 hy.2 haB
    apply Real.exp_le_exp.mpr
    linarith
  have hyB : (1 + y) ^ 2 ≤ (1 + B) ^ 2 :=
    pow_le_pow_left₀ (by linarith [hy.1]) (by linarith [hy.2]) 2
  calc ‖frameKernelExact ha ν μ z x y‖
      ≤ 150 * √‖z‖ * (1 + y) ^ 2 * (√(ouW a y / ouW a x) * Real.exp (-(√‖z‖ / 65 * |x - y|))) := by
        linarith [hglob]
    _ ≤ 150 * √‖z‖ * (1 + B) ^ 2 * Real.exp (-(√‖z‖ / 130 * |x - y|)) := by
        gcongr
    _ = 150 * (1 + B) ^ 2 * √‖z‖ * Real.exp (-(√‖z‖ / 130 * |x - y|)) := by ring

/-- `AEStronglyMeasurable` of `frameKernelExact` on `(0, ∞)`. -/
lemma aesm_frameKernelExact (ha : 0 < a) (ν μ : ℝ) {z : ℂ} (h : (thermalData ha).Good z)
    {x : ℝ} (hx : 0 ≤ x) :
    AEStronglyMeasurable (frameKernelExact ha ν μ z x) (volume.restrict (Ioi 0)) := by
  have hm := (aesm_frameQ (ν := ν) (μ := μ) ha (thermal_row_form ha h hx))
  have hF : AEStronglyMeasurable (frameKernel ha ν μ z x) (volume.restrict (Ioi 0)) := by
    have e : frameKernel ha ν μ z x = fun y =>
        (Real.exp (a * x ^ 2 / 4) : ℂ) * (ouW a y : ℂ) * frameQ ha ν μ z x y := by
      funext y; exact frameKernel_eq ha ν μ z x y
    rw [e]
    exact (Continuous.aestronglyMeasurable (continuous_const.mul
      (continuous_ofReal.comp (continuous_ouW a)))).mul hm
  exact hF.congr (frameKernel_ae_eq_exact ha ν μ h hx)

/-- **Equation `interframev4:compact` (integral half)** (paper line 12296):
for `B > 3/2`, `R ≥ 4225 B² a²`, `x ∈ [1/2, 3/2]`,
`∫_0^B |𝓕_z^{exact}(x, y)| dy ≤ 39000 (1 + B)²`. -/
theorem frameKernelExact_compact_integral (ha1 : 1 ≤ a) {ν μ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hμ0 : 0 ≤ μ) (hμa : μ ≤ a)
    {z : ℂ} (h : (thermalData (lt_of_lt_of_le zero_lt_one ha1)).Good z)
    {B : ℝ} (hB : 3 / 2 < B) (hRB : 4225 * B ^ 2 * a ^ 2 ≤ ‖z‖)
    {x : ℝ} (hx : x ∈ Icc (1 / 2 : ℝ) (3 / 2)) :
    IntegrableOn (fun y => ‖frameKernelExact (lt_of_lt_of_le zero_lt_one ha1) ν μ z x y‖) (Ioc 0 B) ∧
    ∫ y in Ioc 0 B, ‖frameKernelExact (lt_of_lt_of_le zero_lt_one ha1) ν μ z x y‖ ≤
      39000 * (1 + B) ^ 2 := by
  have ha : 0 < a := lt_of_lt_of_le zero_lt_one ha1
  have hRpos : 0 < ‖z‖ := h.pos
  have hsR : 0 < √‖z‖ := Real.sqrt_pos.mpr hRpos
  have hDom : IntegrableOn (fun y => 150 * (1 + B) ^ 2 * √‖z‖ *
      Real.exp (-(√‖z‖ / 130 * |x - y|))) (Ioc 0 B) :=
    ((by fun_prop : Continuous fun y =>
      Real.exp (-(√‖z‖ / 130 * |x - y|))).integrableOn_Ioc).const_mul _
  have hm : AEStronglyMeasurable (fun y => ‖frameKernelExact ha ν μ z x y‖)
      (volume.restrict (Ioc 0 B)) :=
    ((aesm_frameKernelExact ha ν μ h (by linarith [hx.1])).mono_measure
      (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)).norm
  have hpt : ∀ y ∈ Ioc (0 : ℝ) B, ‖frameKernelExact ha ν μ z x y‖ ≤
      150 * (1 + B) ^ 2 * √‖z‖ * Real.exp (-(√‖z‖ / 130 * |x - y|)) := fun y hy =>
    frameKernelExact_compact_pointwise ha1 hν1 hν2 hμ0 hμa h hB hRB hx ⟨hy.1.le, hy.2⟩
  have hI : IntegrableOn (fun y => ‖frameKernelExact ha ν μ z x y‖) (Ioc 0 B) :=
    Integrable.mono' hDom hm ((ae_restrict_iff' measurableSet_Ioc).mpr
      (Eventually.of_forall fun y hy => by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hpt y hy))
  refine ⟨hI, ?_⟩
  calc ∫ y in Ioc 0 B, ‖frameKernelExact ha ν μ z x y‖
      ≤ ∫ y in Ioc 0 B, 150 * (1 + B) ^ 2 * √‖z‖ * Real.exp (-(√‖z‖ / 130 * |x - y|)) :=
        setIntegral_mono_on hI hDom measurableSet_Ioc hpt
    _ = 150 * (1 + B) ^ 2 * √‖z‖ * ∫ y in (0 : ℝ)..B, Real.exp (-(√‖z‖ / 130 * |x - y|)) := by
        rw [integral_const_mul, intervalIntegral.integral_of_le (by linarith)]
    _ ≤ 150 * (1 + B) ^ 2 * √‖z‖ * (2 / (√‖z‖ / 130)) := by
        gcongr
        exact integral_exp_abs_le (by positivity) (by linarith [hx.1]) (by linarith [hx.2])
    _ = 39000 * (1 + B) ^ 2 := by field_simp; ring

/-- Helper: `∫_0^∞ e^{-k|x - y|} dy ≤ 2 / k` for `k > 0`, `x ≥ 0`. -/
private lemma integral_Ioi_exp_abs_le {k x : ℝ} (hk : 0 < k) (hx : 0 ≤ x) :
    IntegrableOn (fun y => Real.exp (-(k * |x - y|))) (Ioi 0) ∧
    ∫ y in Ioi 0, Real.exp (-(k * |x - y|)) ≤ 2 / k := by
  have h1 : IntegrableOn (fun y => Real.exp (-(k * |x - y|))) (Ioc 0 x) :=
    (by fun_prop : Continuous fun y => Real.exp (-(k * |x - y|))).integrableOn_Ioc
  have h2_int : IntegrableOn (fun y => Real.exp (-k * (y - x))) (Ioi x) := by
    have heq : (fun y => Real.exp (-k * (y - x))) = fun y => Real.exp (k * x) * Real.exp (-k * y) := by
      funext y; rw [← Real.exp_add]; congr 1; ring
    rw [heq]
    exact ((integrableOn_exp_mul_Ioi (show -k < 0 by linarith) x).const_mul _)
  have h2_eq : ∀ y ∈ Ioi x, Real.exp (-(k * |x - y|)) = Real.exp (-k * (y - x)) := by
    intro y hy
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (le_of_lt hy)), neg_mul]
  have h2 : IntegrableOn (fun y => Real.exp (-(k * |x - y|))) (Ioi x) :=
    h2_int.congr_fun (fun y hy => (h2_eq y hy).symm) measurableSet_Ioi
  have hunion : Ioi (0 : ℝ) = Ioc 0 x ∪ Ioi x := (Set.Ioc_union_Ioi_eq_Ioi hx).symm
  have hI : IntegrableOn (fun y => Real.exp (-(k * |x - y|))) (Ioi 0) := by
    rw [hunion]; exact h1.union h2
  refine ⟨hI, ?_⟩
  rw [hunion, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi h1 h2]
  have hleft : ∫ y in Ioc 0 x, Real.exp (-(k * |x - y|)) ≤ 1 / k := by
    rw [← intervalIntegral.integral_of_le hx]
    have e1 : ∫ y in (0 : ℝ)..x, Real.exp (-(k * |x - y|)) =
        ∫ y in (0 : ℝ)..x, Real.exp (-k * (x - y - 0)) := by
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [uIcc_of_le hx] at hy
      rw [abs_of_nonneg (by linarith [hy.2]), sub_zero, neg_mul]
    rw [e1, intervalIntegral.integral_comp_sub_left (fun u => Real.exp (-k * (u - 0))) x,
      sub_self, sub_zero]
    exact exp_tail_le hk
  have hright : ∫ y in Ioi x, Real.exp (-(k * |x - y|)) = 1 / k := by
    rw [setIntegral_congr_fun measurableSet_Ioi h2_eq]
    have heq : (fun y => Real.exp (-k * (y - x))) = fun y => Real.exp (k * x) * Real.exp (-k * y) := by
      funext y; rw [← Real.exp_add]; congr 1; ring
    rw [heq, integral_const_mul, integral_exp_mul_Ioi (show -k < 0 by linarith) x]
    have hne : (-k : ℝ) ≠ 0 := by linarith
    have hexp : Real.exp (k * x) * Real.exp (-k * x) = 1 := by
      rw [← Real.exp_add]; convert Real.exp_zero; ring
    calc Real.exp (k * x) * (-Real.exp (-k * x) / -k)
        = (Real.exp (k * x) * Real.exp (-k * x)) / k := by field_simp
      _ = 1 / k := by rw [hexp]
  have h2k : 1 / k + 1 / k = 2 / k := by ring
  linarith

/-- Explicit constant `C_s` for the weighted `L²` row bound `interframev4:weighted`. -/
noncomputable def weightedConst (s : ℝ) : ℝ :=
  150 * √(390 * ((Nat.ceil (2 * s) + 4) ! : ℝ) * (5 / 2 : ℝ) ^ (Nat.ceil (2 * s) + 4))

/-- Explicit constant `C_s^{sep}` for the separated weighted `L²` row bound. -/
noncomputable def separatedConst (s : ℝ) : ℝ :=
  150 * √(780 * ((Nat.ceil (2 * s) + 4) ! : ℝ) * (5 / 2 : ℝ) ^ (Nat.ceil (2 * s) + 4))

/-- **Equation `interframev4:weighted`** (paper line 12299) for EVERY real `s ≥ 0`:
`(∫_0^∞ (1 + y)^{2s} |𝓕_z^{exact}(x, y)|² / m(y) dy)^{1/2} ≤ C_s m(x)^{-1/2} R^{1/4}`. -/
theorem frameKernelExact_weighted_real (ha1 : 1 ≤ a) {ν μ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hμ0 : 0 ≤ μ) (hμa : μ ≤ a)
    {z : ℂ} (h : (thermalData (lt_of_lt_of_le zero_lt_one ha1)).Good z)
    (hR : 4225 * a ^ 2 ≤ ‖z‖) {s : ℝ} (_hs : 0 ≤ s)
    {x : ℝ} (hx : x ∈ Icc (1 / 2 : ℝ) (3 / 2)) :
    IntegrableOn (fun y => (1 + y) ^ (2 * s) *
        ‖frameKernelExact (lt_of_lt_of_le zero_lt_one ha1) ν μ z x y‖ ^ 2 / ouW a y) (Ioi 0) ∧
    √(∫ y in Ioi 0, (1 + y) ^ (2 * s) *
        ‖frameKernelExact (lt_of_lt_of_le zero_lt_one ha1) ν μ z x y‖ ^ 2 / ouW a y) ≤
      weightedConst s * (ouW a x) ^ (-(1 / 2 : ℝ)) * ‖z‖ ^ (1 / 4 : ℝ) := by
  have ha : 0 < a := lt_of_lt_of_le zero_lt_one ha1
  set R := ‖z‖ with hRdef
  have hR4225 : 4225 ≤ R := by nlinarith
  have hRpos : 0 < R := by linarith
  have hsR65 : 65 ≤ √R := by
    rw [show (65 : ℝ) = √4225 by rw [show (4225 : ℝ) = 65 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hR4225
  have hc1 : 1 ≤ √R / 65 := by linarith
  have hwx := ouW_pos a x
  set k : ℕ := Nat.ceil (2 * s) + 4 with hkdef
  set A : ℝ := 150 ^ 2 * R / ouW a x * (3 * (k ! : ℝ) * (5 / 2 : ℝ) ^ k) with hAdef
  have hA0 : 0 ≤ A := by positivity
  obtain ⟨hExpInt, hExpLe⟩ := integral_Ioi_exp_abs_le (k := √R / 65) (x := x)
    (by positivity) (by linarith [hx.1])
  have hpt : ∀ y ∈ Ioi (0 : ℝ), (1 + y) ^ (2 * s) * ‖frameKernelExact ha ν μ z x y‖ ^ 2 / ouW a y ≤
      A * Real.exp (-(√R / 65 * |x - y|)) := by
    intro y hy
    have hy0 : 0 ≤ y := hy.le
    have h1y : 1 ≤ 1 + y := by linarith
    have hglob := frameKernelExact_global_pointwise ha1 hν1 hν2 hμ0 hμa h hR
      (x := x) (y := y) (by linarith [hx.1]) hy0
    have hsq : ‖frameKernelExact ha ν μ z x y‖ ^ 2 / ouW a y ≤
        150 ^ 2 * R / ouW a x * (1 + y) ^ 4 * Real.exp (-(2 * (√R / 65) * |y - x|)) := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hglob 2
      have e1 : (150 * √R * (1 + y) ^ 2 * √(ouW a y / ouW a x) *
          Real.exp (-(√R / 65 * |x - y|))) ^ 2 =
          150 ^ 2 * R * (1 + y) ^ 4 * (ouW a y / ouW a x) *
            Real.exp (-(2 * (√R / 65) * |y - x|)) := by
        rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hRpos.le,
          Real.sq_sqrt (div_nonneg (ouW_pos a y).le hwx.le), ← Real.exp_nat_mul, abs_sub_comm x y]
        push_cast; ring_nf
      rw [← hRdef, e1] at h1
      rw [div_le_iff₀ (ouW_pos a y)]
      have hne := hwx.ne'
      have e2 : 150 ^ 2 * R / ouW a x * (1 + y) ^ 4 * Real.exp (-(2 * (√R / 65) * |y - x|)) *
          ouW a y = 150 ^ 2 * R * (1 + y) ^ 4 * (ouW a y / ouW a x) *
            Real.exp (-(2 * (√R / 65) * |y - x|)) := by field_simp
      rw [e2]; exact h1
    have hpow : (1 + y) ^ (2 * s) * (1 + y) ^ 4 ≤ (1 + y) ^ k := by
      have hle : 2 * s ≤ (Nat.ceil (2 * s) : ℝ) := Nat.le_ceil _
      have h1 : (1 + y) ^ (2 * s) ≤ (1 + y) ^ (Nat.ceil (2 * s) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h1y hle
      rw [Real.rpow_natCast] at h1
      rw [hkdef, pow_add]
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    have hab := poly_absorb (x := x) (y := y) (by linarith [hx.1]) hy0 hc1 k
    have hab' : (1 + y) ^ k * Real.exp (-(2 * (√R / 65) * |y - x|)) ≤
        3 * (k ! : ℝ) * (1 + x) ^ k * Real.exp (-(√R / 65 * |x - y|)) := by
      have hmul := mul_le_mul_of_nonneg_right hab
        (Real.exp_pos (-(2 * (√R / 65) * |y - x|))).le
      have eL : (1 + y) ^ k * Real.exp (√R / 65 * |y - x|) *
          Real.exp (-(2 * (√R / 65) * |y - x|)) =
          (1 + y) ^ k * Real.exp (-(√R / 65 * |x - y|)) := by
        rw [mul_assoc, ← Real.exp_add, abs_sub_comm y x]; congr 2; ring
      have eR : 3 * (k ! : ℝ) * (1 + x) ^ k * Real.exp (2 * (√R / 65) * |y - x|) *
          Real.exp (-(2 * (√R / 65) * |y - x|)) = 3 * (k ! : ℝ) * (1 + x) ^ k := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      -- Better: multiply `hab` by `e^{-2c|y-x|} * e^{-c|y-x|}`? Wait: `hab` says `(1+y)^k e^{c|y-x|} ≤ 3 k! (1+x)^k e^{2c|y-x|}`!
      -- Divide both sides by `e^{3c|y-x|}`? No, multiply by `e^{-3c|y-x|}`! Wait: we have `e^{-2c|y-x|}` on LHS, so multiply `hab` by `e^{-3c|y-x|}` gives `e^{-2c}` on LHS and `e^{-c}` on RHS!
      have hmul2 := mul_le_mul_of_nonneg_right hab
        (Real.exp_pos (-(3 * (√R / 65) * |y - x|))).le
      have eL2 : (1 + y) ^ k * Real.exp (√R / 65 * |y - x|) *
          Real.exp (-(3 * (√R / 65) * |y - x|)) =
          (1 + y) ^ k * Real.exp (-(2 * (√R / 65) * |y - x|)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      have eR2 : 3 * (k ! : ℝ) * (1 + x) ^ k * Real.exp (2 * (√R / 65) * |y - x|) *
          Real.exp (-(3 * (√R / 65) * |y - x|)) =
          3 * (k ! : ℝ) * (1 + x) ^ k * Real.exp (-(√R / 65 * |x - y|)) := by
        rw [mul_assoc, ← Real.exp_add, abs_sub_comm y x]; congr 2; ring
      rwa [eL2, eR2] at hmul2
    have hx5 : (1 + x) ^ k ≤ (5 / 2 : ℝ) ^ k :=
      pow_le_pow_left₀ (by linarith [hx.1]) (by linarith [hx.2]) k
    calc (1 + y) ^ (2 * s) * ‖frameKernelExact ha ν μ z x y‖ ^ 2 / ouW a y
        = (1 + y) ^ (2 * s) * (‖frameKernelExact ha ν μ z x y‖ ^ 2 / ouW a y) := by ring
      _ ≤ (1 + y) ^ (2 * s) * (150 ^ 2 * R / ouW a x * (1 + y) ^ 4 *
            Real.exp (-(2 * (√R / 65) * |y - x|))) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 150 ^ 2 * R / ouW a x * (((1 + y) ^ (2 * s) * (1 + y) ^ 4) *
            Real.exp (-(2 * (√R / 65) * |y - x|))) := by ring
      _ ≤ 150 ^ 2 * R / ouW a x * ((1 + y) ^ k * Real.exp (-(2 * (√R / 65) * |y - x|))) := by
          gcongr
      _ ≤ 150 ^ 2 * R / ouW a x * (3 * (k ! : ℝ) * (1 + x) ^ k *
            Real.exp (-(√R / 65 * |x - y|))) := by gcongr
      _ ≤ 150 ^ 2 * R / ouW a x * (3 * (k ! : ℝ) * (5 / 2 : ℝ) ^ k *
            Real.exp (-(√R / 65 * |x - y|))) := by gcongr
      _ = A * Real.exp (-(√R / 65 * |x - y|)) := by simp only [hAdef]; ring
  have hm : AEStronglyMeasurable (fun y => (1 + y) ^ (2 * s) *
      ‖frameKernelExact ha ν μ z x y‖ ^ 2 / ouW a y) (volume.restrict (Ioi 0)) := by
    have hm1 : AEStronglyMeasurable (fun y : ℝ => (1 + y) ^ (2 * s)) (volume.restrict (Ioi 0)) :=
      (ContinuousOn.aestronglyMeasurable
        (ContinuousOn.rpow_const (continuous_const.add continuous_id).continuousOn
          (fun y hy => Or.inl (by linarith [show (0 : ℝ) < y from hy]))) measurableSet_Ioi)
    have hm2 : AEStronglyMeasurable (fun y => (1 + y) ^ (2 * s) *
        ‖frameKernelExact ha ν μ z x y‖ ^ 2 * (ouW a y)⁻¹) (volume.restrict (Ioi 0)) :=
      (hm1.mul ((aesm_frameKernelExact ha ν μ h (x := x) (by linarith [hx.1])).norm.pow 2)).mul
        ((continuous_ouW a).inv₀ (fun y => (ouW_pos a y).ne')).aestronglyMeasurable
    exact hm2.congr (ae_of_all _ fun y => (div_eq_mul_inv _ _).symm)
  have hI : IntegrableOn (fun y => (1 + y) ^ (2 * s) *
      ‖frameKernelExact ha ν μ z x y‖ ^ 2 / ouW a y) (Ioi 0) :=
    Integrable.mono' (hExpInt.const_mul A) hm ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun y hy => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by
          have : 0 ≤ (1 + y) ^ (2 * s) := Real.rpow_nonneg (by linarith [show (0 : ℝ) < y from hy]) _
          exact div_nonneg (mul_nonneg this (sq_nonneg _)) (ouW_pos a y).le)]
        exact hpt y hy))
  refine ⟨hI, ?_⟩
  have hbound : ∫ y in Ioi 0, (1 + y) ^ (2 * s) *
      ‖frameKernelExact ha ν μ z x y‖ ^ 2 / ouW a y ≤
      (weightedConst s) ^ 2 * (√R / ouW a x) := by
    have h1 := setIntegral_mono_on hI (hExpInt.const_mul A) measurableSet_Ioi hpt
    rw [integral_const_mul] at h1
    refine h1.trans ?_
    calc A * ∫ y in Ioi 0, Real.exp (-(√R / 65 * |x - y|))
        ≤ A * (2 / (√R / 65)) := mul_le_mul_of_nonneg_left hExpLe hA0
      _ = (150 ^ 2 * (390 * (k ! : ℝ) * (5 / 2 : ℝ) ^ k)) * (R / √R / ouW a x) := by
          simp only [hAdef]; field_simp; ring
      _ = (weightedConst s) ^ 2 * (√R / ouW a x) := by
          rw [Real.div_sqrt, weightedConst, mul_pow, Real.sq_sqrt (by positivity)]
  have hsqrt_pow : √(√R / ouW a x) = (ouW a x) ^ (-(1 / 2 : ℝ)) * R ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_div (Real.sqrt_nonneg _), Real.sqrt_eq_rpow (√R),
      Real.sqrt_eq_rpow R, ← Real.rpow_mul hRpos.le,
      Real.sqrt_eq_rpow (ouW a x), div_eq_mul_inv, ← Real.rpow_neg hwx.le, mul_comm]
    norm_num
  calc √(∫ y in Ioi 0, (1 + y) ^ (2 * s) * ‖frameKernelExact ha ν μ z x y‖ ^ 2 / ouW a y)
      ≤ √((weightedConst s) ^ 2 * (√R / ouW a x)) := Real.sqrt_le_sqrt hbound
    _ = weightedConst s * √(√R / ouW a x) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by unfold weightedConst; positivity)]
    _ = weightedConst s * (ouW a x) ^ (-(1 / 2 : ℝ)) * R ^ (1 / 4 : ℝ) := by
        rw [hsqrt_pow, ← mul_assoc]

/-- **Separated weighted `L²` row bound** (paper line 12304) for EVERY real `s ≥ 0` and `B ≥ x`:
`(∫_B^∞ (1 + y)^{2s} |𝓕_z^{exact}(x, y)|² / m(y) dy)^{1/2} ≤ e^{-(√R/260)(B - x)} C_s^{sep} m(x)^{-1/2} R^{1/4}`. -/
theorem frameKernelExact_separated_real (ha1 : 1 ≤ a) {ν μ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hμ0 : 0 ≤ μ) (hμa : μ ≤ a)
    {z : ℂ} (h : (thermalData (lt_of_lt_of_le zero_lt_one ha1)).Good z)
    (hR : 4225 * a ^ 2 ≤ ‖z‖) {s B : ℝ} (hs : 0 ≤ s)
    {x : ℝ} (hx : x ∈ Icc (1 / 2 : ℝ) (3 / 2)) (hxB : x ≤ B) :
    IntegrableOn (fun y => (1 + y) ^ (2 * s) *
        ‖frameKernelExact (lt_of_lt_of_le zero_lt_one ha1) ν μ z x y‖ ^ 2 / ouW a y) (Ioi B) ∧
    √(∫ y in Ioi B, (1 + y) ^ (2 * s) *
        ‖frameKernelExact (lt_of_lt_of_le zero_lt_one ha1) ν μ z x y‖ ^ 2 / ouW a y) ≤
      Real.exp (-(√‖z‖ / 260 * (B - x))) * separatedConst s *
        (ouW a x) ^ (-(1 / 2 : ℝ)) * ‖z‖ ^ (1 / 4 : ℝ) := by
  have ha : 0 < a := lt_of_lt_of_le zero_lt_one ha1
  set R := ‖z‖ with hRdef
  have hR4225 : 4225 ≤ R := by nlinarith
  have hRpos : 0 < R := by linarith
  have hsR65 : 65 ≤ √R := by
    rw [show (65 : ℝ) = √4225 by rw [show (4225 : ℝ) = 65 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hR4225
  have hc1 : 1 ≤ √R / 65 := by linarith
  have hwx := ouW_pos a x
  have hB0 : 0 ≤ B := by linarith [hx.1]
  have hsub : Ioi B ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hB0
  obtain ⟨hI0, -⟩ := frameKernelExact_weighted_real ha1 hν1 hν2 hμ0 hμa h hR hs hx
  have hI : IntegrableOn (fun y => (1 + y) ^ (2 * s) *
      ‖frameKernelExact ha ν μ z x y‖ ^ 2 / ouW a y) (Ioi B) := hI0.mono_set hsub
  refine ⟨hI, ?_⟩
  set k : ℕ := Nat.ceil (2 * s) + 4 with hkdef
  set A : ℝ := 150 ^ 2 * R / ouW a x * (3 * (k ! : ℝ) * (5 / 2 : ℝ) ^ k) with hAdef
  have hA0 : 0 ≤ A := by positivity
  set Esep : ℝ := Real.exp (-(√R / 130 * (B - x))) with hEsep
  obtain ⟨hExpInt, hExpLe⟩ := integral_Ioi_exp_abs_le (k := √R / 130) (x := x)
    (by positivity) (by linarith [hx.1])
  have hpt : ∀ y ∈ Ioi B, (1 + y) ^ (2 * s) * ‖frameKernelExact ha ν μ z x y‖ ^ 2 / ouW a y ≤
      (A * Esep) * Real.exp (-(√R / 130 * |x - y|)) := by
    intro y hy
    have hy0 : 0 ≤ y := le_of_lt (hsub hy)
    have h1y : 1 ≤ 1 + y := by linarith
    have hglob := frameKernelExact_global_pointwise ha1 hν1 hν2 hμ0 hμa h hR
      (x := x) (y := y) (by linarith [hx.1]) hy0
    have hsq : ‖frameKernelExact ha ν μ z x y‖ ^ 2 / ouW a y ≤
        150 ^ 2 * R / ouW a x * (1 + y) ^ 4 * Real.exp (-(2 * (√R / 65) * |y - x|)) := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hglob 2
      have e1 : (150 * √R * (1 + y) ^ 2 * √(ouW a y / ouW a x) *
          Real.exp (-(√R / 65 * |x - y|))) ^ 2 =
          150 ^ 2 * R * (1 + y) ^ 4 * (ouW a y / ouW a x) *
            Real.exp (-(2 * (√R / 65) * |y - x|)) := by
        rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hRpos.le,
          Real.sq_sqrt (div_nonneg (ouW_pos a y).le hwx.le), ← Real.exp_nat_mul, abs_sub_comm x y]
        push_cast; ring_nf
      rw [← hRdef, e1] at h1
      rw [div_le_iff₀ (ouW_pos a y)]
      have hne := hwx.ne'
      have e2 : 150 ^ 2 * R / ouW a x * (1 + y) ^ 4 * Real.exp (-(2 * (√R / 65) * |y - x|)) *
          ouW a y = 150 ^ 2 * R * (1 + y) ^ 4 * (ouW a y / ouW a x) *
            Real.exp (-(2 * (√R / 65) * |y - x|)) := by field_simp
      rw [e2]; exact h1
    have hpow : (1 + y) ^ (2 * s) * (1 + y) ^ 4 ≤ (1 + y) ^ k := by
      have h1 : (1 + y) ^ (2 * s) ≤ (1 + y) ^ (Nat.ceil (2 * s) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h1y (Nat.le_ceil _)
      rw [Real.rpow_natCast] at h1
      rw [hkdef, pow_add]
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    have hab := poly_absorb (x := x) (y := y) (by linarith [hx.1]) hy0 hc1 k
    have hab' : (1 + y) ^ k * Real.exp (-(2 * (√R / 65) * |y - x|)) ≤
        3 * (k ! : ℝ) * (1 + x) ^ k * Real.exp (-(√R / 65 * |x - y|)) := by
      have hmul2 := mul_le_mul_of_nonneg_right hab
        (Real.exp_pos (-(3 * (√R / 65) * |y - x|))).le
      have eL2 : (1 + y) ^ k * Real.exp (√R / 65 * |y - x|) *
          Real.exp (-(3 * (√R / 65) * |y - x|)) =
          (1 + y) ^ k * Real.exp (-(2 * (√R / 65) * |y - x|)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      have eR2 : 3 * (k ! : ℝ) * (1 + x) ^ k * Real.exp (2 * (√R / 65) * |y - x|) *
          Real.exp (-(3 * (√R / 65) * |y - x|)) =
          3 * (k ! : ℝ) * (1 + x) ^ k * Real.exp (-(√R / 65 * |x - y|)) := by
        rw [mul_assoc, ← Real.exp_add, abs_sub_comm y x]; congr 2; ring
      rwa [eL2, eR2] at hmul2
    have hx5 : (1 + x) ^ k ≤ (5 / 2 : ℝ) ^ k :=
      pow_le_pow_left₀ (by linarith [hx.1]) (by linarith [hx.2]) k
    have hsplit_exp : Real.exp (-(√R / 65 * |x - y|)) ≤
        Esep * Real.exp (-(√R / 130 * |x - y|)) := by
      rw [hEsep, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hBx : B - x ≤ |x - y| := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith [show B < y from hy])]
        linarith [show B < y from hy]
      have := mul_le_mul_of_nonneg_left hBx (by positivity : (0 : ℝ) ≤ √R / 130)
      linarith
    calc (1 + y) ^ (2 * s) * ‖frameKernelExact ha ν μ z x y‖ ^ 2 / ouW a y
        = (1 + y) ^ (2 * s) * (‖frameKernelExact ha ν μ z x y‖ ^ 2 / ouW a y) := by ring
      _ ≤ (1 + y) ^ (2 * s) * (150 ^ 2 * R / ouW a x * (1 + y) ^ 4 *
            Real.exp (-(2 * (√R / 65) * |y - x|))) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 150 ^ 2 * R / ouW a x * (((1 + y) ^ (2 * s) * (1 + y) ^ 4) *
            Real.exp (-(2 * (√R / 65) * |y - x|))) := by ring
      _ ≤ 150 ^ 2 * R / ouW a x * ((1 + y) ^ k * Real.exp (-(2 * (√R / 65) * |y - x|))) := by
          gcongr
      _ ≤ 150 ^ 2 * R / ouW a x * (3 * (k ! : ℝ) * (1 + x) ^ k *
            Real.exp (-(√R / 65 * |x - y|))) := by gcongr
      _ ≤ 150 ^ 2 * R / ouW a x * (3 * (k ! : ℝ) * (5 / 2 : ℝ) ^ k *
            (Esep * Real.exp (-(√R / 130 * |x - y|)))) := by gcongr
      _ = (A * Esep) * Real.exp (-(√R / 130 * |x - y|)) := by simp only [hAdef]; ring
  have hbound : ∫ y in Ioi B, (1 + y) ^ (2 * s) *
      ‖frameKernelExact ha ν μ z x y‖ ^ 2 / ouW a y ≤
      Esep * ((separatedConst s) ^ 2 * (√R / ouW a x)) := by
    have h1 := setIntegral_mono_on hI ((hExpInt.mono_set hsub).const_mul (A * Esep))
      measurableSet_Ioi hpt
    rw [integral_const_mul] at h1
    have hmono : ∫ y in Ioi B, Real.exp (-(√R / 130 * |x - y|)) ≤
        ∫ y in Ioi 0, Real.exp (-(√R / 130 * |x - y|)) :=
      setIntegral_mono_set hExpInt (ae_of_all _ fun _ => (Real.exp_pos _).le) hsub.eventuallySubset
    refine h1.trans ?_
    calc (A * Esep) * ∫ y in Ioi B, Real.exp (-(√R / 130 * |x - y|))
        ≤ (A * Esep) * (2 / (√R / 130)) :=
          mul_le_mul_of_nonneg_left (hmono.trans hExpLe) (by positivity)
      _ = Esep * ((150 ^ 2 * (780 * (k ! : ℝ) * (5 / 2 : ℝ) ^ k)) * (R / √R / ouW a x)) := by
          simp only [hAdef]; field_simp; ring
      _ = Esep * ((separatedConst s) ^ 2 * (√R / ouW a x)) := by
          rw [Real.div_sqrt, separatedConst, mul_pow, Real.sq_sqrt (by positivity)]
  have hsqrt_pow : √(√R / ouW a x) = (ouW a x) ^ (-(1 / 2 : ℝ)) * R ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_div (Real.sqrt_nonneg _), Real.sqrt_eq_rpow (√R),
      Real.sqrt_eq_rpow R, ← Real.rpow_mul hRpos.le,
      Real.sqrt_eq_rpow (ouW a x), div_eq_mul_inv, ← Real.rpow_neg hwx.le, mul_comm]
    norm_num
  have hEsqrt : √Esep = Real.exp (-(√R / 260 * (B - x))) := by
    rw [hEsep, ← Real.exp_half]; congr 1; ring
  calc √(∫ y in Ioi B, (1 + y) ^ (2 * s) * ‖frameKernelExact ha ν μ z x y‖ ^ 2 / ouW a y)
      ≤ √(Esep * ((separatedConst s) ^ 2 * (√R / ouW a x))) := Real.sqrt_le_sqrt hbound
    _ = √Esep * (separatedConst s * √(√R / ouW a x)) := by
        rw [Real.sqrt_mul (Real.exp_pos _).le, Real.sqrt_mul (sq_nonneg _),
          Real.sqrt_sq (by unfold separatedConst; positivity)]
    _ = Real.exp (-(√R / 260 * (B - x))) * separatedConst s *
          (ouW a x) ^ (-(1 / 2 : ℝ)) * R ^ (1 / 4 : ℝ) := by
        rw [hEsqrt, hsqrt_pow]; ring

/-! ### Section 7: Headline theorem for Lemma `interframev4:kernel` -/

/-- Auxiliary: on the sector `|arg z| ≤ π/2 + δ₀` (`0 < δ₀ < π/8`), `|z| ≥ 4225 a²`, `a ≥ 1`,
`z` lies in `(thermalData ha).Good`. -/
lemma thermalData_good_of_sector (ha1 : 1 ≤ a) {δ₀ : ℝ} (hδ0 : 0 < δ₀) (hδ1 : δ₀ < π / 8)
    {z : ℂ} (harg : |Complex.arg z| ≤ π / 2 + δ₀) (hR : 4225 * a ^ 2 ≤ ‖z‖) :
    (thermalData (lt_of_lt_of_le zero_lt_one ha1)).Good z := by
  have hre := sector_of_arg hδ0.le hδ1 harg
  refine ⟨by linarith [norm_nonneg z], by nlinarith⟩

/-- **Headline Theorem: Lemma `interframev4:kernel`** (paper lines 12275–12306, complete).

For every `a ≥ 1`, `0 < δ₀ < π/8`, `ν ∈ [1/2, 1]`, `μ ∈ [0, a]`, and every `z` in the sector
`|arg z| ≤ π/2 + δ₀` with `R = |z| ≥ 4225 a²` (so `hgood : (thermalData ha).Good z`):
1. **Frame identity** (for both `frameKernelExact` and the project's `AgmonScalar.frameKernel`),
   together with `frameKernel =ᵐ[Ioi 0] frameKernelExact` and the classical derivative formula
   `𝓕_z^{exact}(x, y) = ((1 - ν)z - μ) Γ_z^{phys}(x, y) - (1 - ν)a ∂_y(y Γ_z^{phys}(x, y))` for
   all `y > 0`, `y ≠ x`.
2. **Spatial derivative bound (`interframev4:derivative`)**, pointwise for ALL `x ∈ [1/2, 3/2]`
   and ALL `y ≥ 0` (and a.e. on `(0, ∞)` for `thermalGD`).
3. **Global pointwise kernel bound (`interframev4:globalkernel`)**, pointwise for ALL
   `x ∈ [1/2, 3/2]` and ALL `y ≥ 0` (and a.e. on `(0, ∞)` for `AgmonScalar.frameKernel`):
   `|𝓕_z^{exact}(x, y)| ≤ 150 √R (1 + y)² √(m(y)/m(x)) e^{-(√R/65)|x - y|}`.
4. **Compact pointwise and `L¹` row bounds (`interframev4:compact`)**: for every `B > 3/2` with
   `R ≥ 4225 B² a²` and every `x ∈ [1/2, 3/2]`:
   - pointwise for ALL `y ∈ [0, B]` (and a.e. on `(0, B]` for `AgmonScalar.frameKernel`):
     `|𝓕_z^{exact}(x, y)| ≤ 150 (1 + B)² √R e^{-(√R/130)|x - y|}`,
   - integral bound (for both `frameKernelExact` and `AgmonScalar.frameKernel`):
     `∫_0^B |𝓕_z(x, y)| dy ≤ 39000 (1 + B)²`.
5. **Gaussian weighted `L²` row bound (`interframev4:weighted`)**: for every real `s ≥ 0` and
   every `x ∈ [1/2, 3/2]` (for both `frameKernelExact` and `AgmonScalar.frameKernel`):
   `(∫_0^∞ (1 + y)^{2s} |𝓕_z(x, y)|² / m(y) dy)^{1/2} ≤ weightedConst s · m(x)^{-1/2} R^{1/4}`.
6. **Separated weighted `L²` row bound**: for every real `s ≥ 0`, `B ≥ x`, `x ∈ [1/2, 3/2]`
   (for both `frameKernelExact` and `AgmonScalar.frameKernel`), the right side gains
   `e^{-(√R/260)(B - x)}`. -/
theorem interframev4_kernel_full (ha1 : 1 ≤ a)
    {δ₀ : ℝ} (hδ0 : 0 < δ₀) (hδ1 : δ₀ < π / 8)
    {ν μ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hμ0 : 0 ≤ μ) (hμa : μ ≤ a)
    {z : ℂ} (harg : |Complex.arg z| ≤ π / 2 + δ₀) (hR : 4225 * a ^ 2 ≤ ‖z‖) :
    let ha : 0 < a := lt_of_lt_of_le zero_lt_one ha1
    let hgood : (thermalData ha).Good z := thermalData_good_of_sector ha1 hδ0 hδ1 harg hR
    -- (1) Frame identity + a.e. equality with `AgmonScalar.frameKernel` + classical off-diagonal formula
    ((∀ (Y : ouDomain ha), ∀ x ∈ Icc (1 / 2 : ℝ) (3 / 2),
        ouRep ha (frameOp ha z hgood.ne_zero ν μ (Y : 𝓗)) x =
          (ν : ℂ) * ouRep ha (Y : 𝓗) x +
            ∫ y in Ioi 0, frameKernelExact ha ν μ z x y * ouRep ha (Y : 𝓗) y ∧
        ouRep ha (frameOp ha z hgood.ne_zero ν μ (Y : 𝓗)) x =
          (ν : ℂ) * ouRep ha (Y : 𝓗) x +
            ∫ y in Ioi 0, frameKernel ha ν μ z x y * ouRep ha (Y : 𝓗) y) ∧
     (∀ x ∈ Icc (1 / 2 : ℝ) (3 / 2),
        ∀ᵐ y ∂(volume.restrict (Ioi 0)),
          frameKernel ha ν μ z x y = frameKernelExact ha ν μ z x y) ∧
     (∀ x ∈ Icc (1 / 2 : ℝ) (3 / 2), ∀ y : ℝ, 0 < y → y ≠ x →
        frameKernelExact ha ν μ z x y =
          ((1 - ν) * z - μ) * thermalPhys ha z x y -
            (((1 - ν) * a : ℝ) : ℂ) * deriv (fun t : ℝ => (t : ℂ) * thermalPhys ha z x t) y)) ∧
    -- (2) Spatial derivative bound (`interframev4:derivative`)
    (∀ x ∈ Icc (1 / 2 : ℝ) (3 / 2),
      (∀ y : ℝ, 0 ≤ y →
        ‖thermalGDExact ha z x y‖ ≤
          1155 * (1 + a * (1 + y) / √‖z‖) * Real.exp (-(√‖z‖ / 65 * |x - y|))) ∧
      (∀ᵐ y ∂(volume.restrict (Ioi 0)),
        ‖thermalGD ha z x y‖ ≤
          1155 * (1 + a * (1 + y) / √‖z‖) * Real.exp (-(√‖z‖ / 65 * |x - y|)))) ∧
    -- (3) Global pointwise kernel bound (`interframev4:globalkernel`)
    (∀ x ∈ Icc (1 / 2 : ℝ) (3 / 2),
      (∀ y : ℝ, 0 ≤ y →
        ‖frameKernelExact ha ν μ z x y‖ ≤
          150 * √‖z‖ * (1 + y) ^ 2 * √(ouW a y / ouW a x) *
            Real.exp (-(√‖z‖ / 65 * |x - y|))) ∧
      (∀ᵐ y ∂(volume.restrict (Ioi 0)),
        ‖frameKernel ha ν μ z x y‖ ≤
          150 * √‖z‖ * (1 + y) ^ 2 * √(ouW a y / ouW a x) *
            Real.exp (-(√‖z‖ / 65 * |x - y|)))) ∧
    -- (4) Compact pointwise and `L¹` integral bounds (`interframev4:compact`)
    (∀ B : ℝ, 3 / 2 < B → 4225 * B ^ 2 * a ^ 2 ≤ ‖z‖ → ∀ x ∈ Icc (1 / 2 : ℝ) (3 / 2),
      (∀ y ∈ Icc (0 : ℝ) B,
        ‖frameKernelExact ha ν μ z x y‖ ≤
          150 * (1 + B) ^ 2 * √‖z‖ * Real.exp (-(√‖z‖ / 130 * |x - y|))) ∧
      (∀ᵐ y ∂(volume.restrict (Ioc 0 B)),
        ‖frameKernel ha ν μ z x y‖ ≤
          150 * (1 + B) ^ 2 * √‖z‖ * Real.exp (-(√‖z‖ / 130 * |x - y|))) ∧
      IntegrableOn (fun y => ‖frameKernelExact ha ν μ z x y‖) (Ioc 0 B) ∧
      ∫ y in Ioc 0 B, ‖frameKernelExact ha ν μ z x y‖ ≤ 39000 * (1 + B) ^ 2 ∧
      IntegrableOn (fun y => ‖frameKernel ha ν μ z x y‖) (Ioc 0 B) ∧
      ∫ y in Ioc 0 B, ‖frameKernel ha ν μ z x y‖ ≤ 39000 * (1 + B) ^ 2) ∧
    -- (5) Gaussian weighted `L²` row bound (`interframev4:weighted`, real `s ≥ 0`)
    (∀ s : ℝ, 0 ≤ s → ∀ x ∈ Icc (1 / 2 : ℝ) (3 / 2),
      IntegrableOn (fun y => (1 + y) ^ (2 * s) * ‖frameKernelExact ha ν μ z x y‖ ^ 2 / ouW a y)
        (Ioi 0) ∧
      √(∫ y in Ioi 0, (1 + y) ^ (2 * s) * ‖frameKernelExact ha ν μ z x y‖ ^ 2 / ouW a y) ≤
        weightedConst s * (ouW a x) ^ (-(1 / 2 : ℝ)) * ‖z‖ ^ (1 / 4 : ℝ) ∧
      IntegrableOn (fun y => (1 + y) ^ (2 * s) * ‖frameKernel ha ν μ z x y‖ ^ 2 / ouW a y)
        (Ioi 0) ∧
      √(∫ y in Ioi 0, (1 + y) ^ (2 * s) * ‖frameKernel ha ν μ z x y‖ ^ 2 / ouW a y) ≤
        weightedConst s * (ouW a x) ^ (-(1 / 2 : ℝ)) * ‖z‖ ^ (1 / 4 : ℝ)) ∧
    -- (6) Separated weighted `L²` row bound (`y > B ≥ x`, real `s ≥ 0`)
    (∀ s : ℝ, 0 ≤ s → ∀ B : ℝ, ∀ x ∈ Icc (1 / 2 : ℝ) (3 / 2), x ≤ B →
      IntegrableOn (fun y => (1 + y) ^ (2 * s) * ‖frameKernelExact ha ν μ z x y‖ ^ 2 / ouW a y)
        (Ioi B) ∧
      √(∫ y in Ioi B, (1 + y) ^ (2 * s) * ‖frameKernelExact ha ν μ z x y‖ ^ 2 / ouW a y) ≤
        Real.exp (-(√‖z‖ / 260 * (B - x))) * separatedConst s *
          (ouW a x) ^ (-(1 / 2 : ℝ)) * ‖z‖ ^ (1 / 4 : ℝ) ∧
      IntegrableOn (fun y => (1 + y) ^ (2 * s) * ‖frameKernel ha ν μ z x y‖ ^ 2 / ouW a y)
        (Ioi B) ∧
      √(∫ y in Ioi B, (1 + y) ^ (2 * s) * ‖frameKernel ha ν μ z x y‖ ^ 2 / ouW a y) ≤
        Real.exp (-(√‖z‖ / 260 * (B - x))) * separatedConst s *
          (ouW a x) ^ (-(1 / 2 : ℝ)) * ‖z‖ ^ (1 / 4 : ℝ)) := by
  intro ha hgood
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro Y x hx
    exact ⟨frame_identity_exact ha ν μ hgood (by linarith [hx.1]) Y,
      frame_identity ha hgood (by linarith [hx.1]) Y ν μ⟩
  · intro x hx
    exact frameKernel_ae_eq_exact ha ν μ hgood (by linarith [hx.1])
  · intro x hx y hy hyx
    exact frameKernelExact_eq_deriv ha ν μ hgood (by linarith [hx.1]) hy hyx
  · intro x hx
    refine ⟨fun y hy => thermalGDExact_pointwise ha1 hgood hR (by linarith [hx.1]) hy, ?_⟩
    filter_upwards [thermalGD_ae_eq_exact ha hgood (x := x) (by linarith [hx.1]),
      ae_restrict_mem measurableSet_Ioi] with y hy hy0
    rw [hy]
    exact thermalGDExact_pointwise ha1 hgood hR (by linarith [hx.1]) hy0.le
  · intro x hx
    refine ⟨fun y hy =>
      frameKernelExact_global_pointwise ha1 hν1 hν2 hμ0 hμa hgood hR (by linarith [hx.1]) hy, ?_⟩
    filter_upwards [frameKernel_ae_eq_exact ha ν μ hgood (x := x) (by linarith [hx.1]),
      ae_restrict_mem measurableSet_Ioi] with y hy hy0
    rw [hy]
    exact frameKernelExact_global_pointwise ha1 hν1 hν2 hμ0 hμa hgood hR (by linarith [hx.1]) hy0.le
  · intro B hB hRB x hx
    obtain ⟨hIex, hBex⟩ := frameKernelExact_compact_integral ha1 hν1 hν2 hμ0 hμa hgood hB hRB hx
    have haeIoc : ∀ᵐ y ∂(volume.restrict (Ioc 0 B)),
        frameKernel ha ν μ z x y = frameKernelExact ha ν μ z x y :=
      ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self
        (frameKernel_ae_eq_exact ha ν μ hgood (x := x) (by linarith [hx.1]))
    have hIorig : IntegrableOn (fun y => ‖frameKernel ha ν μ z x y‖) (Ioc 0 B) :=
      hIex.congr (by filter_upwards [haeIoc] with y hy; rw [hy])
    have hEqInt : ∫ y in Ioc 0 B, ‖frameKernel ha ν μ z x y‖ =
        ∫ y in Ioc 0 B, ‖frameKernelExact ha ν μ z x y‖ :=
      setIntegral_congr_ae measurableSet_Ioc
        ((ae_restrict_iff' measurableSet_Ioc).mp (by filter_upwards [haeIoc] with y hy; rw [hy]))
    refine ⟨fun y hy => frameKernelExact_compact_pointwise ha1 hν1 hν2 hμ0 hμa hgood hB hRB hx hy,
      ?_, hIex, hBex, hIorig, by rw [hEqInt]; exact hBex⟩
    filter_upwards [haeIoc, ae_restrict_mem measurableSet_Ioc] with y hy hyI
    rw [hy]
    exact frameKernelExact_compact_pointwise ha1 hν1 hν2 hμ0 hμa hgood hB hRB hx ⟨hyI.1.le, hyI.2⟩
  · intro s hs x hx
    obtain ⟨hIex, hBex⟩ := frameKernelExact_weighted_real ha1 hν1 hν2 hμ0 hμa hgood hR hs hx
    have hae := frameKernel_ae_eq_exact ha ν μ hgood (x := x) (by linarith [hx.1])
    have haeF : (fun y => (1 + y) ^ (2 * s) * ‖frameKernelExact ha ν μ z x y‖ ^ 2 / ouW a y) =ᵐ[
        volume.restrict (Ioi 0)]
        fun y => (1 + y) ^ (2 * s) * ‖frameKernel ha ν μ z x y‖ ^ 2 / ouW a y := by
      filter_upwards [hae] with y hy; rw [hy]
    have hIorig := hIex.congr haeF
    have hEqInt : ∫ y in Ioi 0, (1 + y) ^ (2 * s) * ‖frameKernel ha ν μ z x y‖ ^ 2 / ouW a y =
        ∫ y in Ioi 0, (1 + y) ^ (2 * s) * ‖frameKernelExact ha ν μ z x y‖ ^ 2 / ouW a y :=
      integral_congr_ae haeF.symm
    exact ⟨hIex, hBex, hIorig, by rw [hEqInt]; exact hBex⟩
  · intro s hs B x hx hxB
    obtain ⟨hIex, hBex⟩ := frameKernelExact_separated_real ha1 hν1 hν2 hμ0 hμa hgood hR hs hx hxB
    have hsub : Ioi B ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi (by linarith [hx.1])
    have hae := ae_restrict_of_ae_restrict_of_subset hsub
      (frameKernel_ae_eq_exact ha ν μ hgood (x := x) (by linarith [hx.1]))
    have haeF : (fun y => (1 + y) ^ (2 * s) * ‖frameKernelExact ha ν μ z x y‖ ^ 2 / ouW a y) =ᵐ[
        volume.restrict (Ioi B)]
        fun y => (1 + y) ^ (2 * s) * ‖frameKernel ha ν μ z x y‖ ^ 2 / ouW a y := by
      filter_upwards [hae] with y hy; rw [hy]
    have hIorig := hIex.congr haeF
    have hEqInt : ∫ y in Ioi B, (1 + y) ^ (2 * s) * ‖frameKernel ha ν μ z x y‖ ^ 2 / ouW a y =
        ∫ y in Ioi B, (1 + y) ^ (2 * s) * ‖frameKernelExact ha ν μ z x y‖ ^ 2 / ouW a y :=
      integral_congr_ae haeF.symm
    exact ⟨hIex, hBex, hIorig, by rw [hEqInt]; exact hBex⟩

end InterFrameKernelExact

end ThermoBlowup.Left
