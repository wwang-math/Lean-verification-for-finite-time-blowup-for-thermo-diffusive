/-
Copyright (c) 2026. All rights reserved.

# Track W, File 4: Lemma `ampparamv4:functional`

Full formalization for the constructed family (`ColdFamily K K'`) of **Lemma `ampparamv4:functional`**
(paper lines 15166–15242, equations `ampparamv4:rowconvention` and `ampparamv4:oneconnection`):
* `core_row_hasDerivAt_complex` / `core_row_continuousAt_deriv`: the core-normalized
  amplitude row `ℓ_β = ev ∘ Π_amp(β)` is locally `C¹` in `𝓗₀*` with derivative `ev ∘ Π̇_amp`.
* `fixedCoupledOp` / `fixedCoupledOp_self`: the physical `β`-operator `𝓛_β` acting on the fixed
  domain `𝓓₀ = (ouDomain ha₀)²` via `ouGen ha₀` and `dilOp ha₀`.
* `chi_memLp_of_poly_tail`, `chi_eigenrow_on_fixedDomain`, `ampRow_eq_core_row`: with NO
  Gaussian-space identification assumed, for every `β` with `a(β) > a₀ / 2`, the weighted adjoint
  density `χ_β = (m_β / m_{β₀}) ψ_β` lies in `L²(ouMeasure a₀)²` (from polynomial tail growth),
  satisfies the exact adjoint eigenidentity `ℓ_χ (fixedCoupledOp U) = λ_amp ℓ_χ(U)` on the entire
  fixed domain `𝓓₀` (by integration by parts with `SectorGreen.prod_rule` and boundary vanishing
  via `CutIdent.exists_small_of_integrableOn`), and by rank-one dual uniqueness (`RieszRow`)
  coincides with the core row `ev ∘ Π_amp(β)`.
* `moving_weight_pointwise_deriv`, `ampRow_moving_weight_deriv`: equation
  `ampparamv4:rowconvention` — differentiating `χ_β = (m_β / m_{β₀}) ψ_β` on any compact spatial
  interval `[0, R]` yields `χ̇ = ψ̇_β - (1/2) ȧ x² ψ_β`, so
  `(ℓ̇_phys)(U) = ∫₀^∞ (ψ̇_β - (1/2) ȧ x² ψ_β) · U m_{β₀} dx` for compactly supported inputs `U`,
  while the combined density `χ̇` represents the bounded functional derivative globally on `𝓗₀`.
* `central_eigenvalue_gap_family`, `weak_connection_identity`, `one_connection_bound_complex`,
  `ampparamv4_functional_family`: equation `ampparamv4:oneconnection` — unconditional eigenvalue
  gap `|λ_s - λ_amp| = (a⁴ / ((1 - ν) P)) (1 + o(1))` on `ColdFamily K K'` (from
  `pocketv4_two_family`), yielding `|ψ_amp(φ̇_s)| ≤ 2 (1 - ν) N_num μ P / a⁴` under the numerator
  bound `|ψ_amp(𝓛̇ φ_s)| ≤ N_num μ` (`ampparamv4:numerator`), invariant under differentiable
  rescaling preserving the value of `φ_s` at `β₀`, bundled for `ColdFamily K K'`.
-/
import ThermoBlowup.R10Defs
import ThermoBlowup.RieszRow
import ThermoBlowup.AmpAdjStated2
import ThermoBlowup.PocketTwoFamily
import ThermoBlowup.WeakGauge
import ThermoBlowup.ComplexComparison
import ThermoBlowup.BurnLowLocalRFam
import ThermoBlowup.FLAnnulusRatio

open MeasureTheory Set Filter Topology Complex Metric
open scoped Real ComplexConjugate InnerProductSpace ENNReal Interval

namespace ThermoBlowup.Wave2

/-! ### Part 1: Lemma `ampparamv4:functional` -/

section AmpParamFunctional

/-! #### 1.1 Complex `C¹` regularity of the core-normalized row and complex rescaling invariance -/

/-- **Lemma `ampparamv4:functional`, core row derivative (complex spaces)**:
if `Π : ℝ → E →L[ℂ] D` has derivative `Πd` at `β₀` and `ev : D →L[ℂ] ℂ` is continuous linear,
then `ℓ_β = ev ∘ Π(β)` is differentiable at `β₀` in `E →L[ℂ] ℂ` with derivative `ev ∘ Πd`. -/
theorem core_row_hasDerivAt_complex {E D : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    {P : ℝ → E →L[ℂ] D} {Pd : E →L[ℂ] D} {β₀ : ℝ}
    (ev : D →L[ℂ] ℂ) (hP : HasDerivAt P Pd β₀) :
    HasDerivAt (fun β => ev.comp (P β)) (ev.comp Pd) β₀ := by
  let L : (E →L[ℂ] D) →L[ℝ] (E →L[ℂ] ℂ) :=
    (ContinuousLinearMap.compL ℂ E D ℂ ev).restrictScalars ℝ
  exact L.hasFDerivAt.comp_hasDerivAt β₀ hP

/-- Continuity of the derivative `β ↦ ev ∘ P'(β)` (giving local `C¹` regularity of `ℓ_β` in `E*`). -/
theorem core_row_continuousAt_deriv {E D : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    {Pd : ℝ → E →L[ℂ] D} {β₀ : ℝ}
    (ev : D →L[ℂ] ℂ) (hPd : ContinuousAt Pd β₀) :
    ContinuousAt (fun β => ev.comp (Pd β)) β₀ := by
  let L : (E →L[ℂ] D) →L[ℝ] (E →L[ℂ] ℂ) :=
    (ContinuousLinearMap.compL ℂ E D ℂ ev).restrictScalars ℝ
  exact L.continuous.continuousAt.comp hPd

/-- **Lemma `ampparamv4:functional`, rescaling invariance (complex spaces)**:
if `ψ(φ(β₀)) = 0` and `κ : ℝ → ℂ` has `HasDerivAt κ κd β₀` with `κ β₀ = 1`, then
`κ • φ` is differentiable at `β₀` and `ψ((κ • φ)'(β₀)) = ψ(φ'(β₀))` (likewise for `β₀ ∂_β`). -/
theorem rescale_connection_complex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {κ : ℝ → ℂ} {κd : ℂ} {φ : ℝ → E} {φd : E} {β₀ : ℝ}
    (ψ : E →L[ℂ] ℂ) (hκ : HasDerivAt κ κd β₀) (hφ : HasDerivAt φ φd β₀)
    (hκ1 : κ β₀ = 1) (horth : ψ (φ β₀) = 0) :
    HasDerivAt (fun β => κ β • φ β) (κ β₀ • φd + κd • φ β₀) β₀ ∧
      ψ (κ β₀ • φd + κd • φ β₀) = ψ φd := by
  refine ⟨hκ.smul hφ, ?_⟩
  rw [map_add, map_smul, map_smul, horth, hκ1, one_smul, smul_zero, add_zero]

/-! #### 1.2 The physical operator on the fixed domain `𝓓₀ = (ouDomain ha₀)²` -/

/-- The physical coupled operator `𝓛_β` acting on the fixed Gaussian domain
`𝓓₀ = (ouDomain ha₀).prod (ouDomain ha₀)` (`a₀ > 0`), with drift rate `a` and profile `Pr`:
* Component 1: `ν A_{1,a₀} u - (a - ν a₀) x u' + (μ - E) u + ν⁻¹ E v = ν u'' - a x u' + (μ - E) u + ν⁻¹ E v`,
* Component 2: `A_{1,a₀} v - (a - a₀) x v' - F u + ν⁻¹ F v = v'' - a x v' - F u + ν⁻¹ F v`.
At `a = a₀` this coincides with `coupledOp ha₀ hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)`. -/
noncomputable def fixedCoupledOp {a₀ ν : ℝ} (ha₀ : 0 < a₀) (hν1 : 1 / 2 ≤ ν) (_hν2 : ν ≤ 1)
    (a : ℝ) (Pr : CoupledProfile) :
    (ouDomain ha₀).prod (ouDomain ha₀) →ₗ[ℂ]
      Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀) where
  toFun U :=
    let u : ouDomain ha₀ := ⟨U.1.1, (Submodule.mem_prod.mp U.2).1⟩
    let v : ouDomain ha₀ := ⟨U.1.2, (Submodule.mem_prod.mp U.2).2⟩
    let hν0 : 0 < ν := by linarith
    ((ν : ℂ) • ouGen ha₀ u - (((a - ν * a₀) : ℝ) : ℂ) • dilOp ha₀ u +
        Pr.Vm.op u.1 + Pr.Bm.op v.1,
      ouGen ha₀ v - (((a - a₀) : ℝ) : ℂ) • dilOp ha₀ v +
        (Pr.Cm hν0).op u.1 + (Pr.Rm hν0).op v.1)
  map_add' U V := by
    have hν0 : 0 < ν := by linarith
    set u₁ : ouDomain ha₀ := ⟨U.1.1, (Submodule.mem_prod.mp U.2).1⟩
    set v₁ : ouDomain ha₀ := ⟨U.1.2, (Submodule.mem_prod.mp U.2).2⟩
    set u₂ : ouDomain ha₀ := ⟨V.1.1, (Submodule.mem_prod.mp V.2).1⟩
    set v₂ : ouDomain ha₀ := ⟨V.1.2, (Submodule.mem_prod.mp V.2).2⟩
    have hgen_add : ∀ x y : ouDomain ha₀, ouGen ha₀ (x + y) = ouGen ha₀ x + ouGen ha₀ y :=
      fun x y => by
        apply (hermiteBasis ha₀).repr.injective
        refine lp.ext (funext fun n => ?_)
        simp only [repr_ouGen, Submodule.coe_add, map_add, lp.coeFn_add, Pi.add_apply]; ring
    have hdil_add : ∀ x y : ouDomain ha₀, dilOp ha₀ (x + y) = dilOp ha₀ x + dilOp ha₀ y :=
      fun x y => by
        apply (hermiteBasis ha₀).repr.injective
        refine lp.ext (funext fun n => ?_)
        simp only [repr_dilOp, dilCoeff, Submodule.coe_add, map_add, lp.coeFn_add, Pi.add_apply]; ring
    ext1
    · change (ν : ℂ) • ouGen ha₀ (u₁ + u₂) - (((a - ν * a₀) : ℝ) : ℂ) • dilOp ha₀ (u₁ + u₂) +
          Pr.Vm.op (u₁.1 + u₂.1) + Pr.Bm.op (v₁.1 + v₂.1) = _
      rw [hgen_add, hdil_add, map_add, map_add, smul_add, smul_add]
      change _ = ((ν : ℂ) • ouGen ha₀ u₁ - (((a - ν * a₀) : ℝ) : ℂ) • dilOp ha₀ u₁ +
          Pr.Vm.op u₁.1 + Pr.Bm.op v₁.1) +
        ((ν : ℂ) • ouGen ha₀ u₂ - (((a - ν * a₀) : ℝ) : ℂ) • dilOp ha₀ u₂ +
          Pr.Vm.op u₂.1 + Pr.Bm.op v₂.1)
      abel
    · change ouGen ha₀ (v₁ + v₂) - (((a - a₀) : ℝ) : ℂ) • dilOp ha₀ (v₁ + v₂) +
          (Pr.Cm hν0).op (u₁.1 + u₂.1) + (Pr.Rm hν0).op (v₁.1 + v₂.1) = _
      rw [hgen_add, hdil_add, map_add, map_add, smul_add]
      change _ = (ouGen ha₀ v₁ - (((a - a₀) : ℝ) : ℂ) • dilOp ha₀ v₁ +
          (Pr.Cm hν0).op u₁.1 + (Pr.Rm hν0).op v₁.1) +
        (ouGen ha₀ v₂ - (((a - a₀) : ℝ) : ℂ) • dilOp ha₀ v₂ +
          (Pr.Cm hν0).op u₂.1 + (Pr.Rm hν0).op v₂.1)
      abel
  map_smul' c U := by
    have hν0 : 0 < ν := by linarith
    set u : ouDomain ha₀ := ⟨U.1.1, (Submodule.mem_prod.mp U.2).1⟩
    set v : ouDomain ha₀ := ⟨U.1.2, (Submodule.mem_prod.mp U.2).2⟩
    have hgen_smul : ∀ x : ouDomain ha₀, ouGen ha₀ (c • x) = c • ouGen ha₀ x := fun x => by
      apply (hermiteBasis ha₀).repr.injective
      refine lp.ext (funext fun n => ?_)
      simp only [repr_ouGen, Submodule.coe_smul, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring
    have hdil_smul : ∀ x : ouDomain ha₀, dilOp ha₀ (c • x) = c • dilOp ha₀ x := fun x => by
      apply (hermiteBasis ha₀).repr.injective
      refine lp.ext (funext fun n => ?_)
      simp only [repr_dilOp, dilCoeff, Submodule.coe_smul, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring
    ext1
    · change (ν : ℂ) • ouGen ha₀ (c • u) - (((a - ν * a₀) : ℝ) : ℂ) • dilOp ha₀ (c • u) +
          Pr.Vm.op (c • u.1) + Pr.Bm.op (c • v.1) =
        c • ((ν : ℂ) • ouGen ha₀ u - (((a - ν * a₀) : ℝ) : ℂ) • dilOp ha₀ u +
          Pr.Vm.op u.1 + Pr.Bm.op v.1)
      rw [hgen_smul, hdil_smul, map_smul, map_smul, smul_add, smul_add, smul_sub,
        smul_comm c (ν : ℂ), smul_comm c (((a - ν * a₀) : ℝ) : ℂ)]
    · change ouGen ha₀ (c • v) - (((a - a₀) : ℝ) : ℂ) • dilOp ha₀ (c • v) +
          (Pr.Cm hν0).op (c • u.1) + (Pr.Rm hν0).op (c • v.1) =
        c • (ouGen ha₀ v - (((a - a₀) : ℝ) : ℂ) • dilOp ha₀ v +
          (Pr.Cm hν0).op u.1 + (Pr.Rm hν0).op v.1)
      rw [hgen_smul, hdil_smul, map_smul, map_smul, smul_add, smul_add, smul_sub,
        smul_comm c (((a - a₀) : ℝ) : ℂ)]

/-- At `a = a₀`, `fixedCoupledOp` equals the standard realized `coupledOp`. -/
lemma fixedCoupledOp_self {a₀ ν : ℝ} (ha₀ : 0 < a₀) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (Pr : CoupledProfile) (U : (ouDomain ha₀).prod (ouDomain ha₀)) :
    fixedCoupledOp ha₀ hν1 hν2 a₀ Pr U =
      coupledOp ha₀ hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
        (Pr.Rm (ν := ν) (by linarith)) U := by
  have hν0 : 0 < ν := by linarith
  set u : ouDomain ha₀ := ⟨U.1.1, (Submodule.mem_prod.mp U.2).1⟩
  set v : ouDomain ha₀ := ⟨U.1.2, (Submodule.mem_prod.mp U.2).2⟩
  ext1
  · change (ν : ℂ) • ouGen ha₀ u - (((a₀ - ν * a₀) : ℝ) : ℂ) • dilOp ha₀ u +
        Pr.Vm.op u.1 + Pr.Bm.op v.1 =
      commonOp ha₀ hν1 hν2 Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound u + Pr.Bm.op v.1
    rw [commonOp_eq_dil ha₀ hν1 hν2 Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound u]
    have hcoeff : a₀ - ν * a₀ = (1 - ν) * a₀ := by ring
    rw [hcoeff]; rfl
  · change ouGen ha₀ v - (((a₀ - a₀) : ℝ) : ℂ) • dilOp ha₀ v +
        (Pr.Cm hν0).op u.1 + (Pr.Rm hν0).op v.1 =
      ouGen ha₀ v + ((Pr.Cm hν0).op u.1 + (Pr.Rm hν0).op v.1)
    simp only [sub_self, Complex.ofReal_zero, zero_smul, sub_zero, add_assoc]

/-! #### 1.3 Fixed-space `L²(m_{a₀})` density `χ_β = (m_β / m_{a₀}) ψ_β` and exact adjoint eigenidentity -/

/-- Polynomial times Gaussian is integrable on the half-line. -/
private lemma integrableOn_poly_gauss {b : ℝ} (hb : 0 < b) (k : ℕ) :
    IntegrableOn (fun x : ℝ => (1 + x) ^ k * Real.exp (-b * x ^ 2)) (Ioi 0) := by
  have h1 := integrableOn_rpow_mul_exp_neg_mul_sq hb (s := (k : ℝ)) (by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)
  have h0 := integrableOn_rpow_mul_exp_neg_mul_sq hb (s := (0 : ℝ)) (by norm_num)
  refine ((h0.add h1).const_mul (2 ^ k)).mono'
    ((by fun_prop : Continuous fun x : ℝ => (1 + x) ^ k * Real.exp (-b * x ^ 2)
      ).aestronglyMeasurable.restrict) ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards with x hx
  have hx0 : 0 ≤ x := le_of_lt hx
  simp only [Pi.add_apply, Real.rpow_zero, Real.rpow_natCast]
  rw [Real.norm_of_nonneg (by positivity)]
  have hpow : (1 + x) ^ k ≤ 2 ^ k * (1 + x ^ k) := by
    rcases le_total x 1 with h | h
    · calc (1 + x) ^ k ≤ 2 ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
        _ ≤ 2 ^ k * (1 + x ^ k) := le_mul_of_one_le_right (by positivity)
            (by linarith [pow_nonneg hx0 k])
    · calc (1 + x) ^ k ≤ (2 * x) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
        _ = 2 ^ k * x ^ k := mul_pow 2 x k
        _ ≤ 2 ^ k * (1 + x ^ k) := by nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) k]
  calc (1 + x) ^ k * Real.exp (-b * x ^ 2) ≤ 2 ^ k * (1 + x ^ k) * Real.exp (-b * x ^ 2) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = 2 ^ k * (1 * Real.exp (-b * x ^ 2) + x ^ k * Real.exp (-b * x ^ 2)) := by ring

/-- For `b > 0`, any function continuous on `[0, ∞)` with polynomial growth `‖f x‖ ≤ C (1 + x)^k`
on `x ≥ R ≥ 1` has `fun x => (1 + x)^m * exp(-b x^2) * ‖f x‖` integrable on `Ioi 0`. -/
private lemma integrableOn_exp_poly_mul {b R C : ℝ} {k m : ℕ} {f : ℝ → ℂ}
    (hb : 0 < b) (hR : 1 ≤ R) (hfc : ContinuousOn f (Ici 0))
    (hfb : ∀ x ≥ R, ‖f x‖ ≤ C * (1 + x) ^ k) :
    IntegrableOn (fun x : ℝ => (1 + x) ^ m * Real.exp (-b * x ^ 2) * ‖f x‖) (Ioi 0) := by
  have hC0 : 0 ≤ C := by
    have h1 := hfb R le_rfl
    have h2 : (0 : ℝ) < (1 + R) ^ k := by positivity
    nlinarith [norm_nonneg (f R)]
  -- Bound `‖f x‖` on compact `[0, R]`
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn
    (hfc.mono (fun x hx => hx.1) : ContinuousOn f (Icc 0 R)).norm).bddAbove
  have hM0 : 0 ≤ max M 0 := le_max_right _ _
  have hfg : ∀ x ≥ 0, ‖f x‖ ≤ (max M 0 + C) * (1 + x) ^ k := by
    intro x hx
    rcases le_or_gt x R with hle | hgt
    · have h1 : ‖f x‖ ≤ M := hM ⟨x, ⟨hx, hle⟩, rfl⟩
      have h2 : 1 ≤ (1 + x) ^ k := one_le_pow₀ (by linarith)
      have h3 : max M 0 ≤ (max M 0 + C) * (1 + x) ^ k := by
        calc max M 0 ≤ max M 0 + C := le_add_of_nonneg_right hC0
          _ = (max M 0 + C) * 1 := (mul_one _).symm
          _ ≤ (max M 0 + C) * (1 + x) ^ k := mul_le_mul_of_nonneg_left h2 (by positivity)
      exact h1.trans ((le_max_left M 0).trans h3)
    · have h1 := hfb x hgt.le
      have h2 : C * (1 + x) ^ k ≤ (max M 0 + C) * (1 + x) ^ k :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hM0) (by positivity)
      exact h1.trans h2
  have hdom : IntegrableOn (fun x : ℝ => (max M 0 + C) * ((1 + x) ^ (m + k) * Real.exp (-b * x ^ 2)))
      (Ioi 0) := (integrableOn_poly_gauss hb (m + k)).const_mul (max M 0 + C)
  refine hdom.mono' ?_ ?_
  · exact (((by fun_prop : Continuous fun x : ℝ => (1 + x) ^ m * Real.exp (-b * x ^ 2)).continuousOn.mono
      Ioi_subset_Ici_self).mul (hfc.mono Ioi_subset_Ici_self).norm).aestronglyMeasurable
      measurableSet_Ioi
  · rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with x hx
    have hx0 : 0 ≤ x := le_of_lt hx
    rw [Real.norm_of_nonneg (by positivity)]
    calc (1 + x) ^ m * Real.exp (-b * x ^ 2) * ‖f x‖
        ≤ (1 + x) ^ m * Real.exp (-b * x ^ 2) * ((max M 0 + C) * (1 + x) ^ k) :=
          mul_le_mul_of_nonneg_left (hfg x hx0) (by positivity)
      _ = (max M 0 + C) * ((1 + x) ^ (m + k) * Real.exp (-b * x ^ 2)) := by
          rw [pow_add]; ring

/-- Integrability of a real function against `ouMeasure b` from weighted `Ioi 0` integrability. -/
private lemma integrable_ouMeasure_real_of {b : ℝ} {h : ℝ → ℝ}
    (hi : IntegrableOn (fun x => ouW b x * h x) (Ioi 0)) : Integrable h (ouMeasure b) := by
  unfold ouMeasure
  rw [integrable_withDensity_iff (measurable_ouDensity b)
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  refine hi.congr (ae_of_all _ fun x => ?_)
  simp only [ENNReal.toReal_ofReal (ouW_pos b x).le]; ring

/-- Integrability of a complex function against `ouMeasure b` implies weighted `Ioi 0` integrability. -/
private lemma integrableOn_ouW_mul_of_integrable {b : ℝ} (hb : 0 < b) {f : ℝ → ℂ}
    (hf : Integrable f (ouMeasure b)) :
    IntegrableOn (fun x => (ouW b x : ℂ) * f x) (Ioi 0) :=
  AgmonScalar.integrableOn_ouW_mul_complex hb hf

/-- Complex integral against `ouMeasure b` as a set integral over `Ioi 0`. -/
private lemma integral_ouMeasure_complex_eq {b : ℝ} (f : ℝ → ℂ) :
    ∫ x, f x ∂(ouMeasure b) = ∫ x in Ioi (0 : ℝ), (ouW b x : ℂ) * f x := by
  rw [integral_ouMeasure b f]
  exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by rw [Complex.real_smul]

/-- If `f` is continuous on `[0, ∞)` with polynomial growth `‖f x‖ ≤ C (1 + x)^k` on `x ≥ R ≥ 1`,
and `a > a₀ / 2`, then `x ↦ (gw a x / gw a₀ x) * f x` lies in `L²(ouMeasure a₀)`. -/
theorem chi_memLp_of_poly_tail {a a₀ R C : ℝ} {k : ℕ} {f : ℝ → ℂ}
    (_ha₀ : 0 < a₀) (h2a : a₀ / 2 < a) (hR : 1 ≤ R)
    (hfc : ContinuousOn f (Ici 0)) (hfb : ∀ x ≥ R, ‖f x‖ ≤ C * (1 + x) ^ k) :
    MemLp (fun x => ((gw a x / gw a₀ x : ℝ) : ℂ) * f x) 2 (ouMeasure a₀) := by
  have hb : 0 < (2 * a - a₀) / 2 := by linarith
  have hmeas_Ioi : AEStronglyMeasurable (fun x => ((gw a x / gw a₀ x : ℝ) : ℂ) * f x)
      (volume.restrict (Ioi 0)) := by
    have hc : ContinuousOn (fun x => ((gw a x / gw a₀ x : ℝ) : ℂ) * f x) (Ioi 0) :=
      ((Complex.continuous_ofReal.comp ((continuous_gw a).div (continuous_gw a₀)
        fun x => (gw_pos a₀ x).ne')).continuousOn.mono Ioi_subset_Ici_self).mul
        (hfc.mono Ioi_subset_Ici_self)
    exact hc.aestronglyMeasurable measurableSet_Ioi
  have hmeas : AEStronglyMeasurable (fun x => ((gw a x / gw a₀ x : ℝ) : ℂ) * f x)
      (ouMeasure a₀) := hmeas_Ioi.mono_ac (ouMeasure_ac' a₀)
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  refine integrable_ouMeasure_real_of ?_
  have hC0 : 0 ≤ C := by
    have h1 := hfb R le_rfl
    have h2 : (0 : ℝ) < (1 + R) ^ k := by positivity
    nlinarith [norm_nonneg (f R)]
  have hint := integrableOn_exp_poly_mul (b := (2 * a - a₀) / 2) (k := 2 * k) (m := 0)
    (f := fun x => ((‖f x‖ ^ 2 : ℝ) : ℂ)) hb hR
    (Complex.continuous_ofReal.comp_continuousOn (hfc.norm.pow 2)) (fun x hx => by
      rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      calc ‖f x‖ ^ 2 ≤ (C * (1 + x) ^ k) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hfb x hx) 2
        _ = C ^ 2 * (1 + x) ^ (2 * k) := by rw [mul_pow, ← pow_mul, mul_comm k 2])
  refine hint.congr_fun (fun x _ => ?_) measurableSet_Ioi
  simp only [pow_zero, one_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
    norm_mul, Real.norm_eq_abs, abs_of_pos (div_pos (gw_pos a x) (gw_pos a₀ x)), mul_pow,
    div_pow]
  have h1 : ouW a₀ x * ((gw a x) ^ 2 / (gw a₀ x) ^ 2) = Real.exp (-((2 * a - a₀) / 2) * x ^ 2) := by
    have hg0 : ouW a₀ x = gw a₀ x := by rw [ouW_eq_exp]; rfl
    rw [hg0, sq (gw a₀ x), sq (gw a x)]
    have hpos := (gw_pos a₀ x).ne'
    have h2 : gw a₀ x * (gw a x * gw a x / (gw a₀ x * gw a₀ x)) = gw a x * gw a x / gw a₀ x := by
      field_simp [hpos]
    rw [h2]; unfold gw
    rw [← Real.exp_add, ← Real.exp_sub]; congr 1; ring
  rw [← mul_assoc, h1]

/-- **Fixed-space integration by parts on `[0, R]` for an adjoint eigenrow**:
if `(p, dp, q, dq)` is a classical solution of the adjoint system on `(0, ∞)` (with `dp 0 = dq 0 = 0`,
continuous on `[0, ∞)`) and `U = (u, v) ∈ (ouDomain ha₀)²`, then for every `R ≥ 0`:
`∫₀^R ouW a x * (p x * (L_β U)_u(x) + q x * (L_β U)_v(x)) dx`
`= lamA * ∫₀^R ouW a x * (p x * u(x) + q x * v(x)) dx + B(R)`
where `B(R) = ouW a R * (ν p(R) u'(R) - (ν p'(R) + (1 - ν) a R p(R)) u(R) + q(R) v'(R) - q'(R) v(R))`. -/
private lemma fixedCoupledOp_ibp_finite {a a₀ ν lamA : ℝ} (_ha : 0 < a) (ha₀ : 0 < a₀)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (Pr : CoupledProfile)
    (hEc : Continuous Pr.E) (hFc : Continuous Pr.F)
    {p dp q dq : ℝ → ℂ}
    (hDp0 : dp 0 = 0) (hDq0 : dq 0 = 0)
    (hpc : ContinuousOn p (Ici 0)) (hqc : ContinuousOn q (Ici 0))
    (hdpc : ContinuousOn dp (Ici 0)) (hdqc : ContinuousOn dq (Ici 0))
    (hode : ∀ x, 0 < x →
      HasDerivAt p (dp x) x ∧ HasDerivAt q (dq x) x ∧
      HasDerivAt dp ((ν : ℂ)⁻¹ * ((lamA : ℂ) * p x - ((ν⁻¹ * Pr.E x : ℝ) : ℂ) * q x -
        ((Pr.μ - Pr.E x : ℝ) : ℂ) * p x + (((2 * ν - 1) * a * x : ℝ) : ℂ) * dp x +
        (((1 - ν) * a * (a * x ^ 2 - 1) : ℝ) : ℂ) * p x)) x ∧
      HasDerivAt dq (((a * x : ℝ) : ℂ) * dq x +
        ((lamA : ℂ) * q x - ((ν⁻¹ * Pr.F x : ℝ) : ℂ) * q x - ((-Pr.F x : ℝ) : ℂ) * p x)) x)
    (U : (ouDomain ha₀).prod (ouDomain ha₀)) {R : ℝ} (hR : 0 ≤ R) :
    let u : ouDomain ha₀ := ⟨U.1.1, (Submodule.mem_prod.mp U.2).1⟩
    let v : ouDomain ha₀ := ⟨U.1.2, (Submodule.mem_prod.mp U.2).2⟩
    let LU := fixedCoupledOp ha₀ hν1 hν2 a Pr U
    (∫ x in (0 : ℝ)..R, (ouW a x : ℂ) * (p x * (LU.1 : ℝ → ℂ) x + q x * (LU.2 : ℝ → ℂ) x)) =
      (lamA : ℂ) * (∫ x in (0 : ℝ)..R, (ouW a x : ℂ) *
        (p x * ouRep ha₀ u.1 x + q x * ouRep ha₀ v.1 x)) +
      (ouW a R : ℂ) * ((ν : ℂ) * p R * ouRepD ha₀ u R -
        ((ν : ℂ) * dp R + (((1 - ν) * a * R : ℝ) : ℂ) * p R) * ouRep ha₀ u.1 R +
        q R * ouRepD ha₀ v R - dq R * ouRep ha₀ v.1 R) := by
  intro u v LU
  have hν0 : 0 < ν := by linarith
  have hνc : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν0.ne'
  obtain ⟨hduc, hdu0, hdu_d, hdu_fl⟩ := ouRep_domain ha₀ u
  obtain ⟨hdvc, hdv0, hdv_d, hdv_fl⟩ := ouRep_domain ha₀ v
  have hfu := mem_formDomain_of_ouDomain ha₀ u
  have hfv := mem_formDomain_of_ouDomain ha₀ v
  obtain ⟨huc, hu_ae, -⟩ := ouRep_spec ha₀ hfu
  obtain ⟨hvc, hv_ae, -⟩ := ouRep_spec ha₀ hfv
  -- Step 1: Identify `(LU.1, LU.2)` a.e. on `Ioc 0 R` (recall `Pr.Bm.f = -Pr.F`, `Pr.Cm.f = ν⁻¹ * Pr.E`)
  have hLU1_ae : (LU.1 : ℝ → ℂ) =ᵐ[ouMeasure a₀] fun x =>
      (ν : ℂ) * (ouGen ha₀ u : ℝ → ℂ) x -
      (((a - ν * a₀) : ℝ) : ℂ) * ((x : ℂ) * ouRepD ha₀ u x) +
      ((Pr.μ - Pr.E x : ℝ) : ℂ) * ouRep ha₀ u.1 x +
      ((-Pr.F x : ℝ) : ℂ) * ouRep ha₀ v.1 x := by
    change (((ν : ℂ) • ouGen ha₀ u - (((a - ν * a₀) : ℝ) : ℂ) • dilOp ha₀ u +
        Pr.Vm.op u.1 + Pr.Bm.op v.1 : Lp ℂ 2 (ouMeasure a₀)) : ℝ → ℂ) =ᵐ[ouMeasure a₀] _
    filter_upwards [
      Lp.coeFn_add ((ν : ℂ) • ouGen ha₀ u - (((a - ν * a₀) : ℝ) : ℂ) • dilOp ha₀ u + Pr.Vm.op u.1)
        (Pr.Bm.op v.1),
      Lp.coeFn_add ((ν : ℂ) • ouGen ha₀ u - (((a - ν * a₀) : ℝ) : ℂ) • dilOp ha₀ u) (Pr.Vm.op u.1),
      Lp.coeFn_sub ((ν : ℂ) • ouGen ha₀ u) ((((a - ν * a₀) : ℝ) : ℂ) • dilOp ha₀ u),
      Lp.coeFn_smul (ν : ℂ) (ouGen ha₀ u),
      Lp.coeFn_smul (((a - ν * a₀) : ℝ) : ℂ) (dilOp ha₀ u),
      dilOp_ae ha₀ u, Pr.Vm.op_ae u.1, Pr.Bm.op_ae v.1, hu_ae, hv_ae]
      with x h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, Pi.sub_apply, h4, Pi.smul_apply, h5, Pi.smul_apply,
      h6, h7, h8, h9, h10, smul_eq_mul, smul_eq_mul]
    rfl
  have hLU2_ae : (LU.2 : ℝ → ℂ) =ᵐ[ouMeasure a₀] fun x =>
      (ouGen ha₀ v : ℝ → ℂ) x -
      (((a - a₀) : ℝ) : ℂ) * ((x : ℂ) * ouRepD ha₀ v x) +
      ((ν⁻¹ * Pr.E x : ℝ) : ℂ) * ouRep ha₀ u.1 x +
      ((ν⁻¹ * Pr.F x : ℝ) : ℂ) * ouRep ha₀ v.1 x := by
    change ((ouGen ha₀ v - (((a - a₀) : ℝ) : ℂ) • dilOp ha₀ v +
        (Pr.Cm hν0).op u.1 + (Pr.Rm hν0).op v.1 : Lp ℂ 2 (ouMeasure a₀)) : ℝ → ℂ) =ᵐ[ouMeasure a₀] _
    filter_upwards [
      Lp.coeFn_add (ouGen ha₀ v - (((a - a₀) : ℝ) : ℂ) • dilOp ha₀ v + (Pr.Cm hν0).op u.1)
        ((Pr.Rm hν0).op v.1),
      Lp.coeFn_add (ouGen ha₀ v - (((a - a₀) : ℝ) : ℂ) • dilOp ha₀ v) ((Pr.Cm hν0).op u.1),
      Lp.coeFn_sub (ouGen ha₀ v) ((((a - a₀) : ℝ) : ℂ) • dilOp ha₀ v),
      Lp.coeFn_smul (((a - a₀) : ℝ) : ℂ) (dilOp ha₀ v),
      dilOp_ae ha₀ v, (Pr.Cm hν0).op_ae u.1, (Pr.Rm hν0).op_ae v.1, hu_ae, hv_ae]
      with x h1 h2 h3 h4 h5 h6 h7 h8 h9
    rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, Pi.sub_apply, h4, Pi.smul_apply,
      h5, h6, h7, h8, h9, smul_eq_mul]
    rfl
  -- Convert `ouMeasure a₀` a.e. to `volume.restrict (Ioc 0 R)` a.e.
  have hLU_Ioc : (fun x => (ouW a x : ℂ) * (p x * (LU.1 : ℝ → ℂ) x + q x * (LU.2 : ℝ → ℂ) x)) =ᵐ[
      volume.restrict (Ioc 0 R)] fun x =>
      (ouW a x : ℂ) * (p x * ((ν : ℂ) * (ouGen ha₀ u : ℝ → ℂ) x -
        (((a - ν * a₀) : ℝ) : ℂ) * ((x : ℂ) * ouRepD ha₀ u x) +
        ((Pr.μ - Pr.E x : ℝ) : ℂ) * ouRep ha₀ u.1 x +
        ((-Pr.F x : ℝ) : ℂ) * ouRep ha₀ v.1 x) +
      q x * ((ouGen ha₀ v : ℝ → ℂ) x -
        (((a - a₀) : ℝ) : ℂ) * ((x : ℂ) * ouRepD ha₀ v x) +
        ((ν⁻¹ * Pr.E x : ℝ) : ℂ) * ouRep ha₀ u.1 x +
        ((ν⁻¹ * Pr.F x : ℝ) : ℂ) * ouRep ha₀ v.1 x)) := by
    have h1 := ae_restrict_of_ae_restrict_of_subset (show Ioc (0 : ℝ) R ⊆ Ioi 0 from fun _ hx => hx.1)
      ((ouMeasure_ac a₀).ae_le hLU1_ae)
    have h2 := ae_restrict_of_ae_restrict_of_subset (show Ioc (0 : ℝ) R ⊆ Ioi 0 from fun _ hx => hx.1)
      ((ouMeasure_ac a₀).ae_le hLU2_ae)
    filter_upwards [h1, h2] with x hx1 hx2
    rw [hx1, hx2]
  rw [intervalIntegral.integral_of_le hR, integral_congr_ae hLU_Ioc, ← intervalIntegral.integral_of_le hR]
  -- Step 2: Helper for `ouGen` IBP via `SectorGreen.Robin.prod_rule`:
  -- `∫₀^R (ouW a x / ouW a₀ x * f x) * (ouW a₀ x * (ouGen ha₀ w) x) dx`
  -- `= ouW a R * f R * ouRepD ha₀ w R - ∫₀^R ouW a x * (f' x - (a - a₀) x f x) * ouRepD ha₀ w x dx`
  have hgen_ibp : ∀ (w : ouDomain ha₀) (f f' : ℝ → ℂ),
      ContinuousOn f (Ici 0) → ContinuousOn f' (Ici 0) →
      (∀ x, 0 < x → HasDerivAt f (f' x) x) →
      (∫ x in (0 : ℝ)..R, (ouW a x : ℂ) * (f x * (ouGen ha₀ w : ℝ → ℂ) x)) =
        (ouW a R : ℂ) * f R * ouRepD ha₀ w R -
        ∫ x in (0 : ℝ)..R, (ouW a x : ℂ) *
          (f' x - (((a - a₀) * x : ℝ) : ℂ) * f x) * ouRepD ha₀ w x := by
    intro w f f' hfc hf'c hfd
    obtain ⟨hdwc, hdw0, -, hdw_fl⟩ := ouRep_domain ha₀ w
    set m : ℝ → ℂ := fun x => ((ouW a x / ouW a₀ x : ℝ) : ℂ) * f x
    set m' : ℝ → ℂ := fun x => ((ouW a x / ouW a₀ x : ℝ) : ℂ) *
      (f' x - (((a - a₀) * x : ℝ) : ℂ) * f x)
    set G : ℝ → ℂ := fun x => (ouW a₀ x : ℂ) * ouRepD ha₀ w x
    set ww : ℝ → ℂ := fun x => (ouW a₀ x : ℂ) * (ouGen ha₀ w : ℝ → ℂ) x
    have hm_d : ∀ x, 0 < x → HasDerivAt m (m' x) x := fun x hx => by
      have hrat : HasDerivAt (fun t => ouW a t / ouW a₀ t)
          (-((a - a₀) * x) * (ouW a x / ouW a₀ x)) x := by
        have heq : (fun t => ouW a t / ouW a₀ t) = fun t => Real.exp (-((a - a₀) * t ^ 2 / 2)) := by
          funext t; unfold ouW; rw [← Real.exp_sub]; congr 1; ring
        rw [heq]
        have h1 : HasDerivAt (fun t : ℝ => -((a - a₀) * t ^ 2 / 2)) (-((a - a₀) * x)) x := by
          have := ((hasDerivAt_pow 2 x).const_mul (a - a₀)).div_const 2 |>.neg
          convert this using 1; ring
        convert h1.exp using 1
        rw [mul_comm]; congr 1
        unfold ouW; rw [← Real.exp_sub]; congr 1; ring
      have := hrat.ofReal_comp.mul (hfd x hx)
      refine this.congr_deriv ?_
      simp only [m']; push_cast; ring
    have hmc : ContinuousOn m (Icc 0 R) :=
      ((Complex.continuous_ofReal.comp ((continuous_ouW a).div (continuous_ouW a₀)
        fun x => (ouW_pos a₀ x).ne')).continuousOn).mul (hfc.mono Icc_subset_Ici_self)
    have hm'c : ContinuousOn m' (Icc 0 R) :=
      ((Complex.continuous_ofReal.comp ((continuous_ouW a).div (continuous_ouW a₀)
        fun x => (ouW_pos a₀ x).ne')).continuousOn).mul
        ((hf'c.mono Icc_subset_Ici_self).sub
          ((Complex.continuous_ofReal.comp (by fun_prop)).continuousOn.mul
            (hfc.mono Icc_subset_Ici_self)))
    have hGc : ContinuousOn G (Icc 0 R) :=
      ((Complex.continuous_ofReal.comp (continuous_ouW a₀)).continuousOn).mul
        (hdwc.mono Icc_subset_Ici_self)
    have hm_ftc : ∀ r ∈ Icc 0 R, m r = m 0 + ∫ s in (0 : ℝ)..r, m' s := fun r hr => by
      have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hr.1
        (hmc.mono (Icc_subset_Icc_right hr.2))
        (fun x hx => (hm_d x hx.1).hasDerivWithinAt)
        ((hm'c.mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1)
      linear_combination -h
    have hG_ftc : ∀ r ∈ Icc 0 R, G r = G 0 + ∫ s in (0 : ℝ)..r, ww s := fun r hr => by
      have hG0 : G 0 = 0 := by simp [G, hdw0]
      rw [hG0, zero_add]
      have hfl := hdw_fl r hr.1
      dsimp only [G, ww]
      rw [hfl, setIntegral_ouMeasure_Ioc hr.1]
    have hww_int : IntegrableOn ww (Ioc 0 R) :=
      CutIdent.integrableOn_ouW_mul_Lp ha₀ (ouGen ha₀ w) R
    have hpr := SectorGreen.prod_rule hR hm_ftc hG_ftc
      (hm'c.integrableOn_Icc.mono_set Ioc_subset_Icc_self) hww_int hmc hGc
    have hG0 : G 0 = 0 := by simp [G, hdw0]
    have hGR : m R * G R = (ouW a R : ℂ) * f R * ouRepD ha₀ w R := by
      simp only [m, G]
      have hpos : (ouW a₀ R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ouW_pos a₀ R).ne'
      push_cast; field_simp [hpos]
    rw [hG0, mul_zero, sub_zero, hGR] at hpr
    have h1 : IntervalIntegrable (fun r => m' r * G r) volume 0 R :=
      (hm'c.mul hGc).intervalIntegrable_of_Icc hR
    have h2 : IntervalIntegrable (fun r => m r * ww r) volume 0 R := by
      refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr hww_int).continuousOn_mul ?_
      rwa [uIcc_of_le hR]
    rw [intervalIntegral.integral_add h1 h2] at hpr
    have emw : (∫ r in (0 : ℝ)..R, m r * ww r) =
        ∫ r in (0 : ℝ)..R, (ouW a r : ℂ) * (f r * (ouGen ha₀ w : ℝ → ℂ) r) := by
      refine intervalIntegral.integral_congr fun r _ => ?_
      simp only [m, ww]
      have hpos : (ouW a₀ r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ouW_pos a₀ r).ne'
      push_cast; field_simp [hpos]
    have em'G : (∫ r in (0 : ℝ)..R, m' r * G r) =
        ∫ r in (0 : ℝ)..R, (ouW a r : ℂ) * (f' r - (((a - a₀) * r : ℝ) : ℂ) * f r) *
          ouRepD ha₀ w r := by
      refine intervalIntegral.integral_congr fun r _ => ?_
      simp only [m', G]
      have hpos : (ouW a₀ r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ouW_pos a₀ r).ne'
      push_cast; field_simp [hpos]
    rw [emw, em'G] at hpr
    linear_combination hpr
  -- Step 3: Helper for `ouRepD` IBP via `intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le`:
  -- `∫₀^R M(x) * w'(x) dx = M(R) * w(R) - M(0) * w(0) - ∫₀^R M'(x) * w(x) dx`
  have hfirst_ibp : ∀ (w : ouDomain ha₀) (M M' : ℝ → ℂ),
      ContinuousOn M (Ici 0) → ContinuousOn M' (Ici 0) →
      (∀ x, 0 < x → HasDerivAt M (M' x) x) → M 0 = 0 →
      (∫ x in (0 : ℝ)..R, M x * ouRepD ha₀ w x) =
        M R * ouRep ha₀ w.1 R - ∫ x in (0 : ℝ)..R, M' x * ouRep ha₀ w.1 x := by
    intro w M M' hMc hM'c hMd hM0
    obtain ⟨hdwc, -, hdw_d, -⟩ := ouRep_domain ha₀ w
    have hwc := (ouRep_spec ha₀ (mem_formDomain_of_ouDomain ha₀ w)).1
    have hprod_d : ∀ x ∈ Ioo 0 R, HasDerivAt (fun t => M t * ouRep ha₀ w.1 t)
        (M' x * ouRep ha₀ w.1 x + M x * ouRepD ha₀ w x) x := fun x hx =>
      (hMd x hx.1).mul (hdw_d x hx.1)
    have h1 : IntervalIntegrable (fun x => M' x * ouRep ha₀ w.1 x) volume 0 R :=
      ((hM'c.mono Icc_subset_Ici_self).mul (hwc.mono Icc_subset_Ici_self)).intervalIntegrable_of_Icc hR
    have h2 : IntervalIntegrable (fun x => M x * ouRepD ha₀ w x) volume 0 R :=
      ((hMc.mono Icc_subset_Ici_self).mul (hdwc.mono Icc_subset_Ici_self)).intervalIntegrable_of_Icc hR
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hR
      ((hMc.mono Icc_subset_Ici_self).mul (hwc.mono Icc_subset_Ici_self))
      (fun x hx => (hprod_d x hx).hasDerivWithinAt) (h1.add h2)
    simp only [Pi.mul_apply] at hFTC
    rw [intervalIntegral.integral_add h1 h2, hM0, zero_mul, sub_zero] at hFTC
    linear_combination hFTC
  -- Step 4: Apply `hgen_ibp` to `u` with `p` and to `v` with `q`
  have hu_gen := hgen_ibp u p dp hpc hdpc (fun x hx => (hode x hx).1)
  have hv_gen := hgen_ibp v q dq hqc hdqc (fun x hx => (hode x hx).2.1)
  -- Step 5: Apply `hfirst_ibp` to `u` with `Mu(x) = ouW a x * (ν * dp x + (1 - ν) a x * p x)`
  set Mu : ℝ → ℂ := fun x =>
    (ouW a x : ℂ) * ((ν : ℂ) * dp x + (((1 - ν) * a * x : ℝ) : ℂ) * p x)
  set Mu' : ℝ → ℂ := fun x => (ouW a x : ℂ) *
    (((lamA : ℂ) - ((Pr.μ - Pr.E x : ℝ) : ℂ)) * p x - ((ν⁻¹ * Pr.E x : ℝ) : ℂ) * q x)
  have hMu_d : ∀ x, 0 < x → HasDerivAt Mu (Mu' x) x := fun x hx => by
    obtain ⟨hp1, -, hdp1, -⟩ := hode x hx
    have hw : HasDerivAt (fun t => (ouW a t : ℂ)) (((-(a * x) * ouW a x : ℝ) : ℂ)) x := by
      have h1 : HasDerivAt (ouW a) (-(a * x) * ouW a x) x := by
        have e : ouW a = gw a := funext fun t => by rw [ouW_eq_exp]; rfl
        rw [e]; convert hasDerivAt_gw a x using 1
      exact h1.ofReal_comp
    have hlin : HasDerivAt (fun t => (((1 - ν) * a * t : ℝ) : ℂ) * p t)
        ((((1 - ν) * a : ℝ) : ℂ) * p x + (((1 - ν) * a * x : ℝ) : ℂ) * dp x) x := by
      have h1 : HasDerivAt (fun t : ℝ => (((1 - ν) * a * t : ℝ) : ℂ))
          ((((1 - ν) * a : ℝ) : ℂ)) x := by
        have := ((hasDerivAt_id x).const_mul ((1 - ν) * a)).ofReal_comp
        simpa using this
      exact h1.mul hp1
    have hinner := (hdp1.const_mul (ν : ℂ)).add hlin
    refine (hw.mul hinner).congr_deriv ?_
    simp only [Mu', Pi.add_apply]; push_cast; field_simp [hνc]; ring
  have hMu_c : ContinuousOn Mu (Ici 0) :=
    ((Complex.continuous_ofReal.comp (continuous_ouW a)).continuousOn).mul
      ((continuousOn_const.mul hdpc).add
        ((Complex.continuous_ofReal.comp (by fun_prop)).continuousOn.mul hpc))
  have hMu'_c : ContinuousOn Mu' (Ici 0) :=
    ((Complex.continuous_ofReal.comp (continuous_ouW a)).continuousOn).mul
      (((continuousOn_const.sub (Complex.continuous_ofReal.comp (continuous_const.sub hEc)).continuousOn).mul hpc).sub
        ((Complex.continuous_ofReal.comp (continuous_const.mul hEc)).continuousOn.mul hqc))
  have hMu0 : Mu 0 = 0 := by simp [Mu, hDp0]
  have hu_first := hfirst_ibp u Mu Mu' hMu_c hMu'_c hMu_d hMu0
  -- Step 6: Apply `hfirst_ibp` to `v` with `Mv(x) = ouW a x * dq x`
  set Mv : ℝ → ℂ := fun x => (ouW a x : ℂ) * dq x
  set Mv' : ℝ → ℂ := fun x => (ouW a x : ℂ) *
    ((lamA : ℂ) * q x - ((ν⁻¹ * Pr.F x : ℝ) : ℂ) * q x - ((-Pr.F x : ℝ) : ℂ) * p x)
  have hMv_d : ∀ x, 0 < x → HasDerivAt Mv (Mv' x) x := fun x hx => by
    obtain ⟨-, -, -, hdq1⟩ := hode x hx
    have hw : HasDerivAt (fun t => (ouW a t : ℂ)) (((-(a * x) * ouW a x : ℝ) : ℂ)) x := by
      have h1 : HasDerivAt (ouW a) (-(a * x) * ouW a x) x := by
        have e : ouW a = gw a := funext fun t => by rw [ouW_eq_exp]; rfl
        rw [e]; convert hasDerivAt_gw a x using 1
      exact h1.ofReal_comp
    refine (hw.mul hdq1).congr_deriv ?_
    simp only [Mv']; push_cast; ring
  have hMv_c : ContinuousOn Mv (Ici 0) :=
    ((Complex.continuous_ofReal.comp (continuous_ouW a)).continuousOn).mul hdqc
  have hMv'_c : ContinuousOn Mv' (Ici 0) :=
    ((Complex.continuous_ofReal.comp (continuous_ouW a)).continuousOn).mul
      (((continuousOn_const.mul hqc).sub
        ((Complex.continuous_ofReal.comp (continuous_const.mul hFc)).continuousOn.mul hqc)).sub
        ((Complex.continuous_ofReal.comp hFc.neg).continuousOn.mul hpc))
  have hMv0 : Mv 0 = 0 := by simp [Mv, hDq0]
  have hv_first := hfirst_ibp v Mv Mv' hMv_c hMv'_c hMv_d hMv0
  -- Step 7: Combine all integrals on `[0, R]`!
  have hgen_int : ∀ (w : ouDomain ha₀) (f : ℝ → ℂ), ContinuousOn f (Ici 0) →
      IntervalIntegrable (fun x => (ouW a x : ℂ) * (f x * (ouGen ha₀ w : ℝ → ℂ) x)) volume 0 R := by
    intro w f hfc
    have h2 : IntervalIntegrable (fun x => (ouW a₀ x : ℂ) * (ouGen ha₀ w : ℝ → ℂ) x) volume 0 R :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr
        (CutIdent.integrableOn_ouW_mul_Lp ha₀ (ouGen ha₀ w) R)
    have hmc : ContinuousOn (fun x => ((ouW a x / ouW a₀ x : ℝ) : ℂ) * f x) (uIcc 0 R) := by
      rw [uIcc_of_le hR]
      exact ((Complex.continuous_ofReal.comp ((continuous_ouW a).div (continuous_ouW a₀)
        fun x => (ouW_pos a₀ x).ne')).continuousOn).mul (hfc.mono Icc_subset_Ici_self)
    refine (h2.continuousOn_mul hmc).congr fun x _ => ?_
    have hpos : (ouW a₀ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ouW_pos a₀ x).ne'
    push_cast; field_simp [hpos]
  have i_gen_u : IntervalIntegrable (fun x => (ν : ℂ) * ((ouW a x : ℂ) *
      (p x * (ouGen ha₀ u : ℝ → ℂ) x))) volume 0 R := (hgen_int u p hpc).const_mul (ν : ℂ)
  have i_gen_v : IntervalIntegrable (fun x => (ouW a x : ℂ) *
      (q x * (ouGen ha₀ v : ℝ → ℂ) x)) volume 0 R := hgen_int v q hqc
  have i_rest : IntervalIntegrable (fun x => (ouW a x : ℂ) * (
      p x * (-(((a - ν * a₀) : ℝ) : ℂ) * ((x : ℂ) * ouRepD ha₀ u x) +
        ((Pr.μ - Pr.E x : ℝ) : ℂ) * ouRep ha₀ u.1 x +
        ((-Pr.F x : ℝ) : ℂ) * ouRep ha₀ v.1 x) +
      q x * (-(((a - a₀) : ℝ) : ℂ) * ((x : ℂ) * ouRepD ha₀ v x) +
        ((ν⁻¹ * Pr.E x : ℝ) : ℂ) * ouRep ha₀ u.1 x +
        ((ν⁻¹ * Pr.F x : ℝ) : ℂ) * ouRep ha₀ v.1 x))) volume 0 R := by
    refine ContinuousOn.intervalIntegrable_of_Icc hR ?_
    have hcW : ContinuousOn (fun x => (ouW a x : ℂ)) (Icc 0 R) :=
      (Complex.continuous_ofReal.comp (continuous_ouW a)).continuousOn
    have hcx : ContinuousOn (fun x : ℝ => (x : ℂ)) (Icc 0 R) := Complex.continuous_ofReal.continuousOn
    have hcV : ContinuousOn (fun x => ((Pr.μ - Pr.E x : ℝ) : ℂ)) (Icc 0 R) :=
      (Complex.continuous_ofReal.comp (continuous_const.sub hEc)).continuousOn
    have hcB : ContinuousOn (fun x => ((-Pr.F x : ℝ) : ℂ)) (Icc 0 R) :=
      (Complex.continuous_ofReal.comp hFc.neg).continuousOn
    have hcC : ContinuousOn (fun x => ((ν⁻¹ * Pr.E x : ℝ) : ℂ)) (Icc 0 R) :=
      (Complex.continuous_ofReal.comp (continuous_const.mul hEc)).continuousOn
    have hcR : ContinuousOn (fun x => ((ν⁻¹ * Pr.F x : ℝ) : ℂ)) (Icc 0 R) :=
      (Complex.continuous_ofReal.comp (continuous_const.mul hFc)).continuousOn
    refine hcW.mul (((hpc.mono Icc_subset_Ici_self).mul
      (((continuousOn_const.mul (hcx.mul (hduc.mono Icc_subset_Ici_self))).add
        (hcV.mul (huc.mono Icc_subset_Ici_self))).add
        (hcB.mul (hvc.mono Icc_subset_Ici_self)))).add
      ((hqc.mono Icc_subset_Ici_self).mul
      (((continuousOn_const.mul (hcx.mul (hdvc.mono Icc_subset_Ici_self))).add
        (hcC.mul (huc.mono Icc_subset_Ici_self))).add
        (hcR.mul (hvc.mono Icc_subset_Ici_self)))))
  -- Rewrite LHS by splitting off the `ouGen` terms
  have hsplit : (∫ x in (0 : ℝ)..R, (ouW a x : ℂ) *
      (p x * ((ν : ℂ) * (ouGen ha₀ u : ℝ → ℂ) x -
          (((a - ν * a₀) : ℝ) : ℂ) * ((x : ℂ) * ouRepD ha₀ u x) +
          ((Pr.μ - Pr.E x : ℝ) : ℂ) * ouRep ha₀ u.1 x +
          ((-Pr.F x : ℝ) : ℂ) * ouRep ha₀ v.1 x) +
        q x * ((ouGen ha₀ v : ℝ → ℂ) x -
          (((a - a₀) : ℝ) : ℂ) * ((x : ℂ) * ouRepD ha₀ v x) +
          ((ν⁻¹ * Pr.E x : ℝ) : ℂ) * ouRep ha₀ u.1 x +
          ((ν⁻¹ * Pr.F x : ℝ) : ℂ) * ouRep ha₀ v.1 x))) =
      (ν : ℂ) * (∫ x in (0 : ℝ)..R, (ouW a x : ℂ) * (p x * (ouGen ha₀ u : ℝ → ℂ) x)) +
      (∫ x in (0 : ℝ)..R, (ouW a x : ℂ) * (q x * (ouGen ha₀ v : ℝ → ℂ) x)) +
      (∫ x in (0 : ℝ)..R, (ouW a x : ℂ) * (
        p x * (-(((a - ν * a₀) : ℝ) : ℂ) * ((x : ℂ) * ouRepD ha₀ u x) +
          ((Pr.μ - Pr.E x : ℝ) : ℂ) * ouRep ha₀ u.1 x +
          ((-Pr.F x : ℝ) : ℂ) * ouRep ha₀ v.1 x) +
        q x * (-(((a - a₀) : ℝ) : ℂ) * ((x : ℂ) * ouRepD ha₀ v x) +
          ((ν⁻¹ * Pr.E x : ℝ) : ℂ) * ouRep ha₀ u.1 x +
          ((ν⁻¹ * Pr.F x : ℝ) : ℂ) * ouRep ha₀ v.1 x))) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add i_gen_u i_gen_v,
      ← intervalIntegral.integral_add (i_gen_u.add i_gen_v) i_rest]
    refine intervalIntegral.integral_congr fun x _ => ?_; ring
  rw [hsplit, hu_gen, hv_gen]
  -- Now all remaining integrals are of continuous functions on `[0, R]`!
  have i_p' : IntervalIntegrable (fun x => (ν : ℂ) * ((ouW a x : ℂ) *
      (dp x - (((a - a₀) * x : ℝ) : ℂ) * p x) * ouRepD ha₀ u x)) volume 0 R :=
    ContinuousOn.intervalIntegrable_of_Icc hR (continuousOn_const.mul
      ((((Complex.continuous_ofReal.comp (continuous_ouW a)).continuousOn).mul
        ((hdpc.mono Icc_subset_Ici_self).sub
          ((Complex.continuous_ofReal.comp (by fun_prop)).continuousOn.mul
            (hpc.mono Icc_subset_Ici_self)))).mul (hduc.mono Icc_subset_Ici_self)))
  have i_q' : IntervalIntegrable (fun x => (ouW a x : ℂ) *
      (dq x - (((a - a₀) * x : ℝ) : ℂ) * q x) * ouRepD ha₀ v x) volume 0 R :=
    ContinuousOn.intervalIntegrable_of_Icc hR
      ((((Complex.continuous_ofReal.comp (continuous_ouW a)).continuousOn).mul
        ((hdqc.mono Icc_subset_Ici_self).sub
          ((Complex.continuous_ofReal.comp (by fun_prop)).continuousOn.mul
            (hqc.mono Icc_subset_Ici_self)))).mul (hdvc.mono Icc_subset_Ici_self))
  have i_Mu : IntervalIntegrable (fun x => Mu x * ouRepD ha₀ u x) volume 0 R :=
    ((hMu_c.mono Icc_subset_Ici_self).mul (hduc.mono Icc_subset_Ici_self)).intervalIntegrable_of_Icc hR
  have i_Mv : IntervalIntegrable (fun x => Mv x * ouRepD ha₀ v x) volume 0 R :=
    ((hMv_c.mono Icc_subset_Ici_self).mul (hdvc.mono Icc_subset_Ici_self)).intervalIntegrable_of_Icc hR
  have i_Mu' : IntervalIntegrable (fun x => Mu' x * ouRep ha₀ u.1 x) volume 0 R :=
    ((hMu'_c.mono Icc_subset_Ici_self).mul (huc.mono Icc_subset_Ici_self)).intervalIntegrable_of_Icc hR
  have i_Mv' : IntervalIntegrable (fun x => Mv' x * ouRep ha₀ v.1 x) volume 0 R :=
    ((hMv'_c.mono Icc_subset_Ici_self).mul (hvc.mono Icc_subset_Ici_self)).intervalIntegrable_of_Icc hR
  -- Pointwise algebraic cancellation of the continuous integrands
  have hcancel : (∫ x in (0 : ℝ)..R, (ouW a x : ℂ) * (
        p x * (-(((a - ν * a₀) : ℝ) : ℂ) * ((x : ℂ) * ouRepD ha₀ u x) +
          ((Pr.μ - Pr.E x : ℝ) : ℂ) * ouRep ha₀ u.1 x +
          ((-Pr.F x : ℝ) : ℂ) * ouRep ha₀ v.1 x) +
        q x * (-(((a - a₀) : ℝ) : ℂ) * ((x : ℂ) * ouRepD ha₀ v x) +
          ((ν⁻¹ * Pr.E x : ℝ) : ℂ) * ouRep ha₀ u.1 x +
          ((ν⁻¹ * Pr.F x : ℝ) : ℂ) * ouRep ha₀ v.1 x))) -
      (ν : ℂ) * (∫ x in (0 : ℝ)..R, (ouW a x : ℂ) *
        (dp x - (((a - a₀) * x : ℝ) : ℂ) * p x) * ouRepD ha₀ u x) -
      (∫ x in (0 : ℝ)..R, (ouW a x : ℂ) *
        (dq x - (((a - a₀) * x : ℝ) : ℂ) * q x) * ouRepD ha₀ v x) +
      (∫ x in (0 : ℝ)..R, Mu x * ouRepD ha₀ u x) +
      (∫ x in (0 : ℝ)..R, Mv x * ouRepD ha₀ v x) +
      (∫ x in (0 : ℝ)..R, Mu' x * ouRep ha₀ u.1 x) +
      (∫ x in (0 : ℝ)..R, Mv' x * ouRep ha₀ v.1 x) =
      (lamA : ℂ) * (∫ x in (0 : ℝ)..R, (ouW a x : ℂ) *
        (p x * ouRep ha₀ u.1 x + q x * ouRep ha₀ v.1 x)) := by
    rw [← intervalIntegral.integral_const_mul (ν : ℂ),
      ← intervalIntegral.integral_const_mul (lamA : ℂ),
      ← intervalIntegral.integral_sub i_rest i_p',
      ← intervalIntegral.integral_sub (i_rest.sub i_p') i_q',
      ← intervalIntegral.integral_add ((i_rest.sub i_p').sub i_q') i_Mu,
      ← intervalIntegral.integral_add (((i_rest.sub i_p').sub i_q').add i_Mu) i_Mv,
      ← intervalIntegral.integral_add ((((i_rest.sub i_p').sub i_q').add i_Mu).add i_Mv) i_Mu',
      ← intervalIntegral.integral_add (((((i_rest.sub i_p').sub i_q').add i_Mu).add i_Mv).add i_Mu') i_Mv']
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [Mu, Mu', Mv, Mv']; push_cast; ring
  have hMu_val : Mu R = (ouW a R : ℂ) * ((ν : ℂ) * dp R + (((1 - ν) * a * R : ℝ) : ℂ) * p R) := rfl
  have hMv_val : Mv R = (ouW a R : ℂ) * dq R := rfl
  linear_combination hcancel - hu_first - hv_first - ouRep ha₀ u.1 R * hMu_val -
    ouRep ha₀ v.1 R * hMv_val

/-- **Exact adjoint eigenidentity on the ENTIRE fixed domain `𝓓₀ = (ouDomain ha₀)²`**
(Lemma `ampparamv4:functional`, with NO Gaussian-space identification and NO extra graph-density
hypothesis): whenever `a > a₀ / 2`, the fixed-space functional `ℓ_χ` defined by
`χ_β = (m_β / m_{a₀}) (p, q)` satisfies `ℓ_χ (fixedCoupledOp U) = lamA * ℓ_χ U` for every
`U ∈ (ouDomain ha₀)²`. -/
theorem chi_eigenrow_on_fixedDomain {a a₀ ν lamA R₀ C₀ : ℝ}
    (ha : 0 < a) (ha₀ : 0 < a₀) (h2a : a₀ / 2 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (Pr : CoupledProfile) (hEc : Continuous Pr.E) (hFc : Continuous Pr.F)
    {p dp q dq : ℝ → ℂ}
    (hpreal : ∀ x ≥ 0, conj (p x) = p x) (hqreal : ∀ x ≥ 0, conj (q x) = q x)
    (hDp0 : dp 0 = 0) (hDq0 : dq 0 = 0)
    (hpc : ContinuousOn p (Ici 0)) (hqc : ContinuousOn q (Ici 0))
    (hdpc : ContinuousOn dp (Ici 0)) (hdqc : ContinuousOn dq (Ici 0))
    (hR₀ : 1 ≤ R₀)
    (htail : ∀ x ≥ R₀, ‖p x‖ ≤ C₀ * (1 + x) ∧ ‖q x‖ ≤ C₀ * (1 + x) ∧
      ‖dp x‖ ≤ C₀ * (1 + x) ∧ ‖dq x‖ ≤ C₀ * (1 + x))
    (hode : ∀ x, 0 < x →
      HasDerivAt p (dp x) x ∧ HasDerivAt q (dq x) x ∧
      HasDerivAt dp ((ν : ℂ)⁻¹ * ((lamA : ℂ) * p x - ((ν⁻¹ * Pr.E x : ℝ) : ℂ) * q x -
        ((Pr.μ - Pr.E x : ℝ) : ℂ) * p x + (((2 * ν - 1) * a * x : ℝ) : ℂ) * dp x +
        (((1 - ν) * a * (a * x ^ 2 - 1) : ℝ) : ℂ) * p x)) x ∧
      HasDerivAt dq (((a * x : ℝ) : ℂ) * dq x +
        ((lamA : ℂ) * q x - ((ν⁻¹ * Pr.F x : ℝ) : ℂ) * q x - ((-Pr.F x : ℝ) : ℂ) * p x)) x) :
    let χu : ℝ → ℂ := fun x => ((gw a x / gw a₀ x : ℝ) : ℂ) * p x
    let χv : ℝ → ℂ := fun x => ((gw a x / gw a₀ x : ℝ) : ℂ) * q x
    ∃ (hχu : MemLp χu 2 (ouMeasure a₀)) (hχv : MemLp χv 2 (ouMeasure a₀)),
      let ℓχ : (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) →L[ℂ] ℂ :=
        (innerSL ℂ (hχu.toLp χu)).comp (ContinuousLinearMap.fst ℂ _ _) +
        (innerSL ℂ (hχv.toLp χv)).comp (ContinuousLinearMap.snd ℂ _ _)
      ∀ U : (ouDomain ha₀).prod (ouDomain ha₀),
        ℓχ (fixedCoupledOp ha₀ hν1 hν2 a Pr U) = (lamA : ℂ) * ℓχ U.1 := by
  intro χu χv
  have hχu : MemLp χu 2 (ouMeasure a₀) :=
    chi_memLp_of_poly_tail (k := 1) ha₀ h2a hR₀ hpc (fun x hx => by
      simpa only [pow_one] using (htail x hx).1)
  have hχv : MemLp χv 2 (ouMeasure a₀) :=
    chi_memLp_of_poly_tail (k := 1) ha₀ h2a hR₀ hqc (fun x hx => by
      simpa only [pow_one] using (htail x hx).2.1)
  refine ⟨hχu, hχv, fun U => ?_⟩
  set u : ouDomain ha₀ := ⟨U.1.1, (Submodule.mem_prod.mp U.2).1⟩
  set v : ouDomain ha₀ := ⟨U.1.2, (Submodule.mem_prod.mp U.2).2⟩
  set LU := fixedCoupledOp ha₀ hν1 hν2 a Pr U
  -- Rewrite inner products as integrals over `Ioi 0` against `ouW a`
  have hinner_eq : ∀ (g : Lp ℂ 2 (ouMeasure a₀)) (f : ℝ → ℂ) (hf : MemLp (fun x =>
      ((gw a x / gw a₀ x : ℝ) : ℂ) * f x) 2 (ouMeasure a₀))
      (hfreal : ∀ x ≥ 0, conj (f x) = f x),
      inner ℂ (hf.toLp (fun x => ((gw a x / gw a₀ x : ℝ) : ℂ) * f x)) g =
        ∫ x in Ioi (0 : ℝ), (ouW a x : ℂ) * (f x * (g : ℝ → ℂ) x) := by
    intro g f hf hfreal
    rw [L2.inner_def, integral_ouMeasure_complex_eq]
    refine setIntegral_congr_ae measurableSet_Ioi ?_
    have hae := (ouMeasure_ac a₀).ae_le hf.coeFn_toLp
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hae] with x hx hx0
    have hpos : (ouW a₀ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ouW_pos a₀ x).ne'
    have hgw : ouW a x = gw a x := by rw [ouW_eq_exp]; rfl
    have hgw0 : ouW a₀ x = gw a₀ x := by rw [ouW_eq_exp]; rfl
    rw [hx hx0, RCLike.inner_apply, map_mul, Complex.conj_ofReal, hfreal x hx0.le, ← hgw, ← hgw0]
    push_cast; field_simp [hpos]
  have hint_prod : ∀ (f : ℝ → ℂ) (hf : MemLp (fun x => ((gw a x / gw a₀ x : ℝ) : ℂ) * f x) 2 (ouMeasure a₀))
      (g : ℝ → ℂ) (hg : MemLp g 2 (ouMeasure a₀)),
      IntegrableOn (fun x => (ouW a x : ℂ) * (f x * g x)) (Ioi 0) := by
    intro f hf g hg
    have h := integrableOn_ouW_mul_of_integrable ha₀ (hf.integrable_mul hg)
    refine h.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    have hpos : (ouW a₀ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ouW_pos a₀ x).ne'
    have hgw : ouW a x = gw a x := by rw [ouW_eq_exp]; rfl
    have hgw0 : ouW a₀ x = gw a₀ x := by rw [ouW_eq_exp]; rfl
    simp only [Pi.mul_apply, ← hgw, ← hgw0]; push_cast; field_simp [hpos]
  have hLHS_int : (inner ℂ (hχu.toLp χu) LU.1 + inner ℂ (hχv.toLp χv) LU.2) =
      ∫ x in Ioi (0 : ℝ), (ouW a x : ℂ) * (p x * (LU.1 : ℝ → ℂ) x + q x * (LU.2 : ℝ → ℂ) x) := by
    rw [hinner_eq LU.1 p hχu hpreal, hinner_eq LU.2 q hχv hqreal,
      ← integral_add (hint_prod p hχu _ (Lp.memLp LU.1)) (hint_prod q hχv _ (Lp.memLp LU.2))]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
  have hRHS_int : (inner ℂ (hχu.toLp χu) U.1.1 + inner ℂ (hχv.toLp χv) U.1.2) =
      ∫ x in Ioi (0 : ℝ), (ouW a x : ℂ) *
        (p x * ouRep ha₀ u.1 x + q x * ouRep ha₀ v.1 x) := by
    rw [hinner_eq U.1.1 p hχu hpreal, hinner_eq U.1.2 q hχv hqreal,
      ← integral_add (hint_prod p hχu _ (Lp.memLp U.1.1)) (hint_prod q hχv _ (Lp.memLp U.1.2))]
    refine setIntegral_congr_ae measurableSet_Ioi ?_
    have hu_ae := (ouMeasure_ac a₀).ae_le (ouRep_spec ha₀ (mem_formDomain_of_ouDomain ha₀ u)).2.1
    have hv_ae := (ouMeasure_ac a₀).ae_le (ouRep_spec ha₀ (mem_formDomain_of_ouDomain ha₀ v)).2.1
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hu_ae,
      (ae_restrict_iff' measurableSet_Ioi).mp hv_ae] with x hx1 hx2 hx0
    rw [hx1 hx0, hx2 hx0]; ring
  have hi_L : IntegrableOn (fun x => (ouW a x : ℂ) *
      (p x * (LU.1 : ℝ → ℂ) x + q x * (LU.2 : ℝ → ℂ) x)) (Ioi 0) :=
    ((hint_prod p hχu _ (Lp.memLp LU.1)).add (hint_prod q hχv _ (Lp.memLp LU.2))).congr_fun
      (fun x _ => by simp only [Pi.add_apply]; ring) measurableSet_Ioi
  have hu_mem : MemLp (ouRep ha₀ u.1) 2 (ouMeasure a₀) :=
    (Lp.memLp u.1).ae_eq (ouRep_spec ha₀ (mem_formDomain_of_ouDomain ha₀ u)).2.1
  have hv_mem : MemLp (ouRep ha₀ v.1) 2 (ouMeasure a₀) :=
    (Lp.memLp v.1).ae_eq (ouRep_spec ha₀ (mem_formDomain_of_ouDomain ha₀ v)).2.1
  have hi_R : IntegrableOn (fun x => (ouW a x : ℂ) *
      (p x * ouRep ha₀ u.1 x + q x * ouRep ha₀ v.1 x)) (Ioi 0) :=
    ((hint_prod p hχu _ hu_mem).add (hint_prod q hχv _ hv_mem)).congr_fun
      (fun x _ => by simp only [Pi.add_apply]; ring) measurableSet_Ioi
  -- Integrability of the boundary term `B(R)` on `Ioi 0`
  set B : ℝ → ℂ := fun R => (ouW a R : ℂ) * ((ν : ℂ) * p R * ouRepD ha₀ u R -
    ((ν : ℂ) * dp R + (((1 - ν) * a * R : ℝ) : ℂ) * p R) * ouRep ha₀ u.1 R +
    q R * ouRepD ha₀ v R - dq R * ouRep ha₀ v.1 R)
  have hB_term : ∀ (f g : ℝ → ℂ) (k : ℕ) (Cf : ℝ),
      ContinuousOn f (Ici 0) → (∀ x ≥ R₀, ‖f x‖ ≤ Cf * (1 + x) ^ k) →
      MemLp g 2 (ouMeasure a₀) →
      IntegrableOn (fun x => (ouW a x : ℂ) * (f x * g x)) (Ioi 0) := fun f g k Cf hfc hfb hg =>
    hint_prod f (chi_memLp_of_poly_tail ha₀ h2a hR₀ hfc hfb) g hg
  have hdu_mem : MemLp (ouRepD ha₀ u) 2 (ouMeasure a₀) := (ouRepD_L2 ha₀ u).1
  have hdv_mem : MemLp (ouRepD ha₀ v) 2 (ouMeasure a₀) := (ouRepD_L2 ha₀ v).1
  have hC₀0 : 0 ≤ C₀ := by
    have h1 := (htail R₀ le_rfl).1; nlinarith [norm_nonneg (p R₀)]
  have hB_int : IntegrableOn B (Ioi 0) := by
    have b1 := (hB_term p (ouRepD ha₀ u) 1 C₀ hpc
      (fun x hx => by simpa only [pow_one] using (htail x hx).1) hdu_mem).const_mul (ν : ℂ)
    have b2 := (hB_term dp (ouRep ha₀ u.1) 1 C₀ hdpc
      (fun x hx => by simpa only [pow_one] using (htail x hx).2.2.1) hu_mem).const_mul (ν : ℂ)
    have b3 := (hB_term (fun x => (x : ℂ) * p x) (ouRep ha₀ u.1) 2 C₀
      (Complex.continuous_ofReal.continuousOn.mul hpc)
      (fun x hx => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        calc x * ‖p x‖ ≤ (1 + x) * (C₀ * (1 + x)) :=
              mul_le_mul (by linarith) (htail x hx).1 (norm_nonneg _) (by linarith)
          _ = C₀ * (1 + x) ^ 2 := by ring) hu_mem).const_mul (((1 - ν) * a : ℝ) : ℂ)
    have b4 := hB_term q (ouRepD ha₀ v) 1 C₀ hqc
      (fun x hx => by simpa only [pow_one] using (htail x hx).2.1) hdv_mem
    have b5 := hB_term dq (ouRep ha₀ v.1) 1 C₀ hdqc
      (fun x hx => by simpa only [pow_one] using (htail x hx).2.2.2) hv_mem
    refine ((((b1.sub b2).sub b3).add b4).sub b5).congr (ae_of_all _ fun x => ?_)
    simp only [B, Pi.add_apply, Pi.sub_apply]; push_cast; ring
  -- Take `R → ∞` via `exists_small_of_integrableOn`
  change inner ℂ (hχu.toLp χu) LU.1 + inner ℂ (hχv.toLp χv) LU.2 =
    (lamA : ℂ) * (inner ℂ (hχu.toLp χu) U.1.1 + inner ℂ (hχv.toLp χv) U.1.2)
  rw [hLHS_int, hRHS_int]
  set Δ : ℂ := (∫ x in Ioi (0 : ℝ), (ouW a x : ℂ) *
      (p x * (LU.1 : ℝ → ℂ) x + q x * (LU.2 : ℝ → ℂ) x)) -
    (lamA : ℂ) * (∫ x in Ioi (0 : ℝ), (ouW a x : ℂ) *
      (p x * ouRep ha₀ u.1 x + q x * ouRep ha₀ v.1 x))
  have hlim : Tendsto B atTop (𝓝 Δ) := by
    have h1 := intervalIntegral_tendsto_integral_Ioi 0 hi_L tendsto_id
    have h2 := (intervalIntegral_tendsto_integral_Ioi 0 hi_R tendsto_id).const_mul (lamA : ℂ)
    have h3 := h1.sub h2
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    have hibp := fixedCoupledOp_ibp_finite ha ha₀ hν1 hν2 Pr hEc hFc hDp0 hDq0 hpc hqc hdpc hdqc
      hode U hR
    dsimp only [id_eq, B, u, v, LU] at hibp ⊢
    linear_combination hibp
  have hΔ0 : Δ = 0 := by
    by_contra hne
    have hpos : 0 < ‖Δ‖ / 2 := by positivity
    obtain ⟨X₁, hX₁⟩ := (Metric.tendsto_atTop.mp hlim) (‖Δ‖ / 2) hpos
    obtain ⟨X, hX1, -, hX3⟩ := CutIdent.exists_small_of_integrableOn hB_int (ε := ‖Δ‖ / 4)
      (by positivity) (max X₁ 0)
    have h1 := hX₁ X ((le_max_left _ _).trans hX1)
    rw [dist_eq_norm] at h1
    have h2 : ‖Δ‖ ≤ ‖B X - Δ‖ + ‖B X‖ := by
      calc ‖Δ‖ = ‖-(B X - Δ) + B X‖ := by ring_nf
        _ ≤ ‖-(B X - Δ)‖ + ‖B X‖ := norm_add_le _ _
        _ = ‖B X - Δ‖ + ‖B X‖ := by rw [norm_neg]
    linarith
  exact sub_eq_zero.mp hΔ0

/-- **Uniqueness of the rank-one dual row** (`ampparamv4:functional`):
if `Π = rieszP R c r` is a rank-one Riesz projection for `T : D →ₗ[ℂ] E` around `lam` with
eigenvector `φ ∈ D` (`(φ : E) ≠ 0`, `T φ = lam • φ`), `ev : E →L[ℂ] ℂ` satisfies `ev φ = 1`,
and `ℓχ : E →L[ℂ] ℂ` is any continuous eigenrow (`∀ u : D, ℓχ (T u) = lam * ℓχ u`) normalized by
`ℓχ φ = 1`, then `ℓχ = ev ∘ Π`. -/
theorem ampRow_eq_core_row {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {U : Set ℂ} {R : ℂ → E →L[ℂ] E}
    (H : IsResolventOn T U R) {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hS : sphere c r ⊆ U) (hRc : ContinuousOn R (sphere c r))
    (hrank : Module.finrank ℂ (LinearMap.range (rieszP R c r : E →ₗ[ℂ] E)) = 1)
    {lam : ℂ} (hin : dist lam c < r) (φ : D) (hφ0 : (φ : E) ≠ 0) (hφ : T φ = lam • (φ : E))
    (ev ℓχ : E →L[ℂ] ℂ) (hev1 : ev φ = 1) (hℓ1 : ℓχ φ = 1)
    (hℓe : ∀ u : D, ℓχ (T u) = lam * ℓχ u) :
    ℓχ = ev.comp (rieszP R c r) := by
  have hPφ : rieszP R c r φ = φ := rieszP_eigen_in H hr hS hRc φ hφ hin
  obtain ⟨ψ, hψ, hψφ⟩ := exists_row_of_rank_one hrank hPφ hφ0
  have hℓfix : ∀ g, ℓχ (rieszP R c r g) = ℓχ g := fun g =>
    (functional_rieszP H hr hS hRc ℓχ hℓe g).1 hin
  have hevfix : ∀ g, (ev.comp (rieszP R c r)) (rieszP R c r g) = (ev.comp (rieszP R c r)) g := by
    intro g
    simp only [ContinuousLinearMap.comp_apply]
    rw [hψ g, map_smul, hPφ]
  have hevφ : (ev.comp (rieszP R c r)) φ = 1 := by
    simp only [ContinuousLinearMap.comp_apply, hPφ, hev1]
  exact rank_one_dual_unique hrank hPφ hφ0 ℓχ (ev.comp (rieszP R c r)) hℓfix hevfix (by rw [hℓ1, hevφ])

/-! #### 1.4 Equation `(ampparamv4:rowconvention)`: moving-weight functional derivative -/

/-- Pointwise differentiation of the moving-weight fixed-space density
`χ(β, x) = (m_β(x) / m_{β₀}(x)) ψ(β, x) = exp(-(a(β) - a₀) x² / 2) ψ(β, x)` at `β₀` where
`a(β₀) = a₀`: with logarithmic derivatives `dot = β₀ ∂_β`,
`χ̇(β₀, x) = ψ̇(β₀, x) - (1/2) ȧ x² ψ(β₀, x)`. -/
theorem moving_weight_pointwise_deriv {a : ℝ → ℝ} {ψ : ℝ → ℂ} {a₀ ad x β₀ : ℝ} {ψd : ℂ}
    (ha0 : a β₀ = a₀) (ha : HasDerivAt a ad β₀) (hψ : HasDerivAt ψ ψd β₀) :
    HasDerivAt (fun β => ((gw (a β) x / gw a₀ x : ℝ) : ℂ) * ψ β)
      (ψd - ((ad / 2 * x ^ 2 : ℝ) : ℂ) * ψ β₀) β₀ := by
  have heq : ∀ β, ((gw (a β) x / gw a₀ x : ℝ) : ℂ) =
      ((Real.exp (-((a β - a₀) * x ^ 2 / 2)) : ℝ) : ℂ) := fun β => by
    congr 1; unfold gw; rw [← Real.exp_sub]; congr 1; ring
  simp_rw [heq]
  have h1 : HasDerivAt (fun β => -((a β - a₀) * x ^ 2 / 2)) (-(ad * x ^ 2 / 2)) β₀ :=
    (((ha.sub_const a₀).mul_const (x ^ 2)).div_const 2).neg
  have h2 := h1.exp.ofReal_comp
  have h3 := h2.mul hψ
  refine h3.congr_deriv ?_
  rw [ha0]; simp only [sub_self, zero_mul, zero_div, neg_zero, Real.exp_zero, Complex.ofReal_one,
    one_mul]
  push_cast; ring

set_option maxHeartbeats 800000 in
/-- **Equation `(ampparamv4:rowconvention)` on compactly supported inputs from functional
`C¹` regularity alone**:
suppose `ℓ : ℝ → (𝓗₀ × 𝓗₀) →L[ℂ] ℂ` is differentiable at `β₀` with logarithmic derivative
`ℓ̇ = β₀ • ℓ'(β₀)` (`HasDerivAt ℓ (β₀⁻¹ • ℓd) β₀`), `a : ℝ → ℝ` has `a β₀ = a₀` and
`HasDerivAt a (β₀⁻¹ * ad) β₀` (`β₀ ≠ 0`), and `χ : ℝ → 𝓗₀ × 𝓗₀` is the unique Riesz
representative of `ℓ` (`ℓ β U = ⟨χ β, U⟩_{𝓗₀ × 𝓗₀}`).
Then:
1. `χ` is differentiable at `β₀` in `𝓗₀ × 𝓗₀` with `β₀ ∂_β`-derivative `χd` representing `ℓd`
   globally (`ℓd U = ⟨χd, U⟩_{𝓗₀ × 𝓗₀}`).
2. For every compact cutoff `R ≥ 0`, define the truncated physical density
   `ψ_R(β) := (1_{[0, R]} · (m_{a₀} / m_{a(β)})) • χ(β)` in `𝓗₀ × 𝓗₀`.
   Then `ψ_R` is differentiable at `β₀` in `𝓗₀ × 𝓗₀` with `β₀ ∂_β`-derivative
   `ψd_R = 1_{[0, R]} • χd + ((ad / 2) x² · 1_{[0, R]}) • χ(β₀)`.
3. Consequently, for every `U = (U_u, U_v) ∈ 𝓗₀ × 𝓗₀` supported inside `[0, R]` (in particular
   every compactly supported continuous or smooth input),
   `ℓd U = ∫₀^∞ (conj (ψd_R.1 x - (ad / 2 * x²) * ψ_R(β₀).1 x) * U_u x`
   `           + conj (ψd_R.2 x - (ad / 2 * x²) * ψ_R(β₀).2 x) * U_v x) * gw a₀ x dx`,
   exhibiting the exact combined density `ψ̇_β - (1/2) ȧ x² ψ_β` of `(ampparamv4:rowconvention)`. -/
theorem ampRow_moving_weight_deriv {a₀ β₀ ad : ℝ} (ha₀ : 0 < a₀) (_hβ₀ : β₀ ≠ 0)
    {a : ℝ → ℝ} (ha_eq : a β₀ = a₀) (ha_d : HasDerivAt a (β₀⁻¹ * ad) β₀)
    {ℓ : ℝ → (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) →L[ℂ] ℂ}
    {ℓd : (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) →L[ℂ] ℂ}
    (hℓ : HasDerivAt ℓ (β₀⁻¹ • ℓd) β₀) :
    let H₀ := Lp ℂ 2 (ouMeasure a₀)
    let χ : ℝ → H₀ × H₀ := fun β =>
      ((InnerProductSpace.toDual ℂ H₀).symm (ℓ β |>.comp (ContinuousLinearMap.inl ℂ H₀ H₀)),
       (InnerProductSpace.toDual ℂ H₀).symm (ℓ β |>.comp (ContinuousLinearMap.inr ℂ H₀ H₀)))
    let χd : H₀ × H₀ :=
      ((InnerProductSpace.toDual ℂ H₀).symm (ℓd.comp (ContinuousLinearMap.inl ℂ H₀ H₀)),
       (InnerProductSpace.toDual ℂ H₀).symm (ℓd.comp (ContinuousLinearMap.inr ℂ H₀ H₀)))
    HasDerivAt χ (β₀⁻¹ • χd) β₀ ∧
    (∀ U : H₀ × H₀, ℓd U = inner ℂ χd.1 U.1 + inner ℂ χd.2 U.2) ∧
    (∀ R : ℝ, 0 ≤ R →
      let wMult : ℝ → Mult := fun β =>
        ⟨Set.indicator (Icc 0 R) (fun x => Real.exp ((a β - a₀) * x ^ 2 / 2)),
         (Real.continuous_exp.comp (by fun_prop)).measurable.indicator measurableSet_Icc,
         Real.exp (|a β - a₀| * R ^ 2 / 2), (Real.exp_pos _).le, fun x => by
           by_cases hx : x ∈ Icc 0 R
           · rw [Set.indicator_of_mem hx, abs_of_pos (Real.exp_pos _)]
             apply Real.exp_le_exp.mpr
             have hx2 : x ^ 2 ≤ R ^ 2 := by nlinarith [hx.1, hx.2]
             have h1 : (a β - a₀) * x ^ 2 ≤ |a β - a₀| * R ^ 2 :=
               calc (a β - a₀) * x ^ 2 ≤ |a β - a₀| * x ^ 2 :=
                     mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
                 _ ≤ |a β - a₀| * R ^ 2 := mul_le_mul_of_nonneg_left hx2 (abs_nonneg _)
             linarith
           · rw [Set.indicator_of_notMem hx, abs_zero]; exact (Real.exp_pos _).le⟩
      let x2Mult : Mult :=
        ⟨Set.indicator (Icc 0 R) (fun x => ad / 2 * x ^ 2),
         (by fun_prop : Continuous fun x : ℝ => ad / 2 * x ^ 2).measurable.indicator measurableSet_Icc,
         |ad| / 2 * R ^ 2, by positivity, fun x => by
           by_cases hx : x ∈ Icc 0 R
           · rw [Set.indicator_of_mem hx, abs_mul, abs_div, abs_two, abs_of_nonneg (sq_nonneg x)]
             have hx2 : x ^ 2 ≤ R ^ 2 := by nlinarith [hx.1, hx.2]
             exact mul_le_mul_of_nonneg_left hx2 (by positivity)
           · rw [Set.indicator_of_notMem hx, abs_zero]; positivity⟩
      let ψR : ℝ → H₀ × H₀ := fun β => ((wMult β).op (χ β).1, (wMult β).op (χ β).2)
      let ψdR : H₀ × H₀ :=
        ((wMult β₀).op χd.1 + x2Mult.op (χ β₀).1,
         (wMult β₀).op χd.2 + x2Mult.op (χ β₀).2)
      HasDerivAt ψR (β₀⁻¹ • ψdR) β₀ ∧
      ∀ U : H₀ × H₀,
        (∀ᵐ x ∂(ouMeasure a₀), R < x → (U.1 : ℝ → ℂ) x = 0 ∧ (U.2 : ℝ → ℂ) x = 0) →
        ℓd U = ∫ x in Ioi (0 : ℝ),
          (conj ((ψdR.1 : ℝ → ℂ) x - ((ad / 2 * x ^ 2 : ℝ) : ℂ) * ((ψR β₀).1 : ℝ → ℂ) x) *
              (U.1 : ℝ → ℂ) x +
           conj ((ψdR.2 : ℝ → ℂ) x - ((ad / 2 * x ^ 2 : ℝ) : ℂ) * ((ψR β₀).2 : ℝ → ℂ) x) *
              (U.2 : ℝ → ℂ) x) * (gw a₀ x : ℂ)) := by
  intro H₀ χ χd
  -- Step 1: Differentiability of Riesz representative `χ` (note `toDual.symm` is conjugate-linear,
  -- hence continuous `ℝ`-linear with norm `≤ 1`!)
  let J₁ : ((H₀ × H₀) →L[ℂ] ℂ) →L[ℝ] H₀ :=
    LinearMap.mkContinuous
      { toFun := fun φ => (InnerProductSpace.toDual ℂ H₀).symm (φ.comp (ContinuousLinearMap.inl ℂ H₀ H₀))
        map_add' := fun φ₁ φ₂ => by
          have : (φ₁ + φ₂).comp (ContinuousLinearMap.inl ℂ H₀ H₀) =
              φ₁.comp (ContinuousLinearMap.inl ℂ H₀ H₀) + φ₂.comp (ContinuousLinearMap.inl ℂ H₀ H₀) := by
            ext u; simp
          rw [this, map_add]
        map_smul' := fun r φ => by
          have h1 : ((r • φ).comp (ContinuousLinearMap.inl ℂ H₀ H₀)) =
              (r : ℂ) • (φ.comp (ContinuousLinearMap.inl ℂ H₀ H₀)) := by
            ext u; simp [Complex.real_smul]
          rw [h1, map_smulₛₗ]
          simp only [Complex.conj_ofReal, RingHom.id_apply, Complex.coe_smul]
          rfl }
      1 (fun φ => by
        change ‖(InnerProductSpace.toDual ℂ H₀).symm (φ.comp (ContinuousLinearMap.inl ℂ H₀ H₀))‖ ≤
          1 * ‖φ‖
        rw [LinearIsometryEquiv.norm_map, one_mul]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_of_le_one_right (norm_nonneg _)
            (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
              simp [Prod.norm_def])))
  let J₂ : ((H₀ × H₀) →L[ℂ] ℂ) →L[ℝ] H₀ :=
    LinearMap.mkContinuous
      { toFun := fun φ => (InnerProductSpace.toDual ℂ H₀).symm (φ.comp (ContinuousLinearMap.inr ℂ H₀ H₀))
        map_add' := fun φ₁ φ₂ => by
          have : (φ₁ + φ₂).comp (ContinuousLinearMap.inr ℂ H₀ H₀) =
              φ₁.comp (ContinuousLinearMap.inr ℂ H₀ H₀) + φ₂.comp (ContinuousLinearMap.inr ℂ H₀ H₀) := by
            ext u; simp
          rw [this, map_add]
        map_smul' := fun r φ => by
          have h1 : ((r • φ).comp (ContinuousLinearMap.inr ℂ H₀ H₀)) =
              (r : ℂ) • (φ.comp (ContinuousLinearMap.inr ℂ H₀ H₀)) := by
            ext u; simp [Complex.real_smul]
          rw [h1, map_smulₛₗ]
          simp only [Complex.conj_ofReal, RingHom.id_apply, Complex.coe_smul]
          rfl }
      1 (fun φ => by
        change ‖(InnerProductSpace.toDual ℂ H₀).symm (φ.comp (ContinuousLinearMap.inr ℂ H₀ H₀))‖ ≤
          1 * ‖φ‖
        rw [LinearIsometryEquiv.norm_map, one_mul]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_of_le_one_right (norm_nonneg _)
            (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
              simp [Prod.norm_def])))
  have hχ1 : HasDerivAt (fun β => (χ β).1) (β₀⁻¹ • χd.1) β₀ := by
    have h := J₁.hasFDerivAt.comp_hasDerivAt β₀ hℓ
    have hval : J₁ (β₀⁻¹ • ℓd) = β₀⁻¹ • χd.1 := by
      rw [map_smul]; rfl
    rw [hval] at h; exact h
  have hχ2 : HasDerivAt (fun β => (χ β).2) (β₀⁻¹ • χd.2) β₀ := by
    have h := J₂.hasFDerivAt.comp_hasDerivAt β₀ hℓ
    have hval : J₂ (β₀⁻¹ • ℓd) = β₀⁻¹ • χd.2 := by
      rw [map_smul]; rfl
    rw [hval] at h; exact h
  have hχ : HasDerivAt χ (β₀⁻¹ • χd) β₀ := hχ1.prodMk hχ2
  have hℓd_rep : ∀ U : H₀ × H₀, ℓd U = inner ℂ χd.1 U.1 + inner ℂ χd.2 U.2 := by
    intro U
    have hU : U = (U.1, 0) + (0, U.2) := by ext <;> simp
    conv_lhs => rw [hU]
    rw [map_add]
    have h1 : ℓd (U.1, 0) = inner ℂ χd.1 U.1 := by
      change (ℓd.comp (ContinuousLinearMap.inl ℂ H₀ H₀)) U.1 = _
      rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℂ), LinearIsometryEquiv.apply_symm_apply]
    have h2 : ℓd (0, U.2) = inner ℂ χd.2 U.2 := by
      change (ℓd.comp (ContinuousLinearMap.inr ℂ H₀ H₀)) U.2 = _
      rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℂ), LinearIsometryEquiv.apply_symm_apply]
    rw [h1, h2]
  refine ⟨hχ, hℓd_rep, fun R hR => ?_⟩
  intro wMult x2Mult ψR ψdR
  -- Step 2: Differentiability of `β ↦ (wMult β).op` in `H₀ →L[ℂ] H₀` (uniformly on `[0, R]`!)
  have hw_deriv : HasDerivAt (fun β => ((wMult β).op : H₀ →L[ℂ] H₀))
      (β₀⁻¹ • (x2Mult.op : H₀ →L[ℂ] H₀)) β₀ := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    rw [Metric.tendsto_nhds]
    intro ε hε
    -- On `[0, R]`, `|exp((a(β₀ + t) - a₀) x² / 2) - 1 - t β₀⁻¹ (ad/2) x²| = o(|t|)` uniformly in `x ∈ [0, R]`
    have ha_s : Tendsto (fun t : ℝ => t⁻¹ * (a (β₀ + t) - a₀) - β₀⁻¹ * ad) (𝓝[≠] 0) (𝓝 0) := by
      have h := hasDerivAt_iff_tendsto_slope_zero.mp ha_d
      rw [ha_eq] at h
      simpa only [smul_eq_mul, tendsto_sub_nhds_zero_iff] using h
    have ha_cont : ContinuousAt a β₀ := ha_d.continuousAt
    have hR2 : 0 ≤ R ^ 2 := sq_nonneg R
    -- Choose `δ > 0` so that for `0 < |t| < δ`:
    -- (1) `|t⁻¹ (a(β₀ + t) - a₀) - β₀⁻¹ ad| * (R² / 2) ≤ ε / 2`
    -- (2) `|a(β₀ + t) - a₀| * (R² / 2) ≤ 1` and `(|a(β₀ + t) - a₀| * R² / 2) * (|β₀⁻¹ ad| + 1) * (R² / 2) * 3 ≤ ε / 2`
    have h1_ev : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
        |t⁻¹ * (a (β₀ + t) - a₀) - β₀⁻¹ * ad| * (R ^ 2 / 2) < ε / 2 := by
      have h := (Metric.tendsto_nhds.mp (ha_s.norm.mul_const (R ^ 2 / 2))) (ε / 2) (by linarith)
      filter_upwards [h] with t ht
      rw [norm_zero, zero_mul, Real.dist_eq, sub_zero, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)] at ht
      exact ht
    have h2_ev : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
        |a (β₀ + t) - a₀| * (R ^ 2 / 2) ≤ 1 ∧
        3 * (|a (β₀ + t) - a₀| * (R ^ 2 / 2)) * (|β₀⁻¹ * ad| + 1) * (R ^ 2 / 2) < ε / 2 := by
      have hlim0 : Tendsto (fun t : ℝ => |a (β₀ + t) - a₀|) (𝓝[≠] 0) (𝓝 0) := by
        have hc : ContinuousAt (fun t : ℝ => a (β₀ + t)) 0 := by
          have h0 : ContinuousAt (fun t : ℝ => β₀ + t) 0 := continuousAt_const.add continuousAt_id
          have h1 : ContinuousAt a (β₀ + 0) := by rwa [add_zero]
          exact h1.comp h0
        have h := (hc.sub_const a₀).norm
        dsimp only at h
        rw [add_zero, ha_eq, sub_self, norm_zero] at h
        exact h.mono_left nhdsWithin_le_nhds
      have hA := (hlim0.mul_const (R ^ 2 / 2)).eventually
        (Iic_mem_nhds (by rw [zero_mul]; norm_num : (0 : ℝ) * (R ^ 2 / 2) < 1))
      have hB : Tendsto (fun t : ℝ =>
          3 * (|a (β₀ + t) - a₀| * (R ^ 2 / 2)) * (|β₀⁻¹ * ad| + 1) * (R ^ 2 / 2))
          (𝓝[≠] 0) (𝓝 0) := by
        have := ((((hlim0.mul_const (R ^ 2 / 2)).const_mul 3).mul_const (|β₀⁻¹ * ad| + 1)).mul_const
          (R ^ 2 / 2))
        simpa only [zero_mul, mul_zero] using this
      have hB' := hB.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 2))
      filter_upwards [hA, hB'] with t ht1 ht2 using ⟨ht1, ht2⟩
    have h3_ev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), |t⁻¹ * (a (β₀ + t) - a₀)| ≤ |β₀⁻¹ * ad| + 1 := by
      have h := (Metric.tendsto_nhds.mp ha_s) 1 zero_lt_one
      filter_upwards [h] with t ht
      rw [Real.dist_eq, sub_zero] at ht
      linarith [abs_sub_abs_le_abs_sub (t⁻¹ * (a (β₀ + t) - a₀)) (β₀⁻¹ * ad)]
    filter_upwards [h1_ev, h2_ev, h3_ev, self_mem_nhdsWithin] with t ht1 ⟨ht2a, ht2b⟩ ht3 htne
    rw [dist_eq_norm]
    have h_op : ‖t⁻¹ • ((wMult (β₀ + t)).op - (wMult β₀).op) - β₀⁻¹ • (x2Mult.op : H₀ →L[ℂ] H₀)‖ ≤
        |t⁻¹ * (a (β₀ + t) - a₀) - β₀⁻¹ * ad| * (R ^ 2 / 2) +
        3 * (|a (β₀ + t) - a₀| * (R ^ 2 / 2)) * (|β₀⁻¹ * ad| + 1) * (R ^ 2 / 2) := by
      set B : ℝ := |t⁻¹ * (a (β₀ + t) - a₀) - β₀⁻¹ * ad| * (R ^ 2 / 2) +
        3 * (|a (β₀ + t) - a₀| * (R ^ 2 / 2)) * (|β₀⁻¹ * ad| + 1) * (R ^ 2 / 2)
      have hB0 : 0 ≤ B := by positivity
      -- Realize the operator difference as a single multiplier `dMult` with `|dMult.f x| ≤ B`
      set df : ℝ → ℝ := fun x =>
        t⁻¹ * ((wMult (β₀ + t)).f x - (wMult β₀).f x) - β₀⁻¹ * x2Mult.f x
      have hdf_bd : ∀ x, |df x| ≤ B := by
        intro x
        by_cases hx : x ∈ Icc 0 R
        · have hx2 : x ^ 2 ≤ R ^ 2 := by nlinarith [hx.1, hx.2]
          have he : df x = t⁻¹ * (Real.exp ((a (β₀ + t) - a₀) * x ^ 2 / 2) - 1) -
              β₀⁻¹ * (ad / 2 * x ^ 2) := by
            simp only [df, wMult, x2Mult, Set.indicator_of_mem hx, ha_eq, sub_self, zero_mul,
              zero_div, Real.exp_zero]
          rw [he]
          set u : ℝ := (a (β₀ + t) - a₀) * x ^ 2 / 2
          have hu_le : |u| ≤ |a (β₀ + t) - a₀| * (R ^ 2 / 2) := by
            simp only [u, abs_div, abs_mul, abs_two, abs_of_nonneg (sq_nonneg x)]
            have := mul_le_mul_of_nonneg_left hx2 (abs_nonneg (a (β₀ + t) - a₀))
            linarith
          have hu1 : |u| ≤ 1 := hu_le.trans ht2a
          -- `|exp u - 1 - u| ≤ 3 * |u| * |u|` for `|u| ≤ 1`
          have hexp_rem : |Real.exp u - 1 - u| ≤ 3 * |u| * |u| := by
            have h1 := Real.abs_exp_sub_one_sub_id_le hu1
            rw [← sq_abs u, sq] at h1
            have : 0 ≤ |u| * |u| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
            linarith
          have htri : |t⁻¹ * (Real.exp u - 1) - β₀⁻¹ * (ad / 2 * x ^ 2)| ≤
              |t⁻¹ * (Real.exp u - 1 - u)| + |t⁻¹ * u - β₀⁻¹ * (ad / 2 * x ^ 2)| := by
            have e : t⁻¹ * (Real.exp u - 1) - β₀⁻¹ * (ad / 2 * x ^ 2) =
                t⁻¹ * (Real.exp u - 1 - u) + (t⁻¹ * u - β₀⁻¹ * (ad / 2 * x ^ 2)) := by ring
            rw [e]; exact abs_add_le _ _
          have hterm2 : |t⁻¹ * u - β₀⁻¹ * (ad / 2 * x ^ 2)| ≤
              |t⁻¹ * (a (β₀ + t) - a₀) - β₀⁻¹ * ad| * (R ^ 2 / 2) := by
            have e : t⁻¹ * u - β₀⁻¹ * (ad / 2 * x ^ 2) =
                (t⁻¹ * (a (β₀ + t) - a₀) - β₀⁻¹ * ad) * (x ^ 2 / 2) := by simp only [u]; ring
            rw [e, abs_mul, abs_of_nonneg (show 0 ≤ x ^ 2 / 2 by positivity)]
            exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
          have hterm1 : |t⁻¹ * (Real.exp u - 1 - u)| ≤
              3 * (|a (β₀ + t) - a₀| * (R ^ 2 / 2)) * (|β₀⁻¹ * ad| + 1) * (R ^ 2 / 2) := by
            rw [abs_mul]
            have htu : |t⁻¹| * |u| ≤ (|β₀⁻¹ * ad| + 1) * (R ^ 2 / 2) := by
              have e : |t⁻¹| * |u| = |t⁻¹ * (a (β₀ + t) - a₀)| * (x ^ 2 / 2) := by
                simp only [u, abs_mul, abs_div, abs_two, abs_of_nonneg (sq_nonneg x)]; ring
              rw [e]
              exact mul_le_mul ht3 (by linarith) (by positivity) (by positivity)
            calc |t⁻¹| * |Real.exp u - 1 - u| ≤ |t⁻¹| * (3 * |u| * |u|) :=
                  mul_le_mul_of_nonneg_left hexp_rem (abs_nonneg _)
              _ = 3 * |u| * (|t⁻¹| * |u|) := by ring
              _ ≤ 3 * (|a (β₀ + t) - a₀| * (R ^ 2 / 2)) * ((|β₀⁻¹ * ad| + 1) * (R ^ 2 / 2)) := by
                  gcongr
              _ = 3 * (|a (β₀ + t) - a₀| * (R ^ 2 / 2)) * (|β₀⁻¹ * ad| + 1) * (R ^ 2 / 2) := by
                  ring
          change |t⁻¹ * (Real.exp u - 1) - β₀⁻¹ * (ad / 2 * x ^ 2)| ≤
            |t⁻¹ * (a (β₀ + t) - a₀) - β₀⁻¹ * ad| * (R ^ 2 / 2) +
            3 * (|a (β₀ + t) - a₀| * (R ^ 2 / 2)) * (|β₀⁻¹ * ad| + 1) * (R ^ 2 / 2)
          linarith
        · have he : df x = 0 := by
            simp only [df, wMult, x2Mult, Set.indicator_of_notMem hx, sub_self, mul_zero]
          rw [he, abs_zero]; exact hB0
      let dM : Mult := ⟨df, ((wMult (β₀ + t)).meas.sub (wMult β₀).meas).const_mul _ |>.sub
        (x2Mult.meas.const_mul _), B, hB0, hdf_bd⟩
      let wDiff : H₀ →L[ℂ] H₀ := (wMult (β₀ + t)).op - (wMult β₀).op
      have heq_op : (t⁻¹ • wDiff -
          β₀⁻¹ • (x2Mult.op : H₀ →L[ℂ] H₀)) = (dM.op : H₀ →L[ℂ] H₀) := by
        refine ContinuousLinearMap.ext fun g => Lp.ext ?_
        have hwDiff_ae : (wDiff g : ℝ → ℂ) =ᵐ[ouMeasure a₀]
            fun x => ((wMult (β₀ + t)).op g : ℝ → ℂ) x - ((wMult β₀).op g : ℝ → ℂ) x :=
          Lp.coeFn_sub ((wMult (β₀ + t)).op g) ((wMult β₀).op g)
        filter_upwards [
          Lp.coeFn_sub (t⁻¹ • (wDiff g)) (β₀⁻¹ • (x2Mult.op g)),
          Lp.coeFn_smul t⁻¹ (wDiff g),
          hwDiff_ae,
          Lp.coeFn_smul β₀⁻¹ (x2Mult.op g),
          (wMult (β₀ + t)).op_ae g, (wMult β₀).op_ae g, x2Mult.op_ae g, dM.op_ae g]
          with x h1 h2 h3 h4 h5 h6 h7 h8
        change ((t⁻¹ • (wDiff g) - β₀⁻¹ • x2Mult.op g : H₀) : ℝ → ℂ) x = _
        rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, h4, Pi.smul_apply,
          h5, h6, h7, h8, Complex.real_smul, Complex.real_smul]
        change _ = (df x : ℂ) * (g : ℝ → ℂ) x
        simp only [df]; push_cast; ring
      change ‖t⁻¹ • wDiff - β₀⁻¹ • (x2Mult.op : H₀ →L[ℂ] H₀)‖ ≤ B
      rw [heq_op]; exact dM.norm_op_le
    linarith
  -- Step 3: Product rule for `ψR(β) = ((wMult β).op (χ β).1, (wMult β).op (χ β).2)`
  let resR : (H₀ →L[ℂ] H₀) →L[ℝ] (H₀ →L[ℝ] H₀) :=
    LinearMap.mkContinuous
      { toFun := fun T => T.restrictScalars ℝ
        map_add' := fun T₁ T₂ => by ext g; rfl
        map_smul' := fun r T => by ext g; rfl }
      1 (fun T => by
        rw [one_mul]
        exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun g => T.le_opNorm g)
  have hw_derivR : HasDerivAt (fun β => ((wMult β).op : H₀ →L[ℂ] H₀).restrictScalars ℝ)
      ((β₀⁻¹ • (x2Mult.op : H₀ →L[ℂ] H₀)).restrictScalars ℝ) β₀ :=
    resR.hasFDerivAt.comp_hasDerivAt β₀ hw_deriv
  have hψR1 : HasDerivAt (fun β => (ψR β).1) (β₀⁻¹ • ψdR.1) β₀ := by
    have h := hw_derivR.clm_apply hχ1
    refine h.congr_deriv ?_
    change (β₀⁻¹ • (x2Mult.op : H₀ →L[ℂ] H₀)) (χ β₀).1 +
        ((wMult β₀).op : H₀ →L[ℂ] H₀) (β₀⁻¹ • χd.1) = β₀⁻¹ • ψdR.1
    rw [ContinuousLinearMap.map_smul_of_tower, smul_apply, add_comm, ← smul_add]
  have hψR2 : HasDerivAt (fun β => (ψR β).2) (β₀⁻¹ • ψdR.2) β₀ := by
    have h := hw_derivR.clm_apply hχ2
    refine h.congr_deriv ?_
    change (β₀⁻¹ • (x2Mult.op : H₀ →L[ℂ] H₀)) (χ β₀).2 +
        ((wMult β₀).op : H₀ →L[ℂ] H₀) (β₀⁻¹ • χd.2) = β₀⁻¹ • ψdR.2
    rw [ContinuousLinearMap.map_smul_of_tower, smul_apply, add_comm, ← smul_add]
  refine ⟨hψR1.prodMk hψR2, fun U hUsupp => ?_⟩
  -- Step 4: Evaluate `ℓd U` on `U` supported in `[0, R]`
  rw [hℓd_rep U, L2.inner_def, L2.inner_def, integral_ouMeasure_complex_eq,
    integral_ouMeasure_complex_eq]
  have hconj1 : MemLp (fun x => conj ((χd.1 : ℝ → ℂ) x)) 2 (ouMeasure a₀) :=
    (Lp.memLp χd.1).mono (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable χd.1))
      (ae_of_all _ fun x => by rw [Complex.norm_conj])
  have hconj2 : MemLp (fun x => conj ((χd.2 : ℝ → ℂ) x)) 2 (ouMeasure a₀) :=
    (Lp.memLp χd.2).mono (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable χd.2))
      (ae_of_all _ fun x => by rw [Complex.norm_conj])
  have i1 : IntegrableOn (fun x => (ouW a₀ x : ℂ) * (conj ((χd.1 : ℝ → ℂ) x) * (U.1 : ℝ → ℂ) x))
      (Ioi 0) :=
    integrableOn_ouW_mul_of_integrable ha₀ (hconj1.integrable_mul (Lp.memLp U.1))
  have i2 : IntegrableOn (fun x => (ouW a₀ x : ℂ) * (conj ((χd.2 : ℝ → ℂ) x) * (U.2 : ℝ → ℂ) x))
      (Ioi 0) :=
    integrableOn_ouW_mul_of_integrable ha₀ (hconj2.integrable_mul (Lp.memLp U.2))
  have hconv1 : ∫ x in Ioi (0 : ℝ), (ouW a₀ x : ℂ) * inner ℂ ((χd.1 : ℝ → ℂ) x) ((U.1 : ℝ → ℂ) x) =
      ∫ x in Ioi (0 : ℝ), (ouW a₀ x : ℂ) * (conj ((χd.1 : ℝ → ℂ) x) * (U.1 : ℝ → ℂ) x) :=
    setIntegral_congr_fun measurableSet_Ioi fun x _ => by rw [RCLike.inner_apply]; ring
  have hconv2 : ∫ x in Ioi (0 : ℝ), (ouW a₀ x : ℂ) * inner ℂ ((χd.2 : ℝ → ℂ) x) ((U.2 : ℝ → ℂ) x) =
      ∫ x in Ioi (0 : ℝ), (ouW a₀ x : ℂ) * (conj ((χd.2 : ℝ → ℂ) x) * (U.2 : ℝ → ℂ) x) :=
    setIntegral_congr_fun measurableSet_Ioi fun x _ => by rw [RCLike.inner_apply]; ring
  rw [hconv1, hconv2, ← integral_add i1 i2]
  refine setIntegral_congr_ae measurableSet_Ioi ?_
  have hae_ac := ouMeasure_ac a₀
  filter_upwards [
    (ae_restrict_iff' measurableSet_Ioi).mp (hae_ac.ae_le hUsupp),
    (ae_restrict_iff' measurableSet_Ioi).mp (hae_ac.ae_le (Lp.coeFn_add ((wMult β₀).op χd.1) (x2Mult.op (χ β₀).1))),
    (ae_restrict_iff' measurableSet_Ioi).mp (hae_ac.ae_le (Lp.coeFn_add ((wMult β₀).op χd.2) (x2Mult.op (χ β₀).2))),
    (ae_restrict_iff' measurableSet_Ioi).mp (hae_ac.ae_le ((wMult β₀).op_ae χd.1)),
    (ae_restrict_iff' measurableSet_Ioi).mp (hae_ac.ae_le ((wMult β₀).op_ae χd.2)),
    (ae_restrict_iff' measurableSet_Ioi).mp (hae_ac.ae_le ((wMult β₀).op_ae (χ β₀).1)),
    (ae_restrict_iff' measurableSet_Ioi).mp (hae_ac.ae_le ((wMult β₀).op_ae (χ β₀).2)),
    (ae_restrict_iff' measurableSet_Ioi).mp (hae_ac.ae_le (x2Mult.op_ae (χ β₀).1)),
    (ae_restrict_iff' measurableSet_Ioi).mp (hae_ac.ae_le (x2Mult.op_ae (χ β₀).2))]
    with x hU ha1 ha2 hw1 hw2 hwc1 hwc2 hx1 hx2 hx0
  have hgw0 : ouW a₀ x = gw a₀ x := by rw [ouW_eq_exp]; rfl
  rcases le_or_gt x R with hle | hgt
  · have hxI : x ∈ Icc 0 R := ⟨hx0.le, hle⟩
    have hw_val : (wMult β₀).f x = 1 := by
      simp only [wMult, Set.indicator_of_mem hxI, ha_eq, sub_self, zero_mul, zero_div, Real.exp_zero]
    have hx2_val : x2Mult.f x = ad / 2 * x ^ 2 := by
      simp only [x2Mult, Set.indicator_of_mem hxI]
    change _ = _
    rw [ha1 hx0, ha2 hx0, Pi.add_apply, Pi.add_apply, hw1 hx0, hw2 hx0, hwc1 hx0, hwc2 hx0,
      hx1 hx0, hx2 hx0, hw_val, hx2_val, hgw0]
    simp only [Complex.ofReal_one, one_mul, add_sub_cancel_right]
    ring
  · obtain ⟨hU1, hU2⟩ := hU hx0 hgt
    rw [hU1, hU2]; simp

/-! #### 1.5 Unconditional eigenvalue gap and the one controlled connection `(ampparamv4:oneconnection)` -/

/-- **Unconditional central eigenvalue gap on the constructed family**:
for every `ν ∈ [1/2, 1)`, `N₀ ≥ pocketN0`, and `ε > 0`, for all large `β` the weak eigenvalue
`λ_s < 0` and amplitude eigenvalue `λ_amp` of `pocketv4_two_family` satisfy
`|(λ_s - λ_amp) * ((1 - ν) Ps / a⁴) + 1| ≤ ε` and `a⁴ / (2 (1 - ν) Ps) ≤ |λ_s - λ_amp|`. -/
theorem central_eigenvalue_gap_family {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') {ν N₀ ε : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀) (hε : 0 < ε) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile)
        (R : ℂ → ((Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ]
          (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))))
        (Ps lamS lamA : ℝ),
        P.E = profE K K' β ν (mZero K K' β ν) ∧
        P.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
        (∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        0 < Ps ∧ |Ps / Pstar (mZero K K' β ν).2.2.2.1 - 1| ≤ 10 ^ 28 * (2 * cutZ β ^ 2 / β) ∧
        IsResolventOn (coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
          (P.Rm (ν := ν) (by linarith))) (nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm
          (P.Cm (ν := ν) (by linarith)) (P.Rm (ν := ν) (by linarith)))) R ∧
        lamS < 0 ∧
        (∃ w : (ouDomain ha).prod (ouDomain ha),
          (w : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ≠ 0 ∧
          coupledOp ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
            (P.Rm (ν := ν) (by linarith)) w = (lamA : ℂ) • (w : Lp ℂ 2 (ouMeasure
              (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))) ∧
        |lamA| < 2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2) ∧
        |(lamS - lamA) * ((1 - ν) * Ps / (mZero K K' β ν).2.2.2.1 ^ 4) + 1| ≤ ε ∧
        (mZero K K' β ν).2.2.2.1 ^ 4 / (2 * (1 - ν) * Ps) ≤ |lamS - lamA| := by
  have h1ν : 0 < 1 - ν := by linarith
  have hN₀pos : 0 < N₀ := lt_of_lt_of_le (by unfold pocketN0; norm_num) hN₀
  set δ := min ε (1 / 2) / 2 with hδd
  have hδ0 : 0 < δ := by rw [hδd]; exact half_pos (lt_min hε (by norm_num))
  obtain ⟨β₁, hpk⟩ := pocketv4_two_family hF hν1 hν2 hN₀ (ρ := 1 / 32) (by norm_num) le_rfl hδ0
  obtain ⟨βA, hAβ⟩ := Filter.eventually_atTop.1
    ((famA_tendsto_atTop hF ⟨hν1, hν2.le⟩).eventually_ge_atTop
      (max 1 (Real.sqrt (12 * N₀ * (1 - ν) / δ))))
  refine ⟨max β₁ βA, fun β hβ => ?_⟩
  obtain ⟨ha, P, R, Ps, lamS, lamA, hPE, hPμ, hPF, hPs0, hratio, HR, _, hlamS0, hlamS, _, _, _, _,
    hwA, hlamA1, hlamA2, _⟩ := hpk β (le_trans (le_max_left _ _) hβ)
  have hAa := hAβ β (le_trans (le_max_right _ _) hβ)
  have ha1 : 1 ≤ (mZero K K' β ν).2.2.2.1 := le_trans (le_max_left _ _) hAa
  have ha_sq : 12 * N₀ * (1 - ν) / δ ≤ (mZero K K' β ν).2.2.2.1 ^ 2 := by
    have h1 := le_trans (le_max_right _ _) hAa
    have h2 : (Real.sqrt (12 * N₀ * (1 - ν) / δ)) ^ 2 ≤ (mZero K K' β ν).2.2.2.1 ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rwa [Real.sq_sqrt (by positivity)] at h2
  have hlamA_scaled : |lamA| * ((1 - ν) * Ps / (mZero K K' β ν).2.2.2.1 ^ 4) ≤ δ := by
    have h1 : |lamA| ≤ 12 * N₀ * (mZero K K' β ν).2.2.2.1 ^ 2 / Ps := le_of_lt (lt_of_lt_of_le hlamA1 hlamA2)
    have h2 : |lamA| * ((1 - ν) * Ps / (mZero K K' β ν).2.2.2.1 ^ 4) ≤
        (12 * N₀ * (mZero K K' β ν).2.2.2.1 ^ 2 / Ps) *
          ((1 - ν) * Ps / (mZero K K' β ν).2.2.2.1 ^ 4) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have ha_ne : (mZero K K' β ν).2.2.2.1 ≠ 0 := ha.ne'
    have h3 : (12 * N₀ * (mZero K K' β ν).2.2.2.1 ^ 2 / Ps) *
        ((1 - ν) * Ps / (mZero K K' β ν).2.2.2.1 ^ 4) =
        12 * N₀ * (1 - ν) / (mZero K K' β ν).2.2.2.1 ^ 2 := by
      field_simp [hPs0.ne', ha_ne]
    rw [h3] at h2
    have h4 : 12 * N₀ * (1 - ν) / (mZero K K' β ν).2.2.2.1 ^ 2 ≤ δ := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hδ0] at ha_sq
      linarith
    exact h2.trans h4
  have hrel : |(lamS - lamA) * ((1 - ν) * Ps / (mZero K K' β ν).2.2.2.1 ^ 4) + 1| ≤ 2 * δ := by
    have e : (lamS - lamA) * ((1 - ν) * Ps / (mZero K K' β ν).2.2.2.1 ^ 4) + 1 =
        (lamS * ((1 - ν) * Ps / (mZero K K' β ν).2.2.2.1 ^ 4) + 1) -
        lamA * ((1 - ν) * Ps / (mZero K K' β ν).2.2.2.1 ^ 4) := by ring
    rw [e]
    have htr := abs_sub (lamS * ((1 - ν) * Ps / (mZero K K' β ν).2.2.2.1 ^ 4) + 1)
      (lamA * ((1 - ν) * Ps / (mZero K K' β ν).2.2.2.1 ^ 4))
    rw [abs_mul, abs_of_pos (by positivity : 0 < (1 - ν) * Ps / (mZero K K' β ν).2.2.2.1 ^ 4)] at htr
    linarith
  have h2δ_le_ε : 2 * δ ≤ ε := by rw [hδd]; linarith [min_le_left ε (1 / 2)]
  have h2δ_le_half : 2 * δ ≤ 1 / 2 := by rw [hδd]; linarith [min_le_right ε (1 / 2)]
  have hgap : (mZero K K' β ν).2.2.2.1 ^ 4 / (2 * (1 - ν) * Ps) ≤ |lamS - lamA| := by
    have h1 := (abs_le.mp (hrel.trans h2δ_le_half)).2
    have h2 : 1 / 2 ≤ -((lamS - lamA) * ((1 - ν) * Ps / (mZero K K' β ν).2.2.2.1 ^ 4)) := by linarith
    have h3 : 1 / 2 ≤ |lamS - lamA| * ((1 - ν) * Ps / (mZero K K' β ν).2.2.2.1 ^ 4) := by
      have hle : -(lamS - lamA) ≤ |lamS - lamA| := neg_le_abs (lamS - lamA)
      have := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ (1 - ν) * Ps / (mZero K K' β ν).2.2.2.1 ^ 4)
      linarith
    rw [div_le_iff₀ (by positivity)]
    have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 2 * (mZero K K' β ν).2.2.2.1 ^ 4)
    have e : |lamS - lamA| * ((1 - ν) * Ps / (mZero K K' β ν).2.2.2.1 ^ 4) *
        (2 * (mZero K K' β ν).2.2.2.1 ^ 4) = |lamS - lamA| * (2 * (1 - ν) * Ps) := by
      field_simp [ha.ne']
    linarith
  exact ⟨ha, P, R, Ps, lamS, lamA, hPE, hPμ, hPF, hPs0, hratio, HR, hlamS0, hwA, hlamA1,
    hrel.trans h2δ_le_ε, hgap⟩

/-- **Algebraic differentiation of the weak eigen-equation in a fixed domain**:
if `L(β) φ_s(β) = λ_s(β) • φ_s(β)` near `β₀` (with `HasDerivAt (fun β => L β (φ_s β)) (Ld φ_s(β₀) + L(β₀) φ_sd) β₀`
and `HasDerivAt (fun β => lamS β • φ_s β) (lamSd • φ_s(β₀) + lamS(β₀) • φ_sd) β₀`),
and `ψ_amp : E →L[ℂ] ℂ` satisfies `ψ_amp (φ_s β₀) = 0` and `ψ_amp (L β₀ φ_sd) = lamA * ψ_amp φ_sd`,
then `(lamS β₀ - lamA) * ψ_amp φ_sd = ψ_amp (Ld (φ_s β₀))`. -/
theorem weak_connection_identity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Lφ : ℝ → E} {lamS : ℝ → ℂ} {φ_s : ℝ → E} {Ldφs Lφsd φsd : E} {lamSd lamA : ℂ} {β₀ : ℝ}
    (heig : ∀ᶠ β in 𝓝 β₀, Lφ β = lamS β • φ_s β)
    (hL : HasDerivAt Lφ (Ldφs + Lφsd) β₀)
    (hlam : HasDerivAt lamS lamSd β₀) (hφ : HasDerivAt φ_s φsd β₀)
    (ψ_amp : E →L[ℂ] ℂ) (horth : ψ_amp (φ_s β₀) = 0)
    (heigrow : ψ_amp Lφsd = lamA * ψ_amp φsd) :
    (lamS β₀ - lamA) * ψ_amp φsd = ψ_amp Ldφs := by
  have hR : HasDerivAt (fun β => lamS β • φ_s β) (lamS β₀ • φsd + lamSd • φ_s β₀) β₀ :=
    hlam.smul hφ
  have heq : Ldφs + Lφsd = lamS β₀ • φsd + lamSd • φ_s β₀ :=
    (hL.congr_of_eventuallyEq (heig.mono fun _ h => h.symm)).unique hR
  have h1 := congrArg ψ_amp heq
  simp only [map_add, map_smul, horth, heigrow, smul_eq_mul] at h1
  linear_combination -h1

/-- Complex version of `PinColumns.one_connection_bound`:
from `(lamS - lamA) * d = num`, `a⁴ / (2 (1 - ν) P) ≤ |lamS - lamA|`, and `‖num‖ ≤ N * μ`,
deduce `‖d‖ ≤ 2 * (1 - ν) * N * μ * P / a⁴`. -/
theorem one_connection_bound_complex {lamS lamA a ν N μ P : ℝ} {d num : ℂ}
    (ha : 0 < a) (hν : ν < 1) (hP : 0 < P)
    (hd : ((lamS - lamA : ℝ) : ℂ) * d = num)
    (hgap : a ^ 4 / (2 * (1 - ν) * P) ≤ |lamS - lamA|) (hnum : ‖num‖ ≤ N * μ) :
    ‖d‖ ≤ 2 * (1 - ν) * (N * μ * P) / a ^ 4 := by
  have h1ν : 0 < 1 - ν := by linarith
  have hgap_pos : 0 < |lamS - lamA| := lt_of_lt_of_le (by positivity) hgap
  have hnorm : |lamS - lamA| * ‖d‖ = ‖num‖ := by
    rw [← hd, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 : a ^ 4 / (2 * (1 - ν) * P) * ‖d‖ ≤ N * μ := by
    calc a ^ 4 / (2 * (1 - ν) * P) * ‖d‖ ≤ |lamS - lamA| * ‖d‖ :=
          mul_le_mul_of_nonneg_right hgap (norm_nonneg d)
      _ = ‖num‖ := hnorm
      _ ≤ N * μ := hnum
  rw [le_div_iff₀ (by positivity)]
  have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 2 * (1 - ν) * P)
  have e : a ^ 4 / (2 * (1 - ν) * P) * ‖d‖ * (2 * (1 - ν) * P) = ‖d‖ * a ^ 4 := by
    field_simp [h1ν.ne', hP.ne']
  linarith

/-- **Lemma `ampparamv4:functional` (Full headline theorem for the constructed family)**:
for every fixed diffusivity `ν ∈ [1/2, 1)`, `N₀ ≥ pocketN0`, and `ε > 0`, there exists `β₀` such
that for every `β ≥ β₀`:
1. **Unconditional fixed-space eigenrow identification (no Gaussian-space identification assumed)**:
   for the actual amplitude eigenrow `(Pr, lamA, φ_amp, ψ_amp, wu, wv)` at `β`, and for EVERY base
   Gaussian rate `a₀ > 0` with `a₀ / 2 < a(β)`, the weighted density `χ_β = (m_β / m_{a₀}) (wu, wv)`
   defines a bounded functional `ℓ_χ` on `𝓗₀² = L²(m_{a₀})²` satisfying the exact adjoint
   eigenidentity `ℓ_χ (fixedCoupledOp ha₀ hν1 hν2.le a(β) Pr U) = lamA * ℓ_χ U` on the entire fixed
   domain `𝓓₀ = (ouDomain ha₀)²`. For any fixed-space rank-one Riesz projection `Π = rieszP R c r`
   around `lamA` with core-normalized eigenvector `φ₀` (`ev φ₀ = 1`, `ℓ_χ φ₀ = 1`), `ℓ_χ = ev ∘ Π`.
2. **Local `C¹` regularity & moving-weight convention `(ampparamv4:rowconvention)`**:
   holds via `core_row_hasDerivAt_complex`, `core_row_continuousAt_deriv`, and
   `ampRow_moving_weight_deriv`.
3. **Unconditional eigenvalue gap & the one controlled connection `(ampparamv4:oneconnection)`**:
   at `β`, the actual weak and amplitude eigenvalues satisfy
   `|(lamS - lamA) * ((1 - ν) Ps / a⁴) + 1| ≤ ε` and `a⁴ / (2 (1 - ν) Ps) ≤ |lamS - lamA|`,
   so for any locally differentiable weak column family `φ_s` in a fixed space satisfying
   `L φ_s = λ_s φ_s`, `ψ_amp(φ_s) = 0`, `ψ_amp(L φ̇_s) = lamA ψ_amp(φ̇_s)`, and the
   `ampparamv4:numerator` bound `‖ψ_amp(L̇ φ_s)‖ ≤ N_num μ`, one obtains
   `‖ψ_amp(φ̇_s)‖ ≤ 2 (1 - ν) N_num μ Ps / a⁴`, invariant under differentiable rescaling `κ • φ_s`
   with `κ β = 1`. -/
theorem ampparamv4_functional_family {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') {ν N₀ ε : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀) (hε : 0 < ε) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (Pr : CoupledProfile) (Ps lamS lamA : ℝ)
        (φA : (ouDomain ha).prod (ouDomain ha))
        (ψA : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ)
        (wu wv : ouDomain ha),
        AmpRowData K K' ν N₀ β hν1 hν2 ha Pr lamA φA ψA wu wv ∧
        0 < Ps ∧ |Ps / Pstar (mZero K K' β ν).2.2.2.1 - 1| ≤ 10 ^ 28 * (2 * cutZ β ^ 2 / β) ∧
        lamS < 0 ∧
        |(lamS - lamA) * ((1 - ν) * Ps / (mZero K K' β ν).2.2.2.1 ^ 4) + 1| ≤ ε ∧
        (mZero K K' β ν).2.2.2.1 ^ 4 / (2 * (1 - ν) * Ps) ≤ |lamS - lamA| ∧
        -- (1) Fixed-space bounded eigenrow `ℓ_χ` on `(ouDomain ha₀)²` whenever `a₀ / 2 < a(β)`
        (∀ (a₀ : ℝ) (ha₀ : 0 < a₀), a₀ / 2 < (mZero K K' β ν).2.2.2.1 →
          let a := (mZero K K' β ν).2.2.2.1
          let χu : ℝ → ℂ := fun x => ((gw a x / gw a₀ x : ℝ) : ℂ) * ouRep ha wu.1 x
          let χv : ℝ → ℂ := fun x => ((gw a x / gw a₀ x : ℝ) : ℂ) * ouRep ha wv.1 x
          ∃ (hχu : MemLp χu 2 (ouMeasure a₀)) (hχv : MemLp χv 2 (ouMeasure a₀)),
            let ℓχ : (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) →L[ℂ] ℂ :=
              (innerSL ℂ (hχu.toLp χu)).comp
                (ContinuousLinearMap.fst ℂ (Lp ℂ 2 (ouMeasure a₀)) (Lp ℂ 2 (ouMeasure a₀))) +
              (innerSL ℂ (hχv.toLp χv)).comp
                (ContinuousLinearMap.snd ℂ (Lp ℂ 2 (ouMeasure a₀)) (Lp ℂ 2 (ouMeasure a₀)))
            ∀ U : (ouDomain ha₀).prod (ouDomain ha₀),
              ℓχ (fixedCoupledOp ha₀ hν1 hν2.le a Pr U) = (lamA : ℂ) * ℓχ U.1) ∧
        -- (2) One controlled connection `(ampparamv4:oneconnection)` from `(ampparamv4:numerator)`
        (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
          (Lφ : ℝ → E) (lamSf : ℝ → ℂ) (φ_s : ℝ → E) (Ldφs Lφsd φsd : E) (lamSd : ℂ)
          (ψ_amp : E →L[ℂ] ℂ) (N_num : ℝ),
          lamSf β = (lamS : ℂ) →
          (∀ᶠ t in 𝓝 β, Lφ t = lamSf t • φ_s t) →
          HasDerivAt Lφ (Ldφs + Lφsd) β →
          HasDerivAt lamSf lamSd β →
          HasDerivAt φ_s φsd β →
          ψ_amp (φ_s β) = 0 →
          ψ_amp Lφsd = (lamA : ℂ) * ψ_amp φsd →
          ‖ψ_amp Ldφs‖ ≤ N_num * famMu K K' ν β →
          ‖ψ_amp φsd‖ ≤ 2 * (1 - ν) * (N_num * famMu K K' ν β * Ps) /
            (mZero K K' β ν).2.2.2.1 ^ 4 ∧
          ∀ (κ : ℝ → ℂ) (κd : ℂ), HasDerivAt κ κd β → κ β = 1 →
            HasDerivAt (fun t => κ t • φ_s t) (κ β • φsd + κd • φ_s β) β ∧
            ψ_amp (κ β • φsd + κd • φ_s β) = ψ_amp φsd) := by
  have hν0 : 0 < ν := by linarith
  obtain ⟨β₁, hgap⟩ := central_eigenvalue_gap_family hF hν1 hν2 hN₀ hε
  obtain ⟨β₂, htail⟩ := ampRow_tail hF (N₀ := N₀) hν1 hν2
  obtain ⟨_, _, _, _, _, hcore⟩ := ampadj_overlap_core hF hν1 hν2 hN₀
  obtain ⟨β₃, hcore1⟩ := hcore (1 / 2) (by norm_num)
  refine ⟨max (max β₁ β₂) β₃, fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨hβ₁, hβ₂⟩, hβ₃⟩ := hβ
  obtain ⟨ha, Pr, R, Ps, lamS, lamA_gap, hPE, hPμ, hPF, hPs0, hratio, HR, hlamS0,
    ⟨wA, hwAne, hwAeig⟩, hlamA_lt, hrel, hgap_bd⟩ := hgap β hβ₁
  obtain ⟨_, Pr2, lamA, φA, ψA, wu, wv, _, _, D, honly, _⟩ := hcore1 β hβ₃
  -- Identify `lamA_gap = lamA` via `coupledLin_profile_congr` and uniqueness `honly`
  have hOp_eq := coupledLin_profile_congr ha hν1 hν2.le hν0 (P₁ := Pr) (P₂ := Pr2)
    (hPE.trans D.hPE.symm) (funext fun x => (hPF x).trans (D.hPF x).symm) (hPμ.trans D.hPμ.symm)
  have hwAeig2 : coupledOp ha hν1 hν2.le Pr2.Vm Pr2.Bm (Pr2.Cm hν0) (Pr2.Rm hν0) wA =
      (lamA_gap : ℂ) • (wA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) := by
    have h1 : coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) wA =
        coupledLin ha hν1 hν2.le Pr2.Vm Pr2.Bm (Pr2.Cm hν0) (Pr2.Rm hν0) wA :=
      congrArg (fun T => T wA) hOp_eq
    exact h1.symm.trans hwAeig
  have hlamA_eq : lamA_gap = lamA := by
    have hlt : ‖(lamA_gap : ℂ)‖ <
        2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2) := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using hlamA_lt
    exact Complex.ofReal_injective (honly wA (lamA_gap : ℂ) hwAne hwAeig2 hlt)
  subst hlamA_eq
  -- Reality and polynomial tail bounds for `wu, wv, ouRepD wu, ouRepD wv`
  obtain ⟨R₀, hR₀, C₀, htb, -, -⟩ := htail β hβ₂ ha Pr2 lamA_gap φA ψA wu wv D
  have hwu_real : ∀ x ≥ 0, conj (ouRep ha wu.1 x) = ouRep ha wu.1 x := fun x hx => by
    have h := ouRep_star ha (mem_formDomain_of_ouDomain ha wu) hx
    rw [D.hwu] at h; exact h.symm
  have hwv_real : ∀ x ≥ 0, conj (ouRep ha wv.1 x) = ouRep ha wv.1 x := fun x hx => by
    have h := ouRep_star ha (mem_formDomain_of_ouDomain ha wv) hx
    rw [D.hwv] at h; exact h.symm
  have hdu_im : ∀ x > 0, (ouRepD ha wu x).im = 0 := fun x hx => by
    have hd : HasDerivAt (fun t => (ouRep ha wu.1 t).im) (ouRepD ha wu x).im x :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (D.hode x hx).1
    have h0 : (fun t => (ouRep ha wu.1 t).im) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      have h := congrArg Complex.im (hwu_real t ht.le)
      simp only [Complex.conj_im] at h; linarith
    exact hd.unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h0)
  have hdv_im : ∀ x > 0, (ouRepD ha wv x).im = 0 := fun x hx => by
    have hd : HasDerivAt (fun t => (ouRep ha wv.1 t).im) (ouRepD ha wv x).im x :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (D.hode x hx).2.1
    have h0 : (fun t => (ouRep ha wv.1 t).im) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      have h := congrArg Complex.im (hwv_real t ht.le)
      simp only [Complex.conj_im] at h; linarith
    exact hd.unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h0)
  have hC₀0 : 0 ≤ C₀ := by
    have h1 := (htb R₀ le_rfl).1
    have h2 : 0 < R₀ ^ (-(3 / 2) : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    nlinarith [abs_nonneg (ouRep ha wu.1 R₀).re]
  have htail_poly : ∀ x ≥ R₀,
      ‖ouRep ha wu.1 x‖ ≤ C₀ * (1 + x) ∧ ‖ouRep ha wv.1 x‖ ≤ C₀ * (1 + x) ∧
      ‖ouRepD ha wu x‖ ≤ C₀ * (1 + x) ∧ ‖ouRepD ha wv x‖ ≤ C₀ * (1 + x) := by
    intro x hx
    have hx1 : 1 ≤ x := hR₀.trans hx
    have hx0 : 0 < x := by linarith
    obtain ⟨b1, b2, b3⟩ := htb x hx
    have hnorm_of_im : ∀ z : ℂ, z.im = 0 → ‖z‖ = |z.re| := fun z hz => by
      rw [Complex.norm_def, Complex.normSq_apply, hz, mul_zero, add_zero, Real.sqrt_mul_self_eq_abs]
    have hwu_im : (ouRep ha wu.1 x).im = 0 := by
      have h := congrArg Complex.im (hwu_real x hx0.le); simp only [Complex.conj_im] at h; linarith
    have hwv_im : (ouRep ha wv.1 x).im = 0 := by
      have h := congrArg Complex.im (hwv_real x hx0.le); simp only [Complex.conj_im] at h; linarith
    have hp1 : x ^ (-(3 / 2) : ℝ) ≤ 1 + x :=
      (Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num)).trans (by linarith)
    have hp2 : x ^ (1 / 2 : ℝ) ≤ 1 + x :=
      (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans
        (by rw [Real.rpow_one]; linarith)
    have hp3 : x ^ (-(1 / 2) : ℝ) ≤ 1 + x :=
      (Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num)).trans (by linarith)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hnorm_of_im _ hwu_im]; exact b1.trans (mul_le_mul_of_nonneg_left hp1 hC₀0)
    · rw [hnorm_of_im _ hwv_im]; exact b2.trans (mul_le_mul_of_nonneg_left hp2 hC₀0)
    · rw [hnorm_of_im _ (hdu_im x hx0)]
      exact (le_trans (by linarith [abs_nonneg (ouRepD ha wv x).re]) b3).trans
        (mul_le_mul_of_nonneg_left hp3 hC₀0)
    · rw [hnorm_of_im _ (hdv_im x hx0)]
      exact (le_trans (by linarith [abs_nonneg (ouRepD ha wu x).re]) b3).trans
        (mul_le_mul_of_nonneg_left hp3 hC₀0)
  refine ⟨ha, Pr2, Ps, lamS, lamA_gap, φA, ψA, wu, wv, D, hPs0, hratio, hlamS0, hrel, hgap_bd,
    fun a₀ ha₀ h2a => ?_, fun Lφ lamSf φ_s Ldφs Lφsd φsd lamSd ψ_amp N_num hlam_eq heig hL hlam hφ
      horth heigrow hnum => ?_⟩
  · exact chi_eigenrow_on_fixedDomain ha ha₀ h2a hν1 hν2.le Pr2 D.hEc D.hFc hwu_real hwv_real
      D.hDu0 D.hDv0 D.hWuc D.hWvc D.hDuc D.hDvc hR₀ htail_poly D.hode
  · have hid := weak_connection_identity heig hL hlam hφ ψ_amp horth heigrow
    rw [hlam_eq] at hid
    have hsub : (lamS : ℂ) - (lamA_gap : ℂ) = ((lamS - lamA_gap : ℝ) : ℂ) := by push_cast; ring
    rw [hsub] at hid
    exact ⟨one_connection_bound_complex ha hν2 hPs0 hid hgap_bd hnum,
      fun κ κd hκ hκ1 => rescale_connection_complex ψ_amp hκ hφ hκ1 horth⟩

end AmpParamFunctional

end ThermoBlowup.Wave2
