/-
Copyright (c) 2026. All rights reserved.

# Lemma `centralspacev4:local` (part 3): contour integration, interior derivative interpolation,
real unit eigenvectors, and `elimH` source bound

Provides the reusable analytic engines that lift pointwise pocket-annulus resolvent bounds to
Riesz projections and eigenfunctions:
1. **Contour integration of `ouRep` and `formNormSq` on `rieszP`** (`ouRep_rieszP_le`,
   `rieszP_formNormSq_le`): from pointwise `ouRep` and `formNormSq` bounds on `R z` along a circle
   `sphere c r`, deduces `‖ouRep (rieszP R c r g).i x‖ ≤ r * Lᵢ * ‖g‖` and
   `formNormSq (rieszP R c r g).i ≤ r² * Dᵢ * ‖g‖²` with zero eigenvalue division.
2. **Interior first-derivative bound for coupled eigenfunctions**
   (`coupled_eig_deriv_strip_bound`): via `FuelClassical.coupled_fuel_classical`,
   `OuterClassical.coupled_thermal_classical`, and `FastLocDeriv.weighted_interpolation` on
   step size `h = 1 / Ps`, proves `‖ouRepD w.i t / Ps‖ ≤ 3232 * B₀` on `[p, q] ⊆ (0, 3/2]`.
3. **Real unit eigenvector construction** (`exists_real_unit_eigen`): from any nonzero eigenvector
   for a real eigenvalue `lam`, extracts a real unit eigenvector `φ` (`star φ = φ`, `‖φ‖ = 1`).
4. **Source elimination bound** (`elimH_circle_bound`): extracts the `‖elimH g‖` bound from the
   exact row estimates of `CPAssemble`.
-/
import ThermoBlowup.CentralSp2
import ThermoBlowup.FuelClassical
import ThermoBlowup.FastLocDeriv
import ThermoBlowup.CPAssemble
import ThermoBlowup.LpStar

open MeasureTheory Set Filter Topology Complex Metric Real
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup.CentralSp

/-! ### Section 1: Contour integration of `ouRep` and `formNormSq` on `rieszP` -/

section ContourIntegration

variable {a ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- Cauchy–Schwarz on `[0, 2π]` for a continuous real function:
`(∫_0^{2π} f)² ≤ 2π * ∫_0^{2π} f²`. -/
lemma sq_intervalIntegral_le_two_pi_mul {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ θ in (0 : ℝ)..2 * π, f θ) ^ 2 ≤ (2 * π) * ∫ θ in (0 : ℝ)..2 * π, f θ ^ 2 := by
  have h2pi : 0 < 2 * π := Real.two_pi_pos
  set m : ℝ := (∫ θ in (0 : ℝ)..2 * π, f θ) / (2 * π) with hmd
  have h1 : IntervalIntegrable (fun θ => (f θ - m) ^ 2) volume 0 (2 * π) :=
    ((hf.sub continuous_const).pow 2).intervalIntegrable _ _
  have hnn : 0 ≤ ∫ θ in (0 : ℝ)..2 * π, (f θ - m) ^ 2 :=
    intervalIntegral.integral_nonneg h2pi.le fun θ _ => sq_nonneg _
  have hi2 : IntervalIntegrable (fun θ => f θ ^ 2) volume 0 (2 * π) :=
    (hf.pow 2).intervalIntegrable _ _
  have hi1 : IntervalIntegrable (fun θ => 2 * m * f θ) volume 0 (2 * π) :=
    (continuous_const.mul hf).intervalIntegrable _ _
  have hi0 : IntervalIntegrable (fun _ : ℝ => m ^ 2) volume 0 (2 * π) :=
    continuous_const.intervalIntegrable _ _
  have hexp : (fun θ => (f θ - m) ^ 2) = fun θ => f θ ^ 2 - 2 * m * f θ + m ^ 2 := by
    funext θ; ring
  rw [hexp, intervalIntegral.integral_add (hi2.sub hi1) hi0,
    intervalIntegral.integral_sub hi2 hi1, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hnn
  have hm_eq : 2 * π * m = ∫ θ in (0 : ℝ)..2 * π, f θ := by
    rw [hmd]; field_simp
  have hcalc : 2 * m * (∫ θ in (0 : ℝ)..2 * π, f θ) - 2 * π * m ^ 2 =
      (∫ θ in (0 : ℝ)..2 * π, f θ) ^ 2 / (2 * π) := by
    rw [hmd]; field_simp; ring
  have hdiv : (∫ θ in (0 : ℝ)..2 * π, f θ) ^ 2 / (2 * π) ≤
      ∫ θ in (0 : ℝ)..2 * π, f θ ^ 2 := by linarith
  rw [div_le_iff₀ h2pi] at hdiv
  linarith

/-- `rieszP R c r g` lands in `(ouDomain ha).prod (ouDomain ha)` (hence in `formDomain ha`
in both components). -/
lemma rieszP_mem_prod_ouDomain (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (Vm Bm Cm Rm : Mult) {R : ℂ → (𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗)}
    (H : IsResolventOn (coupledLin ha hν1 hν2 Vm Bm Cm Rm)
      (nonEig (coupledLin ha hν1 hν2 Vm Bm Cm Rm)) R)
    {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hS : sphere c r ⊆ nonEig (coupledLin ha hν1 hν2 Vm Bm Cm Rm))
    (hRc : ContinuousOn R (sphere c r)) (g : 𝓗 × 𝓗) :
    rieszP R c r g ∈ (ouDomain ha).prod (ouDomain ha) := by
  have hz₀ : circleMap c r 0 ∈ sphere c r := circleMap_mem_sphere c hr.le 0
  obtain ⟨hmem, -⟩ := cInt_mem_T H hr.le (hS hz₀) hS hRc continuousOn_const g
  unfold rieszP
  exact Submodule.smul_mem _ _ hmem

/-- **Contour integration of pointwise `ouRep` bounds for `rieszP`**:
if `‖ouRep (R z g).i x‖ ≤ Lᵢ * ‖g‖` uniformly on `sphere c r`, then
`‖ouRep (rieszP R c r g).i x‖ ≤ r * Lᵢ * ‖g‖` for `i = 1, 2`. -/
theorem ouRep_rieszP_le (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (Vm Bm Cm Rm : Mult) {R : ℂ → (𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗)}
    (H : IsResolventOn (coupledLin ha hν1 hν2 Vm Bm Cm Rm)
      (nonEig (coupledLin ha hν1 hν2 Vm Bm Cm Rm)) R)
    {c : ℂ} {r x L₁ L₂ : ℝ} (hr : 0 < r) (hx : 0 ≤ x) (_hL₁0 : 0 ≤ L₁) (_hL₂0 : 0 ≤ L₂)
    (hS : sphere c r ⊆ nonEig (coupledLin ha hν1 hν2 Vm Bm Cm Rm))
    (hRc : ContinuousOn R (sphere c r))
    (hL : ∀ z ∈ sphere c r, ∀ g : 𝓗 × 𝓗,
      ‖ouRep ha (R z g).1 x‖ ≤ L₁ * ‖g‖ ∧ ‖ouRep ha (R z g).2 x‖ ≤ L₂ * ‖g‖)
    (g : 𝓗 × 𝓗) :
    (rieszP R c r g).1 ∈ formDomain ha ∧ (rieszP R c r g).2 ∈ formDomain ha ∧
    ‖ouRep ha (rieszP R c r g).1 x‖ ≤ r * L₁ * ‖g‖ ∧
    ‖ouRep ha (rieszP R c r g).2 x‖ ≤ r * L₂ * ‖g‖ := by
  have hmem_P := rieszP_mem_prod_ouDomain ha hν1 hν2 Vm Bm Cm Rm H hr hS hRc g
  have hP1m : (rieszP R c r g).1 ∈ formDomain ha :=
    mem_formDomain_of_ouDomain ha ⟨_, (Submodule.mem_prod.mp hmem_P).1⟩
  have hP2m : (rieszP R c r g).2 ∈ formDomain ha :=
    mem_formDomain_of_ouDomain ha ⟨_, (Submodule.mem_prod.mp hmem_P).2⟩
  refine ⟨hP1m, hP2m, ?_, ?_⟩
  · -- Component 1
    set z₀ : ℂ := circleMap c r 0
    have hz₀ : z₀ ∈ sphere c r := circleMap_mem_sphere c hr.le 0
    have hRz₀_1 : ∀ w : 𝓗 × 𝓗, (R z₀ w).1 ∈ formDomain ha := fun w =>
      mem_formDomain_of_ouDomain ha ⟨_, (Submodule.mem_prod.mp (H.mem z₀ (hS hz₀) w)).1⟩
    let T₁_lin : (𝓗 × 𝓗) →ₗ[ℂ] ℂ :=
      { toFun := fun w => ouRep ha (R z₀ w).1 x
        map_add' := fun w₁ w₂ => by
          have h1 : (R z₀ (w₁ + w₂)).1 = (R z₀ w₁).1 + (R z₀ w₂).1 := by
            rw [map_add, Prod.fst_add]
          rw [h1, ouRep_add_of_mem ha (hRz₀_1 w₁) (hRz₀_1 w₂)
            (add_mem_formDomain ha (hRz₀_1 w₁) (hRz₀_1 w₂)) hx]
        map_smul' := fun t w => by
          have h1 : (R z₀ (t • w)).1 = t • (R z₀ w).1 := by
            rw [map_smul, Prod.smul_fst]
          rw [h1, ouRep_smul_of_mem ha t (hRz₀_1 w) (smul_mem_formDomain ha t (hRz₀_1 w)) hx]
          rfl }
    let T₁ : (𝓗 × 𝓗) →L[ℂ] ℂ := T₁_lin.mkContinuous L₁ fun w => (hL z₀ hz₀ w).1
    have hT₁ : ∀ w, T₁ w = ouRep ha (R z₀ w).1 x := fun _ => rfl
    have hfac := congrArg (fun A : (𝓗 × 𝓗) →L[ℂ] (𝓗 × 𝓗) => A g)
      (cInt_factor H hr.le (hS hz₀) hS hRc (φ := fun _ => (1 : ℂ)) continuousOn_const)
    rw [circleIntegral_one, zero_smul, zero_add] at hfac
    have hci : CircleIntegrable (fun z => (1 * (z₀ - z)) • R z) c r :=
      cInt_integrable hr.le hRc (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
    have hci_g : CircleIntegrable (fun z => (1 * (z₀ - z)) • R z g) c r :=
      ((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).smul
        ((ContinuousLinearMap.apply ℂ (𝓗 × 𝓗) g).continuous.comp_continuousOn hRc)).circleIntegrable
        hr.le
    have hval_cInt : ouRep ha (cInt R (fun _ => 1) c r g).1 x =
        ∮ z in C(c, r), ouRep ha (R z g).1 x := by
      have h1 : (cInt R (fun _ => 1) c r g).1 = (R z₀ (cInt R (fun z => 1 * (z₀ - z)) c r g)).1 :=
        congrArg Prod.fst hfac
      rw [h1, ← hT₁, cInt_apply hci g, ← clm_circleIntegral T₁ hci_g]
      have hcongr : ∀ z ∈ sphere c r,
          T₁ ((1 * (z₀ - z)) • R z g) = ouRep ha (R z g).1 x - ouRep ha (R z₀ g).1 x := by
        intro z hz
        have hRz : (R z g).1 ∈ formDomain ha :=
          mem_formDomain_of_ouDomain ha ⟨_, (Submodule.mem_prod.mp (H.mem z (hS hz) g)).1⟩
        have hId := congrArg (fun A : (𝓗 × 𝓗) →L[ℂ] (𝓗 × 𝓗) => A g) (H.factor (hS hz₀) (hS hz))
        have hsub : (R z₀ ((1 * (z₀ - z)) • R z g)).1 = (R z g).1 - (R z₀ g).1 := by
          have h2 : R z₀ ((1 * (z₀ - z)) • R z g) = (z₀ - z) • (R z₀ * R z) g := by
            rw [one_mul, map_smul]; rfl
          have h3 : (z₀ - z) • (R z₀ * R z) g = R z g - R z₀ g := by
            simp only [add_apply, smul_apply] at hId
            exact eq_sub_of_add_eq' hId.symm
          rw [h2, h3, Prod.fst_sub]
        rw [hT₁, hsub, ouRep_sub_of_mem ha hRz (hRz₀_1 g) (sub_mem_formDomain ha hRz (hRz₀_1 g)) hx]
      rw [circleIntegral.integral_congr hr.le hcongr]
      have hint_sub : CircleIntegrable (fun z => ouRep ha (R z g).1 x) c r := by
        have hc : ContinuousOn (fun z => T₁ ((1 * (z₀ - z)) • R z g) + ouRep ha (R z₀ g).1 x)
            (sphere c r) :=
          (T₁.continuous.comp_continuousOn
            ((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).smul
              ((ContinuousLinearMap.apply ℂ (𝓗 × 𝓗) g).continuous.comp_continuousOn hRc))).add
            continuousOn_const
        have hce : ContinuousOn (fun z => ouRep ha (R z g).1 x) (sphere c r) :=
          hc.congr fun z hz => by dsimp only; rw [hcongr z hz]; ring
        exact hce.circleIntegrable hr.le
      have hint_c : CircleIntegrable (fun _ : ℂ => ouRep ha (R z₀ g).1 x) c r :=
        continuousOn_const.circleIntegrable hr.le
      rw [circleIntegral.integral_sub hint_sub hint_c,
        show (∮ z in C(c, r), ouRep ha (R z₀ g).1 x) =
          ouRep ha (R z₀ g).1 x * ∮ z in C(c, r), (1 : ℂ) by
            rw [← circleIntegral.integral_const_mul]; simp only [mul_one],
        circleIntegral_one, mul_zero, sub_zero]
    have hPm1 : (cInt R (fun _ => 1) c r g).1 ∈ formDomain ha := by
      obtain ⟨hD, -⟩ := cInt_mem_T H hr.le (hS hz₀) hS hRc continuousOn_const g
      exact mem_formDomain_of_ouDomain ha ⟨_, (Submodule.mem_prod.mp hD).1⟩
    have hPeq : (rieszP R c r g).1 = (2 * ↑π * I)⁻¹ • (cInt R (fun _ => 1) c r g).1 := rfl
    rw [hPeq, ouRep_smul_of_mem ha _ hPm1 (smul_mem_formDomain ha _ hPm1) hx, hval_cInt,
      norm_mul, norm_inv]
    have hnorm_2pi : ‖(2 * (π : ℂ) * I)‖ = 2 * π := by
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    rw [hnorm_2pi]
    have hbd := circleIntegral.norm_integral_le_of_norm_le_const hr.le
      (f := fun z => ouRep ha (R z g).1 x) (C := L₁ * ‖g‖) fun z hz => (hL z hz g).1
    calc (2 * π)⁻¹ * ‖∮ z in C(c, r), ouRep ha (R z g).1 x‖
        ≤ (2 * π)⁻¹ * (2 * π * r * (L₁ * ‖g‖)) :=
          mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = r * L₁ * ‖g‖ := by field_simp
  · -- Component 2 (symmetric)
    set z₀ : ℂ := circleMap c r 0
    have hz₀ : z₀ ∈ sphere c r := circleMap_mem_sphere c hr.le 0
    have hRz₀_2 : ∀ w : 𝓗 × 𝓗, (R z₀ w).2 ∈ formDomain ha := fun w =>
      mem_formDomain_of_ouDomain ha ⟨_, (Submodule.mem_prod.mp (H.mem z₀ (hS hz₀) w)).2⟩
    let T₂_lin : (𝓗 × 𝓗) →ₗ[ℂ] ℂ :=
      { toFun := fun w => ouRep ha (R z₀ w).2 x
        map_add' := fun w₁ w₂ => by
          have h1 : (R z₀ (w₁ + w₂)).2 = (R z₀ w₁).2 + (R z₀ w₂).2 := by
            rw [map_add, Prod.snd_add]
          rw [h1, ouRep_add_of_mem ha (hRz₀_2 w₁) (hRz₀_2 w₂)
            (add_mem_formDomain ha (hRz₀_2 w₁) (hRz₀_2 w₂)) hx]
        map_smul' := fun t w => by
          have h1 : (R z₀ (t • w)).2 = t • (R z₀ w).2 := by
            rw [map_smul, Prod.smul_snd]
          rw [h1, ouRep_smul_of_mem ha t (hRz₀_2 w) (smul_mem_formDomain ha t (hRz₀_2 w)) hx]
          rfl }
    let T₂ : (𝓗 × 𝓗) →L[ℂ] ℂ := T₂_lin.mkContinuous L₂ fun w => (hL z₀ hz₀ w).2
    have hT₂ : ∀ w, T₂ w = ouRep ha (R z₀ w).2 x := fun _ => rfl
    have hfac := congrArg (fun A : (𝓗 × 𝓗) →L[ℂ] (𝓗 × 𝓗) => A g)
      (cInt_factor H hr.le (hS hz₀) hS hRc (φ := fun _ => (1 : ℂ)) continuousOn_const)
    rw [circleIntegral_one, zero_smul, zero_add] at hfac
    have hci : CircleIntegrable (fun z => (1 * (z₀ - z)) • R z) c r :=
      cInt_integrable hr.le hRc (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
    have hci_g : CircleIntegrable (fun z => (1 * (z₀ - z)) • R z g) c r :=
      ((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).smul
        ((ContinuousLinearMap.apply ℂ (𝓗 × 𝓗) g).continuous.comp_continuousOn hRc)).circleIntegrable
        hr.le
    have hval_cInt : ouRep ha (cInt R (fun _ => 1) c r g).2 x =
        ∮ z in C(c, r), ouRep ha (R z g).2 x := by
      have h1 : (cInt R (fun _ => 1) c r g).2 = (R z₀ (cInt R (fun z => 1 * (z₀ - z)) c r g)).2 :=
        congrArg Prod.snd hfac
      rw [h1, ← hT₂, cInt_apply hci g, ← clm_circleIntegral T₂ hci_g]
      have hcongr : ∀ z ∈ sphere c r,
          T₂ ((1 * (z₀ - z)) • R z g) = ouRep ha (R z g).2 x - ouRep ha (R z₀ g).2 x := by
        intro z hz
        have hRz : (R z g).2 ∈ formDomain ha :=
          mem_formDomain_of_ouDomain ha ⟨_, (Submodule.mem_prod.mp (H.mem z (hS hz) g)).2⟩
        have hId := congrArg (fun A : (𝓗 × 𝓗) →L[ℂ] (𝓗 × 𝓗) => A g) (H.factor (hS hz₀) (hS hz))
        have hsub : (R z₀ ((1 * (z₀ - z)) • R z g)).2 = (R z g).2 - (R z₀ g).2 := by
          have h2 : R z₀ ((1 * (z₀ - z)) • R z g) = (z₀ - z) • (R z₀ * R z) g := by
            rw [one_mul, map_smul]; rfl
          have h3 : (z₀ - z) • (R z₀ * R z) g = R z g - R z₀ g := by
            simp only [add_apply, smul_apply] at hId
            exact eq_sub_of_add_eq' hId.symm
          rw [h2, h3, Prod.snd_sub]
        rw [hT₂, hsub, ouRep_sub_of_mem ha hRz (hRz₀_2 g) (sub_mem_formDomain ha hRz (hRz₀_2 g)) hx]
      rw [circleIntegral.integral_congr hr.le hcongr]
      have hint_sub : CircleIntegrable (fun z => ouRep ha (R z g).2 x) c r := by
        have hc : ContinuousOn (fun z => T₂ ((1 * (z₀ - z)) • R z g) + ouRep ha (R z₀ g).2 x)
            (sphere c r) :=
          (T₂.continuous.comp_continuousOn
            ((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).smul
              ((ContinuousLinearMap.apply ℂ (𝓗 × 𝓗) g).continuous.comp_continuousOn hRc))).add
            continuousOn_const
        have hce : ContinuousOn (fun z => ouRep ha (R z g).2 x) (sphere c r) :=
          hc.congr fun z hz => by dsimp only; rw [hcongr z hz]; ring
        exact hce.circleIntegrable hr.le
      have hint_c : CircleIntegrable (fun _ : ℂ => ouRep ha (R z₀ g).2 x) c r :=
        continuousOn_const.circleIntegrable hr.le
      rw [circleIntegral.integral_sub hint_sub hint_c,
        show (∮ z in C(c, r), ouRep ha (R z₀ g).2 x) =
          ouRep ha (R z₀ g).2 x * ∮ z in C(c, r), (1 : ℂ) by
            rw [← circleIntegral.integral_const_mul]; simp only [mul_one],
        circleIntegral_one, mul_zero, sub_zero]
    have hPm2 : (cInt R (fun _ => 1) c r g).2 ∈ formDomain ha := by
      obtain ⟨hD, -⟩ := cInt_mem_T H hr.le (hS hz₀) hS hRc continuousOn_const g
      exact mem_formDomain_of_ouDomain ha ⟨_, (Submodule.mem_prod.mp hD).2⟩
    have hPeq : (rieszP R c r g).2 = (2 * ↑π * I)⁻¹ • (cInt R (fun _ => 1) c r g).2 := rfl
    rw [hPeq, ouRep_smul_of_mem ha _ hPm2 (smul_mem_formDomain ha _ hPm2) hx, hval_cInt,
      norm_mul, norm_inv]
    have hnorm_2pi : ‖(2 * (π : ℂ) * I)‖ = 2 * π := by
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    rw [hnorm_2pi]
    have hbd := circleIntegral.norm_integral_le_of_norm_le_const hr.le
      (f := fun z => ouRep ha (R z g).2 x) (C := L₂ * ‖g‖) fun z hz => (hL z hz g).2
    calc (2 * π)⁻¹ * ‖∮ z in C(c, r), ouRep ha (R z g).2 x‖
        ≤ (2 * π)⁻¹ * (2 * π * r * (L₂ * ‖g‖)) :=
          mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = r * L₂ * ‖g‖ := by field_simp

/-- **Contour integration of `formNormSq` bounds for `rieszP`**:
if `formNormSq ha (R z g).i ≤ Dᵢ * ‖g‖ ^ 2` uniformly on `sphere c r`, then
`formNormSq ha (rieszP R c r g).i ≤ r ^ 2 * Dᵢ * ‖g‖ ^ 2` for `i = 1, 2`. -/
theorem rieszP_formNormSq_le (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (Vm Bm Cm Rm : Mult) {R : ℂ → (𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗)}
    (H : IsResolventOn (coupledLin ha hν1 hν2 Vm Bm Cm Rm)
      (nonEig (coupledLin ha hν1 hν2 Vm Bm Cm Rm)) R)
    {c : ℂ} {r D₁ D₂ : ℝ} (hr : 0 < r) (hD₁0 : 0 ≤ D₁) (hD₂0 : 0 ≤ D₂)
    (hS : sphere c r ⊆ nonEig (coupledLin ha hν1 hν2 Vm Bm Cm Rm))
    (hRc : ContinuousOn R (sphere c r))
    (hD : ∀ z ∈ sphere c r, ∀ g : 𝓗 × 𝓗,
      formNormSq ha (R z g).1 ≤ D₁ * ‖g‖ ^ 2 ∧ formNormSq ha (R z g).2 ≤ D₂ * ‖g‖ ^ 2)
    (g : 𝓗 × 𝓗) :
    formNormSq ha (rieszP R c r g).1 ≤ r ^ 2 * D₁ * ‖g‖ ^ 2 ∧
    formNormSq ha (rieszP R c r g).2 ≤ r ^ 2 * D₂ * ‖g‖ ^ 2 := by
  have hmem_P := rieszP_mem_prod_ouDomain ha hν1 hν2 Vm Bm Cm Rm H hr hS hRc g
  have hP1m : (rieszP R c r g).1 ∈ formDomain ha :=
    mem_formDomain_of_ouDomain ha ⟨_, (Submodule.mem_prod.mp hmem_P).1⟩
  have hP2m : (rieszP R c r g).2 ∈ formDomain ha :=
    mem_formDomain_of_ouDomain ha ⟨_, (Submodule.mem_prod.mp hmem_P).2⟩
  have hci : CircleIntegrable (fun z => (1 : ℂ) • R z) c r :=
    cInt_integrable hr.le hRc continuousOn_const
  have hci_g : CircleIntegrable (fun z => R z g) c r :=
    ((ContinuousLinearMap.apply ℂ (𝓗 × 𝓗) g).continuous.comp_continuousOn hRc).circleIntegrable
      hr.le
  have hRg_cont : Continuous (fun θ : ℝ => R (circleMap c r θ) g) :=
    ((ContinuousLinearMap.apply ℂ (𝓗 × 𝓗) g).continuous.comp_continuousOn hRc).comp_continuous
      (continuous_circleMap c r) (fun θ => circleMap_mem_sphere c hr.le θ)
  have hnorm_2pi : ‖(2 * (π : ℂ) * I)‖ = 2 * π := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have h2pi : 0 < 2 * π := Real.two_pi_pos
  have hderiv_norm : ∀ θ : ℝ, ‖deriv (circleMap c r) θ‖ = r := fun θ => by
    rw [deriv_circleMap, norm_mul, Complex.norm_I, mul_one, norm_circleMap_zero, abs_of_pos hr]
  -- Helper for an arbitrary continuous projection `πc : 𝓗 × 𝓗 →L[ℂ] 𝓗`
  have hcomp : ∀ (πc : (𝓗 × 𝓗) →L[ℂ] 𝓗) (Dc : ℝ), 0 ≤ Dc →
      πc (rieszP R c r g) ∈ formDomain ha →
      (∀ z ∈ sphere c r, πc (R z g) ∈ formDomain ha ∧ formNormSq ha (πc (R z g)) ≤ Dc * ‖g‖ ^ 2) →
      formNormSq ha (πc (rieszP R c r g)) ≤ r ^ 2 * Dc * ‖g‖ ^ 2 := by
    intro πc Dc hDc0 hPm hRzD
    refine hPm.tsum_le_of_sum_le (fun s => ?_)
    have hterm : ∀ n : ℕ, ‖((hermiteBasis ha).repr (πc (rieszP R c r g)) : ℕ → ℂ) n‖ ^ 2 ≤
        (r ^ 2 / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π,
          ‖((hermiteBasis ha).repr (πc (R (circleMap c r θ) g)) : ℕ → ℂ) n‖ ^ 2 := by
      intro n
      let Ln : (𝓗 × 𝓗) →L[ℂ] ℂ := (innerSL ℂ (hermiteBasis ha n : 𝓗)).comp πc
      have hLn_eq : ∀ w : 𝓗 × 𝓗,
          ((hermiteBasis ha).repr (πc w) : ℕ → ℂ) n = Ln w := fun w => by
        rw [HilbertBasis.repr_apply_apply]; rfl
      rw [hLn_eq]
      have hPval : Ln (rieszP R c r g) = (2 * ↑π * I)⁻¹ * ∮ z in C(c, r), Ln (R z g) := by
        show Ln ((2 * ↑π * I)⁻¹ • cInt R (fun _ => 1) c r g) = _
        rw [map_smul, cInt_apply hci g]
        simp only [one_smul, smul_eq_mul]
        rw [← clm_circleIntegral Ln hci_g]
      have h1 : ‖Ln (rieszP R c r g)‖ ≤
          (r / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π, ‖Ln (R (circleMap c r θ) g)‖ := by
        rw [hPval, norm_mul, norm_inv, hnorm_2pi]
        have hci_norm : ‖∮ z in C(c, r), Ln (R z g)‖ ≤
            ∫ θ in (0 : ℝ)..2 * π, r * ‖Ln (R (circleMap c r θ) g)‖ := by
          unfold circleIntegral
          refine (intervalIntegral.norm_integral_le_integral_norm h2pi.le).trans (le_of_eq ?_)
          congr 1; funext θ
          rw [smul_eq_mul, norm_mul, hderiv_norm θ]
        rw [intervalIntegral.integral_const_mul] at hci_norm
        calc (2 * π)⁻¹ * ‖∮ z in C(c, r), Ln (R z g)‖
            ≤ (2 * π)⁻¹ * (r * ∫ θ in (0 : ℝ)..2 * π, ‖Ln (R (circleMap c r θ) g)‖) :=
              mul_le_mul_of_nonneg_left hci_norm (by positivity)
          _ = (r / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π, ‖Ln (R (circleMap c r θ) g)‖ := by ring
      have hcont_n : Continuous (fun θ : ℝ => ‖Ln (R (circleMap c r θ) g)‖) :=
        (Ln.continuous.comp hRg_cont).norm
      have hcs := sq_intervalIntegral_le_two_pi_mul hcont_n
      have hsq1 : ‖Ln (rieszP R c r g)‖ ^ 2 ≤
          ((r / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π, ‖Ln (R (circleMap c r θ) g)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      calc ‖Ln (rieszP R c r g)‖ ^ 2
          ≤ (r / (2 * π)) ^ 2 * (∫ θ in (0 : ℝ)..2 * π, ‖Ln (R (circleMap c r θ) g)‖) ^ 2 := by
            rwa [mul_pow] at hsq1
        _ ≤ (r / (2 * π)) ^ 2 * ((2 * π) * ∫ θ in (0 : ℝ)..2 * π, ‖Ln (R (circleMap c r θ) g)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
        _ = (r ^ 2 / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π, ‖Ln (R (circleMap c r θ) g)‖ ^ 2 := by
            field_simp
        _ = (r ^ 2 / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π,
              ‖((hermiteBasis ha).repr (πc (R (circleMap c r θ) g)) : ℕ → ℂ) n‖ ^ 2 := by
            congr 2; funext θ; rw [hLn_eq]
    have hcont_term : ∀ n : ℕ, Continuous (fun θ : ℝ => 2 * a * (n : ℝ) *
        ‖((hermiteBasis ha).repr (πc (R (circleMap c r θ) g)) : ℕ → ℂ) n‖ ^ 2) := fun n => by
      let Ln : (𝓗 × 𝓗) →L[ℂ] ℂ := (innerSL ℂ (hermiteBasis ha n : 𝓗)).comp πc
      have h1 : Continuous (fun θ => 2 * a * (n : ℝ) * ‖Ln (R (circleMap c r θ) g)‖ ^ 2) :=
        continuous_const.mul ((Ln.continuous.comp hRg_cont).norm.pow 2)
      refine h1.congr fun θ => ?_
      rw [HilbertBasis.repr_apply_apply]; rfl
    have hcont_sum_fn : ∀ t : Finset ℕ, Continuous (fun θ : ℝ => ∑ n ∈ t, 2 * a * (n : ℝ) *
        ‖((hermiteBasis ha).repr (πc (R (circleMap c r θ) g)) : ℕ → ℂ) n‖ ^ 2) := by
      classical
      intro t
      induction t using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert k t hk ih =>
        have heq : (fun θ : ℝ => ∑ n ∈ insert k t, 2 * a * (n : ℝ) *
            ‖((hermiteBasis ha).repr (πc (R (circleMap c r θ) g)) : ℕ → ℂ) n‖ ^ 2) =
          fun θ => 2 * a * (k : ℝ) *
              ‖((hermiteBasis ha).repr (πc (R (circleMap c r θ) g)) : ℕ → ℂ) k‖ ^ 2 +
            ∑ n ∈ t, 2 * a * (n : ℝ) *
              ‖((hermiteBasis ha).repr (πc (R (circleMap c r θ) g)) : ℕ → ℂ) n‖ ^ 2 := by
          funext θ; exact Finset.sum_insert hk
        rw [heq]; exact (hcont_term k).add ih
    have hint_finset : ∀ t : Finset ℕ,
        (∫ θ in (0 : ℝ)..2 * π, ∑ n ∈ t, 2 * a * (n : ℝ) *
            ‖((hermiteBasis ha).repr (πc (R (circleMap c r θ) g)) : ℕ → ℂ) n‖ ^ 2) =
          ∑ n ∈ t, ∫ θ in (0 : ℝ)..2 * π, 2 * a * (n : ℝ) *
            ‖((hermiteBasis ha).repr (πc (R (circleMap c r θ) g)) : ℕ → ℂ) n‖ ^ 2 := by
      classical
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | @insert k t hk ih =>
        have heq : (fun θ : ℝ => ∑ n ∈ insert k t, 2 * a * (n : ℝ) *
            ‖((hermiteBasis ha).repr (πc (R (circleMap c r θ) g)) : ℕ → ℂ) n‖ ^ 2) =
          fun θ => 2 * a * (k : ℝ) *
              ‖((hermiteBasis ha).repr (πc (R (circleMap c r θ) g)) : ℕ → ℂ) k‖ ^ 2 +
            ∑ n ∈ t, 2 * a * (n : ℝ) *
              ‖((hermiteBasis ha).repr (πc (R (circleMap c r θ) g)) : ℕ → ℂ) n‖ ^ 2 := by
          funext θ; exact Finset.sum_insert hk
        rw [heq, intervalIntegral.integral_add ((hcont_term k).intervalIntegrable 0 (2 * π))
          ((hcont_sum_fn t).intervalIntegrable 0 (2 * π)), ih, Finset.sum_insert hk]
    have hsum_le : ∑ n ∈ s, 2 * a * (n : ℝ) *
          ‖((hermiteBasis ha).repr (πc (rieszP R c r g)) : ℕ → ℂ) n‖ ^ 2 ≤
        (r ^ 2 / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π,
          ∑ n ∈ s, 2 * a * (n : ℝ) *
            ‖((hermiteBasis ha).repr (πc (R (circleMap c r θ) g)) : ℕ → ℂ) n‖ ^ 2 := by
      rw [hint_finset s, Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ => ?_
      rw [intervalIntegral.integral_const_mul]
      have h1 := mul_le_mul_of_nonneg_left (hterm n) (show (0 : ℝ) ≤ 2 * a * (n : ℝ) by positivity)
      linarith [show 2 * a * (n : ℝ) * ((r ^ 2 / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π,
          ‖((hermiteBasis ha).repr (πc (R (circleMap c r θ) g)) : ℕ → ℂ) n‖ ^ 2) =
        r ^ 2 / (2 * π) * (2 * a * (n : ℝ) * ∫ θ in (0 : ℝ)..2 * π,
          ‖((hermiteBasis ha).repr (πc (R (circleMap c r θ) g)) : ℕ → ℂ) n‖ ^ 2) by ring]
    refine hsum_le.trans ?_
    have hint_sum : IntervalIntegrable (fun θ => ∑ n ∈ s, 2 * a * (n : ℝ) *
        ‖((hermiteBasis ha).repr (πc (R (circleMap c r θ) g)) : ℕ → ℂ) n‖ ^ 2)
        volume 0 (2 * π) :=
      (hcont_sum_fn s).intervalIntegrable 0 (2 * π)
    have hpt : ∀ θ ∈ Icc (0 : ℝ) (2 * π),
        ∑ n ∈ s, 2 * a * (n : ℝ) *
          ‖((hermiteBasis ha).repr (πc (R (circleMap c r θ) g)) : ℕ → ℂ) n‖ ^ 2 ≤
        Dc * ‖g‖ ^ 2 := fun θ _ => by
      have hz := circleMap_mem_sphere c hr.le θ
      obtain ⟨hRm, hRD⟩ := hRzD (circleMap c r θ) hz
      exact (hRm.sum_le_tsum s fun n _ => by positivity).trans hRD
    have hint_le := intervalIntegral.integral_mono_on h2pi.le hint_sum
      (continuous_const.intervalIntegrable 0 (2 * π)) hpt
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_le
    calc (r ^ 2 / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π, ∑ n ∈ s, 2 * a * (n : ℝ) *
            ‖((hermiteBasis ha).repr (πc (R (circleMap c r θ) g)) : ℕ → ℂ) n‖ ^ 2
        ≤ (r ^ 2 / (2 * π)) * (2 * π * (Dc * ‖g‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = r ^ 2 * Dc * ‖g‖ ^ 2 := by field_simp
  refine ⟨hcomp (ContinuousLinearMap.fst ℂ 𝓗 𝓗) D₁ hD₁0 hP1m (fun z hz =>
      ⟨mem_formDomain_of_ouDomain ha ⟨_, (Submodule.mem_prod.mp (H.mem z (hS hz) g)).1⟩,
        (hD z hz g).1⟩),
    hcomp (ContinuousLinearMap.snd ℂ 𝓗 𝓗) D₂ hD₂0 hP2m (fun z hz =>
      ⟨mem_formDomain_of_ouDomain ha ⟨_, (Submodule.mem_prod.mp (H.mem z (hS hz) g)).2⟩,
        (hD z hz g).2⟩)⟩

end ContourIntegration

/-! ### Section 2: Interior first-derivative bound for coupled eigenfunctions -/

section EigDeriv

variable {a ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- Shifted constant-weight interpolation on `[p, q]`: if `|y| ≤ B₀` and `|y''| ≤ A|y'| + B·B₀`
on `[p, q]` with `h ≤ q - p` and `A h ≤ 1/2`, then `|y'| ≤ 2(2/h + h B) B₀` on `[p, q]`. -/
lemma const_weight_interpolation {y y' y'' : ℝ → ℝ} {p q h A B B₀ : ℝ}
    (hh : 0 < h) (hpq : h ≤ q - p) (hA : 0 ≤ A) (hB : 0 ≤ B) (hB₀ : 0 ≤ B₀)
    (hy : ∀ t ∈ Icc p q, HasDerivAt y (y' t) t)
    (hy' : ∀ t ∈ Icc p q, HasDerivAt y' (y'' t) t)
    (h0 : ∀ t ∈ Icc p q, |y t| ≤ B₀)
    (h2 : ∀ t ∈ Icc p q, |y'' t| ≤ A * |y' t| + B * B₀)
    (hsmall : A * h ≤ 1 / 2) :
    ∀ t ∈ Icc p q, |y' t| ≤ 2 * (2 / h + h * B) * B₀ := by
  intro t ht
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set δ : ℝ := ε / (2 * (2 / h + h * B) + 1)
  have hδ0 : 0 < δ := by positivity
  have hstep := weighted_interpolation (y := fun s => y (p + s)) (y' := fun s => y' (p + s))
    (y'' := fun s => y'' (p + s)) (W := fun _ => B₀ + δ) (X := q - p) (h := h) (A := A) (B := B)
    (ρ := 1) hh hpq hA hB le_rfl
    (fun s hs => by
      have h1 : p + s ∈ Icc p q := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      exact (hy (p + s) h1).comp_const_add p)
    (fun s hs => by
      have h1 : p + s ∈ Icc p q := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      exact (hy' (p + s) h1).comp_const_add p)
    (fun _ _ => by linarith)
    (fun _ _ _ _ _ => le_rfl)
    (fun _ _ _ => by linarith)
    (fun s hs => (h0 (p + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩).trans (by linarith))
    (fun s hs => (h2 (p + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩).trans (by
      have : B * B₀ ≤ B * (B₀ + δ) := mul_le_mul_of_nonneg_left (by linarith) hB
      linarith))
    (by linarith)
    (t - p) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [add_sub_cancel, mul_one] at hstep
  refine hstep.trans ?_
  have hδ_le : 2 * (2 / h + h * B) * δ ≤ ε := by
    have hden : 0 < 2 * (2 / h + h * B) + 1 := by positivity
    rw [show 2 * (2 / h + h * B) * δ = (2 * (2 / h + h * B)) / (2 * (2 / h + h * B) + 1) * ε by
      simp only [δ]; ring]
    have hfrac : 2 * (2 / h + h * B) / (2 * (2 / h + h * B) + 1) ≤ 1 := by
      rw [div_le_one hden]; linarith
    calc 2 * (2 / h + h * B) / (2 * (2 / h + h * B) + 1) * ε ≤ 1 * ε :=
          mul_le_mul_of_nonneg_right hfrac hε.le
      _ = ε := one_mul _
  linarith

/-- **Interior first-derivative bound for coupled eigenfunctions**:
for any eigenvector `w` of `𝓛` with `‖lam‖ ≤ 1`, `Pr.E ≤ Ps²`, `Pr.F ≤ 400 Ps²`, `6 a ≤ Ps`,
on any interval `[p, q] ⊆ (0, 3/2]` of length `≥ 1/Ps` where `‖ouRep w.1‖, ‖ouRep w.2‖ ≤ B₀`,
the rescaled first derivatives satisfy `‖ouRepD w.1 t / Ps‖ ≤ 3232 * B₀` and
`‖ouRepD w.2 t / Ps‖ ≤ 3232 * B₀`. -/
theorem coupled_eig_deriv_strip_bound (Pr : CoupledProfile) (ha : 0 < a)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hμ0 : 0 ≤ Pr.μ) (hμ1 : Pr.μ ≤ 1)
    (hPEc : Continuous Pr.E) (hPFc : Continuous Pr.F)
    (w : (ouDomain ha).prod (ouDomain ha)) {lam : ℂ} (hlam : ‖lam‖ ≤ 1)
    (hw : coupledOp ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
      (Pr.Rm (ν := ν) (by linarith)) w = lam • (w : 𝓗 × 𝓗))
    {Ps p q B₀ : ℝ} (hPs1 : 1 ≤ Ps) (haP : 6 * a ≤ Ps)
    (hE_le : ∀ t ∈ Icc p q, Pr.E t ≤ Ps ^ 2)
    (hF_le : ∀ t ∈ Icc p q, Pr.F t ≤ 400 * Ps ^ 2)
    (hp0 : 0 < p) (hq : q ≤ 3 / 2) (hpq : 1 / Ps ≤ q - p) (hB₀ : 0 ≤ B₀)
    (hval : ∀ t ∈ Icc p q, ‖ouRep ha (w : 𝓗 × 𝓗).1 t‖ ≤ B₀ ∧ ‖ouRep ha (w : 𝓗 × 𝓗).2 t‖ ≤ B₀) :
    ∀ t ∈ Icc p q,
      ‖ouRepD ha (w : 𝓗 × 𝓗).1 t / (Ps : ℂ)‖ ≤ 3232 * B₀ ∧
      ‖ouRepD ha (w : 𝓗 × 𝓗).2 t / (Ps : ℂ)‖ ≤ 3232 * B₀ := by
  have hν0 : 0 < ν := by linarith
  have hPs0 : 0 < Ps := by linarith
  have hPs2 : 1 ≤ Ps ^ 2 := one_le_pow₀ hPs1
  have hVc : Continuous Pr.Vm.f := continuous_const.sub hPEc
  have hBc : Continuous Pr.Bm.f := hPFc.neg
  have hCc : Continuous (Pr.Cm hν0).f := continuous_const.mul hPEc
  have hRc : Continuous (Pr.Rm hν0).f := continuous_const.mul hPFc
  have hdom1 := ouRep_domain ha ⟨(w : 𝓗 × 𝓗).1, (Submodule.mem_prod.mp w.2).1⟩
  have hdom2 := ouRep_domain ha ⟨(w : 𝓗 × 𝓗).2, (Submodule.mem_prod.mp w.2).2⟩
  have hsmall : 3 * a * (1 / Ps) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_iff₀ hPs0]; linarith
  have hνi : ν⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ hν0]; linarith
  -- Fuel classical second derivative
  have hu2 : ∀ t ∈ Icc p q, HasDerivAt (ouRepD ha (w : 𝓗 × 𝓗).1)
      (((ν⁻¹ * (a * t) : ℝ) : ℂ) * ouRepD ha (w : 𝓗 × 𝓗).1 t +
        (ν : ℂ)⁻¹ * ((lam - (Pr.Vm.f t : ℂ)) * ouRep ha (w : 𝓗 × 𝓗).1 t -
          (Pr.Bm.f t : ℂ) * ouRep ha (w : 𝓗 × 𝓗).2 t)) t := by
    intro t ht
    have h := coupled_fuel_classical ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) hVc hBc w hw
      (lt_of_lt_of_le hp0 ht.1)
    refine h.congr_deriv ?_
    push_cast; ring
  have hu_rhs : ∀ t ∈ Icc p q,
      ‖(ν : ℂ)⁻¹ * ((lam - (Pr.Vm.f t : ℂ)) * ouRep ha (w : 𝓗 × 𝓗).1 t -
        (Pr.Bm.f t : ℂ) * ouRep ha (w : 𝓗 × 𝓗).2 t)‖ ≤ 806 * Ps ^ 2 * B₀ := by
    intro t ht
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν0]
    have hV : ‖lam - (Pr.Vm.f t : ℂ)‖ ≤ 2 + Ps ^ 2 := by
      have h1 : |Pr.Vm.f t| ≤ 1 + Ps ^ 2 := by
        show |Pr.μ - Pr.E t| ≤ 1 + Ps ^ 2
        rw [abs_le]; constructor <;> linarith [Pr.hE0 t, hE_le t ht]
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs]; linarith
    have hB : ‖(Pr.Bm.f t : ℂ)‖ ≤ 400 * Ps ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      show |-Pr.F t| ≤ 400 * Ps ^ 2
      rw [abs_neg, abs_of_nonneg (Pr.hF0 t)]; exact hF_le t ht
    have hsub : ‖(lam - (Pr.Vm.f t : ℂ)) * ouRep ha (w : 𝓗 × 𝓗).1 t -
        (Pr.Bm.f t : ℂ) * ouRep ha (w : 𝓗 × 𝓗).2 t‖ ≤ (2 + Ps ^ 2 + 400 * Ps ^ 2) * B₀ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      have t1 : ‖lam - (Pr.Vm.f t : ℂ)‖ * ‖ouRep ha (w : 𝓗 × 𝓗).1 t‖ ≤ (2 + Ps ^ 2) * B₀ :=
        mul_le_mul hV (hval t ht).1 (norm_nonneg _) (by positivity)
      have t2 : ‖(Pr.Bm.f t : ℂ)‖ * ‖ouRep ha (w : 𝓗 × 𝓗).2 t‖ ≤ (400 * Ps ^ 2) * B₀ :=
        mul_le_mul hB (hval t ht).2 (norm_nonneg _) (by positivity)
      linarith
    calc ν⁻¹ * ‖(lam - (Pr.Vm.f t : ℂ)) * ouRep ha (w : 𝓗 × 𝓗).1 t -
            (Pr.Bm.f t : ℂ) * ouRep ha (w : 𝓗 × 𝓗).2 t‖
        ≤ 2 * ((2 + Ps ^ 2 + 400 * Ps ^ 2) * B₀) :=
          mul_le_mul hνi hsub (norm_nonneg _) (by norm_num)
      _ ≤ 806 * Ps ^ 2 * B₀ := by nlinarith
  -- Thermal classical second derivative
  have hv2 : ∀ t ∈ Icc p q, HasDerivAt (ouRepD ha (w : 𝓗 × 𝓗).2)
      (((a * t : ℝ) : ℂ) * ouRepD ha (w : 𝓗 × 𝓗).2 t +
        ((lam - ((Pr.Rm hν0).f t : ℂ)) * ouRep ha (w : 𝓗 × 𝓗).2 t -
          ((Pr.Cm hν0).f t : ℂ) * ouRep ha (w : 𝓗 × 𝓗).1 t)) t := by
    intro t ht
    have h := coupled_thermal_classical ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) hCc hRc w hw
      (lt_of_lt_of_le hp0 ht.1)
    refine h.congr_deriv ?_
    ring
  have hv_rhs : ∀ t ∈ Icc p q,
      ‖(lam - ((Pr.Rm hν0).f t : ℂ)) * ouRep ha (w : 𝓗 × 𝓗).2 t -
        ((Pr.Cm hν0).f t : ℂ) * ouRep ha (w : 𝓗 × 𝓗).1 t‖ ≤ 806 * Ps ^ 2 * B₀ := by
    intro t ht
    have hR : ‖lam - ((Pr.Rm hν0).f t : ℂ)‖ ≤ 1 + 800 * Ps ^ 2 := by
      have h1 : |(Pr.Rm hν0).f t| ≤ 800 * Ps ^ 2 := by
        show |ν⁻¹ * Pr.F t| ≤ 800 * Ps ^ 2
        rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hν0.le) (Pr.hF0 t))]
        calc ν⁻¹ * Pr.F t ≤ 2 * (400 * Ps ^ 2) := mul_le_mul hνi (hF_le t ht) (Pr.hF0 t) (by norm_num)
          _ = 800 * Ps ^ 2 := by ring
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs]; linarith
    have hC : ‖((Pr.Cm hν0).f t : ℂ)‖ ≤ 2 * Ps ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      show |ν⁻¹ * Pr.E t| ≤ 2 * Ps ^ 2
      rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hν0.le) (Pr.hE0 t))]
      exact mul_le_mul hνi (hE_le t ht) (Pr.hE0 t) (by norm_num)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have t1 : ‖lam - ((Pr.Rm hν0).f t : ℂ)‖ * ‖ouRep ha (w : 𝓗 × 𝓗).2 t‖ ≤ (1 + 800 * Ps ^ 2) * B₀ :=
      mul_le_mul hR (hval t ht).2 (norm_nonneg _) (by positivity)
    have t2 : ‖((Pr.Cm hν0).f t : ℂ)‖ * ‖ouRep ha (w : 𝓗 × 𝓗).1 t‖ ≤ (2 * Ps ^ 2) * B₀ :=
      mul_le_mul hC (hval t ht).1 (norm_nonneg _) (by positivity)
    nlinarith
  -- Apply `const_weight_interpolation` to real and imaginary parts of `u` and `v`
  have hcomp_deriv : ∀ (f f' : ℝ → ℂ) (α : ℝ → ℝ) (g : ℝ → ℂ),
      (∀ t ∈ Icc p q, HasDerivAt f (f' t) t) →
      (∀ t ∈ Icc p q, HasDerivAt f' (((α t : ℝ) : ℂ) * f' t + g t) t) →
      (∀ t ∈ Icc p q, |α t| ≤ 3 * a) →
      (∀ t ∈ Icc p q, ‖f t‖ ≤ B₀) →
      (∀ t ∈ Icc p q, ‖g t‖ ≤ 806 * Ps ^ 2 * B₀) →
      ∀ t ∈ Icc p q, ‖f' t / (Ps : ℂ)‖ ≤ 3232 * B₀ := by
    intro f f' α g hf hf' hα hf0 hg t ht
    have hre := const_weight_interpolation (y := fun s => (f s).re) (y' := fun s => (f' s).re)
      (y'' := fun s => α s * (f' s).re + (g s).re) (p := p) (q := q) (h := 1 / Ps)
      (A := 3 * a) (B := 806 * Ps ^ 2) (B₀ := B₀) (by positivity) hpq (by positivity)
      (by positivity) hB₀
      (fun s hs => Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hf s hs))
      (fun s hs => by
        have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hf' s hs)
        refine h.congr_deriv ?_
        simp only [Complex.reCLM_apply, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero])
      (fun s hs => (Complex.abs_re_le_norm (f s)).trans (hf0 s hs))
      (fun s hs => by
        refine (abs_add_le _ _).trans (add_le_add ?_ ((Complex.abs_re_le_norm (g s)).trans (hg s hs)))
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hα s hs) (abs_nonneg _))
      hsmall t ht
    have him := const_weight_interpolation (y := fun s => (f s).im) (y' := fun s => (f' s).im)
      (y'' := fun s => α s * (f' s).im + (g s).im) (p := p) (q := q) (h := 1 / Ps)
      (A := 3 * a) (B := 806 * Ps ^ 2) (B₀ := B₀) (by positivity) hpq (by positivity)
      (by positivity) hB₀
      (fun s hs => Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (hf s hs))
      (fun s hs => by
        have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (hf' s hs)
        refine h.congr_deriv ?_
        simp only [Complex.imCLM_apply, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero])
      (fun s hs => (Complex.abs_im_le_norm (f s)).trans (hf0 s hs))
      (fun s hs => by
        refine (abs_add_le _ _).trans (add_le_add ?_ ((Complex.abs_im_le_norm (g s)).trans (hg s hs)))
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hα s hs) (abs_nonneg _))
      hsmall t ht
    have hcoeff : 2 * (2 / (1 / Ps) + 1 / Ps * (806 * Ps ^ 2)) * B₀ = 1616 * Ps * B₀ := by
      field_simp; ring
    rw [hcoeff] at hre him
    have hnorm : ‖f' t‖ ≤ |(f' t).re| + |(f' t).im| := Complex.norm_le_abs_re_add_abs_im (f' t)
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hPs0, div_le_iff₀ hPs0]
    linarith
  intro t ht
  refine ⟨hcomp_deriv (ouRep ha (w : 𝓗 × 𝓗).1) (ouRepD ha (w : 𝓗 × 𝓗).1)
      (fun s => ν⁻¹ * (a * s))
      (fun s => (ν : ℂ)⁻¹ * ((lam - (Pr.Vm.f s : ℂ)) * ouRep ha (w : 𝓗 × 𝓗).1 s -
        (Pr.Bm.f s : ℂ) * ouRep ha (w : 𝓗 × 𝓗).2 s))
      (fun s hs => hdom1.2.2.1 s (lt_of_lt_of_le hp0 hs.1)) hu2
      (fun s hs => by
        rw [abs_of_nonneg (by have : 0 < s := lt_of_lt_of_le hp0 hs.1; positivity)]
        have : a * s ≤ 3 / 2 * a := by nlinarith [hs.2]
        calc ν⁻¹ * (a * s) ≤ 2 * (3 / 2 * a) := mul_le_mul hνi this (by have : 0 < s := lt_of_lt_of_le hp0 hs.1; positivity) (by norm_num)
          _ = 3 * a := by ring)
      (fun s hs => (hval s hs).1) hu_rhs t ht,
    hcomp_deriv (ouRep ha (w : 𝓗 × 𝓗).2) (ouRepD ha (w : 𝓗 × 𝓗).2)
      (fun s => a * s)
      (fun s => (lam - ((Pr.Rm hν0).f s : ℂ)) * ouRep ha (w : 𝓗 × 𝓗).2 s -
        ((Pr.Cm hν0).f s : ℂ) * ouRep ha (w : 𝓗 × 𝓗).1 s)
      (fun s hs => hdom2.2.2.1 s (lt_of_lt_of_le hp0 hs.1)) hv2
      (fun s hs => by
        rw [abs_of_nonneg (by have : 0 < s := lt_of_lt_of_le hp0 hs.1; positivity)]
        nlinarith [hs.2])
      (fun s hs => (hval s hs).2) hv_rhs t ht⟩

end EigDeriv

/-! ### Section 3: Real unit eigenvector extraction -/

section RealUnitEigen

variable {a ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- **Real unit eigenvector from any nonzero eigenvector for a real eigenvalue**:
since `coupledOp` commutes with conjugation (`coupledOp_star`), either `w + star w` or
`(-I) • (w - star w)` is a nonzero real eigenvector; scaling by its inverse norm gives
`φ` with `‖φ‖ = 1`, `star φ = φ`, and `coupledOp φ = lam • φ`. -/
theorem exists_real_unit_eigen (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (Vm Bm Cm Rm : Mult) {lam : ℝ} (w : (ouDomain ha).prod (ouDomain ha))
    (hw0 : (w : 𝓗 × 𝓗) ≠ 0)
    (hwe : coupledOp ha hν1 hν2 Vm Bm Cm Rm w = (lam : ℂ) • (w : 𝓗 × 𝓗)) :
    ∃ φ : (ouDomain ha).prod (ouDomain ha),
      ‖(φ : 𝓗 × 𝓗)‖ = 1 ∧ star (φ : 𝓗 × 𝓗) = (φ : 𝓗 × 𝓗) ∧
      coupledOp ha hν1 hν2 Vm Bm Cm Rm φ = (lam : ℂ) • (φ : 𝓗 × 𝓗) := by
  set ws := starProdDom ha w
  have hws_e : coupledOp ha hν1 hν2 Vm Bm Cm Rm ws = (lam : ℂ) • (ws : 𝓗 × 𝓗) := by
    rw [coupledOp_star, hwe, Prod_Lp_star_smul, Complex.conj_ofReal, coe_starProdDom]
  set w₁ : (ouDomain ha).prod (ouDomain ha) := w + ws
  set w₂ : (ouDomain ha).prod (ouDomain ha) := (-I) • (w - ws)
  have hstar_invol : star (star (w : 𝓗 × 𝓗)) = (w : 𝓗 × 𝓗) := star_star _
  have hstar_add : ∀ x y : 𝓗 × 𝓗, star (x + y) = star x + star y := fun x y =>
    Prod.ext (Lp_star_add x.1 y.1) (Lp_star_add x.2 y.2)
  have hstar_sub : ∀ x y : 𝓗 × 𝓗, star (x - y) = star x - star y := fun x y => by
    rw [sub_eq_add_neg, show -y = (-1 : ℂ) • y from (neg_one_smul ℂ y).symm,
      hstar_add, Prod_Lp_star_smul, map_neg, map_one, neg_one_smul, ← sub_eq_add_neg]
  have hw₁_star : star (w₁ : 𝓗 × 𝓗) = (w₁ : 𝓗 × 𝓗) := by
    show star ((w : 𝓗 × 𝓗) + (ws : 𝓗 × 𝓗)) = (w : 𝓗 × 𝓗) + (ws : 𝓗 × 𝓗)
    rw [coe_starProdDom, hstar_add, hstar_invol, add_comm]
  have hw₂_star : star (w₂ : 𝓗 × 𝓗) = (w₂ : 𝓗 × 𝓗) := by
    show star ((-I) • ((w : 𝓗 × 𝓗) - (ws : 𝓗 × 𝓗))) = (-I) • ((w : 𝓗 × 𝓗) - (ws : 𝓗 × 𝓗))
    rw [coe_starProdDom, Prod_Lp_star_smul, map_neg, Complex.conj_I, neg_neg, hstar_sub,
      hstar_invol, ← neg_sub, smul_neg, ← neg_smul]
  have hw₁_e : coupledOp ha hν1 hν2 Vm Bm Cm Rm w₁ = (lam : ℂ) • (w₁ : 𝓗 × 𝓗) := by
    have hlin := (coupledLin ha hν1 hν2 Vm Bm Cm Rm).map_add w ws
    change coupledOp ha hν1 hν2 Vm Bm Cm Rm w₁ =
      coupledOp ha hν1 hν2 Vm Bm Cm Rm w + coupledOp ha hν1 hν2 Vm Bm Cm Rm ws at hlin
    rw [hlin, hwe, hws_e, ← smul_add]; rfl
  have hw₂_e : coupledOp ha hν1 hν2 Vm Bm Cm Rm w₂ = (lam : ℂ) • (w₂ : 𝓗 × 𝓗) := by
    have h1 := (coupledLin ha hν1 hν2 Vm Bm Cm Rm).map_smul (-I) (w - ws)
    have h2 := (coupledLin ha hν1 hν2 Vm Bm Cm Rm).map_sub w ws
    change coupledOp ha hν1 hν2 Vm Bm Cm Rm w₂ = (-I) • coupledOp ha hν1 hν2 Vm Bm Cm Rm (w - ws) at h1
    change coupledOp ha hν1 hν2 Vm Bm Cm Rm (w - ws) =
      coupledOp ha hν1 hν2 Vm Bm Cm Rm w - coupledOp ha hν1 hν2 Vm Bm Cm Rm ws at h2
    rw [h1, h2, hwe, hws_e, ← smul_sub, smul_comm]; rfl
  have hne : (w₁ : 𝓗 × 𝓗) ≠ 0 ∨ (w₂ : 𝓗 × 𝓗) ≠ 0 := by
    by_contra hboth
    push Not at hboth
    apply hw0
    have h2w : (2 : ℂ) • (w : 𝓗 × 𝓗) = (w₁ : 𝓗 × 𝓗) + I • (w₂ : 𝓗 × 𝓗) := by
      show (2 : ℂ) • (w : 𝓗 × 𝓗) =
        ((w : 𝓗 × 𝓗) + (ws : 𝓗 × 𝓗)) + I • ((-I) • ((w : 𝓗 × 𝓗) - (ws : 𝓗 × 𝓗)))
      rw [smul_smul, show I * (-I) = (1 : ℂ) by rw [mul_neg, Complex.I_mul_I, neg_neg], one_smul]
      module
    rw [hboth.1, hboth.2, smul_zero, add_zero] at h2w
    exact (smul_eq_zero.mp h2w).resolve_left (by norm_num)
  have hscale : ∀ u : (ouDomain ha).prod (ouDomain ha), (u : 𝓗 × 𝓗) ≠ 0 →
      star (u : 𝓗 × 𝓗) = (u : 𝓗 × 𝓗) →
      coupledOp ha hν1 hν2 Vm Bm Cm Rm u = (lam : ℂ) • (u : 𝓗 × 𝓗) →
      ∃ φ : (ouDomain ha).prod (ouDomain ha),
        ‖(φ : 𝓗 × 𝓗)‖ = 1 ∧ star (φ : 𝓗 × 𝓗) = (φ : 𝓗 × 𝓗) ∧
        coupledOp ha hν1 hν2 Vm Bm Cm Rm φ = (lam : ℂ) • (φ : 𝓗 × 𝓗) := by
    intro u hu0 hus hue
    have hnu : 0 < ‖(u : 𝓗 × 𝓗)‖ := norm_pos_iff.mpr hu0
    refine ⟨((‖(u : 𝓗 × 𝓗)‖⁻¹ : ℝ) : ℂ) • u, ?_, ?_, ?_⟩
    · rw [Submodule.coe_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hnu), inv_mul_cancel₀ hnu.ne']
    · rw [Submodule.coe_smul, Prod_Lp_star_smul, Complex.conj_ofReal, hus]
    · have h1 := (coupledLin ha hν1 hν2 Vm Bm Cm Rm).map_smul ((‖(u : 𝓗 × 𝓗)‖⁻¹ : ℝ) : ℂ) u
      change coupledOp ha hν1 hν2 Vm Bm Cm Rm (((‖(u : 𝓗 × 𝓗)‖⁻¹ : ℝ) : ℂ) • u) =
        ((‖(u : 𝓗 × 𝓗)‖⁻¹ : ℝ) : ℂ) • coupledOp ha hν1 hν2 Vm Bm Cm Rm u at h1
      rw [h1, hue, smul_comm]; rfl
  rcases hne with h1 | h2
  · exact hscale w₁ h1 hw₁_star hw₁_e
  · exact hscale w₂ h2 hw₂_star hw₂_e

end RealUnitEigen

/-! ### Section 4: Source elimination bound `‖elimH g‖` from `CPAssemble` rows -/

section ElimHBound

variable {a ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- **Source bound `‖elimH g‖` from the scalar rows of `CPAssemble`**:
exact extraction of `‖elimH ν (P.Sr hν) P.ME (Γ z) (Φ z) W g‖ ≤ Mw * (3 ρ_Γ + 2 ρ_K) * ‖g‖`. -/
theorem elimH_circle_bound (P : CoupledProfile) (ha : 0 < a) (ha1 : 1 ≤ a)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hν : 0 < ν) (hμ0 : 0 ≤ P.μ) (hμa : P.μ ≤ a)
    {Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2 P.Vm) (nonEig (commonLin ha hν1 hν2 P.Vm)) Φ)
    {z : ℂ} (hzΓ : z ∈ nonEig (ouGenLin ha)) (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2 P.Vm))
    (hz8 : -(a / 8) ≤ z.re) (hz0 : z ≠ 0) (hzs : ‖z‖ ≤ a / 2)
    {Mw : ℝ} (hMw : ‖Ring.inverse (1 - schurOp (P.Sr hν) P.ME (Γ z) (Φ z))‖ ≤ Mw)
    (Pf Rf : 𝓗 →L[ℂ] 𝓗) (hsplit : ∀ x, Φ z x = z⁻¹ • Pf x + Rf x)
    {p ρf eR δP τP κΦ m₁ Rint Rm : ℝ} (hp : ‖Pf‖ ≤ p) (hρf : ‖Rf‖ ≤ ρf)
    (hRfE : ∀ x, Rf x ∈ formDomain ha ∧ formNormSq ha (Rf x) ≤ eR * ‖x‖ ^ 2)
    (hDP : ∀ x, ‖frameD ha ν P.μ (Pf x)‖ ≤ δP * ‖x‖)
    (hτP : ∀ x, ‖((P.Sr hν).op (frameBreg ha ν P.μ z (Pf x)) : 𝓗)‖ ≤ τP * ‖x‖)
    (hκΦ : ‖(Φ z).comp ((P.Sr hν).op : 𝓗 →L[ℂ] 𝓗)‖ ≤ κΦ)
    (hm₁ : ‖(innerSL ℂ (hermiteBasis ha 1 : 𝓗)).comp ((Φ z).comp ((P.Sr hν).op : 𝓗 →L[ℂ] 𝓗))‖ ≤ m₁)
    (hSi : IntegrableOn (fun x => (P.Sr hν).f x ^ 2) (Ioi 0))
    (hS : ∫ x in Ioi 0, (P.Sr hν).f x ^ 2 ≤ Rint)
    (hmi : IntegrableOn (fun x => (P.Sr hν).f x ^ 2 * ouW a x) (Ioi 0))
    (hm : ∫ x in Ioi 0, (P.Sr hν).f x ^ 2 * ouW a x ≤ Rm) (g : 𝓗 × 𝓗) :
    ‖elimH ν (P.Sr hν) P.ME (Γ z) (Φ z)
      (Ring.inverse (1 - schurOp (P.Sr hν) P.ME (Γ z) (Φ z))) g‖ ≤
    Mw * (3 * cpRG a Rint Rm z +
      2 * cpRK a ν P.μ ρf δP (cpTR a ρf eR Rint) τP (Real.sqrt Rm / hermC a 0) z) * ‖g‖ := by
  have hM0 : 0 ≤ Mw := (norm_nonneg _).trans hMw
  have hρf0 : 0 ≤ ρf := (norm_nonneg _).trans hρf
  have hτR : ∀ x, ‖((P.Sr hν).op (frameBreg ha ν P.μ z (Rf x)) : 𝓗)‖ ≤
      cpTR a ρf eR Rint * ‖x‖ := by
    intro x
    obtain ⟨hmem, hE⟩ := hRfE x
    obtain ⟨hmem', hD'⟩ := frameBreg_form_bound ha hν1 hν2 hμ0 hμa z hmem
    have hN : ‖frameBreg ha ν P.μ z (Rf x)‖ ≤ 4 * ρf * ‖x‖ := by
      refine ((frameBreg ha ν P.μ z).le_opNorm _).trans ?_
      calc ‖frameBreg ha ν P.μ z‖ * ‖Rf x‖ ≤ 4 * (ρf * ‖x‖) :=
            mul_le_mul (norm_frameBreg_le_four ha hν1 hν2 hμ0 hμa z)
              ((Rf.le_opNorm x).trans (mul_le_mul_of_nonneg_right hρf (norm_nonneg _)))
              (norm_nonneg _) (by norm_num)
        _ = 4 * ρf * ‖x‖ := by ring
    have hD : formNormSq ha (frameBreg ha ν P.μ z (Rf x)) ≤ 16 * eR * ‖x‖ ^ 2 := by
      calc formNormSq ha (frameBreg ha ν P.μ z (Rf x)) ≤ 16 * formNormSq ha (Rf x) := hD'
        _ ≤ 16 * (eR * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left hE (by norm_num)
        _ = 16 * eR * ‖x‖ ^ 2 := by ring
    refine (row_form ha (P.Sr hν) hmem' hN hD hSi hS).trans (le_of_eq ?_)
    unfold cpTR
    have hx0 := norm_nonneg x
    have e : 4 * (4 * ρf * ‖x‖) ^ 2 * (16 * eR * ‖x‖ ^ 2 + a / 2 * (4 * ρf * ‖x‖) ^ 2) =
        (4 * (4 * ρf) ^ 2 * (16 * eR + a / 2 * (4 * ρf) ^ 2)) * (‖x‖ ^ 2) ^ 2 := by ring
    have heR0 : 0 ≤ eR := by
      by_contra hneg; push Not at hneg
      have h1 := (hRfE (hermiteBasis ha 0)).2
      rw [(hermiteBasis ha).orthonormal.1 0] at h1
      linarith [formNormSq_nonneg' ha (Rf (hermiteBasis ha 0))]
    rw [e, Real.sqrt_mul (by have := ha.le; positivity), Real.sqrt_sq (by positivity),
      Real.sqrt_mul (Real.sqrt_nonneg _), Real.sqrt_sq hx0]
    ring
  obtain ⟨-, hρK, -⟩ := bracket_bounds P ha hν1 hν2 hν hμ0 hμa HΓ HΦ hzΓ hzΦ hz8 hz0 hzs Pf Rf
    hsplit hp hρf hDP (sr_hermite_zero_le ha (P.Sr hν) hmi hm) hτR hτP hκΦ hm₁
  have hρΓ : ∀ x, ‖((P.Sr hν).op (Γ z x) : 𝓗)‖ ≤ cpRG a Rint Rm z * ‖x‖ := by
    intro x
    have h := row_thermal ha ha1 (P.Sr hν) ⟨Γ z x, HΓ.mem z hzΓ x⟩ (HΓ.right z hzΓ x) hz8 hz0
      hzs hSi hS hmi hm
    have hR0 : 0 ≤ Rint := (setIntegral_nonneg measurableSet_Ioi fun y _ => sq_nonneg _).trans hS
    have hRm0 : 0 ≤ Rm := le_trans (setIntegral_nonneg measurableSet_Ioi fun y _ =>
      mul_nonneg (sq_nonneg _) (ouW_pos a y).le) hm
    have h0 : 0 ≤ 72 * Rint + 2 * Rm / (hermC a 0 ^ 2 * ‖z‖ ^ 2) := by positivity
    have h2 : ‖((P.Sr hν).op (Γ z x) : 𝓗)‖ ^ 2 ≤ (cpRG a Rint Rm z * ‖x‖) ^ 2 := by
      unfold cpRG; rw [mul_pow, Real.sq_sqrt h0]; exact h
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by unfold cpRG; positivity) two_ne_zero).mp h2
  set W := Ring.inverse (1 - schurOp (P.Sr hν) P.ME (Γ z) (Φ z))
  set ρΓ := cpRG a Rint Rm z
  set ρK := cpRK a ν P.μ ρf δP (cpTR a ρf eR Rint) τP (Real.sqrt Rm / hermC a 0) z
  have hρΓ0 : 0 ≤ ρΓ := by unfold ρΓ cpRG; positivity
  have hρK0 : 0 ≤ ρK := by
    have h1 := hρK (hermiteBasis ha 0)
    rw [(hermiteBasis ha).orthonormal.1 0, mul_one] at h1
    exact (norm_nonneg _).trans h1
  have hsGE : ∀ x, ‖((P.Sr hν).op (Γ z (P.ME.op (Φ z x))) : 𝓗)‖ ≤ (ρΓ + ρK) * ‖x‖ := by
    intro x
    have e : (P.Sr hν).op (Γ z (P.ME.op (Φ z x))) =
        (P.Sr hν).op (Γ z x) - (P.Sr hν).op (Γ z (x - P.ME.op (Φ z x))) := by
      rw [map_sub, map_sub]; abel
    rw [e]
    calc ‖(P.Sr hν).op (Γ z x) - (P.Sr hν).op (Γ z (x - P.ME.op (Φ z x)))‖
        ≤ ‖(P.Sr hν).op (Γ z x)‖ + ‖(P.Sr hν).op (Γ z (x - P.ME.op (Φ z x)))‖ := norm_sub_le _ _
      _ ≤ ρΓ * ‖x‖ + ρK * ‖x‖ := add_le_add (hρΓ x) (hρK x)
      _ = (ρΓ + ρK) * ‖x‖ := by ring
  have hνinv : ‖((ν : ℂ))⁻¹‖ ≤ 2 := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν,
      inv_le_comm₀ hν (by norm_num)]
    linarith
  have hsv₀ : ‖((P.Sr hν).op (Γ z (elimX0 ν P.ME (Φ z) g)) : 𝓗)‖ ≤ (3 * ρΓ + 2 * ρK) * ‖g‖ := by
    have e : (P.Sr hν).op (Γ z (elimX0 ν P.ME (Φ z) g)) =
        (P.Sr hν).op (Γ z g.2) + ((ν : ℂ))⁻¹ • (P.Sr hν).op (Γ z (P.ME.op (Φ z g.1))) := by
      show (P.Sr hν).op (Γ z (g.2 + ((ν : ℂ))⁻¹ • P.ME.op (Φ z g.1))) = _
      rw [map_add, map_smul, map_add, map_smul]
    rw [e]
    calc ‖(P.Sr hν).op (Γ z g.2) + ((ν : ℂ))⁻¹ • (P.Sr hν).op (Γ z (P.ME.op (Φ z g.1)))‖
        ≤ ‖(P.Sr hν).op (Γ z g.2)‖ + ‖((ν : ℂ))⁻¹‖ * ‖(P.Sr hν).op (Γ z (P.ME.op (Φ z g.1)))‖ := by
          refine (norm_add_le _ _).trans (le_of_eq ?_); rw [norm_smul]
      _ ≤ ρΓ * ‖g‖ + 2 * ((ρΓ + ρK) * ‖g‖) :=
          add_le_add ((hρΓ g.2).trans (mul_le_mul_of_nonneg_left (norm_snd_le g) hρΓ0))
            (mul_le_mul hνinv ((hsGE g.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le g)
              (by positivity))) (norm_nonneg _) (by norm_num))
      _ = (3 * ρΓ + 2 * ρK) * ‖g‖ := by ring
  show ‖W ((P.Sr hν).op (Γ z (elimX0 ν P.ME (Φ z) g)))‖ ≤ _
  calc ‖W ((P.Sr hν).op (Γ z (elimX0 ν P.ME (Φ z) g)))‖
      ≤ ‖W‖ * ‖((P.Sr hν).op (Γ z (elimX0 ν P.ME (Φ z) g)) : 𝓗)‖ := W.le_opNorm _
    _ ≤ Mw * ((3 * ρΓ + 2 * ρK) * ‖g‖) :=
        mul_le_mul hMw hsv₀ (norm_nonneg _) hM0
    _ = Mw * (3 * ρΓ + 2 * ρK) * ‖g‖ := by ring

end ElimHBound

end ThermoBlowup.CentralSp
