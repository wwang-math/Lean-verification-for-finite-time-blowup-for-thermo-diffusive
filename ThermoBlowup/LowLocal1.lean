/-
Copyright (c) 2026. All rights reserved.

# Local classical solutions and the cold Robin estimate for cut sources

For a source that vanishes only near the cold end (`g = 0` on `[0, X₁)`, with no continuity
assumed beyond `X₁`), the fuel resolvent solution is classical on `(0, X₁)`
(`ouGen_classical_loc`, `commonOp_classical_ae_loc`, `fuel_sol_classical_loc`: the flux identity
`m(x)û'(x) = ∫_0^x m(Tu)` is differentiated only where the representative is continuous), and the
approximate cold Robin condition of `fuel_cold_robin_gen` holds at every `x_c < X₁`
(`fuel_cold_robin_loc`). These are used for the cut half of `L²` sources in the local rows of
Lemma `burnlowv4:scalar`.
-/
import ThermoBlowup.LowCut
import ThermoBlowup.RedColdGen

open Real Set Filter Topology MeasureTheory
open scoped ComplexConjugate

namespace ThermoBlowup

section LocalClassical

variable {a ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- **The thermal operator acts classically on an interval**: if `A₁u = g` a.e. with `g`
continuous on `[0, X)`, then `ŷ'' = axŷ' + g` on `(0, X)`. -/
theorem ouGen_classical_loc (ha : 0 < a) (u : ouDomain ha) {g : ℝ → ℂ} {X : ℝ}
    (hg : ContinuousOn g (Ico 0 X))
    (hae : (ouGen ha u : ℝ → ℂ) =ᵐ[ouMeasure a] g) {x : ℝ} (hx : 0 < x) (hxX : x < X) :
    HasDerivAt (ouRepD ha u) (((a * x : ℝ) : ℂ) * ouRepD ha u x + g x) x := by
  have hgc : ContinuousOn (fun t => (ouW a t : ℂ) * g t) (Ico 0 X) :=
    ((Complex.continuous_ofReal.comp (continuous_ouW a)).continuousOn).mul hg
  have hIcc : Icc 0 x ⊆ Ico 0 X := fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 hxX⟩
  have hΦ := intervalIntegral.integral_hasDerivAt_right
    ((hgc.mono hIcc).intervalIntegrable_of_Icc hx.le)
    ((hgc.mono Ioo_subset_Ico_self).stronglyMeasurableAtFilter isOpen_Ioo x ⟨hx, hxX⟩)
    (hgc.continuousAt (Ico_mem_nhds hx hxX))
  have hW := (hasDerivAt_ouW_inv a x).ofReal_comp
  have hprod := hW.fun_mul hΦ
  have heq : ouRepD ha u =ᶠ[𝓝 x] fun t => (((ouW a t)⁻¹ : ℝ) : ℂ) *
      ∫ s in (0 : ℝ)..t, (ouW a s : ℂ) * g s := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    rw [← ouGen_flux_of_ae ha u hae (le_of_lt ht), Complex.ofReal_inv, ← mul_assoc,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (ouW_pos a t).ne'), one_mul]
  refine (hprod.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [← ouGen_flux_of_ae ha u hae hx.le]
  have hw : (ouW a x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ouW_pos a x).ne'
  push_cast
  field_simp

/-- **The fuel operator acts classically on an interval** (`commonOp_classical_ae` on `[0, X)`). -/
theorem commonOp_classical_ae_loc (ha : 0 < a) {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) {V : ℝ → ℝ}
    (hV : Measurable V) {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ x, |V x| ≤ K) (hVc : Continuous V)
    (u : ouDomain ha) {f : ℝ → ℂ} {X : ℝ} (hf : ContinuousOn f (Ico 0 X))
    (hae : (commonOp ha hν1 hν2 V hV hK0 hK u : ℝ → ℂ) =ᵐ[ouMeasure a] f) {x : ℝ} (hx : 0 < x) (hxX : x < X) :
    HasDerivAt (ouRepD ha u) ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * ouRepD ha u x + f x -
      (V x : ℂ) * ouRep ha (u : Lp ℂ 2 (ouMeasure a)) x)) x := by
  have hν : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hform := mem_formDomain_of_ouDomain ha u
  have hgen : ouGen ha u = (ν : ℂ)⁻¹ • (commonOp ha hν1 hν2 V hV hK0 hK u +
      (((1 - ν) * a : ℝ) : ℂ) • dilOp ha u - mulOp V hV hK0 hK (u : Lp ℂ 2 (ouMeasure a))) := by
    rw [commonOp_eq_dil]
    rw [show (ν : ℂ) • ouGen ha u - (((1 - ν) * a : ℝ) : ℂ) • dilOp ha u +
        mulOp V hV hK0 hK (u : Lp ℂ 2 (ouMeasure a)) + (((1 - ν) * a : ℝ) : ℂ) • dilOp ha u -
        mulOp V hV hK0 hK (u : Lp ℂ 2 (ouMeasure a)) = (ν : ℂ) • ouGen ha u by abel,
      smul_smul, inv_mul_cancel₀ hν, one_smul]
  set g : ℝ → ℂ := fun t => (ν : ℂ)⁻¹ * (f t + (((1 - ν) * a : ℝ) : ℂ) * ((t : ℂ) * ouRepD ha u t) -
    (V t : ℂ) * ouRep ha (u : Lp ℂ 2 (ouMeasure a)) t) with hg
  have hae' : (ouGen ha u : ℝ → ℂ) =ᵐ[ouMeasure a] g := by
    rw [hgen]
    filter_upwards [Lp.coeFn_smul ((ν : ℂ)⁻¹) (commonOp ha hν1 hν2 V hV hK0 hK u +
        (((1 - ν) * a : ℝ) : ℂ) • dilOp ha u - mulOp V hV hK0 hK (u : Lp ℂ 2 (ouMeasure a))),
      Lp.coeFn_sub (commonOp ha hν1 hν2 V hV hK0 hK u + (((1 - ν) * a : ℝ) : ℂ) • dilOp ha u)
        (mulOp V hV hK0 hK (u : Lp ℂ 2 (ouMeasure a))),
      Lp.coeFn_add (commonOp ha hν1 hν2 V hV hK0 hK u) ((((1 - ν) * a : ℝ) : ℂ) • dilOp ha u),
      Lp.coeFn_smul ((((1 - ν) * a : ℝ) : ℂ)) (dilOp ha u), hae, dilOp_ae ha u,
      mulOp_ae V hV hK0 hK (u : Lp ℂ 2 (ouMeasure a)), (ouRep_spec ha hform).2.1]
      with t h1 h2 h3 h4 h5 h6 h7 h8
    rw [h1, Pi.smul_apply, h2, Pi.sub_apply, h3, Pi.add_apply, h4, Pi.smul_apply, h5, h6, h7, h8,
      smul_eq_mul, smul_eq_mul]
  have hgc : ContinuousOn g (Ico 0 X) := by
    have c1 := (ouRep_spec ha hform).1.mono (fun (t : ℝ) (ht : t ∈ Ico 0 X) => mem_Ici.mpr ht.1)
    have c2 := (ouRep_domain ha u).1.mono (fun (t : ℝ) (ht : t ∈ Ico 0 X) => mem_Ici.mpr ht.1)
    refine continuousOn_const.mul ((hf.add (continuousOn_const.mul
      ((Complex.continuous_ofReal.continuousOn).mul c2))).sub
      ((Complex.continuous_ofReal.comp hVc).continuousOn.mul c1))
  refine (ouGen_classical_loc ha u hgc hae' hx hxX).congr_deriv ?_
  simp only [hg]
  push_cast
  field_simp
  ring

/-- **The fuel resolvent solution is classical on an interval** (`fuel_sol_classical` for a
source continuous on `[0, X)`). -/
theorem fuel_sol_classical_loc (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) {Vm : Mult} {μ : ℝ}
    {E : ℝ → ℝ} (hVm : ∀ x, Vm.f x = μ - E x) (hVc : Continuous Vm.f) (u : ouDomain ha)
    {z : ℂ} {G : 𝓗} {g : ℝ → ℂ} (hu : z • (u : 𝓗) - commonLin ha hν1 hν2 Vm u = G)
    {X : ℝ} (hg : ContinuousOn g (Ico 0 X)) (hGg : (G : ℝ → ℂ) =ᵐ[ouMeasure a] g) {x : ℝ} (hx : 0 < x)
    (hxX : x < X) :
    HasDerivAt (ouRepD ha u) ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * ouRepD ha u x +
      (z - μ + E x) * ouRep ha (u : 𝓗) x - g x)) x := by
  have hform := mem_formDomain_of_ouDomain ha u
  have hrep := ouRep_spec ha hform
  have hTu : commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound u = z • (u : 𝓗) - G := by
    rw [← hu]; simp [commonLin]
  set f : ℝ → ℂ := fun t => z * ouRep ha (u : 𝓗) t - g t with hf
  have hfc : ContinuousOn f (Ico 0 X) :=
    (continuousOn_const.mul (hrep.1.mono (fun (t : ℝ) (ht : t ∈ Ico 0 X) => mem_Ici.mpr ht.1))).sub hg
  have hae : (commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound u : ℝ → ℂ) =ᵐ[ouMeasure a] f := by
    rw [hTu]
    filter_upwards [Lp.coeFn_sub (z • (u : 𝓗)) G, Lp.coeFn_smul z (u : 𝓗), hrep.2.1, hGg]
      with t h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, h4, smul_eq_mul]
  have := commonOp_classical_ae_loc ha hν1 hν2 Vm.meas Vm.K0 Vm.bound hVc u hfc hae hx hxX
  refine this.congr_deriv ?_
  simp only [hf, hVm]
  push_cast
  ring

/-- **The approximate cold Robin condition for a cut source** (`fuel_cold_robin_gen` for a source
vanishing on `[0, X₁)`, `x_c < X₁`, with no continuity assumption beyond `X₁`). -/
theorem fuel_cold_robin_loc (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) {Vm : Mult} {μ : ℝ}
    {E : ℝ → ℝ} (hVm : ∀ x, Vm.f x = μ - E x) (hVc : Continuous Vm.f) (hEc : Continuous E)
    (u : ouDomain ha) {z : ℂ} {G : 𝓗} {g : ℝ → ℂ}
    (hu : z • (u : 𝓗) - commonLin ha hν1 hν2 Vm u = G)
    (hGg : (G : ℝ → ℂ) =ᵐ[ouMeasure a] g)
    {xc X₁ ε L : ℝ} (hxc : 0 ≤ xc) (hxc1 : xc ≤ 1) (hxX : xc < X₁) (hg0 : ∀ x ∈ Ico 0 X₁, g x = 0)
    (hE0 : ∀ x ∈ Icc 0 xc, 0 ≤ E x) (hEε : ∀ x ∈ Icc 0 xc, E x ≤ ε) (hL : ‖z - μ‖ ≤ L)
    (hH : freeH ν a (z - μ - a) xc ≠ 0)
    (hA : ν⁻¹ * ε * xc * Real.exp (2 * (1 + 2 * (a + L + ε))) *
      (1 + ‖freeH1 ν a (z - μ - a) xc / freeH ν a (z - μ - a) xc‖) *
      Real.exp (a * xc ^ 2 / (2 * ν)) ≤ 1 / 2) :
    ‖ouRepD ha u xc - freeH1 ν a (z - μ - a) xc / freeH ν a (z - μ - a) xc *
        ouRep ha (u : 𝓗) xc‖ ≤
      2 * (ν⁻¹ * ε * xc * Real.exp (2 * (1 + 2 * (a + L + ε))) *
        (1 + ‖freeH1 ν a (z - μ - a) xc / freeH ν a (z - μ - a) xc‖) *
        Real.exp (a * xc ^ 2 / (2 * ν))) *
        (1 + ‖freeH1 ν a (z - μ - a) xc / freeH ν a (z - μ - a) xc‖) *
        ‖ouRep ha (u : 𝓗) xc‖ := by
  have hν : 0 < ν := by linarith
  have hdom := ouRep_domain ha u
  have hform := mem_formDomain_of_ouDomain ha u
  have hrep := ouRep_spec ha hform
  refine cold_robin_gen (y := ouRep ha (u : 𝓗)) (y₁ := ouRepD ha u) (E := E) (lam := z - μ)
    hν1 hν2 ha.le hxc hxc1 hL (fun x hx => hdom.2.2.1 x hx.1) ?_
    (hrep.1.mono Icc_subset_Ici_self) (hdom.1.mono Icc_subset_Ici_self) hEc.continuousOn hE0 hEε
    hdom.2.1 (fun x _ => freeH_hasDerivAt hν a _ x) (fun x _ => freeH_cold_form hν (z - μ) x)
    (continuous_freeH hν a _).continuousOn (continuous_freeH1 hν a _).continuousOn
    (freeH1_zero _ _ _) hH hA
  intro x hx
  have hgc : ContinuousOn g (Ico 0 X₁) :=
    (continuousOn_const (c := (0 : ℂ))).congr fun t ht => hg0 t ht
  have h := fuel_sol_classical_loc ha hν1 hν2 hVm hVc u hu hgc hGg hx.1 (lt_of_le_of_lt hx.2 hxX)
  rw [hg0 x ⟨hx.1.le, lt_of_le_of_lt hx.2 hxX⟩, sub_zero] at h
  refine h.congr_deriv ?_
  ring

end LocalClassical

end ThermoBlowup
