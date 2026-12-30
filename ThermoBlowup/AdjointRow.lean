/-
Copyright (c) 2026. All rights reserved.

Lemma `directv4:lem:adj`, the regularity step: a left eigenrow `ψ` of the realized coupled
operator (`ψ(𝓛U) = λψ(U)` on `D(𝓛)`) has Riesz densities `(w_u, w_v)` in the Hermite domain whose
continuous representatives are classical `C²` solutions of the adjoint system on `(0, ∞)` with
Neumann conditions at `0`:
`νŵ_u'' + (1 - 2ν)axŵ_u' + (1 - ν)a(1 - ax²)ŵ_u + Vŵ_u = λ̄ŵ_u - γŵ_v` and
`ŵ_v'' - axŵ_v' + ρŵ_v + βŵ_u = λ̄ŵ_v`.
The thermal component is regular because `𝒜₁` is self-adjoint; the fuel component is regular by a
weak (distributional) argument with compactly supported test columns and the fundamental lemma of
the calculus of variations.
-/
import ThermoBlowup.OuterClassical
import ThermoBlowup.FuelCommonProfile
import ThermoBlowup.FuelAdjoint
import ThermoBlowup.DomainFlux

open MeasureTheory Set Filter Topology ComplexConjugate
open scoped ContDiff

namespace ThermoBlowup

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

section Riesz

/-- **Riesz densities of a row on the pair space**: `ψ(g) = ⟨w_u, g_u⟩ + ⟨w_v, g_v⟩`. -/
lemma row_riesz (ψ : (𝓗 × 𝓗) →L[ℂ] ℂ) :
    ∃ wu wv : 𝓗, ∀ g : 𝓗 × 𝓗, ψ g = inner ℂ wu g.1 + inner ℂ wv g.2 := by
  refine ⟨(InnerProductSpace.toDual ℂ 𝓗).symm (ψ.comp (ContinuousLinearMap.inl ℂ 𝓗 𝓗)),
    (InnerProductSpace.toDual ℂ 𝓗).symm (ψ.comp (ContinuousLinearMap.inr ℂ 𝓗 𝓗)), fun g => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, ← map_add]
  congr 1
  ext <;> simp

/-- **The adjoint domain of `𝒜₁`**: if `⟨𝒜₁v, w⟩ = ⟨v, f⟩` on the Hermite domain, then `w` is in
the Hermite domain and `𝒜₁w = f`. -/
lemma ouGen_adjoint (ha : 0 < a) (w f : 𝓗)
    (h : ∀ v : ouDomain ha, inner ℂ (ouGen ha v) w = inner ℂ (v : 𝓗) f) :
    ∃ hw : w ∈ ouDomain ha, ouGen ha ⟨w, hw⟩ = f := by
  have hcoef : ∀ n : ℕ, -((2 * a * n : ℂ) * ((hermiteBasis ha).repr w : ℕ → ℂ) n) =
      ((hermiteBasis ha).repr f : ℕ → ℂ) n := by
    intro n
    have hn := h ⟨_, hermiteBasis_mem_ouDomain ha n⟩
    rw [ouGen_hermite, inner_smul_left, ← HilbertBasis.repr_apply_apply,
      ← HilbertBasis.repr_apply_apply] at hn
    have hconj : conj (-(2 * a * n : ℂ)) = -(2 * a * n : ℂ) := by
      simp only [map_neg, map_mul, map_ofNat, Complex.conj_ofReal, map_natCast]
    rw [hconj] at hn
    simp only [Submodule.coe_mk] at hn
    rw [← hn]; ring
  have hw : w ∈ ouDomain ha := by
    show Memℓp _ 2
    have := ((hermiteBasis ha).repr f).2.neg
    convert this using 1
    funext n
    show _ = -(((hermiteBasis ha).repr f : ℕ → ℂ) n)
    rw [← hcoef n]; ring
  refine ⟨hw, ?_⟩
  apply (hermiteBasis ha).repr.injective; apply lp.ext; funext n
  rw [repr_ouGen]
  exact hcoef n

end Riesz

section Equations

variable (ha : 0 < a) {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (Vm β γ ρ : Mult)

lemma ouGen_zero' : ouGen ha (0 : ouDomain ha) = 0 := by
  apply (hermiteBasis ha).repr.injective; apply lp.ext; funext n
  rw [repr_ouGen]; simp

/-- **The adjoint equations of a left eigenrow**, in Hilbert form. -/
theorem row_adjoint_eqs (ψ : (𝓗 × 𝓗) →L[ℂ] ℂ) (lam : ℂ)
    (hψ : ∀ U : (ouDomain ha).prod (ouDomain ha),
      ψ (coupledOp ha hν1 hν2 Vm β γ ρ U) = lam * ψ (U : 𝓗 × 𝓗))
    {wu wv : 𝓗} (hrep : ∀ g : 𝓗 × 𝓗, ψ g = inner ℂ wu g.1 + inner ℂ wv g.2) :
    (∀ u : ouDomain ha, inner ℂ (commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound u) wu =
      inner ℂ (u : 𝓗) (conj lam • wu - γ.op wv)) ∧
    (∀ v : ouDomain ha, inner ℂ (ouGen ha v) wv =
      inner ℂ (v : 𝓗) (conj lam • wv - ρ.op wv - β.op wu)) := by
  constructor
  · intro u
    have hU : ((u : 𝓗), (0 : 𝓗)) ∈ (ouDomain ha).prod (ouDomain ha) :=
      Submodule.mem_prod.mpr ⟨u.2, Submodule.zero_mem _⟩
    have h := hψ ⟨_, hU⟩
    have e : coupledOp ha hν1 hν2 Vm β γ ρ ⟨_, hU⟩ =
        (commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound u, γ.op (u : 𝓗)) := by
      unfold coupledOp blockOp
      rw [couplingOp_apply]
      have e0 : (⟨((⟨_, hU⟩ : (ouDomain ha).prod (ouDomain ha)) : 𝓗 × 𝓗).2,
          (Submodule.mem_prod.mp (⟨_, hU⟩ : (ouDomain ha).prod (ouDomain ha)).2).2⟩ :
          ouDomain ha) = 0 := rfl
      rw [e0, ouGen_zero']
      simp only [map_zero, add_zero, zero_add, Prod.mk_add_mk]
    rw [e, hrep, hrep] at h
    simp only [inner_zero_right, add_zero] at h
    -- `⟨w_u, Tu⟩ = λ⟨w_u, u⟩ - ⟨w_v, γu⟩`
    have h2 : inner ℂ wu (commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound u) =
        lam * inner ℂ wu (u : 𝓗) - inner ℂ wv (γ.op (u : 𝓗)) := by
      rw [← h]; ring
    rw [← inner_conj_symm, h2, inner_sub_right, inner_smul_right, map_sub, map_mul,
      inner_conj_symm]
    have hγ : conj (inner ℂ wv (γ.op (u : 𝓗))) = inner ℂ (u : 𝓗) (γ.op wv) := by
      rw [inner_conj_symm]
      exact (inner_mulOp γ.f γ.meas γ.K0 γ.bound (u : 𝓗) wv).symm
    rw [hγ]
  · intro v
    have hU : ((0 : 𝓗), (v : 𝓗)) ∈ (ouDomain ha).prod (ouDomain ha) :=
      Submodule.mem_prod.mpr ⟨Submodule.zero_mem _, v.2⟩
    have h := hψ ⟨_, hU⟩
    have e : coupledOp ha hν1 hν2 Vm β γ ρ ⟨_, hU⟩ =
        (β.op (v : 𝓗), ouGen ha v + ρ.op (v : 𝓗)) := by
      unfold coupledOp blockOp
      rw [couplingOp_apply]
      have e0 : (⟨((⟨_, hU⟩ : (ouDomain ha).prod (ouDomain ha)) : 𝓗 × 𝓗).1,
          (Submodule.mem_prod.mp (⟨_, hU⟩ : (ouDomain ha).prod (ouDomain ha)).2).1⟩ :
          ouDomain ha) = 0 := rfl
      rw [e0]
      have hT0 : commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound 0 = 0 := by
        have := commonOp_smul ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound 0 0
        simpa using this
      rw [hT0]
      simp only [map_zero, zero_add, Prod.mk_add_mk]
    rw [e, hrep, hrep] at h
    simp only [inner_zero_right, zero_add, inner_add_right] at h
    have h2 : inner ℂ wv (ouGen ha v) = lam * inner ℂ wv (v : 𝓗) - inner ℂ wu (β.op (v : 𝓗)) -
        inner ℂ wv (ρ.op (v : 𝓗)) := by
      rw [← h]; ring
    rw [← inner_conj_symm, h2, inner_sub_right, inner_sub_right, inner_smul_right, map_sub,
      map_sub, map_mul, inner_conj_symm]
    have hβ : conj (inner ℂ wu (β.op (v : 𝓗))) = inner ℂ (v : 𝓗) (β.op wu) := by
      rw [inner_conj_symm]
      exact (inner_mulOp β.f β.meas β.K0 β.bound (v : 𝓗) wu).symm
    have hρ : conj (inner ℂ wv (ρ.op (v : 𝓗))) = inner ℂ (v : 𝓗) (ρ.op wv) := by
      rw [inner_conj_symm]
      exact (inner_mulOp ρ.f ρ.meas ρ.K0 ρ.bound (v : 𝓗) wv).symm
    rw [hβ, hρ]
    ring

end Equations

section TestColumns

/-- The test column `u(x) = ∫_R^x φ` of a bump `φ`. -/
noncomputable def testU (φ : ℝ → ℝ) (R : ℝ) (x : ℝ) : ℝ := ∫ t in R..x, φ t

/-- A bump supported in `(0, ∞)` lives in a window `(δ, R)`, `δ > 0`. -/
lemma exists_support_window {φ : ℝ → ℝ} (hφs : HasCompactSupport φ) (hφU : tsupport φ ⊆ Ioi 0) :
    ∃ δ R : ℝ, 0 < δ ∧ δ < R ∧ ∀ x, x ∉ Ioo δ R → φ x = 0 := by
  by_cases hne : (tsupport φ).Nonempty
  · obtain ⟨x₀, hx₀, hmin⟩ := hφs.isCompact.exists_isLeast hne
    obtain ⟨M, hM⟩ := hφs.isCompact.bddAbove
    have hx0 : 0 < x₀ := hφU hx₀
    refine ⟨x₀ / 2, max M x₀ + 1, by positivity, by
      have := le_max_right M x₀; linarith, fun x hx => ?_⟩
    apply image_eq_zero_of_notMem_tsupport
    intro hxs
    have h1 : x₀ ≤ x := hmin hxs
    have h2 : x ≤ M := hM hxs
    apply hx
    constructor
    · linarith
    · have := le_max_left M x₀; linarith
  · refine ⟨1, 2, one_pos, by norm_num, fun x _ => ?_⟩
    apply image_eq_zero_of_notMem_tsupport
    intro hx; exact hne ⟨x, hx⟩

lemma testU_hasDerivAt {φ : ℝ → ℝ} (hφc : Continuous φ) (R x : ℝ) :
    HasDerivAt (testU φ R) (φ x) x :=
  (hφc.integral_hasStrictDerivAt R x).hasDerivAt

lemma testU_eq_zero {φ : ℝ → ℝ} {R : ℝ} (hR : ∀ x, R ≤ x → φ x = 0) {x : ℝ} (hx : R ≤ x) :
    testU φ R x = 0 := by
  unfold testU
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_]
  · simp
  · rw [uIcc_of_le hx] at ht
    exact hR t ht.1

/-- **The test column is a classical Neumann function.** -/
lemma testU_classical {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφs : HasCompactSupport φ) (hφ0 : φ 0 = 0)
    (R : ℝ) : ClassicalNeumann (testU φ R) φ (deriv φ) := by
  have hφc : Continuous φ := hφ.continuous
  have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hφ'c : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
  obtain ⟨C₁, hC₁⟩ := hφc.bounded_above_of_compact_support hφs
  obtain ⟨C₂, hC₂⟩ := hφ'c.bounded_above_of_compact_support hφs.deriv
  have hC₁0 : 0 ≤ C₁ := le_trans (norm_nonneg _) (hC₁ 0)
  have hC₂0 : 0 ≤ C₂ := le_trans (norm_nonneg _) (hC₂ 0)
  have hUc : Continuous (testU φ R) :=
    continuous_iff_continuousAt.mpr fun x => (testU_hasDerivAt hφc R x).continuousAt
  refine ⟨fun x _ => testU_hasDerivAt hφc R x, fun x _ => (hφd x).hasDerivAt, hUc.continuousOn,
    hφc.continuousOn, hφ'c.continuousOn, hφ0, ⟨(C₁ + C₂ + 1) * (1 + |R|), 1, fun x hx => ?_⟩⟩
  have hR0 : 0 ≤ |R| := abs_nonneg R
  have hx1 : (1 : ℝ) ≤ 1 + x := by linarith
  have hk : (1 : ℝ) ≤ (1 + |R|) * (1 + x) ^ 1 := by
    rw [pow_one]; nlinarith
  have hbig : C₁ + C₂ + 1 ≤ (C₁ + C₂ + 1) * (1 + |R|) * (1 + x) ^ 1 := by
    rw [mul_assoc]
    have := mul_le_mul_of_nonneg_left hk (by linarith : (0 : ℝ) ≤ C₁ + C₂ + 1)
    linarith
  refine ⟨?_, ?_, ?_⟩
  · have h1 : ‖testU φ R x‖ ≤ C₁ * |x - R| := by
      unfold testU
      exact intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => hC₁ t
    rw [Real.norm_eq_abs] at h1
    have h2 : |x - R| ≤ (1 + |R|) * (1 + x) := by
      have := abs_sub x R
      rw [abs_of_pos hx] at this
      nlinarith
    calc |testU φ R x| ≤ C₁ * |x - R| := h1
      _ ≤ C₁ * ((1 + |R|) * (1 + x)) := mul_le_mul_of_nonneg_left h2 hC₁0
      _ ≤ (C₁ + C₂ + 1) * (1 + |R|) * (1 + x) ^ 1 := by
          rw [pow_one]
          have : 0 ≤ (1 + |R|) * (1 + x) := by positivity
          nlinarith
  · have := hC₁ x
    rw [Real.norm_eq_abs] at this
    linarith
  · have := hC₂ x
    rw [Real.norm_eq_abs] at this
    linarith

end TestColumns

section WeakFlux

variable (ha : 0 < a) {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) {V : ℝ → ℝ} (hV : Measurable V)
  {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ x, |V x| ≤ K)

lemma adj_setIntegral_window {f : ℝ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hf : ∀ y, R < y → f y = 0) : ∫ y in Ioi 0, f y = ∫ y in (0 : ℝ)..R, f y := by
  rw [intervalIntegral.integral_of_le hR]
  refine setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
    fun y hy => hf y ?_
  obtain ⟨h1, h2⟩ := hy
  simp only [mem_Ioc, not_and, not_le] at h2
  exact h2 h1

set_option maxHeartbeats 4000000 in
/-- **The weak flux identity of the adjoint fuel row**: if `⟨Tu, w⟩ = ⟨u, f⟩` for every `u` in
the Hermite domain, with `f = F` a.e. for a continuous `F`, then
`m(νŵ' + (1 - ν)axŵ) = ∫_0^x m(F - Vŵ)` on `[0, ∞)`. -/
theorem adj_fuel_flux (hVc : Continuous V) (w : ouDomain ha) (f : 𝓗) {F : ℝ → ℂ}
    (hFc : ContinuousOn F (Ici 0)) (hfF : (f : ℝ → ℂ) =ᵐ[ouMeasure a] F)
    (h : ∀ u : ouDomain ha, inner ℂ (commonOp ha hν1 hν2 V hV hK0 hK u) (w : 𝓗) =
      inner ℂ (u : 𝓗) f) {x : ℝ} (hx : 0 ≤ x) :
    (ouW a x : ℂ) * ((ν : ℂ) * ouRepD ha w x + (((1 - ν) * a * x : ℝ) : ℂ) * ouRep ha (w : 𝓗) x) =
      ∫ t in (0 : ℝ)..x, (ouW a t : ℂ) * (F t - (V t : ℂ) * ouRep ha (w : 𝓗) t) := by
  obtain ⟨W, hWdef⟩ : ∃ W, W = ouRep ha (w : 𝓗) := ⟨_, rfl⟩
  obtain ⟨W', hW'def⟩ : ∃ W', W' = ouRepD ha w := ⟨_, rfl⟩
  rw [← hWdef, ← hW'def]
  have hwf := mem_formDomain_of_ouDomain ha w
  obtain ⟨hWc, hwW, -, -⟩ := ouRep_spec ha hwf
  rw [← hWdef] at hWc hwW
  obtain ⟨hW'c, -, hWd, -⟩ := ouRep_domain ha w
  rw [← hW'def] at hW'c
  rw [← hWdef, ← hW'def] at hWd
  have hmc : Continuous (fun t => (ouW a t : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_ouW a)
  -- `g = F - VW` and its continuous extension
  have hgc : ContinuousOn (fun t => F t - (V t : ℂ) * W t) (Ici 0) :=
    hFc.sub ((Complex.continuous_ofReal.comp hVc).continuousOn.mul hWc)
  obtain ⟨gt, hgt⟩ : ∃ gt : ℝ → ℂ, gt = fun t => F (max t 0) - (V (max t 0) : ℂ) * W (max t 0) :=
    ⟨_, rfl⟩
  have hgtc : Continuous gt := by
    rw [hgt]
    exact hgc.comp_continuous (continuous_id.max continuous_const) fun t => le_max_right t 0
  have hgt_eq : ∀ t, 0 ≤ t → gt t = F t - (V t : ℂ) * W t := fun t ht => by
    rw [hgt]; simp only [max_eq_left ht]
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℂ, G = fun y => ∫ t in (0 : ℝ)..y, (ouW a t : ℂ) * gt t := ⟨_, rfl⟩
  have hmgc : Continuous (fun t => (ouW a t : ℂ) * gt t) := hmc.mul hgtc
  have hGd : ∀ y, HasDerivAt G ((ouW a y : ℂ) * gt y) y := fun y => by
    rw [hG]; exact (hmgc.integral_hasStrictDerivAt 0 y).hasDerivAt
  have hG0 : G 0 = 0 := by rw [hG]; simp
  have hGc : Continuous G := continuous_iff_continuousAt.mpr fun y => (hGd y).continuousAt
  -- `H`
  obtain ⟨H, hH⟩ : ∃ H : ℝ → ℂ, H = fun y => (ouW a y : ℂ) *
      ((ν : ℂ) * W' y + (((1 - ν) * a * y : ℝ) : ℂ) * W y) - G y := ⟨_, rfl⟩
  have hHc : ContinuousOn H (Ici 0) := by
    rw [hH]
    refine (hmc.continuousOn.mul ((continuousOn_const.mul hW'c).add
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).continuousOn.mul
        hWc))).sub hGc.continuousOn
  -- the weak identity
  have hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi 0 →
      ∫ y, φ y • H y = 0 := by
    intro φ hφ hφs hφU
    obtain ⟨δ, R, hδ, hδR, hwin⟩ := exists_support_window hφs hφU
    have hR0 : 0 ≤ R := by linarith
    have hφc : Continuous φ := hφ.continuous
    have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
    have hφ'c : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
    have hφ0 : φ 0 = 0 := hwin 0 fun h => by linarith [h.1]
    have hφR : ∀ y, R ≤ y → φ y = 0 := fun y hy => hwin y fun h => by linarith [h.2]
    have hφ'R : ∀ y, R < y → deriv φ y = 0 := by
      intro y hy
      have hev : φ =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hy] with t ht using hφR t (le_of_lt ht)
      rw [hev.deriv_eq]; simp
    have hφneg : ∀ y, y ≤ 0 → φ y = 0 := fun y hy => hwin y fun h => by linarith [h.1]
    have hUR : ∀ y, R ≤ y → testU φ R y = 0 := fun y hy => testU_eq_zero hφR hy
    have hcn := testU_classical hφ hφs hφ0 R
    have hid := h ⟨hcn.toH ha, hcn.mem_ouDomain ha⟩
    rw [commonOp_classical_toLp ha hν1 hν2 V hV hK0 hK hcn] at hid
    simp only at hid
    rw [L2.inner_def, L2.inner_def] at hid
    -- the integrands
    have e1 : ∫ y, inner ℂ (((memLp_complex (hcn.memLpT ha hV hK ν)).toLp _ : 𝓗) y)
        ((w : 𝓗) y) ∂(ouMeasure a) = ∫ y, ((ν * deriv φ y - a * y * φ y +
          V y * testU φ R y : ℝ) : ℂ) * W y ∂(ouMeasure a) := by
      refine integral_congr_ae ?_
      filter_upwards [(memLp_complex (hcn.memLpT ha hV hK ν)).coeFn_toLp, hwW] with y h1 h2
      rw [h1, h2, RCLike.inner_apply, Complex.conj_ofReal]; ring
    have e2 : ∫ y, inner ℂ ((hcn.toH ha : 𝓗) y) (f y) ∂(ouMeasure a) =
        ∫ y, ((testU φ R y : ℝ) : ℂ) * F y ∂(ouMeasure a) := by
      refine integral_congr_ae ?_
      filter_upwards [(memLp_complex (hcn.memLp0 ha)).coeFn_toLp, hfF] with y h1 h2
      have h1' : ((hcn.toH ha : 𝓗) : ℝ → ℂ) y = ((testU φ R y : ℝ) : ℂ) := h1
      rw [h1', h2, RCLike.inner_apply, Complex.conj_ofReal]; ring
    rw [e1, e2, integral_ouMeasure, integral_ouMeasure] at hid
    simp only [Complex.real_smul] at hid
    rw [adj_setIntegral_window hR0 (fun y hy => by
        rw [hφ'R y hy, hφR y hy.le, hUR y hy.le]; simp),
      adj_setIntegral_window hR0 (fun y hy => by rw [hUR y hy.le]; simp)] at hid
    -- interval integrability on `[0, R]`
    have hsub : uIcc 0 R ⊆ Ici (0 : ℝ) := by rw [uIcc_of_le hR0]; exact Icc_subset_Ici_self
    have iW : ContinuousOn W (uIcc 0 R) := hWc.mono hsub
    have iW' : ContinuousOn W' (uIcc 0 R) := hW'c.mono hsub
    have iF : ContinuousOn F (uIcc 0 R) := hFc.mono hsub
    have hUc : Continuous (testU φ R) :=
      continuous_iff_continuousAt.mpr fun y => (testU_hasDerivAt hφc R y).continuousAt
    have hcR : Continuous (fun y : ℝ => ((y : ℝ) : ℂ)) := Complex.continuous_ofReal
    -- split the left side
    have hsplitL : ∫ y in (0 : ℝ)..R, (ouW a y : ℂ) * (((ν * deriv φ y - a * y * φ y +
        V y * testU φ R y : ℝ) : ℂ) * W y) =
        (∫ y in (0 : ℝ)..R, (ν : ℂ) * ((ouW a y : ℂ) * W y) * ((deriv φ y : ℝ) : ℂ)) -
          (∫ y in (0 : ℝ)..R, (ouW a y : ℂ) * ((a * y : ℝ) : ℂ) * W y * (φ y : ℂ)) +
          ∫ y in (0 : ℝ)..R, (ouW a y : ℂ) * (V y : ℂ) * (testU φ R y : ℂ) * W y := by
      rw [← intervalIntegral.integral_sub, ← intervalIntegral.integral_add]
      · refine intervalIntegral.integral_congr fun y _ => ?_
        push_cast; ring
      · refine ContinuousOn.intervalIntegrable ?_
        exact ((continuousOn_const.mul (hmc.continuousOn.mul iW)).mul
          (hcR.comp hφ'c).continuousOn).sub
          (((hmc.continuousOn.mul (hcR.comp (continuous_const.mul continuous_id)).continuousOn).mul
            iW).mul (hcR.comp hφc).continuousOn)
      · refine ContinuousOn.intervalIntegrable ?_
        exact ((hmc.continuousOn.mul (hcR.comp hVc).continuousOn).mul
          (hcR.comp hUc).continuousOn).mul iW
      · refine ContinuousOn.intervalIntegrable ?_
        exact (continuousOn_const.mul (hmc.continuousOn.mul iW)).mul (hcR.comp hφ'c).continuousOn
      · refine ContinuousOn.intervalIntegrable ?_
        exact ((hmc.continuousOn.mul (hcR.comp (continuous_const.mul continuous_id)).continuousOn).mul
          iW).mul (hcR.comp hφc).continuousOn
    -- the right side minus the potential term is `∫ u (m g)`
    have hsplitR : (∫ y in (0 : ℝ)..R, (ouW a y : ℂ) * (((testU φ R y : ℝ) : ℂ) * F y)) -
        ∫ y in (0 : ℝ)..R, (ouW a y : ℂ) * (V y : ℂ) * (testU φ R y : ℂ) * W y =
        ∫ y in (0 : ℝ)..R, ((testU φ R y : ℝ) : ℂ) * ((ouW a y : ℂ) * gt y) := by
      rw [← intervalIntegral.integral_sub]
      · refine intervalIntegral.integral_congr fun y hy => ?_
        have hy0 : 0 ≤ y := (hsub hy)
        rw [hgt_eq y hy0]; ring
      · refine ContinuousOn.intervalIntegrable ?_
        exact hmc.continuousOn.mul ((hcR.comp hUc).continuousOn.mul iF)
      · refine ContinuousOn.intervalIntegrable ?_
        exact ((hmc.continuousOn.mul (hcR.comp hVc).continuousOn).mul
          (hcR.comp hUc).continuousOn).mul iW
    -- integration by parts on the right
    have hibpR : ∫ y in (0 : ℝ)..R, ((testU φ R y : ℝ) : ℂ) * ((ouW a y : ℂ) * gt y) =
        -∫ y in (0 : ℝ)..R, (φ y : ℂ) * G y := by
      rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (u := fun y => ((testU φ R y : ℝ) : ℂ))
        (u' := fun y => (φ y : ℂ)) (v := G) (v' := fun y => (ouW a y : ℂ) * gt y)
        (fun y _ => (testU_hasDerivAt hφc R y).ofReal_comp) (fun y _ => hGd y)
        ((hcR.comp hφc).intervalIntegrable _ _) (hmgc.intervalIntegrable _ _)]
      rw [hUR R le_rfl, hG0]; simp
    -- integration by parts on the left
    have hibpL : ∫ y in (0 : ℝ)..R, (ν : ℂ) * ((ouW a y : ℂ) * W y) * ((deriv φ y : ℝ) : ℂ) =
        -∫ y in (0 : ℝ)..R, (ν : ℂ) * ((ouW a y : ℂ) * W' y -
          ((a * y : ℝ) : ℂ) * ((ouW a y : ℂ) * W y)) * (φ y : ℂ) := by
      have hu : ContinuousOn (fun y => (ν : ℂ) * ((ouW a y : ℂ) * W y)) (uIcc 0 R) :=
        continuousOn_const.mul (hmc.continuousOn.mul iW)
      have huu' : ∀ y ∈ Ioo (min 0 R) (max 0 R), HasDerivWithinAt
          (fun y => (ν : ℂ) * ((ouW a y : ℂ) * W y)) ((ν : ℂ) * ((ouW a y : ℂ) * W' y -
            ((a * y : ℝ) : ℂ) * ((ouW a y : ℂ) * W y))) (Ioi y) y := by
        intro y hy
        rw [min_eq_left hR0, max_eq_right hR0] at hy
        have hm := (hasDerivAt_ouW a y).ofReal_comp
        have hprod := (hm.mul (hWd y hy.1)).const_mul (ν : ℂ)
        refine HasDerivAt.hasDerivWithinAt (hprod.congr_deriv ?_)
        push_cast; ring
      have hvv' : ∀ y ∈ Ioo (min 0 R) (max 0 R), HasDerivWithinAt (fun y => (φ y : ℂ))
          ((deriv φ y : ℝ) : ℂ) (Ioi y) y := fun y _ => ((hφd y).hasDerivAt.ofReal_comp).hasDerivWithinAt
      have hu' : IntervalIntegrable (fun y => (ν : ℂ) * ((ouW a y : ℂ) * W' y -
          ((a * y : ℝ) : ℂ) * ((ouW a y : ℂ) * W y))) volume 0 R := by
        refine ContinuousOn.intervalIntegrable ?_
        exact continuousOn_const.mul ((hmc.continuousOn.mul iW').sub
          ((hcR.comp (continuous_const.mul continuous_id)).continuousOn.mul
            (hmc.continuousOn.mul iW)))
      rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right hu
        (hcR.comp hφc).continuousOn huu' hvv' hu' ((hcR.comp hφ'c).intervalIntegrable _ _)]
      simp only [Function.comp, hφ0, hφR R le_rfl, Complex.ofReal_zero, mul_zero, sub_zero,
        zero_sub]
    -- assemble: `∫_0^R φH = 0`
    have hint : ∫ y in (0 : ℝ)..R, (φ y : ℂ) * H y = 0 := by
      have hA : ∫ y in (0 : ℝ)..R, (φ y : ℂ) * H y =
          (∫ y in (0 : ℝ)..R, (ν : ℂ) * ((ouW a y : ℂ) * W' y -
            ((a * y : ℝ) : ℂ) * ((ouW a y : ℂ) * W y)) * (φ y : ℂ)) +
          (∫ y in (0 : ℝ)..R, (ouW a y : ℂ) * ((a * y : ℝ) : ℂ) * W y * (φ y : ℂ)) -
          ∫ y in (0 : ℝ)..R, (φ y : ℂ) * G y := by
        rw [← intervalIntegral.integral_add, ← intervalIntegral.integral_sub]
        · refine intervalIntegral.integral_congr fun y _ => ?_
          rw [hH]; push_cast; ring
        · refine ContinuousOn.intervalIntegrable ?_
          exact (continuousOn_const.mul ((hmc.continuousOn.mul iW').sub
            ((hcR.comp (continuous_const.mul continuous_id)).continuousOn.mul
              (hmc.continuousOn.mul iW)))).mul (hcR.comp hφc).continuousOn |>.add
            (((hmc.continuousOn.mul
              (hcR.comp (continuous_const.mul continuous_id)).continuousOn).mul iW).mul
                (hcR.comp hφc).continuousOn)
        · exact ((hcR.comp hφc).mul hGc).intervalIntegrable _ _
        · refine ContinuousOn.intervalIntegrable ?_
          exact (continuousOn_const.mul ((hmc.continuousOn.mul iW').sub
            ((hcR.comp (continuous_const.mul continuous_id)).continuousOn.mul
              (hmc.continuousOn.mul iW)))).mul (hcR.comp hφc).continuousOn
        · refine ContinuousOn.intervalIntegrable ?_
          exact ((hmc.continuousOn.mul
            (hcR.comp (continuous_const.mul continuous_id)).continuousOn).mul iW).mul
              (hcR.comp hφc).continuousOn
      rw [hA]
      have key := hid
      rw [hsplitL] at key
      have k2 : (∫ y in (0 : ℝ)..R, (ν : ℂ) * ((ouW a y : ℂ) * W y) * ((deriv φ y : ℝ) : ℂ)) -
          (∫ y in (0 : ℝ)..R, (ouW a y : ℂ) * ((a * y : ℝ) : ℂ) * W y * (φ y : ℂ)) =
          ∫ y in (0 : ℝ)..R, ((testU φ R y : ℝ) : ℂ) * ((ouW a y : ℂ) * gt y) := by
        rw [← hsplitR]; rw [← key]; ring
      rw [hibpL, hibpR] at k2
      linear_combination -k2
    -- back to the whole line
    have hwhole : ∫ y, φ y • H y = ∫ y in (0 : ℝ)..R, (φ y : ℂ) * H y := by
      rw [intervalIntegral.integral_of_le hR0, ← setIntegral_eq_integral_of_forall_compl_eq_zero
        (s := Ioc 0 R) fun y hy => ?_]
      · refine setIntegral_congr_fun measurableSet_Ioc fun y _ => ?_
        simp only [Complex.real_smul]
      · simp only [mem_Ioc, not_and_or, not_lt, not_le] at hy
        rcases hy with hy | hy
        · rw [hφneg y hy]; simp
        · rw [hφR y hy.le]; simp
    rw [hwhole, hint]
  -- the fundamental lemma
  have hae := isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((hHc.mono Ioi_subset_Ici_self).locallyIntegrableOn measurableSet_Ioi) hweak
  have hH0 : ∀ y, 0 ≤ y → H y = 0 := by
    have hae' : H =ᵐ[volume.restrict (Ioi 0)] fun _ => (0 : ℂ) := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
      filter_upwards [hae] with y hy hy0 using hy hy0
    exact eqOn_Ici_of_ae hHc continuousOn_const hae'
  have hx0 := hH0 x hx
  rw [hH] at hx0
  simp only at hx0
  rw [sub_eq_zero] at hx0
  rw [hx0, hG]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le hx] at ht
  rw [hgt_eq t ht.1]

end WeakFlux

section Classical

variable (ha : 0 < a) {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) {V : ℝ → ℝ} (hV : Measurable V)
  {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ x, |V x| ≤ K)

set_option maxHeartbeats 2000000 in
/-- **The adjoint fuel row is classical**: under the hypotheses of `adj_fuel_flux`, on `(0, ∞)`
`νŵ'' = F - Vŵ + (2ν - 1)axŵ' + (1 - ν)a(ax² - 1)ŵ`. -/
theorem adj_fuel_classical (hVc : Continuous V) (w : ouDomain ha) (f : 𝓗) {F : ℝ → ℂ}
    (hFc : ContinuousOn F (Ici 0)) (hfF : (f : ℝ → ℂ) =ᵐ[ouMeasure a] F)
    (h : ∀ u : ouDomain ha, inner ℂ (commonOp ha hν1 hν2 V hV hK0 hK u) (w : 𝓗) =
      inner ℂ (u : 𝓗) f) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (ouRepD ha w) ((ν : ℂ)⁻¹ * (F x - (V x : ℂ) * ouRep ha (w : 𝓗) x +
      (((2 * ν - 1) * a * x : ℝ) : ℂ) * ouRepD ha w x +
      (((1 - ν) * a * (a * x ^ 2 - 1) : ℝ) : ℂ) * ouRep ha (w : 𝓗) x)) x := by
  have hν0 : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hwf := mem_formDomain_of_ouDomain ha w
  obtain ⟨hWc, -, -, -⟩ := ouRep_spec ha hwf
  obtain ⟨-, -, hWd, -⟩ := ouRep_domain ha w
  have hgc : ContinuousOn (fun t => (ouW a t : ℂ) * (F t - (V t : ℂ) * ouRep ha (w : 𝓗) t))
      (Ici 0) :=
    ((Complex.continuous_ofReal.comp (continuous_ouW a)).continuousOn).mul
      (hFc.sub ((Complex.continuous_ofReal.comp hVc).continuousOn.mul hWc))
  have hΦ := intervalIntegral.integral_hasDerivAt_right
    ((hgc.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hx.le)
    ((hgc.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi x hx)
    (hgc.continuousAt (Ici_mem_nhds hx))
  have hWinv := (hasDerivAt_ouW_inv a x).ofReal_comp
  have hflux := fun y (hy : 0 ≤ y) => adj_fuel_flux ha hν1 hν2 hV hK0 hK hVc w f hFc hfF h hy
  -- `ŵ' = ν⁻¹(m⁻¹Φ - (1 - ν)ayŵ)` near `x`
  have heq : ouRepD ha w =ᶠ[𝓝 x] fun y => (ν : ℂ)⁻¹ * ((((ouW a y)⁻¹ : ℝ) : ℂ) *
      (∫ t in (0 : ℝ)..y, (ouW a t : ℂ) * (F t - (V t : ℂ) * ouRep ha (w : 𝓗) t)) -
        (((1 - ν) * a * y : ℝ) : ℂ) * ouRep ha (w : 𝓗) y) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    rw [← hflux y (le_of_lt hy)]
    have hm : (ouW a y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ouW_pos a y).ne'
    push_cast
    field_simp
    ring
  have hlin : HasDerivAt (fun y => (((1 - ν) * a * y : ℝ) : ℂ) * ouRep ha (w : 𝓗) y)
      ((((1 - ν) * a : ℝ) : ℂ) * ouRep ha (w : 𝓗) x +
        (((1 - ν) * a * x : ℝ) : ℂ) * ouRepD ha w x) x := by
    have h1 : HasDerivAt (fun y : ℝ => (((1 - ν) * a * y : ℝ) : ℂ)) (((1 - ν) * a : ℝ) : ℂ) x := by
      have := ((hasDerivAt_id x).const_mul ((1 - ν) * a)).ofReal_comp
      simpa using this
    exact h1.mul (hWd x hx)
  have hall := ((hWinv.mul hΦ).sub hlin).const_mul ((ν : ℂ)⁻¹)
  refine (hall.congr_of_eventuallyEq heq).congr_deriv ?_
  have hfx := hflux x hx.le
  have hm : (ouW a x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ouW_pos a x).ne'
  rw [← hfx]
  push_cast
  field_simp
  ring

end Classical

section Row

set_option maxHeartbeats 2000000 in
/-- **Lemma `directv4:lem:adj`, the regularity step**: every left eigenrow of the realized coupled
operator has Riesz densities `(w_u, w_v)` in the Hermite domain whose continuous representatives
are classical solutions of the adjoint system with Neumann conditions:
`νŵ_u'' = λ̄ŵ_u - γŵ_v - Vŵ_u + (2ν - 1)axŵ_u' + (1 - ν)a(ax² - 1)ŵ_u` and
`ŵ_v'' = axŵ_v' + λ̄ŵ_v - ρŵ_v - βŵ_u` on `(0, ∞)`, `ŵ_u'(0) = ŵ_v'(0) = 0`. -/
theorem adjoint_row_classical (ha : 0 < a) {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (Vm β γ ρ : Mult) (hVc : Continuous Vm.f) (hβc : Continuous β.f) (hγc : Continuous γ.f)
    (hρc : Continuous ρ.f) (ψ : (𝓗 × 𝓗) →L[ℂ] ℂ) (lam : ℂ)
    (hψ : ∀ U : (ouDomain ha).prod (ouDomain ha),
      ψ (coupledOp ha hν1 hν2 Vm β γ ρ U) = lam * ψ (U : 𝓗 × 𝓗)) :
    ∃ wu wv : ouDomain ha,
      (∀ g : 𝓗 × 𝓗, ψ g = inner ℂ (wu : 𝓗) g.1 + inner ℂ (wv : 𝓗) g.2) ∧
      ouRepD ha wu 0 = 0 ∧ ouRepD ha wv 0 = 0 ∧
      ContinuousOn (ouRep ha (wu : 𝓗)) (Ici 0) ∧ ContinuousOn (ouRep ha (wv : 𝓗)) (Ici 0) ∧
      ContinuousOn (ouRepD ha wu) (Ici 0) ∧ ContinuousOn (ouRepD ha wv) (Ici 0) ∧
      ∀ x, 0 < x →
        HasDerivAt (ouRep ha (wu : 𝓗)) (ouRepD ha wu x) x ∧
        HasDerivAt (ouRep ha (wv : 𝓗)) (ouRepD ha wv x) x ∧
        HasDerivAt (ouRepD ha wu) ((ν : ℂ)⁻¹ * (conj lam * ouRep ha (wu : 𝓗) x -
          (γ.f x : ℂ) * ouRep ha (wv : 𝓗) x - (Vm.f x : ℂ) * ouRep ha (wu : 𝓗) x +
          (((2 * ν - 1) * a * x : ℝ) : ℂ) * ouRepD ha wu x +
          (((1 - ν) * a * (a * x ^ 2 - 1) : ℝ) : ℂ) * ouRep ha (wu : 𝓗) x)) x ∧
        HasDerivAt (ouRepD ha wv) (((a * x : ℝ) : ℂ) * ouRepD ha wv x +
          (conj lam * ouRep ha (wv : 𝓗) x - (ρ.f x : ℂ) * ouRep ha (wv : 𝓗) x -
            (β.f x : ℂ) * ouRep ha (wu : 𝓗) x)) x := by
  obtain ⟨wu, wv, hrep⟩ := row_riesz ψ
  obtain ⟨hC1, hC2⟩ := row_adjoint_eqs ha hν1 hν2 Vm β γ ρ ψ lam hψ hrep
  have hu : wu ∈ ouDomain ha := adjoint_mem_ouDomain _ _ hC1
  obtain ⟨hv, hgen⟩ := ouGen_adjoint ha wv _ hC2
  refine ⟨⟨wu, hu⟩, ⟨wv, hv⟩, hrep, ?_⟩
  have huf := mem_formDomain_of_ouDomain ha ⟨wu, hu⟩
  have hvf := mem_formDomain_of_ouDomain ha ⟨wv, hv⟩
  obtain ⟨hWuc, hWua, -, -⟩ := ouRep_spec ha huf
  obtain ⟨hWvc, hWva, -, -⟩ := ouRep_spec ha hvf
  obtain ⟨hDuc, hDu0, hWud, -⟩ := ouRep_domain ha ⟨wu, hu⟩
  obtain ⟨hDvc, hDv0, hWvd, -⟩ := ouRep_domain ha ⟨wv, hv⟩
  have hcR : Continuous (fun y : ℝ => ((y : ℝ) : ℂ)) := Complex.continuous_ofReal
  refine ⟨hDu0, hDv0, hWuc, hWvc, hDuc, hDvc, fun x hx => ⟨hWud x hx, hWvd x hx, ?_, ?_⟩⟩
  · -- the fuel row
    have hFc : ContinuousOn (fun t => conj lam * ouRep ha wu t - (γ.f t : ℂ) * ouRep ha wv t)
        (Ici 0) :=
      (continuousOn_const.mul hWuc).sub ((hcR.comp hγc).continuousOn.mul hWvc)
    have hfF : ((conj lam • wu - γ.op wv : 𝓗) : ℝ → ℂ) =ᵐ[ouMeasure a]
        fun t => conj lam * ouRep ha wu t - (γ.f t : ℂ) * ouRep ha wv t := by
      filter_upwards [Lp.coeFn_sub (conj lam • wu) (γ.op wv), Lp.coeFn_smul (conj lam) wu,
        γ.op_ae wv, hWua, hWva] with t h1 h2 h3 h4 h5
      rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, smul_eq_mul]
      rw [h4, h5]
    have hcl := adj_fuel_classical ha hν1 hν2 Vm.meas Vm.K0 Vm.bound hVc ⟨wu, hu⟩ _ hFc hfF hC1 hx
    exact hcl
  · -- the thermal row
    have hgc : ContinuousOn (fun t => conj lam * ouRep ha wv t - (ρ.f t : ℂ) * ouRep ha wv t -
        (β.f t : ℂ) * ouRep ha wu t) (Ici 0) :=
      ((continuousOn_const.mul hWvc).sub ((hcR.comp hρc).continuousOn.mul hWvc)).sub
        ((hcR.comp hβc).continuousOn.mul hWuc)
    have hae : (ouGen ha ⟨wv, hv⟩ : ℝ → ℂ) =ᵐ[ouMeasure a]
        fun t => conj lam * ouRep ha wv t - (ρ.f t : ℂ) * ouRep ha wv t -
          (β.f t : ℂ) * ouRep ha wu t := by
      rw [hgen]
      filter_upwards [Lp.coeFn_sub (conj lam • wv - ρ.op wv) (β.op wu),
        Lp.coeFn_sub (conj lam • wv) (ρ.op wv), Lp.coeFn_smul (conj lam) wv, ρ.op_ae wv,
        β.op_ae wu, hWua, hWva] with t h1 h2 h3 h4 h5 h6 h7
      rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, Pi.smul_apply, h4, h5, smul_eq_mul]
      rw [h6, h7]
    exact ouGen_classical ha ⟨wv, hv⟩ hgc hae hx

end Row

end ThermoBlowup
