/-
Copyright (c) 2026. All rights reserved.

# Theorem `largeinterv4:lower`: exact-outer reduction far above the drift scale

Completes **Theorem `largeinterv4:lower`** (paper lines 7941–7960) for every fixed `A₀ ≥ 2`,
every `ν ∈ [1/2, 1)`, and every strip width `c_strip ∈ (0, 1/4]` (in particular every
`0 < c_strip ≤ 1/32` as in the paper):

* `isResolventOn_eq_at`, `schurOp_congr_profile`: black-box identification helpers showing that
  two `CoupledProfile` / resolvent packages for the same matching zero produce the same Schur
  operator `S_z` and the same `nonEig` sets;
* `largeinterv4_lower_family`: for any `ColdFamily K K'`, every `ν ∈ [1/2, 1)`, every fixed
  `A₀ ≥ 2`, and every `c_strip ∈ (0, 1/4]`, there exist `β₀, C_err, CN, C_inv` (with `CN * a¹⁸` a
  fixed polynomial `N(a)`) such that for all `β ≥ β₀`, uniformly on
  `Re z ≥ -c_strip * a`, `A₀ a² ≤ |z| ≤ P_s² / a¹²`:
  1. `z ∈ nonEig` for the thermal, fuel, and coupled operators (coupled resolvent `R z` exists);
  2. (`largeinterv4:lower-error`) `‖Š_z - S₀ - c_out(z)(v ⊗ u)‖ ≤ C_err / a⁴ + CN a¹⁸ / P_s`;
  3. (`largeinterv4:lower-inverse`) `IsUnit (1 - Š_z)`, `IsUnit (1 - S_z)`,
     `‖(I - Š_z)⁻¹‖ ≤ C_inv`, and `‖(I - S_z)⁻¹‖ ≤ C_inv`.
-/
import ThermoBlowup.SpecChain3

open MeasureTheory Set Filter Topology Complex
open scoped Real ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup.SpecChain

open ThermoBlowup.TransRedW ThermoBlowup.TransRed

/-! ### Black-box identification of resolvents and Schur operators for the same profile -/

section ProfileIdent

/-- Two resolvent families for the same linear operator on the same `nonEig` set agree at every
point of `nonEig`. -/
lemma isResolventOn_eq_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {R₁ R₂ : ℂ → E →L[ℂ] E}
    (H₁ : IsResolventOn T (nonEig T) R₁) (H₂ : IsResolventOn T (nonEig T) R₂)
    {z : ℂ} (hz : z ∈ nonEig T) : R₁ z = R₂ z := by
  apply ContinuousLinearMap.ext
  intro g
  let u₁ : D := ⟨R₁ z g, H₁.mem z hz g⟩
  let u₂ : D := ⟨R₂ z g, H₂.mem z hz g⟩
  have h1 : z • (u₁ : E) - T u₁ = g := H₁.right z hz g
  have h2 : z • (u₂ : E) - T u₂ = g := H₂.right z hz g
  have hsub : z • ((u₁ - u₂ : D) : E) - T (u₁ - u₂) = 0 := by
    rw [Submodule.coe_sub, map_sub, smul_sub, sub_sub_sub_comm]
    change (z • (u₁ : E) - T u₁) - (z • (u₂ : E) - T u₂) = 0
    rw [h1, h2, sub_self]
  have h0 := H₁.left z hz (u₁ - u₂)
  rw [hsub, map_zero] at h0
  exact sub_eq_zero.mp (by simpa [u₁, u₂] using h0.symm)

/-- Equality of `Mult.op` on `Lp ℂ 2 (ouMeasure a)` when the underlying functions agree pointwise. -/
lemma mult_op_eq_of_fun {a : ℝ} {M₁ M₂ : Mult} (h : ∀ x, M₁.f x = M₂.f x) :
    (M₁.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) = M₂.op := by
  apply ContinuousLinearMap.ext
  intro g
  show mulOp M₁.f M₁.meas M₁.K0 M₁.bound g = mulOp M₂.f M₂.meas M₂.K0 M₂.bound g
  exact Lp.ext ((mulOp_ae _ _ _ _ _).trans (by
    have hfun : M₁.f = M₂.f := funext h
    simpa [hfun] using (mulOp_ae _ _ _ _ _).symm))

/-- Congruence of `commonLin` when two `CoupledProfile`s have the same `E` and `μ`. -/
lemma commonLin_eq_of_profile {a ν : ℝ} (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    {P₁ P₂ : CoupledProfile} (hE : P₁.E = P₂.E) (hμ : P₁.μ = P₂.μ) :
    commonLin ha hν1 hν2 P₁.Vm = commonLin ha hν1 hν2 P₂.Vm := by
  ext1 u
  change commonOp ha hν1 hν2 P₁.Vm.f P₁.Vm.meas P₁.Vm.K0 P₁.Vm.bound u =
    commonOp ha hν1 hν2 P₂.Vm.f P₂.Vm.meas P₂.Vm.K0 P₂.Vm.bound u
  have hV : P₁.Vm.f = P₂.Vm.f := funext fun x => by
    show P₁.μ - P₁.E x = P₂.μ - P₂.E x; rw [hE, hμ]
  unfold commonOp; congr 1
  exact Lp.ext ((mulOp_ae _ _ _ _ _).trans (by simpa [hV] using (mulOp_ae _ _ _ _ _).symm))

/-- Equality of `schurOp` when two `CoupledProfile` packages agree on `E, μ, F` and resolvents. -/
lemma schurOp_eq_of_profile {a ν : ℝ} (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    {P₁ P₂ : CoupledProfile} (hE : P₁.E = P₂.E) (hμ : P₁.μ = P₂.μ)
    (hF : ∀ x, P₁.F x = P₂.F x)
    {Γ₁ Γ₂ Φ₁ Φ₂ : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)}
    (HΓ₁ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ₁)
    (HΓ₂ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ₂)
    (HΦ₁ : IsResolventOn (commonLin ha hν1 hν2 P₁.Vm) (nonEig (commonLin ha hν1 hν2 P₁.Vm)) Φ₁)
    (HΦ₂ : IsResolventOn (commonLin ha hν1 hν2 P₂.Vm) (nonEig (commonLin ha hν1 hν2 P₂.Vm)) Φ₂)
    {z : ℂ} (hzΓ : z ∈ nonEig (ouGenLin ha)) (hzΦ₁ : z ∈ nonEig (commonLin ha hν1 hν2 P₁.Vm)) :
    z ∈ nonEig (commonLin ha hν1 hν2 P₂.Vm) ∧
    schurOp (P₁.Sr (lt_of_lt_of_le (by norm_num) hν1)) P₁.ME (Γ₁ z) (Φ₁ z) =
      schurOp (P₂.Sr (lt_of_lt_of_le (by norm_num) hν1)) P₂.ME (Γ₂ z) (Φ₂ z) := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have hCL : commonLin ha hν1 hν2 P₁.Vm = commonLin ha hν1 hν2 P₂.Vm :=
    commonLin_eq_of_profile ha hν1 hν2 hE hμ
  have hzΦ₂ : z ∈ nonEig (commonLin ha hν1 hν2 P₂.Vm) := by rwa [← hCL]
  have hΓeq : Γ₁ z = Γ₂ z := isResolventOn_eq_at HΓ₁ HΓ₂ hzΓ
  have hΦeq : Φ₁ z = Φ₂ z := by
    have HΦ₂' : IsResolventOn (commonLin ha hν1 hν2 P₁.Vm)
        (nonEig (commonLin ha hν1 hν2 P₁.Vm)) Φ₂ := by rw [hCL]; exact HΦ₂
    exact isResolventOn_eq_at HΦ₁ HΦ₂' hzΦ₁
  have hME : (P₁.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) = P₂.ME.op :=
    mult_op_eq_of_fun fun x => by show P₁.E x = P₂.E x; rw [hE]
  have hSr : ((P₁.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) =
      (P₂.Sr hν0).op :=
    mult_op_eq_of_fun fun x => by
      show Real.sqrt (ν⁻¹ * P₁.F x) = Real.sqrt (ν⁻¹ * P₂.F x); rw [hF x]
  refine ⟨hzΦ₂, ?_⟩
  unfold schurOp
  rw [hSr, hME, hΓeq, hΦeq]

end ProfileIdent

/-! ### Theorem `largeinterv4:lower` for the constructed family -/

section LargeInterLower

set_option maxHeartbeats 2000000 in
/-- **Theorem `largeinterv4:lower` for the constructed family** (paper lines 7941–7960):
for any `ColdFamily K K'`, every `ν ∈ [1/2, 1)`, every fixed `A₀ ≥ 2`, and every strip width
`c_strip ∈ (0, 1/4]` (covering every `0 < c_strip ≤ 1/32` of the paper), there exist
`β₀, C_err, CN, C_inv > 0` such that for all `β ≥ β₀`, uniformly on
`Re z ≥ -c_strip * a`, `A₀ a² ≤ |z| ≤ P_s² / a¹²`:
* `z ∈ nonEig` for the thermal, fuel, and coupled operators (the coupled resolvent `R z` exists);
* (`largeinterv4:lower-error`) `‖Š_z - S₀ - c_out(z)(v ⊗ u)‖ ≤ C_err / a⁴ + CN a¹⁸ / P_s`;
* (`largeinterv4:lower-inverse`) `IsUnit (1 - Š_z)`, `IsUnit (1 - S_z)`,
  `‖(I - Š_z)⁻¹‖ ≤ C_inv`, and `‖(I - S_z)⁻¹‖ ≤ C_inv`. -/
theorem largeinterv4_lower_family {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') {ν A₀ c_strip : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hA₀ : 2 ≤ A₀) (hcs0 : 0 < c_strip) (hcs : c_strip ≤ 1 / 4) :
    ∃ β₀ C_err CN C_inv : ℝ, 0 < C_err ∧ 0 < CN ∧ 0 < C_inv ∧
      ∀ β ≥ β₀,
        ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile)
          (Γ Φ : ℂ → Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))
          (R : ℂ → (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)))
          (Ps : ℝ) (hPs : 0 < Ps),
          P.E = profE K K' β ν (mZero K K' β ν) ∧
          P.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
          P.μ ∈ Icc (0 : ℝ) 1 ∧
          (∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x *
            asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
          IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ ∧
          IsResolventOn (commonLin ha hν1 hν2.le P.Vm)
            (nonEig (commonLin ha hν1 hν2.le P.Vm)) Φ ∧
          IsResolventOn (coupledLin ha hν1 hν2.le P.Vm P.Bm
            (P.Cm (lt_of_lt_of_le (by norm_num) hν1))
            (P.Rm (lt_of_lt_of_le (by norm_num) hν1)))
            (nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm
              (P.Cm (lt_of_lt_of_le (by norm_num) hν1))
              (P.Rm (lt_of_lt_of_le (by norm_num) hν1)))) R ∧
          (∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν (mZero K K' β ν) ξ ≤
              asmW K K' β ν (mZero K K' β ν) ξm) ∧ Ps = asmP K K' β ν (mZero K K' β ν) ξm) ∧
          ∀ z : ℂ, -(c_strip * (mZero K K' β ν).2.2.2.1) ≤ z.re →
            A₀ * (mZero K K' β ν).2.2.2.1 ^ 2 ≤ ‖z‖ →
            ‖z‖ ≤ Ps ^ 2 / (mZero K K' β ν).2.2.2.1 ^ 12 →
            z ∈ nonEig (ouGenLin ha) ∧
            z ∈ nonEig (commonLin ha hν1 hν2.le P.Vm) ∧
            z ∈ nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm
              (P.Cm (lt_of_lt_of_le (by norm_num) hν1))
              (P.Rm (lt_of_lt_of_le (by norm_num) hν1))) ∧
            ‖conjU (gaugeU (a := (mZero K K' β ν).2.2.2.1) (c₀ := innerC0) hPs).symm
                (schurOp (P.Sr (lt_of_lt_of_le (by norm_num) hν1)) P.ME (Γ z) (Φ z)) -
              thresholdOp - cOut (mZero K K' β ν).2.2.2.1 ν P.μ z •
                (innerSL ℂ vL).smulRight uL‖ ≤
              C_err / (mZero K K' β ν).2.2.2.1 ^ 4 +
                CN * (mZero K K' β ν).2.2.2.1 ^ 18 / Ps ∧
            IsUnit (1 - conjU (gaugeU (a := (mZero K K' β ν).2.2.2.1) (c₀ := innerC0) hPs).symm
              (schurOp (P.Sr (lt_of_lt_of_le (by norm_num) hν1)) P.ME (Γ z) (Φ z))) ∧
            IsUnit (1 - schurOp (P.Sr (lt_of_lt_of_le (by norm_num) hν1)) P.ME (Γ z) (Φ z)) ∧
            ‖Ring.inverse (1 - conjU (gaugeU (a := (mZero K K' β ν).2.2.2.1) (c₀ := innerC0) hPs).symm
              (schurOp (P.Sr (lt_of_lt_of_le (by norm_num) hν1)) P.ME (Γ z) (Φ z)))‖ ≤ C_inv ∧
            ‖Ring.inverse (1 - schurOp (P.Sr (lt_of_lt_of_le (by norm_num) hν1)) P.ME (Γ z) (Φ z))‖ ≤
              C_inv := by
  have h1ν : 0 < 1 - ν := by linarith
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  obtain ⟨A_sec, β_sec, C_sec, CN_sec, C_inv_sec, hAsec2, hCsec0, hCNsec0, hCinv_sec0, hsec⟩ :=
    sectorcoupledv4_reduction_family hF hν1 hν2
  set C₀ : ℝ := max A_sec A₀ + 2 with hC₀d
  have hC₀ : 0 < C₀ := by rw [hC₀d]; linarith [le_max_left A_sec A₀]
  obtain ⟨β_tr, CN_tr, _, hCNtr0, -, htr⟩ := transv4_family_wide_uniform hF hC₀
  obtain ⟨β_a, ha_big⟩ := family_a_mu_large hF (max (248832 / (1 - ν)) 24) one_pos
  set CN : ℝ := CN_tr + CN_sec with hCNd
  set C_inv : ℝ := max C_inv_sec (872 * rankOneConst / (1 - ν)) with hCinvd
  have hCN0 : 0 < CN := by positivity
  have hCinv0 : 0 < C_inv := lt_of_lt_of_le hCinv_sec0 (le_max_left _ _)
  refine ⟨max (max β_sec β_tr) β_a, C_sec, CN, C_inv, hCsec0, hCN0, hCinv0, fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨hβ_sec, hβ_tr⟩, hβ_a⟩ := hβ
  set a := (mZero K K' β ν).2.2.2.1
  obtain ⟨ha, Pr, Γ, Φ, R, Ps, hPs0, hPE, hPμ, hPμ0, hPF, HΓ, HΦ, HR, ⟨ξm, hξm, hmax, hPs_eq⟩,
    hsec_z⟩ := hsec β hβ_sec
  obtain ⟨_, Pr₁, Γ₁, Φ₁, Ps₁, hPs₁0, hPE₁, hPμ₁, _, hPF₁, HΓ₁, HΦ₁, ⟨ξm₁, hξm₁, hmax₁, hPs₁_eq⟩,
    -, htr_z⟩ := htr β hβ_tr ν hν1 hν2
  obtain ⟨ha_ge, -, -⟩ := ha_big β hβ_a ν ⟨hν1, hν2.le⟩
  have ha1 : 1 ≤ a := by
    have : (24 : ℝ) ≤ a := le_trans (le_max_right _ _) ha_ge
    linarith
  have ha24 : 24 ≤ a := le_trans (le_max_right _ _) ha_ge
  have haM : 248832 / (1 - ν) ≤ a := le_trans (le_max_left _ _) ha_ge
  have hPs_eq' : Ps₁ = Ps := by
    rw [hPs₁_eq, hPs_eq]; unfold asmP
    rw [le_antisymm (hmax₁ ξm hξm) (hmax ξm₁ hξm₁)]
  have hPE_eq : Pr₁.E = Pr.E := by rw [hPE₁, hPE]
  have hPμ_eq : Pr₁.μ = Pr.μ := by rw [hPμ₁, hPμ]
  have hPF_eq : ∀ x, Pr₁.F x = Pr.F x := fun x => by rw [hPF₁ x, hPF x]
  refine ⟨ha, Pr, Γ, Φ, R, Ps, hPs0, hPE, hPμ, hPμ0, hPF, HΓ, HΦ, HR, ⟨ξm, hξm, hmax, hPs_eq⟩,
    fun z hzre hzlo hzhi => ?_⟩
  have hre4 : -(a / 4) ≤ z.re := by
    have : c_strip * a ≤ (1 / 4) * a := mul_le_mul_of_nonneg_right hcs ha.le
    linarith
  rcases le_or_gt ‖z‖ (A_sec * a ^ 2) with hlo | hhi
  · -- Case 1: `A₀ a² ≤ ‖z‖ ≤ A_sec a²` via `transv4_family_wide_uniform`
    have hza_lo : a ^ 2 ≤ ‖z - (a : ℂ)‖ := by
      have h1 : ‖z‖ - ‖(a : ℂ)‖ ≤ ‖z - (a : ℂ)‖ := norm_sub_norm_le z (a : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha] at h1
      nlinarith
    have hza_hi : ‖z - (a : ℂ)‖ ≤ C₀ * a ^ 2 := by
      have h1 : ‖z - (a : ℂ)‖ ≤ ‖z‖ + ‖(a : ℂ)‖ := norm_sub_le z (a : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha] at h1
      have hA : A_sec ≤ max A_sec A₀ := le_max_left _ _
      rw [hC₀d]; nlinarith [sq_nonneg a]
    have hM : 248832 * a ≤ (1 - ν) * ‖z - (a : ℂ)‖ := by
      have h1 : 248832 ≤ (1 - ν) * a := by
        rw [div_le_iff₀ h1ν] at haM; linarith
      have h2 : (1 - ν) * a ^ 2 ≤ (1 - ν) * ‖z - (a : ℂ)‖ :=
        mul_le_mul_of_nonneg_left hza_lo h1ν.le
      nlinarith
    obtain ⟨hzΓ, hzΦ₁, hred₁, huŠ₁, huS₁, hinvŠ₁, -, -⟩ := htr_z z hre4 hM hza_hi
    obtain ⟨hzΦ, hSeq⟩ := schurOp_eq_of_profile ha hν1 hν2.le hPE_eq hPμ_eq hPF_eq
      HΓ₁ HΓ HΦ₁ HΦ hzΓ hzΦ₁
    have hUeq : gaugeU (a := a) (c₀ := innerC0) hPs₁0 = gaugeU (a := a) (c₀ := innerC0) hPs0 := by
      subst hPs_eq'; rfl
    rw [hUeq, hSeq, hPμ_eq] at hred₁
    rw [hUeq, hSeq] at huŠ₁ hinvŠ₁
    rw [hSeq] at huS₁
    have hhzL := sector_coupled_nonEig Pr ha hν1 hν2.le HΓ HΦ hzΓ hzΦ huS₁
    have hratio : (a ^ 2 + ‖z - (a : ℂ)‖) ^ 2 / ‖z - (a : ℂ)‖ ^ 2 ≤ 4 := by
      have hlpos : 0 < ‖z - (a : ℂ)‖ := lt_of_lt_of_le (by positivity) hza_lo
      rw [div_le_iff₀ (sq_pos_of_pos hlpos)]
      have h1 : a ^ 2 + ‖z - (a : ℂ)‖ ≤ 2 * ‖z - (a : ℂ)‖ := by linarith
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      linarith [show (2 * ‖z - (a : ℂ)‖) ^ 2 = 4 * ‖z - (a : ℂ)‖ ^ 2 by ring]
    have hinv_bd : ‖Ring.inverse (1 - conjU (gaugeU (a := a) (c₀ := innerC0) hPs0).symm
        (schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z)))‖ ≤ C_inv := by
      have hK0 : 0 ≤ 218 * rankOneConst / (1 - ν) := by have := rankOneConst_pos; positivity
      calc _ ≤ (218 * rankOneConst / (1 - ν)) * ((a ^ 2 + ‖z - (a : ℂ)‖) ^ 2 / ‖z - (a : ℂ)‖ ^ 2) :=
            hinvŠ₁
        _ ≤ (218 * rankOneConst / (1 - ν)) * 4 := mul_le_mul_of_nonneg_left hratio hK0
        _ = 872 * rankOneConst / (1 - ν) := by ring
        _ ≤ C_inv := le_max_right _ _
    have hinvS_bd : ‖Ring.inverse (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z))‖ ≤ C_inv := by
      set U := gaugeU (a := a) (c₀ := innerC0) hPs0
      obtain ⟨_, hinvU⟩ := conjU_isUnit U huŠ₁
      have hS : conjU U (1 - conjU U.symm (schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z))) =
          1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z) := by
        rw [conjU_sub, conjU_one, conjU_symm_conjU]
      rw [hS] at hinvU
      rw [hinvU]
      exact (norm_conjU_le U _).trans hinv_bd
    have hred_bd : ‖conjU (gaugeU (a := a) (c₀ := innerC0) hPs0).symm
          (schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z)) -
        thresholdOp - cOut a ν Pr.μ z • (innerSL ℂ vL).smulRight uL‖ ≤
        C_sec / a ^ 4 + CN * a ^ 18 / Ps := by
      rw [hPs_eq'] at hred₁
      refine hred₁.trans ?_
      rw [hCNd]
      have h1 : 0 ≤ C_sec / a ^ 4 := by positivity
      have h2 : 0 ≤ CN_sec * a ^ 18 / Ps := by positivity
      have h3 : (CN_tr + CN_sec) * a ^ 18 / Ps = CN_tr * a ^ 18 / Ps + CN_sec * a ^ 18 / Ps := by
        ring
      linarith
    exact ⟨hzΓ, hzΦ, hhzL, hred_bd, huŠ₁, huS₁, hinv_bd, hinvS_bd⟩
  · -- Case 2: `A_sec a² < ‖z‖ ≤ Ps² / a¹²` via `sectorcoupledv4_reduction_family`
    have hre_sec : -((1 / 192 : ℝ) * ‖z‖) ≤ z.re := by
      have h1 : 2 * a ^ 2 ≤ ‖z‖ := by nlinarith
      have h2 : 48 * a ≤ 2 * a ^ 2 := by nlinarith
      linarith
    obtain ⟨hzΓ, hzΦ, hzL, hred₂, huŠ₂, huS₂, hinvŠ₂, hinvS₂⟩ :=
      hsec_z (1 / 192) (by norm_num) le_rfl z hre_sec hhi.le hzhi
    have ha1018 : a ^ 10 ≤ a ^ 18 := pow_le_pow_right₀ ha1 (by norm_num)
    have hred_bd : ‖conjU (gaugeU (a := a) (c₀ := innerC0) hPs0).symm
          (schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z)) -
        thresholdOp - cOut a ν Pr.μ z • (innerSL ℂ vL).smulRight uL‖ ≤
        C_sec / a ^ 4 + CN * a ^ 18 / Ps := by
      refine hred₂.trans ?_
      rw [hCNd]
      have h1 : CN_sec * a ^ 10 / Ps ≤ CN_sec * a ^ 18 / Ps := by gcongr
      have h2 : 0 ≤ CN_tr * a ^ 18 / Ps := by positivity
      have h3 : (CN_tr + CN_sec) * a ^ 18 / Ps = CN_tr * a ^ 18 / Ps + CN_sec * a ^ 18 / Ps := by
        ring
      linarith
    exact ⟨hzΓ, hzΦ, hzL, hred_bd, huŠ₂, huS₂, hinvŠ₂.trans (le_max_left _ _),
      hinvS₂.trans (le_max_left _ _)⟩

end LargeInterLower

end ThermoBlowup.SpecChain
