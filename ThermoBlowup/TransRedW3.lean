/-
Copyright (c) 2026. All rights reserved.

# Theorem `transv4:theorem` on every strip width `c_strip ∈ (0, 1/4]`, part 3

Completes **Theorem `transv4:theorem`** on the full paper strip width `c_strip ∈ (0, 1/4]`
(`Re z ≥ -(a/4)`, `248832 a ≤ (1 - ν)|z - a|`, `|z - a| ≤ C₀ a²`):

* `trans_opnorm_wide`: operator-norm reduction on `Re z ≥ -(a/4)`, combining
  `trans_block_core_wide` with the `L¹` tail bounds (`schur_left_tail_core`, `schur_right_tail_core`)
  using `ThermalWide` bounds (`mem_nonEig_ouGenLin_wide`, `therm_sup_rep_wide`, `therm_norm_wide`).
* `trans_inverse_at_wide`, `trans_inverse_schur_at_wide`: invertibility of `I - Š_z` and `I - S_z`
  with both the sharp `(218 K_rk / (1 - ν)) · (a² + |z - a|)² / |z - a|² ≤ (218 K_rk / (1 - ν)) a²`
  bound and the `ν`-uniform `2 K_rk (1 + 108(1 + C₀)²) a²` bound on `Re z ≥ -(a/4)`.
* `transv4_family_wide_uniform`: **Theorem `transv4:theorem` for the constructed family, uniform
  in `ν ∈ [1/2, 1)`** on `Re z ≥ -(a/4)`.
* `transv4_family_wide`: fixed `ν ∈ [1/2, 1)` specialization on `Re z ≥ -(a/4)` (`M = 248832/(1-ν)`).
* `transv4_family_strip`: explicit strip-width form for any `c_strip ∈ (0, 1/4]`.
-/
import ThermoBlowup.TransRedW2
import ThermoBlowup.TransRed3
import ThermoBlowup.TransRed4

open MeasureTheory Set Filter Topology Complex
open scoped Real ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup.TransRedW

open ThermoBlowup.TransRed

local notation "L2R" => Lp ℂ 2 (volume : Measure ℝ)

/-! ### Wide operator-norm reduction (`Re z ≥ -(a/4)`) -/

section OpNormWide

variable {a ν P c₀ Z δ C₀ Qinf ch εE : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

set_option maxHeartbeats 4000000 in
/-- **The operator-norm transition reduction (`transv4:reduction`) on `Re z ≥ -(a/4)`**:
`‖Š_z - S₀ - c_out(z)(v ⊗ u)‖ ≤ transBlockErrW + 2 * transTailErr`. -/
theorem trans_opnorm_wide (Pr : CoupledProfile) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    {Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2.le Pr.Vm)
      (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) Φ)
    {z : ℂ} (B : TransBlockHypW a ν Pr.μ P c₀ Z δ C₀ Qinf ch εE z Pr.E Pr.F)
    {Z₁ ρi T : ℝ} (hZ₁ : 0 ≤ Z₁) (hZ₁Z : Z₁ + 1 ≤ Z)
    (hρ : ∀ x, 0 < x → Real.sqrt (ν⁻¹ * Pr.F x) ≤ ρi)
    (hTi : IntegrableOn (fun x => ν⁻¹ * Pr.F x) (Ioi 0 ∩ tailSet P c₀ Z₁))
    (hT : ∫ x in Ioi 0 ∩ tailSet P c₀ Z₁, ν⁻¹ * Pr.F x ≤ T) :
    ‖conjU (gaugeU (a := a) (c₀ := c₀) B.toDummy.hP0).symm
        (schurOp (Pr.Sr B.toDummy.hν0) Pr.ME (Γ z) (Φ z)) -
      thresholdOp - cOut a ν Pr.μ z • (innerSL ℂ vL).smulRight uL‖ ≤
      transBlockErrW a P c₀ Z δ C₀ Qinf ch εE +
        2 * transTailErr a ρi (ν * P ^ 2 * Qinf) T Z₁ := by
  have Bd := B.toDummy
  have hν := Bd.hν0
  have hP0 := Bd.hP0
  have hZ0 := Bd.hZ0
  have ha9 := B.ha
  have ha1 : 1 ≤ a := by linarith
  have hre' : -((1 / 4 : ℝ) * a) ≤ z.re := by linarith [B.hzre]
  obtain ⟨-, hzlo, -, -, -, hz0, -, h4c, h4a, -⟩ :=
    trans_region_facts_wide (by linarith) hν1 hν2 (by norm_num) (by norm_num) B.hC₀ hre' B.hM B.hC
  have hwZ : WideZ a z := ⟨1 / 4, by norm_num, hre', h4c⟩
  have hwZc : WideZ a (conj z) := hwZ.conj
  have haz : a ≤ ‖z‖ := by linarith
  have haz' : a ≤ ‖conj z‖ := by rw [Complex.norm_conj]; exact haz
  have hz1 : 1 ≤ ‖z‖ := by linarith
  have hzΓ : z ∈ nonEig (ouGenLin ha) := mem_nonEig_ouGenLin_wide ha hwZ
  have hzΓ' : conj z ∈ nonEig (ouGenLin ha) := mem_nonEig_ouGenLin_wide ha hwZc
  have hVμ : ∀ x, Pr.Vm.f x ≤ Pr.μ := fun x => by show Pr.μ - Pr.E x ≤ Pr.μ; linarith [B.hE0 x]
  have hμa : Pr.μ ≤ a := by linarith [B.hμ1]
  have hzΦ : z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) :=
    mem_nonEig_commonLin_trans ha hν1 hν2.le Pr.Vm hVμ hμa (by norm_num) hre' h4c
  obtain ⟨hΦn, hΦmem, -, hΦpt⟩ := trans_fuel_global (ha := ha) (hν1 := hν1) (hν2 := hν2.le)
    (V := Pr.Vm.f) (hV := Pr.Vm.meas) (K := Pr.Vm.K) (hK0 := Pr.Vm.K0) (hK := Pr.Vm.bound)
    (μ := Pr.μ) hVμ hμa (c := 1 / 4) (by norm_num) hre' h4c (Φ z) (HΦ.mem z hzΦ) (HΦ.right z hzΦ)
  have hΦ4a : ‖Φ z‖ ≤ 4 / a :=
    hΦn.trans (div_le_div_of_nonneg_left (by norm_num) ha haz)
  have hΦadj : ∀ g, ContinuousLinearMap.adjoint (Φ z) g ∈ formDomain ha ∧
      ∀ y, 0 ≤ y → ‖conjRep ha (ContinuousLinearMap.adjoint (Φ z) g) y‖ ≤ 9 * ‖g‖ := by
    intro g
    refine ⟨hΦmem g, fun y hy => (hΦpt hz1 g y hy).trans ?_⟩
    have h9 : 9 / √‖z‖ ≤ 9 := div_le_self (by norm_num) (Real.one_le_sqrt.mpr hz1)
    exact mul_le_mul_of_nonneg_right h9 (norm_nonneg g)
  have hsup : ∀ (Y : 𝓗) (x : ℝ), 0 ≤ x → ‖conjRep ha (Γ z Y) x‖ ≤ 3 * ‖Y‖ := by
    intro Y x hx
    set φ : ouDomain ha := ⟨Γ z Y, HΓ.mem z hzΓ Y⟩
    have hφF : z • (φ : 𝓗) - ouGenLin ha φ = Y := HΓ.right z hzΓ Y
    exact therm_sup_rep_wide ha ha1 φ hφF hwZ hx
  have hsupc : ∀ (A : 𝓗) (x : ℝ), 0 ≤ x → ‖conjRep ha (Γ (conj z) A) x‖ ≤ 3 * ‖A‖ := by
    intro A x hx
    set ψ : ouDomain ha := ⟨Γ (conj z) A, HΓ.mem _ hzΓ' A⟩
    have hψF : conj z • (ψ : 𝓗) - ouGenLin ha ψ = A := HΓ.right _ hzΓ' A
    exact therm_sup_rep_wide ha ha1 ψ hψF hwZc hx
  have hnc : ∀ A : 𝓗, ‖Γ (conj z) A‖ ≤ 2 / a * ‖A‖ := by
    intro A
    set ψ : ouDomain ha := ⟨Γ (conj z) A, HΓ.mem _ hzΓ' A⟩
    have hψF : conj z • (ψ : 𝓗) - ouGenLin ha ψ = A := HΓ.right _ hzΓ' A
    have h1 := therm_norm_wide ha ψ hψF hwZc
    have h2 : 2 / ‖conj z‖ ≤ 2 / a := div_le_div_of_nonneg_left (by norm_num) ha haz'
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg A))
  obtain ⟨-, -, -, -, hc1⟩ :=
    trans_outer_package_wide ha9 hν1 hν2 B.hμ0 B.hμ1 B.hC₀ B.hzre B.hM B.hC
  have hρ0 : 0 ≤ ρi := (Real.sqrt_nonneg _).trans (hρ 1 one_pos)
  have hE0 : 0 ≤ transBlockErrW a P c₀ Z δ C₀ Qinf ch εE := transBlockErrW_nonneg B
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = 42 * Real.exp (-(Z₁ / 48)) := ⟨_, rfl⟩
  obtain ⟨KE, hKEd⟩ : ∃ KE : ℝ, KE = ν * P ^ 2 * Qinf := ⟨_, rfl⟩
  have hKE0 : 0 ≤ KE := by rw [hKEd]; have := B.hQinf; positivity
  obtain ⟨Kt, hKt⟩ : ∃ Kt : ℝ, Kt = 3 * (1 + KE * (4 / a)) + 9 * KE * (2 / a) := ⟨_, rfl⟩
  have hEK : ∀ x, 0 < x → |Pr.ME.f x| ≤ KE := fun x _ => by
    show |Pr.E x| ≤ _
    rw [abs_of_nonneg (B.hE0 x), hKEd]; exact B.hEb x
  have hτ0 : 0 ≤ τ := by rw [hτ]; positivity
  have hKt0 : 0 ≤ Kt := by rw [hKt]; positivity
  have htail : transTailErr a ρi KE T Z₁ =
      Kt * ρi * Real.sqrt T + (3 * Real.sqrt Crho + 1536 * (Real.sqrt Cvv + 1)) * τ := by
    rw [hτ, hKt]; rfl
  have hsT := Real.sqrt_nonneg T
  have hT0 : 0 ≤ transTailErr a ρi KE T Z₁ := by
    rw [htail]; have := Crho_nonneg; positivity
  rw [← hKEd]
  have hxZ12 : 1 / 2 ≤ xof P c₀ (-Z₁) := le_trans Bd.xc_ge (Bd.xof_mono (by linarith))
  have hSrρ : ∀ x, 0 < x → |(Pr.Sr hν).f x| ≤ ρi := fun x hx => by
    show |Real.sqrt (ν⁻¹ * Pr.F x)| ≤ ρi
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact hρ x hx
  have hSr0 : ∀ x, 0 ≤ (Pr.Sr hν).f x := fun x => Real.sqrt_nonneg _
  have hSq : ∀ x, (Pr.Sr hν).f x ^ 2 = ν⁻¹ * Pr.F x := fun x => by
    show Real.sqrt (ν⁻¹ * Pr.F x) ^ 2 = _
    rw [Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hν.le) (Pr.hF0 x))]
  have hTi' : IntegrableOn (fun x => (Pr.Sr hν).f x ^ 2) (Ioi 0 ∩ tailSet P c₀ Z₁) := by
    simp only [hSq]; exact hTi
  have hT' : ∫ x in Ioi 0 ∩ tailSet P c₀ Z₁, (Pr.Sr hν).f x ^ 2 ≤ T := by
    simp only [hSq]; exact hT
  refine opNorm_le_of_Cc (R₀ := Z) (by positivity) fun R hR f h hf hfs hh hhs => ?_
  have hR0 : 0 ≤ R := le_trans hZ0 hR
  have hRR : -R ≤ R := by linarith
  have hZ₁R : Z₁ ≤ R := by linarith
  have hχc : Continuous (cutχ Z₁) := continuous_cutχ Z₁
  have hχ1 : ∀ t, ‖((cutχ Z₁ t : ℝ) : ℂ)‖ ≤ 1 := fun t => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (cutχ_nonneg _ _)]
    exact cutχ_le_one _ _
  have hχ2 : ∀ t, ‖((1 - cutχ Z₁ t : ℝ) : ℂ)‖ ≤ 1 := fun t => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [cutχ_le_one Z₁ t])]
    linarith [cutχ_nonneg Z₁ t]
  have hout : ∀ t, t ∉ Icc (-Z) Z → Z₁ + 1 ≤ |t| := fun t ht => by
    by_contra hlt
    push Not at hlt
    apply ht
    constructor <;> linarith [neg_abs_le t, le_abs_self t]
  set f₁ : ℝ → ℂ := fun t => ((cutχ Z₁ t : ℝ) : ℂ) * f t with hf₁d
  set f₂ : ℝ → ℂ := fun t => ((1 - cutχ Z₁ t : ℝ) : ℂ) * f t with hf₂d
  set h₁ : ℝ → ℂ := fun t => ((cutχ Z₁ t : ℝ) : ℂ) * h t with hh₁d
  set h₂ : ℝ → ℂ := fun t => ((1 - cutχ Z₁ t : ℝ) : ℂ) * h t with hh₂d
  have hf₁c : Continuous f₁ := (Complex.continuous_ofReal.comp hχc).mul hf
  have hf₂c : Continuous f₂ := (Complex.continuous_ofReal.comp (continuous_const.sub hχc)).mul hf
  have hh₁c : Continuous h₁ := (Complex.continuous_ofReal.comp hχc).mul hh
  have hh₂c : Continuous h₂ := (Complex.continuous_ofReal.comp (continuous_const.sub hχc)).mul hh
  have hf₁s : ∀ t, t ∉ Icc (-R) R → f₁ t = 0 := fun t ht => by
    simp only [hf₁d]; rw [hfs t ht, mul_zero]
  have hf₂s : ∀ t, t ∉ Icc (-R) R → f₂ t = 0 := fun t ht => by
    simp only [hf₂d]; rw [hfs t ht, mul_zero]
  have hh₁s : ∀ t, t ∉ Icc (-R) R → h₁ t = 0 := fun t ht => by
    simp only [hh₁d]; rw [hhs t ht, mul_zero]
  have hh₂s : ∀ t, t ∉ Icc (-R) R → h₂ t = 0 := fun t ht => by
    simp only [hh₂d]; rw [hhs t ht, mul_zero]
  have hf₁Z : ∀ t, t ∉ Icc (-Z) Z → f₁ t = 0 := fun t ht => by
    simp only [hf₁d]; rw [cutχ_eq_zero (hout t ht), Complex.ofReal_zero, zero_mul]
  have hh₁Z : ∀ t, t ∉ Icc (-Z) Z → h₁ t = 0 := fun t ht => by
    simp only [hh₁d]; rw [cutχ_eq_zero (hout t ht), Complex.ofReal_zero, zero_mul]
  have hf₂0 : ∀ t ∈ Icc (-Z₁) Z₁, f₂ t = 0 := fun t ht => by
    simp only [hf₂d]
    rw [cutχ_eq_one (abs_le.mpr ⟨ht.1, ht.2⟩), sub_self, Complex.ofReal_zero, zero_mul]
  have hh₂0 : ∀ t ∈ Icc (-Z₁) Z₁, h₂ t = 0 := fun t ht => by
    simp only [hh₂d]
    rw [cutχ_eq_one (abs_le.mpr ⟨ht.1, ht.2⟩), sub_self, Complex.ofReal_zero, zero_mul]
  have hF : toL2 hf hfs = toL2 hf₁c hf₁s + toL2 hf₂c hf₂s :=
    toL2_split hf hfs hf₁c hf₁s hf₂c hf₂s fun t => by
      simp only [hf₁d, hf₂d]; push_cast; ring
  have hH : toL2 hh hhs = toL2 hh₁c hh₁s + toL2 hh₂c hh₂s :=
    toL2_split hh hhs hh₁c hh₁s hh₂c hh₂s fun t => by
      simp only [hh₁d, hh₂d]; push_cast; ring
  have hnF₁ : ‖toL2 hf₁c hf₁s‖ ≤ ‖toL2 hf hfs‖ := norm_toL2_le_of hRR hf₁c hf₁s hf hfs fun t => by
    simp only [hf₁d]; rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 t)
  have hnF₂ : ‖toL2 hf₂c hf₂s‖ ≤ ‖toL2 hf hfs‖ := norm_toL2_le_of hRR hf₂c hf₂s hf hfs fun t => by
    simp only [hf₂d]; rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hχ2 t)
  have hnH₁ : ‖toL2 hh₁c hh₁s‖ ≤ ‖toL2 hh hhs‖ := norm_toL2_le_of hRR hh₁c hh₁s hh hhs fun t => by
    simp only [hh₁d]; rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 t)
  have hnH₂ : ‖toL2 hh₂c hh₂s‖ ≤ ‖toL2 hh hhs‖ := norm_toL2_le_of hRR hh₂c hh₂s hh hhs fun t => by
    simp only [hh₂d]; rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hχ2 t)
  have hB1 : ‖⟪toL2 hf₁c hf₁s, (conjU (gaugeU (a := a) (c₀ := c₀) hP0).symm
      (schurOp (Pr.Sr hν) Pr.ME (Γ z) (Φ z)) - thresholdOp -
        cOut a ν Pr.μ z • (innerSL ℂ vL).smulRight uL) (toL2 hh₁c hh₁s)⟫_ℂ‖ ≤
      transBlockErrW a P c₀ Z δ C₀ Qinf ch εE * ‖toL2 hf₁c hf₁s‖ * ‖toL2 hh₁c hh₁s‖ := by
    rw [inner_T_expand]
    exact trans_block_core_wide Pr ha hν1 hν2 HΓ HΦ hzΓ hzΓ' hzΦ B hf₁c hf₁Z hh₁c hh₁Z
  have hB2 : ‖⟪toL2 hf₂c hf₂s, (conjU (gaugeU (a := a) (c₀ := c₀) hP0).symm
      (schurOp (Pr.Sr hν) Pr.ME (Γ z) (Φ z)) - thresholdOp -
        cOut a ν Pr.μ z • (innerSL ℂ vL).smulRight uL) (toL2 hh hhs)⟫_ℂ‖ ≤
      transTailErr a ρi KE T Z₁ * ‖toL2 hf₂c hf₂s‖ * ‖toL2 hh hhs‖ := by
    rw [inner_T_expand]
    have hA : ‖⟪toL2 hf₂c hf₂s, conjU (gaugeU (a := a) (c₀ := c₀) hP0).symm
        (schurOp (Pr.Sr hν) Pr.ME (Γ z) (Φ z)) (toL2 hh hhs)⟫_ℂ‖ ≤
        3 * (1 + KE * (4 / a)) * (ρi * ‖toL2 hh hhs‖) * Real.sqrt T * ‖toL2 hf₂c hf₂s‖ := by
      rw [inner_conjU_schur]
      refine (schur_left_tail_core ha (by norm_num) hsup
        (fun Y => mem_formDomain_of_ouDomain ha ⟨_, HΓ.mem z hzΓ Y⟩) hΦ4a hKE0 hEK hP0
        (Pr.Sr hν) hSr0 hxZ12 hTi' hT' hf₂c hf₂s hf₂0 _).trans ?_
      have h2 := gauge_norm_le (a := a) (c₀ := c₀) hP0 (Pr.Sr hν) hρ0 hSrρ (toL2 hh hhs)
      have hc : 0 ≤ 3 * (1 + KE * (4 / a)) := by positivity
      have := mul_le_mul_of_nonneg_left h2 hc
      have hn := norm_nonneg (toL2 hf₂c hf₂s)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hsT) hn
    have hS : ‖⟪toL2 hf₂c hf₂s, thresholdOp (toL2 hh hhs)⟫_ℂ‖ ≤
        3 * (τ * ‖toL2 hf₂c hf₂s‖) * (Real.sqrt Crho * ‖toL2 hh hhs‖) := by
      refine (S0_pair_le hR0 hf₂c hf₂s hh hhs).trans ?_
      have h1 := pair_tail_le hZ₁ hZ₁R continuous_gW gW_nonneg (fun t => le_rfl) hf₂c hf₂0
      have h2 := integral_gW_norm_le' hR0 hh
      rw [← norm_toL2 hRR hf₂c hf₂s, ← hτ] at h1
      rw [← norm_toL2 hRR hh hhs] at h2
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2
        (intervalIntegral.integral_nonneg hRR fun t _ => mul_nonneg (gW_nonneg t) (norm_nonneg _))
        (by positivity)
    have hRk : ‖cOut a ν Pr.μ z * (⟪vL, toL2 hh hhs⟫_ℂ * ⟪toL2 hf₂c hf₂s, uL⟫_ℂ)‖ ≤
        1536 * ((Real.sqrt Cvv * ‖toL2 hh hhs‖) * (τ * ‖toL2 hf₂c hf₂s‖)) := by
      rw [norm_mul, norm_mul]
      refine mul_le_mul hc1 (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity))
        (by positivity) (by norm_num)
      · rw [inner_vL_toL2 hRR hh hhs]
        refine (norm_int_real_mul_le hRR continuous_vVec vVec_nonneg hh).trans ?_
        have := integral_vVec_norm_le hR0 hh
        rwa [← norm_toL2 hRR hh hhs] at this
      · rw [inner_toL2_uL hRR hf₂c hf₂s]
        refine (norm_int_conj_mul_le hRR continuous_uVec (fun t => Real.sqrt_nonneg _) hf₂c).trans ?_
        have := pair_tail_le hZ₁ hZ₁R continuous_uVec (fun t => Real.sqrt_nonneg _) uVec_le_gW
          hf₂c hf₂0
        rwa [← norm_toL2 hRR hf₂c hf₂s, ← hτ] at this
    refine (norm_sub_sub_le_of hA hS hRk).trans ?_
    rw [htail, hKt]
    have hn1 := norm_nonneg (toL2 hf₂c hf₂s)
    have hn2 := norm_nonneg (toL2 hh hhs)
    have hx : 0 ≤ τ * (‖toL2 hf₂c hf₂s‖ * ‖toL2 hh hhs‖) := by positivity
    have hx2 : 0 ≤ 9 * KE * (2 / a) * ρi * Real.sqrt T *
        (‖toL2 hf₂c hf₂s‖ * ‖toL2 hh hhs‖) := by positivity
    nlinarith
  have hB3 : ‖⟪toL2 hf₁c hf₁s, (conjU (gaugeU (a := a) (c₀ := c₀) hP0).symm
      (schurOp (Pr.Sr hν) Pr.ME (Γ z) (Φ z)) - thresholdOp -
        cOut a ν Pr.μ z • (innerSL ℂ vL).smulRight uL) (toL2 hh₂c hh₂s)⟫_ℂ‖ ≤
      transTailErr a ρi KE T Z₁ * ‖toL2 hf₁c hf₁s‖ * ‖toL2 hh₂c hh₂s‖ := by
    rw [inner_T_expand]
    have hA : ‖⟪toL2 hf₁c hf₁s, conjU (gaugeU (a := a) (c₀ := c₀) hP0).symm
        (schurOp (Pr.Sr hν) Pr.ME (Γ z) (Φ z)) (toL2 hh₂c hh₂s)⟫_ℂ‖ ≤
        (3 + 9 * KE * (2 / a)) * (ρi * ‖toL2 hf₁c hf₁s‖) * Real.sqrt T *
          ‖toL2 hh₂c hh₂s‖ := by
      rw [inner_conjU_schur]
      refine (schur_right_tail_core ha HΓ hzΓ hzΓ' (by norm_num) (by positivity) hsupc hnc hKE0 hEK
        (by norm_num) hΦadj hP0 (Pr.Sr hν) hSr0 hxZ12 hTi' hT' _ hh₂c hh₂s hh₂0).trans ?_
      have h1 := gauge_norm_le (a := a) (c₀ := c₀) hP0 (Pr.Sr hν) hρ0 hSrρ (toL2 hf₁c hf₁s)
      have hc : 0 ≤ 3 + 9 * KE * (2 / a) := by positivity
      have := mul_le_mul_of_nonneg_left h1 hc
      have hn := norm_nonneg (toL2 hh₂c hh₂s)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hsT) hn
    have hS : ‖⟪toL2 hf₁c hf₁s, thresholdOp (toL2 hh₂c hh₂s)⟫_ℂ‖ ≤
        3 * (Real.sqrt Crho * ‖toL2 hf₁c hf₁s‖) * (τ * ‖toL2 hh₂c hh₂s‖) := by
      refine (S0_pair_le hR0 hf₁c hf₁s hh₂c hh₂s).trans ?_
      have h1 := integral_gW_norm_le' hR0 hf₁c
      have h2 := pair_tail_le hZ₁ hZ₁R continuous_gW gW_nonneg (fun t => le_rfl) hh₂c hh₂0
      rw [← norm_toL2 hRR hf₁c hf₁s] at h1
      rw [← norm_toL2 hRR hh₂c hh₂s, ← hτ] at h2
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2
        (intervalIntegral.integral_nonneg hRR fun t _ => mul_nonneg (gW_nonneg t) (norm_nonneg _))
        (by positivity)
    have hRk : ‖cOut a ν Pr.μ z * (⟪vL, toL2 hh₂c hh₂s⟫_ℂ * ⟪toL2 hf₁c hf₁s, uL⟫_ℂ)‖ ≤
        1536 * ((τ * ‖toL2 hh₂c hh₂s‖) * (1 * ‖toL2 hf₁c hf₁s‖)) := by
      rw [norm_mul, norm_mul]
      refine mul_le_mul hc1 (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity))
        (by positivity) (by norm_num)
      · rw [inner_vL_toL2 hRR hh₂c hh₂s]
        refine (norm_int_real_mul_le hRR continuous_vVec vVec_nonneg hh₂c).trans ?_
        have := pair_tail_le hZ₁ hZ₁R continuous_vVec vVec_nonneg vVec_le_gW hh₂c hh₂0
        rwa [← norm_toL2 hRR hh₂c hh₂s, ← hτ] at this
      · rw [inner_toL2_uL hRR hf₁c hf₁s]
        refine (norm_int_conj_mul_le hRR continuous_uVec (fun t => Real.sqrt_nonneg _) hf₁c).trans ?_
        have := integral_uVec_norm_le hR0 hf₁c
        rw [← norm_toL2 hRR hf₁c hf₁s] at this
        linarith
    refine (norm_sub_sub_le_of hA hS hRk).trans ?_
    rw [htail, hKt]
    have hn1 := norm_nonneg (toL2 hf₁c hf₁s)
    have hn2 := norm_nonneg (toL2 hh₂c hh₂s)
    have hx : 0 ≤ τ * (‖toL2 hf₁c hf₁s‖ * ‖toL2 hh₂c hh₂s‖) := by positivity
    have hcv : 0 ≤ 1536 * Real.sqrt Cvv * τ * (‖toL2 hf₁c hf₁s‖ * ‖toL2 hh₂c hh₂s‖) := by
      positivity
    have hx2 : 0 ≤ 3 * (KE * (4 / a)) * ρi * Real.sqrt T *
        (‖toL2 hf₁c hf₁s‖ * ‖toL2 hh₂c hh₂s‖) := by positivity
    nlinarith
  rw [hF, inner_add_left]
  have hsplit2 : ⟪toL2 hf₁c hf₁s, (conjU (gaugeU (a := a) (c₀ := c₀) hP0).symm
      (schurOp (Pr.Sr hν) Pr.ME (Γ z) (Φ z)) - thresholdOp -
        cOut a ν Pr.μ z • (innerSL ℂ vL).smulRight uL) (toL2 hh hhs)⟫_ℂ =
      ⟪toL2 hf₁c hf₁s, (conjU (gaugeU (a := a) (c₀ := c₀) hP0).symm
        (schurOp (Pr.Sr hν) Pr.ME (Γ z) (Φ z)) - thresholdOp -
          cOut a ν Pr.μ z • (innerSL ℂ vL).smulRight uL) (toL2 hh₁c hh₁s)⟫_ℂ +
      ⟪toL2 hf₁c hf₁s, (conjU (gaugeU (a := a) (c₀ := c₀) hP0).symm
        (schurOp (Pr.Sr hν) Pr.ME (Γ z) (Φ z)) - thresholdOp -
          cOut a ν Pr.μ z • (innerSL ℂ vL).smulRight uL) (toL2 hh₂c hh₂s)⟫_ℂ := by
    rw [hH, map_add, inner_add_right]
  rw [hsplit2]
  have hF0 := norm_nonneg (toL2 hf hfs)
  have hH0 := norm_nonneg (toL2 hh hhs)
  have e1 : transBlockErrW a P c₀ Z δ C₀ Qinf ch εE * ‖toL2 hf₁c hf₁s‖ * ‖toL2 hh₁c hh₁s‖ ≤
      transBlockErrW a P c₀ Z δ C₀ Qinf ch εE * ‖toL2 hf hfs‖ * ‖toL2 hh hhs‖ :=
    mul_le_mul (mul_le_mul_of_nonneg_left hnF₁ hE0) hnH₁ (norm_nonneg _) (by positivity)
  have e2 : transTailErr a ρi KE T Z₁ * ‖toL2 hf₁c hf₁s‖ * ‖toL2 hh₂c hh₂s‖ ≤
      transTailErr a ρi KE T Z₁ * ‖toL2 hf hfs‖ * ‖toL2 hh hhs‖ :=
    mul_le_mul (mul_le_mul_of_nonneg_left hnF₁ hT0) hnH₂ (norm_nonneg _) (by positivity)
  have e3 : transTailErr a ρi KE T Z₁ * ‖toL2 hf₂c hf₂s‖ * ‖toL2 hh hhs‖ ≤
      transTailErr a ρi KE T Z₁ * ‖toL2 hf hfs‖ * ‖toL2 hh hhs‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnF₂ hT0) (norm_nonneg _)
  refine (norm_add_add_le_of (hB1.trans e1) (hB3.trans e2) (hB2.trans e3)).trans (le_of_eq ?_)
  rw [← hF]
  ring

end OpNormWide

/-! ### Wide inverse bounds (`Re z ≥ -(a/4)`) -/

section InverseWide

/-- **The transition inverse estimate (`transv4:inverse`) on `Re z ≥ -(a/4)`**:
identical bounds to `trans_inverse_at`, valid on the full paper strip width `c_strip ≤ 1/4`. -/
theorem trans_inverse_at_wide {a ν μ C₀ : ℝ} {z : ℂ} (ha : 200 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hC₀ : 0 ≤ C₀)
    (hzre : -(a / 4) ≤ z.re) (hM : 248832 * a ≤ (1 - ν) * ‖z - (a : ℂ)‖)
    (hC : ‖z - (a : ℂ)‖ ≤ C₀ * a ^ 2)
    (Š : L2R →L[ℂ] L2R)
    (hE : ‖Š - thresholdOp - cOut a ν μ z • (innerSL ℂ vL).smulRight uL‖ ≤
      1 / (4 * (rankOneConst * (1 + 108 * (1 + C₀) ^ 2) + 1) * a ^ 2)) :
    IsUnit (1 - Š) ∧
    ‖Ring.inverse (1 - Š)‖ ≤
      (218 * rankOneConst / (1 - ν)) * ((a ^ 2 + ‖z - (a : ℂ)‖) ^ 2 / ‖z - (a : ℂ)‖ ^ 2) ∧
    (218 * rankOneConst / (1 - ν)) * ((a ^ 2 + ‖z - (a : ℂ)‖) ^ 2 / ‖z - (a : ℂ)‖ ^ 2) ≤
      (218 * rankOneConst / (1 - ν)) * a ^ 2 ∧
    ‖Ring.inverse (1 - Š)‖ ≤ 2 * rankOneConst * (1 + 108 * (1 + C₀) ^ 2) * a ^ 2 := by
  have ha0 : 0 < a := by linarith
  have h1ν : 0 < 1 - ν := by linarith
  have hK : 1 ≤ rankOneConst := rankOneConst_ge_one
  have hK0 : 0 ≤ rankOneConst := by linarith
  have hre' : -((1 / 4 : ℝ) * a) ≤ z.re := by linarith
  obtain ⟨hc0, hcinv⟩ := cOut_inv_le_outv4 (cs := 1 / 4) ha hν1 hν2 hμ0 hμ1 (by norm_num) hC₀
    hre' hM hC
  set l := ‖z - (a : ℂ)‖ with hld
  have hlam : 248832 * a ≤ l := by
    have := mul_le_mul_of_nonneg_right (show 1 - ν ≤ 1 by linarith) (norm_nonneg (z - (a : ℂ)))
    linarith
  have hlpos : 0 < l := by linarith
  have hsec96 : -(1 / 96 * l) ≤ (z - (a : ℂ)).re := by
    rw [Complex.sub_re, Complex.ofReal_re]; linarith
  have hclo := cOut_lower_outv4 (μ := μ) ha hν1 hν2 hμ0 hμ1 hsec96 hM
  rw [← hld] at hclo
  have hcpos : 0 < ‖cOut a ν μ z‖ := norm_pos_iff.mpr hc0
  have hcinv_sharp : ‖cOut a ν μ z‖⁻¹ ≤ 108 / (1 - ν) * ((a ^ 2 + l) ^ 2 / l ^ 2) := by
    have hpos : 0 < (1 - ν) * l ^ 2 / (108 * (a ^ 2 + l) ^ 2) := by positivity
    have h1 := inv_anti₀ hpos hclo
    refine h1.trans (le_of_eq ?_)
    field_simp
  obtain ⟨U, hU, hUn⟩ := thresholdOp_rank_one_unit hc0
  set K' : ℝ := rankOneConst * (1 + 108 * (1 + C₀) ^ 2) with hK'd
  have hK'0 : 0 ≤ K' := by positivity
  have ha2 : 1 ≤ a ^ 2 := by nlinarith
  have hUn_a2 : ‖(↑U⁻¹ : L2R →L[ℂ] L2R)‖ ≤ K' * a ^ 2 := by
    refine hUn.trans ?_
    have h1 : 1 + ‖cOut a ν μ z‖⁻¹ ≤ (1 + 108 * (1 + C₀) ^ 2) * a ^ 2 := by nlinarith
    calc rankOneConst * (1 + ‖cOut a ν μ z‖⁻¹)
        ≤ rankOneConst * ((1 + 108 * (1 + C₀) ^ 2) * a ^ 2) :=
          mul_le_mul_of_nonneg_left h1 hK0
      _ = K' * a ^ 2 := by rw [hK'd]; ring
  have hUn_sharp : ‖(↑U⁻¹ : L2R →L[ℂ] L2R)‖ ≤
      (109 * rankOneConst / (1 - ν)) * ((a ^ 2 + l) ^ 2 / l ^ 2) := by
    refine hUn.trans ?_
    have h1 : 1 ≤ (a ^ 2 + l) ^ 2 / l ^ 2 := by
      rw [one_le_div (sq_pos_of_pos hlpos)]
      exact pow_le_pow_left₀ hlpos.le (by nlinarith) 2
    have h2 : 1 ≤ 1 / (1 - ν) := by rw [one_le_div h1ν]; linarith
    have h3 : 1 ≤ 1 / (1 - ν) * ((a ^ 2 + l) ^ 2 / l ^ 2) := by nlinarith
    have h4 : 1 + ‖cOut a ν μ z‖⁻¹ ≤ 109 / (1 - ν) * ((a ^ 2 + l) ^ 2 / l ^ 2) := by
      have e : 109 / (1 - ν) * ((a ^ 2 + l) ^ 2 / l ^ 2) =
          1 / (1 - ν) * ((a ^ 2 + l) ^ 2 / l ^ 2) + 108 / (1 - ν) * ((a ^ 2 + l) ^ 2 / l ^ 2) := by
        ring
      linarith
    calc rankOneConst * (1 + ‖cOut a ν μ z‖⁻¹)
        ≤ rankOneConst * (109 / (1 - ν) * ((a ^ 2 + l) ^ 2 / l ^ 2)) :=
          mul_le_mul_of_nonneg_left h4 hK0
      _ = (109 * rankOneConst / (1 - ν)) * ((a ^ 2 + l) ^ 2 / l ^ 2) := by ring
  set E : L2R →L[ℂ] L2R := Š - thresholdOp - cOut a ν μ z • (innerSL ℂ vL).smulRight uL
  have hsmall : ‖(E - 0) * (↑U⁻¹ : L2R →L[ℂ] L2R)‖ < 1 / 2 := by
    rw [sub_zero]
    have ha2pos : 0 < a ^ 2 := by positivity
    calc ‖E * (↑U⁻¹ : L2R →L[ℂ] L2R)‖ ≤ ‖E‖ * ‖(↑U⁻¹ : L2R →L[ℂ] L2R)‖ := norm_mul_le _ _
      _ ≤ (1 / (4 * (K' + 1) * a ^ 2)) * (K' * a ^ 2) :=
          mul_le_mul hE hUn_a2 (norm_nonneg _) (by positivity)
      _ = K' / (4 * (K' + 1)) := by field_simp
      _ < 1 / 2 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
          linarith
  obtain ⟨hunit', hinvn⟩ := perturbed_inverse_bound (L := E) (L0 := 0) U hsmall
  have hrw : (U : L2R →L[ℂ] L2R) - (E - 0) = 1 - Š := by
    rw [hU, sub_zero]; simp only [E]; abel
  rw [hrw] at hunit' hinvn
  have h2 : ‖Ring.inverse (1 - Š)‖ ≤ 2 * ‖(↑U⁻¹ : L2R →L[ℂ] L2R)‖ := by
    refine hinvn.trans ?_
    have h1 : ‖(1 : L2R →L[ℂ] L2R)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    nlinarith [norm_nonneg (↑U⁻¹ : L2R →L[ℂ] L2R)]
  refine ⟨hunit', ?_, ?_, ?_⟩
  · calc ‖Ring.inverse (1 - Š)‖ ≤ 2 * ‖(↑U⁻¹ : L2R →L[ℂ] L2R)‖ := h2
      _ ≤ 2 * ((109 * rankOneConst / (1 - ν)) * ((a ^ 2 + l) ^ 2 / l ^ 2)) := by gcongr
      _ = (218 * rankOneConst / (1 - ν)) * ((a ^ 2 + l) ^ 2 / l ^ 2) := by ring
  · exact mul_le_mul_of_nonneg_left (trans_ratio_le_sq (by linarith) hν1 hν2 hM) (by positivity)
  · calc ‖Ring.inverse (1 - Š)‖ ≤ 2 * ‖(↑U⁻¹ : L2R →L[ℂ] L2R)‖ := h2
      _ ≤ 2 * (K' * a ^ 2) := by gcongr
      _ = 2 * rankOneConst * (1 + 108 * (1 + C₀) ^ 2) * a ^ 2 := by rw [hK'd]; ring

/-- Unitary transfer of `trans_inverse_at_wide` to `I - S_z` on `L²(m)`. -/
theorem trans_inverse_schur_at_wide {a ν μ P c₀ C₀ : ℝ} {z : ℂ} (hP0 : 0 < P)
    (ha : 200 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hC₀ : 0 ≤ C₀)
    (hzre : -(a / 4) ≤ z.re) (hM : 248832 * a ≤ (1 - ν) * ‖z - (a : ℂ)‖)
    (hC : ‖z - (a : ℂ)‖ ≤ C₀ * a ^ 2)
    (S : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
    (hE : ‖conjU (gaugeU (a := a) (c₀ := c₀) hP0).symm S - thresholdOp -
        cOut a ν μ z • (innerSL ℂ vL).smulRight uL‖ ≤
      1 / (4 * (rankOneConst * (1 + 108 * (1 + C₀) ^ 2) + 1) * a ^ 2)) :
    IsUnit (1 - S) ∧
    ‖Ring.inverse (1 - S)‖ ≤
      (218 * rankOneConst / (1 - ν)) * ((a ^ 2 + ‖z - (a : ℂ)‖) ^ 2 / ‖z - (a : ℂ)‖ ^ 2) ∧
    ‖Ring.inverse (1 - S)‖ ≤ 2 * rankOneConst * (1 + 108 * (1 + C₀) ^ 2) * a ^ 2 := by
  set U := gaugeU (a := a) (c₀ := c₀) hP0
  obtain ⟨hu, h1, -, h2⟩ := trans_inverse_at_wide ha hν1 hν2 hμ0 hμ1 hC₀ hzre hM hC
    (conjU U.symm S) hE
  obtain ⟨hu', hinv⟩ := conjU_isUnit U hu
  have hS : conjU U (1 - conjU U.symm S) = 1 - S := by
    rw [conjU_sub, conjU_one, conjU_symm_conjU]
  rw [hS] at hu' hinv
  refine ⟨hu', ?_, ?_⟩
  · rw [hinv]; exact (norm_conjU_le U _).trans h1
  · rw [hinv]; exact (norm_conjU_le U _).trans h2

end InverseWide

/-! ### Family-scale wide error bound and Theorem `transv4:theorem` on `c_strip ∈ (0, 1/4]` -/

section TransFamilyWide

/-- Direct comparison `transBlockErrW ≤ 2 * transBlockErr` for `a ≥ 4`. -/
lemma transBlockErrW_le_two_mul {a P c₀ Z δ C₀ Qinf ch εE : ℝ} (ha : 4 ≤ a) (hP : 0 < P)
    (hZ : 0 ≤ Z) (hδ : 0 ≤ δ) (hC₀ : 0 ≤ C₀) (_hQ : 0 ≤ Qinf) (hch : 0 < ch) (hε : 0 ≤ εE) :
    transBlockErrW a P c₀ Z δ C₀ Qinf ch εE ≤ 2 * transBlockErr a P c₀ Z δ C₀ Qinf ch εE := by
  have ha0 : 0 < a := by linarith
  have hCrho0 := Crho_nonneg
  have hD0 : 0 ≤ transFuelD a P c₀ Z δ C₀ Qinf ch εE := by unfold transFuelD; positivity
  have hratio : 40 / (a - 2) ≤ 2 * (28 / (a - 3 / 2)) := by
    rw [show 2 * (28 / (a - 3 / 2)) = 56 / (a - 3 / 2) by ring,
      div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  simp only [transBlockErrW, transBlockErr]
  set Kz := C₀ + 1
  set BM := 4 * Kz + 36 * √Kz + 13
  set D := transFuelD a P c₀ Z δ C₀ Qinf ch εE
  set s := 9 * a * Z / (2 * P) + δ
  set W := 6 * (1 + Z) * Real.sqrt Crho
  set Rz := 2 * (3 * Real.sqrt Cplus + 2) * Real.exp (-(Z / 3)) * Real.sqrt (2 * Z)
  have hT1 : 0 ≤ 2 * Real.sqrt (2 * Z) * D + 9 * s * Crho := by positivity
  have hT2 : 0 ≤ 840 * BM ^ 3 * a * (Z + |c₀|) / P * (W + D) * 3 +
      1536 * ((D + 2 * (2 + Z) * Real.exp (-(Z / 2)) * Real.sqrt Cvv + s * Real.sqrt Cvv) * 3 +
        Real.sqrt Cvv * (6 * (4 * Kz + 2) * a * Z / P + δ)) := by positivity
  have hT3 : 0 ≤ 5 * Real.sqrt P * (2 * Real.exp a * εE) * (W + D) := by positivity
  have hT4 : 0 ≤ 15 * εE * P ^ 2 := by positivity
  have hT5a : 0 ≤ 5 * (3 * Kz + 4) * (3 * √Kz + 2) * a ^ 2 * Real.sqrt (2 * Z) := by positivity
  have hT5b : 0 ≤ 91 / 6 * Z * (W + D) / P := by positivity
  have hT5c : 0 ≤ Rz + D := by positivity
  have hT5 : 5 * (3 * Kz + 4) * (3 * √Kz + 2) * a ^ 2 * Real.sqrt (2 * Z) *
        (91 / 6 * Z * (W + D) / P + 40 / (a - 2) * (Rz + D)) ≤
      2 * (5 * (3 * Kz + 4) * (3 * √Kz + 2) * a ^ 2 * Real.sqrt (2 * Z) *
        (91 / 6 * Z * (W + D) / P + 28 / (a - 3 / 2) * (Rz + D))) := by
    have hmul : 91 / 6 * Z * (W + D) / P + 40 / (a - 2) * (Rz + D) ≤
        2 * (91 / 6 * Z * (W + D) / P + 28 / (a - 3 / 2) * (Rz + D)) := by
      have := mul_le_mul_of_nonneg_right hratio hT5c
      linarith
    have := mul_le_mul_of_nonneg_left hmul hT5a
    linarith
  linarith

/-- Family-scale error bound for `transBlockErrW + 2 * transTailErr`. -/
theorem trans_reduction_error_eventually_wide (C₀ c₀ C KZ : ℝ) (hC₀ : 0 ≤ C₀) (hKZ : 96 ≤ KZ)
    (hC : 0 ≤ C) :
    ∃ L₀ CN : ℝ, 1 ≤ L₀ ∧ 0 < CN ∧ ∀ a P ν ρi : ℝ, 0 < P → L₀ ≤ Real.log P → 9216 ≤ a →
      a ≤ 3 * Real.log P → Real.log P ≤ a → ν ∈ Icc (1 / 2 : ℝ) 1 → 0 ≤ ρi → ρi ≤ 20 * P →
      (21 ≤ KZ * Real.log P ∧ |c₀| + 1 ≤ KZ * Real.log P ∧ 8 * (KZ * Real.log P) ≤ P ∧
        8 * (4 * (C₀ + 1) + 2) * a * (KZ * Real.log P) ≤ P ∧ 18 * a * (KZ * Real.log P) ≤ P ∧
        3 * C * a ^ 6 / P ≤ 1 / 4 ∧ 2 * Real.exp a * (1 / P ^ 13) ≤ 1 ∧
        KZ * Real.log P + 1 ≤ P ∧ 1 ≤ P) ∧
      transBlockErrW a P c₀ (KZ * Real.log P) (3 * C * a ^ 6 / P) C₀ (1 / 2) (1 / 9) (1 / P ^ 13) +
        2 * transTailErr a ρi (ν * P ^ 2 * (1 / 2)) (1 / P ^ 12) (KZ * Real.log P - 1) ≤
        CN * a ^ 18 / P ∧
      CN * a ^ 18 / P ≤ 1 / a ^ 3 ∧
      CN * a ^ 18 / P ≤ 1 / (4 * (rankOneConst * (1 + 108 * (1 + C₀) ^ 2) + 1) * a ^ 2) := by
  obtain ⟨L₁, CN₁, hL₁1, hCN₁, herr⟩ := trans_reduction_error_eventually C₀ c₀ C KZ hC₀ hKZ hC
  set CN := 2 * CN₁ with hCNd
  have hCN0 : 0 < CN := by positivity
  set Kth : ℝ := 4 * (rankOneConst * (1 + 108 * (1 + C₀) ^ 2) + 1) with hKthd
  have hKth0 : 0 < Kth := by have := rankOneConst_pos; rw [hKthd]; positivity
  obtain ⟨L₂, hL₂⟩ := eventually_pow_le_exp_half 21 (c := CN * 3 ^ 21) (by positivity)
  obtain ⟨L₃, hL₃⟩ := eventually_pow_le_exp_half 20 (c := CN * Kth * 3 ^ 20) (by positivity)
  refine ⟨max L₁ (max L₂ L₃), CN, le_trans hL₁1 (le_max_left _ _), hCN0,
    fun a P ν ρi hP0 hL ha ha3 hLa hν hρ0 hρ => ?_⟩
  have hLL₁ : L₁ ≤ Real.log P := le_trans (le_max_left _ _) hL
  have hLL₂ : L₂ ≤ Real.log P := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hLL₃ : L₃ ≤ Real.log P := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  obtain ⟨hwin, hfin, -, -⟩ := herr a P ν ρi hP0 hLL₁ ha ha3 hLa hν hρ0 hρ
  have ha0 : 0 < a := by linarith only [ha]
  have hL0 : 0 ≤ Real.log P := by linarith only [hL₁1, hLL₁]
  have hPexp : P = Real.exp (Real.log P) := (Real.exp_log hP0).symm
  have hZ0 : 0 ≤ KZ * Real.log P := by linarith only [hwin.1]
  have htail0 : 0 ≤ transTailErr a ρi (ν * P ^ 2 * (1 / 2)) (1 / P ^ 12) (KZ * Real.log P - 1) := by
    unfold transTailErr tailErrG
    have hCrho0 := Crho_nonneg
    have hν0 : 0 ≤ ν := by linarith only [hν.1]
    positivity
  have hB2 := transBlockErrW_le_two_mul (c₀ := c₀) (Z := KZ * Real.log P) (δ := 3 * C * a ^ 6 / P)
    (Qinf := 1 / 2) (ch := 1 / 9) (εE := 1 / P ^ 13) (by linarith only [ha]) hP0 hZ0 (by positivity)
    hC₀ (by norm_num) (by norm_num) (by positivity)
  refine ⟨hwin, ?_, ?_, ?_⟩
  · rw [hCNd]
    have : transBlockErrW a P c₀ (KZ * Real.log P) (3 * C * a ^ 6 / P) C₀ (1 / 2) (1 / 9) (1 / P ^ 13) +
        2 * transTailErr a ρi (ν * P ^ 2 * (1 / 2)) (1 / P ^ 12) (KZ * Real.log P - 1) ≤
        2 * (transBlockErr a P c₀ (KZ * Real.log P) (3 * C * a ^ 6 / P) C₀ (1 / 2) (1 / 9) (1 / P ^ 13) +
          2 * transTailErr a ρi (ν * P ^ 2 * (1 / 2)) (1 / P ^ 12) (KZ * Real.log P - 1)) := by
      linarith only [hB2, htail0]
    have h2 : 2 * (CN₁ * a ^ 18 / P) = 2 * CN₁ * a ^ 18 / P := by ring
    linarith only [this, hfin, h2]
  · have h1 : CN * a ^ 21 ≤ CN * 3 ^ 21 * (Real.log P) ^ 21 := by
      have hpow : a ^ 21 ≤ (3 * Real.log P) ^ 21 := pow_le_pow_left₀ ha0.le ha3 21
      rw [mul_pow] at hpow
      have hmul := mul_le_mul_of_nonneg_left hpow hCN0.le
      linarith only [hmul]
    have h2 := hL₂ (Real.log P) hLL₂
    have h3 : Real.exp (Real.log P / 2) ≤ P :=
      (Real.exp_le_exp.mpr (by linarith only [hL0])).trans (Real.exp_log hP0).le
    have h4 : CN * a ^ 21 ≤ P := by linarith only [h1, h2, h3]
    rw [div_le_div_iff₀ hP0 (by positivity)]
    calc CN * a ^ 18 * a ^ 3 = CN * a ^ 21 := by ring
      _ ≤ P := h4
      _ = 1 * P := (one_mul P).symm
  · have h1 : CN * Kth * a ^ 20 ≤ CN * Kth * 3 ^ 20 * (Real.log P) ^ 20 := by
      have hpow : a ^ 20 ≤ (3 * Real.log P) ^ 20 := pow_le_pow_left₀ ha0.le ha3 20
      rw [mul_pow] at hpow
      have hmul := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ CN * Kth)
      linarith only [hmul]
    have h2 := hL₃ (Real.log P) hLL₃
    have h3 : Real.exp (Real.log P / 2) ≤ P :=
      (Real.exp_le_exp.mpr (by linarith only [hL0])).trans (Real.exp_log hP0).le
    have h4 : CN * Kth * a ^ 20 ≤ P := by linarith only [h1, h2, h3]
    rw [div_le_div_iff₀ hP0 (by positivity)]
    calc CN * a ^ 18 * (Kth * a ^ 2) = CN * Kth * a ^ 20 := by ring
      _ ≤ P := h4
      _ = 1 * P := (one_mul P).symm

/-- Per-`z` assembly helper for `transv4_family_wide_uniform`. -/
private lemma transv4_at_z_wide {a ν C₀ Ps Z δ CN ρi : ℝ}
    (ha : 0 < a) (ha9 : 9216 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hC₀ : 0 ≤ C₀)
    (hPs0 : 0 < Ps) (hP1 : 1 ≤ Ps) (hZ21 : 21 ≤ Z) (hc0Z : |innerC0| + 1 ≤ Z)
    (h8Z : 8 * Z ≤ Ps) (hLPw : 8 * (4 * (C₀ + 1) + 2) * a * Z ≤ Ps) (hτP : 18 * a * Z ≤ Ps)
    (hδ0 : 0 ≤ δ) (hδ14 : δ ≤ 1 / 4) (hεEa : 2 * Real.exp a * (1 / Ps ^ 13) ≤ 1)
    (Pr : CoupledProfile) (hPμ0 : Pr.μ ∈ Icc (0 : ℝ) 1)
    (hPEc : Continuous Pr.E) (hPFc : Continuous Pr.F)
    (hEb : ∀ x, Pr.E x ≤ ν * Ps ^ 2 * (1 / 2))
    (hq : ∀ η ∈ Icc (-Z) Z, |Pr.E (xof Ps innerC0 η) / (ν * Ps ^ 2) - innerQ η| ≤ δ * innerQ η)
    (hw : ∀ η ∈ Icc (-Z) Z,
      |Real.sqrt (ν⁻¹ * Pr.F (xof Ps innerC0 η)) / Ps - uVec η| ≤ δ * uVec η)
    (hmass : ∀ η ∈ Icc 20 (Z + 1), 1 / 9 ≤ Pr.E (xof Ps innerC0 η) / (ν * Ps ^ 2))
    (hcold : ∀ x ∈ Icc 0 (xof Ps innerC0 (-Z)), Pr.E x ≤ 1 / Ps ^ 13)
    (hρ : ∀ x, 0 < x → Real.sqrt (ν⁻¹ * Pr.F x) ≤ ρi)
    (hTi : IntegrableOn (fun x => ν⁻¹ * Pr.F x) (Ioi 0 ∩ tailSet Ps innerC0 (Z - 1)))
    (hT : ∫ x in Ioi 0 ∩ tailSet Ps innerC0 (Z - 1), ν⁻¹ * Pr.F x ≤ 1 / Ps ^ 12)
    {Γ Φ : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2.le Pr.Vm)
      (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) Φ)
    (hfin : transBlockErrW a Ps innerC0 Z δ C₀ (1 / 2) (1 / 9) (1 / Ps ^ 13) +
        2 * transTailErr a ρi (ν * Ps ^ 2 * (1 / 2)) (1 / Ps ^ 12) (Z - 1) ≤ CN * a ^ 18 / Ps)
    (hth : CN * a ^ 18 / Ps ≤ 1 / (4 * (rankOneConst * (1 + 108 * (1 + C₀) ^ 2) + 1) * a ^ 2))
    {z : ℂ} (hzre : -(a / 4) ≤ z.re) (hM : 248832 * a ≤ (1 - ν) * ‖z - (a : ℂ)‖)
    (hCz : ‖z - (a : ℂ)‖ ≤ C₀ * a ^ 2) :
    z ∈ nonEig (ouGenLin ha) ∧
    z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) ∧
    ‖conjU (gaugeU (a := a) (c₀ := innerC0) hPs0).symm
        (schurOp (Pr.Sr (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) Pr.ME (Γ z) (Φ z)) -
      thresholdOp - cOut a ν Pr.μ z • (innerSL ℂ vL).smulRight uL‖ ≤ CN * a ^ 18 / Ps ∧
    IsUnit (1 - conjU (gaugeU (a := a) (c₀ := innerC0) hPs0).symm
      (schurOp (Pr.Sr (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) Pr.ME (Γ z) (Φ z))) ∧
    IsUnit (1 - schurOp (Pr.Sr (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) Pr.ME (Γ z) (Φ z)) ∧
    ‖Ring.inverse (1 - conjU (gaugeU (a := a) (c₀ := innerC0) hPs0).symm
      (schurOp (Pr.Sr (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) Pr.ME (Γ z) (Φ z)))‖ ≤
      (218 * rankOneConst / (1 - ν)) * ((a ^ 2 + ‖z - (a : ℂ)‖) ^ 2 / ‖z - (a : ℂ)‖ ^ 2) ∧
    (218 * rankOneConst / (1 - ν)) * ((a ^ 2 + ‖z - (a : ℂ)‖) ^ 2 / ‖z - (a : ℂ)‖ ^ 2) ≤
      (218 * rankOneConst / (1 - ν)) * a ^ 2 ∧
    ‖Ring.inverse (1 - conjU (gaugeU (a := a) (c₀ := innerC0) hPs0).symm
      (schurOp (Pr.Sr (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) Pr.ME (Γ z) (Φ z)))‖ ≤
      2 * rankOneConst * (1 + 108 * (1 + C₀) ^ 2) * a ^ 2 := by
  have hre' : -((1 / 4 : ℝ) * a) ≤ z.re := by linarith only [hzre]
  obtain ⟨-, -, -, -, -, -, -, h4c, -, -⟩ :=
    trans_region_facts_wide (by linarith only [ha9]) hν1 hν2 (by norm_num) (by norm_num) hC₀
      hre' hM hCz
  have hzΓ : z ∈ nonEig (ouGenLin ha) :=
    mem_nonEig_ouGenLin_wide ha ⟨1 / 4, by norm_num, hre', h4c⟩
  have hVμ : ∀ x, Pr.Vm.f x ≤ Pr.μ := fun x => by
    show Pr.μ - Pr.E x ≤ Pr.μ; linarith only [Pr.hE0 x]
  have hzΦ : z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) :=
    mem_nonEig_commonLin_trans ha hν1 hν2.le Pr.Vm hVμ (by linarith only [ha9, hPμ0.2])
      (by norm_num) hre' h4c
  have B : TransBlockHypW a ν Pr.μ Ps innerC0 Z δ C₀ (1 / 2) (1 / 9) (1 / Ps ^ 13) z Pr.E Pr.F :=
    ⟨ha9, hC₀, hν1, hν2, hPμ0.1, hPμ0.2, hzre, hM, hCz, hP1, hZ21, hc0Z, h8Z, hLPw, hτP,
      hδ0, hδ14, hPEc, Pr.hE0, by norm_num, hEb, hPFc, Pr.hF0, hq, hw, by norm_num, hmass,
      by positivity, hεEa, hcold⟩
  have hred : ‖conjU (gaugeU (a := a) (c₀ := innerC0) hPs0).symm
        (schurOp (Pr.Sr (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) Pr.ME (Γ z) (Φ z)) -
      thresholdOp - cOut a ν Pr.μ z • (innerSL ℂ vL).smulRight uL‖ ≤ CN * a ^ 18 / Ps :=
    (trans_opnorm_wide Pr ha hν1 hν2 HΓ HΦ B (Z₁ := Z - 1) (by linarith only [hZ21])
      (le_of_eq (sub_add_cancel Z 1)) hρ hTi hT).trans hfin
  have hred_th := hred.trans hth
  obtain ⟨huŠ, hinv1, hinv2, hinv3⟩ :=
    trans_inverse_at_wide (by linarith only [ha9]) hν1 hν2 hPμ0.1 hPμ0.2 hC₀ hzre hM hCz _ hred_th
  obtain ⟨huS, -, -⟩ :=
    trans_inverse_schur_at_wide hPs0 (by linarith only [ha9]) hν1 hν2 hPμ0.1 hPμ0.2 hC₀ hzre hM hCz
      _ hred_th
  exact ⟨hzΓ, hzΦ, hred, huŠ, huS, hinv1, hinv2, hinv3⟩

set_option maxHeartbeats 2000000 in
/-- **Theorem `transv4:theorem` for the constructed family, uniform in `ν ∈ [1/2, 1)` on the full
paper strip `Re z ≥ -(a/4)`**: for any `ColdFamily K K'` and `0 < C₀`, there exist `β₀, C_N, K_inv`
such that for all `β ≥ β₀` and every `ν ∈ [1/2, 1)`, at `mZero K K' β ν` with maximum scale `P_s`,
throughout `Re z ≥ -(a/4)`, `248832 a ≤ (1 - ν)|z - a|`, `|z - a| ≤ C₀ a²`:
* `z ∈ nonEig` for both scalar operators;
* (`transv4:reduction`) `‖Š_z - S₀ - c_out(z)(v ⊗ u)‖ ≤ C_N a¹⁸ / P_s ≤ a⁻³`;
* (`transv4:inverse`) `I - Š_z` (and `I - S_z`) is invertible with
  `‖(I - Š_z)⁻¹‖ ≤ (218 K_rk / (1 - ν)) · (a² + |z - a|)² / |z - a|² ≤ (218 K_rk / (1 - ν)) a²`
  and uniformly in `ν ∈ [1/2, 1)` also `‖(I - Š_z)⁻¹‖ ≤ K_inv a²`. -/
theorem transv4_family_wide_uniform {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') {C₀ : ℝ}
    (hC₀ : 0 < C₀) :
    ∃ β₀ CN Kinv : ℝ, 0 < CN ∧ 0 < Kinv ∧ ∀ β ≥ β₀, ∀ (ν : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1),
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile)
        (Γ Φ : ℂ → Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))
        (Ps : ℝ) (hPs : 0 < Ps),
        P.E = profE K K' β ν (mZero K K' β ν) ∧
        P.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
        P.μ ∈ Icc (0 : ℝ) 1 ∧
        (∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ ∧
        IsResolventOn (commonLin ha hν1 hν2.le P.Vm)
          (nonEig (commonLin ha hν1 hν2.le P.Vm)) Φ ∧
        (∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν (mZero K K' β ν) ξ ≤
            asmW K K' β ν (mZero K K' β ν) ξm) ∧ Ps = asmP K K' β ν (mZero K K' β ν) ξm) ∧
        CN * (mZero K K' β ν).2.2.2.1 ^ 18 / Ps ≤ 1 / (mZero K K' β ν).2.2.2.1 ^ 3 ∧
        ∀ z : ℂ, -((mZero K K' β ν).2.2.2.1 / 4) ≤ z.re →
          248832 * (mZero K K' β ν).2.2.2.1 ≤ (1 - ν) * ‖z - ((mZero K K' β ν).2.2.2.1 : ℂ)‖ →
          ‖z - ((mZero K K' β ν).2.2.2.1 : ℂ)‖ ≤ C₀ * (mZero K K' β ν).2.2.2.1 ^ 2 →
          z ∈ nonEig (ouGenLin ha) ∧
          z ∈ nonEig (commonLin ha hν1 hν2.le P.Vm) ∧
          ‖conjU (gaugeU (a := (mZero K K' β ν).2.2.2.1) (c₀ := innerC0) hPs).symm
              (schurOp (P.Sr (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) P.ME (Γ z) (Φ z)) -
            thresholdOp - cOut (mZero K K' β ν).2.2.2.1 ν P.μ z •
              (innerSL ℂ vL).smulRight uL‖ ≤ CN * (mZero K K' β ν).2.2.2.1 ^ 18 / Ps ∧
          IsUnit (1 - conjU (gaugeU (a := (mZero K K' β ν).2.2.2.1) (c₀ := innerC0) hPs).symm
            (schurOp (P.Sr (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) P.ME (Γ z) (Φ z))) ∧
          IsUnit (1 - schurOp (P.Sr (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) P.ME (Γ z) (Φ z)) ∧
          ‖Ring.inverse (1 - conjU (gaugeU (a := (mZero K K' β ν).2.2.2.1) (c₀ := innerC0) hPs).symm
            (schurOp (P.Sr (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) P.ME (Γ z) (Φ z)))‖ ≤
            (218 * rankOneConst / (1 - ν)) *
              (((mZero K K' β ν).2.2.2.1 ^ 2 + ‖z - ((mZero K K' β ν).2.2.2.1 : ℂ)‖) ^ 2 /
                ‖z - ((mZero K K' β ν).2.2.2.1 : ℂ)‖ ^ 2) ∧
          (218 * rankOneConst / (1 - ν)) *
              (((mZero K K' β ν).2.2.2.1 ^ 2 + ‖z - ((mZero K K' β ν).2.2.2.1 : ℂ)‖) ^ 2 /
                ‖z - ((mZero K K' β ν).2.2.2.1 : ℂ)‖ ^ 2) ≤
            (218 * rankOneConst / (1 - ν)) * (mZero K K' β ν).2.2.2.1 ^ 2 ∧
          ‖Ring.inverse (1 - conjU (gaugeU (a := (mZero K K' β ν).2.2.2.1) (c₀ := innerC0) hPs).symm
            (schurOp (P.Sr (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) P.ME (Γ z) (Φ z)))‖ ≤
            Kinv * (mZero K K' β ν).2.2.2.1 ^ 2 := by
  obtain ⟨KN, hKN0, hdata⟩ := family_scale_data hF 13 (by norm_num)
  obtain ⟨C, hC, β₁, hdat⟩ := hdata (KN + 96) (by linarith only [hKN0])
  obtain ⟨β₂, hcp⟩ := coupledProfile_family hF
  obtain ⟨β₃, hmu⟩ := family_a_mu_large hF 9216 one_pos
  obtain ⟨β₄, hscale⟩ := asm_scale hF
  obtain ⟨L₀, CN, hL₀1, hCN0, herr⟩ :=
    trans_reduction_error_eventually_wide C₀ innerC0 C (KN + 96) hC₀.le
      (by linarith only [hKN0]) hC.le
  refine ⟨max (max β₁ β₂) (max (max β₃ β₄) (Real.exp L₀)), CN,
    2 * rankOneConst * (1 + 108 * (1 + C₀) ^ 2), hCN0,
    by have := rankOneConst_pos; positivity,
    fun β hβ ν hν1 hν2 => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨hβ₁, hβ₂⟩, ⟨hβ₃, hβ₄⟩, hβe⟩ := hβ
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hβ0 : 0 < β := lt_of_lt_of_le (Real.exp_pos _) hβe
  have hlL₀ : L₀ ≤ Real.log β := by rw [Real.le_log_iff_exp_le hβ0]; exact hβe
  obtain ⟨ξm, hξm, hmax, hbox, hGt, Fa, hPs0, hβP, _ha5, _hla, ha3, hPstar, hrel, hhot, hc0, htail,
    hcold⟩ := hdat β hβ₁ ν hνI
  obtain ⟨Pr, hPE, -, hPμ, hPF, hPEc, hPFc, hPFb⟩ := hcp β hβ₂ ν hνI
  obtain ⟨ha9, hμpos, hμ1⟩ := hmu β hβ₃ ν hνI
  obtain ⟨-, ξm', hξm', hmax', -, hratio⟩ := hscale β hβ₄ ν hνI _ hbox hGt
  have ha : 0 < (mZero K K' β ν).2.2.2.1 := by linarith only [ha9]
  have hPμ0 : Pr.μ ∈ Icc (0 : ℝ) 1 := by rw [hPμ]; exact ⟨hμpos.le, hμ1⟩
  obtain ⟨Γ, HΓ, -, -, -⟩ := thermal_resolvent_family ha
  obtain ⟨Φ, HΦ, -, -, -⟩ := fuel_resolvent_family ha hν1 hν2.le Pr.Vm
  set Ps := asmP K K' β ν (mZero K K' β ν) ξm with hPsdef
  set Z := (KN + 96) * Real.log Ps with hZdef
  have hPs' : asmP K K' β ν (mZero K K' β ν) ξm' = Ps := by
    have h1 := hmax ξm' hξm'
    have h2 := hmax' ξm hξm
    simp only [hPsdef, asmP]
    rw [le_antisymm h1 h2]
  have hcz : 1 ≤ cutZ β := by unfold cutZ; have := Fa.hlog; linarith only [this]
  have hcz5 : 1 ≤ cutZ β ^ 5 := one_le_pow₀ hcz
  have hεs : 10 ^ 28 * asmEps K K' β ν ≤ 1 := by
    have hsmallF := Fa.hsmall; have hε0 := Fa.hε0
    have h1 : 10 ^ 25 * asmEps K K' β ν * 1 ≤ 10 ^ 25 * asmEps K K' β ν * cutZ β ^ 5 :=
      mul_le_mul_of_nonneg_left hcz5 (by positivity)
    linarith only [hsmallF, h1]
  have hPup : Ps ≤ 2 * Pstar (mZero K K' β ν).2.2.2.1 := by
    rw [hPs'] at hratio
    have hPb := Fa.Pb_pos
    have h1 := (abs_le.mp (hratio.trans hεs)).2
    rw [div_sub_one hPb.ne', div_le_iff₀ hPb] at h1
    linarith only [h1]
  have hlogPa : Real.log Ps ≤ (mZero K K' β ν).2.2.2.1 := by
    obtain ⟨-, hPhi⟩ := Pstar_bounds (show (1 : ℝ) ≤ (mZero K K' β ν).2.2.2.1 by linarith only [ha9])
    exact log_le_of_le_sqrt_exp (by linarith only [ha9]) hPs0 (by linarith only [hPup, hPhi])
  have hlogP : Real.log β ≤ Real.log Ps := Real.log_le_log hβ0 hβP
  have hLP : L₀ ≤ Real.log Ps := le_trans hlL₀ hlogP
  have hPstar0 : 0 ≤ Pstar (mZero K K' β ν).2.2.2.1 := Fa.Pb_pos.le
  obtain ⟨hwin, hfin, hsmall, hth⟩ := herr (mZero K K' β ν).2.2.2.1 Ps ν
    (10 * Pstar (mZero K K' β ν).2.2.2.1) hPs0 hLP ha9 ha3 hlogPa hνI
    (by positivity) (by linarith only [hPstar])
  obtain ⟨hZ21, hc0Z, h8Z, hLPw, hτP, hδ14, hεEa, hZ1P, hP1⟩ := hwin
  rw [← hZdef] at hZ21 hc0Z h8Z hLPw hτP hZ1P hfin
  have hlog1 : 1 ≤ Real.log Ps := le_trans hL₀1 hLP
  have hKNZ : KN * Real.log Ps ≤ Z - 1 := by rw [hZdef]; nlinarith only [hlog1]
  have hFR : ∀ x, 0 < x → Pr.F x = asmR K K' β ν (mZero K K' β ν) x := fun x hx0 => by
    rw [hPF]; unfold profE asmR; rw [max_eq_left hx0.le]
  obtain ⟨hTi, hT⟩ := family_tail_mass Fa hPs0 hKNZ (by positivity) hc0 htail hFR
  have hxc : 1 / 2 ≤ xof Ps innerC0 (-Z) := by
    unfold xof
    have h1 : -(1 / 2 : ℝ) ≤ (-Z - innerC0) / Ps := by
      have habs := le_abs_self innerC0
      rw [le_div_iff₀ hPs0]; linarith only [h8Z, hc0Z, habs, hPs0]
    linarith only [h1]
  have hx : ∀ η ∈ Icc (-Z) Z, 0 ≤ xof Ps innerC0 η := fun η hη => by
    have h1 : xof Ps innerC0 (-Z) ≤ xof Ps innerC0 η := by
      unfold xof
      have h2 := div_le_div_of_nonneg_right
        (show -Z - innerC0 ≤ η - innerC0 by linarith only [hη.1]) hPs0.le
      linarith only [h2]
    linarith only [hxc, h1]
  have hrel' : ∀ η ∈ Icc (-Z) Z,
      |momQ K K' β ν (mZero K K' β ν) Ps η / innerQ η - 1| ≤
        C * (mZero K K' β ν).2.2.2.1 ^ 6 / Ps ∧
      |momF K K' β ν (mZero K K' β ν) Ps η / innerTheta η - 1| ≤
        C * (mZero K K' β ν).2.2.2.1 ^ 6 / Ps :=
    fun η hη => hrel η (abs_le.mpr ⟨hη.1, hη.2⟩)
  have h3e : 3 * C * (mZero K K' β ν).2.2.2.1 ^ 6 / Ps =
      3 * (C * (mZero K K' β ν).2.2.2.1 ^ 6 / Ps) := by ring
  have hε0' : 0 ≤ C * (mZero K K' β ν).2.2.2.1 ^ 6 / Ps := by positivity
  have hε1 : C * (mZero K K' β ν).2.2.2.1 ^ 6 / Ps ≤ 1 := by linarith only [hδ14, h3e, hε0']
  have hεδ : 3 * (C * (mZero K K' β ν).2.2.2.1 ^ 6 / Ps) ≤
      3 * C * (mZero K K' β ν).2.2.2.1 ^ 6 / Ps := le_of_eq h3e.symm
  have hεδ1 : C * (mZero K K' β ν).2.2.2.1 ^ 6 / Ps ≤
      3 * C * (mZero K K' β ν).2.2.2.1 ^ 6 / Ps := by linarith only [hε0', h3e]
  have hρ : ∀ x, 0 < x → Real.sqrt (ν⁻¹ * Pr.F x) ≤ 10 * Pstar (mZero K K' β ν).2.2.2.1 :=
    fun x _ => family_hρ hν0 hPstar0 hPFb x
  have hcoldε : Real.exp (-((13 : ℝ) * Real.log Ps)) ≤ 1 / Ps ^ 13 := by
    rw [one_div_pow_eq_exp hPs0 13]; push_cast; exact le_rfl
  have hEb' : ∀ x, Pr.E x ≤ ν * Ps ^ 2 * (1 / 2) := fun x => by
    rw [hPE]; exact family_hEb hν0 hmax x
  have hq' : ∀ η ∈ Icc (-Z) Z, |Pr.E (xof Ps innerC0 η) / (ν * Ps ^ 2) - innerQ η| ≤
      (3 * C * (mZero K K' β ν).2.2.2.1 ^ 6 / Ps) * innerQ η := by
    rw [hPE]; exact family_hq hx (fun η hη => (hrel' η hη).1) hεδ1
  have hw' : ∀ η ∈ Icc (-Z) Z, |Real.sqrt (ν⁻¹ * Pr.F (xof Ps innerC0 η)) / Ps - uVec η| ≤
      (3 * C * (mZero K K' β ν).2.2.2.1 ^ 6 / Ps) * uVec η :=
    family_hw Fa hν0 hPs0 hx hrel' hε1 hεδ hPF
  have hmass' : ∀ η ∈ Icc 20 (Z + 1), 1 / 9 ≤ Pr.E (xof Ps innerC0 η) / (ν * Ps ^ 2) := by
    rw [hPE]; exact family_hmass hPs0 (by linarith only [hxc]) (by positivity) hZ1P hhot
  have hcold' : ∀ x ∈ Icc 0 (xof Ps innerC0 (-Z)), Pr.E x ≤ 1 / Ps ^ 13 := by
    rw [hPE]; exact family_hcold hPs0 (by linarith only [hKNZ]) hcold hcoldε
  exact ⟨ha, Pr, Γ, Φ, Ps, hPs0, hPE, hPμ, hPμ0, hPF, HΓ, HΦ, ⟨ξm, hξm, hmax, rfl⟩,
    hsmall, fun z hzre hM hCz =>
      transv4_at_z_wide ha ha9 hν1 hν2 hC₀.le hPs0 hP1 hZ21 hc0Z h8Z hLPw hτP
        (by positivity) hδ14 hεEa Pr hPμ0 hPEc hPFc hEb' hq' hw' hmass' hcold'
        hρ hTi hT HΓ HΦ hfin hth hzre hM hCz⟩

/-- **Theorem `transv4:theorem` for the constructed family on the full strip `Re z ≥ -(a/4)`**
(fixed `ν ∈ [1/2, 1)`, covering every `c_strip ∈ (0, 1/4]`):
for `β ≥ β₀`, on `Re z ≥ -(a/4)`, `M a ≤ |z - a| ≤ C₀ a²` (`M = 248832 / (1 - ν)`):
* `z ∈ nonEig` for both scalar operators;
* (`transv4:reduction`) `‖Š_z - S₀ - c_out(z) w⟨ϑw, ·⟩‖ ≤ C_N a¹⁸ / P_s ≤ a⁻³`;
* (`transv4:inverse`) `I - Š_z` (and `I - S_z`) is invertible with
  `‖(I - Š_z)⁻¹‖ ≤ C · (a² + |z - a|)² / |z - a|² ≤ C · a²`. -/
theorem transv4_family_wide {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') {ν C₀ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hC₀ : 0 < C₀) :
    ∃ M β₀ CN Cinv : ℝ, 0 < M ∧ 0 < CN ∧ 0 < Cinv ∧ ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile)
        (Γ Φ : ℂ → Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))
        (Ps : ℝ) (hPs : 0 < Ps),
        P.E = profE K K' β ν (mZero K K' β ν) ∧
        P.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
        P.μ ∈ Icc (0 : ℝ) 1 ∧
        (∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ ∧
        IsResolventOn (commonLin ha hν1 hν2.le P.Vm)
          (nonEig (commonLin ha hν1 hν2.le P.Vm)) Φ ∧
        (∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν (mZero K K' β ν) ξ ≤
            asmW K K' β ν (mZero K K' β ν) ξm) ∧ Ps = asmP K K' β ν (mZero K K' β ν) ξm) ∧
        CN * (mZero K K' β ν).2.2.2.1 ^ 18 / Ps ≤ 1 / (mZero K K' β ν).2.2.2.1 ^ 3 ∧
        ∀ z : ℂ, -((mZero K K' β ν).2.2.2.1 / 4) ≤ z.re →
          M * (mZero K K' β ν).2.2.2.1 ≤ ‖z - ((mZero K K' β ν).2.2.2.1 : ℂ)‖ →
          ‖z - ((mZero K K' β ν).2.2.2.1 : ℂ)‖ ≤ C₀ * (mZero K K' β ν).2.2.2.1 ^ 2 →
          z ∈ nonEig (ouGenLin ha) ∧
          z ∈ nonEig (commonLin ha hν1 hν2.le P.Vm) ∧
          ‖conjU (gaugeU (a := (mZero K K' β ν).2.2.2.1) (c₀ := innerC0) hPs).symm
              (schurOp (P.Sr (ν := ν) (by linarith)) P.ME (Γ z) (Φ z)) -
            thresholdOp - cOut (mZero K K' β ν).2.2.2.1 ν P.μ z •
              (innerSL ℂ vL).smulRight uL‖ ≤ CN * (mZero K K' β ν).2.2.2.1 ^ 18 / Ps ∧
          IsUnit (1 - conjU (gaugeU (a := (mZero K K' β ν).2.2.2.1) (c₀ := innerC0) hPs).symm
            (schurOp (P.Sr (ν := ν) (by linarith)) P.ME (Γ z) (Φ z))) ∧
          IsUnit (1 - schurOp (P.Sr (ν := ν) (by linarith)) P.ME (Γ z) (Φ z)) ∧
          ‖Ring.inverse (1 - conjU (gaugeU (a := (mZero K K' β ν).2.2.2.1) (c₀ := innerC0) hPs).symm
            (schurOp (P.Sr (ν := ν) (by linarith)) P.ME (Γ z) (Φ z)))‖ ≤
            Cinv * (((mZero K K' β ν).2.2.2.1 ^ 2 + ‖z - ((mZero K K' β ν).2.2.2.1 : ℂ)‖) ^ 2 /
              ‖z - ((mZero K K' β ν).2.2.2.1 : ℂ)‖ ^ 2) ∧
          Cinv * (((mZero K K' β ν).2.2.2.1 ^ 2 + ‖z - ((mZero K K' β ν).2.2.2.1 : ℂ)‖) ^ 2 /
              ‖z - ((mZero K K' β ν).2.2.2.1 : ℂ)‖ ^ 2) ≤
            Cinv * (mZero K K' β ν).2.2.2.1 ^ 2 := by
  have h1ν : 0 < 1 - ν := by linarith
  obtain ⟨β₀, CN, _Kinv, hCN0, -, hfam⟩ := transv4_family_wide_uniform hF hC₀
  refine ⟨248832 / (1 - ν), β₀, CN, 218 * rankOneConst / (1 - ν), by positivity, hCN0,
    by have := rankOneConst_pos; positivity, fun β hβ => ?_⟩
  obtain ⟨ha, Pr, Γ, Φ, Ps, hPs0, hPE, hPμ, hPμ0, hPF, HΓ, HΦ, hξ, hsmall, hz⟩ :=
    hfam β hβ ν hν1 hν2
  refine ⟨ha, Pr, Γ, Φ, Ps, hPs0, hPE, hPμ, hPμ0, hPF, HΓ, HΦ, hξ, hsmall,
    fun z hzre hM hC => ?_⟩
  have hM' : 248832 * (mZero K K' β ν).2.2.2.1 ≤
      (1 - ν) * ‖z - ((mZero K K' β ν).2.2.2.1 : ℂ)‖ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ h1ν] at hM; linarith
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := hz z hzre hM' hC
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- Explicit strip-width specialization of **Theorem `transv4:theorem`** for any fixed
`ν ∈ [1/2, 1)`, `c_strip ∈ (0, 1/4]`, and `C₀ > 0`. -/
theorem transv4_family_strip {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') {ν cstrip C₀ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (_hcs0 : 0 < cstrip) (hcs : cstrip ≤ 1 / 4) (hC₀ : 0 < C₀) :
    ∃ M β₀ CN Cinv : ℝ, 0 < M ∧ 0 < CN ∧ 0 < Cinv ∧ ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile)
        (Γ Φ : ℂ → Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))
        (Ps : ℝ) (hPs : 0 < Ps),
        P.E = profE K K' β ν (mZero K K' β ν) ∧
        P.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
        P.μ ∈ Icc (0 : ℝ) 1 ∧
        (∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ ∧
        IsResolventOn (commonLin ha hν1 hν2.le P.Vm)
          (nonEig (commonLin ha hν1 hν2.le P.Vm)) Φ ∧
        (∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν (mZero K K' β ν) ξ ≤
            asmW K K' β ν (mZero K K' β ν) ξm) ∧ Ps = asmP K K' β ν (mZero K K' β ν) ξm) ∧
        CN * (mZero K K' β ν).2.2.2.1 ^ 18 / Ps ≤ 1 / (mZero K K' β ν).2.2.2.1 ^ 3 ∧
        ∀ z : ℂ, -(cstrip * (mZero K K' β ν).2.2.2.1) ≤ z.re →
          M * (mZero K K' β ν).2.2.2.1 ≤ ‖z - ((mZero K K' β ν).2.2.2.1 : ℂ)‖ →
          ‖z - ((mZero K K' β ν).2.2.2.1 : ℂ)‖ ≤ C₀ * (mZero K K' β ν).2.2.2.1 ^ 2 →
          z ∈ nonEig (ouGenLin ha) ∧
          z ∈ nonEig (commonLin ha hν1 hν2.le P.Vm) ∧
          ‖conjU (gaugeU (a := (mZero K K' β ν).2.2.2.1) (c₀ := innerC0) hPs).symm
              (schurOp (P.Sr (ν := ν) (by linarith)) P.ME (Γ z) (Φ z)) -
            thresholdOp - cOut (mZero K K' β ν).2.2.2.1 ν P.μ z •
              (innerSL ℂ vL).smulRight uL‖ ≤ CN * (mZero K K' β ν).2.2.2.1 ^ 18 / Ps ∧
          IsUnit (1 - conjU (gaugeU (a := (mZero K K' β ν).2.2.2.1) (c₀ := innerC0) hPs).symm
            (schurOp (P.Sr (ν := ν) (by linarith)) P.ME (Γ z) (Φ z))) ∧
          IsUnit (1 - schurOp (P.Sr (ν := ν) (by linarith)) P.ME (Γ z) (Φ z)) ∧
          ‖Ring.inverse (1 - conjU (gaugeU (a := (mZero K K' β ν).2.2.2.1) (c₀ := innerC0) hPs).symm
            (schurOp (P.Sr (ν := ν) (by linarith)) P.ME (Γ z) (Φ z)))‖ ≤
            Cinv * (((mZero K K' β ν).2.2.2.1 ^ 2 + ‖z - ((mZero K K' β ν).2.2.2.1 : ℂ)‖) ^ 2 /
              ‖z - ((mZero K K' β ν).2.2.2.1 : ℂ)‖ ^ 2) ∧
          Cinv * (((mZero K K' β ν).2.2.2.1 ^ 2 + ‖z - ((mZero K K' β ν).2.2.2.1 : ℂ)‖) ^ 2 /
              ‖z - ((mZero K K' β ν).2.2.2.1 : ℂ)‖ ^ 2) ≤
            Cinv * (mZero K K' β ν).2.2.2.1 ^ 2 := by
  obtain ⟨M, β₀, CN, Cinv, hM, hCN, hCinv, hfam⟩ := transv4_family_wide hF hν1 hν2 hC₀
  refine ⟨M, β₀, CN, Cinv, hM, hCN, hCinv, fun β hβ => ?_⟩
  obtain ⟨ha, Pr, Γ, Φ, Ps, hPs0, hPE, hPμ, hPμ0, hPF, HΓ, HΦ, hξ, hsmall, hz⟩ := hfam β hβ
  refine ⟨ha, Pr, Γ, Φ, Ps, hPs0, hPE, hPμ, hPμ0, hPF, HΓ, HΦ, hξ, hsmall,
    fun z hzre hMz hCz => hz z ?_ hMz hCz⟩
  have h1 : cstrip * (mZero K K' β ν).2.2.2.1 ≤ (mZero K K' β ν).2.2.2.1 / 4 := by
    have := mul_le_mul_of_nonneg_right hcs ha.le
    linarith
  linarith

end TransFamilyWide

end ThermoBlowup.TransRedW
