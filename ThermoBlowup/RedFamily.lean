/-
Copyright (c) 2026. All rights reserved.

# The low-annulus reduction for the constructed family

For the constructed family the hypotheses of `red_opnorm_L1` hold on the frame region
`Ω = B(3/4, 1/2)` with `P = P(β)` the maximum scale, `c₀ = c₀` the inner center, a window
`Z = K_Z log P` and the cold suppression `ε_E = P^{-N}`, and the error is `O(P^{-1/2}polylog P)`,
so `lowv4:reduction` holds with error `≤ a⁻³` for all large `β`, and Theorem `lowv4:theorem`
holds unconditionally on `Ω`.

* `fuel_adjoint_point`: the adjoint point bound of `Φ_z` from the pole decomposition
  `Φ_z = z⁻¹P_f + R_m(z)` and the kernel columns (`fuel_kernel_col`).
-/
import ThermoBlowup.RedTailsL1

open MeasureTheory Set Filter Topology Complex Metric
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup

section FuelAdjointPoint

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

lemma norm_le_one_add_pow_four (t : ℝ) (ht : 0 ≤ t) : t ≤ 1 + t ^ 4 := by
  by_cases h : t ≤ 1
  · nlinarith [pow_nonneg ht 4]
  · push_neg at h
    have h2 : t ≤ t ^ 4 := by
      calc t = t * 1 * 1 * 1 := by ring
        _ ≤ t * t * t * t := by gcongr
        _ = t ^ 4 := by ring
    linarith

/-- **The pole decomposition of the fuel resolvent family**: `Φ_z = z⁻¹P_f + R_m(z)`. -/
theorem fuel_resolvent_eq {ν : ℝ} {hν1 : 1 / 2 ≤ ν} {hν2 : ν ≤ 1} {ha : 0 < a} {V : ℝ → ℝ}
    {hV : Measurable V} {K : ℝ} {hK0 : 0 ≤ K} {hK : ∀ x, |V x| ≤ K} {μ : ℝ} {F : ouDomain ha}
    {hvec : 𝓗} (H : CommonHyp ha hν1 hν2 V hV hK0 hK μ F hvec) (Vm : Mult) (hVm : Vm.f = V)
    {Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΦ : IsResolventOn (commonLin ha hν1 hν2 Vm) (nonEig (commonLin ha hν1 hν2 Vm)) Φ)
    {z : ℂ} (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2 Vm)) (hz0 : z ≠ 0) (hz : -(a / 16) ≤ z.re) :
    Φ z = z⁻¹ • commonProj hvec (F : 𝓗) + H.regRes z hz := by
  subst hVm
  obtain ⟨-, -, h3, -, -⟩ := H.conclusions
  ext1 g
  obtain ⟨-, -, huniq⟩ := h3 z hz0 hz g
  have hsol := HΦ.right z hzΦ g
  have e := huniq ⟨Φ z g, HΦ.mem z hzΦ g⟩ hsol
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ← H.Rm_eq z hz]
  exact e

/-- **The adjoint point bound of the fuel resolvent**: for `z ≠ 0`, `Re z ≥ -a/16`, `Φ_z*g` lies
in the form domain and `|√m(y)(Φ_z*g)^(y)| ≤ C_f‖g‖` with
`C_f = (1 + 5a‖P_f‖⁴/|z|⁴) + (1 + 116352‖I - P_f‖⁴/(a + |z|)³)`. -/
theorem fuel_adjoint_point {ν : ℝ} {hν1 : 1 / 2 ≤ ν} {hν2 : ν ≤ 1} {ha : 0 < a} {V : ℝ → ℝ}
    {hV : Measurable V} {K : ℝ} {hK0 : 0 ≤ K} {hK : ∀ x, |V x| ≤ K} {μ : ℝ} {F : ouDomain ha}
    {hvec : 𝓗} (H : CommonHyp ha hν1 hν2 V hV hK0 hK μ F hvec) (Vm : Mult) (hVm : Vm.f = V)
    {Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΦ : IsResolventOn (commonLin ha hν1 hν2 Vm) (nonEig (commonLin ha hν1 hν2 Vm)) Φ)
    {z : ℂ} (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2 Vm)) (hz0 : z ≠ 0) (hz : -(a / 16) ≤ z.re) :
    ∀ g, ContinuousLinearMap.adjoint (Φ z) g ∈ formDomain ha ∧
      ∀ y, 0 ≤ y → ‖conjRep ha (ContinuousLinearMap.adjoint (Φ z) g) y‖ ≤
        ((1 + 5 * a * ‖commonProj hvec (F : 𝓗)‖ ^ 4 / ‖z‖ ^ 4) +
          (1 + 116352 * ‖ContinuousLinearMap.id ℂ 𝓗 - commonProj hvec (F : 𝓗)‖ ^ 4 /
            (a + ‖z‖) ^ 3)) * ‖g‖ := by
  rw [fuel_resolvent_eq H Vm hVm HΦ hzΦ hz0 hz]
  intro g
  refine ⟨?_, fun y hy => ?_⟩
  · rw [map_add, ContinuousLinearMap.add_apply]
    have h1 : ContinuousLinearMap.adjoint (z⁻¹ • commonProj hvec (F : 𝓗)) g ∈ ouDomain ha := by
      rw [LinearIsometryEquiv.map_smulₛₗ, ContinuousLinearMap.smul_apply,
        commonProj_adjoint_apply]
      exact (ouDomain ha).smul_mem _ ((ouDomain ha).smul_mem _ H.hvec_mem)
    have h2 := H.adjoint_regRes_mem z hz g
    exact mem_formDomain_of_ouDomain ha ⟨_, (ouDomain ha).add_mem h1 h2⟩
  · obtain ⟨k₁, k₂, hk₁, hk₂, hrep⟩ := H.fuel_kernel_col hz0 hz hy
    rw [hrep g]
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_le_one_add_pow_four _ (norm_nonneg _)).trans (by linarith)
    · exact (norm_le_one_add_pow_four _ (norm_nonneg _)).trans (by linarith)

/-- **The fuel resolvent norm** on `Re z ≥ -a/16`, `z ≠ 0`, from the pole decomposition:
`‖Φ_z‖ ≤ (‖P_f‖ + 12‖I - P_f‖)/|z|`. -/
theorem fuel_opNorm_le {ν : ℝ} {hν1 : 1 / 2 ≤ ν} {hν2 : ν ≤ 1} {ha : 0 < a} {V : ℝ → ℝ}
    {hV : Measurable V} {K : ℝ} {hK0 : 0 ≤ K} {hK : ∀ x, |V x| ≤ K} {μ : ℝ} {F : ouDomain ha}
    {hvec : 𝓗} (H : CommonHyp ha hν1 hν2 V hV hK0 hK μ F hvec) (Vm : Mult) (hVm : Vm.f = V)
    {Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΦ : IsResolventOn (commonLin ha hν1 hν2 Vm) (nonEig (commonLin ha hν1 hν2 Vm)) Φ)
    {z : ℂ} (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2 Vm)) (hz0 : z ≠ 0) (hz : -(a / 16) ≤ z.re) :
    ‖Φ z‖ ≤ (‖commonProj hvec (F : 𝓗)‖ +
      12 * ‖ContinuousLinearMap.id ℂ 𝓗 - commonProj hvec (F : 𝓗)‖) / ‖z‖ := by
  subst hVm
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
  exact H.resolvent_le z hz0 hz g ⟨Φ z g, HΦ.mem z hzΦ g⟩ (HΦ.right z hzΦ g)

end FuelAdjointPoint

section FamilyData

variable {K K' : ℝ → ℝ → ℝ}

/-- The maximum scale does not depend on the choice of maximizer. -/
lemma asmP_eq_of_max {β ν : ℝ} {y : V5} {ξ₁ ξ₂ : ℝ} (h₁ : 0 ≤ ξ₁) (h₂ : 0 ≤ ξ₂)
    (hm₁ : ∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξ₁)
    (hm₂ : ∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξ₂) :
    asmP K K' β ν y ξ₁ = asmP K K' β ν y ξ₂ := by
  unfold asmP; rw [le_antisymm (hm₂ ξ₁ h₁) (hm₁ ξ₂ h₂)]

lemma log_log_le_half {t : ℝ} (ht : 16 ≤ t) : Real.log t ≤ t / 2 := by
  have h := Real.log_le_rpow_div (x := t) (by linarith) (by norm_num : (0 : ℝ) < 1 / 2)
  have hs : t ^ (1 / 2 : ℝ) = Real.sqrt t := by rw [Real.sqrt_eq_rpow]
  rw [hs] at h
  have h4 : 4 ≤ Real.sqrt t := by
    rw [show (4 : ℝ) = Real.sqrt 16 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt ht
  have hss : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt (by linarith)
  nlinarith

set_option maxHeartbeats 4000000 in
/-- **The scale data of the constructed family at the matching zero**: for every cold suppression
exponent `N > 0` there is `K_N`, and for every window constant `K_Z ≥ K_N` there are `C` and `β₀`
such that for `β ≥ β₀`, uniformly in `ν`, at a maximizer `ξ_m` of `w` with `P = P(ξ_m)`:
`β ≤ P`, `50000 ≤ a ≤ 3 log P`, `P_*(a) ≤ 2P`, the regional facts, the relative errors
`|q_β/q - 1|, |f_β/ϑ - 1| ≤ Ca⁶/P` on `|η| ≤ K_Z log P`, `q_β ≥ 1/9` on `[0, P]`, the mass tails
and the cold suppression `e^w ≤ P^{-N}` up to `x(-K_N log P)`. -/
theorem family_scale_data (hF : ColdFamily K K') (N : ℝ) (hN : 0 < N) :
    ∃ KN : ℝ, 0 < KN ∧ ∀ KZ : ℝ, KN ≤ KZ → ∃ C : ℝ, 0 < C ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∃ ξm ≥ 0,
        (∀ ξ ≥ 0, asmW K K' β ν (mZero K K' β ν) ξ ≤ asmW K K' β ν (mZero K K' β ν) ξm) ∧
        mZero K K' β ν ∈ (matchData K K' β ν).box ∧ (matchData K K' β ν).Gt (mZero K K' β ν) = 0 ∧
        AsmFacts K K' β ν (mZero K K' β ν) ∧
        0 < asmP K K' β ν (mZero K K' β ν) ξm ∧ β ≤ asmP K K' β ν (mZero K K' β ν) ξm ∧
        50000 ≤ (mZero K K' β ν).2.2.2.1 ∧ Real.log β ≤ (mZero K K' β ν).2.2.2.1 ∧
        (mZero K K' β ν).2.2.2.1 ≤ 3 * Real.log (asmP K K' β ν (mZero K K' β ν) ξm) ∧
        Pstar (mZero K K' β ν).2.2.2.1 ≤ 2 * asmP K K' β ν (mZero K K' β ν) ξm ∧
        (∀ η, |η| ≤ KZ * Real.log (asmP K K' β ν (mZero K K' β ν) ξm) →
          |momQ K K' β ν (mZero K K' β ν) (asmP K K' β ν (mZero K K' β ν) ξm) η / innerQ η - 1| ≤
            C * (mZero K K' β ν).2.2.2.1 ^ 6 / asmP K K' β ν (mZero K K' β ν) ξm ∧
          |momF K K' β ν (mZero K K' β ν) (asmP K K' β ν (mZero K K' β ν) ξm) η /
              innerTheta η - 1| ≤
            C * (mZero K K' β ν).2.2.2.1 ^ 6 / asmP K K' β ν (mZero K K' β ν) ξm) ∧
        (∀ η ∈ Icc 0 (asmP K K' β ν (mZero K K' β ν) ξm),
          1 / 9 ≤ momQ K K' β ν (mZero K K' β ν) (asmP K K' β ν (mZero K K' β ν) ξm) η) ∧
        innerC0 - asmP K K' β ν (mZero K K' β ν) ξm <
          -(KN * Real.log (asmP K K' β ν (mZero K K' β ν) ξm)) ∧
        (∫ η in (innerC0 - asmP K K' β ν (mZero K K' β ν) ξm)..(-(KN *
            Real.log (asmP K K' β ν (mZero K K' β ν) ξm))),
            momQ K K' β ν (mZero K K' β ν) (asmP K K' β ν (mZero K K' β ν) ξm) η *
              momF K K' β ν (mZero K K' β ν) (asmP K K' β ν (mZero K K' β ν) ξm) η) +
          (∫ η in Ioi (KN * Real.log (asmP K K' β ν (mZero K K' β ν) ξm)),
            momQ K K' β ν (mZero K K' β ν) (asmP K K' β ν (mZero K K' β ν) ξm) η *
              momF K K' β ν (mZero K K' β ν) (asmP K K' β ν (mZero K K' β ν) ξm) η) ≤
          asmP K K' β ν (mZero K K' β ν) ξm ^ (-N) ∧
        ∀ ξ ∈ Icc 0 (1 + (-(KN * Real.log (asmP K K' β ν (mZero K K' β ν) ξm)) - innerC0) /
            asmP K K' β ν (mZero K K' β ν) ξm),
          Real.exp (asmW K K' β ν (mZero K K' β ν) ξ) ≤
            asmP K K' β ν (mZero K K' β ν) ξm ^ (-N) := by
  obtain ⟨KN, hKN0, βT, hT⟩ := ext_tails hF (N := N) hN
  refine ⟨KN, hKN0, fun KZ hKZ => ?_⟩
  obtain ⟨C, hC, βR, hR⟩ := ext_relative hF (Kc := KZ) (by linarith)
  obtain ⟨βH, hH⟩ := mom_hot_lower hF
  obtain ⟨βS, hS⟩ := asm_scale hF
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  refine ⟨C, hC, max (max (max βT βR) (max βH βS)) (max βZ 16), fun β hβ ν hν => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβT, hβR⟩, hβH, hβS⟩, hβZ, hβ16⟩ := hβ
  set y := mZero K K' β ν with hy
  obtain ⟨hyb, hyG⟩ := hZ β hβZ ν hν
  obtain ⟨Fa, ξ₄, h₄, hm₄, hP4, hρ⟩ := hS β hβS ν hν y hyb hyG
  obtain ⟨ξ₁, h₁, hm₁, hrel⟩ := hR β hβR ν hν y hyb hyG
  obtain ⟨ξ₂, h₂, hm₂, hc0, htail, -, hcold⟩ := hT β hβT ν hν y hyb hyG
  obtain ⟨ξ₃, h₃, hm₃, hhot⟩ := hH β hβH ν hν y hyb hyG
  rw [asmP_eq_of_max h₁ h₄ hm₁ hm₄] at hrel
  rw [asmP_eq_of_max h₂ h₄ hm₂ hm₄] at hc0 htail hcold
  rw [asmP_eq_of_max h₃ h₄ hm₃ hm₄] at hhot
  set Ps := asmP K K' β ν y ξ₄ with hPs
  -- the scale relations
  have hPb := Fa.Pb_pos
  have hZge := Fa.Z_ge
  have hrat : 10 ^ 28 * asmEps K K' β ν ≤ 1 / 2 := by
    have h1 := Fa.hsmall
    have hε := Fa.hε0
    have hZ5 : 2 ≤ cutZ β ^ 5 := by
      have : (2 : ℝ) ≤ cutZ β := by linarith
      calc (2 : ℝ) ≤ cutZ β := this
        _ ≤ cutZ β ^ 5 := by
          have h1' : 1 ≤ cutZ β := by linarith
          calc cutZ β = cutZ β ^ 1 := (pow_one _).symm
            _ ≤ cutZ β ^ 5 := pow_le_pow_right₀ h1' (by norm_num)
    nlinarith
  have hratio := (abs_le.mp hρ)
  have hPlow : Pstar y.2.2.2.1 / 2 ≤ Ps := by
    have h1 : 1 / 2 ≤ Ps / Pstar y.2.2.2.1 := by linarith [hratio.1]
    rw [le_div_iff₀ hPb] at h1; linarith
  have hPsβ : |Pstar y.2.2.2.1 - β * y.2.2.2.1| ≤ 4 * β := Fa.hPβ
  have ha5 := Fa.ha
  have hβ0 : 0 < β := Fa.hβ
  have hPstarβ : 2 * β ≤ Pstar y.2.2.2.1 := by
    have := (abs_le.mp hPsβ).1
    nlinarith
  have hβP : β ≤ Ps := by linarith
  have hlogβ := Fa.hlog
  have haβ := Fa.haβ
  have hll : Real.log (Real.log β) ≤ Real.log β / 2 := log_log_le_half (by linarith)
  have ha3 : y.2.2.2.1 ≤ 3 * Real.log Ps := by
    have h1 : y.2.2.2.1 ≤ 3 * Real.log β := by
      have := (abs_le.mp haβ).2; linarith
    have h2 : Real.log β ≤ Real.log Ps := Real.log_le_log hβ0 hβP
    linarith
  have hla : Real.log β ≤ y.2.2.2.1 := by
    have := (abs_le.mp haβ).1; linarith
  refine ⟨ξ₄, h₄, hm₄, hyb, hyG, Fa, hP4, hβP, ha5, hla, ha3, by linarith, fun η hη => ?_, hhot,
    hc0, htail, hcold⟩
  obtain ⟨h1, -⟩ := hrel η hη
  have hA := abs_nonneg (asmF' K K' β ν y (1 + (η - innerC0) / Ps) / Ps / -thw η - 1)
  have hB := abs_nonneg (momQ K K' β ν y Ps η / innerQ η - 1)
  have hD := abs_nonneg (momF K K' β ν y Ps η / innerTheta η - 1)
  exact ⟨by linarith, by linarith⟩

end FamilyData

section Errors

lemma sqrt_le_self_of_one_le {x : ℝ} (hx : 1 ≤ x) : Real.sqrt x ≤ x := by
  calc Real.sqrt x ≤ Real.sqrt (x ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    _ = x := Real.sqrt_sq (by linarith)

lemma pow_le_pow_of_one_le' {Λ : ℝ} (hΛ : 1 ≤ Λ) {i j : ℕ} (hij : i ≤ j) : Λ ^ i ≤ Λ ^ j :=
  pow_le_pow_right₀ hΛ hij

lemma sqrt_inv_nine : (Real.sqrt (1 / 9))⁻¹ = 3 := by
  rw [show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num

set_option maxHeartbeats 1000000 in
/-- **The fuel-comparison constant for the family scales**: `D ≤ 40000Λ¹¹/P`. -/
lemma fuelD_le {a P c₀ Z δ M εE Λ : ℝ} (hΛ : 1 ≤ Λ) (hP : 1 ≤ P) (ha : 64 ≤ a) (haΛ : a ≤ Λ)
    (hZ : 1 ≤ Z) (hZΛ : Z ≤ Λ) (hM0 : 0 ≤ M) (hMΛ : M ≤ Λ) (hc : |c₀| ≤ Λ)
    (hCr : Real.sqrt Crho ≤ Λ) (hCp : Real.sqrt Cplus ≤ Λ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 3 * Λ ^ 7 / P)
    (hεE : 0 ≤ εE) (hεa : 2 * Real.exp a * εE ≤ 1)
    (he2 : Real.exp (-(Z / 2)) ≤ 1 / P ^ 2) (he23 : Real.exp (-(2 * Z / 3)) ≤ 1 / P ^ 4)
    (he3 : Real.exp (-(Z / 3)) ≤ 1 / P ^ 2) :
    fuelD a P c₀ Z δ M (1 / 2) (1 / 9) εE ≤ 40000 * Λ ^ 11 / P := by
  have hP0 : 0 < P := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have ha0 : 0 < a := by linarith
  unfold fuelD
  rw [sqrt_inv_nine]
  have hA1 : 3 + Real.sqrt (2 * Z + 1) ≤ 6 * Λ := by
    have := sqrt_le_self_of_one_le (show 1 ≤ 2 * Z + 1 by linarith); linarith
  have hA2 : 3 + Real.sqrt (21 + Z) ≤ 25 * Λ := by
    have := sqrt_le_self_of_one_le (show 1 ≤ 21 + Z by linarith); linarith
  have hsC := Real.sqrt_nonneg Crho
  have hW : 6 * (1 + Z) * Real.sqrt Crho ≤ 12 * Λ ^ 2 := by
    have h1 : 1 + Z ≤ 2 * Λ := by linarith
    calc 6 * (1 + Z) * Real.sqrt Crho ≤ 6 * (2 * Λ) * Λ := by gcongr
      _ = 12 * Λ ^ 2 := by ring
  have hB : (M + 2 * a) / P + a / P + 2 * Real.exp (-(Z / 2)) + 2 * Real.exp a * εE / P ≤
      7 * Λ / P := by
    have h1 : (M + 2 * a) / P ≤ 3 * Λ / P := by gcongr; linarith
    have h2 : a / P ≤ Λ / P := by gcongr
    have h3 : 2 * Real.exp (-(Z / 2)) ≤ 2 * Λ / P := by
      have : 1 / P ^ 2 ≤ Λ / P := by
        rw [div_le_div_iff₀ (by positivity) hP0]; nlinarith
      calc 2 * Real.exp (-(Z / 2)) ≤ 2 * (Λ / P) := by linarith
        _ = 2 * Λ / P := by ring
    have h4 : 2 * Real.exp a * εE / P ≤ Λ / P := by gcongr; linarith
    calc _ ≤ 3 * Λ / P + Λ / P + 2 * Λ / P + Λ / P := add_le_add (add_le_add (add_le_add h1 h2) h3) h4
      _ = 7 * Λ / P := by ring
  have hfirst : 2 * (((M + 2 * a) / P + a / P + 2 * Real.exp (-(Z / 2)) +
      2 * Real.exp a * εE / P) * (6 * (1 + Z) * Real.sqrt Crho)) * (3 + Real.sqrt (21 + Z)) ≤
      4200 * Λ ^ 4 / P := by
    calc _ ≤ 2 * ((7 * Λ / P) * (12 * Λ ^ 2)) * (25 * Λ) := by gcongr
      _ = 4200 * Λ ^ 4 / P := by ring
  -- the square root
  have hδ2 : δ ^ 2 ≤ 9 * Λ ^ 14 / P ^ 2 := by
    calc δ ^ 2 ≤ (3 * Λ ^ 7 / P) ^ 2 := pow_le_pow_left₀ hδ0 hδ 2
      _ = 9 * Λ ^ 14 / P ^ 2 := by ring
  have ha2 : a ^ 2 ≤ Λ ^ 14 := by
    calc a ^ 2 ≤ Λ ^ 2 := pow_le_pow_left₀ ha0.le haΛ 2
      _ ≤ Λ ^ 14 := pow_le_pow_right₀ hΛ (by norm_num)
  have hX1 : 4 * δ ^ 2 + 576 * a ^ 2 / P ^ 2 ≤ 612 * Λ ^ 14 / P ^ 2 := by
    have : 576 * a ^ 2 / P ^ 2 ≤ 576 * Λ ^ 14 / P ^ 2 := by gcongr
    calc _ ≤ 4 * (9 * Λ ^ 14 / P ^ 2) + 576 * Λ ^ 14 / P ^ 2 := by linarith
      _ = 612 * Λ ^ 14 / P ^ 2 := by ring
  have hW2 : (6 * (1 + Z) * Real.sqrt Crho) ^ 2 ≤ 144 * Λ ^ 4 := by
    calc _ ≤ (12 * Λ ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hW 2
      _ = 144 * Λ ^ 4 := by ring
  have hXa : (4 * δ ^ 2 + 576 * a ^ 2 / P ^ 2) * (2 * Z) * (6 * (1 + Z) * Real.sqrt Crho) ^ 2 ≤
      176256 * Λ ^ 19 / P ^ 2 := by
    calc _ ≤ (612 * Λ ^ 14 / P ^ 2) * (2 * Λ) * (144 * Λ ^ 4) := by gcongr
      _ = 176256 * Λ ^ 19 / P ^ 2 := by ring
  have hsZ : Real.sqrt (2 * Z) ^ 2 = 2 * Z := Real.sq_sqrt (by linarith)
  have hcp := Real.sqrt_nonneg Cplus
  have hXb1 : (2 * (3 * Real.sqrt Cplus + 2) * Real.sqrt (2 * Z)) ^ 2 ≤ 200 * Λ ^ 3 := by
    have e : (2 * (3 * Real.sqrt Cplus + 2) * Real.sqrt (2 * Z)) ^ 2 =
        4 * (3 * Real.sqrt Cplus + 2) ^ 2 * (2 * Z) := by rw [mul_pow, hsZ]; ring
    rw [e]
    have h1 : 3 * Real.sqrt Cplus + 2 ≤ 5 * Λ := by linarith
    calc 4 * (3 * Real.sqrt Cplus + 2) ^ 2 * (2 * Z) ≤ 4 * (5 * Λ) ^ 2 * (2 * Λ) := by gcongr
      _ = 200 * Λ ^ 3 := by ring
  have hXb2 : (3 * (1 / 2) + 6 * P ^ 2 / a ^ 2) * (3 / 2) * Real.exp (-(2 * Z / 3)) +
      2916 * (1 + |c₀|) ^ 2 * (a ^ 2 / P ^ 2) * Real.exp (-(Z / 3)) ≤ 11676 * Λ ^ 4 / P ^ 2 := by
    have h1 : 6 * P ^ 2 / a ^ 2 ≤ 6 * P ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : 1 ≤ a ^ 2 := by nlinarith
      nlinarith [sq_nonneg P]
    have hP2 : 1 ≤ P ^ 2 := by nlinarith
    have h2 : (3 * (1 / 2) + 6 * P ^ 2 / a ^ 2) * (3 / 2) * Real.exp (-(2 * Z / 3)) ≤
        12 / P ^ 2 := by
      calc _ ≤ (3 * (1 / 2) + 6 * P ^ 2) * (3 / 2) * (1 / P ^ 4) := by gcongr
        _ ≤ (8 * P ^ 2) * (3 / 2) * (1 / P ^ 4) := by gcongr; linarith
        _ = 12 / P ^ 2 := by field_simp; ring
    have h3 : 2916 * (1 + |c₀|) ^ 2 * (a ^ 2 / P ^ 2) * Real.exp (-(Z / 3)) ≤
        11664 * Λ ^ 4 / P ^ 2 := by
      have hc1 : 1 + |c₀| ≤ 2 * Λ := by linarith
      have he1 : Real.exp (-(Z / 3)) ≤ 1 := by
        refine he3.trans ?_
        rw [div_le_one (by positivity)]; exact hP2
      calc _ ≤ 2916 * (2 * Λ) ^ 2 * (Λ ^ 2 / P ^ 2) * 1 := by gcongr
        _ = 11664 * Λ ^ 4 / P ^ 2 := by ring
    have h4 : 12 / P ^ 2 ≤ 12 * Λ ^ 4 / P ^ 2 := by
      gcongr
      calc (12 : ℝ) = 12 * 1 := by ring
        _ ≤ 12 * Λ ^ 4 := by gcongr; exact one_le_pow₀ hΛ
    calc _ ≤ 12 * Λ ^ 4 / P ^ 2 + 11664 * Λ ^ 4 / P ^ 2 := by linarith
      _ = 11676 * Λ ^ 4 / P ^ 2 := by ring
  have hXb : (2 * (3 * Real.sqrt Cplus + 2) * Real.sqrt (2 * Z)) ^ 2 *
      ((3 * (1 / 2) + 6 * P ^ 2 / a ^ 2) * (3 / 2) * Real.exp (-(2 * Z / 3)) +
        2916 * (1 + |c₀|) ^ 2 * (a ^ 2 / P ^ 2) * Real.exp (-(Z / 3))) ≤
      2335200 * Λ ^ 19 / P ^ 2 := by
    have h0 : 0 ≤ (3 * (1 / 2) + 6 * P ^ 2 / a ^ 2) * (3 / 2) * Real.exp (-(2 * Z / 3)) +
        2916 * (1 + |c₀|) ^ 2 * (a ^ 2 / P ^ 2) * Real.exp (-(Z / 3)) := by positivity
    have hl : Λ ^ 7 ≤ Λ ^ 19 := pow_le_pow_right₀ hΛ (by norm_num)
    calc _ ≤ (200 * Λ ^ 3) * (11676 * Λ ^ 4 / P ^ 2) := mul_le_mul hXb1 hXb2 h0 (by positivity)
      _ = 2335200 * Λ ^ 7 / P ^ 2 := by ring
      _ ≤ 2335200 * Λ ^ 19 / P ^ 2 := by gcongr
  have hX : (4 * δ ^ 2 + 576 * a ^ 2 / P ^ 2) * (2 * Z) * (6 * (1 + Z) * Real.sqrt Crho) ^ 2 +
      (2 * (3 * Real.sqrt Cplus + 2) * Real.sqrt (2 * Z)) ^ 2 *
        ((3 * (1 / 2) + 6 * P ^ 2 / a ^ 2) * (3 / 2) * Real.exp (-(2 * Z / 3)) +
          2916 * (1 + |c₀|) ^ 2 * (a ^ 2 / P ^ 2) * Real.exp (-(Z / 3))) ≤
      (1600 * Λ ^ 10 / P) ^ 2 := by
    have hl : Λ ^ 19 ≤ Λ ^ 20 := pow_le_pow_right₀ hΛ (by norm_num)
    have e : (1600 * Λ ^ 10 / P) ^ 2 = 2560000 * Λ ^ 20 / P ^ 2 := by ring
    rw [e]
    have : 2511456 * Λ ^ 19 / P ^ 2 ≤ 2560000 * Λ ^ 20 / P ^ 2 := by
      gcongr
      · nlinarith [pow_pos hΛ0 19]
    calc _ ≤ 176256 * Λ ^ 19 / P ^ 2 + 2335200 * Λ ^ 19 / P ^ 2 := add_le_add hXa hXb
      _ = 2511456 * Λ ^ 19 / P ^ 2 := by ring
      _ ≤ _ := this
  have hsq : Real.sqrt ((4 * δ ^ 2 + 576 * a ^ 2 / P ^ 2) * (2 * Z) *
      (6 * (1 + Z) * Real.sqrt Crho) ^ 2 +
      (2 * (3 * Real.sqrt Cplus + 2) * Real.sqrt (2 * Z)) ^ 2 *
        ((3 * (1 / 2) + 6 * P ^ 2 / a ^ 2) * (3 / 2) * Real.exp (-(2 * Z / 3)) +
          2916 * (1 + |c₀|) ^ 2 * (a ^ 2 / P ^ 2) * Real.exp (-(Z / 3)))) ≤
      1600 * Λ ^ 10 / P := by
    calc _ ≤ Real.sqrt ((1600 * Λ ^ 10 / P) ^ 2) := Real.sqrt_le_sqrt hX
      _ = _ := Real.sqrt_sq (by positivity)
  have hS0 : 0 ≤ 2 * (((M + 2 * a) / P + a / P + 2 * Real.exp (-(Z / 2)) +
      2 * Real.exp a * εE / P) * (6 * (1 + Z) * Real.sqrt Crho)) * (3 + Real.sqrt (21 + Z)) +
      Real.sqrt ((4 * δ ^ 2 + 576 * a ^ 2 / P ^ 2) * (2 * Z) *
        (6 * (1 + Z) * Real.sqrt Crho) ^ 2 +
        (2 * (3 * Real.sqrt Cplus + 2) * Real.sqrt (2 * Z)) ^ 2 *
          ((3 * (1 / 2) + 6 * P ^ 2 / a ^ 2) * (3 / 2) * Real.exp (-(2 * Z / 3)) +
            2916 * (1 + |c₀|) ^ 2 * (a ^ 2 / P ^ 2) * Real.exp (-(Z / 3)))) := by positivity
  have hl5 : Λ ^ 5 ≤ Λ ^ 11 := pow_le_pow_right₀ hΛ (by norm_num)
  calc _ ≤ (6 * Λ) * (4200 * Λ ^ 4 / P + 1600 * Λ ^ 10 / P) :=
        mul_le_mul hA1 (add_le_add hfirst hsq) hS0 (by positivity)
    _ = (25200 * Λ ^ 5 + 9600 * Λ ^ 11) / P := by ring
    _ ≤ (25200 * Λ ^ 11 + 9600 * Λ ^ 11) / P := by gcongr
    _ ≤ 40000 * Λ ^ 11 / P := by
        gcongr
        nlinarith [pow_pos hΛ0 11]

lemma pow_div_le_pow_div_sqrt {Λ P : ℝ} (hΛ : 1 ≤ Λ) (hP : 1 ≤ P) {k : ℕ} (hk : k ≤ 15) :
    Λ ^ k / P ≤ Λ ^ 15 / Real.sqrt P := by
  have hP0 : 0 < P := by linarith
  have hs : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP0
  calc Λ ^ k / P ≤ Λ ^ 15 / P := div_le_div_of_nonneg_right (pow_le_pow_right₀ hΛ hk) hP0.le
    _ ≤ Λ ^ 15 / Real.sqrt P :=
        div_le_div_of_nonneg_left (by positivity) hs (sqrt_le_self_of_one_le hP)

lemma sqrt_mul_div_self {P x : ℝ} (hP : 0 < P) : Real.sqrt P * (x / P) = x / Real.sqrt P := by
  have h := Real.mul_self_sqrt hP.le
  have hs : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP
  rw [eq_div_iff hs.ne']
  calc Real.sqrt P * (x / P) * Real.sqrt P = x / P * (Real.sqrt P * Real.sqrt P) := by ring
    _ = x / P * P := by rw [h]
    _ = x := div_mul_cancel₀ x hP.ne'

set_option maxHeartbeats 2000000 in
/-- **The block error for the family scales**: `ε_B ≤ 2·10⁸Λ¹⁵/√P`. -/
lemma blockErr_le {a P c₀ Z δ M εE Λ : ℝ} (hΛ : 1 ≤ Λ) (hP : 1 ≤ P) (ha : 64 ≤ a) (haΛ : a ≤ Λ)
    (hZ : 1 ≤ Z) (hZΛ : Z ≤ Λ) (hM0 : 0 ≤ M) (hMΛ : M ≤ Λ) (hc : |c₀| ≤ Λ)
    (hCr : Real.sqrt Crho ≤ Λ) (hCr' : Crho ≤ Λ) (hCp : Real.sqrt Cplus ≤ Λ)
    (hCv : Real.sqrt Cvv ≤ Λ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 3 * Λ ^ 7 / P)
    (hεE : 0 ≤ εE) (hεa : 2 * Real.exp a * εE ≤ 1 / P) (hεP : εE ≤ 1 / P ^ 4)
    (he2 : Real.exp (-(Z / 2)) ≤ 1 / P ^ 2) (he23 : Real.exp (-(2 * Z / 3)) ≤ 1 / P ^ 4)
    (he3 : Real.exp (-(Z / 3)) ≤ 1 / P ^ 2) :
    blockErr a P c₀ Z δ M (1 / 2) (1 / 9) εE ≤ 200000000 * (Λ ^ 15 / Real.sqrt P) := by
  have hP0 : 0 < P := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have ha0 : 0 < a := by linarith
  have hsP : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP0
  have hsP1 : 1 ≤ Real.sqrt P := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hP
  have hεa1 : 2 * Real.exp a * εE ≤ 1 := hεa.trans (by rw [div_le_one hP0]; exact hP)
  have hD := fuelD_le hΛ hP ha haΛ hZ hZΛ hM0 hMΛ hc hCr hCp hδ0 hδ hεE hεa1 he2 he23 he3
  have hD0 : 0 ≤ fuelD a P c₀ Z δ M (1 / 2) (1 / 9) εE := by
    have := Crho_nonneg
    unfold fuelD; positivity
  simp only [blockErr]
  set D := fuelD a P c₀ Z δ M (1 / 2) (1 / 9) εE with hDdef
  set W := 6 * (1 + Z) * Real.sqrt Crho with hWdef
  set s := 9 * a * Z / (2 * P) + δ with hsdef
  have hsC := Real.sqrt_nonneg Crho
  have hsV := Real.sqrt_nonneg Cvv
  have hCrho0 := Crho_nonneg
  have hW0 : 0 ≤ W := by rw [hWdef]; positivity
  have hW : W ≤ 12 * Λ ^ 2 := by
    have h1 : 1 + Z ≤ 2 * Λ := by linarith
    calc W = 6 * (1 + Z) * Real.sqrt Crho := rfl
      _ ≤ 6 * (2 * Λ) * Λ := by gcongr
      _ = 12 * Λ ^ 2 := by ring
  have hDb : D ≤ 40000 * Λ ^ 11 := hD.trans (div_le_self (by positivity) hP)
  have hWD : W + D ≤ 40012 * Λ ^ 11 := by
    have : Λ ^ 2 ≤ Λ ^ 11 := pow_le_pow_right₀ hΛ (by norm_num)
    linarith
  have hWD0 : 0 ≤ W + D := by linarith
  have hs0 : 0 ≤ s := by rw [hsdef]; positivity
  have hs : s ≤ 8 * Λ ^ 7 / P := by
    have h1 : 9 * a * Z / (2 * P) ≤ 5 * Λ ^ 7 / P := by
      rw [div_le_div_iff₀ (by positivity) hP0]
      have h2 : a * Z ≤ Λ ^ 7 := by
        calc a * Z ≤ Λ * Λ := by gcongr
          _ = Λ ^ 2 := by ring
          _ ≤ Λ ^ 7 := pow_le_pow_right₀ hΛ (by norm_num)
      have h3 := mul_le_mul_of_nonneg_right h2 hP0.le
      have h4 : 0 ≤ Λ ^ 7 * P := by positivity
      nlinarith
    calc s = 9 * a * Z / (2 * P) + δ := rfl
      _ ≤ 5 * Λ ^ 7 / P + 3 * Λ ^ 7 / P := add_le_add h1 hδ
      _ = 8 * Λ ^ 7 / P := by ring
  have hs2Z : Real.sqrt (2 * Z) ≤ 2 * Λ := by
    have := sqrt_le_self_of_one_le (show 1 ≤ 2 * Z by linarith); linarith
  have hk : ∀ {k : ℕ}, k ≤ 15 → Λ ^ k / P ≤ Λ ^ 15 / Real.sqrt P := fun hk =>
    pow_div_le_pow_div_sqrt hΛ hP hk
  -- the terms
  have hT1 : 2 * Real.sqrt (2 * Z) * D ≤ 160000 * (Λ ^ 15 / Real.sqrt P) := by
    calc 2 * Real.sqrt (2 * Z) * D ≤ 2 * (2 * Λ) * (40000 * Λ ^ 11 / P) := by gcongr
      _ = 160000 * (Λ ^ 12 / P) := by ring
      _ ≤ 160000 * (Λ ^ 15 / Real.sqrt P) :=
          mul_le_mul_of_nonneg_left (hk (by norm_num)) (by norm_num)
  have hT2 : 9 * s * Crho ≤ 72 * (Λ ^ 15 / Real.sqrt P) := by
    calc 9 * s * Crho ≤ 9 * (8 * Λ ^ 7 / P) * Λ := by gcongr
      _ = 72 * (Λ ^ 8 / P) := by ring
      _ ≤ 72 * (Λ ^ 15 / Real.sqrt P) :=
          mul_le_mul_of_nonneg_left (hk (by norm_num)) (by norm_num)
  have hT3 : 200 * M ^ 2 * (Z + |c₀|) / P * (W + D) * 3 ≤
      48014400 * (Λ ^ 15 / Real.sqrt P) := by
    have hZc : Z + |c₀| ≤ 2 * Λ := by linarith
    calc 200 * M ^ 2 * (Z + |c₀|) / P * (W + D) * 3 ≤
          200 * Λ ^ 2 * (2 * Λ) / P * (40012 * Λ ^ 11) * 3 := by gcongr
      _ = 48014400 * (Λ ^ 14 / P) := by ring
      _ ≤ 48014400 * (Λ ^ 15 / Real.sqrt P) :=
          mul_le_mul_of_nonneg_left (hk (by norm_num)) (by norm_num)
  have hT4 : (D + 2 * (2 + Z) * Real.exp (-(Z / 2)) * Real.sqrt Cvv + s * Real.sqrt Cvv) * 3 ≤
      120042 * (Λ ^ 15 / Real.sqrt P) := by
    have he2' : Real.exp (-(Z / 2)) ≤ 1 / P := by
      refine he2.trans ?_
      rw [div_le_div_iff₀ (by positivity) hP0]; nlinarith
    have h2Z : 2 + Z ≤ 3 * Λ := by linarith
    calc (D + 2 * (2 + Z) * Real.exp (-(Z / 2)) * Real.sqrt Cvv + s * Real.sqrt Cvv) * 3 ≤
          (40000 * Λ ^ 11 / P + 2 * (3 * Λ) * (1 / P) * Λ + 8 * Λ ^ 7 / P * Λ) * 3 := by
          gcongr
      _ = 120000 * (Λ ^ 11 / P) + 18 * (Λ ^ 2 / P) + 24 * (Λ ^ 8 / P) := by ring
      _ ≤ 120000 * (Λ ^ 15 / Real.sqrt P) + 18 * (Λ ^ 15 / Real.sqrt P) +
          24 * (Λ ^ 15 / Real.sqrt P) :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hk (by norm_num)) (by norm_num))
            (mul_le_mul_of_nonneg_left (hk (by norm_num)) (by norm_num)))
            (mul_le_mul_of_nonneg_left (hk (by norm_num)) (by norm_num))
      _ = 120042 * (Λ ^ 15 / Real.sqrt P) := by ring
  have hT5 : Real.sqrt Cvv * (6 * (M + a) * Z / P + δ) ≤ 15 * (Λ ^ 15 / Real.sqrt P) := by
    have hMa : M + a ≤ 2 * Λ := by linarith
    calc Real.sqrt Cvv * (6 * (M + a) * Z / P + δ) ≤ Λ * (6 * (2 * Λ) * Λ / P + 3 * Λ ^ 7 / P) := by
          gcongr
      _ = 12 * (Λ ^ 3 / P) + 3 * (Λ ^ 8 / P) := by ring
      _ ≤ 12 * (Λ ^ 15 / Real.sqrt P) + 3 * (Λ ^ 15 / Real.sqrt P) :=
          add_le_add (mul_le_mul_of_nonneg_left (hk (by norm_num)) (by norm_num))
            (mul_le_mul_of_nonneg_left (hk (by norm_num)) (by norm_num))
      _ = 15 * (Λ ^ 15 / Real.sqrt P) := by ring
  have hT6 : 5 * M * Real.sqrt P * (2 * Real.exp a * εE) * (W + D) ≤
      200060 * (Λ ^ 15 / Real.sqrt P) := by
    have h0 : 0 ≤ 2 * Real.exp a * εE := by positivity
    calc 5 * M * Real.sqrt P * (2 * Real.exp a * εE) * (W + D) ≤
          5 * Λ * Real.sqrt P * (1 / P) * (40012 * Λ ^ 11) := by gcongr
      _ = 200060 * (Real.sqrt P * (Λ ^ 12 / P)) := by ring
      _ = 200060 * (Λ ^ 12 / Real.sqrt P) := by rw [sqrt_mul_div_self hP0]
      _ ≤ 200060 * (Λ ^ 15 / Real.sqrt P) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (pow_le_pow_right₀ hΛ (by norm_num)) hsP.le) (by norm_num)
  have hT7 : M * εE * P ^ 3 ≤ 1 * (Λ ^ 15 / Real.sqrt P) := by
    have h1 : M * εE * P ^ 3 ≤ Λ / P := by
      calc M * εE * P ^ 3 ≤ Λ * (1 / P ^ 4) * P ^ 3 := by gcongr
        _ = Λ / P := by field_simp
    have h2 : Λ / P ≤ Λ ^ 15 / Real.sqrt P := by
      have := hk (k := 1) (by norm_num); simpa using this
    rw [one_mul]; exact h1.trans h2
  have hT8 : 41 * M * a ^ 2 * (39 * Z * (W + D) / Real.sqrt P +
      48 / (a - 3 / 2) * Real.sqrt P * (2 * (3 * Real.sqrt Cplus + 2) * Real.exp (-(Z / 3)) *
        Real.sqrt (2 * Z) + D)) ≤ 65620008 * (Λ ^ 15 / Real.sqrt P) := by
    have h48 : 48 / (a - 3 / 2) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h480 : 0 ≤ 48 / (a - 3 / 2) := div_nonneg (by norm_num) (by linarith)
    have hcp := Real.sqrt_nonneg Cplus
    have he3' : Real.exp (-(Z / 3)) ≤ 1 / P := by
      refine he3.trans ?_
      rw [div_le_div_iff₀ (by positivity) hP0]; nlinarith
    have hin : 2 * (3 * Real.sqrt Cplus + 2) * Real.exp (-(Z / 3)) * Real.sqrt (2 * Z) + D ≤
        40020 * Λ ^ 11 / P := by
      have h3c : 3 * Real.sqrt Cplus + 2 ≤ 5 * Λ := by linarith
      calc 2 * (3 * Real.sqrt Cplus + 2) * Real.exp (-(Z / 3)) * Real.sqrt (2 * Z) + D ≤
            2 * (5 * Λ) * (1 / P) * (2 * Λ) + 40000 * Λ ^ 11 / P := by gcongr
        _ = 20 * Λ ^ 2 / P + 40000 * Λ ^ 11 / P := by ring
        _ ≤ 20 * Λ ^ 11 / P + 40000 * Λ ^ 11 / P := by
            have : Λ ^ 2 ≤ Λ ^ 11 := pow_le_pow_right₀ hΛ (by norm_num)
            have h' : 20 * Λ ^ 2 / P ≤ 20 * Λ ^ 11 / P :=
              div_le_div_of_nonneg_right (by linarith) hP0.le
            linarith
        _ = 40020 * Λ ^ 11 / P := by ring
    have hin0 : 0 ≤ 2 * (3 * Real.sqrt Cplus + 2) * Real.exp (-(Z / 3)) * Real.sqrt (2 * Z) + D := by
      positivity
    have hA : 48 / (a - 3 / 2) * Real.sqrt P * (2 * (3 * Real.sqrt Cplus + 2) * Real.exp (-(Z / 3)) *
        Real.sqrt (2 * Z) + D) ≤ 40020 * Λ ^ 11 / Real.sqrt P := by
      calc 48 / (a - 3 / 2) * Real.sqrt P * (2 * (3 * Real.sqrt Cplus + 2) *
            Real.exp (-(Z / 3)) * Real.sqrt (2 * Z) + D) ≤
            1 * Real.sqrt P * (40020 * Λ ^ 11 / P) := by gcongr
        _ = 40020 * Λ ^ 11 / Real.sqrt P := by rw [one_mul, sqrt_mul_div_self hP0]
    have hB : 39 * Z * (W + D) / Real.sqrt P ≤ 1560468 * Λ ^ 12 / Real.sqrt P := by
      calc 39 * Z * (W + D) / Real.sqrt P ≤ 39 * Λ * (40012 * Λ ^ 11) / Real.sqrt P := by gcongr
        _ = 1560468 * Λ ^ 12 / Real.sqrt P := by ring
    have hC : 39 * Z * (W + D) / Real.sqrt P + 48 / (a - 3 / 2) * Real.sqrt P *
        (2 * (3 * Real.sqrt Cplus + 2) * Real.exp (-(Z / 3)) * Real.sqrt (2 * Z) + D) ≤
        1600488 * Λ ^ 12 / Real.sqrt P := by
      have : 40020 * Λ ^ 11 / Real.sqrt P ≤ 40020 * Λ ^ 12 / Real.sqrt P := by
        have : Λ ^ 11 ≤ Λ ^ 12 := pow_le_pow_right₀ hΛ (by norm_num)
        exact div_le_div_of_nonneg_right (by linarith) hsP.le
      calc _ ≤ 1560468 * Λ ^ 12 / Real.sqrt P + 40020 * Λ ^ 12 / Real.sqrt P :=
            add_le_add hB (hA.trans this)
        _ = 1600488 * Λ ^ 12 / Real.sqrt P := by ring
    have hC0 : 0 ≤ 39 * Z * (W + D) / Real.sqrt P + 48 / (a - 3 / 2) * Real.sqrt P *
        (2 * (3 * Real.sqrt Cplus + 2) * Real.exp (-(Z / 3)) * Real.sqrt (2 * Z) + D) := by
      positivity
    calc _ ≤ 41 * Λ * Λ ^ 2 * (1600488 * Λ ^ 12 / Real.sqrt P) := by gcongr
      _ = 65620008 * (Λ ^ 15 / Real.sqrt P) := by ring
  have hX0 : 0 ≤ Λ ^ 15 / Real.sqrt P := by positivity
  linarith [hT1, hT2, hT3, hT4, hT5, hT6, hT7, hT8]

set_option maxHeartbeats 1000000 in
/-- **The tail error for the family scales**: `ε_T ≤ 560Λ¹⁵/√P`. -/
lemma tailErrL1_le {a M ρi KE Kf Cf T Z₁ P Λ : ℝ} (hΛ : 1 ≤ Λ) (hP : 1 ≤ P) (ha : 64 ≤ a)
    (hM0 : 0 ≤ M) (hMΛ : M ≤ Λ) (hKE0 : 0 ≤ KE) (hKE : KE ≤ P ^ 2) (hKf0 : 0 ≤ Kf)
    (hKf : Kf ≤ P) (hCf0 : 0 ≤ Cf) (hCf : Cf ≤ Λ) (hρ0 : 0 ≤ ρi)
    (hρ : ρi ≤ 20 * P) (hT : Real.sqrt T ≤ 1 / P ^ 6)
    (he : Real.exp (-(Z₁ / 48)) ≤ 2 / P ^ 2) (hCr : Real.sqrt Crho ≤ Λ)
    (hCv : Real.sqrt Cvv ≤ Λ) :
    tailErrL1 a M ρi KE Kf Cf T Z₁ ≤ 560 * (Λ ^ 15 / Real.sqrt P) := by
  have hP0 : 0 < P := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have ha0 : 0 < a := by linarith
  have hP2 : 1 ≤ P ^ 2 := by nlinarith
  have hP3 : 1 ≤ P ^ 3 := one_le_pow₀ hP
  unfold tailErrL1
  have h2a : 2 * M / a ≤ Λ := by
    rw [div_le_iff₀ ha0]; nlinarith
  have h1 : 3 * M * (1 + KE * Kf) + Cf * KE * (2 * M / a) ≤ 7 * Λ ^ 2 * P ^ 3 := by
    have e1 : KE * Kf ≤ P ^ 3 := by
      calc KE * Kf ≤ P ^ 2 * P := mul_le_mul hKE hKf hKf0 (by positivity)
        _ = P ^ 3 := by ring
    have e2 : 3 * M * (1 + KE * Kf) ≤ 6 * Λ * P ^ 3 := by
      have h1' : 1 + KE * Kf ≤ 2 * P ^ 3 := by linarith
      have h0 : 0 ≤ 1 + KE * Kf := by positivity
      calc 3 * M * (1 + KE * Kf) ≤ 3 * Λ * (2 * P ^ 3) := by gcongr
        _ = 6 * Λ * P ^ 3 := by ring
    have e3 : Cf * KE * (2 * M / a) ≤ Λ * P ^ 2 * Λ := by gcongr
    have e4 : Λ * P ^ 2 * Λ ≤ Λ ^ 2 * P ^ 3 := by
      have h' : P ^ 2 ≤ P ^ 3 := pow_le_pow_right₀ hP (by norm_num)
      have := mul_le_mul_of_nonneg_left h' (sq_nonneg Λ)
      linarith
    have e5 : 6 * Λ * P ^ 3 ≤ 6 * Λ ^ 2 * P ^ 3 := by
      have h' : Λ ≤ Λ ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_right h' (by positivity : (0 : ℝ) ≤ 6 * P ^ 3)
      linarith
    linarith
  have hsT := Real.sqrt_nonneg T
  have hA : (3 * M * (1 + KE * Kf) + Cf * KE * (2 * M / a)) * ρi * Real.sqrt T ≤
      140 * Λ ^ 2 / P := by
    have h0 : 0 ≤ 3 * M * (1 + KE * Kf) + Cf * KE * (2 * M / a) := by positivity
    calc (3 * M * (1 + KE * Kf) + Cf * KE * (2 * M / a)) * ρi * Real.sqrt T ≤
          (7 * Λ ^ 2 * P ^ 3) * (20 * P) * (1 / P ^ 6) := by gcongr
      _ = 140 * Λ ^ 2 / P ^ 2 := by field_simp; ring
      _ ≤ 140 * Λ ^ 2 / P := by
          gcongr
          calc P = P ^ 1 := (pow_one P).symm
            _ ≤ P ^ 2 := pow_le_pow_right₀ hP (by norm_num)
  have hB : (3 * Real.sqrt Crho + Real.sqrt Cvv + 1) * (42 * Real.exp (-(Z₁ / 48))) ≤
      420 * Λ / P := by
    have hc : 3 * Real.sqrt Crho + Real.sqrt Cvv + 1 ≤ 5 * Λ := by linarith
    have h0 : 0 ≤ 3 * Real.sqrt Crho + Real.sqrt Cvv + 1 := by positivity
    calc (3 * Real.sqrt Crho + Real.sqrt Cvv + 1) * (42 * Real.exp (-(Z₁ / 48))) ≤
          (5 * Λ) * (42 * (2 / P ^ 2)) := by gcongr
      _ = 420 * Λ / P ^ 2 := by field_simp; ring
      _ ≤ 420 * Λ / P := by
          gcongr
          calc P = P ^ 1 := (pow_one P).symm
            _ ≤ P ^ 2 := pow_le_pow_right₀ hP (by norm_num)
  have hk := pow_div_le_pow_div_sqrt hΛ hP (k := 2) (by norm_num)
  have hΛ2 : Λ ≤ Λ ^ 2 := by nlinarith
  have hB' : 420 * Λ / P ≤ 420 * Λ ^ 2 / P :=
    div_le_div_of_nonneg_right (by linarith) hP0.le
  calc _ ≤ 140 * Λ ^ 2 / P + 420 * Λ / P := add_le_add hA hB
    _ ≤ 140 * Λ ^ 2 / P + 420 * Λ ^ 2 / P := by linarith
    _ = 560 * (Λ ^ 2 / P) := by ring
    _ ≤ 560 * (Λ ^ 15 / Real.sqrt P) := mul_le_mul_of_nonneg_left hk (by norm_num)

/-- `x^n e^{-x/2}` is eventually small: for every `c > 0` and `n`, eventually `c·L^n ≤ e^{L/2}`. -/
lemma eventually_pow_le_exp_half (n : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ L₀ : ℝ, ∀ L ≥ L₀, c * L ^ n ≤ Real.exp (L / 2) := by
  have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n
  have hε : (0 : ℝ) < 1 / (c * 2 ^ n) := by positivity
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (h.eventually (gt_mem_nhds hε))
  refine ⟨2 * max X₀ 0, fun L hL => ?_⟩
  have hx : X₀ ≤ L / 2 := by have := le_max_left X₀ 0; linarith
  have hx0 : 0 ≤ L / 2 := by have := le_max_right X₀ 0; linarith
  have h1 := hX₀ (L / 2) hx
  have hE := Real.exp_pos (L / 2)
  have e : Real.exp (-(L / 2)) = (Real.exp (L / 2))⁻¹ := Real.exp_neg _
  rw [e, lt_div_iff₀ (by positivity)] at h1
  have h2 : (L / 2) ^ n * (c * 2 ^ n) < Real.exp (L / 2) := by
    have e3 : (L / 2) ^ n * (c * 2 ^ n) =
        ((L / 2) ^ n * (Real.exp (L / 2))⁻¹ * (c * 2 ^ n)) * Real.exp (L / 2) := by
      field_simp
    rw [e3]
    calc ((L / 2) ^ n * (Real.exp (L / 2))⁻¹ * (c * 2 ^ n)) * Real.exp (L / 2) <
          1 * Real.exp (L / 2) := mul_lt_mul_of_pos_right h1 hE
      _ = Real.exp (L / 2) := one_mul _
  have e2 : c * L ^ n = (L / 2) ^ n * (c * 2 ^ n) := by
    rw [div_pow]; field_simp
  rw [e2]; exact h2.le

lemma Cvv_nonneg : 0 ≤ Cvv := integral_nonneg fun x => sq_nonneg _

lemma sqrt_le_one_add {x : ℝ} (hx : 0 ≤ x) : Real.sqrt x ≤ 1 + x := by
  calc Real.sqrt x ≤ Real.sqrt ((1 + x) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    _ = 1 + x := Real.sqrt_sq (by linarith)

lemma one_div_pow_eq_exp {P : ℝ} (hP : 0 < P) (k : ℕ) :
    1 / P ^ k = Real.exp (-(k * Real.log P)) := by
  rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hP, one_div]

lemma exp_neg_le_one_div_pow {P x : ℝ} (hP : 0 < P) (hL : 0 ≤ Real.log P) (k : ℕ)
    (hx : k * Real.log P ≤ x) : Real.exp (-x) ≤ 1 / P ^ k := by
  rw [one_div_pow_eq_exp hP]
  exact Real.exp_le_exp.mpr (by linarith)

set_option maxHeartbeats 4000000 in
/-- **The reduction error for the family scales**: with `Z = K_Z log P`, `δ = 3Ca⁶/P`,
`ε_E = P⁻¹³`, `T = P⁻¹²` and `ρ ≤ 20P`, for `log P` large and `64 ≤ a ≤ 3 log P` the window
conditions of `BlockHyp` hold, `MC_f ≤ P`, the cold suppression `P^{-(12M+30)}` is below the
cold threshold `ε_E e^{-((4M+5)a+13)}/(2(1+M+2a)²)`, and `ε_B + 2ε_T ≤ a⁻³`. -/
theorem reduction_error_eventually (M c₀ C Cf KZ : ℝ) (hM : 1 ≤ M) (hKZ : 96 ≤ KZ)
    (hC : 0 ≤ C) (hCf : 0 ≤ Cf) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ a P ν ρi : ℝ, 0 < P → L₀ ≤ Real.log P → 64 ≤ a →
      a ≤ 3 * Real.log P → ν ∈ Icc (1 / 2 : ℝ) 1 → 0 ≤ ρi → ρi ≤ 20 * P →
      (21 ≤ KZ * Real.log P ∧ |c₀| + 1 ≤ KZ * Real.log P ∧ 4 * (KZ * Real.log P) ≤ P ∧
        8 * (M + a) * (KZ * Real.log P) ≤ P ∧ 18 * a * (KZ * Real.log P) ≤ P ∧
        3 * C * a ^ 6 / P ≤ 1 / 4 ∧ 2 * Real.exp a * (1 / P ^ 13) ≤ 1 ∧
        KZ * Real.log P + 1 ≤ P ∧ 1 ≤ P ∧ M * Cf ≤ P ∧
        Real.exp (-((12 * M + 30) * Real.log P)) ≤
          1 / P ^ 13 * Real.exp (-((4 * M + 5) * a + 13)) / (2 * (1 + M + 2 * a) ^ 2)) ∧
      blockErr a P c₀ (KZ * Real.log P) (3 * C * a ^ 6 / P) M (1 / 2) (1 / 9) (1 / P ^ 13) +
        2 * tailErrL1 a M ρi (ν * P ^ 2 * (1 / 2)) P Cf (1 / P ^ 12) (KZ * Real.log P - 1) ≤
        1 / a ^ 3 := by
  obtain ⟨Cb, hCb⟩ : ∃ Cb : ℝ, Cb = KZ + M + |c₀| + C + Cf + Crho + Cvv + Cplus + 4 := ⟨_, rfl⟩
  have hCrho := Crho_nonneg
  have hCvv := Cvv_nonneg
  have hCplus := Cplus_pos
  have hCb4 : 4 ≤ Cb := by rw [hCb]; have := abs_nonneg c₀; linarith
  have hCb0 : 0 < Cb := by linarith
  obtain ⟨L₁, hL₁⟩ := eventually_pow_le_exp_half 18 (c := 300000000 * Cb ^ 18) (by positivity)
  refine ⟨max L₁ (max 13 (|c₀| + 1)),
    le_trans (by norm_num) (le_trans (le_max_left _ _) (le_max_right _ _)),
    fun a P ν ρi hP0 hL ha ha3 hν hρ0 hρ => ?_⟩
  set L := Real.log P with hLdef
  have hL13 : 13 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hL1 : 1 ≤ L := by linarith
  have hLc : |c₀| + 1 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hLL₁ : L₁ ≤ L := le_trans (le_max_left _ _) hL
  have hL0 : 0 ≤ L := by linarith
  have hPexp : P = Real.exp L := (Real.exp_log hP0).symm
  have hP1 : 1 ≤ P := by rw [hPexp]; exact Real.one_le_exp hL0
  have hP2 : 2 ≤ P := by
    rw [hPexp]
    have := Real.add_one_le_exp L
    linarith
  have hsP : Real.sqrt P = Real.exp (L / 2) := by
    rw [hPexp, show L = L / 2 + L / 2 by ring, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
    ring_nf
  have hsP1 : Real.sqrt P ≤ P := sqrt_le_self_of_one_le hP1
  set Λ := Cb * L with hΛdef
  have hΛ1 : 1 ≤ Λ := by rw [hΛdef]; nlinarith
  have hΛ0 : 0 < Λ := by linarith
  have hbig : 300000000 * Λ ^ 18 ≤ Real.sqrt P := by
    rw [hsP, hΛdef, mul_pow, ← mul_assoc]; exact hL₁ L hLL₁
  -- the atoms
  have ha0 : 0 < a := by linarith
  have haΛ : a ≤ Λ := by rw [hΛdef]; nlinarith
  set Z := KZ * L with hZdef
  have hZ1 : 96 ≤ Z := by rw [hZdef]; nlinarith
  have hZΛ : Z ≤ Λ := by
    rw [hZdef, hΛdef]
    have : KZ ≤ Cb := by rw [hCb]; have := abs_nonneg c₀; linarith
    nlinarith
  have hMΛ : M ≤ Λ := by
    rw [hΛdef]
    have : M ≤ Cb := by rw [hCb]; have := abs_nonneg c₀; linarith
    nlinarith
  have hcΛ : |c₀| ≤ Λ := by
    rw [hΛdef]
    have : |c₀| ≤ Cb := by rw [hCb]; linarith
    nlinarith [abs_nonneg c₀]
  have hCΛ : C ≤ Λ := by
    rw [hΛdef]
    have : C ≤ Cb := by rw [hCb]; have := abs_nonneg c₀; linarith
    nlinarith
  have hCfΛ : Cf ≤ Λ := by
    rw [hΛdef]
    have : Cf ≤ Cb := by rw [hCb]; have := abs_nonneg c₀; linarith
    nlinarith
  have hCbΛ : Cb ≤ Λ := by rw [hΛdef]; nlinarith
  have hCrΛ : Real.sqrt Crho ≤ Λ := by
    have := sqrt_le_one_add hCrho
    have : 1 + Crho ≤ Cb := by rw [hCb]; have := abs_nonneg c₀; linarith
    linarith
  have hCrΛ' : Crho ≤ Λ := by
    have : Crho ≤ Cb := by rw [hCb]; have := abs_nonneg c₀; linarith
    linarith
  have hCpΛ : Real.sqrt Cplus ≤ Λ := by
    have := sqrt_le_one_add hCplus.le
    have : 1 + Cplus ≤ Cb := by rw [hCb]; have := abs_nonneg c₀; linarith
    linarith
  have hCvΛ : Real.sqrt Cvv ≤ Λ := by
    have := sqrt_le_one_add hCvv
    have : 1 + Cvv ≤ Cb := by rw [hCb]; have := abs_nonneg c₀; linarith
    linarith
  -- the powers of `Λ` against `√P`
  have hΛk : ∀ {k : ℕ}, k ≤ 18 → 300000000 * Λ ^ k ≤ Real.sqrt P := fun hk =>
    le_trans (by gcongr) hbig
  have hδ0 : 0 ≤ 3 * C * a ^ 6 / P := by positivity
  have hδ : 3 * C * a ^ 6 / P ≤ 3 * Λ ^ 7 / P := by
    refine div_le_div_of_nonneg_right ?_ hP0.le
    calc 3 * C * a ^ 6 = 3 * (C * a ^ 6) := by ring
      _ ≤ 3 * (Λ * Λ ^ 6) := by gcongr
      _ = 3 * Λ ^ 7 := by ring
  -- the exponentials
  have he2 : Real.exp (-(Z / 2)) ≤ 1 / P ^ 2 :=
    exp_neg_le_one_div_pow hP0 hL0 2 (by rw [hZdef]; push_cast; nlinarith)
  have he23 : Real.exp (-(2 * Z / 3)) ≤ 1 / P ^ 4 :=
    exp_neg_le_one_div_pow hP0 hL0 4 (by rw [hZdef]; push_cast; nlinarith)
  have he3 : Real.exp (-(Z / 3)) ≤ 1 / P ^ 2 :=
    exp_neg_le_one_div_pow hP0 hL0 2 (by rw [hZdef]; push_cast; nlinarith)
  have he48 : Real.exp (-((Z - 1) / 48)) ≤ 2 / P ^ 2 := by
    have e : -((Z - 1) / 48) = 1 / 48 + -(Z / 48) := by ring
    rw [e, Real.exp_add]
    have h1 : Real.exp (1 / 48) ≤ 2 := by
      have := Real.log_two_gt_d9
      calc Real.exp (1 / 48) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr (by linarith)
        _ = 2 := Real.exp_log (by norm_num)
    have h2 : Real.exp (-(Z / 48)) ≤ 1 / P ^ 2 :=
      exp_neg_le_one_div_pow hP0 hL0 2 (by rw [hZdef]; push_cast; nlinarith)
    calc Real.exp (1 / 48) * Real.exp (-(Z / 48)) ≤ 2 * (1 / P ^ 2) := by gcongr
      _ = 2 / P ^ 2 := by ring
  have hea : Real.exp a ≤ P ^ 3 := by
    rw [hPexp, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by push_cast; linarith)
  have hP9 : 2 ≤ P ^ 9 := by
    calc (2 : ℝ) ≤ P := hP2
      _ = P ^ 1 := (pow_one P).symm
      _ ≤ P ^ 9 := pow_le_pow_right₀ hP1 (by norm_num)
  have hεa : 2 * Real.exp a * (1 / P ^ 13) ≤ 1 / P := by
    calc 2 * Real.exp a * (1 / P ^ 13) ≤ 2 * P ^ 3 * (1 / P ^ 13) := by gcongr
      _ = 2 / P ^ 9 * (1 / P) := by field_simp
      _ ≤ 1 * (1 / P) := by
          gcongr
          rw [div_le_one (by positivity)]; exact hP9
      _ = 1 / P := one_mul _
  have hεa1 : 2 * Real.exp a * (1 / P ^ 13) ≤ 1 :=
    hεa.trans (by rw [div_le_one hP0]; exact hP1)
  have hεP : 1 / P ^ 13 ≤ 1 / P ^ 4 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hP1 (by norm_num))
  have hT : Real.sqrt (1 / P ^ 12) ≤ 1 / P ^ 6 := by
    rw [show (1 : ℝ) / P ^ 12 = (1 / P ^ 6) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  -- the window
  have hw2 : ∀ {x : ℝ}, x ≤ 18 * Λ ^ 2 → x ≤ P := by
    intro x hx
    have := hΛk (k := 2) (by norm_num)
    linarith
  have hMCf : M * Cf ≤ P := by
    have h1 := hΛk (k := 2) (by norm_num)
    have h2 : M * Cf ≤ Λ * Λ := mul_le_mul hMΛ hCfΛ hCf hΛ0.le
    nlinarith
  have hcold : Real.exp (-((12 * M + 30) * L)) ≤
      1 / P ^ 13 * Real.exp (-((4 * M + 5) * a + 13)) / (2 * (1 + M + 2 * a) ^ 2) := by
    have hR0 : 0 < 1 + M + 2 * a := by linarith
    have hR2 : 2 * (1 + M + 2 * a) ^ 2 ≤ Real.exp L := by
      have h1 : 1 + M + 2 * a ≤ 4 * Λ := by linarith
      have h2 : 2 * (1 + M + 2 * a) ^ 2 ≤ 32 * Λ ^ 2 := by nlinarith
      have h3 := hΛk (k := 2) (by norm_num)
      rw [← hPexp]; nlinarith
    rw [one_div_pow_eq_exp hP0 13, ← hLdef, ← Real.exp_add, le_div_iff₀ (by positivity)]
    calc Real.exp (-((12 * M + 30) * L)) * (2 * (1 + M + 2 * a) ^ 2)
        ≤ Real.exp (-((12 * M + 30) * L)) * Real.exp L := by gcongr
      _ = Real.exp (-((12 * M + 30) * L) + L) := by rw [Real.exp_add]
      _ ≤ _ := by
          apply Real.exp_le_exp.mpr
          push_cast
          nlinarith [mul_le_mul_of_nonneg_left ha3 (by linarith : (0 : ℝ) ≤ 4 * M + 5)]
  refine ⟨⟨by linarith, by rw [hZdef]; nlinarith, hw2 (by nlinarith),
    hw2 (by nlinarith), hw2 (by nlinarith), ?_, hεa1, hw2 (by nlinarith), hP1, hMCf, hcold⟩, ?_⟩
  · refine hδ.trans ?_
    rw [div_le_iff₀ hP0]
    have := hΛk (k := 7) (by norm_num)
    nlinarith
  -- the errors
  have hB := blockErr_le (c₀ := c₀) hΛ1 hP1 ha haΛ (by linarith) hZΛ (by linarith) hMΛ hcΛ hCrΛ
    hCrΛ' hCpΛ hCvΛ hδ0 hδ (by positivity) hεa hεP he2 he23 he3
  have hKE0 : 0 ≤ ν * P ^ 2 * (1 / 2) := by have := hν.1; positivity
  have hKE : ν * P ^ 2 * (1 / 2) ≤ P ^ 2 := by
    have := hν.2; have := sq_nonneg P; nlinarith
  have hTl := tailErrL1_le (a := a) (M := M) (Kf := P) (Z₁ := Z - 1) hΛ1 hP1 ha (by linarith)
    hMΛ hKE0 hKE hP0.le le_rfl hCf hCfΛ hρ0 hρ hT he48 hCrΛ hCvΛ
  have hX0 : 0 ≤ Λ ^ 15 / Real.sqrt P := by positivity
  have hsum : blockErr a P c₀ Z (3 * C * a ^ 6 / P) M (1 / 2) (1 / 9) (1 / P ^ 13) +
      2 * tailErrL1 a M ρi (ν * P ^ 2 * (1 / 2)) P Cf (1 / P ^ 12) (Z - 1) ≤
      300000000 * (Λ ^ 15 / Real.sqrt P) := by linarith
  refine hsum.trans ?_
  have hsP0 : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP0
  have h1 : 300000000 * (Λ ^ 15 / Real.sqrt P) ≤ 1 / Λ ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at *
    rw [mul_div_assoc', div_le_div_iff₀ hsP0 (by positivity)]
    have e : 300000000 * Λ ^ 15 * Λ ^ 3 = 300000000 * Λ ^ 18 := by ring
    rw [e, one_mul]; exact hbig
  refine h1.trans ?_
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ ha0.le haΛ 3)

end Errors

section FamilyFacts

variable {K K' : ℝ → ℝ → ℝ}

lemma abs_sqrt_sub_one_le {t : ℝ} (ht : 0 ≤ t) : |Real.sqrt t - 1| ≤ |t - 1| := by
  have hs := Real.sqrt_nonneg t
  have hss : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht
  rcases le_total t 1 with h | h
  · have h1 : Real.sqrt t ≤ 1 := by
      have := Real.sqrt_le_sqrt h; rwa [Real.sqrt_one] at this
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    nlinarith
  · have h1 : 1 ≤ Real.sqrt t := by
      have := Real.sqrt_le_sqrt h; rwa [Real.sqrt_one] at this
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    nlinarith

/-- Relative errors of two positive factors pass to the square root of the product. -/
lemma sqrt_mul_rel_le {q θ q' f' ε : ℝ} (hq : 0 < q) (hθ : 0 < θ) (hq' : 0 ≤ q') (hf' : 0 ≤ f')
    (h1 : |q' / q - 1| ≤ ε) (h2 : |f' / θ - 1| ≤ ε) (hε1 : ε ≤ 1) :
    |Real.sqrt (q' * f') - Real.sqrt (q * θ)| ≤ 3 * ε * Real.sqrt (q * θ) := by
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans h1
  obtain ⟨rq, hrq⟩ : ∃ rq, rq = q' / q := ⟨_, rfl⟩
  obtain ⟨rf, hrf⟩ : ∃ rf, rf = f' / θ := ⟨_, rfl⟩
  rw [← hrq] at h1
  rw [← hrf] at h2
  have e : q' * f' = (q * θ) * (rq * rf) := by
    rw [hrq, hrf]; field_simp
  have hr : 0 ≤ rq * rf := by rw [hrq, hrf]; positivity
  rw [e, Real.sqrt_mul (by positivity) (rq * rf)]
  have e1 : Real.sqrt (q * θ) * Real.sqrt (rq * rf) - Real.sqrt (q * θ) =
      Real.sqrt (q * θ) * (Real.sqrt (rq * rf) - 1) := by ring
  rw [e1, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_comm (3 * ε)]
  refine mul_le_mul_of_nonneg_left ((abs_sqrt_sub_one_le hr).trans ?_) (Real.sqrt_nonneg _)
  have e2 : rq * rf - 1 = (rq - 1) * (rf - 1) + (rq - 1) + (rf - 1) := by ring
  rw [e2]
  calc |(rq - 1) * (rf - 1) + (rq - 1) + (rf - 1)| ≤
        |(rq - 1) * (rf - 1)| + |rq - 1| + |rf - 1| := abs_add_three _ _ _
    _ ≤ ε * ε + ε + ε := by
        rw [abs_mul]
        have := abs_nonneg (rq - 1)
        have := abs_nonneg (rf - 1)
        gcongr
    _ ≤ 3 * ε := by nlinarith

lemma AsmFacts.integrableOn_R_Ioi {β ν : ℝ} {y : V5} (Fa : AsmFacts K K' β ν y) :
    IntegrableOn (asmR K K' β ν y) (Ioi 0) := by
  have h1 := (Fa.intervalIntegrable_R le_rfl (by norm_num : (0 : ℝ) ≤ 2)).1
  have h2 := h1.union Fa.far_integrable
  rwa [Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 2)] at h2

lemma momQF_affine {β ν : ℝ} {y : V5} {Ps : ℝ} (hPs : 0 < Ps) (ξ : ℝ) :
    momQ K K' β ν y Ps (innerC0 + Ps * (ξ - 1)) * momF K K' β ν y Ps (innerC0 + Ps * (ξ - 1)) =
      1 / (ν * Ps ^ 2) * asmR K K' β ν y ξ := by
  have e : 1 + (innerC0 + Ps * (ξ - 1) - innerC0) / Ps = ξ := by
    rw [show innerC0 + Ps * (ξ - 1) - innerC0 = Ps * (ξ - 1) by ring,
      mul_div_cancel_left₀ _ hPs.ne']; ring
  unfold momQ momF asmR; rw [e]; ring

lemma rpow_neg_thirteen {Ps : ℝ} (hPs : 0 < Ps) : Ps ^ (-(13 : ℝ)) = 1 / Ps ^ 13 := by
  rw [Real.rpow_neg hPs.le, show (13 : ℝ) = ((13 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    one_div]

set_option maxHeartbeats 2000000 in
/-- **The profile mass outside the window**: `∫_{(0,x(-Z₁)] ∪ [x(Z₁),∞)} ν⁻¹e^wf ≤ P⁻¹²` for
`Z₁ ≥ K_N log P`, from the inner tails of `ext_tails` by the affine change of variables. -/
theorem family_tail_mass {β ν : ℝ} {y : V5} (Fa : AsmFacts K K' β ν y) {Ps Z₁ KN : ℝ}
    (hPs : 0 < Ps) (hKZ : KN * Real.log Ps ≤ Z₁) (hKN0 : 0 < KN * Real.log Ps)
    (hc0 : innerC0 - Ps < -(KN * Real.log Ps))
    (htail : (∫ η in (innerC0 - Ps)..(-(KN * Real.log Ps)),
        momQ K K' β ν y Ps η * momF K K' β ν y Ps η) +
      (∫ η in Ioi (KN * Real.log Ps), momQ K K' β ν y Ps η * momF K K' β ν y Ps η) ≤
        Ps ^ (-(13 : ℝ)))
    {F : ℝ → ℝ} (hF : ∀ x, 0 < x → F x = asmR K K' β ν y x) :
    IntegrableOn (fun x => ν⁻¹ * F x) (Ioi 0 ∩ tailSet Ps innerC0 Z₁) ∧
      ∫ x in Ioi 0 ∩ tailSet Ps innerC0 Z₁, ν⁻¹ * F x ≤ 1 / Ps ^ 12 := by
  have hν0 : 0 < ν := by linarith [Fa.hν.1]
  set L := KN * Real.log Ps with hLdef
  have hRi := Fa.integrableOn_R_Ioi
  have hFi : IntegrableOn (fun x => ν⁻¹ * F x) (Ioi 0) :=
    IntegrableOn.congr_fun (Integrable.const_mul hRi ν⁻¹) (fun x hx => by rw [hF x hx])
      measurableSet_Ioi
  have hS : MeasurableSet (Ioi (0 : ℝ) ∩ tailSet Ps innerC0 Z₁) :=
    measurableSet_Ioi.inter (measurableSet_tailSet _ _ _)
  refine ⟨hFi.mono_set inter_subset_left, ?_⟩
  set x₁ := xof Ps innerC0 (-L) with hx₁
  set x₂ := xof Ps innerC0 L with hx₂
  have hx₁0 : 0 < x₁ := by
    rw [hx₁]; unfold xof
    have : -1 < (-L - innerC0) / Ps := by rw [lt_div_iff₀ hPs]; linarith
    linarith
  have hx₁₂ : x₁ < x₂ := by
    rw [hx₁, hx₂]; unfold xof
    have := div_lt_div_of_pos_right (show -L - innerC0 < L - innerC0 by linarith) hPs
    linarith
  -- the larger tail set
  have hsub : Ioi 0 ∩ tailSet Ps innerC0 Z₁ ⊆ Ioi 0 ∩ tailSet Ps innerC0 L := by
    rintro x ⟨h0, h | h⟩
    · refine ⟨h0, Or.inl (le_trans (mem_Iic.mp h) ?_)⟩
      unfold xof
      have := div_le_div_of_nonneg_right (show -Z₁ - innerC0 ≤ -L - innerC0 by linarith) hPs.le
      linarith
    · refine ⟨h0, Or.inr (le_trans ?_ (mem_Ici.mp h))⟩
      unfold xof
      have := div_le_div_of_nonneg_right (show L - innerC0 ≤ Z₁ - innerC0 by linarith) hPs.le
      linarith
  have hS' : Ioi 0 ∩ tailSet Ps innerC0 L = Ioc 0 x₁ ∪ Ici x₂ := by
    ext x
    simp only [tailSet, mem_inter_iff, mem_Ioi, mem_union, mem_Iic, mem_Ici, mem_Ioc]
    constructor
    · rintro ⟨h0, h | h⟩
      · exact Or.inl ⟨h0, h⟩
      · exact Or.inr h
    · rintro (⟨h0, h⟩ | h)
      · exact ⟨h0, Or.inl h⟩
      · exact ⟨by linarith, Or.inr h⟩
  have hnn : ∀ᵐ x ∂(volume.restrict (Ioi 0 ∩ tailSet Ps innerC0 L)), 0 ≤ ν⁻¹ * F x := by
    refine (ae_restrict_iff' (measurableSet_Ioi.inter (measurableSet_tailSet _ _ _))).mpr
      (ae_of_all _ fun x hx => ?_)
    rw [hF x hx.1]
    exact mul_nonneg (inv_nonneg.mpr hν0.le) (Fa.R_nonneg (le_of_lt hx.1))
  have h1 : ∫ x in Ioi 0 ∩ tailSet Ps innerC0 Z₁, ν⁻¹ * F x ≤
      ∫ x in Ioi 0 ∩ tailSet Ps innerC0 L, ν⁻¹ * F x :=
    setIntegral_mono_set (hFi.mono_set inter_subset_left) hnn (Eventually.of_forall hsub)
  refine h1.trans ?_
  -- the change of variables
  have h2 : ∫ x in Ioi 0 ∩ tailSet Ps innerC0 L, ν⁻¹ * F x =
      ν⁻¹ * ((∫ x in (0 : ℝ)..x₁, asmR K K' β ν y x) + ∫ x in Ioi x₂, asmR K K' β ν y x) := by
    have e1 : ∫ x in Ioi 0 ∩ tailSet Ps innerC0 L, ν⁻¹ * F x =
        ∫ x in Ioi 0 ∩ tailSet Ps innerC0 L, ν⁻¹ * asmR K K' β ν y x :=
      setIntegral_congr_fun (measurableSet_Ioi.inter (measurableSet_tailSet _ _ _))
        fun x hx => by rw [hF x hx.1]
    rw [e1, integral_const_mul, hS']
    congr 1
    have hd : Disjoint (Ioc 0 x₁) (Ici x₂) := by
      rw [Set.disjoint_left]
      intro x hx hx'
      have := hx.2; have := mem_Ici.mp hx'; linarith
    rw [setIntegral_union hd measurableSet_Ici (hRi.mono_set Ioc_subset_Ioi_self)
      (hRi.mono_set (fun x hx => lt_of_lt_of_le (hx₁0.trans hx₁₂) (mem_Ici.mp hx))),
      intervalIntegral.integral_of_le hx₁0.le, integral_Ici_eq_integral_Ioi]
  rw [h2]
  have hcv1 := integral_interval_affine (fun η => momQ K K' β ν y Ps η * momF K K' β ν y Ps η) hPs
    innerC0 0 x₁
  have e0 : innerC0 + Ps * (0 - 1) = innerC0 - Ps := by ring
  have ex1 : innerC0 + Ps * (x₁ - 1) = -L := by
    rw [hx₁]; unfold xof; field_simp; ring
  rw [e0, ex1] at hcv1
  simp only [momQF_affine hPs] at hcv1
  rw [intervalIntegral.integral_const_mul] at hcv1
  have hcv2 := integral_Ioi_affine (fun η => momQ K K' β ν y Ps η * momF K K' β ν y Ps η) hPs
    innerC0 x₂
  have ex2 : innerC0 + Ps * (x₂ - 1) = L := by
    rw [hx₂]; unfold xof; field_simp; ring
  rw [ex2] at hcv2
  simp only [momQF_affine hPs] at hcv2
  rw [integral_const_mul] at hcv2
  have hI1 : ∫ x in (0 : ℝ)..x₁, asmR K K' β ν y x = ν * Ps *
      ∫ η in (innerC0 - Ps)..(-L), momQ K K' β ν y Ps η * momF K K' β ν y Ps η := by
    rw [hcv1]; field_simp
  have hI2 : ∫ x in Ioi x₂, asmR K K' β ν y x = ν * Ps *
      ∫ η in Ioi L, momQ K K' β ν y Ps η * momF K K' β ν y Ps η := by
    rw [hcv2]; field_simp
  rw [hI1, hI2]
  rw [rpow_neg_thirteen hPs] at htail
  have e3 : ν⁻¹ * (ν * Ps * (∫ η in (innerC0 - Ps)..(-L),
      momQ K K' β ν y Ps η * momF K K' β ν y Ps η) + ν * Ps *
      ∫ η in Ioi L, momQ K K' β ν y Ps η * momF K K' β ν y Ps η) =
      Ps * ((∫ η in (innerC0 - Ps)..(-L), momQ K K' β ν y Ps η * momF K K' β ν y Ps η) +
        ∫ η in Ioi L, momQ K K' β ν y Ps η * momF K K' β ν y Ps η) := by
    field_simp
  rw [e3]
  calc Ps * ((∫ η in (innerC0 - Ps)..(-L), momQ K K' β ν y Ps η * momF K K' β ν y Ps η) +
        ∫ η in Ioi L, momQ K K' β ν y Ps η * momF K K' β ν y Ps η) ≤ Ps * (1 / Ps ^ 13) :=
        mul_le_mul_of_nonneg_left htail hPs.le
    _ = 1 / Ps ^ 12 := by field_simp

lemma asmP_sq_half {β ν : ℝ} {y : V5} {ξm : ℝ} (hν : 0 < ν) :
    ν * asmP K K' β ν y ξm ^ 2 * (1 / 2) = Real.exp (asmW K K' β ν y ξm) := by
  unfold asmP
  rw [Real.sq_sqrt (by positivity)]
  field_simp

/-- `E = e^w ≤ νP²/2`: the maximum scale is the maximum of `e^w`. -/
lemma family_hEb {β ν : ℝ} {y : V5} {ξm : ℝ} (hν : 0 < ν)
    (hmax : ∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξm) (x : ℝ) :
    profE K K' β ν y x ≤ ν * asmP K K' β ν y ξm ^ 2 * (1 / 2) := by
  rw [asmP_sq_half hν]
  unfold profE
  exact Real.exp_le_exp.mpr (hmax _ (le_max_right _ _))

lemma profE_xof {β ν : ℝ} {y : V5} {Ps η : ℝ} (hx : 0 ≤ xof Ps innerC0 η) :
    profE K K' β ν y (xof Ps innerC0 η) / (ν * Ps ^ 2) = momQ K K' β ν y Ps η := by
  have hx' : 0 ≤ 1 + (η - innerC0) / Ps := hx
  unfold profE momQ xof
  rw [max_eq_left hx']

/-- The relative error of the reaction in the window (`BlockHyp.hq`). -/
lemma family_hq {β ν : ℝ} {y : V5} {Ps Z ε δ : ℝ}
    (hx : ∀ η ∈ Icc (-Z) Z, 0 ≤ xof Ps innerC0 η)
    (hrel : ∀ η ∈ Icc (-Z) Z, |momQ K K' β ν y Ps η / innerQ η - 1| ≤ ε) (hεδ : ε ≤ δ) :
    ∀ η ∈ Icc (-Z) Z,
      |profE K K' β ν y (xof Ps innerC0 η) / (ν * Ps ^ 2) - innerQ η| ≤ δ * innerQ η := by
  intro η hη
  rw [profE_xof (hx η hη)]
  have hq := innerQ_pos' η
  have e : momQ K K' β ν y Ps η - innerQ η = innerQ η * (momQ K K' β ν y Ps η / innerQ η - 1) := by
    field_simp
  rw [e, abs_mul, abs_of_pos hq, mul_comm δ]
  exact mul_le_mul_of_nonneg_left ((hrel η hη).trans hεδ) hq.le

/-- The relative error of the gauge weight in the window (`BlockHyp.hw`). -/
lemma family_hw {β ν : ℝ} {y : V5} (Fa : AsmFacts K K' β ν y) {Ps Z ε δ : ℝ} (hν : 0 < ν)
    (hPs : 0 < Ps) (hx : ∀ η ∈ Icc (-Z) Z, 0 ≤ xof Ps innerC0 η)
    (hrel : ∀ η ∈ Icc (-Z) Z, |momQ K K' β ν y Ps η / innerQ η - 1| ≤ ε ∧
      |momF K K' β ν y Ps η / innerTheta η - 1| ≤ ε)
    (hε1 : ε ≤ 1) (hεδ : 3 * ε ≤ δ) {F : ℝ → ℝ}
    (hF : ∀ x, F x = profE K K' β ν y x * asmF K K' β ν y (max x 0)) :
    ∀ η ∈ Icc (-Z) Z, |Real.sqrt (ν⁻¹ * F (xof Ps innerC0 η)) / Ps - uVec η| ≤ δ * uVec η := by
  intro η hη
  have hx0 := hx η hη
  have hx' : 0 ≤ 1 + (η - innerC0) / Ps := hx0
  have hQ0 : 0 ≤ momQ K K' β ν y Ps η := by unfold momQ; positivity
  have hF0 : 0 ≤ momF K K' β ν y Ps η := (Fa.fpos _ hx').le
  have e : Real.sqrt (ν⁻¹ * F (xof Ps innerC0 η)) / Ps =
      Real.sqrt (momQ K K' β ν y Ps η * momF K K' β ν y Ps η) := by
    have e1 : ν⁻¹ * F (xof Ps innerC0 η) / Ps ^ 2 =
        momQ K K' β ν y Ps η * momF K K' β ν y Ps η := by
      rw [hF]
      unfold profE momQ momF xof
      rw [max_eq_left hx']
      field_simp
    rw [← e1, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hPs.le]
  have hu : uVec η = Real.sqrt (innerQ η * innerTheta η) := rfl
  rw [e, hu]
  obtain ⟨h1, h2⟩ := hrel η hη
  refine (sqrt_mul_rel_le (innerQ_pos' η) (innerTheta_pos η) hQ0 hF0 h1 h2 hε1).trans ?_
  exact mul_le_mul_of_nonneg_right hεδ (Real.sqrt_nonneg _)

/-- The reaction mass on the hot side of the window (`BlockHyp.hmass`). -/
lemma family_hmass {β ν : ℝ} {y : V5} {Ps Z : ℝ} (hPs : 0 < Ps)
    (hxc : 0 ≤ xof Ps innerC0 (-Z)) (hZ0 : 0 ≤ Z) (hZP : Z + 1 ≤ Ps)
    (hhot : ∀ η ∈ Icc 0 Ps, 1 / 9 ≤ momQ K K' β ν y Ps η) :
    ∀ η ∈ Icc 20 (Z + 1), 1 / 9 ≤ profE K K' β ν y (xof Ps innerC0 η) / (ν * Ps ^ 2) := by
  intro η hη
  have hx : 0 ≤ xof Ps innerC0 η := by
    refine hxc.trans ?_
    unfold xof
    have := div_le_div_of_nonneg_right (show -Z - innerC0 ≤ η - innerC0 by linarith [hη.1])
      hPs.le
    linarith
  rw [profE_xof hx]
  exact hhot η ⟨by linarith [hη.1], by linarith [hη.2]⟩

/-- The cold suppression up to the cold cut (`BlockHyp.hcold`): `E ≤ ε_c` there as soon as
`P^{-N} ≤ ε_c`. -/
lemma family_hcold {β ν : ℝ} {y : V5} {Ps Z KN N εc : ℝ} (hPs : 0 < Ps)
    (hKZ : KN * Real.log Ps ≤ Z)
    (hcold : ∀ ξ ∈ Icc 0 (1 + (-(KN * Real.log Ps) - innerC0) / Ps),
      Real.exp (asmW K K' β ν y ξ) ≤ Ps ^ (-N))
    (hNε : Real.exp (-(N * Real.log Ps)) ≤ εc) :
    ∀ x ∈ Icc 0 (xof Ps innerC0 (-Z)), profE K K' β ν y x ≤ εc := by
  intro x hx
  have hrp : Ps ^ (-N) = Real.exp (-(N * Real.log Ps)) := by
    rw [Real.rpow_def_of_pos hPs]; congr 1; ring
  unfold profE
  rw [max_eq_left hx.1]
  refine ((hcold x ⟨hx.1, hx.2.trans ?_⟩).trans_eq hrp).trans hNε
  unfold xof
  have := div_le_div_of_nonneg_right (show -Z - innerC0 ≤ -(KN * Real.log Ps) - innerC0 by
    linarith) hPs.le
  linarith

lemma family_hρ {ν : ℝ} (hν : 0 < ν) {F : ℝ → ℝ} {Q : ℝ} (hQ : 0 ≤ Q)
    (hFb : ∀ x, F x ≤ 100 * ν * Q ^ 2) (x : ℝ) : Real.sqrt (ν⁻¹ * F x) ≤ 10 * Q := by
  calc Real.sqrt (ν⁻¹ * F x) ≤ Real.sqrt ((10 * Q) ^ 2) := by
        apply Real.sqrt_le_sqrt
        have := hFb x
        calc ν⁻¹ * F x ≤ ν⁻¹ * (100 * ν * Q ^ 2) :=
              mul_le_mul_of_nonneg_left this (inv_nonneg.mpr hν.le)
          _ = (10 * Q) ^ 2 := by field_simp; ring
    _ = 10 * Q := Real.sqrt_sq (by positivity)

/-- The constant of the fuel adjoint point bound on the annulus `|z| ≥ a/M`. -/
lemma fuel_const_le {a z p r C₁ M : ℝ} (ha : 1 ≤ a) (hM : 1 ≤ M) (hz : a / M ≤ z) (hp0 : 0 ≤ p)
    (hp : p ≤ C₁) (hr0 : 0 ≤ r) (hr : r ≤ 1 + C₁) :
    (1 + 5 * a * p ^ 4 / z ^ 4) + (1 + 116352 * r ^ 4 / (a + z) ^ 3) ≤
      2 + 5 * M ^ 4 * C₁ ^ 4 + 116352 * (1 + C₁) ^ 4 := by
  have ha0 : 0 < a := by linarith
  have hM0 : 0 < M := by linarith
  have hM0' : M ≠ 0 := hM0.ne'
  have hz0 : 0 < z := lt_of_lt_of_le (div_pos ha0 hM0) hz
  have h1 : 5 * a * p ^ 4 / z ^ 4 ≤ 5 * M ^ 4 * C₁ ^ 4 := by
    rw [div_le_iff₀ (by positivity)]
    have hz4 : (a / M) ^ 4 ≤ z ^ 4 := pow_le_pow_left₀ (by positivity) hz 4
    have hp4 : p ^ 4 ≤ C₁ ^ 4 := pow_le_pow_left₀ hp0 hp 4
    have ha4 : a ≤ a ^ 4 := by
      calc a = a ^ 1 := (pow_one a).symm
        _ ≤ a ^ 4 := pow_le_pow_right₀ ha (by norm_num)
    have hC4 : 0 ≤ C₁ ^ 4 := by have := hp0.trans hp; positivity
    have e : M ^ 4 * (a / M) ^ 4 = a ^ 4 := by field_simp
    calc 5 * a * p ^ 4 ≤ 5 * a ^ 4 * C₁ ^ 4 := by gcongr
      _ = 5 * M ^ 4 * C₁ ^ 4 * (a / M) ^ 4 := by rw [← e]; ring
      _ ≤ 5 * M ^ 4 * C₁ ^ 4 * z ^ 4 := by gcongr
  have h2 : 116352 * r ^ 4 / (a + z) ^ 3 ≤ 116352 * (1 + C₁) ^ 4 := by
    rw [div_le_iff₀ (by positivity)]
    have hr4 : r ^ 4 ≤ (1 + C₁) ^ 4 := pow_le_pow_left₀ hr0 hr 4
    have h3 : 1 ≤ (a + z) ^ 3 := one_le_pow₀ (by linarith)
    have h4 : 0 ≤ (1 + C₁) ^ 4 := by have := hr0.trans hr; positivity
    calc 116352 * r ^ 4 ≤ 116352 * (1 + C₁) ^ 4 * 1 := by rw [mul_one]; gcongr
      _ ≤ 116352 * (1 + C₁) ^ 4 * (a + z) ^ 3 := by gcongr
  linarith

end FamilyFacts

end ThermoBlowup
