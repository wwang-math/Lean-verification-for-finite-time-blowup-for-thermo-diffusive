/-
Copyright (c) 2026. All rights reserved.

# The operator-norm reduction with the block error `N(a)/P`

`red_opnorm_core_P` and `red_opnorm_P` are `red_opnorm_core` and `red_opnorm_L1` with the block
estimate `red_block_core_P` (`RedBlockP.lean`): the hot remainder through the `L¹` size of the
source, so that the block error `blockErrP` is a fixed polynomial over `P`.
-/
import ThermoBlowup.RedBlockP
import ThermoBlowup.RedTailsL1

open MeasureTheory Set Filter Topology Complex
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup

local notation "L2R" => Lp ℂ 2 (volume : Measure ℝ)

section OpNormP

variable {a ν P c₀ Z δ M Qinf ch εE : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

lemma blockErrP_nonneg {μ : ℝ} {z : ℂ} {E F : ℝ → ℝ} {L₁ Cc : ℝ}
    (B : BlockHyp a ν μ P c₀ Z δ M Qinf ch εE z E F) (hL₁ : 0 ≤ L₁) (hCc : 0 ≤ Cc) :
    0 ≤ blockErrP a P c₀ Z δ M Qinf ch εE L₁ Cc := by
  have hD := fuelD_nonneg B
  have := B.hZ0; have := B.hP0; have := B.ha0; have := B.hεE; have := B.hM; have := B.hδ0
  have := Crho_nonneg
  have ha1 : 0 < a - 3 / 2 := by linarith [B.ha]
  have hMa : 0 ≤ M + a := by linarith
  have hs : 0 ≤ 9 * a * Z / (2 * P) + δ := by positivity
  simp only [blockErrP]
  positivity

set_option maxHeartbeats 4000000 in
/-- **The operator-norm reduction estimate with the block error `N(a)/P`, core form** (block
inputs as in `red_block_core_P`,
tail point constants `K_s`, `K_n`):
`‖U Ŝ_z U⁻¹ - S₀ - c_out(z)(v ⊗ u)‖ ≤ ε_B + 2ε_T` with
`ε_T = (3(1 + 8K_E/a) + 2C_fK_E/a)ρ(∫_S r)^{1/2} + O(e^{-Z₁/48})`. -/
theorem red_opnorm_core_P (Pr : CoupledProfile) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    {Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2.le Pr.Vm) (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) Φ)
    {z : ℂ} (hzΓ : z ∈ nonEig (ouGenLin ha)) (hzΓ' : conj z ∈ nonEig (ouGenLin ha))
    (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm))
    (B : BlockHyp a ν Pr.μ P c₀ Z δ M Qinf ch εE z Pr.E Pr.F) (hΦP : ‖Φ z‖ ≤ P)
    (hz0 : z ≠ 0) (hzM : a ≤ M * ‖z‖)
    (hTS : ∀ (φ : ouDomain ha) (Fv : 𝓗) (Fr : ℝ → ℂ), conj z • (φ : 𝓗) - ouGenLin ha φ = Fv →
      (Fv : ℝ → ℂ) =ᵐ[ouMeasure a] Fr → Continuous Fr → (∀ x, x ≤ xof P c₀ (-Z) → Fr x = 0) →
      (∀ x, xof P c₀ Z ≤ x → Fr x = 0) → ∀ x, xof P c₀ (-Z) ≤ x →
        Real.exp (-(a * x ^ 2) / 4) * ‖ouRep ha (φ : 𝓗) x‖ ≤ 3 * (M * ‖Fv‖))
    (hEz : ∀ x ∈ Icc 0 (xof P c₀ (-Z)), Pr.E x ≤ ‖z‖ * (M / a) * εE)
    {L₁ Cc : ℝ}
    {gm gm1 gm2 : ℝ → ℂ} (hm : ∀ x, HasDerivAt gm (gm1 x) x) (hm1 : ∀ x, HasDerivAt gm1 (gm2 x) x)
    (hgode : ∀ x, 1 / 2 ≤ x → gm2 x + ((a * x : ℝ) : ℂ) * gm1 x = (z - a) * gm x)
    (hgnz : ∀ x, gm x ≠ 0) (hgU : ∀ x, 1 / 2 ≤ x → ‖gm1 x / gm x + ((a * x : ℝ) : ℂ)‖ ≤ M)
    (hrec : recU1 a (z - a) = gm1 1 / gm 1)
    (hVU : evenV 1 a (z - a) (xof P c₀ (-Z)) - gm1 (xof P c₀ (-Z)) / gm (xof P c₀ (-Z)) ≠ 0)
    (hĉ : ‖chatC a ν Pr.μ z gm gm1 (xof P c₀ (-Z)) - cOut a ν Pr.μ z‖ ≤ L₁)
    (hc1 : ‖cOut a ν Pr.μ z‖ ≤ Cc)
    {Ks Kn : ℝ} (hKs : 0 ≤ Ks) (hKn : 0 ≤ Kn)
    (hsup : ∀ (Y : 𝓗) (x : ℝ), 0 ≤ x → ‖conjRep ha (Γ z Y) x‖ ≤ Ks * ‖Y‖)
    (hsupc : ∀ (A : 𝓗) (x : ℝ), 0 ≤ x → ‖conjRep ha (Γ (conj z) A) x‖ ≤ Ks * ‖A‖)
    (hnc : ∀ A : 𝓗, ‖Γ (conj z) A‖ ≤ Kn * ‖A‖)
    {Z₁ ρi T Cf : ℝ} (hZ₁ : 0 ≤ Z₁) (hZ₁Z : Z₁ + 1 ≤ Z)
    (hρ : ∀ x, 0 < x → Real.sqrt (ν⁻¹ * Pr.F x) ≤ ρi)
    (hTi : IntegrableOn (fun x => ν⁻¹ * Pr.F x) (Ioi 0 ∩ tailSet P c₀ Z₁))
    (hT : ∫ x in Ioi 0 ∩ tailSet P c₀ Z₁, ν⁻¹ * Pr.F x ≤ T) (hCf0 : 0 ≤ Cf)
    (hΦadj : ∀ g, ContinuousLinearMap.adjoint (Φ z) g ∈ formDomain ha ∧
      ∀ y, 0 ≤ y → ‖conjRep ha (ContinuousLinearMap.adjoint (Φ z) g) y‖ ≤ Cf * ‖g‖) :
    ‖conjU (gaugeU (a := a) (c₀ := c₀) B.hP0).symm (schurOp (Pr.Sr B.hν0) Pr.ME (Γ z) (Φ z)) -
        thresholdOp - cOut a ν Pr.μ z • (innerSL ℂ vL).smulRight uL‖ ≤
      blockErrP a P c₀ Z δ M Qinf ch εE L₁ Cc +
        2 * tailErrG a Ks Kn ρi (ν * P ^ 2 * Qinf) P Cf T Z₁ Cc := by
  have hν := B.hν0
  have hP0 := B.hP0
  have hZ0 := B.hZ0
  have ha64 := B.ha
  have ha1 : 1 ≤ a := by linarith
  have hCc : 0 ≤ Cc := (norm_nonneg _).trans hc1
  have hL₁ : 0 ≤ L₁ := (norm_nonneg _).trans hĉ
  have hρ0 : 0 ≤ ρi := (Real.sqrt_nonneg _).trans (hρ 1 one_pos)
  have hE0 : 0 ≤ blockErrP a P c₀ Z δ M Qinf ch εE L₁ Cc := blockErrP_nonneg B hL₁ hCc
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = 42 * Real.exp (-(Z₁ / 48)) := ⟨_, rfl⟩
  obtain ⟨KE, hKEd⟩ : ∃ KE : ℝ, KE = ν * P ^ 2 * Qinf := ⟨_, rfl⟩
  have hKE0 : 0 ≤ KE := by rw [hKEd]; have := B.hQinf; positivity
  have hM0 : 0 ≤ M := by linarith [B.hM]
  obtain ⟨Kt, hKt⟩ : ∃ Kt : ℝ, Kt = Ks * (1 + KE * P) + Cf * KE * Kn := ⟨_, rfl⟩
  have hEK : ∀ x, 0 < x → |Pr.ME.f x| ≤ KE := fun x _ => by
    show |Pr.E x| ≤ _
    rw [abs_of_nonneg (B.hE0 x), hKEd]; exact B.hEb x
  have hτ0 : 0 ≤ τ := by rw [hτ]; positivity
  have hKt0 : 0 ≤ Kt := by rw [hKt]; positivity
  have htail : tailErrG a Ks Kn ρi KE P Cf T Z₁ Cc =
      Kt * ρi * Real.sqrt T + (3 * Real.sqrt Crho + Cc * (Real.sqrt Cvv + 1)) * τ := by
    rw [hτ, hKt]; rfl
  have hsT := Real.sqrt_nonneg T
  have hT0 : 0 ≤ tailErrG a Ks Kn ρi KE P Cf T Z₁ Cc := by
    rw [htail]; have := Crho_nonneg; positivity
  rw [← hKEd]
  have hxZ12 : 1 / 2 ≤ xof P c₀ (-Z₁) := le_trans B.xc_ge (B.xof_mono (by linarith))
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
  -- the cutoff decomposition
  have hχc : Continuous (cutχ Z₁) := continuous_cutχ Z₁
  have hχ1 : ∀ t, ‖((cutχ Z₁ t : ℝ) : ℂ)‖ ≤ 1 := fun t => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (cutχ_nonneg _ _)]
    exact cutχ_le_one _ _
  have hχ2 : ∀ t, ‖((1 - cutχ Z₁ t : ℝ) : ℂ)‖ ≤ 1 := fun t => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [cutχ_le_one Z₁ t])]
    linarith [cutχ_nonneg Z₁ t]
  have hout : ∀ t, t ∉ Icc (-Z) Z → Z₁ + 1 ≤ |t| := fun t ht => by
    by_contra hlt
    push_neg at hlt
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
  -- the norms
  have hnF₁ : ‖toL2 hf₁c hf₁s‖ ≤ ‖toL2 hf hfs‖ := norm_toL2_le_of hRR hf₁c hf₁s hf hfs fun t => by
    simp only [hf₁d]; rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 t)
  have hnF₂ : ‖toL2 hf₂c hf₂s‖ ≤ ‖toL2 hf hfs‖ := norm_toL2_le_of hRR hf₂c hf₂s hf hfs fun t => by
    simp only [hf₂d]; rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hχ2 t)
  have hnH₁ : ‖toL2 hh₁c hh₁s‖ ≤ ‖toL2 hh hhs‖ := norm_toL2_le_of hRR hh₁c hh₁s hh hhs fun t => by
    simp only [hh₁d]; rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 t)
  have hnH₂ : ‖toL2 hh₂c hh₂s‖ ≤ ‖toL2 hh hhs‖ := norm_toL2_le_of hRR hh₂c hh₂s hh hhs fun t => by
    simp only [hh₂d]; rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hχ2 t)
  -- the block
  have hB1 : ‖⟪toL2 hf₁c hf₁s, (conjU (gaugeU (a := a) (c₀ := c₀) hP0).symm
      (schurOp (Pr.Sr hν) Pr.ME (Γ z) (Φ z)) - thresholdOp -
        cOut a ν Pr.μ z • (innerSL ℂ vL).smulRight uL) (toL2 hh₁c hh₁s)⟫_ℂ‖ ≤
      blockErrP a P c₀ Z δ M Qinf ch εE L₁ Cc * ‖toL2 hf₁c hf₁s‖ * ‖toL2 hh₁c hh₁s‖ := by
    rw [inner_T_expand]
    exact red_block_core_P Pr ha hν1 hν2 HΓ HΦ hzΓ hzΓ' hzΦ B hΦP hz0 hzM hTS hEz hm hm1 hgode hgnz
      hgU hrec hVU hĉ hc1 hf₁c hf₁Z hh₁c hh₁Z
  -- the left tail
  have hB2 : ‖⟪toL2 hf₂c hf₂s, (conjU (gaugeU (a := a) (c₀ := c₀) hP0).symm
      (schurOp (Pr.Sr hν) Pr.ME (Γ z) (Φ z)) - thresholdOp -
        cOut a ν Pr.μ z • (innerSL ℂ vL).smulRight uL) (toL2 hh hhs)⟫_ℂ‖ ≤
      tailErrG a Ks Kn ρi KE P Cf T Z₁ Cc * ‖toL2 hf₂c hf₂s‖ * ‖toL2 hh hhs‖ := by
    rw [inner_T_expand]
    have hA : ‖⟪toL2 hf₂c hf₂s, conjU (gaugeU (a := a) (c₀ := c₀) hP0).symm
        (schurOp (Pr.Sr hν) Pr.ME (Γ z) (Φ z)) (toL2 hh hhs)⟫_ℂ‖ ≤
        Ks * (1 + KE * P) * (ρi * ‖toL2 hh hhs‖) * Real.sqrt T * ‖toL2 hf₂c hf₂s‖ := by
      rw [inner_conjU_schur]
      refine (schur_left_tail_core ha hKs hsup
        (fun Y => mem_formDomain_of_ouDomain ha ⟨_, HΓ.mem z hzΓ Y⟩) hΦP hKE0 hEK hP0
        (Pr.Sr hν) hSr0 hxZ12 hTi' hT' hf₂c hf₂s hf₂0 _).trans ?_
      have h2 := gauge_norm_le (a := a) (c₀ := c₀) hP0 (Pr.Sr hν) hρ0 hSrρ (toL2 hh hhs)
      have hc : 0 ≤ Ks * (1 + KE * P) := by positivity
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
        Cc * ((Real.sqrt Cvv * ‖toL2 hh hhs‖) * (τ * ‖toL2 hf₂c hf₂s‖)) := by
      rw [norm_mul, norm_mul]
      refine mul_le_mul hc1 (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity))
        (by positivity) hCc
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
    have hx2 : 0 ≤ Cf * KE * Kn * ρi * Real.sqrt T *
        (‖toL2 hf₂c hf₂s‖ * ‖toL2 hh hhs‖) := by positivity
    have hx3 : 0 ≤ Cc * τ * (‖toL2 hf₂c hf₂s‖ * ‖toL2 hh hhs‖) := by positivity
    nlinarith
  -- the right tail
  have hB3 : ‖⟪toL2 hf₁c hf₁s, (conjU (gaugeU (a := a) (c₀ := c₀) hP0).symm
      (schurOp (Pr.Sr hν) Pr.ME (Γ z) (Φ z)) - thresholdOp -
        cOut a ν Pr.μ z • (innerSL ℂ vL).smulRight uL) (toL2 hh₂c hh₂s)⟫_ℂ‖ ≤
      tailErrG a Ks Kn ρi KE P Cf T Z₁ Cc * ‖toL2 hf₁c hf₁s‖ * ‖toL2 hh₂c hh₂s‖ := by
    rw [inner_T_expand]
    have hA : ‖⟪toL2 hf₁c hf₁s, conjU (gaugeU (a := a) (c₀ := c₀) hP0).symm
        (schurOp (Pr.Sr hν) Pr.ME (Γ z) (Φ z)) (toL2 hh₂c hh₂s)⟫_ℂ‖ ≤
        (Ks + Cf * KE * Kn) * (ρi * ‖toL2 hf₁c hf₁s‖) * Real.sqrt T *
          ‖toL2 hh₂c hh₂s‖ := by
      rw [inner_conjU_schur]
      refine (schur_right_tail_core ha HΓ hzΓ hzΓ' hKs hKn hsupc hnc hKE0 hEK hCf0 hΦadj hP0
        (Pr.Sr hν) hSr0 hxZ12 hTi' hT' _ hh₂c hh₂s hh₂0).trans ?_
      have h1 := gauge_norm_le (a := a) (c₀ := c₀) hP0 (Pr.Sr hν) hρ0 hSrρ (toL2 hf₁c hf₁s)
      have hc : 0 ≤ Ks + Cf * KE * Kn := by positivity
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
        Cc * ((τ * ‖toL2 hh₂c hh₂s‖) * (1 * ‖toL2 hf₁c hf₁s‖)) := by
      rw [norm_mul, norm_mul]
      refine mul_le_mul hc1 (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity))
        (by positivity) hCc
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
    have hcv : 0 ≤ Cc * Real.sqrt Cvv * τ * (‖toL2 hf₁c hf₁s‖ * ‖toL2 hh₂c hh₂s‖) := by
      positivity
    have hx2 : 0 ≤ Ks * (KE * P) * ρi * Real.sqrt T *
        (‖toL2 hf₁c hf₁s‖ * ‖toL2 hh₂c hh₂s‖) := by positivity
    nlinarith
  -- assembly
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
  have e1 : blockErrP a P c₀ Z δ M Qinf ch εE L₁ Cc * ‖toL2 hf₁c hf₁s‖ * ‖toL2 hh₁c hh₁s‖ ≤
      blockErrP a P c₀ Z δ M Qinf ch εE L₁ Cc * ‖toL2 hf hfs‖ * ‖toL2 hh hhs‖ :=
    mul_le_mul (mul_le_mul_of_nonneg_left hnF₁ hE0) hnH₁ (norm_nonneg _) (by positivity)
  have e2 : tailErrG a Ks Kn ρi KE P Cf T Z₁ Cc * ‖toL2 hf₁c hf₁s‖ * ‖toL2 hh₂c hh₂s‖ ≤
      tailErrG a Ks Kn ρi KE P Cf T Z₁ Cc * ‖toL2 hf hfs‖ * ‖toL2 hh hhs‖ :=
    mul_le_mul (mul_le_mul_of_nonneg_left hnF₁ hT0) hnH₂ (norm_nonneg _) (by positivity)
  have e3 : tailErrG a Ks Kn ρi KE P Cf T Z₁ Cc * ‖toL2 hf₂c hf₂s‖ * ‖toL2 hh hhs‖ ≤
      tailErrG a Ks Kn ρi KE P Cf T Z₁ Cc * ‖toL2 hf hfs‖ * ‖toL2 hh hhs‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnF₂ hT0) (norm_nonneg _)
  refine (norm_add_add_le_of (hB1.trans e1) (hB3.trans e2) (hB2.trans e3)).trans (le_of_eq ?_)
  rw [← hF]
  ring

set_option maxHeartbeats 4000000 in
/-- **The operator-norm form of `lowv4:reduction` with the block error `N(a)/P`, tails through the
profile mass**:
`‖U Ŝ_z U⁻¹ - S₀ - c_out(z)(v ⊗ u)‖ ≤ ε_B + 2ε_T` with
`ε_T = (3(1 + 8K_E/a) + 2C_fK_E/a)ρ(∫_S r)^{1/2} + O(e^{-Z₁/48})`. -/
theorem red_opnorm_P (Pr : CoupledProfile) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    {Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2.le Pr.Vm) (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) Φ)
    {z : ℂ} (hzΓ : z ∈ nonEig (ouGenLin ha)) (hzΓ' : conj z ∈ nonEig (ouGenLin ha))
    (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm))
    (B : BlockHyp a ν Pr.μ P c₀ Z δ M Qinf ch εE z Pr.E Pr.F) (hΦP : ‖Φ z‖ ≤ P)
    (hzM : a ≤ M * ‖z‖)
    (hVf : ∀ x ∈ Icc (1 / 2 : ℝ) 1, serSol ν a 0 (z - a - Pr.μ) x ≠ 0 ∧
      serSol 1 a 0 (z - a) x ≠ 0 ∧ ‖evenV ν a (z - a - Pr.μ) x‖ ≤ M ∧ ‖evenV 1 a (z - a) x‖ ≤ M)
    {gm gm1 gm2 : ℝ → ℂ} (hm : ∀ x, HasDerivAt gm (gm1 x) x) (hm1 : ∀ x, HasDerivAt gm1 (gm2 x) x)
    (hgode : ∀ x, 1 / 2 ≤ x → gm2 x + ((a * x : ℝ) : ℂ) * gm1 x = (z - a) * gm x)
    (hgnz : ∀ x, gm x ≠ 0) (hgU : ∀ x, 1 / 2 ≤ x → ‖gm1 x / gm x + ((a * x : ℝ) : ℂ)‖ ≤ M)
    (hrec : recU1 a (z - a) = gm1 1 / gm 1)
    {Z₁ ρi T Cf : ℝ} (hZ₁ : 0 ≤ Z₁) (hZ₁Z : Z₁ + 1 ≤ Z)
    (hρ : ∀ x, 0 < x → Real.sqrt (ν⁻¹ * Pr.F x) ≤ ρi)
    (hTi : IntegrableOn (fun x => ν⁻¹ * Pr.F x) (Ioi 0 ∩ tailSet P c₀ Z₁))
    (hT : ∫ x in Ioi 0 ∩ tailSet P c₀ Z₁, ν⁻¹ * Pr.F x ≤ T) (hCf0 : 0 ≤ Cf)
    (hΦadj : ∀ g, ContinuousLinearMap.adjoint (Φ z) g ∈ formDomain ha ∧
      ∀ y, 0 ≤ y → ‖conjRep ha (ContinuousLinearMap.adjoint (Φ z) g) y‖ ≤ Cf * ‖g‖) :
    ‖conjU (gaugeU (a := a) (c₀ := c₀) B.hP0).symm (schurOp (Pr.Sr B.hν0) Pr.ME (Γ z) (Φ z)) -
        thresholdOp - cOut a ν Pr.μ z • (innerSL ℂ vL).smulRight uL‖ ≤
      blockErrP a P c₀ Z δ M Qinf ch εE (200 * M ^ 2 * (Z + |c₀|) / P) 1 +
        2 * tailErrL1 a M ρi (ν * P ^ 2 * Qinf) P Cf T Z₁ := by
  obtain ⟨hz0, hTS, hEz, hVU, hĉ, hc1⟩ :=
    annulus_inputs B ha hzM hVf hm hm1 hgode hgnz hgU hrec
  have hM1 := B.hM
  have hMpos : 0 < M := by linarith
  have ha1 : 1 ≤ a := by linarith [B.ha]
  have hwn : 1 / M * a ≤ ‖z‖ := by rw [one_div, inv_mul_le_iff₀ hMpos]; exact hzM
  have hw8 : -(a / 8) ≤ z.re := by linarith [B.hzre]
  have hw8' : -(a / 8) ≤ (conj z).re := by rw [Complex.conj_re]; linarith [B.hzre]
  have hwn' : 1 / M * a ≤ ‖conj z‖ := by rw [Complex.norm_conj]; exact hwn
  have hw0 : conj z ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hz0
  rw [tailErrL1_eq]
  refine red_opnorm_core_P Pr ha hν1 hν2 HΓ HΦ hzΓ hzΓ' hzΦ B hΦP hz0 hzM
    (fun φ Fv _ hφF _ _ _ _ x hx => hTS φ Fv hφF x (by linarith [B.xc_pos])) hEz
    hm hm1 hgode hgnz hgU hrec hVU hĉ hc1 (by positivity) (by positivity) ?_ ?_ ?_
    hZ₁ hZ₁Z hρ hTi hT hCf0 hΦadj
  · intro Y x hx
    set φ : ouDomain ha := ⟨Γ z Y, HΓ.mem z hzΓ Y⟩ with hφd
    have hφF : z • (φ : 𝓗) - ouGenLin ha φ = Y := HΓ.right z hzΓ Y
    rw [norm_conjRep_eq]
    exact (therm_sup_rep_gen ha ha1 φ hφF hw8 (ρ := 1 / M) (one_div_pos.mpr hMpos)
      (by rw [div_le_one hMpos]; exact hM1) hwn hx).trans_eq
      (by rw [one_div, div_inv_eq_mul])
  · intro A x hx
    set ψ : ouDomain ha := ⟨Γ (conj z) A, HΓ.mem _ hzΓ' A⟩ with hψd
    have hψF : conj z • (ψ : 𝓗) - ouGenLin ha ψ = A := HΓ.right _ hzΓ' A
    rw [norm_conjRep_eq]
    exact (therm_sup_rep_gen ha ha1 ψ hψF hw8' (ρ := 1 / M) (one_div_pos.mpr hMpos)
      (by rw [div_le_one hMpos]; exact hM1) hwn' hx).trans_eq
      (by rw [one_div, div_inv_eq_mul])
  · intro A
    set ψ : ouDomain ha := ⟨Γ (conj z) A, HΓ.mem _ hzΓ' A⟩ with hψd
    have hψF : conj z • (ψ : 𝓗) - ouGenLin ha ψ = A := HΓ.right _ hzΓ' A
    have hψn0 := therm_norm_gen ha ψ hψF hw8' hw0
    have hwn'' : a / M ≤ ‖conj z‖ := by rw [div_eq_inv_mul, ← one_div]; exact hwn'
    have haM0 : 0 < a / M := div_pos ha hMpos
    have h2 : a / M * ‖(ψ : 𝓗)‖ ≤ 2 * ‖A‖ := by
      have := mul_le_mul_of_nonneg_right hwn'' (norm_nonneg (ψ : 𝓗))
      linarith
    have e : 2 * M / a * ‖A‖ = (2 * ‖A‖) / (a / M) := by field_simp
    show ‖(ψ : 𝓗)‖ ≤ 2 * M / a * ‖A‖
    rw [e, le_div_iff₀ haM0]
    linarith

end OpNormP

end ThermoBlowup
