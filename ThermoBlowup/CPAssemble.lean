/-
Copyright (c) 2026. All rights reserved.

# The coupled resolvent bound at one point (Proposition `centralprojv4:resolvent`)

At a point `z` of both scalar resolvent sets where `I - S_z` is invertible, the coupled resolvent
is the elimination (`coupled_eq_elimSol`) and is bounded through the scalar ordinary bounds, the
rows and the columns (`elim_bound_rc`). With the pole split `Φ_z = P_f/z + R_f` of the fuel
resolvent, the frame split of the bracket (`bracket_bounds`), the thermal row (`row_thermal`) and
the form-domain row of `B^{reg}R_f` (`row_form`), every piece is explicit (`circle_resolvent_bound`):
`‖R(z)‖ ≤ A_Φ + 3A_Γ + 2A_K + (κ_Φ + κ_K)M_w(3ρ_Γ + 2ρ_K)`.
-/
import ThermoBlowup.CPBracket
import ThermoBlowup.CPRows

open Complex Metric Set MeasureTheory Filter Topology
open scoped Real ComplexConjugate InnerProductSpace

namespace ThermoBlowup

/-- `A_K = 4ρ_f + (4p + dρ_f)/|z| + δ_P/|z|²`. -/
noncomputable def cpAK (a ν μ p ρf δP : ℝ) (z : ℂ) : ℝ :=
  4 * ρf + (4 * p + ((1 - ν) * a * √2 + μ) * ρf) / ‖z‖ + δP / ‖z‖ ^ 2

/-- `ρ_K = τ_R + (τ_P + σ₀dρ_f)/|z| + σ₀δ_P/|z|²`. -/
noncomputable def cpRK (a ν μ ρf δP τR τP σ₀ : ℝ) (z : ℂ) : ℝ :=
  τR + (τP + σ₀ * (((1 - ν) * a * √2 + μ) * ρf)) / ‖z‖ + σ₀ * δP / ‖z‖ ^ 2

/-- `κ_K = 4κ_Φ + ((1 - ν)a√2m₁ + μκ_Φ)/|z|`. -/
noncomputable def cpKK (a ν μ κΦ m₁ : ℝ) (z : ℂ) : ℝ :=
  4 * κΦ + ((1 - ν) * a * √2 * m₁ + μ * κΦ) / ‖z‖

/-- `ρ_Γ = √(72∫r + 2∫rm/(C₀²|z|²))`. -/
noncomputable def cpRG (a Rint Rm : ℝ) (z : ℂ) : ℝ :=
  Real.sqrt (72 * Rint + 2 * Rm / (hermC a 0 ^ 2 * ‖z‖ ^ 2))

/-- `τ_R = (4(4ρ_f)²(16e_R + (a/2)(4ρ_f)²))^{1/4}√(∫r)`. -/
noncomputable def cpTR (a ρf eR Rint : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt (4 * (4 * ρf) ^ 2 * (16 * eR + a / 2 * (4 * ρf) ^ 2))) * Real.sqrt Rint

section Assemble

variable {a : ℝ} {ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- `‖√rh₀‖ ≤ √(∫rm)/C₀`. -/
lemma sr_hermite_zero_le (ha : 0 < a) (Sr : Mult) {Rm : ℝ}
    (hmi : IntegrableOn (fun x => Sr.f x ^ 2 * ouW a x) (Ioi 0))
    (hm : ∫ x in Ioi 0, Sr.f x ^ 2 * ouW a x ≤ Rm) :
    ‖(Sr.op (hermiteBasis ha 0 : 𝓗) : 𝓗)‖ ≤ Real.sqrt Rm / hermC a 0 := by
  have hC := hermC_pos ha 0
  have h := mult_norm_sq_le Sr (hermiteBasis ha 0 : 𝓗) (hermiteBasis_apply ha 0)
    (G := fun x => (hermC a 0 ^ 2)⁻¹ * (Sr.f x ^ 2 * ouW a x)) (fun x _ => by
      rw [Complex.norm_real, hermFun_zero, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hC),
        mul_pow, sqrt_ouW, inv_pow]
      ring_nf
      exact le_rfl) (hmi.const_mul _)
  rw [integral_const_mul] at h
  have hR0 : 0 ≤ Rm := le_trans (setIntegral_nonneg measurableSet_Ioi fun x _ =>
    mul_nonneg (sq_nonneg _) (ouW_pos a x).le) hm
  have h2 : ‖(Sr.op (hermiteBasis ha 0 : 𝓗) : 𝓗)‖ ^ 2 ≤ (Real.sqrt Rm / hermC a 0) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hR0, div_eq_inv_mul]
    exact h.trans (mul_le_mul_of_nonneg_left hm (by positivity))
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h2

set_option maxHeartbeats 4000000 in
/-- **The coupled resolvent at one point of a pocket circle** (Proposition
`centralprojv4:resolvent`, equation `centralprojv4:coupledresolvent` at the point). -/
theorem circle_resolvent_bound (P : CoupledProfile) (ha : 0 < a) (ha1 : 1 ≤ a)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hν : 0 < ν) (hμ0 : 0 ≤ P.μ) (hμa : P.μ ≤ a)
    {Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2 P.Vm) (nonEig (commonLin ha hν1 hν2 P.Vm)) Φ)
    {R : ℂ → (𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗)}
    (HR : IsResolventOn (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν))
      (nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν))) R)
    {z : ℂ} (hzΓ : z ∈ nonEig (ouGenLin ha)) (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2 P.Vm))
    (hzR : z ∈ nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν)))
    (hz8 : -(a / 8) ≤ z.re) (hz0 : z ≠ 0) (hzs : ‖z‖ ≤ a / 2)
    (hu : IsUnit (1 - schurOp (P.Sr hν) P.ME (Γ z) (Φ z))) {Mw : ℝ}
    (hMw : ‖Ring.inverse (1 - schurOp (P.Sr hν) P.ME (Γ z) (Φ z))‖ ≤ Mw)
    (Pf Rf : 𝓗 →L[ℂ] 𝓗) (hsplit : ∀ x, Φ z x = z⁻¹ • Pf x + Rf x)
    {p ρf eR δP τP κΦ m₁ Rint Rm : ℝ} (hp : ‖Pf‖ ≤ p) (hρf : ‖Rf‖ ≤ ρf)
    (hRfE : ∀ x, Rf x ∈ formDomain ha ∧ formNormSq ha (Rf x) ≤ eR * ‖x‖ ^ 2)
    (hDP : ∀ x, ‖frameD ha ν P.μ (Pf x)‖ ≤ δP * ‖x‖)
    (hτP : ∀ x, ‖((P.Sr hν).op (frameBreg ha ν P.μ z (Pf x)) : 𝓗)‖ ≤ τP * ‖x‖)
    (hκΦ : ‖(Φ z).comp ((P.Sr hν).op : 𝓗 →L[ℂ] 𝓗)‖ ≤ κΦ)
    (hm₁ : ‖(innerSL ℂ (hermiteBasis ha 1 : 𝓗)).comp ((Φ z).comp ((P.Sr hν).op : 𝓗 →L[ℂ] 𝓗))‖ ≤
      m₁)
    (hSi : IntegrableOn (fun x => (P.Sr hν).f x ^ 2) (Ioi 0))
    (hS : ∫ x in Ioi 0, (P.Sr hν).f x ^ 2 ≤ Rint)
    (hmi : IntegrableOn (fun x => (P.Sr hν).f x ^ 2 * ouW a x) (Ioi 0))
    (hm : ∫ x in Ioi 0, (P.Sr hν).f x ^ 2 * ouW a x ≤ Rm) :
    ‖R z‖ ≤ (p / ‖z‖ + ρf) + 3 * (2 / ‖z‖) + 2 * cpAK a ν P.μ p ρf δP z +
      (κΦ + cpKK a ν P.μ κΦ m₁ z) * (Mw * (3 * cpRG a Rint Rm z +
        2 * cpRK a ν P.μ ρf δP (cpTR a ρf eR Rint) τP (Real.sqrt Rm / hermC a 0) z)) := by
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hp0 : 0 ≤ p := (norm_nonneg _).trans hp
  have hρf0 : 0 ≤ ρf := (norm_nonneg _).trans hρf
  have hκΦ0 : 0 ≤ κΦ := (norm_nonneg _).trans hκΦ
  have hm₁0 : 0 ≤ m₁ := (norm_nonneg _).trans hm₁
  have hδP0 : 0 ≤ δP := by
    have h1 := hDP (hermiteBasis ha 0)
    rw [(hermiteBasis ha).orthonormal.1 0, mul_one] at h1
    exact (norm_nonneg _).trans h1
  have hτP0 : 0 ≤ τP := by
    by_contra hneg; push_neg at hneg
    have h1 := hτP (hermiteBasis ha 0)
    rw [(hermiteBasis ha).orthonormal.1 0, mul_one] at h1
    linarith [norm_nonneg ((P.Sr hν).op (frameBreg ha ν P.μ z (Pf (hermiteBasis ha 0))) : 𝓗)]
  have heR0 : 0 ≤ eR := by
    by_contra hneg; push_neg at hneg
    have h1 := (hRfE (hermiteBasis ha 0)).2
    rw [(hermiteBasis ha).orthonormal.1 0] at h1
    linarith [formNormSq_nonneg' ha (Rf (hermiteBasis ha 0))]
  have hR0 : 0 ≤ Rint := (setIntegral_nonneg measurableSet_Ioi fun x _ => sq_nonneg _).trans hS
  have hRm0 : 0 ≤ Rm := le_trans (setIntegral_nonneg measurableSet_Ioi fun x _ =>
    mul_nonneg (sq_nonneg _) (ouW_pos a x).le) hm
  have hC0 := hermC_pos ha 0
  -- the scalar ordinary bounds
  have hAΦ : ‖Φ z‖ ≤ p / ‖z‖ + ρf := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    rw [hsplit]
    calc ‖z⁻¹ • Pf x + Rf x‖ ≤ ‖z⁻¹‖ * ‖Pf x‖ + ‖Rf x‖ := by
          refine (norm_add_le _ _).trans (le_of_eq ?_); rw [norm_smul]
      _ ≤ 1 / ‖z‖ * (p * ‖x‖) + ρf * ‖x‖ := by
          rw [norm_inv, one_div]
          exact add_le_add (mul_le_mul_of_nonneg_left ((Pf.le_opNorm x).trans
            (mul_le_mul_of_nonneg_right hp (norm_nonneg _))) (by positivity))
            ((Rf.le_opNorm x).trans (mul_le_mul_of_nonneg_right hρf (norm_nonneg _)))
      _ = (p / ‖z‖ + ρf) * ‖x‖ := by ring
  have hAΓ : ‖Γ z‖ ≤ 2 / ‖z‖ := by
    rw [resolvent_eq_freeResolvent ha HΓ hzΓ hz8 hz0, le_div_iff₀ hzn, mul_comm]
    exact norm_freeResolvent_le ha hz8 hz0
  -- the rows of `B^{reg}R_f`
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
        _ ≤ 16 * (eR * ‖x‖ ^ 2) := by gcongr
        _ = 16 * eR * ‖x‖ ^ 2 := by ring
    refine (row_form ha (P.Sr hν) hmem' hN hD hSi hS).trans (le_of_eq ?_)
    unfold cpTR
    have hx0 := norm_nonneg x
    have e : 4 * (4 * ρf * ‖x‖) ^ 2 * (16 * eR * ‖x‖ ^ 2 + a / 2 * (4 * ρf * ‖x‖) ^ 2) =
        (4 * (4 * ρf) ^ 2 * (16 * eR + a / 2 * (4 * ρf) ^ 2)) * (‖x‖ ^ 2) ^ 2 := by ring
    rw [e, Real.sqrt_mul (by have := ha.le; positivity), Real.sqrt_sq (by positivity),
      Real.sqrt_mul (Real.sqrt_nonneg _), Real.sqrt_sq hx0]
    ring
  -- the bracket
  obtain ⟨hAK, hρK, hκK⟩ := bracket_bounds P ha hν1 hν2 hν hμ0 hμa HΓ HΦ hzΓ hzΦ hz8 hz0 hzs Pf Rf
    hsplit hp hρf hDP (sr_hermite_zero_le ha (P.Sr hν) hmi hm) hτR hτP hκΦ hm₁
  -- the thermal row
  have hρΓ : ∀ x, ‖((P.Sr hν).op (Γ z x) : 𝓗)‖ ≤ cpRG a Rint Rm z * ‖x‖ := by
    intro x
    have h := row_thermal ha ha1 (P.Sr hν) ⟨Γ z x, HΓ.mem z hzΓ x⟩ (HΓ.right z hzΓ x) hz8 hz0
      hzs hSi hS hmi hm
    have h0 : 0 ≤ 72 * Rint + 2 * Rm / (hermC a 0 ^ 2 * ‖z‖ ^ 2) := by positivity
    have h2 : ‖((P.Sr hν).op (Γ z x) : 𝓗)‖ ^ 2 ≤ (cpRG a Rint Rm z * ‖x‖) ^ 2 := by
      unfold cpRG; rw [mul_pow, Real.sq_sqrt h0]; exact h
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by unfold cpRG; positivity) two_ne_zero).mp h2
  -- the elimination
  rw [coupled_eq_elimSol P ha hν1 hν2 hν HΓ HΦ HR hzΓ hzΦ hzR hu]
  have hσ0 : 0 ≤ Real.sqrt Rm / hermC a 0 := by positivity
  have hτR0 : 0 ≤ cpTR a ρf eR Rint := by unfold cpTR; positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (by
    unfold cpAK cpKK cpRG cpRK
    have := (norm_nonneg _).trans hMw
    have : 0 ≤ (1 - ν) * a * √2 := by
      have : 0 ≤ 1 - ν := by linarith
      positivity
    positivity) fun g => ?_
  refine (elim_bound_rc (P.Sr hν) P.ME (Γ z) (Φ z) _ hAΦ hAΓ (by
      have : 0 ≤ (1 - ν) * a * √2 := by
        have : 0 ≤ 1 - ν := by linarith
        positivity
      positivity) (fun x => hAK x) (by unfold cpRG; positivity) hρΓ (by
      have : 0 ≤ (1 - ν) * a * √2 := by
        have : 0 ≤ 1 - ν := by linarith
        positivity
      positivity) (fun x => hρK x) hκΦ0 (fun x =>
      ((Φ z).comp ((P.Sr hν).op : 𝓗 →L[ℂ] 𝓗)).le_opNorm x |>.trans
        (mul_le_mul_of_nonneg_right hκΦ (norm_nonneg _))) (by
      have : 0 ≤ (1 - ν) * a * √2 := by
        have : 0 ≤ 1 - ν := by linarith
        positivity
      positivity) (fun x => hκK x) hMw hν1 hν2 g).trans (le_of_eq ?_)
  unfold cpAK cpKK cpRK
  ring

end Assemble

end ThermoBlowup
