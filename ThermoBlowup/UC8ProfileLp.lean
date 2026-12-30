/-
Copyright (c) 2026. All rights reserved.
-/
import ThermoBlowup.FaDot
import ThermoBlowup.F0Family
import ThermoBlowup.SdotFamily
import ThermoBlowup.AmpFamilyG
import ThermoBlowup.UC8Scale
import ThermoBlowup.F0FixedSpace
import ThermoBlowup.ActualB18
import ThermoBlowup.GaussianTransferPoly
import ThermoBlowup.AmpGCore

/-!
# The profile fields `F₀ − Ṡ` and `Ḟ_a` of the constructed family in the Gaussian space

For the constructed family, with `ḟ = β∂_βf`, `ẇ = β∂_βw`, `ḟ' = β∂_βf'`, `ẇ' = β∂_βw'` at fixed
`x`:

* `F₀ − Ṡ = (f − ḟ, −ẇ)` and `Ḟ_a = (−xḟ', −xẇ')` are elements of `X = L²(m)²`, with
  `‖·‖ ≤ C(a + 1)⁷P_*(a)` componentwise (`(H7)`: `F0_family`, `Wdot_family`, `H7_family`);
* on the cold interval `[0, x(−100 log P)]` at the maximum scale `P` (`(H8)`:
  `profile_H8_fdot`, `profile_H8_Dfdot`): `m_ν|f − ḟ| + m_ν|xḟ'| ≤ CaμP`.
-/

open MeasureTheory Set Real Filter Topology

noncomputable section

namespace ThermoBlowup

/-- `MemLp` in the Gaussian space from a square-integrable measurable function. -/
lemma memLp_of_sq_integrableOn {b : ℝ} {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hi : IntegrableOn (fun x => g x ^ 2 * gw b x) (Ioi 0)) : MemLp g 2 (ouMeasure b) := by
  have hgm : AEStronglyMeasurable g (ouMeasure b) := hg.mono_ac (ouMeasure_ac' b)
  rw [memLp_two_iff_integrable_sq hgm]
  refine integrable_ouMeasure_of_integrableOn ?_
  refine hi.congr_fun (fun x _ => ?_) measurableSet_Ioi
  simp only
  rw [ouW_eq_gw]; ring

/-- The norm of a real function in the Gaussian space. -/
lemma norm_toLp_real {b : ℝ} {g : ℝ → ℝ} (hm : MemLp g 2 (ouMeasure b)) :
    ‖(memLp_complex hm).toLp _‖ = √(∫ x in Ioi 0, g x ^ 2 * gw b x) := by
  have h := norm_sq_of_real_rep ((memLp_complex hm).toLp _) (memLp_complex hm).coeFn_toLp
  have e : ∫ x in Ioi 0, gw b x * g x ^ 2 = ∫ x in Ioi 0, g x ^ 2 * gw b x :=
    setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
  rw [e] at h
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

/-- `P_*(a) ≤ 480aP` under `DirectHyp`. -/
lemma Pstar_le_P {a ν μ P c₀ Cq : ℝ} {E F f f' : ℝ → ℝ}
    (H : DirectHyp a ν μ P c₀ Cq E F f f') : Pstar a ≤ 480 * a * P := by
  have ha1 : 1 ≤ a := by linarith [H.ha]
  have h2 := (Pstar_bounds ha1).2
  have hP1 : exp (a / 2) ≤ 120 * P := by
    have e : P * exp (-(a / 2)) * exp (a / 2) = P := by rw [mul_assoc, ← exp_add]; simp
    have := mul_le_mul_of_nonneg_right H.hm1.1 (exp_pos (a / 2)).le
    rw [e] at this; linarith
  have hsa : √a ≤ a := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  calc Pstar a ≤ 4 * √a * exp (a / 2) := h2
    _ ≤ 4 * a * (120 * P) :=
        mul_le_mul (by linarith) hP1 (exp_pos _).le (by linarith)
    _ = 480 * a * P := by ring

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 8000000 in
/-- **The profile fields `F₀ − Ṡ` and `Ḟ_a` of the constructed family** (`(H7)`, `(H8)`): for all
large `β` and `ν ∈ [1/2, 1]` there are `V₁ = F₀ − Ṡ = (f − ḟ, −ẇ)` and `V₂ = Ḟ_a = (−xḟ', −xẇ')`
in `L²(m)²` with all four components of norm `≤ C(a + 1)⁷P_*(a)`, and at a maximum point `ξ_m`
of `w`, with `P = √(2e^{w(ξ_m)}/ν)`, `m_ν|f − ḟ| ≤ CaμP` and `m_ν|xḟ'| ≤ CaμP` on
`[0, x(−100 log P)]`. -/
theorem profile_fields_family (hF : ColdFamily K K') :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ β₁ : ℝ, ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      ∀ ha : 0 < (mZero K K' β ν).2.2.2.1,
      ∃ V₁ V₂ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1),
        ((V₁.1 : ℝ → ℂ) =ᵐ[ouMeasure (mZero K K' β ν).2.2.2.1] fun x =>
          ((asmF K K' β ν (mZero K K' β ν) x -
            β * deriv (fun b => asmF K K' b ν (mZero K K' b ν) x) β : ℝ) : ℂ)) ∧
        ((V₁.2 : ℝ → ℂ) =ᵐ[ouMeasure (mZero K K' β ν).2.2.2.1] fun x =>
          ((-(β * deriv (fun b => asmW K K' b ν (mZero K K' b ν) x) β) : ℝ) : ℂ)) ∧
        ((V₂.1 : ℝ → ℂ) =ᵐ[ouMeasure (mZero K K' β ν).2.2.2.1] fun x =>
          ((-(x * (β * deriv (fun b => asmF' K K' b ν (mZero K K' b ν) x) β)) : ℝ) : ℂ)) ∧
        ((V₂.2 : ℝ → ℂ) =ᵐ[ouMeasure (mZero K K' β ν).2.2.2.1] fun x =>
          ((-(x * (β * deriv (fun b => asmW' K K' b ν (mZero K K' b ν) x) β)) : ℝ) : ℂ)) ∧
        ‖V₁.1‖ ≤ C * ((mZero K K' β ν).2.2.2.1 + 1) ^ 7 * Pstar (mZero K K' β ν).2.2.2.1 ∧
        ‖V₁.2‖ ≤ C * ((mZero K K' β ν).2.2.2.1 + 1) ^ 7 * Pstar (mZero K K' β ν).2.2.2.1 ∧
        ‖V₂.1‖ ≤ C * ((mZero K K' β ν).2.2.2.1 + 1) ^ 7 * Pstar (mZero K K' β ν).2.2.2.1 ∧
        ‖V₂.2‖ ≤ C * ((mZero K K' β ν).2.2.2.1 + 1) ^ 7 * Pstar (mZero K K' β ν).2.2.2.1 ∧
        ∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν (mZero K K' β ν) ξ ≤
            asmW K K' β ν (mZero K K' β ν) ξm) ∧
          ∀ x ∈ Icc 0 (stripX (asmP K K' β ν (mZero K K' β ν) ξm)
              (-(100 * log (asmP K K' β ν (mZero K K' β ν) ξm)))),
            gw ((mZero K K' β ν).2.2.2.1 / ν) x *
                |asmF K K' β ν (mZero K K' β ν) x -
                  β * deriv (fun b => asmF K K' b ν (mZero K K' b ν) x) β| ≤
              C * (mZero K K' β ν).2.2.2.1 * famMu K K' ν β * asmP K K' β ν (mZero K K' β ν) ξm ∧
            gw ((mZero K K' β ν).2.2.2.1 / ν) x *
                |x * (β * deriv (fun b => asmF' K K' b ν (mZero K K' b ν) x) β)| ≤
              C * (mZero K K' β ν).2.2.2.1 * famMu K K' ν β *
                asmP K K' β ν (mZero K K' β ν) ξm := by
  obtain ⟨C₀, hC₀, β₀', hF0⟩ := F0_family hF
  obtain ⟨C₁, hC₁, β₁', hW⟩ := Wdot_family hF
  obtain ⟨C₂, hC₂, β₂', hβ₂', hH7⟩ := H7_family hF
  obtain ⟨C₃, hC₃, β₃', hH8f⟩ := profile_H8_fdot hF (M := 100) (by norm_num)
  obtain ⟨C₄, hC₄, β₄', hH8D⟩ := profile_H8_Dfdot hF (M := 100) (by norm_num)
  obtain ⟨βx, hβx, hfx⟩ := fuel_dot_xderiv hF
  obtain ⟨βt, hβt, htx⟩ := thermal_dot_xderiv hF
  obtain ⟨βS, hSP⟩ := steady_profile_family hF
  obtain ⟨βc, hcore⟩ := core_facts hF
  refine ⟨C₀ + C₁ + C₂ + 2 * C₃ + C₄, by positivity,
    max (max (max β₀' β₁') (max β₂' β₃')) (max (max β₄' βx) (max βt (max βS βc))), ?_⟩
  intro β hβ ν hν ha
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨h0, h1⟩, h2, h3⟩, ⟨h4, hx⟩, ht, hS, hc⟩ := hβ
  have hS' := hSP β hS ν hν
  obtain ⟨ha400, -, -, -, -, -, hμpos, -⟩ := hcore β hc ν hν
  set a := (mZero K K' β ν).2.2.2.1 with hadef
  have ha0 : 0 ≤ a := ha.le
  -- measurability of the parameter derivatives
  have hfdc : ContinuousOn (fun x => deriv (fun b => asmF K K' b ν (mZero K K' b ν) x) β)
      (Ioi 0) := fun x hx' => (hfx β hx ν hν x hx').continuousAt.continuousWithinAt
  have hwdc : ContinuousOn (fun x => deriv (fun b => asmW K K' b ν (mZero K K' b ν) x) β)
      (Ioi 0) := fun x hx' => (htx β ht ν hν x hx').continuousAt.continuousWithinAt
  have hfdm : AEStronglyMeasurable
      (fun x => β * deriv (fun b => asmF K K' b ν (mZero K K' b ν) x) β)
      (volume.restrict (Ioi 0)) :=
    (continuousOn_const.mul hfdc).aestronglyMeasurable measurableSet_Ioi
  have hwdm : AEStronglyMeasurable
      (fun x => β * deriv (fun b => asmW K K' b ν (mZero K K' b ν) x) β)
      (volume.restrict (Ioi 0)) :=
    (continuousOn_const.mul hwdc).aestronglyMeasurable measurableSet_Ioi
  have hf'dm : AEStronglyMeasurable
      (fun x => x * (β * deriv (fun b => asmF' K K' b ν (mZero K K' b ν) x) β))
      (volume.restrict (Ioi 0)) := by
    have h : AEStronglyMeasurable
        (fun x => deriv (fun b => asmF' K K' b ν (mZero K K' b ν) x) β)
        (volume.restrict (Ioi 0)) := by
      refine (measurable_deriv (fun x => deriv (fun b => asmF K K' b ν (mZero K K' b ν) x) β)
        ).aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx'
      exact (hfx β hx ν hν x hx').deriv
    exact aestronglyMeasurable_id.mul (aestronglyMeasurable_const.mul h)
  have hw'dm : AEStronglyMeasurable
      (fun x => x * (β * deriv (fun b => asmW' K K' b ν (mZero K K' b ν) x) β))
      (volume.restrict (Ioi 0)) := by
    have h : AEStronglyMeasurable
        (fun x => deriv (fun b => asmW' K K' b ν (mZero K K' b ν) x) β)
        (volume.restrict (Ioi 0)) := by
      refine (measurable_deriv (fun x => deriv (fun b => asmW K K' b ν (mZero K K' b ν) x) β)
        ).aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx'
      exact (htx β ht ν hν x hx').deriv
    exact aestronglyMeasurable_id.mul (aestronglyMeasurable_const.mul h)
  -- the square-integrability
  obtain ⟨hIf, hIfd, hF0le⟩ := hF0 β h0 ν hν
  obtain ⟨hIwd, hWle⟩ := hW β h1 ν hν
  obtain ⟨-, hI7, h7le, -, -⟩ := hH7 β h2 ν hν
  have hI7' : IntegrableOn (fun x =>
      ((x * (β * deriv (fun b => asmF' K K' b ν (mZero K K' b ν) x) β)) ^ 2 +
        (x * (β * deriv (fun b => asmW' K K' b ν (mZero K K' b ν) x) β)) ^ 2) * gw a x)
      (Ioi 0) := hI7
  have h7le' : √(∫ x in Ioi 0,
      ((x * (β * deriv (fun b => asmF' K K' b ν (mZero K K' b ν) x) β)) ^ 2 +
        (x * (β * deriv (fun b => asmW' K K' b ν (mZero K K' b ν) x) β)) ^ 2) * gw a x) ≤
      C₂ * a ^ 7 * Pstar a := h7le
  have hIf1 : IntegrableOn (fun x =>
      (x * (β * deriv (fun b => asmF' K K' b ν (mZero K K' b ν) x) β)) ^ 2 * gw a x) (Ioi 0) := by
    refine hI7'.mono' ((hf'dm.pow 2).mul (continuous_gw a).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx'
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a x).le)]
    have := sq_nonneg (x * (β * deriv (fun b => asmW' K K' b ν (mZero K K' b ν) x) β))
    have := gw_pos a x
    nlinarith
  have hIf2 : IntegrableOn (fun x =>
      (x * (β * deriv (fun b => asmW' K K' b ν (mZero K K' b ν) x) β)) ^ 2 * gw a x) (Ioi 0) := by
    refine hI7'.mono' ((hw'dm.pow 2).mul (continuous_gw a).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx'
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a x).le)]
    have := sq_nonneg (x * (β * deriv (fun b => asmF' K K' b ν (mZero K K' b ν) x) β))
    have := gw_pos a x
    nlinarith
  -- the elements of `L²(m)`
  have hmf : MemLp (asmF K K' β ν (mZero K K' β ν)) 2 (ouMeasure a) := hS'.cnF.memLp0 ha
  have hmfd := memLp_of_sq_integrableOn hfdm hIfd
  have hmwd := memLp_of_sq_integrableOn hwdm hIwd
  have hmf1 := memLp_of_sq_integrableOn hf'dm hIf1
  have hmw1 := memLp_of_sq_integrableOn hw'dm hIf2
  refine ⟨((memLp_complex hmf).toLp _ - (memLp_complex hmfd).toLp _,
      -(memLp_complex hmwd).toLp _), (-(memLp_complex hmf1).toLp _,
      -(memLp_complex hmw1).toLp _), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_sub ((memLp_complex hmf).toLp _) ((memLp_complex hmfd).toLp _),
      (memLp_complex hmf).coeFn_toLp, (memLp_complex hmfd).coeFn_toLp] with x e1 e2 e3
    rw [e1, Pi.sub_apply, e2, e3]; push_cast; ring
  · filter_upwards [Lp.coeFn_neg ((memLp_complex hmwd).toLp _),
      (memLp_complex hmwd).coeFn_toLp] with x e1 e2
    rw [e1, Pi.neg_apply, e2]; push_cast; ring
  · filter_upwards [Lp.coeFn_neg ((memLp_complex hmf1).toLp _),
      (memLp_complex hmf1).coeFn_toLp] with x e1 e2
    rw [e1, Pi.neg_apply, e2]; push_cast; ring
  · filter_upwards [Lp.coeFn_neg ((memLp_complex hmw1).toLp _),
      (memLp_complex hmw1).coeFn_toLp] with x e1 e2
    rw [e1, Pi.neg_apply, e2]; push_cast; ring
  -- the norms
  · have hA1 : 1 ≤ a + 1 := by linarith
    have hA7 : 1 + a ≤ (a + 1) ^ 7 := by
      calc 1 + a = (a + 1) ^ 1 := by ring
        _ ≤ (a + 1) ^ 7 := pow_le_pow_right₀ hA1 (by norm_num)
    have hP0 : 0 ≤ Pstar a := le_trans zero_le_one (Pstar_le_poly (by unfold famA at ha400; linarith)).1
    calc ‖(memLp_complex hmf).toLp _ - (memLp_complex hmfd).toLp _‖ ≤
        ‖(memLp_complex hmf).toLp _‖ + ‖(memLp_complex hmfd).toLp _‖ := norm_sub_le _ _
      _ = √(∫ x in Ioi 0, asmF K K' β ν (mZero K K' β ν) x ^ 2 * gw a x) +
          √(∫ x in Ioi 0, (β * deriv (fun b => asmF K K' b ν (mZero K K' b ν) x) β) ^ 2 *
            gw a x) := by rw [norm_toLp_real hmf, norm_toLp_real hmfd]
      _ ≤ C₀ * (1 + a) * Pstar a := hF0le
      _ ≤ (C₀ + C₁ + C₂ + 2 * C₃ + C₄) * (a + 1) ^ 7 * Pstar a := by
          have hc : C₀ ≤ C₀ + C₁ + C₂ + 2 * C₃ + C₄ := by linarith
          have := mul_le_mul hc hA7 (by linarith) (by positivity)
          exact mul_le_mul_of_nonneg_right this hP0
  · have hA1 : 1 ≤ a + 1 := by linarith
    have hP0 : 0 ≤ Pstar a := le_trans zero_le_one (Pstar_le_poly (by unfold famA at ha400; linarith)).1
    rw [norm_neg, norm_toLp_real hmwd]
    calc √(∫ x in Ioi 0, (β * deriv (fun b => asmW K K' b ν (mZero K K' b ν) x) β) ^ 2 *
          gw a x) ≤ C₁ * Pstar a := hWle
      _ ≤ (C₀ + C₁ + C₂ + 2 * C₃ + C₄) * (a + 1) ^ 7 * Pstar a := by
          have hc : C₁ ≤ C₀ + C₁ + C₂ + 2 * C₃ + C₄ := by linarith
          have h17 : 1 ≤ (a + 1) ^ 7 := one_le_pow₀ hA1
          have := mul_le_mul hc h17 zero_le_one (by positivity)
          rw [mul_one] at this
          exact mul_le_mul_of_nonneg_right this hP0
  · have hA1 : 1 ≤ a + 1 := by linarith
    have hP0 : 0 ≤ Pstar a := le_trans zero_le_one (Pstar_le_poly (by unfold famA at ha400; linarith)).1
    rw [norm_neg, norm_toLp_real hmf1]
    have hle : ∫ x in Ioi 0,
        (x * (β * deriv (fun b => asmF' K K' b ν (mZero K K' b ν) x) β)) ^ 2 * gw a x ≤
        ∫ x in Ioi 0,
        ((x * (β * deriv (fun b => asmF' K K' b ν (mZero K K' b ν) x) β)) ^ 2 +
          (x * (β * deriv (fun b => asmW' K K' b ν (mZero K K' b ν) x) β)) ^ 2) * gw a x := by
      refine setIntegral_mono_on hIf1 hI7' measurableSet_Ioi fun x _ => ?_
      have := sq_nonneg (x * (β * deriv (fun b => asmW' K K' b ν (mZero K K' b ν) x) β))
      have := gw_pos a x
      nlinarith
    calc _ ≤ √(∫ x in Ioi 0,
          ((x * (β * deriv (fun b => asmF' K K' b ν (mZero K K' b ν) x) β)) ^ 2 +
            (x * (β * deriv (fun b => asmW' K K' b ν (mZero K K' b ν) x) β)) ^ 2) * gw a x) :=
          Real.sqrt_le_sqrt hle
      _ ≤ C₂ * a ^ 7 * Pstar a := h7le'
      _ ≤ (C₀ + C₁ + C₂ + 2 * C₃ + C₄) * (a + 1) ^ 7 * Pstar a := by
          have hc : C₂ ≤ C₀ + C₁ + C₂ + 2 * C₃ + C₄ := by linarith
          have h7 : a ^ 7 ≤ (a + 1) ^ 7 := pow_le_pow_left₀ ha0 (by linarith) 7
          have := mul_le_mul hc h7 (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right this hP0
  · have hA1 : 1 ≤ a + 1 := by linarith
    have hP0 : 0 ≤ Pstar a := le_trans zero_le_one (Pstar_le_poly (by unfold famA at ha400; linarith)).1
    rw [norm_neg, norm_toLp_real hmw1]
    have hle : ∫ x in Ioi 0,
        (x * (β * deriv (fun b => asmW' K K' b ν (mZero K K' b ν) x) β)) ^ 2 * gw a x ≤
        ∫ x in Ioi 0,
        ((x * (β * deriv (fun b => asmF' K K' b ν (mZero K K' b ν) x) β)) ^ 2 +
          (x * (β * deriv (fun b => asmW' K K' b ν (mZero K K' b ν) x) β)) ^ 2) * gw a x := by
      refine setIntegral_mono_on hIf2 hI7' measurableSet_Ioi fun x _ => ?_
      have := sq_nonneg (x * (β * deriv (fun b => asmF' K K' b ν (mZero K K' b ν) x) β))
      have := gw_pos a x
      nlinarith
    calc _ ≤ √(∫ x in Ioi 0,
          ((x * (β * deriv (fun b => asmF' K K' b ν (mZero K K' b ν) x) β)) ^ 2 +
            (x * (β * deriv (fun b => asmW' K K' b ν (mZero K K' b ν) x) β)) ^ 2) * gw a x) :=
          Real.sqrt_le_sqrt hle
      _ ≤ C₂ * a ^ 7 * Pstar a := h7le'
      _ ≤ (C₀ + C₁ + C₂ + 2 * C₃ + C₄) * (a + 1) ^ 7 * Pstar a := by
          have hc : C₂ ≤ C₀ + C₁ + C₂ + 2 * C₃ + C₄ := by linarith
          have h7 : a ^ 7 ≤ (a + 1) ^ 7 := pow_le_pow_left₀ ha0 (by linarith) 7
          have := mul_le_mul hc h7 (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right this hP0
  -- the cold bounds `(H8)`
  · obtain ⟨ξm, hξm, hmax, hcold⟩ := hH8f β h3 ν hν
    obtain ⟨ξm', hξm', hmax', -, hcold'⟩ := hH8D β h4 ν hν
    have hPeq : asmP K K' β ν (mZero K K' β ν) ξm' = asmP K K' β ν (mZero K K' β ν) ξm :=
      asmP_max_eq hξm' hξm hmax' hmax
    refine ⟨ξm, hξm, hmax, fun x hxI => ?_⟩
    have hxI' : x ∈ Icc 0 (1 + (-(100 * log (asmP K K' β ν (mZero K K' β ν) ξm)) - innerC0) /
        asmP K K' β ν (mZero K K' β ν) ξm) := hxI
    have hgw : gw (a / ν) x = exp (-(famA K K' ν β * x ^ 2) / (2 * ν)) := by
      unfold gw famA; congr 1; rw [← hadef]; field_simp
    have hμ0 : 0 ≤ famMu K K' ν β * asmP K K' β ν (mZero K K' β ν) ξm := by
      exact mul_nonneg hμpos.le (Real.sqrt_nonneg _)
    constructor
    · obtain ⟨fd, hfd, hb⟩ := hcold x hxI'
      rw [hfd.deriv, hgw]
      calc _ ≤ 2 * C₃ * famA K K' ν β * famMu K K' ν β * asmP K K' β ν (mZero K K' β ν) ξm := hb
        _ ≤ (C₀ + C₁ + C₂ + 2 * C₃ + C₄) * a * famMu K K' ν β *
            asmP K K' β ν (mZero K K' β ν) ξm := by
          have hc : 2 * C₃ ≤ C₀ + C₁ + C₂ + 2 * C₃ + C₄ := by linarith
          have e1 : 2 * C₃ * famA K K' ν β * famMu K K' ν β * asmP K K' β ν (mZero K K' β ν) ξm =
              2 * C₃ * (a * (famMu K K' ν β * asmP K K' β ν (mZero K K' β ν) ξm)) := by
            unfold famA; rw [← hadef]; ring
          have e2 : (C₀ + C₁ + C₂ + 2 * C₃ + C₄) * a * famMu K K' ν β *
              asmP K K' β ν (mZero K K' β ν) ξm =
              (C₀ + C₁ + C₂ + 2 * C₃ + C₄) * (a * (famMu K K' ν β *
                asmP K K' β ν (mZero K K' β ν) ξm)) := by ring
          rw [e1, e2]
          exact mul_le_mul_of_nonneg_right hc (mul_nonneg ha0 hμ0)
    · have hxI'' : x ∈ Icc 0 (1 + (-(100 * log (asmP K K' β ν (mZero K K' β ν) ξm')) -
          innerC0) / asmP K K' β ν (mZero K K' β ν) ξm') := by rw [hPeq]; exact hxI'
      obtain ⟨fpd, hfpd, -, -, hb⟩ := hcold' x hxI''
      rw [hfpd.deriv, hgw]
      rw [hPeq] at hb
      calc _ ≤ C₄ * famA K K' ν β * famMu K K' ν β * asmP K K' β ν (mZero K K' β ν) ξm := hb
        _ ≤ (C₀ + C₁ + C₂ + 2 * C₃ + C₄) * a * famMu K K' ν β *
            asmP K K' β ν (mZero K K' β ν) ξm := by
          have hc : C₄ ≤ C₀ + C₁ + C₂ + 2 * C₃ + C₄ := by linarith
          have e1 : C₄ * famA K K' ν β * famMu K K' ν β * asmP K K' β ν (mZero K K' β ν) ξm =
              C₄ * (a * (famMu K K' ν β * asmP K K' β ν (mZero K K' β ν) ξm)) := by
            unfold famA; rw [← hadef]; ring
          have e2 : (C₀ + C₁ + C₂ + 2 * C₃ + C₄) * a * famMu K K' ν β *
              asmP K K' β ν (mZero K K' β ν) ξm =
              (C₀ + C₁ + C₂ + 2 * C₃ + C₄) * (a * (famMu K K' ν β *
                asmP K K' β ν (mZero K K' β ν) ξm)) := by ring
          rw [e1, e2]
          exact mul_le_mul_of_nonneg_right hc (mul_nonneg ha0 hμ0)

end ThermoBlowup
