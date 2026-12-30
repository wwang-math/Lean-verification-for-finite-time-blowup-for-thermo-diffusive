/-
Copyright (c) 2026. All rights reserved.

# The coupled resolvent on the fixed low circle (Theorem `fixedlowv4:resolvent`, at a point)

At a point `z` of the fixed low circle `|z| = ρa` where `I - S_z` is invertible with
`‖(I - S_z)⁻¹‖ ≤ M_w`, the elimination bound (`circle_resolvent_bound`) with the pole split of the
fuel resolvent, the double pole, the residue row, the fixed-low column `‖Φ_z√r‖ ≤ κ₁` (its first
Hermite moment is bounded by the column itself, since `|z| ≥ ρa`) and the total reaction
`∫r ≤ 1 + 800ZP` gives `‖R(z)‖ ≤ N/|z|` (`fl_resolvent_core`). The factor `P^{1/2}` of the
rows and the factor `P^{-1/2}` of the column `κ₁` cancel in `N` (equation
`fixedlowv4:resolvent`).
-/
import ThermoBlowup.CPResolventFamily

open MeasureTheory Set Filter Topology Complex Metric Real
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup

section FLResolventCore

set_option maxHeartbeats 4000000 in
/-- **The coupled resolvent at one point from the explicit inputs** (Proposition
`centralprojv4:resolvent` at the point): the elimination bound with the pole split, the double
pole, the residue row, the columns and the total reaction, assembled by `cp_rhs_le`. -/
theorem fl_resolvent_core (Pr : CoupledProfile) {a ν : ℝ} (ha : 0 < a) (ha400 : 400 ≤ a)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hν0 : 0 < ν) (hPμ0 : 0 ≤ Pr.μ) (hPμ1 : Pr.μ ≤ 1)
    {Γ Φ : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2.le Pr.Vm) (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) Φ)
    {R : ℂ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a) →L[ℂ]
      Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))}
    (HR : IsResolventOn (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))
      (nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))) R)
    {V : ℝ → ℝ} {hV : Measurable V} {KV : ℝ} {hK0 : 0 ≤ KV} {hK : ∀ x, |V x| ≤ KV}
    {Fd : ouDomain ha} {hvec : Lp ℂ 2 (ouMeasure a)} {μc : ℝ}
    (H : CommonHyp ha hν1 hν2.le V hV hK0 hK μc Fd hvec) (hμc : μc = Pr.μ) (hVm : Pr.Vm.f = V)
    {C₁ : ℝ} (hC₁ : ‖commonProj hvec (Fd : Lp ℂ 2 (ouMeasure a))‖ ≤ C₁)
    {φ φ₁ : ℝ → ℝ}
    (hFd : ((Fd : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (φ x : ℂ))
    (hFform : formNormSq ha (Fd : Lp ℂ 2 (ouMeasure a)) = ∫ x in Ioi 0, ouW a x * φ₁ x ^ 2)
    {β η Kη Ps Z κ₁ Mw : ℝ} (hβ0 : 0 < β) (hPs0 : 0 < Ps) (hPβ : Ps ≤ 2 * (a + 4) * β)
    (hcl1 : ∫ x in Ioi 0, ouW a x * (φ x - β * ν) ^ 2 ≤ (β * ν * η) ^ 2)
    (hcl2 : ∫ x in Ioi 0, ouW a x * φ₁ x ^ 2 ≤ (β * ν * η) ^ 2)
    (hη0 : 0 ≤ η) (hη : η ≤ hermC a 0 / 2) (hηP : η ^ 2 * Ps ≤ Kη)
    (hEφ : ∫ x in Ioi 0, ouW a x * (Pr.E x * φ x) = ν * (2 * a * hermC a 0 ^ 2))
    (hZ0 : 0 ≤ Z)
    (hSi : IntegrableOn (fun x => (Pr.Sr hν0).f x ^ 2) (Ioi 0))
    (hS : ∫ x in Ioi 0, (Pr.Sr hν0).f x ^ 2 ≤ 1 + 800 * Z * Ps)
    (hmi : IntegrableOn (fun x => (Pr.Sr hν0).f x ^ 2 * ouW a x) (Ioi 0))
    (hm : ∫ x in Ioi 0, (Pr.Sr hν0).f x ^ 2 * ouW a x = 2 * a * hermC a 0 ^ 2)
    {z : ℂ} (hzlow : a ^ 2 / Ps ≤ ‖z‖) (hzs16 : ‖z‖ ≤ a / 16) (hzre : -(a / 16) ≤ z.re)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρz : ρ * a ≤ ‖z‖)
    (hzR : z ∈ nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)))
    (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm))
    (hu : IsUnit (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z)))
    (hMw : ‖Ring.inverse (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z))‖ ≤ Mw)
    (hκ : ‖(Φ z).comp ((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))‖ ≤ κ₁) :
    ‖R z‖ ≤ cpNres a C₁ (1 + C₁) (40 * C₁) κ₁ (κ₁ / ρ) (κ₁ / ρ) ((1 + 800 * Z * Ps) * a ^ 2)
      (2 * C₁ * (Real.sqrt (2 * a) + Real.sqrt (Real.sqrt (64 * (16 + 8 * a))) *
        Real.sqrt (1 / 4 + 800 * Z * Kη * a))) Mw / ‖z‖ := by
  subst hμc
  have ha1 : 1 ≤ a := by linarith
  have hC₁0 : 0 ≤ C₁ := (norm_nonneg _).trans hC₁
  have hC₀ := hermC_pos ha 0
  have hzpos : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hzlow
  have hz0 : z ≠ 0 := norm_pos_iff.mp hzpos
  have hzΓ : z ∈ nonEig (ouGenLin ha) := mem_nonEig_ouGenLin ha (by linarith) hz0
  have hz8 : -(a / 8) ≤ z.re := by linarith
  have hzs : ‖z‖ ≤ a / 2 := by linarith
  have hμa : Pr.μ ≤ a := by linarith
  have hzn0 : 0 ≤ ‖z‖ := norm_nonneg _
  have hκ0 : 0 ≤ κ₁ := (norm_nonneg _).trans hκ
  -- the fuel resolvent split
  have hsplitΦ := fuel_resolvent_eq H Pr.Vm hVm HΦ hzΦ hz0 hzre
  -- `F` near the constant `βν`
  have hk0 : 0 < β * ν := by positivity
  have hn₀ := norm_sub_const_le ha _ hFd hk0.le hη0 hcl1
  have hd₀ : formNormSq ha (Fd : Lp ℂ 2 (ouMeasure a)) ≤ (β * ν * η) ^ 2 := by
    rw [hFform]; exact hcl2
  have hnF := norm_F_lower ha _ hk0.le hn₀ hη
  -- the regular resolvent
  have hid : ‖ContinuousLinearMap.id ℂ (Lp ℂ 2 (ouMeasure a)) -
      commonProj hvec (Fd : Lp ℂ 2 (ouMeasure a))‖ ≤ 1 + C₁ :=
    (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le hC₁)
  have hρf : ‖H.regRes z hzre‖ ≤ 12 * (1 + C₁) / a := by
    refine (H.norm_regRes_le z hzre).trans ?_
    have h1 : 12 * ‖ContinuousLinearMap.id ℂ (Lp ℂ 2 (ouMeasure a)) -
        commonProj hvec (Fd : Lp ℂ 2 (ouMeasure a))‖ ≤ 12 * (1 + C₁) := by linarith
    calc 12 * ‖ContinuousLinearMap.id ℂ (Lp ℂ 2 (ouMeasure a)) -
          commonProj hvec (Fd : Lp ℂ 2 (ouMeasure a))‖ / (a + ‖z‖)
        ≤ 12 * (1 + C₁) / (a + ‖z‖) := div_le_div_of_nonneg_right h1 (by positivity)
      _ ≤ 12 * (1 + C₁) / a := div_le_div_of_nonneg_left (by positivity) ha (by linarith)
  have hRfE : ∀ g, H.regRes z hzre g ∈ formDomain ha ∧
      formNormSq ha (H.regRes z hzre g) ≤ 130 * (1 + C₁) ^ 2 / a * ‖g‖ ^ 2 := by
    intro g
    obtain ⟨hmem, -, -, -⟩ := H.regRes_spec z hzre g
    refine ⟨mem_formDomain_of_ouDomain ha ⟨_, hmem⟩, ?_⟩
    refine (H.regRes_energy z hzre g).trans ?_
    have hPg : ‖commonProj hvec (Fd : Lp ℂ 2 (ouMeasure a)) g‖ ≤ C₁ * ‖g‖ :=
      ((commonProj hvec (Fd : Lp ℂ 2 (ouMeasure a))).le_opNorm g).trans
        (mul_le_mul_of_nonneg_right hC₁ (norm_nonneg g))
    have h1 : ‖g - commonProj hvec (Fd : Lp ℂ 2 (ouMeasure a)) g‖ ≤ (1 + C₁) * ‖g‖ := by
      have := norm_sub_le g (commonProj hvec (Fd : Lp ℂ 2 (ouMeasure a)) g)
      linarith
    have h2 : ‖g - commonProj hvec (Fd : Lp ℂ 2 (ouMeasure a)) g‖ ^ 2 ≤ ((1 + C₁) * ‖g‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    calc 130 * ‖g - commonProj hvec (Fd : Lp ℂ 2 (ouMeasure a)) g‖ ^ 2 / (a + ‖z‖)
        ≤ 130 * ((1 + C₁) * ‖g‖) ^ 2 / a :=
          div_le_div₀ (by positivity) (by linarith) ha (by linarith)
      _ = 130 * (1 + C₁) ^ 2 / a * ‖g‖ ^ 2 := by ring
  -- the double pole and the residue row
  have hFn : 0 ≤ ‖(Fd : Lp ℂ 2 (ouMeasure a))‖ := norm_nonneg _
  have h3 : ‖commonProj hvec (Fd : Lp ℂ 2 (ouMeasure a))‖ / ‖(Fd : Lp ℂ 2 (ouMeasure a))‖ ≤
      C₁ / ‖(Fd : Lp ℂ 2 (ouMeasure a))‖ := div_le_div_of_nonneg_right hC₁ hFn
  have hDP : ∀ g, ‖frameD ha ν Pr.μ (commonProj hvec (Fd : Lp ℂ 2 (ouMeasure a)) g)‖ ≤
      C₁ / ‖(Fd : Lp ℂ 2 (ouMeasure a))‖ * (ν * (2 * a * hermC a 0 ^ 2) / hermC a 0) * ‖g‖ := by
    intro g
    have h := frameD_commonProj_le H (E := Pr.E) (fun x => by rw [← hVm]; rfl) hFd g
    rw [hEφ, abs_of_nonneg (by positivity)] at h
    refine h.trans ?_
    have hX : 0 ≤ ν * (2 * a * hermC a 0 ^ 2) / hermC a 0 := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hX) (norm_nonneg g)
  have hτ : ∀ g, ‖((Pr.Sr hν0).op (frameBreg ha ν Pr.μ z
      (commonProj hvec (Fd : Lp ℂ 2 (ouMeasure a)) g)) : Lp ℂ 2 (ouMeasure a))‖ ≤
      C₁ / ‖(Fd : Lp ℂ 2 (ouMeasure a))‖ * (|β * ν| * Real.sqrt (2 * a * hermC a 0 ^ 2) +
        Real.sqrt (Real.sqrt (4 * (4 * (β * ν * η)) ^ 2 * (16 * (β * ν * η) ^ 2 +
          a / 2 * (4 * (β * ν * η)) ^ 2))) * Real.sqrt (1 + 800 * Z * Ps)) * ‖g‖ := by
    intro g
    have h := sr_frameBreg_commonProj_le H hν1 hν2.le hPμ0 hμa z (Pr.Sr hν0) (β * ν)
      hn₀ hd₀ hSi hS hmi (le_of_eq hm) g
    refine h.trans ?_
    have hX : 0 ≤ |β * ν| * Real.sqrt (2 * a * hermC a 0 ^ 2) +
        Real.sqrt (Real.sqrt (4 * (4 * (β * ν * η)) ^ 2 * (16 * (β * ν * η) ^ 2 +
          a / 2 * (4 * (β * ν * η)) ^ 2))) * Real.sqrt (1 + 800 * Z * Ps) := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hX) (norm_nonneg g)
  -- the first moment of the column
  have hm₁ : ‖(innerSL ℂ (hermiteBasis ha 1 : Lp ℂ 2 (ouMeasure a))).comp ((Φ z).comp
      ((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)))‖ ≤ κ₁ := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [innerSL_apply_norm, (hermiteBasis ha).orthonormal.1 1, one_mul]
    exact hκ
  -- the assembled bound at the point
  have hbound := circle_resolvent_bound Pr ha ha1 hν1 hν2.le hν0 hPμ0 hμa HΓ HΦ HR hzΓ hzΦ hzR
    hz8 hz0 hzs hu hMw (commonProj hvec (Fd : Lp ℂ 2 (ouMeasure a))) (H.regRes z hzre)
    (fun x => by rw [hsplitΦ]; rfl) hC₁ hρf hRfE hDP hτ hκ hm₁ hSi hS hmi (le_of_eq hm)
  refine hbound.trans ?_
  -- the normalized inputs
  have hδ := delta_t_le ha1 hν0 hβ0 hC₀ hnF hPβ hPs0 hzlow hC₁0
  have hτ' := tau_le ha1 hk0 hη0 hC₀ (one_le_a_hermC0_sq ha1) hη hηP hnF hC₁0 hZ0 rfl hPs0.le
  have hρa : ρ * a ≤ ‖z‖ := hρz
  have hρ1 : ρ ≤ ‖z‖ := by nlinarith
  have hm' : a * κ₁ ≤ κ₁ / ρ * ‖z‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hρ0]
    have := mul_le_mul_of_nonneg_left hρz hκ0
    linarith
  have hμκ : Pr.μ * κ₁ ≤ κ₁ / ρ * ‖z‖ := by
    have h1 : Pr.μ * κ₁ ≤ 1 * κ₁ := mul_le_mul_of_nonneg_right hPμ1 hκ0
    have h2 : κ₁ ≤ κ₁ / ρ * ‖z‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hρ0]
      exact mul_le_mul_of_nonneg_left hρ1 hκ0
    linarith
  have hR : (1 + 800 * Z * Ps) * ‖z‖ ^ 2 ≤ (1 + 800 * Z * Ps) * a ^ 2 := by
    have h1 : ‖z‖ ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hzn0 (by linarith) 2
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  exact cp_rhs_le (p := C₁) ha1 hν1 hν2.le hPμ0 hPμ1 hzpos hC₁0 hC₁0 le_rfl (by positivity)
    le_rfl (rf_t_le ha hzn0 hzs16 hC₁0) (by positivity) le_rfl (by positivity) hδ
    (by positivity) hτ' hκ0 le_rfl (by positivity) hm' hμκ (by positivity) hR (by positivity)
    le_rfl ((norm_nonneg _).trans hMw) le_rfl

end FLResolventCore

end ThermoBlowup
