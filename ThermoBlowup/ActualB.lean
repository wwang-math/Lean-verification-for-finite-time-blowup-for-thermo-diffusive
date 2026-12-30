/-
Copyright (c) 2026. All rights reserved.

Theorem `directv4:thm:B` and Theorem `ampadjv4:theorem` for the actual amplitude row, part 1.

* `RowODE`: the real adjoint system of a left eigenrow (the paper's `(directv4:eq:A1)`,
  `(directv4:eq:A2)` multiplied out, in the form of `AmpRowData.hode`) on `(0, ∞)`, with
  continuous `u, u', v, v'` on `[0, ∞)` and the Neumann conditions.
* `rowODE_of_data`: the real parts `u = Re ŵ_u`, `v = Re ŵ_v` of the Riesz densities of the actual
  row solve it.
* `re_sq_integral_le`, `density_norm_le`: `∫_0^∞ m u² ≤ ‖w_u‖² ≤ ‖ψ‖²`, and the same for `v`.
* `RowODE.flux_v`, `RowODE.flux_u`: the flux identities `(directv4:eq:F1)`, `(directv4:eq:F2)` from
  `0`: `m(ξ)v'(ξ) = ∫_0^ξ m(λv - Fς)` and `νm(ξ)(u' + a(L - 1)ξu)(ξ) = ∫_0^ξ m((λ - μ)u - Eς)`,
  `ς = -u + Lv`, `L = ν⁻¹`.
-/
import ThermoBlowup.AmpPositive
import ThermoBlowup.RedThermBlock
import ThermoBlowup.DirectAdjoint

open Real Set Filter Topology MeasureTheory Metric ComplexConjugate

namespace ThermoBlowup

/-- **The real adjoint system** of a left eigenrow (equations `(directv4:eq:A1)`,
`(directv4:eq:A2)` multiplied out, as in `AmpRowData.hode`):
`u'' = ν⁻¹(λu - ν⁻¹Ev - (μ - E)u + (2ν - 1)axu' + (1 - ν)a(ax² - 1)u)`,
`v'' = axv' + λv - ν⁻¹Fv + Fu` on `(0, ∞)` (`F = Ef`), with continuous `u, u', v, v'` on `[0, ∞)`
and the Neumann conditions `u'(0) = v'(0) = 0`. -/
structure RowODE (a ν lam μ : ℝ) (E F u u' v v' : ℝ → ℝ) : Prop where
  du : ∀ x, 0 < x → HasDerivAt u (u' x) x
  dv : ∀ x, 0 < x → HasDerivAt v (v' x) x
  du' : ∀ x, 0 < x → HasDerivAt u' (ν⁻¹ * (lam * u x - ν⁻¹ * E x * v x - (μ - E x) * u x +
    (2 * ν - 1) * a * x * u' x + (1 - ν) * a * (a * x ^ 2 - 1) * u x)) x
  dv' : ∀ x, 0 < x → HasDerivAt v' (a * x * v' x + (lam * v x - ν⁻¹ * F x * v x + F x * u x)) x
  cu : ContinuousOn u (Ici 0)
  cv : ContinuousOn v (Ici 0)
  cu' : ContinuousOn u' (Ici 0)
  cv' : ContinuousOn v' (Ici 0)
  u'0 : u' 0 = 0
  v'0 : v' 0 = 0

variable {K K' : ℝ → ℝ → ℝ}

/-- **The real densities of the actual row solve the real adjoint system.** -/
theorem rowODE_of_data {ν N₀ β : ℝ} {hν1 : 1 / 2 ≤ ν} {hν2 : ν < 1}
    {ha : 0 < (mZero K K' β ν).2.2.2.1} {P : CoupledProfile} {lamA : ℝ}
    {φ : (ouDomain ha).prod (ouDomain ha)}
    {ψ : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ} {wu wv : ouDomain ha}
    (D : AmpRowData K K' ν N₀ β hν1 hν2 ha P lamA φ ψ wu wv) :
    RowODE (mZero K K' β ν).2.2.2.1 ν lamA P.μ P.E P.F
      (fun x => (ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re)
      (fun x => (ouRepD ha wu x).re)
      (fun x => (ouRep ha (wv : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re)
      (fun x => (ouRepD ha wv x).re) where
  du x hx := hasDerivAt_re (D.hode x hx).1
  dv x hx := hasDerivAt_re (D.hode x hx).2.1
  du' x hx := (hasDerivAt_re (D.hode x hx).2.2.1).congr_deriv (by
    rw [← Complex.ofReal_inv]
    simp only [Complex.sub_re, Complex.add_re, re_real_mul] <;> ring)
  dv' x hx := (hasDerivAt_re (D.hode x hx).2.2.2).congr_deriv (by
    simp only [Complex.sub_re, Complex.add_re, re_real_mul] <;> ring)
  cu := Complex.continuous_re.comp_continuousOn D.hWuc
  cv := Complex.continuous_re.comp_continuousOn D.hWvc
  cu' := Complex.continuous_re.comp_continuousOn D.hDuc
  cv' := Complex.continuous_re.comp_continuousOn D.hDvc
  u'0 := by simp only [D.hDu0, Complex.zero_re]
  v'0 := by simp only [D.hDv0, Complex.zero_re]

section L2

variable {a : ℝ}

/-- `∫_0^∞ m(Re ŵ)² ≤ ‖w‖²` for `w` in the operator domain. -/
lemma re_sq_integral_le (ha : 0 < a) (w : ouDomain ha) :
    IntegrableOn (fun x => gw a x * (ouRep ha (w : Lp ℂ 2 (ouMeasure a)) x).re ^ 2) (Ioi 0) ∧
      ∫ x in Ioi 0, gw a x * (ouRep ha (w : Lp ℂ 2 (ouMeasure a)) x).re ^ 2 ≤
        ‖(w : Lp ℂ 2 (ouMeasure a))‖ ^ 2 := by
  obtain ⟨hI, -, -⟩ := domain_sq_facts ha w (le_refl (0 : ℝ))
  have hform := mem_formDomain_of_ouDomain ha w
  have hrep := ouRep_spec ha hform
  have hgw : ∀ x, gw a x = ouW a x := fun x => by rw [ouW_eq_exp]; rfl
  have hle : ∀ x, gw a x * (ouRep ha (w : Lp ℂ 2 (ouMeasure a)) x).re ^ 2 ≤
      ouW a x * ‖ouRep ha (w : Lp ℂ 2 (ouMeasure a)) x‖ ^ 2 := fun x => by
    rw [hgw]
    have h0 := Complex.re_sq_le_normSq (ouRep ha (w : Lp ℂ 2 (ouMeasure a)) x)
    rw [Complex.normSq_eq_norm_sq] at h0
    have h1 : (ouRep ha (w : Lp ℂ 2 (ouMeasure a)) x).re ^ 2 ≤
        ‖ouRep ha (w : Lp ℂ 2 (ouMeasure a)) x‖ ^ 2 := by
      rw [pow_two ((ouRep ha (w : Lp ℂ 2 (ouMeasure a)) x).re)]; exact h0
    exact mul_le_mul_of_nonneg_left h1 (ouW_pos a x).le
  have hc : ContinuousOn (fun x => gw a x * (ouRep ha (w : Lp ℂ 2 (ouMeasure a)) x).re ^ 2)
      (Ioi 0) := by
    have hgc : Continuous (gw a) := by unfold gw; fun_prop
    exact hgc.continuousOn.mul ((Complex.continuous_re.comp_continuousOn
      (hrep.1.mono Ioi_subset_Ici_self)).pow 2)
  have hint : IntegrableOn (fun x => gw a x * (ouRep ha (w : Lp ℂ 2 (ouMeasure a)) x).re ^ 2)
      (Ioi 0) := by
    refine hI.mono' (hc.aestronglyMeasurable measurableSet_Ioi) ?_
    refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (gw_pos a x).le (sq_nonneg _))]
    exact hle x
  refine ⟨hint, ?_⟩
  rw [norm_sq_eq_setIntegral (w : Lp ℂ 2 (ouMeasure a)) hrep.2.1]
  exact setIntegral_mono_on hint hI measurableSet_Ioi fun x _ => hle x

end L2

/-- **The densities of a row are bounded by the row**: if `ψ(g) = ⟨w_u, g₁⟩ + ⟨w_v, g₂⟩`, then
`‖w_u‖, ‖w_v‖ ≤ ‖ψ‖`. -/
lemma density_norm_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ψ : H × H →L[ℂ] ℂ) (wu wv : H) (hrep : ∀ g : H × H, ψ g = inner ℂ wu g.1 + inner ℂ wv g.2) :
    ‖wu‖ ≤ ‖ψ‖ ∧ ‖wv‖ ≤ ‖ψ‖ := by
  have key : ∀ w : H, ‖w‖ ^ 2 ≤ ‖ψ‖ * ‖w‖ → ‖w‖ ≤ ‖ψ‖ := fun w h => by
    rcases (norm_nonneg w).eq_or_lt with h0 | h0
    · rw [← h0]; exact norm_nonneg ψ
    · nlinarith
  constructor
  · refine key wu ?_
    have h := hrep (wu, 0)
    simp only [inner_zero_right, add_zero] at h
    rw [inner_self_eq_norm_sq_to_K] at h
    have h2 : ‖ψ (wu, 0)‖ ≤ ‖ψ‖ * ‖((wu, 0) : H × H)‖ := ψ.le_opNorm _
    have h3 : ‖((wu, 0) : H × H)‖ ≤ ‖wu‖ := norm_prod_le_iff.mpr ⟨le_rfl, by simp⟩
    have h4 : ‖ψ (wu, 0)‖ = ‖wu‖ ^ 2 := by rw [h]; simp
    rw [h4] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left h3 ψ.opNorm_nonneg)
  · refine key wv ?_
    have h := hrep (0, wv)
    simp only [inner_zero_right, zero_add] at h
    rw [inner_self_eq_norm_sq_to_K] at h
    have h2 : ‖ψ (0, wv)‖ ≤ ‖ψ‖ * ‖((0, wv) : H × H)‖ := ψ.le_opNorm _
    have h3 : ‖((0, wv) : H × H)‖ ≤ ‖wv‖ := norm_prod_le_iff.mpr ⟨by simp, le_rfl⟩
    have h4 : ‖ψ (0, wv)‖ = ‖wv‖ ^ 2 := by rw [h]; simp
    rw [h4] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left h3 ψ.opNorm_nonneg)

/-! ### The flux identities -/

section Flux

variable {a ν lam μ : ℝ} {E F u u' v v' : ℝ → ℝ}

/-- FTC on `[0, ξ]` for a function continuous on `[0, ∞)` with a derivative on `(0, ∞)` that is
continuous on `[0, ∞)`. -/
lemma ftc_Ici {Φ g : ℝ → ℝ} (hΦ : ContinuousOn Φ (Ici 0)) (hg : ContinuousOn g (Ici 0))
    (hd : ∀ x, 0 < x → HasDerivAt Φ (g x) x) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    Φ ξ - Φ 0 = ∫ x in (0 : ℝ)..ξ, g x := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hξ (hΦ.mono Icc_subset_Ici_self)
    (fun x hx => hd x hx.1) ((hg.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hξ)]

/-- **`(directv4:eq:F1)` from `0`**: `m(ξ)v'(ξ) = ∫_0^ξ m(λv + Fu - ν⁻¹Fv)`. -/
theorem RowODE.flux_v (R : RowODE a ν lam μ E F u u' v v') (hFc : ContinuousOn F (Ici 0))
    {ξ : ℝ} (hξ : 0 ≤ ξ) :
    gw a ξ * v' ξ = ∫ x in (0 : ℝ)..ξ, gw a x * (lam * v x + F x * u x - ν⁻¹ * F x * v x) := by
  have hgc : Continuous (gw a) := by unfold gw; fun_prop
  have h := ftc_Ici (Φ := fun x => gw a x * v' x)
    (g := fun x => gw a x * (lam * v x + F x * u x - ν⁻¹ * F x * v x))
    (hgc.continuousOn.mul R.cv')
    (hgc.continuousOn.mul (((continuousOn_const.mul R.cv).add (hFc.mul R.cu)).sub
      ((continuousOn_const.mul hFc).mul R.cv)))
    (fun x hx => by
      have h1 := (hasDerivAt_gaussExpW a x).mul (R.dv' x hx)
      refine h1.congr_deriv ?_
      unfold gw
      ring) hξ
  simp only [R.v'0, mul_zero, sub_zero] at h
  exact h

/-- **`(directv4:eq:F2)` from `0`**: `νm(ξ)(u'(ξ) + a(ν⁻¹ - 1)ξu(ξ)) = ∫_0^ξ m((λ - μ)u - Eς)`
with `ς = -u + ν⁻¹v`. -/
theorem RowODE.flux_u (R : RowODE a ν lam μ E F u u' v v') (hν : ν ≠ 0)
    (hEc : ContinuousOn E (Ici 0)) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    ν * gw a ξ * (u' ξ + a * (ν⁻¹ - 1) * ξ * u ξ) =
      ∫ x in (0 : ℝ)..ξ, gw a x * ((lam - μ) * u x - E x * (-u x + ν⁻¹ * v x)) := by
  have hgc : Continuous (gw a) := by unfold gw; fun_prop
  have hxc : ContinuousOn (fun x : ℝ => x) (Ici 0) := continuousOn_id
  have h := ftc_Ici (Φ := fun x => ν * gw a x * (u' x + a * (ν⁻¹ - 1) * x * u x))
    (g := fun x => gw a x * ((lam - μ) * u x - E x * (-u x + ν⁻¹ * v x)))
    ((continuousOn_const.mul hgc.continuousOn).mul
      (R.cu'.add ((continuousOn_const.mul hxc).mul R.cu)))
    (hgc.continuousOn.mul ((continuousOn_const.mul R.cu).sub
      (hEc.mul (R.cu.neg.add (continuousOn_const.mul R.cv)))))
    (fun x hx => by
      have h1 := ((hasDerivAt_gaussExpW a x).const_mul ν).mul
        ((R.du' x hx).add (((hasDerivAt_id x).const_mul (a * (ν⁻¹ - 1))).mul (R.du x hx)))
      refine h1.congr_deriv ?_
      simp only [Pi.add_apply, Pi.mul_apply, id]
      unfold gw
      field_simp
      ring) hξ
  simp only [R.u'0, mul_zero, zero_mul, zero_add, sub_zero] at h
  exact h

end Flux

end ThermoBlowup
