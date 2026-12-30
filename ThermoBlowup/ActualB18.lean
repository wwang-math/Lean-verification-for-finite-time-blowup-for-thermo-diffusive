/-
Copyright (c) 2026. All rights reserved.

Theorem `ampadjv4:theorem` for the actual amplitude row, part 18: tools for the norm of the
remainder `J`.

* `clM2`, `integral_sq_le_of_bound`: `∫_0^∞ mw² ≤ C M₂` from `mw² ≤ C(1 + x)²e^{-x²/2}`,
  `M₂ = ∫_0^∞(1 + x)²e^{-x²/2}`.
* `inv_hRat_le`: `1/h(ξ₋) ≤ 2e^{-a(L-1)/2}`.
* `real_rep`: a self-adjoint (`star w = w`) element of `L²(m)` has the real continuous
  representative `Re w̃`.
* `norm_sq_of_real_rep`: `‖p‖² = ∫_0^∞ m r²` for a real representative `r`.
* `decomp_clm`: for `ψ(g) = ⟨w_u, g₁⟩ + ⟨w_v, g₂⟩` and real `c`, the remainder
  `J = ψ - c⟨h₀, ·₁⟩` is a bounded functional with `‖J‖ ≤ ‖w_u - ch₀‖ + ‖w_v‖`.
-/
import ThermoBlowup.ActualB17

open Real Set Filter Topology MeasureTheory ComplexConjugate

namespace ThermoBlowup

/-- `M₂ = ∫_0^∞ (1 + x)²e^{-x²/2}`. -/
noncomputable def clM2 : ℝ := ∫ x in Ioi (0 : ℝ), (1 + x) ^ 2 * gw 1 x

lemma integrableOn_poly2_gw : IntegrableOn (fun x : ℝ => (1 + x) ^ 2 * gw 1 x) (Ioi 0) := by
  have h := integrableOn_poly_gw' (r := 2) (b := 1) (by norm_num) (by norm_num)
  refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
  have e : (1 + x) ^ (2 : ℝ) = (1 + x) ^ (2 : ℕ) := by rw [← Real.rpow_natCast]; norm_num
  simp only [e]

lemma clM2_nonneg : 0 ≤ clM2 :=
  setIntegral_nonneg measurableSet_Ioi fun x _ => by have := gw_pos 1 x; positivity

/-- `∫_0^∞ mw² ≤ CM₂` from a pointwise bound by `C(1 + x)²e^{-x²/2}`. -/
lemma integral_sq_le_of_bound {a C : ℝ} {w : ℝ → ℝ}
    (hb : ∀ x, 0 < x → gw a x * w x ^ 2 ≤ C * ((1 + x) ^ 2 * gw 1 x)) :
    ∫ x in Ioi 0, gw a x * w x ^ 2 ≤ C * clM2 := by
  unfold clM2
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg ?_ (integrableOn_poly2_gw.const_mul C) ?_
  · exact Filter.Eventually.of_forall fun x => mul_nonneg (gw_pos a x).le (sq_nonneg _)
  · exact (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx => hb x hx)

lemma ouW_eq_gw (a x : ℝ) : ouW a x = gw a x := by
  unfold ouW gw; congr 1; ring

section Inv

variable {a ν μ P Cq : ℝ} {E F f f' : ℝ → ℝ}

/-- `1/h(ξ₋) ≤ 2e^{-a(L-1)/2}` (as `as̃ ≤ 1/6`). -/
lemma inv_hRat_le (H : DirectHyp a ν μ P innerC0 Cq E F f f') (has : a * clSt P ≤ 1 / 6) :
    1 / hRat a ν (stripX P (-(100 * log P))) ≤ 2 * exp (-(a * (ν⁻¹ - 1) / 2)) := by
  have hν0 : 0 < ν := by linarith [H.hν1]
  have ha0 : 0 < a := by linarith [H.ha]
  have hPl := P_large H.ha H.hPa.1
  have hP0 : 0 < P := by linarith
  have hL1 : 1 ≤ ν⁻¹ := by rw [le_inv_comm₀ one_pos hν0, inv_one]; linarith [H.hν2]
  have hL2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith [H.hν1]
  obtain ⟨hm0, -⟩ := xi_minus_facts H
  set ξm := stripX P (-(100 * log P)) with hξm
  set st := clSt P with hst
  have hst0 : 0 ≤ st := clSt_nonneg (by linarith)
  have hst1 : st ≤ 1 / 6 := by
    have : st ≤ a * st := le_mul_of_one_le_left hst0 (by linarith [H.ha])
    linarith
  have hξm1 : 1 - st ≤ ξm := by
    rw [hξm, hst]; unfold stripX clSt
    have : -((100 * log P + |innerC0|) / P) ≤ (-(100 * log P) - innerC0) / P := by
      rw [← neg_div]; apply div_le_div_of_nonneg_right _ hP0.le
      linarith [le_abs_self innerC0]
    linarith
  have hξm2 : 1 - 2 * st ≤ ξm ^ 2 := by nlinarith
  have hlow : exp (a * (ν⁻¹ - 1) / 2) / 2 ≤ hRat a ν ξm := by
    unfold hRat expSq
    have h1 : a * (ν⁻¹ - 1) / 2 * (1 - 2 * st) ≤ a * (ν⁻¹ - 1) / 2 * ξm ^ 2 :=
      mul_le_mul_of_nonneg_left hξm2 (by nlinarith)
    have h2 : a * (ν⁻¹ - 1) / 2 - 1 / 6 ≤ a * (ν⁻¹ - 1) / 2 * (1 - 2 * st) := by
      have : a * (ν⁻¹ - 1) * st ≤ a * 1 * st :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) ha0.le) hst0
      nlinarith
    have h3 : exp (a * (ν⁻¹ - 1) / 2 - 1 / 6) ≤ exp (a * (ν⁻¹ - 1) / 2 * ξm ^ 2) :=
      exp_le_exp.mpr (h2.trans h1)
    have h4 : exp (a * (ν⁻¹ - 1) / 2) / 2 ≤ exp (a * (ν⁻¹ - 1) / 2 - 1 / 6) := by
      rw [exp_sub]
      have h5 : exp (1 / 6) ≤ 2 := by
        refine le_of_pow_le_pow_left₀ (by norm_num : (6 : ℕ) ≠ 0) (by norm_num) ?_
        rw [← Real.exp_nat_mul]
        have := Real.exp_one_lt_d9
        norm_num
        linarith
      rw [div_le_div_iff₀ (by norm_num) (exp_pos _)]
      exact mul_le_mul_of_nonneg_left h5 (exp_pos _).le
    linarith
  have hpos := hRat_pos a ν ξm
  rw [div_le_iff₀ hpos]
  have : exp (-(a * (ν⁻¹ - 1) / 2)) * exp (a * (ν⁻¹ - 1) / 2) = 1 := by
    rw [← exp_add]; simp
  nlinarith [exp_pos (-(a * (ν⁻¹ - 1) / 2))]

end Inv

section Rep

variable {a : ℝ}

/-- **The real representative** of a self-adjoint element of the form domain. -/
lemma real_rep (ha : 0 < a) (w : ouDomain ha)
    (hw : star (w : Lp ℂ 2 (ouMeasure a)) = w) :
    ((w : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun x => (((ouRep ha (w : Lp ℂ 2 (ouMeasure a)) x).re : ℝ) : ℂ) := by
  have h1 := Lp.coeFn_star (w : Lp ℂ 2 (ouMeasure a))
  rw [hw] at h1
  have h2 := (ouRep_spec ha (mem_formDomain_of_ouDomain ha w)).2.1
  filter_upwards [h1, h2] with x hx1 hx2
  rw [Pi.star_apply] at hx1
  have hc : conj (((w : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) x) = ((w : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) x :=
    hx1.symm
  rw [Complex.conj_eq_iff_re] at hc
  rw [← hc, hx2]

/-- `‖p‖² = ∫_0^∞ m r²` for a real representative `r`. -/
lemma norm_sq_of_real_rep (p : Lp ℂ 2 (ouMeasure a)) {r : ℝ → ℝ}
    (hp : (p : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => ((r x : ℝ) : ℂ)) :
    ‖p‖ ^ 2 = ∫ x in Ioi 0, gw a x * r x ^ 2 := by
  rw [norm_sq_eq_setIntegral p hp]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, ouW_eq_gw]

end Rep

section Clm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **The remainder functional**: if `ψ(g) = ⟨w_u, g₁⟩ + ⟨w_v, g₂⟩` and `c` is real, then
`ψ = c⟨h₀, ·₁⟩ + J` with `‖J‖ ≤ ‖w_u - ch₀‖ + ‖w_v‖`. -/
theorem decomp_clm (ψ : H × H →L[ℂ] ℂ) (wu wv h₀ : H) (c : ℝ)
    (hrep : ∀ g : H × H, ψ g = inner ℂ wu g.1 + inner ℂ wv g.2) :
    ∃ J : H × H →L[ℂ] ℂ, (∀ g, ψ g = (c : ℂ) * inner ℂ h₀ g.1 + J g) ∧
      ‖J‖ ≤ ‖wu - (c : ℂ) • h₀‖ + ‖wv‖ := by
  refine ⟨(innerSL ℂ (wu - (c : ℂ) • h₀)).comp (ContinuousLinearMap.fst ℂ H H) +
    (innerSL ℂ wv).comp (ContinuousLinearMap.snd ℂ H H), fun g => ?_, ?_⟩
  · rw [hrep g]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply,
      inner_sub_left, inner_smul_left, Complex.conj_ofReal]
    ring
  · calc _ ≤ ‖(innerSL ℂ (wu - (c : ℂ) • h₀)).comp (ContinuousLinearMap.fst ℂ H H)‖ +
          ‖(innerSL ℂ wv).comp (ContinuousLinearMap.snd ℂ H H)‖ :=
          ContinuousLinearMap.opNorm_add_le _ _
      _ ≤ ‖innerSL ℂ (wu - (c : ℂ) • h₀)‖ * ‖ContinuousLinearMap.fst ℂ H H‖ +
          ‖innerSL ℂ wv‖ * ‖ContinuousLinearMap.snd ℂ H H‖ :=
          add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _)
      _ ≤ ‖wu - (c : ℂ) • h₀‖ * 1 + ‖wv‖ * 1 := by
          rw [innerSL_apply_norm, innerSL_apply_norm]
          gcongr
          · exact ContinuousLinearMap.norm_fst_le ℂ H H
          · exact ContinuousLinearMap.norm_snd_le ℂ H H
      _ = ‖wu - (c : ℂ) • h₀‖ + ‖wv‖ := by ring

end Clm

end ThermoBlowup
