/-
Copyright (c) 2026. All rights reserved.

# The transfer to the zone identity (low-annulus reduction `lowv4:reduction`)

For `f, h ∈ L²(ℝ)` and the unitary `U`:
`⟨f, U S_z U⁻¹h⟩ = ⟨√r U⁻¹f, Γ_z(G - EΦ_zG)⟩`, `G = √r U⁻¹h` (`inner_conjU_schur`), since `U` is
unitary and `√r` is a real multiplier. For continuous `f` supported in `[-Z, Z]` (with
`c₀ - P/2 < -Z`) the source `√r U⁻¹f` has the continuous representative
`x ↦ √r(x)√P e^{ax²/4}f(c₀ + P(x - 1))` (`sr_gauge_ae`), and integrals over `(0, ∞)` of functions
supported in `[x(-Z), x(Z)]` become `P⁻¹∫_{-Z}^Z` in the inner variable (`setIntegral_Ioi_xof`).
-/
import ThermoBlowup.RedUnitary
import ThermoBlowup.RedBlockFuel
import ThermoBlowup.LowThreshold

open MeasureTheory Set Filter Topology Complex
open scoped ComplexConjugate InnerProductSpace

namespace ThermoBlowup

section Transfer

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)
local notation "L2R" => Lp ℂ 2 (volume : Measure ℝ)

/-- **The transfer of the conjugated Schur operator**. -/
theorem inner_conjU_schur (U : 𝓗 ≃ₗᵢ[ℂ] L2R) (sr ME : Mult) (Γ Φ : 𝓗 →L[ℂ] 𝓗) (f h : L2R) :
    ⟪f, conjU U.symm (schurOp sr ME Γ Φ) h⟫_ℂ =
      ⟪sr.op (U.symm f), Γ (sr.op (U.symm h) - ME.op (Φ (sr.op (U.symm h))))⟫_ℂ := by
  rw [conjU_apply, LinearIsometryEquiv.symm_symm, schurOp_apply]
  have h1 : ⟪f, U (sr.op (Γ (sr.op (U.symm h) - ME.op (Φ (sr.op (U.symm h))))))⟫_ℂ =
      ⟪U.symm f, sr.op (Γ (sr.op (U.symm h) - ME.op (Φ (sr.op (U.symm h)))))⟫_ℂ := by
    rw [← LinearIsometryEquiv.inner_map_map U.symm, LinearIsometryEquiv.symm_apply_apply]
  rw [h1]
  exact inner_mulOp sr.f sr.meas sr.K0 sr.bound _ _

/-- **The continuous representative of `√r U⁻¹f`**. -/
lemma sr_gauge_ae {P c₀ Z : ℝ} (hP : 0 < P) (sr : Mult) {f : ℝ → ℂ} (hf : Continuous f)
    (hfs : ∀ t, t ∉ Icc (-Z) Z → f t = 0) (hZP : c₀ - P / 2 < -Z) :
    (((sr.op ((gaugeU (a := a) (c₀ := c₀) hP).symm (toL2 hf hfs)) : 𝓗) : ℝ → ℂ)) =ᵐ[ouMeasure a]
      fun x => (sr.f x : ℂ) * (((Real.sqrt P * Real.exp (a * x ^ 2 / 4) : ℝ) : ℂ) *
        f (c₀ + P * (x - 1))) := by
  have hvan : ∀ η, η ≤ c₀ - P / 2 → f η = 0 := fun η hη =>
    hfs η fun h => by linarith [h.1]
  filter_upwards [Mult.op_ae sr ((gaugeU (a := a) (c₀ := c₀) hP).symm (toL2 hf hfs)),
    gaugeU_symm_ae_aff (a := a) (c₀ := c₀) hP (toL2 hf hfs) (toL2_ae hf hfs) hvan] with x h1 h2
  rw [h1, h2]

/-- A continuous function vanishing for `t > Z` and for `t < -Z` vanishes at `±Z`. -/
lemma vanish_closed {Z : ℝ} {f : ℝ → ℂ} (hf : Continuous f) (hfs : ∀ t, t ∉ Icc (-Z) Z → f t = 0)
    {t : ℝ} (ht : t ∉ Ioo (-Z) Z) : f t = 0 := by
  by_cases h1 : t ∈ Icc (-Z) Z
  · -- `t = ±Z`
    have hb : t = -Z ∨ t = Z := by
      simp only [mem_Ioo, not_and_or, not_lt] at ht
      rcases ht with h | h
      · left; linarith [h1.1]
      · right; linarith [h1.2]
    rcases hb with hb | hb
    · rw [hb]
      have hlim : Tendsto f (𝓝[<] (-Z)) (𝓝 (f (-Z))) := hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have h0 : f =ᶠ[𝓝[<] (-Z)] fun _ => 0 :=
        eventually_nhdsWithin_of_forall fun s hs => hfs s fun h => by
          simp only [mem_Iio] at hs; linarith [h.1]
      exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' h0.symm)
    · rw [hb]
      have hlim : Tendsto f (𝓝[>] Z) (𝓝 (f Z)) := hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have h0 : f =ᶠ[𝓝[>] Z] fun _ => 0 :=
        eventually_nhdsWithin_of_forall fun s hs => hfs s fun h => by
          simp only [mem_Ioi] at hs; linarith [h.2]
      exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' h0.symm)
  · exact hfs t h1

/-- **The change of variables to the inner variable**: for `F` continuous and vanishing off
`[x(-Z), x(Z)]` with `x(-Z) > 0`, `∫_{(0,∞)}F = P⁻¹∫_{-Z}^Z F(x(η))dη`. -/
lemma setIntegral_Ioi_xof {P c₀ Z : ℝ} (hP : 0 < P) (hZ : 0 ≤ Z) {F : ℝ → ℂ}
    (hxc : 0 < xof P c₀ (-Z)) (hFs : ∀ x, x ∉ Icc (xof P c₀ (-Z)) (xof P c₀ Z) → F x = 0) :
    ∫ x in Ioi 0, F x = (1 / P : ℝ) * ∫ η in (-Z)..Z, F (xof P c₀ η) := by
  have hle : xof P c₀ (-Z) ≤ xof P c₀ Z := by
    unfold xof; have : (-Z - c₀) / P ≤ (Z - c₀) / P := div_le_div_of_nonneg_right (by linarith) hP.le
    linarith
  have h1 : ∫ x in Ioi 0, F x = ∫ x, F x := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hFs x fun h => ?_
    exact hx (show (0 : ℝ) < x by linarith [h.1])
  rw [h1, integral_eq_interval_of_supp hle hFs]
  have e : ∀ η, xof P c₀ η = P⁻¹ * η + (1 - c₀ / P) := fun η => by unfold xof; field_simp; ring
  simp only [e]
  rw [intervalIntegral.integral_comp_mul_add (fun x => F x) (inv_ne_zero hP.ne') (1 - c₀ / P),
    inv_inv, ← e, ← e, Complex.real_smul]
  have hPC : (P : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  push_cast
  field_simp

end Transfer

end ThermoBlowup
