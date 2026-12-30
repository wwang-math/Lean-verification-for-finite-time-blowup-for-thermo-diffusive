/-
Copyright (c) 2026. All rights reserved.

# Theorem `fuelcommonv4:resolvent` for the constructed profiles, as stated

`fuelcommonv4_family_uniform` gives, for all large `β` uniformly in `ν ∈ [1/2, 1]`, the
conclusions of Theorem `fuelcommonv4:resolvent` for the Hermite realization of the common-weight
fuel operator `T_m = ν∂² − ax∂ + μ − E` of the profile at the matching zero, with the uniform residue
bound `‖P_f‖ ≤ √(12N)`. This file adds the last two assertions of the theorem with one uniform
constant `C`: `‖R_m(z)‖ ≤ C/(a + |z|)` on the half-plane `Re z ≥ −a/16` (so the regular part is
`O(a⁻¹)` on the circle `|z| = a/16`), and away from zero `‖(z − T_m)⁻¹g‖ ≤ (C/|z|)‖g‖`, the
resolvent being `z⁻¹P_f + R_m(z)` (every solution of `(z − T_m)u = g` is this one).
-/
import ThermoBlowup.FuelResidue

open Real Set MeasureTheory Filter

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

/-- **Theorem `fuelcommonv4:resolvent` for the constructed profiles, as stated.** For all large
`β`, uniformly in `ν ∈ [1/2, 1]`: the conclusions of the theorem (`CommonHyp.Conclusions`:
coercivity on `Y_f`, the `Y_f`-resolvent bound `12/(a + |z|)`, the pole decomposition with
uniqueness, holomorphy of `R_m` through zero and the derivative bounds), and, with one constant
`C` independent of `β` and `ν`, `‖R_m(z)‖ ≤ C/(a + |z|)` on `Re z ≥ −a/16` and
`‖z⁻¹P_fg + R_m(z)g‖ ≤ (C/|z|)‖g‖` for `z ≠ 0` there. -/
theorem fuelcommonv4_family_stated (hF : ColdFamily K K') :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν (hν : ν ∈ Icc (1 / 2 : ℝ) 1),
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (hEm : Measurable (profE K K' β ν (mZero K K' β ν)))
        (KE : ℝ) (hEK : ∀ x, profE K K' β ν (mZero K K' β ν) x ≤ KE)
        (hcn : ClassicalNeumann (asmF K K' β ν (mZero K K' β ν))
          (asmF' K K' β ν (mZero K K' β ν)) (profF2 K K' β ν (mZero K K' β ν)))
        (H : CommonHyp ha hν.1 hν.2
          (fun x => mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 -
            profE K K' β ν (mZero K K' β ν) x)
          (measurable_const.sub hEm) (fuel_K_nonneg (profE_nonneg K K' β ν _) hEK)
          (fuel_V_bound (profE_nonneg K K' β ν _) hEK)
          (mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1)
          ⟨hcn.toH ha, hcn.mem_ouDomain ha⟩ (nullH ha hν.1 hν.2 hcn)),
        H.Conclusions ∧
        (∀ z : ℂ, -((mZero K K' β ν).2.2.2.1 / 16) ≤ z.re →
          ‖H.Rm z‖ ≤ C / ((mZero K K' β ν).2.2.2.1 + ‖z‖)) ∧
        ∀ z : ℂ, z ≠ 0 → -((mZero K K' β ν).2.2.2.1 / 16) ≤ z.re →
          ∀ g : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1),
            ‖z⁻¹ • commonProj (nullH ha hν.1 hν.2 hcn) (hcn.toH ha) g + H.Rm z g‖ ≤
              C / ‖z‖ * ‖g‖ := by
  obtain ⟨β₀, h⟩ := fuelcommonv4_family_uniform hF (K := K) (K' := K')
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = √(12 * resN) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; exact Real.sqrt_nonneg _
  refine ⟨c + 12 * (1 + c), by positivity, β₀, fun β hβ ν hν => ?_⟩
  obtain ⟨ha, hEm, KE, hEK, hcn, H, hconc, hP, hR⟩ := h β hβ ν hν
  rw [← hc] at hP hR
  refine ⟨ha, hEm, KE, hEK, hcn, H, hconc, fun z hz => ?_, fun z hz0 hz g => ?_⟩
  · refine (hR z hz).trans ?_
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have ha' : 0 < (mZero K K' β ν).2.2.2.1 := ha
    have hR' := hR z hz
    have h1 : ‖z⁻¹ • commonProj (nullH ha hν.1 hν.2 hcn) (hcn.toH ha) g‖ ≤ c / ‖z‖ * ‖g‖ := by
      rw [norm_smul, norm_inv]
      calc ‖z‖⁻¹ * ‖commonProj (nullH ha hν.1 hν.2 hcn) (hcn.toH ha) g‖
          ≤ ‖z‖⁻¹ * (‖commonProj (nullH ha hν.1 hν.2 hcn) (hcn.toH ha)‖ * ‖g‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (by positivity)
        _ ≤ ‖z‖⁻¹ * (c * ‖g‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hP (norm_nonneg _))
              (by positivity)
        _ = c / ‖z‖ * ‖g‖ := by rw [div_eq_inv_mul]; ring
    have h2 : ‖H.Rm z g‖ ≤ 12 * (1 + c) / ‖z‖ * ‖g‖ := by
      calc ‖H.Rm z g‖ ≤ ‖H.Rm z‖ * ‖g‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ 12 * (1 + c) / ((mZero K K' β ν).2.2.2.1 + ‖z‖) * ‖g‖ :=
            mul_le_mul_of_nonneg_right hR' (norm_nonneg _)
        _ ≤ 12 * (1 + c) / ‖z‖ * ‖g‖ := by
            apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
            exact div_le_div_of_nonneg_left (by positivity) hzpos (by linarith)
    calc ‖z⁻¹ • commonProj (nullH ha hν.1 hν.2 hcn) (hcn.toH ha) g + H.Rm z g‖
        ≤ ‖z⁻¹ • commonProj (nullH ha hν.1 hν.2 hcn) (hcn.toH ha) g‖ + ‖H.Rm z g‖ :=
          norm_add_le _ _
      _ ≤ c / ‖z‖ * ‖g‖ + 12 * (1 + c) / ‖z‖ * ‖g‖ := add_le_add h1 h2
      _ = (c + 12 * (1 + c)) / ‖z‖ * ‖g‖ := by ring

end ThermoBlowup
