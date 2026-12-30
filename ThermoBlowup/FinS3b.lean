/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track S (Part 3b): Complete Static Part of `Need.central_row_bounds` (N9)

Combines `FinS3a.central_row_bounds_part13_final` (parts (1) & (3), including `C¹` dual kernels
with quartic hot bounds) and `FinS3b0.sigmaDotFn_bound_final` (part (2), unconditional `σ̇` bound)
into `central_row_bounds_static_final : central_row_bounds_static Φ.PF`.
-/
import ThermoBlowup.FinS3a
import ThermoBlowup.FinS3b0

open Real Set Filter Topology MeasureTheory Metric

namespace ThermoBlowup.Dyn.Final.S

open ThermoBlowup ThermoBlowup.Dyn

/-- **Complete Track S static part of `Need.central_row_bounds Φ.PF` (N9)**.
Combined with Track M's `central_row_bounds_diff Φ.PF` via `central_row_bounds_of_parts`, this
gives full `Dyn.VIIA.Need.central_row_bounds Φ.PF`. -/
theorem central_row_bounds_static_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) :
    central_row_bounds_static Φ.PF := by
  obtain ⟨N₁, β₁, hβ₁, h1⟩ := central_row_bounds_part13_final Φ
  obtain ⟨N₂, β₂, _, h2⟩ := sigmaDotFn_bound_final Φ
  obtain ⟨β_cf, hcf⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  let N : PosPoly := N₁.add N₂
  let β₀ : ℝ := max (max β₁ β₂) β_cf
  refine ⟨N, β₀, hβ₁.trans ((le_max_left _ _).trans (le_max_left _ _)), fun β hβ hβ0 => ?_⟩
  have hβ1 : β₁ ≤ β := ((le_max_left _ _).trans (le_max_left _ _)).trans hβ0
  have hβ2 : β₂ ≤ β := ((le_max_right _ _).trans (le_max_left _ _)).trans hβ0
  have hβ_cf : β_cf ≤ β := (le_max_right _ _).trans hβ0
  let a := refA ν β
  let P := refP ν β
  have hCF := hcf β hβ_cf ν ⟨Φ.hν1, Φ.hν2.le⟩
  have ha50 : (50000 : ℝ) ≤ a := hCF.ha
  have hP8 : (10 : ℝ) ^ 8 ≤ P := hCF.hPb
  have ha0 : 0 < a := by linarith only [ha50]
  have hP0 : 0 < P := by linarith only [hP8]
  have hN1 : N₁.eval a ≤ N.eval a := by
    simp only [N, PosPoly.eval_add]; linarith only [N₂.eval_nonneg ha0.le]
  have hN2 : N₂.eval a ≤ N.eval a := by
    simp only [N, PosPoly.eval_add]; linarith only [N₁.eval_nonneg ha0.le]
  obtain ⟨hpart1, hpart3⟩ := h1 β hβ hβ1
  have hpart2 := h2 β hβ hβ2
  refine ⟨fun i hi => ?_, fun u v hu hv => ?_, ?_⟩
  · obtain ⟨hp1, hp2, hp3, hp4, ψu, ψv, hc1, hc2, hint, htail⟩ := hpart1 i hi
    exact ⟨hp1.trans (div_le_div_of_nonneg_right hN1 hP0.le),
      hp2.trans (div_le_div_of_nonneg_right hN1 hP0.le),
      hp3.trans hN1,
      fun h => (hp4 h).trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hN1 hP0.le) (norm_nonneg h)),
      ψu, ψv, hc1, hc2, hint,
      fun x hx => (htail x hx).trans (mul_le_mul_of_nonneg_right hN1 (by positivity))⟩
  · exact (hpart2 u v hu hv).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hN2 hP0.le) (x2Norm_nonneg _ _ _))
  · exact ⟨hpart3.1.trans (mul_le_mul_of_nonneg_right hN1 (Real.rpow_nonneg hP0.le _)),
      hpart3.2.1, hpart3.2.2⟩

end ThermoBlowup.Dyn.Final.S
