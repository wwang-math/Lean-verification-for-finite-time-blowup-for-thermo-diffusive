import ThermoBlowup.ActualB13
import ThermoBlowup.DirectHypM
import ThermoBlowup.ActualB4M
import ThermoBlowup.ActualB5M
import ThermoBlowup.ActualB6M
import ThermoBlowup.ActualB7M
import ThermoBlowup.ActualB8M
import ThermoBlowup.ActualB9M
import ThermoBlowup.ActualB10M
import ThermoBlowup.ActualB11M
import ThermoBlowup.ActualB12M
/-
Copyright (c) 2026. All rights reserved.

Theorem `directv4:thm:B` for the actual amplitude row, part 13: the cold Volterra equations and
Lemma `directv4:lem:cold`.

* `hRat`, `psiT`: `h = m/m_ν = e^{a(L-1)ξ²/2}` and the natural fuel density `Ψ = hψ_u`
  (extended to `ξ < 0` by `ψ_u(0)`, so that it is continuous on `ℝ`).
* `RowODE.psi_volterra`: from `(directv4:eq:F2)`,
  `Ψ = Ψ(0) + 𝒦[(λ - μ)Ψ - hEς]` with the operator `𝒦 = coldK a L` of `ColdRow.lean`.
* `RowODE.v_volterra`: from `(directv4:eq:F1)`, `ψ_v = ψ_v(0) + 𝒱₁[λψ_v - Fς]`.
* `fuel_volterraM`: the fuel equation gives `f = f(0) + 𝒦[(E - μ)f]`.
* `cold_row_bound_B`: `cold_row_bound` with `μ𝒦(X) ≤ B` in place of `≤ 12`.
-/

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

variable {Mc : ℝ}

section Volterra
variable {a ν lam μ : ℝ} {E F u u' v v' : ℝ → ℝ}
end Volterra
section Fuel
variable {a ν μ P c₀ Cq : ℝ} {E F f f' : ℝ → ℝ}
/-- **The Volterra equation of the fuel**: `f = f(0) + 𝒦[(E - μ)f]` on `[0, ∞)`. -/
theorem fuel_volterraM (H : DirectHypM Mc a ν μ P c₀ Cq E F f f') {ξ : ℝ} (hξ : 0 ≤ ξ) :
    f ξ = f 0 + coldK a ν⁻¹ (fun s => (E (max s 0) - μ) * f (max s 0)) ξ := by
  have hν0 : 0 < ν := by linarith [H.hν1]
  set Φf : ℝ → ℝ := fun s => (E (max s 0) - μ) * f (max s 0) with hΦf
  have hΦc : Continuous Φf :=
    ((continuous_ext0 H.hEc).sub continuous_const).mul (continuous_ext0 H.hfc)
  have hf'c : ContinuousOn f' (Ici 0) := fun x hx =>
    ((H.hode x hx).2.continuousAt).continuousWithinAt
  -- the flux `m_νf' = L∫_0^ξ m_ν(E - μ)f`
  have hgc : Continuous (gw (a * ν⁻¹)) := continuous_gw _
  have hflux : ∀ x, 0 ≤ x → gw (a * ν⁻¹) x * f' x =
      ∫ s in (0 : ℝ)..x, ν⁻¹ * (gw (a * ν⁻¹) s * Φf s) := by
    intro x hx
    have h := ftc_Ici (Φ := fun y => gw (a * ν⁻¹) y * f' y)
      (g := fun s => ν⁻¹ * (gw (a * ν⁻¹) s * Φf s))
      (hgc.continuousOn.mul hf'c) (continuous_const.mul (hgc.mul hΦc)).continuousOn
      (fun y hy => by
        have h1 := (hasDerivAt_gaussExpW (a * ν⁻¹) y).mul (H.hode y hy.le).2
        refine h1.congr_deriv ?_
        simp only [hΦf, max_eq_left hy.le]
        unfold gw
        field_simp
        ring) hx
    rw [← h, H.hf'0, mul_zero, sub_zero]
  have key := ftc_Ici (Φ := f)
    (g := fun t => ν⁻¹ * expSq (a * ν⁻¹ / 2) t * ∫ s in (0 : ℝ)..t, gw (a * ν⁻¹) s * Φf s)
    H.hfc (continuous_coldIntegrand hΦc).continuousOn (fun x hx => ?_) hξ
  · have e : coldK a ν⁻¹ Φf ξ =
        ∫ t in (0 : ℝ)..ξ, ν⁻¹ * expSq (a * ν⁻¹ / 2) t *
          ∫ s in (0 : ℝ)..t, gw (a * ν⁻¹) s * Φf s := rfl
    rw [e]; linarith
  · refine (H.hode x hx.le).1.congr_deriv ?_
    have h := hflux x hx.le
    rw [intervalIntegral.integral_const_mul] at h
    have e1 := expSq_mul_gw (a * ν⁻¹) x
    calc f' x = (expSq (a * ν⁻¹ / 2) x * gw (a * ν⁻¹) x) * f' x := by rw [e1, one_mul]
      _ = expSq (a * ν⁻¹ / 2) x * (gw (a * ν⁻¹) x * f' x) := by ring
      _ = ν⁻¹ * expSq (a * ν⁻¹ / 2) x * ∫ s in (0 : ℝ)..x, gw (a * ν⁻¹) s * Φf s := by
          rw [h]; ring

end Fuel

end ThermoBlowup
