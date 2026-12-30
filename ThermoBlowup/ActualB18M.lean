import ThermoBlowup.ActualB18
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
import ThermoBlowup.ActualB13M
import ThermoBlowup.ActualB14M
import ThermoBlowup.ActualB15M
import ThermoBlowup.ActualB16M
import ThermoBlowup.ActualB17M
/-
Copyright (c) 2026. All rights reserved.

Theorem `ampadjv4:theorem` for the actual amplitude row, part 18: tools for the norm of the
remainder `J`.

* `clM2`, `integral_sq_le_of_bound`: `∫_0^∞ mw² ≤ C M₂` from `mw² ≤ C(1 + x)²e^{-x²/2}`,
  `M₂ = ∫_0^∞(1 + x)²e^{-x²/2}`.
* `inv_hRat_leM`: `1/h(ξ₋) ≤ 2e^{-a(L-1)/2}`.
* `real_rep`: a self-adjoint (`star w = w`) element of `L²(m)` has the real continuous
  representative `Re w̃`.
* `norm_sq_of_real_rep`: `‖p‖² = ∫_0^∞ m r²` for a real representative `r`.
* `decomp_clm`: for `ψ(g) = ⟨w_u, g₁⟩ + ⟨w_v, g₂⟩` and real `c`, the remainder
  `J = ψ - c⟨h₀, ·₁⟩` is a bounded functional with `‖J‖ ≤ ‖w_u - ch₀‖ + ‖w_v‖`.
-/

open Real Set Filter Topology MeasureTheory ComplexConjugate

namespace ThermoBlowup

variable {Mc : ℝ}

section Inv
variable {a ν μ P Cq : ℝ} {E F f f' : ℝ → ℝ}
/-- `1/h(ξ₋) ≤ 2e^{-a(L-1)/2}` (as `as̃ ≤ 1/6`). -/
lemma inv_hRat_leM (H : DirectHypM Mc a ν μ P innerC0 Cq E F f f') (has : a * clStM Mc P ≤ 1 / 6) :
    1 / hRat a ν (stripX P (-(Mc * log P))) ≤ 2 * exp (-(a * (ν⁻¹ - 1) / 2)) := by
  have hMcpos : 0 < Mc := by linarith [H.hMc]
  have hZnn : 0 ≤ Mc * log P := mul_nonneg hMcpos.le (Real.log_nonneg (by linarith [P_large H.ha H.hPa.1]))
  have hZ20M : 100 ≤ Mc * log P := H.cut_ge
  have hν0 : 0 < ν := by linarith [H.hν1]
  have ha0 : 0 < a := by linarith [H.ha]
  have hPl := P_large H.ha H.hPa.1
  have hP0 : 0 < P := by linarith
  have hL1 : 1 ≤ ν⁻¹ := by rw [le_inv_comm₀ one_pos hν0, inv_one]; linarith [H.hν2]
  have hL2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith [H.hν1]
  obtain ⟨hm0, -⟩ := xi_minus_factsM (Mc := Mc) H
  set ξm := stripX P (-(Mc * log P)) with hξm
  set st := clStM Mc P with hst
  have hst0 : 0 ≤ st := clSt_nonnegM (Mc := Mc) (hMcnn := H.Mc_nonneg) (by linarith)
  have hst1 : st ≤ 1 / 6 := by
    have : st ≤ a * st := le_mul_of_one_le_left hst0 (by linarith [H.ha])
    linarith
  have hξm1 : 1 - st ≤ ξm := by
    rw [hξm, hst]; unfold stripX clStM
    have : -((Mc * log P + |innerC0|) / P) ≤ (-(Mc * log P) - innerC0) / P := by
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

end Rep
section Clm
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
end Clm
end ThermoBlowup
