import ThermoBlowup.ActualB26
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
import ThermoBlowup.ActualB18M
import ThermoBlowup.ActualB19M
import ThermoBlowup.ActualB24M
import ThermoBlowup.ActualB25M
/-
Copyright (c) 2026. All rights reserved.

Corollary `directv4:cor:239` for the actual amplitude row, part 3: the three pieces of
`∫_0^∞ mEς²` (Theorem `directv4:thm:B`(a) for the actual row).

* cold `[0, ξ₋]`: `E ≤ E_c` and `ς² ≤ (1 + L)²(ψ_u² + ψ_v²)` give `≤ E_c(1 + L)²·2N²`
  (`burn_cold`);
* strip `[ξ₋, ξ₊]`: `|ς| ≤ Σ̄`, `E ≤ νP²/2`, `m ≤ 3m(1)/2` give `≤ (3m(1)/2)(νP²/2)Σ̄²(ξ₊ - ξ₋)`
  (`burn_strip`);
* hot `[ξ₊, ∞)`: `actual_hot_pieceM` with `A₊ ≤ Σ̄`, `K_h ≤ k_SS̄ + k_GΣ̄`.

`actual_burningM` adds them for the actual row under the hypotheses of `actual_direct_inputsM`.
-/

open Real Set Filter Topology MeasureTheory Metric

namespace ThermoBlowup

variable {Mc : ℝ}

section Pieces

end Pieces
section Burning
variable {a ν lam μ P Cq : ℝ} {E F f f' u u' v v' : ℝ → ℝ}
/-- `(A₊² + K_h²P) ≤ Σ̄² + K̄²P` from `0 ≤ A₊ ≤ Σ̄`, `0 ≤ K_h ≤ K̄`. -/
lemma hot_factor_monoM {Ap Sg Kh Kb P : ℝ} (hAp : 0 ≤ Ap) (hApS : Ap ≤ Sg) (hKh : 0 ≤ Kh)
    (hKb : Kh ≤ Kb) (hP : 0 ≤ P) : Ap ^ 2 + Kh ^ 2 * P ≤ Sg ^ 2 + Kb ^ 2 * P := by
  have h1 : Ap ^ 2 ≤ Sg ^ 2 := pow_le_pow_left₀ hAp hApS 2
  have h2 : Kh ^ 2 ≤ Kb ^ 2 := pow_le_pow_left₀ hKh hKb 2
  have h3 := mul_le_mul_of_nonneg_right h2 hP
  linarith

/-- **Theorem `directv4:thm:B`(a) for the actual row, explicit form**: under the hypotheses of
`actual_direct_inputsM (Mc := Mc)` (and `40a ≤ P`),
`∫_0^∞ mEς² ≤ E_c(1 + L)²·2N² + (3m(1)/2)(νP²/2)Σ̄²(2Z/P) + c_hN₀(Σ̄² + (k_SS̄ + k_GΣ̄)²P)`. -/
theorem actual_burningM (R : RowODE a ν lam μ E F u u' v v')
    (H : DirectHypM Mc a ν μ P innerC0 Cq E F f f') (G : RowGrowth a ν u u' v v') {Np : ℝ}
    (hNp : 0 ≤ Np)
    (hu : IntegrableOn (fun x => gw a x * u x ^ 2) (Ioi 0))
    (hu2 : ∫ x in Ioi 0, gw a x * u x ^ 2 ≤ Np ^ 2)
    (hv : IntegrableOn (fun x => gw a x * v x ^ 2) (Ioi 0))
    (hv2 : ∫ x in Ioi 0, gw a x * v x ^ 2 ≤ Np ^ 2)
    {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ (Z Rt : ℝ) (ς ς' r : ℝ → ℝ), 20 ≤ Z →
      (∀ η ∈ Icc (-Z) Z, HasDerivAt ς (ς' η) η) →
      (∀ η ∈ Icc (-Z) Z, HasDerivAt ς' (stripQ η * ς η + r η) η) →
      (∀ η ∈ Icc (-Z) Z, |r η| ≤ Rt) →
      ∀ η ∈ Icc (-Z) Z,
        |ς η - (ς 20 * fundY2' 20 - ς' 20 * fundY2 20) * fundY1 η| ≤
            K * (1 + η ^ 2) * (Rt + |ς Z| + |ς' Z|) ∧
        |ς' η - (ς 20 * fundY2' 20 - ς' 20 * fundY2 20) * fundY1' η| ≤
            K * (1 + |η|) * (Rt + |ς Z| + |ς' Z|))
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hℓ : |lam - μ| ≤ C₀ * μ) (hC₀μ : C₀ * μ ≤ 1)
    (hlam : |lam| ≤ a / 16) (hμ1 : μ ≤ 1)
    (hcond : ν⁻¹ / 16 + ν⁻¹ * μ / a ≤ (ν⁻¹ - 1) * (a / 2 - 1))
    (hcond2 : |ν⁻¹ - 2| ≤ a * (ν⁻¹ - 1))
    (hcond3 : ν⁻¹ ≤ a ^ 2 * (ν⁻¹ - 1))
    (hcond4 : 20 + 5 * |ν⁻¹ - 2| * a ≤ a ^ 2 * (ν⁻¹ - 1) / 8)
    (hfsmall : 23 * exp (-((Mc * log P - 20) / 50)) ≤ 1 / 2)
    (hc : 2 * (Mc * log P) * (Cq * a ^ 6 / P * (1 + Mc * log P) *
      (1 / 2 + (6 + |innerC0| + Mc * log P) + Cq * a ^ 6 / P * (1 + Mc * log P))) ≤ 1 / 16)
    (hCV : (Cplus + 2 * (6 + |innerC0|) * exp (-innerC0)) * exp (-(Mc * log P / √2)) ≤ 1 / 16)
    (has : a * clStM Mc P ≤ 1 / 6) (hP5 : 5 * a ^ 2 ≤ 12 * P ^ 2) (hPa : 80 * a ≤ 3 * P)
    (hα₁ : clα₁M Mc a ν P ≤ 1 / 4)
    (hθ : 36 * clKapM Mc P K * clα₂M Mc a ν P Cq + 17 * clKapM Mc P K * clα₃M Mc P + clα₄M Mc P K ≤ 1 / 2)
    (hα23 : 4 * clα₂M Mc a ν P Cq + 2 * clα₃M Mc P ≤ 1)
    (hθv : clCsgM Mc a ν P * clC2M Mc a ν P K lam + clThvM Mc a ν P lam ≤ 1 / 2)
    (hP40 : 40 * a ≤ P) :
    IntegrableOn (fun x => gw a x * E x * (-u x + ν⁻¹ * v x) ^ 2) (Ioi 0) ∧
      ∫ x in Ioi 0, gw a x * E x * (-u x + ν⁻¹ * v x) ^ 2 ≤
        Cq * P ^ 2 * exp (-(Mc * log P)) * (1 + ν⁻¹) ^ 2 * (2 * Np ^ 2) +
        3 / 2 * gw a 1 * (ν * P ^ 2 / 2) * clSgBM Mc a ν P Cq lam μ C₀ Np K ^ 2 *
          (2 * (Mc * log P) / P) +
        (3 * ν / 2 * (20 + 2 * 3 ^ 10 + 1) + ν) * (240 * a ^ 2 * (1 + clM10) + 2) *
          (clSgBM Mc a ν P Cq lam μ C₀ Np K ^ 2 +
            (clKhSM Mc a ν P * clSvBM Mc a ν P Cq lam μ C₀ Np K +
              clKhGM Mc a ν P * clSgBM Mc a ν P Cq lam μ C₀ Np K) ^ 2 * P) := by
  have hMcpos : 0 < Mc := by linarith [H.hMc]
  have hZnn : 0 ≤ Mc * log P := mul_nonneg hMcpos.le (Real.log_nonneg (by linarith [P_large H.ha H.hPa.1]))
  have hZ20M : 100 ≤ Mc * log P := H.cut_ge
  have hν0 : 0 < ν := by linarith [H.hν1]
  have ha0 : 0 < a := by linarith [H.ha]
  have hL0 : 0 < ν⁻¹ := inv_pos.mpr hν0
  have hPl := P_large H.ha H.hPa.1
  have hP0 : 0 < P := by linarith
  obtain ⟨hm0, hmp⟩ := xi_minus_factsM (Mc := Mc) H
  obtain ⟨hξ1, hξ2, hηξ⟩ := xi_plus_factsM (Mc := Mc) H
  obtain ⟨hDI1, hDI2, -⟩ := actual_direct_inputsM (Mc := Mc) R H G hNp hu hu2 hv hv2 hK0 hK hC₀ hℓ hC₀μ
    hlam hμ1 hcond hcond2 hcond3 hcond4 hfsmall hc hCV has hP5 hPa hα₁ hθ hα23 hθv
  set SvB := clSvBM Mc a ν P Cq lam μ C₀ Np K with hSvBdef
  set SgB := clSgBM Mc a ν P Cq lam μ C₀ Np K with hSgBdef
  have hSgB1 : ∀ η ∈ Icc (-(Mc * log P)) (Mc * log P), |stripS ν u v P η| ≤ SgB := fun η hη =>
    le_trans (by linarith [abs_nonneg (stripS' ν u' v' P η)]) (hDI2 η hη)
  have hSvB0 : 0 ≤ SvB := by
    have h := hDI1 (stripX P (-(Mc * log P))) le_rfl
    have h1 : 0 < 1 + (stripX P (-(Mc * log P))) := by linarith
    by_contra hneg
    push_neg at hneg
    have : SvB * (1 + (stripX P (-(Mc * log P)))) < 0 := mul_neg_of_neg_of_pos hneg h1
    linarith [abs_nonneg (v (stripX P (-(Mc * log P))))]
  have hZ : (Mc * log P) ∈ Icc (-(Mc * log P)) (Mc * log P) := by
    have := one_le_log_of_large hPl
    exact ⟨by linarith, le_rfl⟩
  have hSgB0 : 0 ≤ SgB := le_trans (abs_nonneg _) (hSgB1 _ hZ)
  have hςs := strip_sigma_xiM (Mc := Mc) H hSgB1
  -- the cold piece
  have hEc0 : 0 ≤ Cq * P ^ 2 * exp (-(Mc * log P)) := by
    have := H.hH4 0 ⟨le_rfl, hm0⟩
    have := (H.hE 0 le_rfl).1
    linarith
  obtain ⟨i1, b1⟩ := burn_cold (L := ν⁻¹) (Np := Np) (ξm := (stripX P (-(Mc * log P)))) hL0.le hEc0 H.hEc R.cu R.cv
    (fun x hx => (H.hE x hx.1.le).1) (fun x hx => H.hH4 x ⟨hx.1.le, hx.2⟩) hu hu2 hv hv2
  -- the strip piece
  obtain ⟨i2, b2⟩ := burn_strip (a := a) (L := ν⁻¹) (G := 3 / 2 * gw a 1) (B := ν * P ^ 2 / 2)
    (Sg := SgB) hmp hm0 H.hEc R.cu R.cv (by positivity)
    (fun x hx => (H.hE x (le_trans hm0 hx.1)).1) (fun x hx => (H.hE x (le_trans hm0 hx.1)).2)
    (fun x hx => (strip_gw_boundsM (Mc := Mc) H has hx).2) hςs
  have hlen : (stripX P (Mc * log P)) - (stripX P (-(Mc * log P))) = 2 * (Mc * log P) / P := by
    unfold stripX; field_simp; ring
  rw [hlen] at b2
  -- the hot piece
  have hS : ∀ t ≥ (stripX P (Mc * log P)), |v t| ≤ SvB * (1 + t) := fun t ht => hDI1 t (le_trans hmp ht)
  obtain ⟨i3, b3⟩ := actual_hot_pieceM (Mc := Mc) R H G hSvB0 hS rfl rfl hlam hμ1 hcond hcond2 hcond3 hcond4
    hfsmall hPa hP40
  have hApS : |-u (stripX P (Mc * log P)) + ν⁻¹ * v (stripX P (Mc * log P))| ≤ SgB := hςs (stripX P (Mc * log P)) ⟨hmp, le_rfl⟩
  have hKh := Kh_leM (Mc := Mc) (S := SvB) (Sg := SgB) (Ap := |-u (stripX P (Mc * log P)) + ν⁻¹ * v (stripX P (Mc * log P))|) ha0 H.hν1 H.hν2 hP0
    hSvB0 hApS (Φ := (|-u (stripX P (Mc * log P)) + ν⁻¹ * v (stripX P (Mc * log P))| + 18 * ν⁻¹ * SvB) *
      (575 * ν * P * exp (-((Mc * log P - 20) / 50))) +
      (|-u (stripX P (Mc * log P)) + ν⁻¹ * v (stripX P (Mc * log P))| + 6 * ν⁻¹ * SvB) * exp (-(P / 50)) / (2 * a)) (by
        simp only [clRhoM, clTau])
  have hKh0 : 0 ≤ 4 / (1 / 400 * P ^ 2) * ((3 * ν⁻¹ * (ν⁻¹ - 1) / 16 + ν⁻¹ * 3) * a ^ 2 * SvB +
      ν⁻¹ * (ν⁻¹ - 1) * a * ((|-u (stripX P (Mc * log P)) + ν⁻¹ * v (stripX P (Mc * log P))| + 18 * ν⁻¹ * SvB) *
        (575 * ν * P * exp (-((Mc * log P - 20) / 50))) +
        (|-u (stripX P (Mc * log P)) + ν⁻¹ * v (stripX P (Mc * log P))| + 6 * ν⁻¹ * SvB) * exp (-(P / 50)) / (2 * a))) := by
    have hL1 : 1 ≤ ν⁻¹ := by rw [le_inv_comm₀ one_pos hν0, inv_one]; linarith [H.hν2]
    have : 0 ≤ ν⁻¹ - 1 := by linarith
    positivity
  have hfac := hot_factor_monoM (abs_nonneg _) hApS hKh0 hKh hP0.le
  have hc0 : 0 ≤ (3 * ν / 2 * (20 + 2 * 3 ^ 10 + 1) + ν) * (240 * a ^ 2 * (1 + clM10) + 2) := by
    have := clM10_nonneg
    positivity
  have b3' := b3.trans (mul_le_mul_of_nonneg_left hfac hc0)
  -- the splitting
  obtain ⟨hint, hsplit⟩ := burn_split hm0 hmp i1 i2 i3
  refine ⟨hint, ?_⟩
  rw [hsplit]
  linarith

end Burning

end ThermoBlowup
