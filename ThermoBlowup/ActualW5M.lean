import ThermoBlowup.ActualW5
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
import ThermoBlowup.ActualB26M
import ThermoBlowup.ActualW4M
/-
Copyright (c) 2026. All rights reserved.

The weak (stable) central row, part 5: Theorem `directv4:thm:B`(b) for a row, the absorption of
`S_v` without the cold fuel comparison.

With `S = S_v = sup_{ξ≥ξ₋}|ψ_v|/(1 + ξ)`, the strip closing `|s| + |s'| ≤ C₁X + C₂S`, the strip slope
`|ψ_v'| ≤ 2νP X + 6νPΣ̄` on `[ξ₋, ξ₊]`, the hot slope `|ψ_v'| ≤ 3|λ|S/a + Φ` and Lemma
`directv4:lem:Xlow` (`|ψ_v(ξ₊)| ≤ L₁/a + 5N(a/m(1))^{1/2}`) give
`S ≤ U_w + c_w(C₁X + C₂S) + (1 + 1/a)θ_vS`, hence `S ≤ S̄_w = 2(U_w + c_wC₁X)`
(`weak_direct_inputsM`), with `U_w = 5N(a/m(1))^{1/2} + 400ν log P·X`,
`c_w = 1200ν log P + (1 + 1/a)(ρ + τ/(2a))`.
-/

open Real Set Filter Topology MeasureTheory Metric

namespace ThermoBlowup

variable {Mc : ℝ}

/-- `U_w = 5N(a/m(1))^{1/2} + 400ν log P·X`. -/
noncomputable def clUwM (Mc : ℝ) (a ν P Cq lam Np : ℝ) : ℝ :=
  5 * Np * √(a / gw a 1) + 4 * ν * (Mc * log P) * clXM Mc a ν P Cq lam Np
/-- `c_w = 1200ν log P + (1 + 1/a)(ρ + τ/(2a))`. -/
noncomputable def clCwM (Mc : ℝ) (a ν P : ℝ) : ℝ :=
  12 * ν * (Mc * log P) + (1 + 1 / a) * (clRhoM Mc ν P + clTau P / (2 * a))
/-- The bound `S̄_w = 2(U_w + c_wC₁X)` on `S_v` for a row with small eigenvalue. -/
noncomputable def clSvWM (Mc : ℝ) (a ν P Cq lam Np K : ℝ) : ℝ :=
  2 * (clUwM Mc a ν P Cq lam Np + clCwM Mc a ν P * (clC1M Mc a ν P K * clXM Mc a ν P Cq lam Np))

section WeakDirect

variable {a ν lam μ P Cq : ℝ} {E F f f' u u' v v' : ℝ → ℝ}

set_option maxHeartbeats 2000000 in
/-- **Theorem `directv4:thm:B`(b) for a row (the direct inputs)**: `|ψ_v| ≤ S̄_w(1 + ξ)` on
`[ξ₋, ∞)` and `|s| + |s'| ≤ C₁X + C₂S̄_w` on the strip. -/
theorem weak_direct_inputsM (R : RowODE a ν lam μ E F u u' v v')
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
    (hθw : clCwM Mc a ν P * clC2M Mc a ν P K lam + (1 + 1 / a) * clThvM Mc a ν P lam ≤ 1 / 2) :
    (∀ ξ ≥ stripX P (-(Mc * log P)), |v ξ| ≤ clSvWM Mc a ν P Cq lam Np K * (1 + ξ)) ∧
    (∀ η ∈ Icc (-(Mc * log P)) (Mc * log P), |stripS ν u v P η| + |stripS' ν u' v' P η| ≤
      clC1M Mc a ν P K * clXM Mc a ν P Cq lam Np + clC2M Mc a ν P K lam * clSvWM Mc a ν P Cq lam Np K) := by
  have hMcpos : 0 < Mc := by linarith [H.hMc]
  have hZnn : 0 ≤ Mc * log P := mul_nonneg hMcpos.le (Real.log_nonneg (by linarith [P_large H.ha H.hPa.1]))
  have hZ20M : 100 ≤ Mc * log P := H.cut_ge
  have hν0 : 0 < ν := by linarith [H.hν1]
  have ha0 : 0 < a := by linarith [H.ha]
  have ha1 : 1 ≤ a := by linarith [H.ha]
  have hPl := P_large H.ha H.hPa.1
  have hP0 : 0 < P := by linarith
  have hL0 : 0 < ν⁻¹ := inv_pos.mpr hν0
  obtain ⟨hm0, hmp⟩ := xi_minus_factsM (Mc := Mc) H
  obtain ⟨-, hma⟩ := xi_minus_le_oneM (Mc := Mc) H
  obtain ⟨hp1, hp2, -⟩ := xi_plus_factsM (Mc := Mc) H
  have hm0' : 0 < stripX P (-(Mc * log P)) := lt_of_lt_of_le (by positivity) hma
  -- `S = S_v`
  obtain ⟨C, hC⟩ := G.lin
  have hlin : ∀ x, 0 ≤ x → |v x| ≤ C * (1 + x) := fun x hx => (hC x hx).2.1
  obtain ⟨hS0, hSv, hSmin⟩ := svSup_spec hm0 hlin
  set S := svSup v (stripX P (-(Mc * log P))) with hSdef
  -- the strip closing
  have hstrip := actual_strip_closeM (Mc := Mc) R H G hu hu2 hv hv2 hS0 hSv hK0 hK hlam hμ1 hcond hcond2
    hcond3 hcond4 hfsmall hc hCV has hP5 hPa hα₁ hθ hα23
  have hSgbe : (72 * clKapM Mc P K + 4) * ((4 + clβ₂ a ν P) * ((|lam| * (1 + Np ^ 2) +
      Cq * P ^ 2 * exp (-(Mc * log P)) * P * (1 + ν⁻¹) * (1 + Np ^ 2)) / (ν * P * gw a 1)) +
      (clγ₁M Mc a ν P + clγ₂M Mc a ν P lam) * S) =
      clC1M Mc a ν P K * clXM Mc a ν P Cq lam Np + clC2M Mc a ν P K lam * S := by
    unfold clC1M clC2M clXM; ring
  set Sgb := clC1M Mc a ν P K * clXM Mc a ν P Cq lam Np + clC2M Mc a ν P K lam * S with hSgbdef
  have hstrip' : ∀ η ∈ Icc (-(Mc * log P)) (Mc * log P),
      |stripS ν u v P η| + |stripS' ν u' v' P η| ≤ Sgb := fun η hη => by
    rw [← hSgbe]; exact hstrip η hη
  have hSgb1 : ∀ η ∈ Icc (-(Mc * log P)) (Mc * log P), |stripS ν u v P η| ≤ Sgb :=
    fun η hη => le_trans (by linarith [abs_nonneg (stripS' ν u' v' P η)]) (hstrip' η hη)
  have hSgx := strip_sigma_xiM (Mc := Mc) H hSgb1
  have hZ : (Mc * log P) ∈ Icc (-(Mc * log P)) (Mc * log P) := by
    have := one_le_log_of_large hPl
    exact ⟨by linarith, le_rfl⟩
  have hSgb0 : 0 ≤ Sgb := le_trans (abs_nonneg _) (hSgb1 _ hZ)
  -- the hot side: the slope from the hot package
  set Ap := |-u (stripX P (Mc * log P)) + ν⁻¹ * v (stripX P (Mc * log P))| with hApdef
  set Φ := (Ap + 18 * ν⁻¹ * S) * (575 * ν * P * exp (-((Mc * log P - 20) / 50))) +
    (Ap + 6 * ν⁻¹ * S) * exp (-(P / 50)) / (2 * a) with hΦdef
  have hSp : ∀ t ≥ stripX P (Mc * log P), |v t| ≤ S * (1 + t) := fun t ht => hSv t (hmp.trans ht)
  obtain ⟨hslopeH, -, -⟩ := actual_hot_packageM (Mc := Mc) (Ap := Ap) (Φ := Φ) R H G hS0 hSp hApdef
    hΦdef hlam hμ1 hcond hcond2 hcond3 hcond4 hfsmall
  have hAp : Ap ≤ Sgb := hSgx _ ⟨hmp, le_rfl⟩
  have hAp0 : 0 ≤ Ap := abs_nonneg _
  have hΦ0 : 0 ≤ Φ := by rw [hΦdef]; positivity
  have hρ0 := clRho_nonnegM (Mc := Mc) (hMcnn := H.Mc_nonneg) hν0.le hP0.le
  have hτ0 : 0 ≤ clTau P := by unfold clTau; positivity
  have hΦb : Φ ≤ (clRhoM Mc ν P + clTau P / (2 * a)) * Sgb +
      (18 * ν⁻¹ * clRhoM Mc ν P + 6 * ν⁻¹ * clTau P / (2 * a)) * S := by
    have i1 : Ap * clRhoM Mc ν P ≤ Sgb * clRhoM Mc ν P := mul_le_mul_of_nonneg_right hAp hρ0
    have i2 : Ap * clTau P / (2 * a) ≤ Sgb * clTau P / (2 * a) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hAp hτ0) (by positivity)
    have e : Φ = Ap * clRhoM Mc ν P + Ap * clTau P / (2 * a) +
        (18 * ν⁻¹ * clRhoM Mc ν P + 6 * ν⁻¹ * clTau P / (2 * a)) * S := by
      rw [hΦdef]; unfold clRhoM clTau; ring
    have e' : (clRhoM Mc ν P + clTau P / (2 * a)) * Sgb = Sgb * clRhoM Mc ν P + Sgb * clTau P / (2 * a) := by
      ring
    linarith
  have hthv : 0 ≤ clThvM Mc a ν P lam := by unfold clThvM; positivity
  have hthvS : clThvM Mc a ν P lam * S = 3 * |lam| * S / a +
      (18 * ν⁻¹ * clRhoM Mc ν P + 6 * ν⁻¹ * clTau P / (2 * a)) * S := by
    unfold clThvM; ring
  set Lsl := 3 * |lam| * S / a + Φ with hLsl
  have hLsl0 : 0 ≤ Lsl := by positivity
  have hLslb : Lsl ≤ clThvM Mc a ν P lam * S + (clRhoM Mc ν P + clTau P / (2 * a)) * Sgb := by
    rw [hthvS]; linarith
  -- Lemma `directv4:lem:Xlow`
  have hX := weak_XlowM (Mc := Mc) H R.dv hv hNp hv2 hLsl0 hslopeH has
  -- the strip slope and the variation of `ψ_v` across the strip
  have hsl := actual_strip_slopeM (Mc := Mc) R H hu hu2 hv hv2 hSgb1 (by linarith [hc]) has
  have hEc0 : 0 ≤ Cq * P ^ 2 * exp (-(Mc * log P)) := by
    have := H.hH4 0 ⟨le_rfl, hm0⟩
    have := (H.hE 0 le_rfl).1
    linarith
  have hX0 : 0 ≤ clXM Mc a ν P Cq lam Np := by
    unfold clXM
    have := gw_pos a 1
    have h1 : 0 ≤ Cq * P ^ 2 * exp (-(Mc * log P)) * P * (1 + ν⁻¹) * (1 + Np ^ 2) :=
      mul_nonneg (mul_nonneg (mul_nonneg hEc0 hP0.le) (by positivity)) (by positivity)
    have h2 : 0 ≤ |lam| * (1 + Np ^ 2) := by positivity
    exact div_nonneg (add_nonneg h2 h1) (by positivity)
  have hslI : ∀ ξ ∈ Icc (stripX P (-(Mc * log P))) (stripX P (Mc * log P)),
      |v' ξ| ≤ 2 * ν * P * clXM Mc a ν P Cq lam Np + 6 * ν * P * Sgb := by
    intro ξ hξ
    have h := hsl ξ hξ
    have e : 2 * (|lam| * (1 + Np ^ 2) +
        Cq * P ^ 2 * exp (-(Mc * log P)) * P * (1 + ν⁻¹) * (1 + Np ^ 2)) / gw a 1 =
        2 * ν * P * clXM Mc a ν P Cq lam Np := by
      unfold clXM; field_simp
    linarith
  have hlen : stripX P (Mc * log P) - stripX P (-(Mc * log P)) = 2 * (Mc * log P) / P := by
    unfold stripX; field_simp; ring
  have hslope0 : 0 ≤ 2 * ν * P * clXM Mc a ν P Cq lam Np + 6 * ν * P * Sgb := by positivity
  have hstripv : ∀ ξ ∈ Icc (stripX P (-(Mc * log P))) (stripX P (Mc * log P)),
      |v ξ| ≤ |v (stripX P (Mc * log P))| + 4 * ν * (Mc * log P) * clXM Mc a ν P Cq lam Np +
        12 * ν * (Mc * log P) * Sgb := by
    intro ξ hξ
    have hmv := abs_sub_le_of_abs_deriv_le (f := v) (f' := v')
      (g := fun t => (2 * ν * P * clXM Mc a ν P Cq lam Np + 6 * ν * P * Sgb) * t)
      (g' := fun _ => 2 * ν * P * clXM Mc a ν P Cq lam Np + 6 * ν * P * Sgb) hξ.2
      (fun t ht => R.dv t (lt_of_lt_of_le hm0' (le_trans hξ.1 ht.1)))
      (fun t _ => by
        simpa using (hasDerivAt_id t).const_mul
          (2 * ν * P * clXM Mc a ν P Cq lam Np + 6 * ν * P * Sgb))
      (fun t ht => hslI t ⟨le_trans hξ.1 ht.1, ht.2⟩)
    have k1 : |v (stripX P (Mc * log P)) - v ξ| ≤
        (2 * ν * P * clXM Mc a ν P Cq lam Np + 6 * ν * P * Sgb) *
          (stripX P (Mc * log P) - ξ) := by
      have e : (2 * ν * P * clXM Mc a ν P Cq lam Np + 6 * ν * P * Sgb) * stripX P (Mc * log P) -
          (2 * ν * P * clXM Mc a ν P Cq lam Np + 6 * ν * P * Sgb) * ξ =
          (2 * ν * P * clXM Mc a ν P Cq lam Np + 6 * ν * P * Sgb) *
            (stripX P (Mc * log P) - ξ) := by ring
      linarith
    have k2 : (2 * ν * P * clXM Mc a ν P Cq lam Np + 6 * ν * P * Sgb) *
        (stripX P (Mc * log P) - ξ) ≤
        (2 * ν * P * clXM Mc a ν P Cq lam Np + 6 * ν * P * Sgb) * (2 * (Mc * log P) / P) := by
      apply mul_le_mul_of_nonneg_left _ hslope0
      linarith [hξ.1]
    have e2 : (2 * ν * P * clXM Mc a ν P Cq lam Np + 6 * ν * P * Sgb) * (2 * (Mc * log P) / P) =
        4 * ν * (Mc * log P) * clXM Mc a ν P Cq lam Np + 12 * ν * (Mc * log P) * Sgb := by
      field_simp; ring
    have k3 := abs_sub_abs_le_abs_sub (v ξ) (v (stripX P (Mc * log P)))
    rw [abs_sub_comm] at k3
    linarith
  -- the bound on `S`
  have hlog0 : 0 ≤ log P := Real.log_nonneg (by linarith)
  have hcw0 : 0 ≤ clCwM Mc a ν P := by unfold clCwM; positivity
  have hU0 : 0 ≤ 5 * Np * √(a / gw a 1) := by have := gw_pos a 1; positivity
  have hbound : ∀ ξ ≥ stripX P (-(Mc * log P)), |v ξ| / (1 + ξ) ≤ clUwM Mc a ν P Cq lam Np +
      clCwM Mc a ν P * Sgb + (1 + 1 / a) * clThvM Mc a ν P lam * S := by
    intro ξ hξ
    have hξ0 : 0 ≤ ξ := hm0.trans hξ
    have h1ξ : 0 < 1 + ξ := by linarith
    have hia : 0 ≤ 1 / a := by positivity
    have hθS0 : 0 ≤ clThvM Mc a ν P lam * S := mul_nonneg hthv hS0
    have hrS0 : 0 ≤ (clRhoM Mc ν P + clTau P / (2 * a)) * Sgb := by positivity
    have hXa : Lsl / a ≤ (1 / a) * (clThvM Mc a ν P lam * S + (clRhoM Mc ν P + clTau P / (2 * a)) * Sgb) := by
      rw [div_eq_mul_one_div, mul_comm]
      exact mul_le_mul_of_nonneg_left hLslb hia
    have hcwS : clCwM Mc a ν P * Sgb = 12 * ν * (Mc * log P) * Sgb +
        (1 + 1 / a) * ((clRhoM Mc ν P + clTau P / (2 * a)) * Sgb) := by
      unfold clCwM; ring
    have hU : clUwM Mc a ν P Cq lam Np = 5 * Np * √(a / gw a 1) +
        4 * ν * (Mc * log P) * clXM Mc a ν P Cq lam Np := rfl
    have h4 : 0 ≤ 4 * ν * (Mc * log P) * clXM Mc a ν P Cq lam Np := by positivity
    have h5 : 0 ≤ 12 * ν * (Mc * log P) * Sgb := by positivity
    rcases le_or_gt ξ (stripX P (Mc * log P)) with h | h
    · -- on the strip
      have h1 := hstripv ξ ⟨hξ, h⟩
      have h2 : |v ξ| / (1 + ξ) ≤ |v ξ| := div_le_self (abs_nonneg _) (by linarith)
      have h3 : (1 / a) * (clThvM Mc a ν P lam * S + (clRhoM Mc ν P + clTau P / (2 * a)) * Sgb) ≤
          (1 + 1 / a) * clThvM Mc a ν P lam * S +
            (1 + 1 / a) * ((clRhoM Mc ν P + clTau P / (2 * a)) * Sgb) := by
        have k1 : (1 / a) * (clThvM Mc a ν P lam * S) ≤ (1 + 1 / a) * (clThvM Mc a ν P lam * S) :=
          mul_le_mul_of_nonneg_right (by linarith) hθS0
        have k2 : (1 / a) * ((clRhoM Mc ν P + clTau P / (2 * a)) * Sgb) ≤
            (1 + 1 / a) * ((clRhoM Mc ν P + clTau P / (2 * a)) * Sgb) :=
          mul_le_mul_of_nonneg_right (by linarith) hrS0
        nlinarith
      linarith
    · -- on the hot side: the mean value inequality
      have hmv := abs_sub_le_of_abs_deriv_le (f := v) (f' := v')
        (g := fun t => Lsl * t) (g' := fun _ => Lsl)
        h.le (fun t ht => R.dv t (by linarith [ht.1])) (fun t _ => by
          simpa using (hasDerivAt_id t).const_mul Lsl)
        (fun t ht => hslopeH t ht.1)
      have k1 : |v ξ| ≤ |v (stripX P (Mc * log P))| + Lsl * (ξ - stripX P (Mc * log P)) := by
        have := abs_sub_abs_le_abs_sub (v ξ) (v (stripX P (Mc * log P)))
        have e : Lsl * ξ - Lsl * stripX P (Mc * log P) =
            Lsl * (ξ - stripX P (Mc * log P)) := by ring
        linarith
      have k2 : Lsl * (ξ - stripX P (Mc * log P)) ≤ Lsl * (1 + ξ) :=
        mul_le_mul_of_nonneg_left (by linarith) hLsl0
      have k3 : |v (stripX P (Mc * log P))| ≤ |v (stripX P (Mc * log P))| * (1 + ξ) :=
        le_mul_of_one_le_right (abs_nonneg _) (by linarith)
      have k4 : |v ξ| / (1 + ξ) ≤ |v (stripX P (Mc * log P))| + Lsl := by
        rw [div_le_iff₀ h1ξ]
        nlinarith
      have k5 : Lsl ≤ clThvM Mc a ν P lam * S + (clRhoM Mc ν P + clTau P / (2 * a)) * Sgb := hLslb
      have h3 : (1 / a) * (clThvM Mc a ν P lam * S + (clRhoM Mc ν P + clTau P / (2 * a)) * Sgb) +
          (clThvM Mc a ν P lam * S + (clRhoM Mc ν P + clTau P / (2 * a)) * Sgb) =
          (1 + 1 / a) * clThvM Mc a ν P lam * S +
            (1 + 1 / a) * ((clRhoM Mc ν P + clTau P / (2 * a)) * Sgb) := by ring
      linarith
  have hSle := hSmin _ hbound
  have hSfinal : S ≤ clSvWM Mc a ν P Cq lam Np K := by
    rw [hSgbdef] at hSle
    have hSle' : S ≤ clUwM Mc a ν P Cq lam Np + clCwM Mc a ν P * (clC1M Mc a ν P K * clXM Mc a ν P Cq lam Np +
        clC2M Mc a ν P K lam * S) + (1 + 1 / a) * clThvM Mc a ν P lam * S := hSle
    have h := sv_absorb (S := S) (U := clUwM Mc a ν P Cq lam Np) (c := clCwM Mc a ν P)
      (C₁ := clC1M Mc a ν P K) (C₂ := clC2M Mc a ν P K lam) (X := clXM Mc a ν P Cq lam Np)
      (θ := (1 + 1 / a) * clThvM Mc a ν P lam) hcw0 hS0 hSle' hθw
    unfold clSvWM
    exact h
  have hC20 : 0 ≤ clC2M Mc a ν P K lam := by
    unfold clC2M
    have := clKap_nonnegM (Mc := Mc) (hMcnn := H.Mc_nonneg) (P := P) hK0
    have := clγ₁_nonnegM (Mc := Mc) (hMcnn := H.Mc_nonneg) ha0 H.hν1 H.hν2 (by linarith : (1 : ℝ) ≤ P)
    have := clγ₂_nonnegM (Mc := Mc) (hMcnn := H.Mc_nonneg) (lam := lam) ha0 H.hν1 H.hν2 (by linarith : (1 : ℝ) ≤ P)
    positivity
  refine ⟨fun ξ hξ => (hSv ξ hξ).trans (mul_le_mul_of_nonneg_right hSfinal (by
    linarith [hm0.trans hξ])), fun η hη => (hstrip' η hη).trans ?_⟩
  rw [hSgbdef]
  have := mul_le_mul_of_nonneg_left hSfinal hC20
  linarith

end WeakDirect

end ThermoBlowup
