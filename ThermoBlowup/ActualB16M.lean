import ThermoBlowup.ActualB16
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
/-
Copyright (c) 2026. All rights reserved.

Theorem `directv4:thm:B`(c) for the actual amplitude row, part 16: the direct inputs
`(ampadjv4:directinputs)`.

With `S = S_v = sup_{ξ≥ξ₋}|ψ_v|/(1 + ξ)` (`svSup`), the strip closing gives
`Σ ≤ C₁X + C₂S`; across the strip and on the hot side
`S ≤ U + c_Σ(C₁X + C₂S) + θ_vS`; if `c_ΣC₂ + θ_v ≤ ½` this gives `S ≤ 2(U + c_ΣC₁X)`
(`actual_direct_inputsM`). Together with the cold lemma this is `(ampadjv4:directinputs)`:
`S_v ≤ S̄`, `sup_I(|ς| + |ς_η|) ≤ C₁X + C₂S̄` and `sup_{[0,ξ₋]}|Ψ| ≤ Ψ̄`, with explicit
`S̄`, `Ψ̄` (`clSvBM Mc`, `clPsiMM Mc`).
-/

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

variable {Mc : ℝ}

/-- `C₁ = (72κ + 4)(4 + β₂)`. -/
noncomputable def clC1M (Mc : ℝ) (a ν P K : ℝ) : ℝ := (72 * clKapM Mc P K + 4) * (4 + clβ₂ a ν P)
/-- `C₂ = (72κ + 4)(γ₁ + γ₂)`. -/
noncomputable def clC2M (Mc : ℝ) (a ν P K lam : ℝ) : ℝ :=
  (72 * clKapM Mc P K + 4) * (clγ₁M Mc a ν P + clγ₂M Mc a ν P lam)
/-- `X = (|λ|(1 + N²) + F_c(1 + L)(1 + N²))/(νPm(1))`. -/
noncomputable def clXM (Mc : ℝ) (a ν P Cq lam Np : ℝ) : ℝ :=
  (|lam| * (1 + Np ^ 2) + Cq * P ^ 2 * exp (-(Mc * log P)) * P * (1 + ν⁻¹) * (1 + Np ^ 2)) /
    (ν * P * gw a 1)
/-- The cold bound `Ψ̄ = (1 + 3·10⁹a⁶eC₀)(2N/√(e^{-1}/a) + 5G)`. -/
noncomputable def clPsiMM (Mc : ℝ) (a ν P Cq C₀ Np : ℝ) : ℝ :=
  (1 + 3 * 10 ^ 9 * a ^ 6 * exp 1 * C₀) * (2 * Np / √(exp (-1) * (1 / a)) +
    5 * (ν⁻¹ * expSq (a * ν⁻¹ / 2) 1 * (Cq * P ^ 2 * exp (-(Mc * log P))) *
      (1 + ν⁻¹) * (1 + Np ^ 2)))
/-- The coefficient `c_Σ = 12s̃²P² + 1 + ρ + τ/(2a)`. -/
noncomputable def clCsgM (Mc : ℝ) (a ν P : ℝ) : ℝ := 12 * clStM Mc P ^ 2 * P ^ 2 + 1 + clRhoM Mc ν P + clTau P / (2 * a)
/-- The coefficient `θ_v = 3|λ|/a + 18Lρ + 6Lτ/(2a)`. -/
noncomputable def clThvM (Mc : ℝ) (a ν P lam : ℝ) : ℝ :=
  3 * |lam| / a + 18 * ν⁻¹ * clRhoM Mc ν P + 6 * ν⁻¹ * clTau P / (2 * a)
/-- `U = 2e^{-a(L-1)/2}Ψ̄ + 8Ls̃(|λ - μ| + E_c(1 + L))(1 + N²)/m(1)`. -/
noncomputable def clUM (Mc : ℝ) (a ν P Cq lam μ C₀ Np : ℝ) : ℝ :=
  2 * exp (-(a * (ν⁻¹ - 1) / 2)) * clPsiMM Mc a ν P Cq C₀ Np +
    8 * ν⁻¹ * clStM Mc P * ((|lam - μ| + Cq * P ^ 2 * exp (-(Mc * log P)) * (1 + ν⁻¹)) *
      (1 + Np ^ 2) / gw a 1)
/-- The bound `S̄ = 2(U + c_ΣC₁X)` on `S_v`. -/
noncomputable def clSvBM (Mc : ℝ) (a ν P Cq lam μ C₀ Np K : ℝ) : ℝ :=
  2 * (clUM Mc a ν P Cq lam μ C₀ Np + clCsgM Mc a ν P * (clC1M Mc a ν P K * clXM Mc a ν P Cq lam Np))

section Direct

variable {a ν lam μ P Cq : ℝ} {E F f f' u u' v v' : ℝ → ℝ}

set_option maxHeartbeats 4000000 in
/-- **The direct inputs `(ampadjv4:directinputs)` for the actual row.** -/
theorem actual_direct_inputsM (R : RowODE a ν lam μ E F u u' v v')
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
    (hθv : clCsgM Mc a ν P * clC2M Mc a ν P K lam + clThvM Mc a ν P lam ≤ 1 / 2) :
    (∀ ξ ≥ stripX P (-(Mc * log P)), |v ξ| ≤ clSvBM Mc a ν P Cq lam μ C₀ Np K * (1 + ξ)) ∧
    (∀ η ∈ Icc (-(Mc * log P)) (Mc * log P), |stripS ν u v P η| + |stripS' ν u' v' P η| ≤
      clC1M Mc a ν P K * clXM Mc a ν P Cq lam Np + clC2M Mc a ν P K lam * clSvBM Mc a ν P Cq lam μ C₀ Np K) ∧
    (∀ ξ ∈ Icc 0 (stripX P (-(Mc * log P))), |psiT a ν u ξ| ≤ clPsiMM Mc a ν P Cq C₀ Np) := by
  have hMcpos : 0 < Mc := by linarith [H.hMc]
  have hZnn : 0 ≤ Mc * log P := mul_nonneg hMcpos.le (Real.log_nonneg (by linarith [P_large H.ha H.hPa.1]))
  have hZ20M : 100 ≤ Mc * log P := H.cut_ge
  have hν0 : 0 < ν := by linarith [H.hν1]
  have ha0 : 0 < a := by linarith [H.ha]
  have hPl := P_large H.ha H.hPa.1
  have hP0 : 0 < P := by linarith
  have hL0 : 0 < ν⁻¹ := inv_pos.mpr hν0
  have hνL : ν * ν⁻¹ = 1 := mul_inv_cancel₀ hν0.ne'
  obtain ⟨hm0, hmp⟩ := xi_minus_factsM (Mc := Mc) H
  obtain ⟨hp1, hp2, -⟩ := xi_plus_factsM (Mc := Mc) H
  set ξm := stripX P (-(Mc * log P)) with hξm
  set ξp := stripX P (Mc * log P) with hξp
  -- `S = S_v`
  obtain ⟨C, hC⟩ := G.lin
  have hlin : ∀ x, 0 ≤ x → |v x| ≤ C * (1 + x) := fun x hx => (hC x hx).2.1
  obtain ⟨hS0, hSv, hSmin⟩ := svSup_spec hm0 hlin
  set S := svSup v ξm with hSdef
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
  -- the cold lemma
  have hcold := actual_cold_lemmaM (Mc := Mc) R H hNp hu hu2 hv hv2 hC₀ hℓ hC₀μ
  have hΨm : |psiT a ν u ξm| ≤ clPsiMM Mc a ν P Cq C₀ Np := hcold ξm ⟨hm0, le_rfl⟩
  -- across the strip
  have hacross := actual_across_stripM (Mc := Mc) R H hu hu2 hv hv2 hSgx has
  have hm1 := gw_pos a 1
  have hst0 : 0 ≤ clStM Mc P := clSt_nonnegM (Mc := Mc) (hMcnn := H.Mc_nonneg) (by linarith)
  have hstripv : ∀ ξ ∈ Icc ξm ξp, |v ξ| ≤ clUM Mc a ν P Cq lam μ C₀ Np + (clCsgM Mc a ν P -
      clRhoM Mc ν P - clTau P / (2 * a)) * Sgb := by
    intro ξ hξ
    have h1 := hacross ξ hξ
    have h2 := hSgx ξ hξ
    have hv' : |v ξ| ≤ |u ξ| + |-u ξ + ν⁻¹ * v ξ| := by
      have e : v ξ = ν * (u ξ + (-u ξ + ν⁻¹ * v ξ)) := by
        field_simp; ring
      have h5 : |v ξ| = ν * |u ξ + (-u ξ + ν⁻¹ * v ξ)| := by
        conv_lhs => rw [e]
        rw [abs_mul, abs_of_pos hν0]
      have := abs_add_le (u ξ) (-u ξ + ν⁻¹ * v ξ)
      have hν1 : ν ≤ 1 := le_of_lt H.hν2
      have h3 : 0 ≤ |u ξ + (-u ξ + ν⁻¹ * v ξ)| := abs_nonneg _
      have h4 := mul_le_of_le_one_left h3 hν1
      linarith
    have e1 : 8 * ν⁻¹ * clStM Mc P * (((|lam - μ| + Cq * P ^ 2 * exp (-(Mc * log P)) * (1 + ν⁻¹)) *
        (1 + Np ^ 2) + 3 / 2 * clStM Mc P * ν * P ^ 2 * gw a 1 * Sgb) / gw a 1) =
        8 * ν⁻¹ * clStM Mc P * ((|lam - μ| + Cq * P ^ 2 * exp (-(Mc * log P)) * (1 + ν⁻¹)) *
          (1 + Np ^ 2) / gw a 1) + 12 * (ν * ν⁻¹) * clStM Mc P ^ 2 * P ^ 2 * Sgb := by
      field_simp; ring
    rw [e1, hνL] at h1
    have h4 : 2 * exp (-(a * (ν⁻¹ - 1) / 2)) * |psiT a ν u ξm| ≤
        2 * exp (-(a * (ν⁻¹ - 1) / 2)) * clPsiMM Mc a ν P Cq C₀ Np :=
      mul_le_mul_of_nonneg_left hΨm (by positivity)
    have e2 : clCsgM Mc a ν P - clRhoM Mc ν P - clTau P / (2 * a) = 12 * clStM Mc P ^ 2 * P ^ 2 + 1 := by
      unfold clCsgM; ring
    rw [e2]
    unfold clUM
    nlinarith
  -- the hot side: the slope from the hot package
  set Ap := |-u ξp + ν⁻¹ * v ξp| with hApdef
  set Φ := (Ap + 18 * ν⁻¹ * S) * (575 * ν * P * exp (-((Mc * log P - 20) / 50))) +
    (Ap + 6 * ν⁻¹ * S) * exp (-(P / 50)) / (2 * a) with hΦdef
  have hSp : ∀ t ≥ ξp, |v t| ≤ S * (1 + t) := fun t ht => hSv t (hmp.trans ht)
  obtain ⟨hslopeH, -, -⟩ := actual_hot_packageM (Mc := Mc) (Ap := Ap) (Φ := Φ) R H G hS0 hSp hApdef
    hΦdef hlam hμ1 hcond hcond2 hcond3 hcond4 hfsmall
  have hAp : Ap ≤ Sgb := hSgx ξp ⟨hmp, le_rfl⟩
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
  -- the bound on `S`
  have hbound : ∀ ξ ≥ ξm, |v ξ| / (1 + ξ) ≤ clUM Mc a ν P Cq lam μ C₀ Np +
      clCsgM Mc a ν P * Sgb + clThvM Mc a ν P lam * S := by
    intro ξ hξ
    have hξ0 : 0 ≤ ξ := hm0.trans hξ
    have h1ξ : 0 < 1 + ξ := by linarith
    have hthv : 0 ≤ clThvM Mc a ν P lam := by unfold clThvM; positivity
    have hcsg : clCsgM Mc a ν P * Sgb = (clCsgM Mc a ν P - clRhoM Mc ν P - clTau P / (2 * a)) * Sgb +
        (clRhoM Mc ν P + clTau P / (2 * a)) * Sgb := by ring
    have hthvS : clThvM Mc a ν P lam * S = 3 * |lam| * S / a +
        (18 * ν⁻¹ * clRhoM Mc ν P + 6 * ν⁻¹ * clTau P / (2 * a)) * S := by
      unfold clThvM; ring
    have hcpos : 0 ≤ (clRhoM Mc ν P + clTau P / (2 * a)) * Sgb := by positivity
    rcases le_or_gt ξ ξp with h | h
    · -- on the strip
      have h1 := hstripv ξ ⟨hξ, h⟩
      have h2 : |v ξ| / (1 + ξ) ≤ |v ξ| := div_le_self (abs_nonneg _) (by linarith)
      have h3 : 0 ≤ 3 * |lam| * S / a +
          (18 * ν⁻¹ * clRhoM Mc ν P + 6 * ν⁻¹ * clTau P / (2 * a)) * S := by positivity
      linarith
    · -- on the hot side: the mean value inequality
      have hC' : 0 ≤ 3 * |lam| * S / a + Φ := by positivity
      have hmv := abs_sub_le_of_abs_deriv_le (f := v) (f' := v')
        (g := fun t => (3 * |lam| * S / a + Φ) * t) (g' := fun _ => 3 * |lam| * S / a + Φ)
        h.le (fun t ht => R.dv t (by linarith [ht.1])) (fun t _ => by
          simpa using (hasDerivAt_id t).const_mul (3 * |lam| * S / a + Φ))
        (fun t ht => hslopeH t ht.1)
      have hvp := hstripv ξp ⟨hmp, le_rfl⟩
      have k1 : |v ξ| ≤ |v ξp| + (3 * |lam| * S / a + Φ) * (ξ - ξp) := by
        have := abs_sub_abs_le_abs_sub (v ξ) (v ξp)
        have e : (3 * |lam| * S / a + Φ) * ξ - (3 * |lam| * S / a + Φ) * ξp =
            (3 * |lam| * S / a + Φ) * (ξ - ξp) := by ring
        linarith
      have k2 : (3 * |lam| * S / a + Φ) * (ξ - ξp) ≤ (3 * |lam| * S / a + Φ) * (1 + ξ) :=
        mul_le_mul_of_nonneg_left (by linarith) hC'
      have k3 : |v ξp| ≤ |v ξp| * (1 + ξ) := le_mul_of_one_le_right (abs_nonneg _) (by linarith)
      have k4 : |v ξ| / (1 + ξ) ≤ |v ξp| + (3 * |lam| * S / a + Φ) := by
        rw [div_le_iff₀ h1ξ]
        nlinarith
      linarith
  have hSle := hSmin _ hbound
  have hcsg0 : 0 ≤ clCsgM Mc a ν P := by
    unfold clCsgM; positivity
  have hSfinal : S ≤ clSvBM Mc a ν P Cq lam μ C₀ Np K := by
    rw [hSgbdef] at hSle
    unfold clSvBM
    exact sv_absorb hcsg0 hS0 hSle hθv
  have hC20 : 0 ≤ clC2M Mc a ν P K lam := by
    unfold clC2M
    have := clKap_nonnegM (Mc := Mc) (hMcnn := H.Mc_nonneg) (P := P) hK0
    have := clγ₁_nonnegM (Mc := Mc) (hMcnn := H.Mc_nonneg) ha0 H.hν1 H.hν2 (by linarith : (1 : ℝ) ≤ P)
    have := clγ₂_nonnegM (Mc := Mc) (hMcnn := H.Mc_nonneg) (lam := lam) ha0 H.hν1 H.hν2 (by linarith : (1 : ℝ) ≤ P)
    positivity
  refine ⟨fun ξ hξ => (hSv ξ hξ).trans (mul_le_mul_of_nonneg_right hSfinal (by
    linarith [hm0.trans hξ])), fun η hη => (hstrip' η hη).trans ?_, hcold⟩
  rw [hSgbdef]
  have := mul_le_mul_of_nonneg_left hSfinal hC20
  linarith

end Direct

end ThermoBlowup
