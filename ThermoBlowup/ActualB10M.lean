import ThermoBlowup.ActualB10
import ThermoBlowup.DirectHypM
import ThermoBlowup.ActualB4M
import ThermoBlowup.ActualB5M
import ThermoBlowup.ActualB6M
import ThermoBlowup.ActualB7M
import ThermoBlowup.ActualB8M
import ThermoBlowup.ActualB9M
/-
Copyright (c) 2026. All rights reserved.

Theorem `directv4:thm:B` for the actual amplitude row, part 10: the inputs of the closing of
Lemma `directv4:lem:strip`.

* `actual_hot_packageM`: on `[ξ₊, ∞)`, the slope `|ψ_v'| ≤ 3|λ|S/a + Φ` and
  `(directv4:eq:hot1)` `|ς| ≤ A₊ + K_h(1 + ξ)⁵` with the explicit `Φ` and `K_h`, and the fuel
  bound `|ψ_u| ≤ |ψ_u(ξ₊)| + 2LS(1 + ξ)` (Lemmas `directv4:lem:fuelhot`, `lem:psiv-hot`,
  `lem:hot`).
* `actual_strip_slopeM`: Step 1 on the strip, `|ψ_v'| ≤ 2X₀/m(1) + 6νPΣ₀`.
* `actual_forcing_boundM`: `|F̃| ≤ (4aV + 162a²S)/P²` on `[-Z, η(2)]`.
-/

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

variable {Mc : ℝ}

section CloseInputs

variable {a ν lam μ P Cq : ℝ} {E F f f' u u' v v' : ℝ → ℝ}

/-- `ξ₊ = x(Z)` lies in `[1, 2]`, and `η(ξ₊) = Z`. -/
lemma xi_plus_factsM (H : DirectHypM Mc a ν μ P innerC0 Cq E F f f') :
    1 ≤ stripX P (Mc * log P) ∧ stripX P (Mc * log P) ≤ 2 ∧
      innerC0 + P * (stripX P (Mc * log P) - 1) = Mc * log P := by
  have hMcpos : 0 < Mc := by linarith [H.hMc]
  have hZnn : 0 ≤ Mc * log P := mul_nonneg hMcpos.le (Real.log_nonneg (by linarith [P_large H.ha H.hPa.1]))
  have hZ20M : 100 ≤ Mc * log P := H.cut_ge
  have hPl := P_large H.ha H.hPa.1
  have hP0 : 0 < P := by linarith
  have hZP := H.hcut
  have hlogP : 0 ≤ log P := Real.log_nonneg (by linarith)
  have hc := innerC0_bounds
  have hl1 := one_le_log_of_large hPl
  have hη := stripX_eta P (Mc * log P) hP0.ne'
  refine ⟨?_, ?_, hη⟩
  · have : 0 ≤ P * (stripX P (Mc * log P) - 1) := by linarith
    have := (mul_nonneg_iff_of_pos_left hP0).mp this
    linarith
  · have : P * (stripX P (Mc * log P) - 1) ≤ P * 1 := by linarith
    have := le_of_mul_le_mul_left this hP0
    linarith

/-- `ξ₋ = x(-Z)` lies in `[0, 1]`. -/
lemma xi_minus_factsM (H : DirectHypM Mc a ν μ P innerC0 Cq E F f f') :
    0 ≤ stripX P (-(Mc * log P)) ∧ stripX P (-(Mc * log P)) ≤ stripX P (Mc * log P) := by
  have hMcpos : 0 < Mc := by linarith [H.hMc]
  have hZnn : 0 ≤ Mc * log P := mul_nonneg hMcpos.le (Real.log_nonneg (by linarith [P_large H.ha H.hPa.1]))
  have hZ20M : 100 ≤ Mc * log P := H.cut_ge
  have hPl := P_large H.ha H.hPa.1
  have hP0 : 0 < P := by linarith
  have hlogP : 0 ≤ log P := Real.log_nonneg (by linarith)
  refine ⟨xi_nonneg_of_cutM (by linarith [hPl]) H.hcut (by rw [abs_neg, abs_of_nonneg (by positivity)]; linarith), ?_⟩
  unfold stripX
  have : (-(Mc * log P) - innerC0) / P ≤ (Mc * log P - innerC0) / P :=
    div_le_div_of_nonneg_right (by linarith) hP0.le
  linarith

/-- **The hot package** (Lemmas `directv4:lem:fuelhot`, `lem:psiv-hot`, `lem:hot` for the
actual row): with `A₊ = |ς(ξ₊)|`, `Φ = (A₊ + 18LS)ρ + (A₊ + 6LS)e^{-P/50}/(2a)`,
`ρ = 575νPe^{-(Z-20)/50}`, on `[ξ₊, ∞)`: `|ψ_v'| ≤ 3|λ|S/a + Φ`,
`|ς| ≤ A₊ + K_h(1 + ξ)⁵` and `|ψ_u| ≤ |ψ_u(ξ₊)| + 2LS(1 + ξ)`. -/
theorem actual_hot_packageM (R : RowODE a ν lam μ E F u u' v v')
    (H : DirectHypM Mc a ν μ P innerC0 Cq E F f f') (G : RowGrowth a ν u u' v v') {S Ap Φ : ℝ}
    (hS0 : 0 ≤ S) (hS : ∀ t ≥ stripX P (Mc * log P), |v t| ≤ S * (1 + t))
    (hAp : Ap = |-u (stripX P (Mc * log P)) + ν⁻¹ * v (stripX P (Mc * log P))|)
    (hΦ : Φ = (Ap + 18 * ν⁻¹ * S) * (575 * ν * P * exp (-((Mc * log P - 20) / 50))) +
      (Ap + 6 * ν⁻¹ * S) * exp (-(P / 50)) / (2 * a))
    (hlam : |lam| ≤ a / 16) (hμ1 : μ ≤ 1)
    (hcond : ν⁻¹ / 16 + ν⁻¹ * μ / a ≤ (ν⁻¹ - 1) * (a / 2 - 1))
    (hcond2 : |ν⁻¹ - 2| ≤ a * (ν⁻¹ - 1))
    (hcond3 : ν⁻¹ ≤ a ^ 2 * (ν⁻¹ - 1))
    (hcond4 : 20 + 5 * |ν⁻¹ - 2| * a ≤ a ^ 2 * (ν⁻¹ - 1) / 8)
    (hfsmall : 23 * exp (-((Mc * log P - 20) / 50)) ≤ 1 / 2) :
    (∀ t ≥ stripX P (Mc * log P), |v' t| ≤ 3 * |lam| * S / a + Φ) ∧
    (∀ x ≥ stripX P (Mc * log P), |-u x + ν⁻¹ * v x| ≤ Ap +
      4 / (1 / 400 * P ^ 2) * ((3 * ν⁻¹ * (ν⁻¹ - 1) / 16 + ν⁻¹ * 3) * a ^ 2 * S +
        ν⁻¹ * (ν⁻¹ - 1) * a * Φ) * (1 + x) ^ 5) ∧
    (∀ x ≥ stripX P (Mc * log P),
      |u x| ≤ |u (stripX P (Mc * log P))| + 2 * ν⁻¹ * S * (1 + x)) := by
  have hMcpos : 0 < Mc := by linarith [H.hMc]
  have hZnn : 0 ≤ Mc * log P := mul_nonneg hMcpos.le (Real.log_nonneg (by linarith [P_large H.ha H.hPa.1]))
  have hZ20M : 100 ≤ Mc * log P := H.cut_ge
  have hν0 : 0 < ν := by linarith [H.hν1]
  have ha0 : 0 < a := by linarith [H.ha]
  have hPl := P_large H.ha H.hPa.1
  have hP0 : 0 < P := by linarith
  obtain ⟨hξ1, hξ2, hηξ⟩ := xi_plus_factsM (Mc := Mc) H
  set ξp := stripX P (Mc * log P) with hξp
  have hL0 : 0 ≤ ν⁻¹ := inv_nonneg.mpr hν0.le
  -- growth of `ψ_u`
  obtain ⟨C, hC⟩ := G.lin
  have hgrowth : ∀ x ≥ ξp, |u x| ≤ C * (1 + x) := fun x hx => (hC x (by linarith)).1
  have hfh := actual_fuelhot R H.hν1 H.hν2 (by linarith [H.ha]) (fun x hx => (H.hE x hx).1) hlam
    hcond hcond2 hξ1 hξ2 hS hgrowth
  have hAp0 : 0 ≤ Ap := by rw [hAp]; exact abs_nonneg _
  have hς : ∀ t ≥ ξp, |-u t + ν⁻¹ * v t| ≤ Ap + 6 * ν⁻¹ * S * (1 + t) := fun t ht => by
    rw [hAp]; exact (hfh t ht).2
  have hl1 := one_le_log_of_large hPl
  have hZ20 : 20 ≤ innerC0 + P * (ξp - 1) := by rw [hηξ]; linarith
  have hsl := actual_slope_hotM (Mc := Mc) R H G (by linarith) hZ20 hS0 hAp0 hS hς
  have hρ0 : 0 ≤ 575 * ν * P * exp (-((Mc * log P - 20) / 50)) := by positivity
  have hΦ0 : 0 ≤ Φ := by rw [hΦ]; positivity
  have hslope : ∀ t ≥ ξp, |v' t| ≤ 3 * |lam| * S / a + Φ := by
    intro t ht
    have h1 := hsl t ht
    have hη : Mc * log P ≤ innerC0 + P * (t - 1) := by
      rw [← hηξ]
      have := mul_le_mul_of_nonneg_left (show ξp - 1 ≤ t - 1 by linarith) hP0.le
      linarith
    have he : exp (-((innerC0 + P * (t - 1) - 20) / 50)) ≤ exp (-((Mc * log P - 20) / 50)) :=
      exp_le_exp.mpr (by linarith)
    have hB : 0 ≤ Ap + 18 * ν⁻¹ * S := by positivity
    have h2 : (Ap + 18 * ν⁻¹ * S) * (575 * ν * P * exp (-((innerC0 + P * (t - 1) - 20) / 50))) ≤
        (Ap + 18 * ν⁻¹ * S) * (575 * ν * P * exp (-((Mc * log P - 20) / 50))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by positivity)) hB
    rw [hΦ]
    linarith
  refine ⟨hslope, ?_, fun x hx => (hfh x hx).1⟩
  have hfs : 23 * exp (-((innerC0 + P * (ξp - 1) - 20) / 50)) ≤ 1 / 2 := by rw [hηξ]; exact hfsmall
  have h := actual_hot1M (Mc := Mc) R H G hξ1 hZ20 hS0 hΦ0 hlam hμ1 hcond hcond3 hcond4 hfs hS hslope
  intro x hx
  rw [hAp]
  exact h x hx

/-- For `ξ` on the strip, `|ξ - 1| ≤ s̃ = (Z + |c₀|)/P`, hence `m(1)/2 ≤ m(ξ) ≤ 3m(1)/2` when
`as̃ ≤ 1/6`. -/
lemma strip_gw_boundsM (H : DirectHypM Mc a ν μ P innerC0 Cq E F f f')
    (has : a * ((Mc * log P + |innerC0|) / P) ≤ 1 / 6) {ξ : ℝ}
    (hξ : ξ ∈ Icc (stripX P (-(Mc * log P))) (stripX P (Mc * log P))) :
    gw a 1 / 2 ≤ gw a ξ ∧ gw a ξ ≤ 3 / 2 * gw a 1 := by
  have hMcpos : 0 < Mc := by linarith [H.hMc]
  have hZnn : 0 ≤ Mc * log P := mul_nonneg hMcpos.le (Real.log_nonneg (by linarith [P_large H.ha H.hPa.1]))
  have hZ20M : 100 ≤ Mc * log P := H.cut_ge
  have hPl := P_large H.ha H.hPa.1
  have hP0 : 0 < P := by linarith
  have hZP := H.hcut
  have hlogP : 0 ≤ log P := Real.log_nonneg (by linarith)
  have hc := innerC0_bounds
  have habs : |innerC0| ≤ 5 / 4 := abs_le.mpr ⟨by linarith [hc.1], by linarith [hc.2]⟩
  have hs1 : (Mc * log P + |innerC0|) / P ≤ 1 := by rw [div_le_one hP0]; linarith
  have hd : |ξ - 1| ≤ (Mc * log P + |innerC0|) / P := by
    obtain ⟨h1, h2⟩ := hξ
    unfold stripX at h1 h2
    rw [abs_le]
    have e1 : -((Mc * log P + |innerC0|) / P) ≤ (-(Mc * log P) - innerC0) / P := by
      rw [← neg_div]; apply div_le_div_of_nonneg_right _ hP0.le
      linarith [le_abs_self innerC0]
    have e2 : (Mc * log P - innerC0) / P ≤ (Mc * log P + |innerC0|) / P := by
      apply div_le_div_of_nonneg_right _ hP0.le
      linarith [neg_abs_le innerC0]
    constructor <;> linarith
  have h := gw_strip_variation (a := a) (by linarith [H.ha]) hs1 (by linarith) hd
  have hg := gw_pos a 1
  have h3 : 3 * a * ((Mc * log P + |innerC0|) / P) * gw a 1 ≤ gw a 1 / 2 := by
    have := mul_le_mul_of_nonneg_right has hg.le
    linarith
  obtain ⟨h4, h5⟩ := abs_le.mp h
  constructor <;> linarith

/-- **Step 1 on the strip for the actual row**: with `X₀ = |λ|(1 + N²) + F_c(1 + L)(1 + N²)`,
`|ψ_v'(ξ)| ≤ 2X₀/m(1) + 6νPΣ₀` on `[ξ₋, ξ₊]`, where `Σ₀ ≥ sup_I|ς|`. -/
theorem actual_strip_slopeM (R : RowODE a ν lam μ E F u u' v v')
    (H : DirectHypM Mc a ν μ P innerC0 Cq E F f f') {Np : ℝ}
    (hu : IntegrableOn (fun x => gw a x * u x ^ 2) (Ioi 0))
    (hu2 : ∫ x in Ioi 0, gw a x * u x ^ 2 ≤ Np ^ 2)
    (hv : IntegrableOn (fun x => gw a x * v x ^ 2) (Ioi 0))
    (hv2 : ∫ x in Ioi 0, gw a x * v x ^ 2 ≤ Np ^ 2) {Sg0 : ℝ}
    (hSg : ∀ η ∈ Icc (-(Mc * log P)) (Mc * log P), |stripS ν u v P η| ≤ Sg0)
    (hsmall : 2 * (Mc * log P) * (Cq * a ^ 6 / P * (1 + Mc * log P) *
      (1 / 2 + (6 + |innerC0| + Mc * log P) + Cq * a ^ 6 / P * (1 + Mc * log P))) ≤ 1)
    (has : a * ((Mc * log P + |innerC0|) / P) ≤ 1 / 6) :
    ∀ ξ ∈ Icc (stripX P (-(Mc * log P))) (stripX P (Mc * log P)),
      |v' ξ| ≤ 2 * (|lam| * (1 + Np ^ 2) +
        Cq * P ^ 2 * exp (-(Mc * log P)) * P * (1 + ν⁻¹) * (1 + Np ^ 2)) / gw a 1 +
        6 * ν * P * Sg0 := by
  have hMcpos : 0 < Mc := by linarith [H.hMc]
  have hZnn : 0 ≤ Mc * log P := mul_nonneg hMcpos.le (Real.log_nonneg (by linarith [P_large H.ha H.hPa.1]))
  have hZ20M : 100 ≤ Mc * log P := H.cut_ge
  have hν0 : 0 < ν := by linarith [H.hν1]
  have hPl := P_large H.ha H.hPa.1
  have hP0 : 0 < P := by linarith
  intro ξ hξ
  have hSg' : ∀ x ∈ Icc (1 + (-(Mc * log P) - innerC0) / P) (1 + (Mc * log P - innerC0) / P),
      |-u x + ν⁻¹ * v x| ≤ Sg0 := by
    intro x hx
    have hη := hSg (innerC0 + P * (x - 1)) ⟨?_, ?_⟩
    · unfold stripS at hη
      have e : stripX P (innerC0 + P * (x - 1)) = x := by unfold stripX; field_simp; ring
      rwa [e] at hη
    · have h1 := hx.1
      have : (-(Mc * log P) - innerC0) / P ≤ x - 1 := by linarith
      rw [div_le_iff₀ hP0] at this
      linarith
    · have h1 := hx.2
      have : x - 1 ≤ (Mc * log P - innerC0) / P := by linarith
      rw [le_div_iff₀ hP0] at this
      linarith
  have hBF := strip_F_integralM (Mc := Mc) H hsmall
  have h := actual_slope_stripM (Mc := Mc) R H hu hu2 hv hv2 hSg' hBF hξ
  have hSg00 : 0 ≤ Sg0 := le_trans (abs_nonneg _) (hSg 0 ⟨by
    have := Real.log_nonneg (show (1 : ℝ) ≤ P by linarith); linarith, by
    have := Real.log_nonneg (show (1 : ℝ) ≤ P by linarith); linarith⟩)
  obtain ⟨hg1, -⟩ := strip_gw_boundsM (Mc := Mc) H has hξ
  obtain ⟨hm0, -⟩ := xi_minus_factsM (Mc := Mc) H
  have hξm : stripX P (-(Mc * log P)) ∈
      Icc (stripX P (-(Mc * log P))) (stripX P (Mc * log P)) :=
    ⟨le_rfl, (xi_minus_factsM (Mc := Mc) H).2⟩
  obtain ⟨-, hg2⟩ := strip_gw_boundsM (Mc := Mc) H has hξm
  have hgx := gw_pos a ξ
  have hg1' := gw_pos a 1
  set X0 := |lam| * (1 + Np ^ 2) +
    Cq * P ^ 2 * exp (-(Mc * log P)) * P * (1 + ν⁻¹) * (1 + Np ^ 2) with hX0
  have hX00 : 0 ≤ X0 := by
    have := le_trans (mul_nonneg (gw_pos a ξ).le (abs_nonneg (v' ξ))) h
    have h2 : 0 ≤ gw a (1 + (-(Mc * log P) - innerC0) / P) * Sg0 * (2 * ν * P) := by
      have := gw_pos a (1 + (-(Mc * log P) - innerC0) / P); positivity
    have hX0' : 0 ≤ Cq * P ^ 2 * exp (-(Mc * log P)) * P * (1 + ν⁻¹) * (1 + Np ^ 2) := by
      have hE0 := (H.hE 0 le_rfl).1
      have hH4 := H.hH4 0 ⟨le_rfl, hm0⟩
      have hc0 : 0 ≤ Cq * P ^ 2 * exp (-(Mc * log P)) := le_trans hE0 hH4
      positivity
    positivity
  -- divide by `m(ξ) ≥ m(1)/2`
  have hmain : gw a ξ * |v' ξ| ≤ X0 + gw a (stripX P (-(Mc * log P))) * Sg0 * (2 * ν * P) := h
  have hmξ : gw a (stripX P (-(Mc * log P))) ≤ 3 * gw a ξ := by linarith
  have h3 : gw a ξ * |v' ξ| ≤ X0 + 3 * gw a ξ * Sg0 * (2 * ν * P) := by
    have := mul_le_mul_of_nonneg_right hmξ (by positivity : (0 : ℝ) ≤ Sg0 * (2 * ν * P))
    nlinarith
  have h4 : |v' ξ| ≤ X0 / gw a ξ + 6 * ν * P * Sg0 := by
    rw [div_add' _ _ _ hgx.ne', le_div_iff₀ hgx]
    nlinarith
  have h5 : X0 / gw a ξ ≤ 2 * X0 / gw a 1 := by
    rw [div_le_div_iff₀ hgx hg1']
    nlinarith
  linarith

/-- **The forcing on `[-Z, η(2)]`**: if `|ψ_v| ≤ S(1 + ξ)` on `[ξ₋, ∞)` and `|ψ_v'| ≤ V` on
`[ξ₋, 2]`, then `|F̃| ≤ (4aV + 162a²S)/P²` for `-Z ≤ η ≤ c₀ + P`. -/
theorem actual_forcing_boundM (H : DirectHypM Mc a ν μ P innerC0 Cq E F f f')
    (hlam : |lam| ≤ a / 16) (hμ1 : μ ≤ 1) {S V : ℝ} (hS0 : 0 ≤ S)
    (hS : ∀ t ≥ stripX P (-(Mc * log P)), |v t| ≤ S * (1 + t))
    (hV : ∀ t ∈ Icc (stripX P (-(Mc * log P))) 2, |v' t| ≤ V) :
    ∀ η ∈ Icc (-(Mc * log P)) (innerC0 + P),
      |stripF a ν lam μ v v' P η| ≤ (4 * a * V + 162 * a ^ 2 * S) / P ^ 2 := by
  have hMcpos : 0 < Mc := by linarith [H.hMc]
  have hZnn : 0 ≤ Mc * log P := mul_nonneg hMcpos.le (Real.log_nonneg (by linarith [P_large H.ha H.hPa.1]))
  have hZ20M : 100 ≤ Mc * log P := H.cut_ge
  have hPl := P_large H.ha H.hPa.1
  have hP0 : 0 < P := by linarith
  intro η hη
  have hm := xi_minus_factsM (Mc := Mc) H
  have hx1 : stripX P (-(Mc * log P)) ≤ stripX P η := by
    unfold stripX
    have : (-(Mc * log P) - innerC0) / P ≤ (η - innerC0) / P :=
      div_le_div_of_nonneg_right (by linarith [hη.1]) hP0.le
    linarith
  have hx2 : stripX P η ≤ 2 := by
    unfold stripX
    have : (η - innerC0) / P ≤ 1 := by rw [div_le_one hP0]; linarith [hη.2]
    linarith
  exact strip_forcing_le H.hν1 H.hν2 (by linarith [H.ha]) hP0 hlam
    (le_trans (by positivity) (le_trans (H.hμ.1) le_rfl) |>.trans le_rfl) hμ1
    (hm.1.trans hx1) hx2 hS0 (hV _ ⟨hx1, hx2⟩) (hS _ hx1)

end CloseInputs

end ThermoBlowup
