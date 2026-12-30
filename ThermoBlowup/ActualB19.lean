/-
Copyright (c) 2026. All rights reserved.

Theorem `ampadjv4:theorem` for the actual amplitude row, part 19: the two weighted `L²` bounds
`∫_0^∞ m J_u² ≤ B_U M₂` and `∫_0^∞ mψ_v² ≤ B_V M₂`, `J_u = ψ_u - ψ_u(0)h^{-1}f/f(0)`.

The constants are explicit (`clBU`, `clBV`): `B_U = 2B_c²e^{a/2} + C_h²` with the cold
bound `B_c` of `(ampadjv4:coldfuel)` and the hot slope `C_h = 10S̄ + Σ̄ + 2Ψ̄e^{-a(L-1)/2}`
of `(ampadjv4:hot)`; `B_V = 2V_c² + S̄²` with the cold temperature bound `V_c`
of `(ampadjv4:coldtemp)`.
-/
import ThermoBlowup.ActualB18

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

/-- `Σ̄ = C₁X + C₂S̄`. -/
noncomputable def clSgB (a ν P Cq lam μ C₀ Np K : ℝ) : ℝ :=
  clC1 a ν P K * clX a ν P Cq lam Np + clC2 a ν P K lam * clSvB a ν P Cq lam μ C₀ Np K
/-- The cold fuel bound `B_c = 2(|λ|Ψ̄/a + L²E_c(1 + N²))`. -/
noncomputable def clBc (a ν P Cq lam C₀ Np : ℝ) : ℝ :=
  2 * (|lam| * clPsiM a ν P Cq C₀ Np / a +
    ν⁻¹ * ν⁻¹ * (Cq * P ^ 2 * exp (-(100 * log P))) * (1 + Np ^ 2))
/-- The hot slope `C_h = 10S̄ + Σ̄ + 2Ψ̄e^{-a(L-1)/2}`. -/
noncomputable def clCh (a ν P Cq lam μ C₀ Np K : ℝ) : ℝ :=
  10 * clSvB a ν P Cq lam μ C₀ Np K + clSgB a ν P Cq lam μ C₀ Np K +
    2 * clPsiM a ν P Cq C₀ Np * exp (-(a * (ν⁻¹ - 1) / 2))
/-- The cold temperature bound `V_c = 2(2S̄ + 2ε)`. -/
noncomputable def clVc (a ν P Cq lam μ C₀ Np K : ℝ) : ℝ :=
  2 * (2 * clSvB a ν P Cq lam μ C₀ Np K + 2 * (expSq (a * 1 / 2) 1 *
    (P * (Cq * P ^ 2 * exp (-(100 * log P)) * ((1 + ν⁻¹) * (1 + Np ^ 2))))))
noncomputable def clBU (a ν P Cq lam μ C₀ Np K : ℝ) : ℝ :=
  2 * clBc a ν P Cq lam C₀ Np ^ 2 * exp (a / 2) + clCh a ν P Cq lam μ C₀ Np K ^ 2
noncomputable def clBV (a ν P Cq lam μ C₀ Np K : ℝ) : ℝ :=
  2 * clVc a ν P Cq lam μ C₀ Np K ^ 2 + clSvB a ν P Cq lam μ C₀ Np K ^ 2

lemma gw_le_gw_one {a : ℝ} (ha : 1 ≤ a) (x : ℝ) : gw a x ≤ gw 1 x := by
  unfold gw
  apply exp_le_exp.mpr
  have : 1 * x ^ 2 ≤ a * x ^ 2 := mul_le_mul_of_nonneg_right ha (sq_nonneg x)
  linarith

lemma one_le_two_poly_gw {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 ≤ 2 * ((1 + x) ^ 2 * gw 1 x) := by
  have h1 : 1 ≤ (1 + x) ^ 2 := by nlinarith
  have h2 : 1 / 2 ≤ gw 1 x := by
    unfold gw
    have h3 : -(1 / 2 : ℝ) ≤ -(1 * x ^ 2) / 2 := by
      have : x ^ 2 ≤ 1 := pow_le_one₀ hx0 hx1
      linarith
    have h4 : exp (-(1 / 2 : ℝ)) ≤ exp (-(1 * x ^ 2) / 2) := exp_le_exp.mpr h3
    have h5 : 1 / 2 ≤ exp (-(1 / 2 : ℝ)) := by
      have h6 : exp (1 / 2 : ℝ) ≤ 2 := by
        have := Real.exp_one_lt_d9
        have h7 : exp (1 / 2 : ℝ) * exp (1 / 2) = exp 1 := by rw [← exp_add]; norm_num
        nlinarith [exp_pos (1 / 2 : ℝ)]
      rw [exp_neg]
      rw [le_inv_comm₀ (by norm_num) (exp_pos _)]
      linarith
    linarith
  nlinarith [gw_pos 1 x]

section Bounds

variable {a ν lam μ P Cq : ℝ} {E F f f' u u' v v' : ℝ → ℝ}

set_option maxHeartbeats 4000000 in
/-- **The weighted `L²` bounds of `(ampadjv4:decomposition)`.** -/
theorem actual_ampadj_bounds (R : RowODE a ν lam μ E F u u' v v')
    (H : DirectHyp a ν μ P innerC0 Cq E F f f') (G : RowGrowth a ν u u' v v') {Np : ℝ}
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
    (hfsmall : 23 * exp (-((100 * log P - 20) / 50)) ≤ 1 / 2)
    (hc : 2 * (100 * log P) * (Cq * a ^ 6 / P * (1 + 100 * log P) *
      (1 / 2 + (6 + |innerC0| + 100 * log P) + Cq * a ^ 6 / P * (1 + 100 * log P))) ≤ 1 / 16)
    (hCV : (Cplus + 2 * (6 + |innerC0|) * exp (-innerC0)) * exp (-(100 * log P / √2)) ≤ 1 / 16)
    (has : a * clSt P ≤ 1 / 6) (hP5 : 5 * a ^ 2 ≤ 12 * P ^ 2) (hPa : 80 * a ≤ 3 * P)
    (hα₁ : clα₁ a ν P ≤ 1 / 4)
    (hθ : 36 * clKap P K * clα₂ a ν P Cq + 17 * clKap P K * clα₃ P + clα₄ P K ≤ 1 / 2)
    (hα23 : 4 * clα₂ a ν P Cq + 2 * clα₃ P ≤ 1)
    (hθv : clCsg a ν P * clC2 a ν P K lam + clThv a ν P lam ≤ 1 / 2)
    (hΘ : Cq * P ^ 2 * exp (-(100 * log P)) + μ ≤ a / 2)
    (hsmallT : |lam| * expSq (a * 1 / 2) 1 ≤ 1 / 4) :
    (∫ x in Ioi 0, gw a x * (u x - u 0 * (f x / f 0) / hRat a ν x) ^ 2 ≤
      clBU a ν P Cq lam μ C₀ Np K * clM2) ∧
    (∫ x in Ioi 0, gw a x * v x ^ 2 ≤ clBV a ν P Cq lam μ C₀ Np K * clM2) := by
  have hν0 : 0 < ν := by linarith [H.hν1]
  have ha0 : 0 < a := by linarith [H.ha]
  have ha1 : 1 ≤ a := by linarith [H.ha]
  have hL0 : 0 < ν⁻¹ := inv_pos.mpr hν0
  have hPl := P_large H.ha H.hPa.1
  obtain ⟨hm0, hmp⟩ := xi_minus_facts H
  obtain ⟨hX1, -⟩ := xi_minus_le_one H
  set X := stripX P (-(100 * log P)) with hXdef
  obtain ⟨hDI1, hDI2, hDI3⟩ := actual_direct_inputs R H G hNp hu hu2 hv hv2 hK0 hK hC₀ hℓ hC₀μ
    hlam hμ1 hcond hcond2 hcond3 hcond4 hfsmall hc hCV has hP5 hPa hα₁ hθ hα23 hθv
  set SvB := clSvB a ν P Cq lam μ C₀ Np K with hSvBdef
  set SgB := clSgB a ν P Cq lam μ C₀ Np K with hSgBdef
  set Ψm := clPsiM a ν P Cq C₀ Np with hΨmdef
  have hSgB1 : ∀ η ∈ Icc (-(100 * log P)) (100 * log P), |stripS ν u v P η| ≤ SgB := fun η hη =>
    le_trans (by linarith [abs_nonneg (stripS' ν u' v' P η)]) (hDI2 η hη)
  have hSvB0 : 0 ≤ SvB := by
    have h := hDI1 X le_rfl
    have h1 : 0 < 1 + X := by linarith
    by_contra hneg
    push_neg at hneg
    have : SvB * (1 + X) < 0 := mul_neg_of_neg_of_pos hneg h1
    linarith [abs_nonneg (v X)]
  have hZ : (100 * log P) ∈ Icc (-(100 * log P)) (100 * log P) := by
    have := one_le_log_of_large hPl
    exact ⟨by linarith, le_rfl⟩
  have hSgB0 : 0 ≤ SgB := le_trans (abs_nonneg _) (hSgB1 _ hZ)
  have hΨm0 : 0 ≤ Ψm := le_trans (abs_nonneg _) (hDI3 0 ⟨le_rfl, hm0⟩)
  -- the cold fuel, the cold temperature, the hot fuel row
  have hcf := actual_cold_fuel R H hv hv2 hDI3 hΘ
  have hvX : |v X| ≤ 2 * SvB := by
    have h := hDI1 X le_rfl
    have : SvB * (1 + X) ≤ SvB * 2 := mul_le_mul_of_nonneg_left (by linarith) hSvB0
    linarith
  have hct := actual_cold_temp R H hu hu2 hv hv2 hvX hsmallT
  have hhu := actual_hot_u R H G hSvB0 hDI1 hSgB1 hlam hμ1 hcond hcond2 hcond3 hcond4 hfsmall
  have hinv := inv_hRat_le H has
  have hf0 : 0 < f 0 := (H.henv 0 le_rfl).1
  have hu0 : |u 0| ≤ Ψm := by
    have h := hDI3 0 ⟨le_rfl, hm0⟩
    rwa [psiT_zero] at h
  refine ⟨integral_sq_le_of_bound fun x hx => ?_, integral_sq_le_of_bound fun x hx => ?_⟩
  · -- the fuel remainder
    have hx0 : 0 ≤ x := hx.le
    have hhx := hRat_pos a ν x
    have hgx := gw_pos a x
    have hg1 := gw_pos 1 x
    have hpoly : 0 ≤ (1 + x) ^ 2 * gw 1 x := by positivity
    have hCh0 : 0 ≤ clCh a ν P Cq lam μ C₀ Np K := by
      unfold clCh; rw [← hSvBdef, ← hSgBdef, ← hΨmdef]; positivity
    rcases le_or_gt x X with h | h
    · -- cold: `J_u = D/h`
      have hD := hcf x ⟨hx0, h⟩
      have eD : u x - u 0 * (f x / f 0) / hRat a ν x = adjD a ν u f x / hRat a ν x := by
        unfold adjD; rw [psiT_of_nonneg hx0, max_eq_left hx0]; field_simp
      rw [eD]
      have e1 : gw a x * (adjD a ν u f x / hRat a ν x) ^ 2 =
          (gw (a * ν⁻¹) x * |adjD a ν u f x|) ^ 2 * expSq (a / 2) x := by
        have e2 : gw a x = gw (a * ν⁻¹) x * hRat a ν x := gw_eq_mul_hRat a ν x
        have e3 : expSq (a / 2) x * gw a x = 1 := expSq_mul_gw a x
        rw [e2] at e3
        have hh0 := hhx.ne'
        have e4 : expSq (a / 2) x * gw (a * ν⁻¹) x = 1 / hRat a ν x := by
          rw [eq_div_iff hh0]; linarith [e3, show expSq (a / 2) x * (gw (a * ν⁻¹) x * hRat a ν x) =
            expSq (a / 2) x * gw (a * ν⁻¹) x * hRat a ν x by ring]
        calc gw a x * (adjD a ν u f x / hRat a ν x) ^ 2 =
              gw (a * ν⁻¹) x * adjD a ν u f x ^ 2 * (1 / hRat a ν x) := by
              rw [e2]; field_simp
          _ = gw (a * ν⁻¹) x * adjD a ν u f x ^ 2 * (expSq (a / 2) x * gw (a * ν⁻¹) x) := by
              rw [e4]
          _ = (gw (a * ν⁻¹) x * |adjD a ν u f x|) ^ 2 * expSq (a / 2) x := by
              rw [mul_pow, sq_abs]; ring
      rw [e1]
      have hB0 : 0 ≤ gw (a * ν⁻¹) x * |adjD a ν u f x| :=
        mul_nonneg (gw_pos _ _).le (abs_nonneg _)
      have k1 : (gw (a * ν⁻¹) x * |adjD a ν u f x|) ^ 2 ≤ clBc a ν P Cq lam C₀ Np ^ 2 :=
        pow_le_pow_left₀ hB0 hD 2
      have k2 : expSq (a / 2) x ≤ exp (a / 2) := by
        unfold expSq
        apply exp_le_exp.mpr
        have : x ^ 2 ≤ 1 := pow_le_one₀ hx0 (h.trans hX1)
        nlinarith
      have k3 := one_le_two_poly_gw hx0 (h.trans hX1)
      have hBc2 : 0 ≤ clBc a ν P Cq lam C₀ Np ^ 2 := sq_nonneg _
      calc (gw (a * ν⁻¹) x * |adjD a ν u f x|) ^ 2 * expSq (a / 2) x ≤
            clBc a ν P Cq lam C₀ Np ^ 2 * exp (a / 2) :=
            mul_le_mul k1 k2 (expSq_pos _ _).le hBc2
        _ ≤ clBc a ν P Cq lam C₀ Np ^ 2 * exp (a / 2) * (2 * ((1 + x) ^ 2 * gw 1 x)) :=
            le_mul_of_one_le_right (by positivity) k3
        _ ≤ clBU a ν P Cq lam μ C₀ Np K * ((1 + x) ^ 2 * gw 1 x) := by
            unfold clBU
            have : 0 ≤ clCh a ν P Cq lam μ C₀ Np K ^ 2 * ((1 + x) ^ 2 * gw 1 x) := by positivity
            nlinarith
    · -- hot: `|J_u| ≤ C_h(1 + x)`
      have h1 := hhu x h.le
      have hfx : f x / f 0 ≤ 1 + x := by
        have := (H.henv x hx0).2
        rw [div_le_iff₀ hf0]
        have h4 : (1 + x) ^ (1 / 4 : ℝ) ≤ 1 + x := by
          calc (1 + x) ^ (1 / 4 : ℝ) ≤ (1 + x) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
            _ = 1 + x := Real.rpow_one _
        nlinarith
      have hfx0 : 0 ≤ f x / f 0 := div_nonneg (H.henv x hx0).1.le hf0.le
      have hhX : 1 / hRat a ν x ≤ 1 / hRat a ν X := by
        apply one_div_le_one_div_of_le (hRat_pos a ν X)
        have : 0 ≤ ν⁻¹ - 1 := by
          have : 1 ≤ ν⁻¹ := by rw [le_inv_comm₀ one_pos hν0, inv_one]; linarith [H.hν2]
          linarith
        exact expSq_le_expSq (by positivity) hm0 h.le
      have h2 : |u 0 * (f x / f 0) / hRat a ν x| ≤
          2 * Ψm * exp (-(a * (ν⁻¹ - 1) / 2)) * (1 + x) := by
        rw [abs_div, abs_mul, abs_of_nonneg hfx0, abs_of_pos hhx, div_eq_mul_one_div]
        have k1 := mul_le_mul hu0 hfx hfx0 hΨm0
        have k2 := hhX.trans hinv
        calc |u 0| * (f x / f 0) * (1 / hRat a ν x) ≤
              (Ψm * (1 + x)) * (2 * exp (-(a * (ν⁻¹ - 1) / 2))) :=
              mul_le_mul k1 k2 (by positivity) (by positivity)
          _ = 2 * Ψm * exp (-(a * (ν⁻¹ - 1) / 2)) * (1 + x) := by ring
      have h3 : |u x - u 0 * (f x / f 0) / hRat a ν x| ≤
          clCh a ν P Cq lam μ C₀ Np K * (1 + x) := by
        have := abs_sub (u x) (u 0 * (f x / f 0) / hRat a ν x)
        unfold clCh
        rw [← hSvBdef, ← hSgBdef, ← hΨmdef]
        nlinarith
      have h4 : (u x - u 0 * (f x / f 0) / hRat a ν x) ^ 2 ≤
          (clCh a ν P Cq lam μ C₀ Np K * (1 + x)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
      have h5 := gw_le_gw_one ha1 x
      calc gw a x * (u x - u 0 * (f x / f 0) / hRat a ν x) ^ 2 ≤
            gw 1 x * (clCh a ν P Cq lam μ C₀ Np K * (1 + x)) ^ 2 :=
            mul_le_mul h5 h4 (sq_nonneg _) hg1.le
        _ = clCh a ν P Cq lam μ C₀ Np K ^ 2 * ((1 + x) ^ 2 * gw 1 x) := by ring
        _ ≤ clBU a ν P Cq lam μ C₀ Np K * ((1 + x) ^ 2 * gw 1 x) := by
            unfold clBU
            have : 0 ≤ 2 * clBc a ν P Cq lam C₀ Np ^ 2 * exp (a / 2) := by positivity
            nlinarith
  · -- the temperature row
    have hx0 : 0 ≤ x := hx.le
    have hgx := gw_pos a x
    have hg1 := gw_pos 1 x
    have hpoly : 0 ≤ (1 + x) ^ 2 * gw 1 x := by positivity
    have h5 := gw_le_gw_one ha1 x
    rcases le_or_gt x X with h | h
    · have h1 := hct x ⟨hx0, h⟩
      have h2 : v x ^ 2 ≤ clVc a ν P Cq lam μ C₀ Np K ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have k3 := one_le_two_poly_gw hx0 (h.trans hX1)
      have hgx1 : gw a x ≤ 1 := gw_le_one' ha0.le x
      calc gw a x * v x ^ 2 ≤ 1 * clVc a ν P Cq lam μ C₀ Np K ^ 2 :=
            mul_le_mul hgx1 h2 (sq_nonneg _) zero_le_one
        _ ≤ clVc a ν P Cq lam μ C₀ Np K ^ 2 * (2 * ((1 + x) ^ 2 * gw 1 x)) := by
            rw [one_mul]; exact le_mul_of_one_le_right (sq_nonneg _) k3
        _ ≤ clBV a ν P Cq lam μ C₀ Np K * ((1 + x) ^ 2 * gw 1 x) := by
            unfold clBV
            rw [← hSvBdef]
            have : 0 ≤ SvB ^ 2 * ((1 + x) ^ 2 * gw 1 x) := by positivity
            nlinarith
    · have h1 := hDI1 x h.le
      have h2 : v x ^ 2 ≤ (SvB * (1 + x)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      calc gw a x * v x ^ 2 ≤ gw 1 x * (SvB * (1 + x)) ^ 2 :=
            mul_le_mul h5 h2 (sq_nonneg _) hg1.le
        _ = SvB ^ 2 * ((1 + x) ^ 2 * gw 1 x) := by ring
        _ ≤ clBV a ν P Cq lam μ C₀ Np K * ((1 + x) ^ 2 * gw 1 x) := by
            unfold clBV
            rw [← hSvBdef]
            have : 0 ≤ 2 * clVc a ν P Cq lam μ C₀ Np K ^ 2 * ((1 + x) ^ 2 * gw 1 x) := by
              positivity
            nlinarith

end Bounds

end ThermoBlowup
