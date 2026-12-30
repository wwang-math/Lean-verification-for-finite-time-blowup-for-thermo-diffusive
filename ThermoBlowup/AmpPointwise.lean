/-
# The pointwise form of Theorem `ampadjv4:theorem` for the actual amplitude row

`ActualB19`–`ActualB23` prove the decomposition `ψ_amp = c⟨H₀, ·₁⟩ + J` with the weighted `L²`
bound on `J`. The proof goes through the pointwise estimates `(ampadjv4:coldfuel)`,
`(ampadjv4:coldtemp)` and `(ampadjv4:hot)`; here they are exported:

* `FinHyp.pointwise_sizes`: the sizes `S̄, Σ̄ ≤ NR⁴μP`, `B_c ≤ 10R²μ`, `C_h, V_c ≤ NR⁴μP`, `Ψ̄ ≤ R`;
* `actual_ampadj_pointwise`: for one actual row, on `[0, x_c]` `m|J_u| ≤ B_c` and `|ψ_v| ≤ V_c`,
  for `x ≥ x_c` `|J_u| ≤ C_h(1 + x)` and `|ψ_v| ≤ S̄(1 + x)`, and `|ψ_u(0)| ≤ Ψ̄`;
* `actual_decomp_pointwise`: the same with the sizes, under `FinHyp`.
-/
import ThermoBlowup.ActualB23

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

section Sizes

variable {a ν μ P Cq K KA KN lam Np : ℝ}

set_option maxHeartbeats 2000000 in
/-- **The pointwise sizes of the decomposition**: `S̄ ≤ 2052R⁴μP`, `Σ̄ ≤ 3012R⁴μP`,
`B_c ≤ 10R²μ`, `C_h ≤ 23534R⁴μP`, `V_c ≤ 9648R⁴μP` and `Ψ̄ ≤ R`. -/
lemma FinHyp.pointwise_sizes (h : FinHyp a ν μ P Cq K KA KN lam Np)
    (hC2 : clC2 a ν P K lam ≤ 1) (hC20 : 0 ≤ clC2 a ν P K lam) :
    clSvB a ν P Cq lam μ (1 + KA * (a + 1) ^ 21) Np K ≤ 2052 * finR a Cq K KA KN ^ 4 * (μ * P) ∧
      clSgB a ν P Cq lam μ (1 + KA * (a + 1) ^ 21) Np K ≤
        3012 * finR a Cq K KA KN ^ 4 * (μ * P) ∧
      clBc a ν P Cq lam (1 + KA * (a + 1) ^ 21) Np ≤ 10 * finR a Cq K KA KN ^ 2 * μ ∧
      clCh a ν P Cq lam μ (1 + KA * (a + 1) ^ 21) Np K ≤
        23534 * finR a Cq K KA KN ^ 4 * (μ * P) ∧
      clVc a ν P Cq lam μ (1 + KA * (a + 1) ^ 21) Np K ≤
        9648 * finR a Cq K KA KN ^ 4 * (μ * P) ∧
      clPsiM a ν P Cq (1 + KA * (a + 1) ^ 21) Np ≤ finR a Cq K KA KN := by
  obtain ⟨hR1, hRa, -, -, hN, -, -, -⟩ := h.R_bounds
  obtain ⟨hlam, -⟩ := h.lam_le
  obtain ⟨hE, -⟩ := h.Ec_R
  have hΨ := h.Psi_le
  have hX := h.X_le
  have hU := h.U_le
  obtain ⟨hC1, hCs⟩ := h.C1_Csg_le
  have hexp := h.expL_le
  obtain ⟨he2, -⟩ := h.exp_bounds
  set R := finR a Cq K KA KN with hRdef
  set C₀ := 1 + KA * (a + 1) ^ 21 with hC₀
  set μP := μ * P with hμPdef
  have hμ0 := h.μ0
  have hP0 := h.P0
  have hP1 : 1 ≤ P := by linarith [h.P1]
  have ha1 : 1 ≤ a := by linarith [h.ha]
  have hL2 := h.L2
  have hL0 : 0 ≤ ν⁻¹ := by linarith [h.L1]
  have hμP0 : 0 ≤ μP := by positivity
  have hμle : μ ≤ μP := le_mul_of_one_le_right hμ0.le hP1
  have hR0 : 0 ≤ R := by linarith
  have hR2 : R ^ 2 ≤ R ^ 4 := pow_le_pow_right₀ hR1 (by norm_num)
  have hR3 : R ^ 3 ≤ R ^ 4 := pow_le_pow_right₀ hR1 (by norm_num)
  have hR4 : 0 ≤ R ^ 4 := by positivity
  -- `S̄ ≤ 2052R⁴μP`
  have hX0 : 0 ≤ clX a ν P Cq lam Np := by
    unfold clX
    have := h.hCq; have := h.ν0; have := gw_pos a 1
    exact div_nonneg (by positivity) (by positivity)
  have hC10 : 0 ≤ clC1 a ν P K := by
    unfold clC1; have := clKap_nonneg (P := P) h.hK
    have := clβ₂_nonneg (a := a) (ν := ν) (P := P) h.a0.le (by linarith [h.hν1]) hP0.le
    positivity
  have hCs0 : 0 ≤ clCsg a ν P := by
    unfold clCsg; have := clRho_nonneg (by linarith [h.hν1] : (0 : ℝ) ≤ ν) hP0.le
    unfold clTau; have := h.a0; positivity
  have hSv : clSvB a ν P Cq lam μ C₀ Np K ≤ 2052 * R ^ 4 * μP := by
    unfold clSvB
    have k1 : clC1 a ν P K * clX a ν P Cq lam Np ≤ R * (960 * R ^ 2 * μ) :=
      mul_le_mul hC1 hX hX0 hR0
    have k2 : clCsg a ν P * (clC1 a ν P K * clX a ν P Cq lam Np) ≤ R * (R * (960 * R ^ 2 * μ)) :=
      mul_le_mul hCs k1 (mul_nonneg hC10 hX0) hR0
    have e1 : R * (R * (960 * R ^ 2 * μ)) = 960 * R ^ 4 * μ := by ring
    have k3 : 960 * R ^ 4 * μ ≤ 960 * R ^ 4 * μP := mul_le_mul_of_nonneg_left hμle (by positivity)
    have k4 : 66 * R ^ 3 * μ * P ≤ 66 * R ^ 4 * μP := by
      rw [hμPdef]
      have := mul_le_mul_of_nonneg_right hR3 (by positivity : (0 : ℝ) ≤ 66 * (μ * P))
      linarith [show 66 * R ^ 3 * μ * P = R ^ 3 * (66 * (μ * P)) by ring,
        show 66 * R ^ 4 * (μ * P) = R ^ 4 * (66 * (μ * P)) by ring]
    have e2 : 2052 * R ^ 4 * μP = 2 * (66 * R ^ 4 * μP + 960 * R ^ 4 * μP) := by ring
    linarith
  set SvB := clSvB a ν P Cq lam μ C₀ Np K with hSvBdef
  have hSv0 : 0 ≤ SvB := by
    rw [hSvBdef]; unfold clSvB clU
    have := h.Psi_le
    have hΨ0 : 0 ≤ clPsiM a ν P Cq C₀ Np := by
      unfold clPsiM; have := h.hKA; have := h.hNp0; have := h.hCq; have := h.a0
      have := expSq_pos (a * ν⁻¹ / 2) 1
      rw [hC₀]; positivity
    have := clSt_nonneg h.regime.P1
    have := gw_pos a 1
    have := h.hCq
    positivity
  -- `Σ̄ ≤ 3012R⁴μP`
  have hSg : clSgB a ν P Cq lam μ C₀ Np K ≤ 3012 * R ^ 4 * μP := by
    unfold clSgB
    rw [← hSvBdef]
    have k1 : clC1 a ν P K * clX a ν P Cq lam Np ≤ R * (960 * R ^ 2 * μ) :=
      mul_le_mul hC1 hX hX0 hR0
    have k2 : clC2 a ν P K lam * SvB ≤ 1 * (2052 * R ^ 4 * μP) := mul_le_mul hC2 hSv hSv0 zero_le_one
    have e1 : R * (960 * R ^ 2 * μ) = 960 * R ^ 3 * μ := by ring
    have k3 : 960 * R ^ 3 * μ ≤ 960 * R ^ 4 * μP := by
      have h1 := mul_le_mul hR3 hμle hμ0.le hR4
      nlinarith
    linarith
  -- `B_c ≤ 10R²μ`
  have hΨ0 : 0 ≤ clPsiM a ν P Cq C₀ Np := by
    unfold clPsiM; have := h.hKA; have := h.hNp0; have := h.hCq; have := h.a0
    have := expSq_pos (a * ν⁻¹ / 2) 1
    rw [hC₀]; positivity
  have hBc : clBc a ν P Cq lam C₀ Np ≤ 10 * R ^ 2 * μ := by
    unfold clBc
    have k1 : |lam| * clPsiM a ν P Cq C₀ Np / a ≤ (R * μ) * R := by
      have h1 : |lam| * clPsiM a ν P Cq C₀ Np / a ≤ |lam| * clPsiM a ν P Cq C₀ Np :=
        div_le_self (by positivity) ha1
      exact h1.trans (mul_le_mul hlam hΨ hΨ0 (by positivity))
    have k2 : ν⁻¹ * ν⁻¹ * (Cq * P ^ 2 * exp (-(100 * log P))) * (1 + Np ^ 2) ≤ 4 * (R * μ) * R := by
      have hLL : ν⁻¹ * ν⁻¹ ≤ 4 := by nlinarith
      have hE0 : 0 ≤ Cq * P ^ 2 * exp (-(100 * log P)) := by have := h.hCq; positivity
      exact mul_le_mul (mul_le_mul hLL hE hE0 (by norm_num)) hN (by positivity) (by positivity)
    have e : 10 * R ^ 2 * μ = 2 * ((R * μ) * R + 4 * (R * μ) * R) := by ring
    linarith
  -- `C_h ≤ 23534R⁴μP`
  have hCh : clCh a ν P Cq lam μ C₀ Np K ≤ 23534 * R ^ 4 * μP := by
    unfold clCh
    rw [← hSvBdef]
    have k1 : exp (-(a * (ν⁻¹ - 1) / 2)) ≤ R * μP := by
      refine hexp.trans ?_
      have := mul_le_mul_of_nonneg_right hRa hμP0
      linarith [show 1.2 * 10 ^ 7 * a ^ 2 * μ * P = 1.2 * 10 ^ 7 * a ^ 2 * μP by rw [hμPdef]; ring]
    have k2 : 2 * clPsiM a ν P Cq C₀ Np * exp (-(a * (ν⁻¹ - 1) / 2)) ≤ 2 * R * (R * μP) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hΨ (by norm_num)) k1 (exp_pos _).le (by positivity)
    have k3 : 2 * R * (R * μP) ≤ 2 * R ^ 4 * μP := by
      have := mul_le_mul_of_nonneg_right hR2 (by positivity : (0 : ℝ) ≤ 2 * μP)
      linarith [show 2 * R * (R * μP) = R ^ 2 * (2 * μP) by ring,
        show 2 * R ^ 4 * μP = R ^ 4 * (2 * μP) by ring]
    linarith
  -- `V_c ≤ 9648R⁴μP`
  have hVc : clVc a ν P Cq lam μ C₀ Np K ≤ 9648 * R ^ 4 * μP := by
    unfold clVc
    rw [← hSvBdef]
    have hex : expSq (a * 1 / 2) 1 ≤ 120 * P := by
      unfold expSq; rw [show a * 1 / 2 * 1 ^ 2 = a / 2 by ring]; exact he2
    have hE90 := h.Ec_le
    have hε : expSq (a * 1 / 2) 1 * (P * (Cq * P ^ 2 * exp (-(100 * log P)) *
        ((1 + ν⁻¹) * (1 + Np ^ 2)))) ≤ 360 * R ^ 4 * μP := by
      have hCqR : Cq ≤ R := by
        obtain ⟨-, -, -, -, -, h6, -, -⟩ := h.R_bounds; linarith
      have hE0 : 0 ≤ Cq * P ^ 2 * exp (-(100 * log P)) := by have := h.hCq; positivity
      have k1 : P * (Cq * P ^ 2 * exp (-(100 * log P))) ≤ Cq * μ := by
        have := mul_le_mul_of_nonneg_left hE90 hP0.le
        have h2 : P * (Cq * μ / P ^ 90) ≤ Cq * μ := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          have : P ≤ P ^ 90 := by
            calc P = P ^ 1 := (pow_one P).symm
              _ ≤ P ^ 90 := pow_le_pow_right₀ hP1 (by norm_num)
          have := mul_le_mul_of_nonneg_right this (by have := h.hCq; positivity : (0 : ℝ) ≤ Cq * μ)
          linarith [show P * (Cq * μ) = P * (Cq * μ) by ring, show Cq * μ * P ^ 90 = P ^ 90 * (Cq * μ) by ring]
        linarith
      have k2 : (1 + ν⁻¹) * (1 + Np ^ 2) ≤ 3 * R :=
        mul_le_mul (by linarith) hN (by positivity) (by norm_num)
      have k3 : expSq (a * 1 / 2) 1 * (P * (Cq * P ^ 2 * exp (-(100 * log P)) *
          ((1 + ν⁻¹) * (1 + Np ^ 2)))) = expSq (a * 1 / 2) 1 * (P * (Cq * P ^ 2 *
            exp (-(100 * log P)))) * ((1 + ν⁻¹) * (1 + Np ^ 2)) := by ring
      rw [k3]
      have k4 : expSq (a * 1 / 2) 1 * (P * (Cq * P ^ 2 * exp (-(100 * log P)))) ≤
          (120 * P) * (Cq * μ) :=
        mul_le_mul hex k1 (by positivity) (by positivity)
      have k5 := mul_le_mul k4 k2 (mul_nonneg (by linarith) (by positivity))
        (mul_nonneg (by linarith) (mul_nonneg h.hCq hμ0.le))
      have k6 : (120 * P) * (Cq * μ) * (3 * R) ≤ 360 * R ^ 4 * μP := by
        have : Cq * R ≤ R ^ 4 := by
          have := mul_le_mul_of_nonneg_right hCqR hR0
          nlinarith
        rw [hμPdef]
        have e : (120 * P) * (Cq * μ) * (3 * R) = 360 * (Cq * R) * (μ * P) := by ring
        rw [e]
        have := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 360 * (μ * P))
        linarith [show 360 * (Cq * R) * (μ * P) = Cq * R * (360 * (μ * P)) by ring,
          show 360 * R ^ 4 * (μ * P) = R ^ 4 * (360 * (μ * P)) by ring]
      linarith
    have e : 9648 * R ^ 4 * μP = 2 * (2 * (2052 * R ^ 4 * μP) + 2 * (360 * R ^ 4 * μP)) := by ring
    linarith
  exact ⟨hSv, hSg, hBc, hCh, hVc, hΨ⟩

end Sizes

section Bounds2

variable {a ν lam μ P Cq : ℝ} {E F f f' u u' v v' : ℝ → ℝ}

set_option maxHeartbeats 4000000 in
/-- **The pointwise bounds of `(ampadjv4:decomposition)` for one actual row**: with
`J_u = ψ_u − ψ_u(0)h⁻¹f/f(0)` and `x_c = x(−100 log P)`: `m|J_u| ≤ B_c` and `|ψ_v| ≤ V_c` on
`[0, x_c]`, `|J_u| ≤ C_h(1 + x)` for `x > x_c`, `|ψ_v| ≤ S̄(1 + x)` for `x ≥ x_c`, and
`|ψ_u(0)| ≤ Ψ̄`. -/
theorem actual_ampadj_pointwise (R : RowODE a ν lam μ E F u u' v v')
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
    (∀ x ∈ Icc 0 (stripX P (-(100 * log P))),
      gw a x * |u x - u 0 * (f x / f 0) / hRat a ν x| ≤ clBc a ν P Cq lam C₀ Np) ∧
    (∀ x, stripX P (-(100 * log P)) < x →
      |u x - u 0 * (f x / f 0) / hRat a ν x| ≤ clCh a ν P Cq lam μ C₀ Np K * (1 + x)) ∧
    (∀ x ∈ Icc 0 (stripX P (-(100 * log P))), |v x| ≤ clVc a ν P Cq lam μ C₀ Np K) ∧
    (∀ x ≥ stripX P (-(100 * log P)), |v x| ≤ clSvB a ν P Cq lam μ C₀ Np K * (1 + x)) ∧
    |u 0| ≤ clPsiM a ν P Cq C₀ Np := by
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
  refine ⟨fun x hx => ?_, fun x h => ?_, fun x hx => hct x hx, fun x hx => hDI1 x hx, hu0⟩
  · -- the cold fuel
    have hx0 : 0 ≤ x := hx.1
    have hD := hcf x hx
    have hhx := hRat_pos a ν x
    have eD : u x - u 0 * (f x / f 0) / hRat a ν x = adjD a ν u f x / hRat a ν x := by
      unfold adjD; rw [psiT_of_nonneg hx0, max_eq_left hx0]; field_simp
    rw [eD, abs_div, abs_of_pos hhx]
    have e2 : gw a x = gw (a * ν⁻¹) x * hRat a ν x := gw_eq_mul_hRat a ν x
    calc gw a x * (|adjD a ν u f x| / hRat a ν x) = gw (a * ν⁻¹) x * |adjD a ν u f x| := by
          rw [e2]; field_simp
      _ ≤ clBc a ν P Cq lam C₀ Np := hD
  · -- the hot fuel
    have hx0 : 0 ≤ x := le_trans hm0 h.le
    have hhx := hRat_pos a ν x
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
    have := abs_sub (u x) (u 0 * (f x / f 0) / hRat a ν x)
    unfold clCh
    rw [← hSvBdef, ← hSgBdef, ← hΨmdef]
    nlinarith

end Bounds2

section CorePointwise

variable {a ν lam μ P Cq K KA KN Np : ℝ} {E F f f' u u' v v' : ℝ → ℝ}

set_option maxHeartbeats 4000000 in
/-- **Theorem `ampadjv4:theorem` for one actual row, pointwise** (`(ampadjv4:coldfuel)`,
`(ampadjv4:coldtemp)`, `(ampadjv4:hot)`), with `R = finR` and `x_c = x(−100 log P)`:
`m|J_u| ≤ 10R²μ` and `|ψ_v| ≤ 9648R⁴μP` on `[0, x_c]`, `|J_u| ≤ 23534R⁴μP(1 + x)` and
`|ψ_v| ≤ 2052R⁴μP(1 + x)` beyond `x_c`, and `|ψ_u(0)| ≤ R`. -/
theorem actual_decomp_pointwise (R : RowODE a ν lam μ E F u u' v v')
    (H : DirectHyp a ν μ P innerC0 Cq E F f f') (G : RowGrowth a ν u u' v v')
    (FH : FinHyp a ν μ P Cq K KA KN lam Np)
    (hu : IntegrableOn (fun x => gw a x * u x ^ 2) (Ioi 0))
    (hu2 : ∫ x in Ioi 0, gw a x * u x ^ 2 ≤ Np ^ 2)
    (hv : IntegrableOn (fun x => gw a x * v x ^ 2) (Ioi 0))
    (hv2 : ∫ x in Ioi 0, gw a x * v x ^ 2 ≤ Np ^ 2)
    (hK : ∀ (Z Rt : ℝ) (ς ς' r : ℝ → ℝ), 20 ≤ Z →
      (∀ η ∈ Icc (-Z) Z, HasDerivAt ς (ς' η) η) →
      (∀ η ∈ Icc (-Z) Z, HasDerivAt ς' (stripQ η * ς η + r η) η) →
      (∀ η ∈ Icc (-Z) Z, |r η| ≤ Rt) →
      ∀ η ∈ Icc (-Z) Z,
        |ς η - (ς 20 * fundY2' 20 - ς' 20 * fundY2 20) * fundY1 η| ≤
            K * (1 + η ^ 2) * (Rt + |ς Z| + |ς' Z|) ∧
        |ς' η - (ς 20 * fundY2' 20 - ς' 20 * fundY2 20) * fundY1' η| ≤
            K * (1 + |η|) * (Rt + |ς Z| + |ς' Z|))
    (hev3 : 4.8 * 10 ^ 7 * (1 + KA) * (a + 1) ^ 27 ≤ exp ((ν⁻¹ - 1) / 3 * a))
    (haν : 2 + 400 / (ν⁻¹ - 1) ≤ a) :
    (∀ x ∈ Icc 0 (stripX P (-(100 * log P))),
      gw a x * |u x - u 0 * (f x / f 0) / hRat a ν x| ≤ 10 * finR a Cq K KA KN ^ 2 * μ) ∧
    (∀ x, stripX P (-(100 * log P)) < x →
      |u x - u 0 * (f x / f 0) / hRat a ν x| ≤
        23534 * finR a Cq K KA KN ^ 4 * (μ * P) * (1 + x)) ∧
    (∀ x ∈ Icc 0 (stripX P (-(100 * log P))), |v x| ≤ 9648 * finR a Cq K KA KN ^ 4 * (μ * P)) ∧
    (∀ x ≥ stripX P (-(100 * log P)), |v x| ≤ 2052 * finR a Cq K KA KN ^ 4 * (μ * P) * (1 + x)) ∧
    |u 0| ≤ finR a Cq K KA KN := by
  have hreg := FH.regime
  obtain ⟨hC₀μ, hlam1, hlama, hℓ, hΘ⟩ := FH.misc
  obtain ⟨hα₁, hα23, hθ, hθv, hc, hCV, has, hP5, hPa, hfsmall, -⟩ :=
    coef_conditions hreg FH.hK FH.hCq hlam1 FH.hPD
  obtain ⟨hcond, hcond2, hcond3, hcond4⟩ :=
    nu_conditions FH.hν1 FH.hν2 FH.ha haν FH.μ0.le FH.μ1
  have hsmallT := FH.smallT hev3
  obtain ⟨hC20, hC2⟩ := C2_le_one hreg FH.hK hθv
  have hC₀0 : 0 ≤ 1 + KA * (a + 1) ^ 21 := by have := FH.hKA; have := FH.A1; positivity
  obtain ⟨p1, p2, p3, p4, p5⟩ := actual_ampadj_pointwise R H G FH.hNp0 hu hu2 hv hv2 FH.hK hK hC₀0
    hℓ hC₀μ hlama FH.μ1 hcond hcond2 hcond3 hcond4 hfsmall hc hCV has hP5 hPa hα₁ hθ hα23 hθv hΘ
    hsmallT
  obtain ⟨sSv, -, sBc, sCh, sVc, sΨ⟩ := FH.pointwise_sizes hC2 hC20
  have hx1 : ∀ x : ℝ, 0 ≤ x → 0 ≤ 1 + x := fun x hx => by linarith
  have hm0 := (xi_minus_facts H).1
  refine ⟨fun x hx => (p1 x hx).trans sBc, fun x hx => (p2 x hx).trans ?_,
    fun x hx => (p3 x hx).trans sVc, fun x hx => (p4 x hx).trans ?_, p5.trans sΨ⟩
  · exact mul_le_mul_of_nonneg_right sCh (hx1 x (le_trans hm0 hx.le))
  · exact mul_le_mul_of_nonneg_right sSv (hx1 x (le_trans hm0 hx))

end CorePointwise

/-! ### The constructed family -/

variable {K K' : ℝ → ℝ → ℝ}

/-- `finR = W(a + 1)⁶⁵` with `W = 10¹⁴(1 + K_A)(1 + K_N)²(1 + C_q)(1 + K)`. -/
lemma finR_eq (a Cq K KA KN : ℝ) :
    finR a Cq K KA KN = 10 ^ 14 * (1 + KA) * (1 + KN) ^ 2 * (1 + Cq) * (1 + K) * (a + 1) ^ 65 := rfl

/-- **The conversion of the sizes** `R = Wb⁶⁵` into polynomial bounds with the single constant
`K_d = 23534W⁴`. -/
lemma amp_sizes_conv {R W b μ Pd X u0 : ℝ} {A1 A2 A3 A4 : ℝ → ℝ}
    (hR : R = W * b ^ 65) (hW1 : 1 ≤ W) (hb : 0 ≤ b) (hμ : 0 ≤ μ) (hP : 0 ≤ Pd) (hX : 0 ≤ X)
    (p1 : ∀ x ∈ Icc 0 X, A1 x ≤ 10 * R ^ 2 * μ)
    (p2 : ∀ x, X < x → A2 x ≤ 23534 * R ^ 4 * (μ * Pd) * (1 + x))
    (p3 : ∀ x ∈ Icc 0 X, A3 x ≤ 9648 * R ^ 4 * (μ * Pd))
    (p4 : ∀ x ≥ X, A4 x ≤ 2052 * R ^ 4 * (μ * Pd) * (1 + x))
    (p5 : u0 ≤ R) :
    (∀ x ∈ Icc 0 X, A1 x ≤ 23534 * W ^ 4 * b ^ 130 * μ) ∧
    (∀ x, X < x → A2 x ≤ 23534 * W ^ 4 * b ^ 260 * (μ * Pd) * (1 + x)) ∧
    (∀ x ∈ Icc 0 X, A3 x ≤ 23534 * W ^ 4 * b ^ 260 * (μ * Pd)) ∧
    (∀ x ≥ X, A4 x ≤ 23534 * W ^ 4 * b ^ 260 * (μ * Pd) * (1 + x)) ∧
    u0 ≤ 23534 * W ^ 4 * b ^ 65 := by
  have hW0 : 0 ≤ W := by linarith
  have hR2 : R ^ 2 = W ^ 2 * b ^ 130 := by rw [hR]; ring
  have hR4 : R ^ 4 = W ^ 4 * b ^ 260 := by rw [hR]; ring
  have hW4 : 0 ≤ W ^ 4 := pow_nonneg hW0 4
  have hWW : W ^ 2 ≤ W ^ 4 := pow_le_pow_right₀ hW1 (by norm_num)
  have hW14 : W ≤ W ^ 4 := by
    calc W = W ^ 1 := (pow_one W).symm
      _ ≤ W ^ 4 := pow_le_pow_right₀ hW1 (by norm_num)
  have hμP : 0 ≤ μ * Pd := mul_nonneg hμ hP
  have hB : 0 ≤ W ^ 4 * b ^ 260 * (μ * Pd) := mul_nonneg (mul_nonneg hW4 (pow_nonneg hb _)) hμP
  refine ⟨fun x hx => (p1 x hx).trans ?_, fun x hx => (p2 x hx).trans (le_of_eq ?_),
    fun x hx => (p3 x hx).trans ?_, fun x hx => (p4 x hx).trans ?_, p5.trans ?_⟩
  · rw [hR2]
    have h0 : 0 ≤ b ^ 130 * μ := mul_nonneg (pow_nonneg hb _) hμ
    have e1 : 10 * (W ^ 2 * b ^ 130) * μ = (10 * W ^ 2) * (b ^ 130 * μ) := by ring
    have e2 : 23534 * W ^ 4 * b ^ 130 * μ = (23534 * W ^ 4) * (b ^ 130 * μ) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right (by linarith) h0
  · rw [hR4]; ring
  · rw [hR4]
    have e1 : 9648 * (W ^ 4 * b ^ 260) * (μ * Pd) = 9648 * (W ^ 4 * b ^ 260 * (μ * Pd)) := by ring
    have e2 : 23534 * W ^ 4 * b ^ 260 * (μ * Pd) = 23534 * (W ^ 4 * b ^ 260 * (μ * Pd)) := by ring
    rw [e1, e2]; linarith
  · rw [hR4]
    have h1x : 0 ≤ 1 + x := by linarith [show X ≤ x from hx]
    have hB' : 0 ≤ W ^ 4 * b ^ 260 * (μ * Pd) * (1 + x) := mul_nonneg hB h1x
    have e1 : 2052 * (W ^ 4 * b ^ 260) * (μ * Pd) * (1 + x) =
        2052 * (W ^ 4 * b ^ 260 * (μ * Pd) * (1 + x)) := by ring
    have e2 : 23534 * W ^ 4 * b ^ 260 * (μ * Pd) * (1 + x) =
        23534 * (W ^ 4 * b ^ 260 * (μ * Pd) * (1 + x)) := by ring
    rw [e1, e2]; linarith
  · rw [hR]
    exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hb _)

/-- `W = 10¹⁴(1 + K_A)(1 + K_N)²(1 + C_q)(1 + K) ≥ 1`. -/
lemma finW_ge_one {Cq K KA KN : ℝ} (hCq : 0 ≤ Cq) (hK : 0 ≤ K) (hKA : 0 ≤ KA) (hKN : 0 ≤ KN) :
    1 ≤ 10 ^ 14 * (1 + KA) * (1 + KN) ^ 2 * (1 + Cq) * (1 + K) := by
  have e1 : 1 ≤ 1 + KA := by linarith
  have e2 : 1 ≤ (1 + KN) ^ 2 := one_le_pow₀ (by linarith)
  have e3 : 1 ≤ 1 + Cq := by linarith
  have e4 : 1 ≤ 1 + K := by linarith
  have e0 : (1 : ℝ) ≤ 10 ^ 14 := by norm_num
  calc (1 : ℝ) = 1 * 1 * 1 * 1 * 1 := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul e0 e1 zero_le_one (by linarith)) e2
        zero_le_one (by positivity)) e3 zero_le_one (by positivity)) e4 zero_le_one (by positivity)

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 8000000 in
/-- **Theorem `ampadjv4:theorem` for the actual amplitude row of the constructed family, pointwise**
(`(ampadjv4:coldfuel)`, `(ampadjv4:coldtemp)`, `(ampadjv4:hot)`): for every `C_q > 0` and all
`K_A, K_N` there is `K_d` such that for all large `β`, whenever `‖ψ_amp‖ ≤ K_N(a + 1)¹⁹` and
`|λ_amp| ≤ K_A(a + 1)²¹μ`, for every scale `P` satisfying `DirectHyp` (with this `C_q`), with
`x_c = x(−100 log P)`, `ψ_u = Re ψ̂_u`, `ψ_v = Re ψ̂_v`, `J_u = ψ_u − ψ_u(0)h⁻¹f/f(0)`:
`m|J_u| ≤ K_d(a + 1)¹³⁰μ` and `|ψ_v| ≤ K_d(a + 1)²⁶⁰μP` on `[0, x_c]`,
`|J_u|, |ψ_v| ≤ K_d(a + 1)²⁶⁰μP(1 + x)` beyond `x_c`, and `|ψ_u(0)| ≤ K_d(a + 1)⁶⁵`. -/
theorem amp_pointwise_family (hF : ColdFamily K K') {ν N₀ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    {Cq : ℝ} (hCq : 0 < Cq) (KA KN : ℝ) :
    ∃ Kd : ℝ, 0 ≤ Kd ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∀ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile) (lamA : ℝ)
        (φ : (ouDomain ha).prod (ouDomain ha))
        (ψ : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ) (wu wv : ouDomain ha),
      AmpRowData K K' ν N₀ β hν1 hν2 ha P lamA φ ψ wu wv →
      ‖ψ‖ ≤ KN * ((mZero K K' β ν).2.2.2.1 + 1) ^ 19 →
      |lamA| ≤ KA * ((mZero K K' β ν).2.2.2.1 + 1) ^ 21 * famMu K K' ν β →
      ∀ Pd : ℝ, DirectHyp (mZero K K' β ν).2.2.2.1 ν (famMu K K' ν β) Pd innerC0 Cq
          (profE K K' β ν (mZero K K' β ν))
          (fun x => profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0))
          (asmF K K' β ν (mZero K K' β ν)) (asmF' K K' β ν (mZero K K' β ν)) →
        (∀ x ∈ Icc 0 (stripX Pd (-(100 * log Pd))),
          gw (mZero K K' β ν).2.2.2.1 x *
            |(ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re -
              (ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) 0).re *
                (asmF K K' β ν (mZero K K' β ν) x / asmF K K' β ν (mZero K K' β ν) 0) /
                  hRat (mZero K K' β ν).2.2.2.1 ν x| ≤
            Kd * ((mZero K K' β ν).2.2.2.1 + 1) ^ 130 * famMu K K' ν β) ∧
        (∀ x, stripX Pd (-(100 * log Pd)) < x →
          |(ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re -
              (ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) 0).re *
                (asmF K K' β ν (mZero K K' β ν) x / asmF K K' β ν (mZero K K' β ν) 0) /
                  hRat (mZero K K' β ν).2.2.2.1 ν x| ≤
            Kd * ((mZero K K' β ν).2.2.2.1 + 1) ^ 260 * (famMu K K' ν β * Pd) * (1 + x)) ∧
        (∀ x ∈ Icc 0 (stripX Pd (-(100 * log Pd))),
          |(ouRep ha (wv : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re| ≤
            Kd * ((mZero K K' β ν).2.2.2.1 + 1) ^ 260 * (famMu K K' ν β * Pd)) ∧
        (∀ x ≥ stripX Pd (-(100 * log Pd)),
          |(ouRep ha (wv : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re| ≤
            Kd * ((mZero K K' β ν).2.2.2.1 + 1) ^ 260 * (famMu K K' ν β * Pd) * (1 + x)) ∧
        |(ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) 0).re| ≤
          Kd * ((mZero K K' β ν).2.2.2.1 + 1) ^ 65 := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have hL : 0 < (ν⁻¹ - 1) / 3 := by
    have h1 : 1 < ν⁻¹ := (one_lt_inv₀ hν0).2 hν2
    have h2 : 0 < ν⁻¹ - 1 := sub_pos.2 h1
    positivity
  obtain ⟨βG, hG⟩ := rowGrowth_of_data hF (N₀ := N₀) hν1 hν2
  obtain ⟨Ksv, hKsv0, hKsv⟩ := strip_variation (ηh := 20) (by norm_num)
  obtain ⟨KA', hKA'0, hKA'⟩ : ∃ x : ℝ, 0 ≤ x ∧ KA ≤ x :=
    ⟨max KA 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨KN', hKN'0, hKN'⟩ : ∃ x : ℝ, 0 ≤ x ∧ KN ≤ x :=
    ⟨max KN 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨a₀, ha₀⟩ := Filter.eventually_atTop.1
    ((eventually_poly_le_exp (10 ^ 40 * (1 + KA') * (1 + Cq)) (1 / 3) 30 (by norm_num)).and
      ((eventually_poly_le_exp (clDbig Ksv Cq) (1 / 3) 12 (by norm_num)).and
        (eventually_poly_le_exp (4.8 * 10 ^ 7 * (1 + KA')) ((ν⁻¹ - 1) / 3) 27 hL)))
  obtain ⟨βA, hAβ⟩ := Filter.eventually_atTop.1
    ((famA_tendsto_atTop hF ⟨hν1, hν2.le⟩).eventually_ge_atTop (max a₀ (2 + 400 / (ν⁻¹ - 1))))
  have hW1 := finW_ge_one hCq.le hKsv0 hKA'0 hKN'0
  refine ⟨23534 * (10 ^ 14 * (1 + KA') * (1 + KN') ^ 2 * (1 + Cq) * (1 + Ksv)) ^ 4,
    mul_nonneg (by norm_num) (pow_nonneg (by linarith) 4), max βG (max βA 1), ?_⟩
  intro β hβ ha P lamA φ ψ wu wv D hψ hlam Ps H
  have hβG : βG ≤ β := le_trans (le_max_left _ _) hβ
  have hβA : βA ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
  have G := hG β hβG ha P lamA φ ψ wu wv D
  have hAa : max a₀ (2 + 400 / (ν⁻¹ - 1)) ≤ (mZero K K' β ν).2.2.2.1 := hAβ β hβA
  have ha₀a : a₀ ≤ (mZero K K' β ν).2.2.2.1 := le_trans (le_max_left _ _) hAa
  have haν : 2 + 400 / (ν⁻¹ - 1) ≤ (mZero K K' β ν).2.2.2.1 := le_trans (le_max_right _ _) hAa
  obtain ⟨e1, e2, e3⟩ := ha₀ _ ha₀a
  obtain ⟨hPbig, hPD⟩ := fin_thresholds H.hPa.1 e1 e2
  have hP0 : 0 < Ps := lt_of_lt_of_le (exp_pos _) H.hPa.1
  have hμ0 : 0 < famMu K K' ν β := lt_of_lt_of_le (by positivity) H.hμ.1
  have hA0 : 0 ≤ (mZero K K' β ν).2.2.2.1 + 1 := (add_pos ha one_pos).le
  have FH : FinHyp (mZero K K' β ν).2.2.2.1 ν (famMu K K' ν β) Ps Cq Ksv KA' KN' lamA ‖ψ‖ :=
    { ha := H.ha, hν1 := hν1, hν2 := hν2, hPa := H.hPa, hm1 := H.hm1, hμ := H.hμ,
      hCq := hCq.le, hK := hKsv0, hKA := hKA'0, hKN := hKN'0,
      hlam := scale_le3 hlam hKA' (pow_nonneg hA0 _) hμ0.le,
      hNp0 := norm_nonneg _, hNp := scale_le2 hψ hKN' (pow_nonneg hA0 _),
      hPbig := hPbig, hPD := hPD }
  have R : RowODE (mZero K K' β ν).2.2.2.1 ν lamA (famMu K K' ν β)
      (profE K K' β ν (mZero K K' β ν))
      (fun x => profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0))
      (fun x => (ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re)
      (fun x => (ouRepD ha wu x).re)
      (fun x => (ouRep ha (wv : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re)
      (fun x => (ouRepD ha wv x).re) := by
    have R0 := rowODE_of_data D
    have hPF' : P.F = fun x =>
        profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0) :=
      funext D.hPF
    rw [D.hPE, D.hPμ, hPF'] at R0
    exact R0
  obtain ⟨hIu, hu⟩ := re_sq_integral_le ha wu
  obtain ⟨hIv, hv⟩ := re_sq_integral_le ha wv
  obtain ⟨hnu, hnv⟩ := density_norm_le ψ _ _ D.hrep
  have hu2 := hu.trans (pow_le_pow_left₀ (norm_nonneg _) hnu 2)
  have hv2 := hv.trans (pow_le_pow_left₀ (norm_nonneg _) hnv 2)
  obtain ⟨p1, p2, p3, p4, p5⟩ := actual_decomp_pointwise R H G FH hIu hu2 hIv hv2 hKsv e3 haν
  have hX0 := (xi_minus_facts H).1
  exact amp_sizes_conv (finR_eq _ _ _ _ _) hW1 hA0 hμ0.le hP0.le hX0 p1 p2 p3 p4 p5

/-- **Existence form** of `amp_pointwise_family`: with the constant `C_q` of `directHyp_family`,
for all large `β` the bounds hold at a scale `P` satisfying `DirectHyp`. -/
theorem amp_pointwise_family_exists (hF : ColdFamily K K') {ν N₀ : ℝ} (hν1 : 1 / 2 ≤ ν)
    (hν2 : ν < 1) (KA KN : ℝ) :
    ∃ Cq : ℝ, 0 < Cq ∧ ∃ Kd : ℝ, 0 ≤ Kd ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∀ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile) (lamA : ℝ)
        (φ : (ouDomain ha).prod (ouDomain ha))
        (ψ : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ) (wu wv : ouDomain ha),
      AmpRowData K K' ν N₀ β hν1 hν2 ha P lamA φ ψ wu wv →
      ‖ψ‖ ≤ KN * ((mZero K K' β ν).2.2.2.1 + 1) ^ 19 →
      |lamA| ≤ KA * ((mZero K K' β ν).2.2.2.1 + 1) ^ 21 * famMu K K' ν β →
      ∃ Pd : ℝ, DirectHyp (mZero K K' β ν).2.2.2.1 ν (famMu K K' ν β) Pd innerC0 Cq
          (profE K K' β ν (mZero K K' β ν))
          (fun x => profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0))
          (asmF K K' β ν (mZero K K' β ν)) (asmF' K K' β ν (mZero K K' β ν)) ∧
        (∀ x ∈ Icc 0 (stripX Pd (-(100 * log Pd))),
          gw (mZero K K' β ν).2.2.2.1 x *
            |(ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re -
              (ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) 0).re *
                (asmF K K' β ν (mZero K K' β ν) x / asmF K K' β ν (mZero K K' β ν) 0) /
                  hRat (mZero K K' β ν).2.2.2.1 ν x| ≤
            Kd * ((mZero K K' β ν).2.2.2.1 + 1) ^ 130 * famMu K K' ν β) ∧
        (∀ x, stripX Pd (-(100 * log Pd)) < x →
          |(ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re -
              (ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) 0).re *
                (asmF K K' β ν (mZero K K' β ν) x / asmF K K' β ν (mZero K K' β ν) 0) /
                  hRat (mZero K K' β ν).2.2.2.1 ν x| ≤
            Kd * ((mZero K K' β ν).2.2.2.1 + 1) ^ 260 * (famMu K K' ν β * Pd) * (1 + x)) ∧
        (∀ x ∈ Icc 0 (stripX Pd (-(100 * log Pd))),
          |(ouRep ha (wv : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re| ≤
            Kd * ((mZero K K' β ν).2.2.2.1 + 1) ^ 260 * (famMu K K' ν β * Pd)) ∧
        (∀ x ≥ stripX Pd (-(100 * log Pd)),
          |(ouRep ha (wv : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re| ≤
            Kd * ((mZero K K' β ν).2.2.2.1 + 1) ^ 260 * (famMu K K' ν β * Pd) * (1 + x)) ∧
        |(ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) 0).re| ≤
          Kd * ((mZero K K' β ν).2.2.2.1 + 1) ^ 65 := by
  obtain ⟨Cq, hCq, βH, hH⟩ := directHyp_family hF
  obtain ⟨Kd, hKd, β₀, h⟩ := amp_pointwise_family hF (N₀ := N₀) hν1 hν2 hCq KA KN
  refine ⟨Cq, hCq, Kd, hKd, max β₀ βH, fun β hβ ha P lamA φ ψ wu wv D hψ hlam => ?_⟩
  obtain ⟨Pd, H⟩ := hH β (le_trans (le_max_right _ _) hβ) ν hν1 hν2
  exact ⟨Pd, H, h β (le_trans (le_max_left _ _) hβ) ha P lamA φ ψ wu wv D hψ hlam Pd H⟩

end ThermoBlowup
