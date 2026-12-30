/-
Copyright (c) 2026. All rights reserved.

**Theorem `ampadjv4:theorem` for the constructed family** (the actual amplitude-adjoint
decomposition) — the proof of `AmpAdjDecomp`.

For the actual amplitude row (`AmpRowData`) with `‖ψ‖ ≤ K_N(a+1)¹⁹` and
`|λ_amp| ≤ K_A(a+1)²¹μ`, and every `h₀ = m_ν/m · f/(βν)` (the paper's `H₀` up to the factor
`f(0)/(βν)`), there are `c` and a bounded functional `J` with `ψ = c⟨h₀, ·₁⟩ + J` and
`‖J‖ ≤ K_d(a+1)^{325}μP_*(a)`. The constant is
`K_d = 37335√M₂·10⁷⁰((1 + K_A)(1 + K_N)²(1 + C_q)(1 + K))⁵`.

The proof combines the direct inputs (`actual_direct_inputs`, i.e. Theorem `directv4:thm:B`(c)
for the actual row), the cold fuel/temperature and hot bounds (`actual_ampadj_bounds`), the
size of the constants (`FinHyp.final_sizes`) and the smallness conditions for large profiles
(`coef_conditions`), all discharged for `β ≥ β₀` through `a = a(β) → ∞`.
-/
import ThermoBlowup.ActualB21

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

section Helpers

variable {a ν μ P Cq K KA KN lam Np : ℝ}

/-- `|λ|e^{a/2} ≤ ¼` once `4.8·10⁷(1 + K_A)(a+1)²⁷ ≤ e^{(L-1)a/3}`. -/
lemma FinHyp.smallT (h : FinHyp a ν μ P Cq K KA KN lam Np)
    (hev : 4.8 * 10 ^ 7 * (1 + KA) * (a + 1) ^ 27 ≤ exp ((ν⁻¹ - 1) / 3 * a)) :
    |lam| * expSq (a * 1 / 2) 1 ≤ 1 / 4 := by
  have hP0 := h.P0
  have hμ0 := h.μ0
  have hL1 := h.L1
  have hA := h.A1
  have ha0 := h.a0
  obtain ⟨he2, -⟩ := h.exp_bounds
  have hex : expSq (a * 1 / 2) 1 = exp (a / 2) := by unfold expSq; congr 1; ring
  rw [hex]
  -- `μP ≤ 10⁵a⁶P^{1-L}`
  have hμ := h.hμ.2
  have hPL : P ^ (-(1 / ν)) * P = P ^ (1 - ν⁻¹) := by
    rw [show (1 : ℝ) - ν⁻¹ = -(1 / ν) + 1 by rw [one_div]; ring, Real.rpow_add_one hP0.ne']
  have hdecay : P ^ (1 - ν⁻¹) ≤ exp (-((ν⁻¹ - 1) / 3 * a)) := by
    have h1 : P ^ (1 - ν⁻¹) ≤ exp (a / 3) ^ (1 - ν⁻¹) :=
      Real.rpow_le_rpow_of_nonpos (exp_pos _) h.hPa.1 (by linarith)
    have h2 : exp (a / 3) ^ (1 - ν⁻¹) = exp (-((ν⁻¹ - 1) / 3 * a)) := by
      rw [← Real.exp_mul]; congr 1; ring
    linarith
  have k1 : |lam| ≤ KA * (a + 1) ^ 21 * μ := h.hlam
  have k2 : |lam| * exp (a / 2) ≤ KA * (a + 1) ^ 21 * μ * (120 * P) :=
    mul_le_mul k1 he2 (exp_pos _).le (by have := h.hKA; positivity)
  have k3 : KA * (a + 1) ^ 21 * μ * (120 * P) ≤
      KA * (a + 1) ^ 21 * (10 ^ 5 * a ^ 6 * P ^ (-(1 / ν))) * (120 * P) := by
    have := h.hKA; gcongr
  have k4 : KA * (a + 1) ^ 21 * (10 ^ 5 * a ^ 6 * P ^ (-(1 / ν))) * (120 * P) =
      1.2 * 10 ^ 7 * KA * (a + 1) ^ 21 * a ^ 6 * (P ^ (-(1 / ν)) * P) := by ring
  have k5 : 1.2 * 10 ^ 7 * KA * (a + 1) ^ 21 * a ^ 6 ≤ 1.2 * 10 ^ 7 * (1 + KA) * (a + 1) ^ 27 := by
    have ha6 : a ^ 6 ≤ (a + 1) ^ 6 := pow_le_pow_left₀ ha0.le (by linarith) 6
    have := h.hKA
    calc 1.2 * 10 ^ 7 * KA * (a + 1) ^ 21 * a ^ 6 ≤ 1.2 * 10 ^ 7 * (1 + KA) * (a + 1) ^ 21 *
          (a + 1) ^ 6 := by gcongr; linarith
      _ = 1.2 * 10 ^ 7 * (1 + KA) * (a + 1) ^ 27 := by ring
  rw [hPL] at k4
  have k6 : 1.2 * 10 ^ 7 * (1 + KA) * (a + 1) ^ 27 * exp (-((ν⁻¹ - 1) / 3 * a)) ≤ 1 / 4 := by
    have e : exp (-((ν⁻¹ - 1) / 3 * a)) * exp ((ν⁻¹ - 1) / 3 * a) = 1 := by
      rw [← exp_add]; simp
    have hpos := exp_pos ((ν⁻¹ - 1) / 3 * a)
    have hpos' := exp_pos (-((ν⁻¹ - 1) / 3 * a))
    nlinarith
  have hPLnn : 0 ≤ P ^ (1 - ν⁻¹) := Real.rpow_nonneg hP0.le _
  have k7 : 1.2 * 10 ^ 7 * KA * (a + 1) ^ 21 * a ^ 6 * P ^ (1 - ν⁻¹) ≤
      1.2 * 10 ^ 7 * (1 + KA) * (a + 1) ^ 27 * exp (-((ν⁻¹ - 1) / 3 * a)) :=
    mul_le_mul k5 hdecay hPLnn (by have := h.hKA; positivity)
  linarith

/-- The conditions on `ν` and `a` (`hcond`, …, `hcond4`). -/
lemma nu_conditions {a ν μ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (ha400 : 400 ≤ a)
    (ha : 2 + 400 / (ν⁻¹ - 1) ≤ a) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    ν⁻¹ / 16 + ν⁻¹ * μ / a ≤ (ν⁻¹ - 1) * (a / 2 - 1) ∧ |ν⁻¹ - 2| ≤ a * (ν⁻¹ - 1) ∧
      ν⁻¹ ≤ a ^ 2 * (ν⁻¹ - 1) ∧ 20 + 5 * |ν⁻¹ - 2| * a ≤ a ^ 2 * (ν⁻¹ - 1) / 8 := by
  have hν0 : 0 < ν := by linarith
  have hL1 : 1 < ν⁻¹ := by rw [lt_inv_comm₀ one_pos hν0, inv_one]; exact hν2
  have hL2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith
  have hd : 0 < ν⁻¹ - 1 := by linarith
  have ha0 : 0 < a := by linarith
  -- `a(L-1) ≥ 400`
  have h402 : 400 + 2 * (ν⁻¹ - 1) ≤ a * (ν⁻¹ - 1) := by
    have h1 : 400 / (ν⁻¹ - 1) ≤ a - 2 := by linarith
    rw [div_le_iff₀ hd] at h1; linarith
  have h400 : 400 ≤ a * (ν⁻¹ - 1) := by linarith
  have habs : |ν⁻¹ - 2| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : ν⁻¹ / 16 ≤ 1 / 8 := by linarith
    have h2 : ν⁻¹ * μ / a ≤ 2 / 400 := by
      rw [div_le_div_iff₀ ha0 (by norm_num)]
      have : ν⁻¹ * μ ≤ 2 := by nlinarith
      nlinarith
    have h3 : 200 ≤ (ν⁻¹ - 1) * (a / 2 - 1) := by
      have : (ν⁻¹ - 1) * (a / 2 - 1) = a * (ν⁻¹ - 1) / 2 - (ν⁻¹ - 1) := by ring
      rw [this]; linarith
    linarith
  · linarith
  · have : a ^ 2 * (ν⁻¹ - 1) = a * (a * (ν⁻¹ - 1)) := by ring
    rw [this]; nlinarith
  · have : a ^ 2 * (ν⁻¹ - 1) / 8 = a * (a * (ν⁻¹ - 1)) / 8 := by ring
    rw [this]
    have h1 : 5 * |ν⁻¹ - 2| * a ≤ 5 * a := by nlinarith [abs_nonneg (ν⁻¹ - 2)]
    have h2 : a * 400 / 8 ≤ a * (a * (ν⁻¹ - 1)) / 8 := by
      apply div_le_div_of_nonneg_right _ (by norm_num); nlinarith
    linarith

/-- `‖x‖ ≤ T` from `‖x‖² ≤ T²`, `T ≥ 0`. -/
lemma norm_le_of_sq {E : Type*} [NormedAddCommGroup E] {x : E} {T : ℝ} (hT : 0 ≤ T)
    (h : ‖x‖ ^ 2 ≤ T ^ 2) : ‖x‖ ≤ T :=
  (pow_le_pow_iff_left₀ (norm_nonneg x) hT (by norm_num : (2 : ℕ) ≠ 0)).mp h

end Helpers

end ThermoBlowup


namespace ThermoBlowup

section Core

variable {a ν μ P Cq K KA KN lam Np : ℝ}

/-- The elementary consequences of `FinHyp`: `C₀μ ≤ 1` (`C₀ = 1 + K_AA²¹`), `|λ| ≤ 1`,
`|λ| ≤ a/16`, `|λ - μ| ≤ C₀μ` and `E_c + μ ≤ a/2`. -/
lemma FinHyp.misc (h : FinHyp a ν μ P Cq K KA KN lam Np) :
    (1 + KA * (a + 1) ^ 21) * μ ≤ 1 ∧ |lam| ≤ 1 ∧ |lam| ≤ a / 16 ∧
      |lam - μ| ≤ (1 + KA * (a + 1) ^ 21) * μ ∧
      Cq * P ^ 2 * exp (-(100 * log P)) + μ ≤ a / 2 := by
  have hμ0 := h.μ0
  have hP0 := h.P0
  have hA1 := h.A1
  have hKA := h.hKA
  have hCq := h.hCq
  have hC₀ : 1 + KA * (a + 1) ^ 21 ≤ (1 + KA) * (a + 1) ^ 21 := by
    have : 1 ≤ (a + 1) ^ 21 := one_le_pow₀ hA1
    have e : (1 + KA) * (a + 1) ^ 21 = (a + 1) ^ 21 + KA * (a + 1) ^ 21 := by ring
    linarith
  have hC₀μ : (1 + KA * (a + 1) ^ 21) * μ ≤ 1 := by
    have h1 := h.μ_le
    have k2 : a ^ 6 ≤ (a + 1) ^ 6 := pow_le_pow_left₀ h.a0.le (by linarith) 6
    have k3 : μ ≤ 10 ^ 5 * (a + 1) ^ 6 / P :=
      h1.trans (div_le_div_of_nonneg_right (by gcongr) hP0.le)
    have k4 : (1 + KA * (a + 1) ^ 21) * μ ≤ (1 + KA) * (a + 1) ^ 21 * (10 ^ 5 * (a + 1) ^ 6 / P) :=
      mul_le_mul hC₀ k3 hμ0.le (by positivity)
    have k5 : (1 + KA) * (a + 1) ^ 21 * (10 ^ 5 * (a + 1) ^ 6 / P) =
        10 ^ 5 * (1 + KA) * (a + 1) ^ 27 / P := by ring
    have k6 : 10 ^ 5 * (1 + KA) * (a + 1) ^ 27 ≤ P := by
      have h4 : (a + 1) ^ 27 ≤ (a + 1) ^ 30 := pow_le_pow_right₀ hA1 (by norm_num)
      have h5 : 10 ^ 5 * (1 + KA) ≤ 10 ^ 40 * (1 + KA) * (1 + Cq) := by
        have h6 : (0 : ℝ) ≤ 10 ^ 5 * (1 + KA) := by positivity
        have h7 : 10 ^ 5 * (1 + KA) ≤ 10 ^ 40 * (1 + KA) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by linarith)
        have h8 : 10 ^ 40 * (1 + KA) ≤ 10 ^ 40 * (1 + KA) * (1 + Cq) :=
          le_mul_of_one_le_right (by positivity) (by linarith)
        linarith
      have h9 := mul_le_mul h5 h4 (by positivity) (by positivity)
      linarith [h.hPbig]
    have k7 : 10 ^ 5 * (1 + KA) * (a + 1) ^ 27 / P ≤ 1 := by rw [div_le_one hP0]; exact k6
    linarith
  have hlam1 : |lam| ≤ 1 := by
    have h1 := h.hlam
    have h2 : KA * (a + 1) ^ 21 * μ ≤ (1 + KA * (a + 1) ^ 21) * μ :=
      mul_le_mul_of_nonneg_right (by linarith) hμ0.le
    linarith
  refine ⟨hC₀μ, hlam1, by linarith [h.ha], ?_, ?_⟩
  · calc |lam - μ| ≤ |lam| + |μ| := abs_sub _ _
      _ ≤ KA * (a + 1) ^ 21 * μ + μ := by rw [abs_of_pos hμ0]; linarith [h.hlam]
      _ = (1 + KA * (a + 1) ^ 21) * μ := by ring
  · have h1 := h.Ec_le
    have hμ1 := h.μ1
    have h2 : Cq * μ / P ^ 90 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have h3 : Cq * μ ≤ Cq := mul_le_of_le_one_right hCq hμ1
      have h4 : Cq ≤ P := by
        have hA30 : 1 ≤ (a + 1) ^ 30 := one_le_pow₀ hA1
        have h6 : Cq ≤ 10 ^ 40 * (1 + KA) * (1 + Cq) := by
          have : 1 ≤ 10 ^ 40 * (1 + KA) := by nlinarith
          nlinarith
        have h8 : 10 ^ 40 * (1 + KA) * (1 + Cq) ≤ 10 ^ 40 * (1 + KA) * (1 + Cq) * (a + 1) ^ 30 :=
          le_mul_of_one_le_right (by positivity) hA30
        linarith [h.hPbig]
      have h5 : P ≤ P ^ 90 := by
        calc P = P ^ 1 := (pow_one P).symm
          _ ≤ P ^ 90 := pow_le_pow_right₀ (by linarith [h.P1]) (by norm_num)
      linarith
    linarith [h.ha]

/-- `C₂ ≤ 1` from `c_ΣC₂ + θ_v ≤ ½`. -/
lemma C2_le_one (hr : Regime a ν P) {K lam : ℝ} (hK : 0 ≤ K)
    (hθv : clCsg a ν P * clC2 a ν P K lam + clThv a ν P lam ≤ 1 / 2) :
    0 ≤ clC2 a ν P K lam ∧ clC2 a ν P K lam ≤ 1 := by
  have hP0 := hr.P0
  have hν0 : 0 < ν := by linarith [hr.hν1]
  have hC20 : 0 ≤ clC2 a ν P K lam := by
    unfold clC2
    have := clKap_nonneg (P := P) hK
    have := clγ₁_nonneg hr.a0 hr.hν1 hr.hν2 hr.P1
    have := clγ₂_nonneg (lam := lam) hr.a0 hr.hν1 hr.hν2 hr.P1
    positivity
  refine ⟨hC20, ?_⟩
  have hcs : 1 ≤ clCsg a ν P := by
    unfold clCsg
    have := clRho_nonneg hν0.le hP0.le
    have : 0 ≤ clTau P / (2 * a) := by unfold clTau; have := hr.a0; positivity
    have : 0 ≤ 12 * clSt P ^ 2 * P ^ 2 := by positivity
    linarith
  have hth : 0 ≤ clThv a ν P lam := by
    unfold clThv
    have := clRho_nonneg hν0.le hP0.le
    have : 0 ≤ clTau P := by unfold clTau; positivity
    have := hr.a0
    positivity
  have h1 : clC2 a ν P K lam ≤ clCsg a ν P * clC2 a ν P K lam := le_mul_of_one_le_left hC20 hcs
  linarith

end Core

section LpDecomp

variable {a : ℝ}

/-- **The `L²` assembly of the decomposition**: if the fuel remainder
`J_u = ψ_u - ψ_u(0)h^{-1}f/f(0)` and the temperature row have `∫mJ_u² ≤ T₁²`, `∫mψ_v² ≤ T₂²`,
then `ψ = c⟨h₀, ·₁⟩ + J` with `‖J‖ ≤ T₁ + T₂`, for `h₀ = (m_ν/m)f/(βν)`. -/
theorem lp_decomp (ha : 0 < a) {ν β : ℝ} (hν : ν ≠ 0) (hβ : β ≠ 0) {f : ℝ → ℝ} (hf0 : f 0 ≠ 0)
    (wu wv : ouDomain ha)
    (ψ : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ] ℂ)
    (hrep : ∀ g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a),
      ψ g = inner ℂ (wu : Lp ℂ 2 (ouMeasure a)) g.1 + inner ℂ (wv : Lp ℂ 2 (ouMeasure a)) g.2)
    (hwu : star (wu : Lp ℂ 2 (ouMeasure a)) = wu) (hwv : star (wv : Lp ℂ 2 (ouMeasure a)) = wv)
    (h₀ : Lp ℂ 2 (ouMeasure a))
    (hh₀ : (h₀ : ℝ → ℂ) =ᵐ[ouMeasure a]
      (fun x => ((gw (a / ν) x / gw a x * (f x / (β * ν)) : ℝ) : ℂ)))
    {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    (hU : ∫ x in Ioi 0, gw a x * ((ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re -
      (ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) 0).re * (f x / f 0) / hRat a ν x) ^ 2 ≤ T₁ ^ 2)
    (hV : ∫ x in Ioi 0, gw a x * (ouRep ha (wv : Lp ℂ 2 (ouMeasure a)) x).re ^ 2 ≤ T₂ ^ 2) :
    ∃ (c : ℂ) (J : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ] ℂ),
      (∀ g, ψ g = c * inner ℂ h₀ g.1 + J g) ∧ ‖J‖ ≤ T₁ + T₂ := by
  set u0 := (ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) 0).re with hu0
  set c₀ := u0 * (β * ν) / f 0 with hc₀
  obtain ⟨J, hJ, hJn⟩ := decomp_clm ψ (wu : Lp ℂ 2 (ouMeasure a)) wv h₀ c₀ hrep
  refine ⟨(c₀ : ℂ), J, hJ, hJn.trans (add_le_add ?_ ?_)⟩
  · -- the fuel remainder
    have hrepu := real_rep ha wu hwu
    have hp : (((wu : Lp ℂ 2 (ouMeasure a)) - (c₀ : ℂ) • h₀ : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ)
        =ᵐ[ouMeasure a] fun x => (((ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re -
          c₀ * (gw (a / ν) x / gw a x * (f x / (β * ν))) : ℝ) : ℂ) := by
      filter_upwards [Lp.coeFn_sub (wu : Lp ℂ 2 (ouMeasure a)) ((c₀ : ℂ) • h₀),
        Lp.coeFn_smul (c₀ : ℂ) h₀, hrepu, hh₀] with x h1 h2 h3 h4
      rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, h4, smul_eq_mul]
      push_cast; ring
    have hn := norm_sq_of_real_rep _ hp
    have hfun : ∀ x, c₀ * (gw (a / ν) x / gw a x * (f x / (β * ν))) =
        u0 * (f x / f 0) / hRat a ν x := by
      intro x
      have e1 : gw a x = gw (a * ν⁻¹) x * hRat a ν x := gw_eq_mul_hRat a ν x
      have e2 : a / ν = a * ν⁻¹ := div_eq_mul_inv a ν
      have hg := gw_pos (a * ν⁻¹) x
      have hg' : gw (a / ν) x ≠ 0 := (gw_pos _ x).ne'
      have hh := hRat_pos a ν x
      rw [hc₀, e1, e2]
      field_simp
    simp only [hfun] at hn
    apply norm_le_of_sq hT₁
    rw [hn]; exact hU
  · -- the temperature row
    have hrepv := real_rep ha wv hwv
    have hn := norm_sq_of_real_rep _ hrepv
    apply norm_le_of_sq hT₂
    rw [hn]; exact hV

end LpDecomp

end ThermoBlowup

namespace ThermoBlowup

section CoreThm

variable {a ν lam μ P Cq K KA KN Np : ℝ} {E F f f' u u' v v' : ℝ → ℝ}

set_option maxHeartbeats 4000000 in
/-- **The decomposition estimates for the actual row** (all conditions discharged from
`FinHyp` and the two thresholds in `a`). -/
theorem actual_decomp_core (R : RowODE a ν lam μ E F u u' v v')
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
    (∫ x in Ioi 0, gw a x * (u x - u 0 * (f x / f 0) / hRat a ν x) ^ 2 ≤
      (23535 * finR a Cq K KA KN ^ 4 * (μ * P) * √clM2) ^ 2) ∧
    (∫ x in Ioi 0, gw a x * v x ^ 2 ≤ (13800 * finR a Cq K KA KN ^ 4 * (μ * P) * √clM2) ^ 2) := by
  have hreg := FH.regime
  obtain ⟨hC₀μ, hlam1, hlama, hℓ, hΘ⟩ := FH.misc
  obtain ⟨hα₁, hα23, hθ, hθv, hc, hCV, has, hP5, hPa, hfsmall, -⟩ :=
    coef_conditions hreg FH.hK FH.hCq hlam1 FH.hPD
  obtain ⟨hcond, hcond2, hcond3, hcond4⟩ :=
    nu_conditions FH.hν1 FH.hν2 FH.ha haν FH.μ0.le FH.μ1
  have hsmallT := FH.smallT hev3
  obtain ⟨hC20, hC2⟩ := C2_le_one hreg FH.hK hθv
  have hC₀0 : 0 ≤ 1 + KA * (a + 1) ^ 21 := by have := FH.hKA; have := FH.A1; positivity
  obtain ⟨hBU, hBV⟩ := actual_ampadj_bounds R H G FH.hNp0 hu hu2 hv hv2 FH.hK hK hC₀0 hℓ hC₀μ
    hlama FH.μ1 hcond hcond2 hcond3 hcond4 hfsmall hc hCV has hP5 hPa hα₁ hθ hα23 hθv hΘ hsmallT
  obtain ⟨hBUs, hBVs⟩ := FH.final_sizes hC2 hC20
  have hM := clM2_nonneg
  have hsq : ∀ T : ℝ, T ^ 2 * clM2 = (T * √clM2) ^ 2 := fun T => by
    rw [mul_pow, Real.sq_sqrt hM]
  constructor
  · calc _ ≤ clBU a ν P Cq lam μ (1 + KA * (a + 1) ^ 21) Np K * clM2 := hBU
      _ ≤ (23535 * finR a Cq K KA KN ^ 4 * (μ * P)) ^ 2 * clM2 :=
          mul_le_mul_of_nonneg_right hBUs hM
      _ = _ := hsq _
  · calc _ ≤ clBV a ν P Cq lam μ (1 + KA * (a + 1) ^ 21) Np K * clM2 := hBV
      _ ≤ (13800 * finR a Cq K KA KN ^ 4 * (μ * P)) ^ 2 * clM2 :=
          mul_le_mul_of_nonneg_right hBVs hM
      _ = _ := hsq _

lemma pow5_aux (x y z w B : ℝ) :
    (10 ^ 14 * x * y ^ 2 * z * w * B ^ 65) ^ 5 = 10 ^ 70 * (x * y ^ 2 * z * w) ^ 5 * B ^ 325 := by
  ring

/-- `μP ≤ R·μP_*` (from `P ≤ 120a²e^{a/2} ≤ 120a²P_*`). -/
lemma FinHyp.muP_le (FH : FinHyp a ν μ P Cq K KA KN lam Np) :
    μ * P ≤ finR a Cq K KA KN * (μ * Pstar a) := by
  obtain ⟨-, hRa, -, -, -, -, -, -⟩ := FH.R_bounds
  have hμ0 := FH.μ0
  have ha1 : 1 ≤ a := by linarith [FH.ha]
  have hPs : P ≤ 120 * a ^ 2 * Pstar a := by
    have h1 := FH.hm1.2
    have h2 := (Pstar_bounds ha1).1
    have hsa : 1 ≤ √a := by
      rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt ha1
    have h3 : exp (a / 2) ≤ Pstar a := by
      have := mul_le_mul_of_nonneg_right hsa (exp_pos (a / 2)).le
      linarith
    have h4 : P ≤ 120 * a ^ 2 * exp (a / 2) := by
      have e : P * exp (-(a / 2)) * exp (a / 2) = P := by
        rw [mul_assoc, ← exp_add]; simp
      have := mul_le_mul_of_nonneg_right h1 (exp_pos (a / 2)).le
      linarith
    calc P ≤ 120 * a ^ 2 * exp (a / 2) := h4
      _ ≤ 120 * a ^ 2 * Pstar a := mul_le_mul_of_nonneg_left h3 (by positivity)
  have h1 : 120 * a ^ 2 ≤ finR a Cq K KA KN := by have := sq_nonneg a; linarith
  have hPs0 : 0 ≤ Pstar a := le_trans (by positivity) (Pstar_bounds ha1).1
  calc μ * P ≤ μ * (120 * a ^ 2 * Pstar a) := mul_le_mul_of_nonneg_left hPs hμ0.le
    _ = 120 * a ^ 2 * (μ * Pstar a) := by ring
    _ ≤ finR a Cq K KA KN * (μ * Pstar a) := mul_le_mul_of_nonneg_right h1 (by positivity)

lemma final_constant_aux {R M μP μPs : ℝ} (hR0 : 0 ≤ R) (hM0 : 0 ≤ M) (hRP : μP ≤ R * μPs) :
    23535 * R ^ 4 * μP * M + 13800 * R ^ 4 * μP * M ≤ 37335 * M * R ^ 5 * μPs := by
  have h1 : 37335 * M * R ^ 4 * μP ≤ 37335 * M * R ^ 4 * (R * μPs) :=
    mul_le_mul_of_nonneg_left hRP (by positivity)
  have e1 : 23535 * R ^ 4 * μP * M + 13800 * R ^ 4 * μP * M = 37335 * M * R ^ 4 * μP := by ring
  have e2 : 37335 * M * R ^ 4 * (R * μPs) = 37335 * M * R ^ 5 * μPs := by ring
  rw [e1, ← e2]; exact h1

lemma assoc5 (c T W B m : ℝ) : c * (T * W * B) * m = c * T * W * B * m := by ring

/-- **The final constant**: `37335√M₂R⁴μP ≤ 37335√M₂10⁷⁰W⁵(a+1)^{325}μP_*`. -/
lemma final_constant (FH : FinHyp a ν μ P Cq K KA KN lam Np) :
    23535 * finR a Cq K KA KN ^ 4 * (μ * P) * √clM2 +
        13800 * finR a Cq K KA KN ^ 4 * (μ * P) * √clM2 ≤
      37335 * √clM2 * 10 ^ 70 * ((1 + KA) * (1 + KN) ^ 2 * (1 + Cq) * (1 + K)) ^ 5 *
        (a + 1) ^ 325 * (μ * Pstar a) := by
  obtain ⟨hR1, -, -, -, -, -, -, -⟩ := FH.R_bounds
  have hRP := FH.muP_le
  have hR0 : 0 ≤ finR a Cq K KA KN := le_trans zero_le_one hR1
  have e3 : finR a Cq K KA KN ^ 5 =
      10 ^ 70 * ((1 + KA) * (1 + KN) ^ 2 * (1 + Cq) * (1 + K)) ^ 5 * (a + 1) ^ 325 := by
    unfold finR; exact pow5_aux _ _ _ _ _
  calc _ ≤ 37335 * √clM2 * finR a Cq K KA KN ^ 5 * (μ * Pstar a) :=
        final_constant_aux hR0 (Real.sqrt_nonneg _) hRP
    _ = _ := by rw [e3]; exact assoc5 _ _ _ _ _

end CoreThm


section Pointwise

/-- **Theorem `ampadjv4:theorem` for one actual row** (with the hypotheses of `FinHyp` and
the two thresholds in `a`): `ψ = c⟨h₀, ·₁⟩ + J` with
`‖J‖ ≤ 37335√M₂10⁷⁰W⁵(a + 1)^{325}μP_*(a)`, `W = (1 + K_A)(1 + K_N)²(1 + C_q)(1 + K)`. -/
theorem actual_decomp {a : ℝ} (ha : 0 < a) {ν lam μ P Cq K KA KN β : ℝ} {E F f f' : ℝ → ℝ}
    (wu wv : ouDomain ha)
    (ψ : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ] ℂ)
    (hrep : ∀ g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a),
      ψ g = inner ℂ (wu : Lp ℂ 2 (ouMeasure a)) g.1 + inner ℂ (wv : Lp ℂ 2 (ouMeasure a)) g.2)
    (hwu : star (wu : Lp ℂ 2 (ouMeasure a)) = wu) (hwv : star (wv : Lp ℂ 2 (ouMeasure a)) = wv)
    (R : RowODE a ν lam μ E F (fun x => (ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re)
      (fun x => (ouRepD ha wu x).re) (fun x => (ouRep ha (wv : Lp ℂ 2 (ouMeasure a)) x).re)
      (fun x => (ouRepD ha wv x).re))
    (H : DirectHyp a ν μ P innerC0 Cq E F f f')
    (G : RowGrowth a ν (fun x => (ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re)
      (fun x => (ouRepD ha wu x).re) (fun x => (ouRep ha (wv : Lp ℂ 2 (ouMeasure a)) x).re)
      (fun x => (ouRepD ha wv x).re))
    (FH : FinHyp a ν μ P Cq K KA KN lam ‖ψ‖)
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
    (haν : 2 + 400 / (ν⁻¹ - 1) ≤ a) (hβ : β ≠ 0)
    (h₀ : Lp ℂ 2 (ouMeasure a))
    (hh₀ : (h₀ : ℝ → ℂ) =ᵐ[ouMeasure a]
      (fun x => ((gw (a / ν) x / gw a x * (f x / (β * ν)) : ℝ) : ℂ))) :
    ∃ (c : ℂ) (J : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ] ℂ),
      (∀ g, ψ g = c * inner ℂ h₀ g.1 + J g) ∧
      ‖J‖ ≤ 37335 * √clM2 * 10 ^ 70 * ((1 + KA) * (1 + KN) ^ 2 * (1 + Cq) * (1 + K)) ^ 5 *
        (a + 1) ^ 325 * (μ * Pstar a) := by
  obtain ⟨hIu, hu⟩ := re_sq_integral_le ha wu
  obtain ⟨hIv, hv⟩ := re_sq_integral_le ha wv
  obtain ⟨hnu, hnv⟩ := density_norm_le ψ _ _ hrep
  have hu2 := hu.trans (pow_le_pow_left₀ (norm_nonneg _) hnu 2)
  have hv2 := hv.trans (pow_le_pow_left₀ (norm_nonneg _) hnv 2)
  obtain ⟨hU, hV⟩ := actual_decomp_core R H G FH hIu hu2 hIv hv2 hK hev3 haν
  have hf0 : f 0 ≠ 0 := (H.henv 0 le_rfl).1.ne'
  have hν0 : ν ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) H.hν1)
  have hμ0 := FH.μ0
  have hP0 := FH.P0
  have hM0 : 0 ≤ √clM2 := Real.sqrt_nonneg _
  have hR0 : 0 ≤ finR a Cq K KA KN := le_trans zero_le_one FH.R_bounds.1
  have hT₁ : 0 ≤ 23535 * finR a Cq K KA KN ^ 4 * (μ * P) * √clM2 := by positivity
  have hT₂ : 0 ≤ 13800 * finR a Cq K KA KN ^ 4 * (μ * P) * √clM2 := by positivity
  obtain ⟨c, J, hJ, hJn⟩ := lp_decomp ha hν0 hβ hf0 wu wv ψ hrep hwu hwv h₀ hh₀ hT₁ hT₂ hU hV
  exact ⟨c, J, hJ, hJn.trans (final_constant FH)⟩

end Pointwise

end ThermoBlowup
