/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# Round 12 Track E — File 2: Heat-kernel bounds, uniform fuel cap, and Tonelli source budget

Provides the first half of the PDE / analytic infrastructure for Corollary `evo:terminal`
(`Need.TerminalInputs`):

1. Elementary pointwise and first-moment heat-kernel bounds:
   `heatKernel_le_inv_abs_mul_exp` (`G(t, z) ≤ |z|⁻¹ e^{-z²/(8t)}`),
   `heatKernel_le_inv_abs` (`G(t, z) ≤ |z|⁻¹`),
   `integral_abs_mul_heatKernel` (`∫ |z| G(t, z) dz = 2 √(t / π)`).
2. Uniform pin-denominator lower bound `1 / 2 ≤ pinNormDenom wPin (refP ν β) (profW' ν β)` and
   uniform fast-mode pin bound `|S.pinCoeff .fast| ≤ C_fast` for any `ProfileFamily`.
3. Uniform initial fuel cap `0 ≤ F₀ X ≤ 8 * C.Kplus` for initial data in the four-parameter
   family satisfying `(N1)–(N3)` at `s = 0` (using `pExp ρ < ν⁻¹` for the hot fuel tail), and
   global fuel cap `0 ≤ F τ X ≤ 8 * C.Kplus` on `[0, τinf) × ℝ` via `fuel_le_free_heat`.
4. Space-time source budget `∫_0^{τinf} ∫_ℝ F e^{T^ρ} ≤ ∫_ℝ F₀` via `fuel_duhamel` + Tonelli,
   global integrability `IntegrableOn S (Ioo 0 τinf ×ˢ univ)`, and vanishing tail as `a ↑ τinf`.
-/
import ThermoBlowup.FinE1

open Real Set Filter Topology MeasureTheory
open ThermoBlowup ThermoBlowup.Dyn

namespace ThermoBlowup.Dyn.Final.E

/-! ### 1. Elementary heat-kernel pointwise and first-moment bounds -/

/-- `√u * exp(-u) ≤ 1` for all `u ≥ 0`. -/
lemma sqrt_mul_exp_neg_le_one {u : ℝ} (hu : 0 ≤ u) : √u * Real.exp (-u) ≤ 1 := by
  have h1 : √u ≤ u + 1 := by
    have hsq : 0 ≤ (√u - 1) ^ 2 := sq_nonneg _
    have hs : √u ^ 2 = u := Real.sq_sqrt hu
    nlinarith only [hsq, hs]
  have h2 : u + 1 ≤ Real.exp u := Real.add_one_le_exp u
  have h3 : √u ≤ Real.exp u := h1.trans h2
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos u)]
  exact h3

/-- **Gaussian off-diagonal pointwise bound**: for all `t > 0` and `z ≠ 0`,
`heatKernel t z ≤ (1 / |z|) * exp (-z^2 / (8 * t))`. -/
lemma heatKernel_le_inv_abs_mul_exp {t z : ℝ} (ht : 0 < t) (hz : z ≠ 0) :
    heatKernel t z ≤ (1 / |z|) * Real.exp (-z ^ 2 / (8 * t)) := by
  have habs : 0 < |z| := abs_pos.mpr hz
  have hu : 0 ≤ z ^ 2 / (8 * t) := by positivity
  have hsplit : Real.exp (-z ^ 2 / (4 * t)) =
      Real.exp (-(z ^ 2 / (8 * t))) * Real.exp (-z ^ 2 / (8 * t)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hfac : (√(4 * π * t))⁻¹ = √(2 / π) / |z| * √(z ^ 2 / (8 * t)) := by
    rw [Real.sqrt_div (sq_nonneg z), Real.sqrt_sq_eq_abs, Real.sqrt_div (by norm_num)]
    have h4 : √(4 * π * t) = √π * √(4 * t) := by
      rw [show 4 * π * t = π * (4 * t) by ring, Real.sqrt_mul Real.pi_pos.le]
    have h8 : √(8 * t) = √2 * √(4 * t) := by
      rw [show 8 * t = 2 * (4 * t) by ring, Real.sqrt_mul (by norm_num)]
    rw [h4, h8]
    have hpi : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
    have h4t : 0 < √(4 * t) := Real.sqrt_pos.mpr (by positivity)
    have h2 : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
    field_simp [habs.ne', hpi.ne', h4t.ne', h2.ne']
  have h2pi : √(2 / π) ≤ 1 := by
    rw [Real.sqrt_le_one, div_le_one Real.pi_pos]
    exact Real.two_le_pi
  unfold heatKernel
  rw [hsplit, hfac]
  have h1 : √(z ^ 2 / (8 * t)) * Real.exp (-(z ^ 2 / (8 * t))) ≤ 1 := sqrt_mul_exp_neg_le_one hu
  have h2 : √(2 / π) / |z| ≤ 1 / |z| := div_le_div_of_nonneg_right h2pi habs.le
  calc √(2 / π) / |z| * √(z ^ 2 / (8 * t)) *
        (Real.exp (-(z ^ 2 / (8 * t))) * Real.exp (-z ^ 2 / (8 * t)))
      = (√(2 / π) / |z|) * (√(z ^ 2 / (8 * t)) * Real.exp (-(z ^ 2 / (8 * t)))) *
          Real.exp (-z ^ 2 / (8 * t)) := by ring
    _ ≤ (1 / |z|) * 1 * Real.exp (-z ^ 2 / (8 * t)) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact mul_le_mul h2 h1 (by positivity) (by positivity)
    _ = (1 / |z|) * Real.exp (-z ^ 2 / (8 * t)) := by rw [mul_one]

/-- Uniform off-diagonal bound: `heatKernel t z ≤ 1 / |z|` for all `t > 0` and `z ≠ 0`. -/
lemma heatKernel_le_inv_abs {t z : ℝ} (ht : 0 < t) (hz : z ≠ 0) :
    heatKernel t z ≤ 1 / |z| := by
  have h1 := heatKernel_le_inv_abs_mul_exp ht hz
  have h2 : Real.exp (-z ^ 2 / (8 * t)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg z]) (by positivity)
  have h3 : (1 / |z|) * Real.exp (-z ^ 2 / (8 * t)) ≤ (1 / |z|) * 1 :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  linarith only [h1, h3]

/-- First absolute moment of the heat kernel: `∫ |z| G(t, z) dz = 2 √(t / π)`. -/
lemma integral_abs_mul_heatKernel {t : ℝ} (ht : 0 < t) :
    ∫ z, |z| * heatKernel t z = 2 * √(t / π) := by
  have h := integral_abs_heatKernel_x ht
  have heq : (fun z => |z| * heatKernel t z) = fun z => (2 * t) * (|z| / (2 * t) * heatKernel t z) := by
    funext z; field_simp [ht.ne']
  rw [heq, integral_const_mul, h]
  have hsq : √(π * t) = √π * √t := Real.sqrt_mul Real.pi_pos.le t
  rw [hsq, Real.sqrt_div ht.le]
  have ht2 : t = √t * √t := (Real.mul_self_sqrt ht.le).symm
  have hsqt : 0 < √t := Real.sqrt_pos.mpr ht
  have hsqp : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  conv_lhs => rw [ht2]
  field_simp [hsqt.ne', hsqp.ne']
  rw [Real.sqrt_sq hsqt.le]

lemma integrable_abs_mul_heatKernel {t : ℝ} (ht : 0 < t) :
    Integrable (fun z => |z| * heatKernel t z) := by
  have heq : (fun z => |z| * heatKernel t z) = fun z => (2 * t) * (|z| / (2 * t) * heatKernel t z) := by
    funext z; field_simp [ht.ne']
  rw [heq]
  exact (integrable_abs_heatKernel_x ht).const_mul (2 * t)

/-! ### 2. Pin denominator lower bound and uniform fast `pinCoeff` bound -/

/-- `R10.pinNormDenom wPin (refP ν β) (profW' ν β) ≥ 1 / 2` for all sufficiently large `β`,
uniformly in `ν ∈ [1/2, 1]`. -/
theorem pinNormDenom_ge_half {wPin : ℝ → ℝ} (hwPin : IsPinWeight wPin) :
    ∃ β₁ : ℝ, 2 ≤ β₁ ∧ ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      1 / 2 ≤ R10.pinNormDenom wPin (refP ν β) (profW' ν β) := by
  set d₀ : ℝ := ∫ η, wPin η * deriv innerTheta η
  have hd₀_ne : d₀ ≠ 0 := hwPin.2.2
  have hd₀_pos : 0 < |d₀| := abs_pos.mpr hd₀_ne
  set W1 : ℝ := ∫ η, |wPin η|
  have hW1_nn : 0 ≤ W1 := integral_nonneg fun _ => abs_nonneg _
  obtain ⟨βR, hRF⟩ := rel_facts canonColdFamily
  obtain ⟨βA, hAF⟩ := asm_facts canonColdFamily
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨βS, _, hSm⟩ := Dyn.V.prof_physODE_and_smooth
  obtain ⟨_, β_st, _, _, hSt⟩ := static_profile_scales
  -- `Ω_bd β = 1000 * (1 + log (6 β log β))^2 * (10^29 * (72 (log β)^2 / β) * 6 log β + 12 log β / β + 4 β^{-3/2}) → 0`
  have hlog_pow_div : ∀ k : ℕ, Tendsto (fun β : ℝ => Real.log β ^ k / β) atTop (𝓝 0) := fun k =>
    (isLittleO_pow_log_id_atTop (n := k)).tendsto_div_nhds_zero
  have hsmall_lim : Tendsto (fun β : ℝ =>
      1000 * (1 + 2 * Real.log β) ^ 2 *
        ((10 : ℝ) ^ 32 * Real.log β ^ 3 / β + 12 * Real.log β / β + 4 * Real.exp (-(3 * Real.log β / 2))))
      atTop (𝓝 0) := by
    have hA : Tendsto (fun β : ℝ => (10 : ℝ) ^ 35 * (1 + 2 * Real.log β) ^ 2 * Real.log β ^ 3 / β) atTop (𝓝 0) := by
      have h1 : Tendsto (fun β : ℝ => (10 : ℝ) ^ 35 * ((Real.log β ^ 3 / β) + 4 * (Real.log β ^ 4 / β) +
          4 * (Real.log β ^ 5 / β))) atTop (𝓝 0) := by
        simpa only [mul_zero, add_zero] using
          (((hlog_pow_div 3).add ((hlog_pow_div 4).const_mul 4)).add
            ((hlog_pow_div 5).const_mul 4)).const_mul ((10 : ℝ) ^ 35)
      exact h1.congr fun β => by ring
    have hB : Tendsto (fun β : ℝ => 12000 * (1 + 2 * Real.log β) ^ 2 * Real.log β / β) atTop (𝓝 0) := by
      have h1 : Tendsto (fun β : ℝ => 12000 * ((Real.log β ^ 1 / β) + 4 * (Real.log β ^ 2 / β) +
          4 * (Real.log β ^ 3 / β))) atTop (𝓝 0) := by
        simpa only [mul_zero, add_zero] using
          (((hlog_pow_div 1).add ((hlog_pow_div 2).const_mul 4)).add
            ((hlog_pow_div 3).const_mul 4)).const_mul (12000 : ℝ)
      exact h1.congr fun β => by ring
    have hC : Tendsto (fun β : ℝ => 4000 * (1 + 2 * Real.log β) ^ 2 * Real.exp (-(3 * Real.log β / 2)))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun β : ℝ => 4000 * ((1 + 2 * Real.log β) ^ 2 / β)) atTop (𝓝 0) := by
        have h' : Tendsto (fun β : ℝ => 4000 * ((Real.log β ^ 0 / β) + 4 * (Real.log β ^ 1 / β) +
            4 * (Real.log β ^ 2 / β))) atTop (𝓝 0) := by
          simpa only [mul_zero, add_zero] using
            (((hlog_pow_div 0).add ((hlog_pow_div 1).const_mul 4)).add
              ((hlog_pow_div 2).const_mul 4)).const_mul (4000 : ℝ)
        exact h'.congr fun β => by simp only [pow_zero]; ring
      refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ h1
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with β hβ
      have hβ0 : 0 < β := by linarith
      have hexp : Real.exp (-(3 * Real.log β / 2)) ≤ 1 / β := by
        have h1' : -(3 * Real.log β / 2) ≤ -Real.log β := by linarith [Real.log_pos hβ]
        calc Real.exp (-(3 * Real.log β / 2)) ≤ Real.exp (-Real.log β) := Real.exp_le_exp.mpr h1'
          _ = 1 / β := by rw [Real.exp_neg, Real.exp_log hβ0, one_div]
      calc 4000 * (1 + 2 * Real.log β) ^ 2 * Real.exp (-(3 * Real.log β / 2))
          ≤ 4000 * (1 + 2 * Real.log β) ^ 2 * (1 / β) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = 4000 * ((1 + 2 * Real.log β) ^ 2 / β) := by ring
    simpa only [add_zero] using ((hA.add hB).add hC).congr fun β => by ring
  let η : ℝ := min (|d₀| / (4 * (W1 + 1))) (1 / 10)
  have hη_pos : 0 < η := lt_min (by positivity) (by norm_num)
  have hη_le1 : η ≤ 1 / 10 := min_le_right _ _
  have hη_d0 : η * W1 ≤ |d₀| / 4 := by
    have h1 : η ≤ |d₀| / (4 * (W1 + 1)) := min_le_left _ _
    have h2 : |d₀| / (4 * (W1 + 1)) * W1 ≤ |d₀| / 4 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hd₀_pos, hW1_nn]
    exact (mul_le_mul_of_nonneg_right h1 hW1_nn).trans h2
  have hev : ∀ᶠ β in atTop,
      (βR ≤ β ∧ βA ≤ β ∧ βZ ≤ β ∧ βS ≤ β ∧ β_st ≤ β ∧ (1000 : ℝ) ≤ β) ∧
      1000 * (1 + 2 * Real.log β) ^ 2 *
        ((10 : ℝ) ^ 32 * Real.log β ^ 3 / β + 12 * Real.log β / β + 4 * Real.exp (-(3 * Real.log β / 2))) ≤ η ∧
      20 / β ≤ η := by
    have h0 := eventually_ge_atTop (max (max (max βR βA) (max βZ βS)) (max β_st 1000))
    have h20 : Tendsto (fun β : ℝ => 20 / β) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    filter_upwards [h0, hsmall_lim.eventually (Iic_mem_nhds hη_pos),
      h20.eventually (Iic_mem_nhds hη_pos)] with β hb h1 h2
    have hl := (le_max_left _ _).trans hb
    have hr := (le_max_right _ _).trans hb
    exact ⟨⟨(le_max_left _ _).trans ((le_max_left _ _).trans hl),
      (le_max_right _ _).trans ((le_max_left _ _).trans hl),
      (le_max_left _ _).trans ((le_max_right _ _).trans hl),
      (le_max_right _ _).trans ((le_max_right _ _).trans hl),
      (le_max_left _ _).trans hr, (le_max_right _ _).trans hr⟩, h1, h2⟩
  obtain ⟨β₁, hβ₁⟩ := eventually_atTop.mp hev
  refine ⟨max β₁ 2, le_max_right _ _, fun β hβ ν hν => ?_⟩
  obtain ⟨⟨hbR, hbA, hbZ, hbS, hbSt, hβ1000⟩, hsm_bd, h20_bd⟩ := hβ₁ β ((le_max_left _ _).trans hβ)
  have hβ0 : 0 < β := by linarith only [hβ1000]
  have hst := hSt β hbSt ν hν
  obtain ⟨hy, hy0⟩ := hZ β hbZ ν hν
  have F := hAF β hbA ν hν _ hy hy0
  have G := hRF β hbR ν hν _ hy hy0
  set Pb : ℝ := refP ν β
  set a : ℝ := refA ν β
  have hPb_pos : 0 < Pb := by linarith only [hst.2.2.2.2.2.2.2.1]
  have hPb_geβ : β ≤ Pb := hst.2.2.2.2.2.1
  have hlogPb_le : Real.log Pb ≤ 2 * Real.log β := by
    have hPb_le : Pb ≤ 6 * β * Real.log β := by nlinarith only [hst.2.2.2.2.2.2.1, hst.2.2.1, hβ0]
    have h6l : 6 * Real.log β ≤ β := by
      have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < β / 12)
      have h2 : Real.log (β / 12) = Real.log β - Real.log 12 := Real.log_div hβ0.ne' (by norm_num)
      have h3 : Real.log 12 ≤ 3 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have : Real.exp (3 : ℝ) = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        rw [this]
        have h27 : (2.7 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 :=
          pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 3
        have h12 : (12 : ℝ) ≤ (2.7 : ℝ) ^ 3 := by norm_num
        exact h12.trans h27
      linarith only [h1, h2, h3, hβ1000]
    have hPb_sq : Pb ≤ β ^ 2 := by nlinarith only [hPb_le, h6l, hβ0]
    have h := Real.log_le_log hPb_pos hPb_sq
    rw [Real.log_pow] at h; push_cast at h; exact h
  have hlogPb_nn : 0 ≤ Real.log Pb := Real.log_nonneg (by linarith only [hPb_geβ, hβ1000])
  have hΩ_le : 1000 * (1 + 1 * Real.log Pb) ^ 2 *
      (10 ^ 29 * asmEps canonK canonK' β ν * cutZ β + 4 * (a / Pb) + 4 * Real.exp (-(cutZ β / 4))) ≤ η := by
    have hL : 1 + 1 * Real.log Pb ≤ 1 + 2 * Real.log β := by linarith only [hlogPb_le]
    have hL2 : (1 + 1 * Real.log Pb) ^ 2 ≤ (1 + 2 * Real.log β) ^ 2 :=
      pow_le_pow_left₀ (by linarith only [hlogPb_nn]) hL 2
    have h1 : 10 ^ 29 * asmEps canonK canonK' β ν * cutZ β ≤ (10 : ℝ) ^ 32 * Real.log β ^ 3 / β := by
      have hε := F.hεβ
      have hZ_eq : cutZ β = 6 * Real.log β := rfl
      have hlogβ0 : 0 ≤ Real.log β := Real.log_nonneg (by linarith only [hβ1000])
      have hprod : asmEps canonK canonK' β ν * cutZ β ≤ 432 * Real.log β ^ 3 / β := by
        calc asmEps canonK canonK' β ν * cutZ β
            ≤ (2 * cutZ β ^ 2 / β) * cutZ β := mul_le_mul_of_nonneg_right hε (by rw [hZ_eq]; positivity)
          _ = 432 * Real.log β ^ 3 / β := by rw [hZ_eq]; ring
      calc 10 ^ 29 * asmEps canonK canonK' β ν * cutZ β
          = 10 ^ 29 * (asmEps canonK canonK' β ν * cutZ β) := by ring
        _ ≤ 10 ^ 29 * (432 * Real.log β ^ 3 / β) := mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = (10 ^ 29 * 432) * (Real.log β ^ 3 / β) := by ring
        _ ≤ (10 : ℝ) ^ 32 * (Real.log β ^ 3 / β) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = (10 : ℝ) ^ 32 * Real.log β ^ 3 / β := by ring
    have h2 : 4 * (a / Pb) ≤ 12 * Real.log β / β := by
      have hlogβ0 : 0 ≤ Real.log β := Real.log_nonneg (by linarith only [hβ1000])
      calc 4 * (a / Pb) ≤ 4 * (3 * Real.log β / β) :=
            mul_le_mul_of_nonneg_left
              ((div_le_div_of_nonneg_right hst.2.2.1 hPb_pos.le).trans
                (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hlogβ0) hβ0 hPb_geβ)) (by norm_num)
        _ = 12 * Real.log β / β := by ring
    have h3 : 4 * Real.exp (-(cutZ β / 4)) = 4 * Real.exp (-(3 * Real.log β / 2)) := by
      congr 2; unfold cutZ; ring
    have hsum : 10 ^ 29 * asmEps canonK canonK' β ν * cutZ β + 4 * (a / Pb) +
        4 * Real.exp (-(cutZ β / 4)) ≤
        (10 : ℝ) ^ 32 * Real.log β ^ 3 / β + 12 * Real.log β / β +
          4 * Real.exp (-(3 * Real.log β / 2)) := by linarith only [h1, h2, h3]
    have hnn : 0 ≤ 10 ^ 29 * asmEps canonK canonK' β ν * cutZ β + 4 * (a / Pb) +
        4 * Real.exp (-(cutZ β / 4)) := by
      have : 0 ≤ asmEps canonK canonK' β ν := F.hε0.le
      have : 0 ≤ cutZ β := by unfold cutZ; exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith only [hβ1000]))
      have : 0 ≤ a := by linarith only [hst.1]
      positivity
    calc 1000 * (1 + 1 * Real.log Pb) ^ 2 *
          (10 ^ 29 * asmEps canonK canonK' β ν * cutZ β + 4 * (a / Pb) + 4 * Real.exp (-(cutZ β / 4)))
        ≤ 1000 * (1 + 2 * Real.log β) ^ 2 *
          ((10 : ℝ) ^ 32 * Real.log β ^ 3 / β + 12 * Real.log β / β +
            4 * Real.exp (-(3 * Real.log β / 2))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hL2 (by norm_num)) hsum hnn (by positivity)
      _ ≤ η := hsm_bd
  -- Apply `pin_raw_close` with `V x = -(x * profW' ν β x) - 2` and `D = 2 * η * Pb`
  have hc0 := innerC0_bounds
  have hpos : ∀ x, |innerC0 + Pb * (x - 1)| ≤ 1 → 0 < x := fun x hx => by
    have h1 : |Pb * (x - 1)| ≤ 3 := by
      have := (abs_le.mp hx).1; have := (abs_le.mp hx).2
      rw [abs_le]; constructor <;> linarith only [hc0.1, hc0.2, this, (abs_le.mp hx).1]
    rw [abs_mul, abs_of_pos hPb_pos] at h1
    have h2 : |x - 1| ≤ 3 / Pb := (le_div_iff₀' hPb_pos).mpr h1
    have h3 : 3 / Pb ≤ 1 / 2 := by rw [div_le_div_iff₀ hPb_pos two_pos]; linarith only [hPb_geβ, hβ1000]
    linarith only [(abs_le.mp h2).1, h3]
  have hV_cont : ∀ x, |innerC0 + Pb * (x - 1)| ≤ 1 →
      ContinuousAt (fun t => -(t * profW' ν β t) - 2) x := fun x _ => by
    have hw_sm := (hSm ν hν β hbS).2.2
    have heq : profW' ν β = deriv (profW ν β) := funext fun t => ((hSm ν hν β hbS).1 t).2.2.1.deriv.symm
    have hcw' : Continuous (profW' ν β) := by rw [heq]; exact hw_sm.continuous_deriv (by simp)
    exact ((continuous_id.mul hcw').neg.sub continuous_const).continuousAt
  have hD : ∀ x, |innerC0 + Pb * (x - 1)| ≤ 1 →
      |(-(x * profW' ν β x) - 2) - Pb * deriv innerTheta (innerC0 + Pb * (x - 1))| ≤ 2 * η * Pb := by
    intro x hx
    have hx_pos := hpos x hx
    have hx_sub : |x - 1| ≤ 3 / Pb := by
      have h1 : |Pb * (x - 1)| ≤ 3 := by
        rw [abs_le]; constructor <;> linarith only [hc0.1, hc0.2, (abs_le.mp hx).1, (abs_le.mp hx).2]
      rw [abs_mul, abs_of_pos hPb_pos] at h1
      exact (le_div_iff₀' hPb_pos).mpr h1
    have hx_le2 : x ≤ 2 := by
      have h3 : 3 / Pb ≤ 1 := by rw [div_le_one hPb_pos]; linarith only [hPb_geβ, hβ1000]
      linarith only [(abs_le.mp hx_sub).2, h3]
    have hζ : |innerC0 + Pstar (mZero canonK canonK' β ν).2.2.2.1 * (x - 1)| ≤
        1 * Real.log (Pstar (mZero canonK canonK' β ν).2.2.2.1) := by
      have hlogPb1 : 1 ≤ Real.log Pb := by
        have := Real.log_le_log (Real.exp_pos 1)
          (Real.exp_one_lt_d9.le.trans (by linarith only [hPb_geβ, hβ1000] : (2.7182818286 : ℝ) ≤ Pb))
        rwa [Real.log_exp] at this
      change |innerC0 + Pb * (x - 1)| ≤ 1 * Real.log Pb
      linarith only [hx, hlogPb1]
    have hΩ_le1 : 1000 * (1 + 1 * Real.log (Pstar (mZero canonK canonK' β ν).2.2.2.1)) ^ 2 *
        (10 ^ 29 * asmEps canonK canonK' β ν * cutZ β +
          4 * ((mZero canonK canonK' β ν).2.2.2.1 / Pstar (mZero canonK canonK' β ν).2.2.2.1) +
          4 * Real.exp (-(cutZ β / 4))) ≤ 1 := by
      change 1000 * (1 + 1 * Real.log Pb) ^ 2 *
        (10 ^ 29 * asmEps canonK canonK' β ν * cutZ β + 4 * (a / Pb) +
          4 * Real.exp (-(cutZ β / 4))) ≤ 1
      linarith only [hΩ_le, hη_le1]
    have hre := (F.rel_explicit G.2 le_rfl hx_pos.le hx_le2 hζ hΩ_le1).2.2.2
    have hw'_eq : profW' ν β x = asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x :=
      ite_eq_left hx_pos.le
    change |asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x / Pb -
        thw (innerC0 + Pb * (x - 1))| ≤ _ at hre
    have hre' : |profW' ν β x / Pb - thw (innerC0 + Pb * (x - 1))| ≤ η := by
      rw [hw'_eq]; exact hre.trans hΩ_le
    -- `thw (η) ≤ 1` since `innerF t = 1 - (1 + t) e^{-t} ≤ 1`
    have hthw_le1 : |thw (innerC0 + Pb * (x - 1))| ≤ 1 := by
      rw [abs_of_pos (thw_pos _)]
      unfold thw innerF
      rw [Real.sqrt_le_one]
      have h0 : 0 ≤ (1 + innerTheta (innerC0 + Pb * (x - 1))) *
          Real.exp (-innerTheta (innerC0 + Pb * (x - 1))) := by
        have := innerTheta_pos (innerC0 + Pb * (x - 1)); positivity
      linarith only [h0]
    have hw'_div_bd : |profW' ν β x / Pb| ≤ 2 := by
      have h1 := abs_sub (profW' ν β x / Pb) (thw (innerC0 + Pb * (x - 1)))
      have h2 := abs_sub_abs_le_abs_sub (profW' ν β x / Pb) (thw (innerC0 + Pb * (x - 1)))
      linarith only [h2, hre', hthw_le1, hη_le1]
    rw [(hasDerivAt_innerTheta' (innerC0 + Pb * (x - 1))).deriv]
    have hsplit : (-(x * profW' ν β x) - 2) - Pb * (-thw (innerC0 + Pb * (x - 1))) =
        -(Pb * (profW' ν β x / Pb - thw (innerC0 + Pb * (x - 1)))) -
        ((x - 1) * Pb) * (profW' ν β x / Pb) - 2 := by
      field_simp [hPb_pos.ne']; ring
    rw [hsplit]
    have ht1 : |Pb * (profW' ν β x / Pb - thw (innerC0 + Pb * (x - 1)))| ≤ η * Pb := by
      rw [abs_mul, abs_of_pos hPb_pos, mul_comm]; exact mul_le_mul_of_nonneg_right hre' hPb_pos.le
    have ht2 : |((x - 1) * Pb) * (profW' ν β x / Pb)| ≤ 6 := by
      rw [abs_mul, abs_mul, abs_of_pos hPb_pos]
      have h1 : |x - 1| * Pb ≤ 3 := (le_div_iff₀ hPb_pos).mp hx_sub
      nlinarith only [h1, hw'_div_bd, abs_nonneg (profW' ν β x / Pb)]
    have h8Pb : (8 : ℝ) ≤ η * Pb := by
      have h1 : 20 ≤ η * β := (div_le_iff₀ hβ0).mp h20_bd
      nlinarith only [h1, hPb_geβ, hη_pos]
    have htri1 := abs_sub (-(Pb * (profW' ν β x / Pb - thw (innerC0 + Pb * (x - 1)))) -
      ((x - 1) * Pb) * (profW' ν β x / Pb)) 2
    have htri2 := abs_sub (-(Pb * (profW' ν β x / Pb - thw (innerC0 + Pb * (x - 1)))))
      (((x - 1) * Pb) * (profW' ν β x / Pb))
    rw [abs_neg] at htri2
    have h2a : |(2 : ℝ)| = 2 := by norm_num
    linarith only [htri1, htri2, h2a, ht1, ht2, h8Pb]
  have hclose := pin_raw_close hPb_pos hwPin.1.continuous hwPin.2.1 hpos hV_cont hD
  have hclose' : |(∫ x in Ioi 0, wPin (innerC0 + Pb * (x - 1)) * (-(x * profW' ν β x) - 2)) - d₀| ≤
      |d₀| / 2 := by
    have h1 : 2 * η * Pb * W1 / Pb = 2 * (η * W1) := by field_simp [hPb_pos.ne']
    rw [h1] at hclose
    linarith only [hclose, hη_d0]
  unfold R10.pinNormDenom pinRaw
  have h1 : |d₀⁻¹ * (∫ x in Ioi 0, wPin (innerC0 + Pb * (x - 1)) * (-(x * profW' ν β x) - 2)) - 1| ≤
      1 / 2 := by
    have heq : d₀⁻¹ * (∫ x in Ioi 0, wPin (innerC0 + Pb * (x - 1)) * (-(x * profW' ν β x) - 2)) - 1 =
        d₀⁻¹ * ((∫ x in Ioi 0, wPin (innerC0 + Pb * (x - 1)) * (-(x * profW' ν β x) - 2)) - d₀) := by
      field_simp [hd₀_ne]
    rw [heq, abs_mul, abs_inv]
    calc |d₀|⁻¹ * |(∫ x in Ioi 0, wPin (innerC0 + Pb * (x - 1)) * (-(x * profW' ν β x) - 2)) - d₀|
        ≤ |d₀|⁻¹ * (|d₀| / 2) := mul_le_mul_of_nonneg_left hclose' (inv_nonneg.mpr hd₀_pos.le)
      _ = 1 / 2 := by field_simp [hd₀_pos.ne']
  linarith only [(abs_le.mp h1).1]

/-- Uniform bound `|(PF.five β hβ).pinCoeff .fast| ≤ C_fast` for ANY `ProfileFamily ν wPin βmin`,
via `pinX_eq_pinCLM`, Cauchy-Schwarz on `ouMeasure a`, and `pinNormDenom_ge_half`. -/
theorem pinCoeff_fast_bound {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin) :
    ∃ (C_fast β₁ : ℝ), 0 ≤ C_fast ∧ βmin ≤ β₁ ∧
      ∀ β (hβ : βmin ≤ β), β₁ ≤ β → |(PF.five β hβ).pinCoeff .fast| ≤ C_fast := by
  have hwPin : IsPinWeight wPin := PF.hwPin
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  set d₀ : ℝ := ∫ η, wPin η * deriv innerTheta η
  have hd₀_ne : d₀ ≠ 0 := hwPin.2.2
  have hd₀_pos : 0 < |d₀| := abs_pos.mpr hd₀_ne
  -- Uniform sup bound `Mw` on `|wPin|`
  obtain ⟨Mw0, hMw0⟩ := isCompact_Icc (a := (-1 : ℝ)) (b := 1) |>.exists_bound_of_continuousOn
    hwPin.1.continuous.continuousOn
  set Mw : ℝ := max Mw0 0
  have hMw_nn : 0 ≤ Mw := le_max_right _ _
  have hwPin_bd : ∀ η, |wPin η| ≤ Mw := fun η => by
    by_cases hη : |η| ≤ 1
    · exact (by simpa [Real.norm_eq_abs] using hMw0 η (abs_le.mp hη) : |wPin η| ≤ Mw0).trans
        (le_max_left _ _)
    · rw [hwPin.2.1 η (le_of_not_ge hη), abs_zero]; exact hMw_nn
  obtain ⟨β_den, hβ_den2, hden⟩ := pinNormDenom_ge_half hwPin
  obtain ⟨βC, hC⟩ := cold_facts canonColdFamily (Kc := 10) (by norm_num)
  obtain ⟨_, β_st, _, _, hSt⟩ := static_profile_scales
  refine ⟨2 * |d₀|⁻¹ * (√12 * Mw), max (max β_den βC) (max β_st (max βmin 200)),
    by positivity, (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)), ?_⟩
  intro β hβ hβ_big
  have hb_den : β_den ≤ β := (le_max_left _ _).trans ((le_max_left _ _).trans hβ_big)
  have hbC : βC ≤ β := (le_max_right _ _).trans ((le_max_left _ _).trans hβ_big)
  have hbSt : β_st ≤ β := (le_max_left _ _).trans ((le_max_right _ _).trans hβ_big)
  have hb100 : (200 : ℝ) ≤ β := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    |>.trans hβ_big
  have hCF := hC β hbC ν hν
  have hst := hSt β hbSt ν hν
  have hden_ge : 1 / 2 ≤ R10.pinNormDenom wPin (refP ν β) (profW' ν β) := hden β hb_den ν hν
  set D := PF.coupled β hβ
  set S := PF.five β hβ
  set a : ℝ := refA ν β
  set P : ℝ := refP ν β
  have hP_pos : 0 < P := S.hP_pos
  have ha_pos : 0 < a := D.ha
  have hP_geβ : β ≤ P := hst.2.2.2.2.2.1
  -- Rewrite `pinCoeff .fast` via `pinCLM`
  have hφ2_mem : ((S.phi .fast : H2Space a)).2 ∈ formDomain D.ha :=
    mem_formDomain_of_ouDomain D.ha ⟨_, (Submodule.mem_prod.mp (S.phi .fast).2).2⟩
  have hpin_eq : R10.pinX D.ha wPin P (profW' ν β) (S.phi .fast : H2Space a) =
      R10.pinCLM a wPin P (profW' ν β) hP_pos hwPin.1.continuous hwPin.2.1 (S.phi .fast : H2Space a) :=
    R10.pinX_eq_pinCLM hP_pos hwPin.1.continuous hwPin.2.1 hφ2_mem
  -- Bound `‖pinWeight‖_{L²(ouMeasure a)} ≤ √12 * Mw`
  set pw := (R10.memLp_pinWeight a hP_pos hwPin.1.continuous hwPin.2.1).toLp (R10.pinWeight a wPin P)
  have hpw_norm : ‖pw‖ ≤ √12 * Mw := by
    have hsq_eq : ‖pw‖ ^ 2 = ∫ x in Ioi (0 : ℝ), ouW a x * ‖R10.pinWeight a wPin P x‖ ^ 2 := by
      have h1 : (@inner ℂ (HSpace a) _ pw pw).re = ‖pw‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K]; norm_cast
      have h2 : @inner ℂ (HSpace a) _ pw pw =
          ∫ x in Ioi (0 : ℝ), ((ouW a x * ‖R10.pinWeight a wPin P x‖ ^ 2 : ℝ) : ℂ) := by
        rw [L2.inner_def]
        have hae : (fun x => inner ℂ (pw x) (pw x)) =ᵐ[ouMeasure a]
            fun x => ((‖R10.pinWeight a wPin P x‖ ^ 2 : ℝ) : ℂ) := by
          filter_upwards [(R10.memLp_pinWeight a hP_pos hwPin.1.continuous hwPin.2.1).coeFn_toLp]
            with x hx
          rw [hx, inner_self_eq_norm_sq_to_K]; push_cast; rfl
        rw [integral_congr_ae hae, integral_ouMeasure a]
        refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
        simp only [Complex.real_smul, Complex.ofReal_mul]
      rw [← h1, h2]
      have hcoe : (∫ x in Ioi (0 : ℝ), ((ouW a x * ‖R10.pinWeight a wPin P x‖ ^ 2 : ℝ) : ℂ)) =
          ((∫ x in Ioi (0 : ℝ), ouW a x * ‖R10.pinWeight a wPin P x‖ ^ 2 : ℝ) : ℂ) :=
        integral_ofReal
      rw [hcoe, Complex.ofReal_re]
    -- Support of `wPin (c₀ + P (x - 1))` lies in `Icc (1 - 3 / P) (1 + 3 / P) ⊆ Ioi 0`
    have hc0 := innerC0_bounds
    have hsupp_sub : ∀ x : ℝ, ¬ (x ∈ Icc (1 - 3 / P) (1 + 3 / P)) →
        ouW a x * ‖R10.pinWeight a wPin P x‖ ^ 2 = 0 := by
      intro x hx
      have hgt1 : 1 ≤ |innerC0 + P * (x - 1)| := by
        simp only [mem_Icc, not_and_or, not_le] at hx
        rcases hx with h | h
        · have h1 : 3 / P < 1 - x := by linarith
          have h2 : 3 < (1 - x) * P := (div_lt_iff₀ hP_pos).mp h1
          exact le_abs.mpr (Or.inr (by linarith [hc0.2]))
        · have h1 : 3 / P < x - 1 := by linarith
          have h2 : 3 < (x - 1) * P := (div_lt_iff₀ hP_pos).mp h1
          exact le_abs.mpr (Or.inl (by linarith [hc0.1]))
      simp [R10.pinWeight, hwPin.2.1 _ hgt1]
    have hlo_pos : 0 < 1 - 3 / P := by
      have : 3 / P ≤ 1 / 2 := by rw [div_le_div_iff₀ hP_pos two_pos]; linarith only [hP_geβ, hb100]
      linarith
    have hIcc_sub : Icc (1 - 3 / P) (1 + 3 / P) ⊆ Ioi (0 : ℝ) := fun x hx => lt_of_lt_of_le hlo_pos hx.1
    have hint_eq : ∫ x in Ioi (0 : ℝ), ouW a x * ‖R10.pinWeight a wPin P x‖ ^ 2 =
        ∫ x in Icc (1 - 3 / P) (1 + 3 / P), ouW a x * ‖R10.pinWeight a wPin P x‖ ^ 2 := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Icc]
      congr 1; ext x
      by_cases hx : x ∈ Icc (1 - 3 / P) (1 + 3 / P)
      · simp [hx, hIcc_sub hx]
      · simp [hx, hsupp_sub x hx]
    -- On `Icc (1 - 3/P) (1 + 3/P)`, `ouW a x * ‖pinWeight x‖^2 ≤ 2 * P * Mw^2`
    have hpt_bd : ∀ x ∈ Icc (1 - 3 / P) (1 + 3 / P),
        ouW a x * ‖R10.pinWeight a wPin P x‖ ^ 2 ≤ 2 * P * Mw ^ 2 := by
      intro x hx
      have hne : ouW a x ≠ 0 := (ouW_pos a x).ne'
      have hsimpl : ouW a x * ‖R10.pinWeight a wPin P x‖ ^ 2 =
          wPin (innerC0 + P * (x - 1)) ^ 2 / ouW a x := by
        unfold R10.pinWeight
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow]
        field_simp [hne]
      rw [hsimpl]
      have hw2 : wPin (innerC0 + P * (x - 1)) ^ 2 ≤ Mw ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hwPin_bd _) 2
      -- `ouW a x = exp(-a x^2 / 2) ≥ (1 / 2) * exp(-a / 2) ≥ 1 / (2 * P)`
      have hou_ge : 1 / (2 * P) ≤ ouW a x := by
        have hx_le : x ≤ 1 + 3 / P := hx.2
        have hx_nn : 0 ≤ x := (lt_of_lt_of_le hlo_pos hx.1).le
        have h3P : 3 / P ≤ 1 / 10 := by
          rw [div_le_div_iff₀ hP_pos (by norm_num)]; linarith only [hP_geβ, hb100]
        have hx2_le : x ^ 2 ≤ 1 + 7 / P := by
          have h1 : x ^ 2 ≤ (1 + 3 / P) ^ 2 := pow_le_pow_left₀ hx_nn hx_le 2
          have h2 : (3 / P) ^ 2 ≤ 1 / P := by
            rw [div_pow, div_le_div_iff₀ (pow_pos hP_pos 2) hP_pos]
            nlinarith only [hP_geβ, hb100]
          have h3 : (1 + 3 / P) ^ 2 = 1 + 6 / P + (3 / P) ^ 2 := by ring
          have h4 : 6 / P + 1 / P = 7 / P := by ring
          linarith only [h1, h2, h3, h4]
        have haP : a * (7 / P) ≤ 1 := by
          have h1 : 7 * a ≤ β := by
            have ha3 : a ≤ 3 * Real.log β := hst.2.2.1
            have hl : Real.log β ≤ β / 21 := by
              have h42 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < β / 42)
              have hdiv : Real.log (β / 42) = Real.log β - Real.log 42 := Real.log_div (by linarith) (by norm_num)
              have hlog42 : Real.log 42 ≤ 4 := by
                rw [Real.log_le_iff_le_exp (by norm_num)]
                have he4 : (42 : ℝ) ≤ Real.exp 1 ^ 4 := by
                  have h1' := Real.exp_one_gt_d9
                  have h27 : (2.7 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
                  have h42_le : (42 : ℝ) ≤ (2.7 : ℝ) ^ 4 := by norm_num
                  exact h42_le.trans h27
                rwa [← Real.exp_nat_mul, show ((4 : ℕ) : ℝ) * 1 = 4 by norm_num] at he4
              linarith only [h42, hdiv, hlog42, hb100]
            linarith only [ha3, hl]
          have h2 : a * (7 / P) = (7 * a) / P := by ring
          rw [h2, div_le_one hP_pos]
          linarith only [h1, hP_geβ]
        have hax : a * x ^ 2 / 2 ≤ a / 2 + 1 / 2 := by nlinarith only [hx2_le, haP, ha_pos]
        have hexp_ge : Real.exp (-(1 / 2 : ℝ)) * Real.exp (-(a / 2)) ≤ ouW a x := by
          unfold ouW
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith only [hax])
        have he12 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
          rw [Real.exp_neg, one_div, inv_le_inv₀ (by norm_num) (Real.exp_pos _)]
          have h1 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
            rw [← Real.exp_nat_mul]; norm_num
          nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]
        have hexpP : 1 / P ≤ Real.exp (-(a / 2)) := by
          rw [Real.exp_neg, one_div]
          exact inv_anti₀ (Real.exp_pos _) hCF.hexpP
        calc 1 / (2 * P) = (1 / 2) * (1 / P) := by ring
          _ ≤ Real.exp (-(1 / 2 : ℝ)) * Real.exp (-(a / 2)) :=
              mul_le_mul he12 hexpP (by positivity) (Real.exp_pos _).le
          _ ≤ ouW a x := hexp_ge
      calc wPin (innerC0 + P * (x - 1)) ^ 2 / ouW a x
          ≤ Mw ^ 2 / (1 / (2 * P)) :=
            (div_le_div_of_nonneg_right hw2 (ouW_pos a x).le).trans
              (div_le_div_of_nonneg_left (sq_nonneg Mw) (by positivity) hou_ge)
        _ = 2 * P * Mw ^ 2 := by field_simp [hP_pos.ne']
    have hcont_int : Continuous (fun x => ouW a x * ‖R10.pinWeight a wPin P x‖ ^ 2) := by
      have hc1 : Continuous (R10.pinWeight a wPin P) :=
        Complex.continuous_ofReal.comp
          ((hwPin.1.continuous.comp (by fun_prop)).div (continuous_ouW a) fun x => (ouW_pos a x).ne')
      exact (continuous_ouW a).mul (hc1.norm.pow 2)
    have hbound_sq : ‖pw‖ ^ 2 ≤ 12 * Mw ^ 2 := by
      rw [hsq_eq, hint_eq]
      have h1 := setIntegral_mono_on (hcont_int.integrableOn_Icc (μ := volume))
        (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc hpt_bd
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by
        have : 0 ≤ 3 / P := by positivity
        linarith)] at h1
      have hlen : (1 + 3 / P) - (1 - 3 / P) = 6 / P := by ring
      rw [hlen] at h1
      have hmul : (6 / P) * (2 * P * Mw ^ 2) = 12 * Mw ^ 2 := by field_simp [hP_pos.ne']; ring
      linarith only [h1, hmul]
    rw [← Real.sqrt_sq (norm_nonneg pw)]
    calc √(‖pw‖ ^ 2) ≤ √(12 * Mw ^ 2) := Real.sqrt_le_sqrt hbound_sq
      _ = √12 * √(Mw ^ 2) := Real.sqrt_mul (by norm_num) _
      _ = √12 * Mw := by rw [Real.sqrt_sq hMw_nn]
  -- Combine via Cauchy-Schwarz!
  have h1 : |S.pinCoeff .fast| ≤ ‖R10.pinX D.ha wPin P (profW' ν β) (S.phi .fast : H2Space a)‖ :=
    Complex.abs_re_le_norm _
  rw [hpin_eq] at h1
  unfold R10.pinCLM R10.pinRawCLM at h1
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_snd', innerSL_apply_apply, smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_inv] at h1
  have hcs : ‖@inner ℂ (HSpace a) _ pw (S.phi .fast : H2Space a).2‖ ≤ ‖pw‖ * ‖(S.phi .fast : H2Space a).2‖ :=
    norm_inner_le_norm pw _
  have hφ_norm : ‖(S.phi .fast : H2Space a).2‖ ≤ 1 := by
    calc ‖(S.phi .fast : H2Space a).2‖ ≤ ‖(S.phi .fast : H2Space a)‖ := norm_snd_le _
      _ = 1 := S.2.2.2.hnorm_fast
  have hden_inv : |R10.pinNormDenom wPin P (profW' ν β)|⁻¹ ≤ 2 := by
    rw [abs_of_pos (by linarith only [hden_ge]), inv_le_comm₀ (by linarith only [hden_ge]) two_pos]
    linarith only [hden_ge]
  calc |S.pinCoeff .fast|
      ≤ |R10.pinNormDenom wPin P (profW' ν β)|⁻¹ *
          (|d₀|⁻¹ * ‖@inner ℂ (HSpace a) _ pw (S.phi .fast : H2Space a).2‖) := h1
    _ ≤ 2 * (|d₀|⁻¹ * (√12 * Mw * 1)) := by
        apply mul_le_mul hden_inv _ (by positivity) two_pos.le
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hd₀_pos.le)
        exact hcs.trans (mul_le_mul hpw_norm hφ_norm (norm_nonneg _) (by positivity))
    _ = 2 * |d₀|⁻¹ * (√12 * Mw) := by ring

/-! ### 3. Uniform initial and global fuel cap `0 ≤ F ≤ 8 * C.Kplus` -/

set_option maxHeartbeats 1600000 in
/-- **Uniform initial fuel cap `0 ≤ F₀ X ≤ 8 * C.Kplus`** (independent of `β₀, F₀, α`):
combines `χ(X) = 0` on `|X| ≥ 2 R`, the hot fuel tail `f(x') ≤ 50 e P^{-3}` on `x' ≥ 2 X_c`
(using `pExp ρ < ν⁻¹` so `(x')^{μ/a} ≤ e`), and `(N1)–(N3)` of `RegionalHypH2` on `0 ≤ x ≤ 4 X_c`. -/
theorem initial_fuel_uniform_bound {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) {ρ : ℕ} {C : CutsData} {χ : ℝ → ℝ}
    (hν1 : 2 / 3 < ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hpL : pExp ρ < ν⁻¹) (hχ : IsPhysCutoff C.R χ)
    (M₀ Nδ Nn Pf Pamp Ncent : PosPoly) (Cstar S0 β_cp : ℝ)
    (hPf1 : 1 ≤ Pf.coeff 0) (hPamp1 : 1 ≤ Pamp.coeff 0) (hCstar : 0 < Cstar) (_hS0 : 4 ≤ S0)
    (hpin_amp : ∀ β (hβ : βmin ≤ β), β_cp ≤ β →
      |(PF.five β hβ).pinCoeff .amp| ≤ Ncent.eval (refA ν β) / refP ν β) :
    ∃ β_F : ℝ, βmin ≤ β_F ∧
      ∀ (F₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (y : ChartTraj) (hβ₀ : βmin ≤ y.β 0),
        IsAdmissibleDatum F₀ →
        β_F ≤ y.β 0 → C.Kminus ≤ y.K 0 → y.K 0 ≤ C.Kplus → y.τ 0 = 0 →
        |y.h 0| ≤ 1 / 4 →
        (∀ X, F 0 X = F₀ X) →
        (∃ α : Fin 4 → ℝ,
          InAlphaRange ρ M₀ Pf Pamp (refA ν (y.β 0)) (refP ν (y.β 0)) (y.β 0) α ∧
          ∀ X, F₀ X = familyF0 PF ρ C χ (y.β 0) (y.K 0) hβ₀ α X) →
        NonlinearInputsN1_N5 ν ρ C χ M₀ Nδ Nn Cstar S0 F T (y.state 0) →
        ∀ X : ℝ, 0 ≤ F₀ X ∧ F₀ X ≤ 8 * C.Kplus := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith, hν2.le⟩
  have hν0 : 0 < ν := by linarith
  have hρ2 : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < (ρ : ℝ) := by linarith
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith)
  have hKm : 0 < C.Kminus := C.hKminus_pos
  have hKp : 0 < C.Kplus := lt_of_lt_of_le hKm C.hKmp
  have hR : 0 < C.R := C.hR_pos
  have hXc5 : 5 < C.Xc := C.five_lt_Xc
  obtain ⟨C_fast, β_fast, hCf_nn, hβf_min, hfast⟩ := pinCoeff_fast_bound PF
  obtain ⟨CG, β_st, hCG_nn, hβst2, hSt⟩ := static_profile_scales
  obtain ⟨βC, hCF_all⟩ := cold_facts canonColdFamily (Kc := 10) (by norm_num)
  obtain ⟨β_hf, hHF_all⟩ := hot_fuel_profile_family canonColdFamily (Astar := 1) le_rfl
  obtain ⟨C_H, hCH_pos, β_H, hH_all⟩ := profile_hyp_H canonColdFamily (M := 10) le_rfl
  obtain ⟨β_Z, hZ_all⟩ := mZero_spec canonColdFamily
  obtain ⟨β_sc, hSc_all⟩ := asm_scale canonColdFamily
  obtain ⟨β_sm, _, hSm_all⟩ := Dyn.V.prof_physODE_and_smooth
  -- Vanishing thresholds in `β`:
  -- (1) `|familyB0| ≤ 1/8` via `(4 + 2 C_fast + 2 Ncent(a)) * M₀(a) * β^{1 - p} ≤ 1/8`
  let Nb : PosPoly := ((PosPoly.const (4 + 2 * C_fast) (by positivity)).add (Ncent.smulPos 2 two_pos)).mul M₀
  have hNb_lim : Tendsto (fun β => Nb.eval (3 * Real.log β) * β ^ (-(pExp ρ - 1))) atTop (𝓝 0) :=
    Nb.tendsto_eval_three_log_mul_rpow_neg (sub_pos.mpr hp1)
  -- (2) Cold-interval fuel perturbation: `Nn(a) * (1 + 16 √(2/(π ν)) (1 + a)^3) * M₀(a) * β^{1 - p} ≤ 1 / 2`
  let Ncold : PosPoly := (Nn.mul M₀).mul ((PosPoly.const 1 one_pos).add
    (PosPoly.oneAddPow (16 * √(2 / (π * ν))) (by positivity) 3))
  have hNcold_lim : Tendsto (fun β => Ncold.eval (3 * Real.log β) * β ^ (-(pExp ρ - 1))) atTop (𝓝 0) :=
    Ncold.tendsto_eval_three_log_mul_rpow_neg (sub_pos.mpr hp1)
  -- (3) Strip fuel: `Nn(a) / β → 0`
  have hNstr_lim : Tendsto (fun β => Nn.eval (3 * Real.log β) * β ^ (-(1 : ℝ))) atTop (𝓝 0) :=
    Nn.tendsto_eval_three_log_mul_rpow_neg one_pos
  -- (4) Hot fuel tail exponent: `16 * exp 7 * (3 log β)^3 * (|log(2R)| + 1 + (1/(ρ K_-))^p) * β^{p - 1/ν} → 0`
  have hgap : 0 < ν⁻¹ - pExp ρ := sub_pos.mpr hpL
  let Ntail : PosPoly := PosPoly.oneAddPow
    (16 * Real.exp 7 * (|Real.log (2 * C.R)| + 1 + (1 / ((ρ : ℝ) * C.Kminus)) ^ pExp ρ))
    (by positivity) 3
  have hNtail_lim : Tendsto (fun β => Ntail.eval (3 * Real.log β) * β ^ (-(ν⁻¹ - pExp ρ))) atTop (𝓝 0) :=
    Ntail.tendsto_eval_three_log_mul_rpow_neg hgap
  -- (5) `Fbar` on `[bh, 4 Xc]`: `Cstar * (1 + a) * (Nδ * M₀)^2 * β^{2 - 2 p} * (3200 * (1 + 4 Xc)^2) → 0`
  let Nhot : PosPoly := (PosPoly.const (Cstar * 3200 * (1 + 4 * C.Xc) ^ 2) (by positivity)).mul
    ((PosPoly.linear 1 1 one_pos zero_le_one).mul ((Nδ.mul M₀).mul (Nδ.mul M₀)))
  have hNhot_lim : Tendsto (fun β => Nhot.eval (3 * Real.log β) * β ^ (-(2 * (pExp ρ - 1)))) atTop (𝓝 0) :=
    Nhot.tendsto_eval_three_log_mul_rpow_neg (by linarith)
  -- (6) Elementary large-`β` inequalities
  have hlog_div : Tendsto (fun β : ℝ => Real.log β / β) atTop (𝓝 0) := by
    simpa only [pow_one, id_eq] using (isLittleO_pow_log_id_atTop (n := 1)).tendsto_div_nhds_zero
  have hB_lim : Tendsto (fun β : ℝ => (β / ((ρ : ℝ) * C.Kplus)) ^ pExp ρ) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < pExp ρ)).comp
      (tendsto_id.atTop_div_const (mul_pos hρ0 hKp))
  -- Combine all asymptotic thresholds into one `β_F`
  have hev : ∀ᶠ β in atTop,
      (β_fast ≤ β ∧ β_cp ≤ β ∧ β_st ≤ β ∧ βC ≤ β ∧ β_hf ≤ β ∧ β_H ≤ β ∧ β_Z ≤ β ∧ β_sc ≤ β ∧
        β_sm ≤ β ∧ βmin ≤ β ∧ (1000 : ℝ) ≤ β) ∧
      Nb.eval (3 * Real.log β) * β ^ (-(pExp ρ - 1)) ≤ 1 / 8 ∧
      Ncold.eval (3 * Real.log β) * β ^ (-(pExp ρ - 1)) ≤ 1 / 2 ∧
      Nn.eval (3 * Real.log β) * β ^ (-(1 : ℝ)) ≤ 1 ∧
      Ntail.eval (3 * Real.log β) * β ^ (-(ν⁻¹ - pExp ρ)) ≤ 1 ∧
      Nhot.eval (3 * Real.log β) * β ^ (-(2 * (pExp ρ - 1))) ≤ 1 ∧
      (CG * 3 + 10) * (Real.log β / β) ≤ 1 ∧
      (|C.Kc| + |C.Kh| + 20) * (Real.log (6 * β * Real.log β) / β) ≤ 1 / 4 ∧
      (5 / 4 ≤ C.Kc * Real.log β ∧ 60 ≤ C.Kh * Real.log β) ∧
      100 * (1 + |Real.log (1 + 4 * C.Xc)|) ≤ (β / ((ρ : ℝ) * C.Kplus)) ^ pExp ρ := by
    have hbase : ∀ᶠ β in atTop,
        β_fast ≤ β ∧ β_cp ≤ β ∧ β_st ≤ β ∧ βC ≤ β ∧ β_hf ≤ β ∧ β_H ≤ β ∧ β_Z ≤ β ∧ β_sc ≤ β ∧
        β_sm ≤ β ∧ βmin ≤ β ∧ (1000 : ℝ) ≤ β := by
      filter_upwards [eventually_ge_atTop (max (max (max β_fast β_cp) (max β_st βC))
        (max (max (max β_hf β_H) (max β_Z β_sc)) (max (max β_sm βmin) 1000)))] with β hβ
      have h1 := (le_max_left _ _).trans hβ
      have h2 := (le_max_right _ _).trans hβ
      have h21 := (le_max_left _ _).trans h2
      have h22 := (le_max_right _ _).trans h2
      exact ⟨(le_max_left _ _).trans ((le_max_left _ _).trans h1),
        (le_max_right _ _).trans ((le_max_left _ _).trans h1),
        (le_max_left _ _).trans ((le_max_right _ _).trans h1),
        (le_max_right _ _).trans ((le_max_right _ _).trans h1),
        (le_max_left _ _).trans ((le_max_left _ _).trans h21),
        (le_max_right _ _).trans ((le_max_left _ _).trans h21),
        (le_max_left _ _).trans ((le_max_right _ _).trans h21),
        (le_max_right _ _).trans ((le_max_right _ _).trans h21),
        (le_max_left _ _).trans ((le_max_left _ _).trans h22),
        (le_max_right _ _).trans ((le_max_left _ _).trans h22),
        (le_max_right _ _).trans h22⟩
    have hlog6_div : Tendsto (fun β : ℝ => Real.log (6 * β * Real.log β) / β) atTop (𝓝 0) := by
      have h1 : Tendsto (fun β : ℝ => (Real.log 6 + 2 * Real.log β) / β) atTop (𝓝 0) := by
        have ha : Tendsto (fun β : ℝ => Real.log 6 / β) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        have hb : Tendsto (fun β : ℝ => 2 * (Real.log β / β)) atTop (𝓝 0) := by
          simpa only [mul_zero] using hlog_div.const_mul 2
        simpa only [add_zero] using (ha.add hb).congr fun β => by ring
      refine squeeze_zero' ?_ ?_ h1
      · filter_upwards [eventually_gt_atTop (10 : ℝ)] with β hβ
        have hβ0 : 0 < β := by linarith
        have hlog1 : 1 ≤ Real.log β := by
          have := Real.log_le_log (Real.exp_pos 1)
            (Real.exp_one_lt_d9.le.trans (by linarith : (2.7182818286 : ℝ) ≤ β))
          rwa [Real.log_exp] at this
        have : 0 ≤ Real.log (6 * β * Real.log β) := Real.log_nonneg (by nlinarith)
        positivity
      · filter_upwards [eventually_gt_atTop (10 : ℝ)] with β hβ
        have hβ0 : 0 < β := by linarith
        have hlog0 : 0 < Real.log β := Real.log_pos (by linarith)
        have hle : Real.log (6 * β * Real.log β) ≤ Real.log 6 + 2 * Real.log β := by
          rw [Real.log_mul (by positivity) hlog0.ne', Real.log_mul (by norm_num) hβ0.ne']
          linarith [(Real.log_le_sub_one_of_pos hlog0).trans (by linarith : Real.log β - 1 ≤ Real.log β)]
        exact div_le_div_of_nonneg_right hle hβ0.le
    have hcut_log : ∀ᶠ β in atTop, 5 / 4 ≤ C.Kc * Real.log β ∧ 60 ≤ C.Kh * Real.log β := by
      have hKh0 : 0 < C.Kh := by linarith [C.hKf, C.hKh]
      have h1 : ∀ᶠ β in atTop, 5 / 4 ≤ C.Kc * Real.log β :=
        (Real.tendsto_log_atTop.const_mul_atTop C.hKc).eventually (eventually_ge_atTop (5 / 4))
      have h2 : ∀ᶠ β in atTop, 60 ≤ C.Kh * Real.log β :=
        (Real.tendsto_log_atTop.const_mul_atTop hKh0).eventually (eventually_ge_atTop 60)
      exact h1.and h2
    filter_upwards [hbase,
      hNb_lim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)),
      hNcold_lim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hNstr_lim.eventually (Iic_mem_nhds one_pos),
      hNtail_lim.eventually (Iic_mem_nhds one_pos),
      hNhot_lim.eventually (Iic_mem_nhds one_pos),
      (hlog_div.const_mul (CG * 3 + 10)).eventually (Iic_mem_nhds (by rw [mul_zero]; exact one_pos)),
      (hlog6_div.const_mul (|C.Kc| + |C.Kh| + 20)).eventually
        (Iic_mem_nhds (by rw [mul_zero]; norm_num : (|C.Kc| + |C.Kh| + 20) * 0 < 1 / 4)),
      hcut_log,
      hB_lim.eventually (eventually_ge_atTop (100 * (1 + |Real.log (1 + 4 * C.Xc)|)))]
      with β h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  obtain ⟨β_F, hβ_F⟩ := eventually_atTop.mp hev
  refine ⟨max β_F βmin, le_max_right _ _, ?_⟩
  intro F₀ F T y hβ₀ hAdmF hβ_ge hKlo hKhi hτ0 hh0 hF_init ⟨α, hα_rng, hF0_eq⟩ hN15 X
  refine ⟨hAdmF.nonneg X, ?_⟩
  by_cases hX2R : 2 * C.R ≤ |X|
  · -- Outside `|X| < 2 R`, `χ X = 0` so `F₀ X = 0`
    rw [hF0_eq X]; unfold familyF0; rw [hχ.2.2.2.2 X hX2R]; simp; linarith
  push Not at hX2R
  set β₀ := y.β 0
  set K₀ := y.K 0
  have hall := hβ_F β₀ ((le_max_left _ _).trans hβ_ge)
  obtain ⟨⟨hb_fast, hb_cp, hb_st, hbC, hb_hf, hb_H, hb_Z, hb_sc, hb_sm, _, hβ1000⟩,
    hNb_bd, hNcold_bd, hNstr_bd, hNtail_bd, hNhot_bd, hCG_bd, hKc_bd, ⟨hKc_log, hKh_log⟩, hB100_bd⟩ := hall
  have hβ0 : 0 < β₀ := by linarith only [hβ1000]
  have hK0 : 0 < K₀ := lt_of_lt_of_le hKm hKlo
  have hst := hSt β₀ hb_st ν hν
  have hCF := hCF_all β₀ hbC ν hν
  set a₀ := refA ν β₀
  set P₀ := refP ν β₀
  set B₀ := (y.state 0).B ρ
  set Δ₀ := deltaScale M₀ ρ a₀ β₀
  have ha0 : 0 < a₀ := by linarith only [hst.1]
  have hP0 : 0 < P₀ := by linarith only [hst.2.2.2.2.2.2.2.1]
  have hP0_geβ : β₀ ≤ P₀ := hst.2.2.2.2.2.1
  have hlogβ0 : 0 < Real.log β₀ := Real.log_pos (by linarith only [hβ1000])
  have hB0_ge : (β₀ / ((ρ : ℝ) * C.Kplus)) ^ pExp ρ ≤ B₀ := by
    unfold B₀ ChartState.B chartB
    exact Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_left hβ0.le (mul_pos hρ0 hK0) (mul_le_mul_of_nonneg_left hKhi hρ0.le))
      (by linarith)
  have hB0_le : B₀ ≤ (β₀ / ((ρ : ℝ) * C.Kminus)) ^ pExp ρ := by
    unfold B₀ ChartState.B chartB
    exact Real.rpow_le_rpow (div_nonneg hβ0.le (mul_nonneg hρ0.le hK0.le))
      (div_le_div_of_nonneg_left hβ0.le (mul_pos hρ0 hKm) (mul_le_mul_of_nonneg_left hKlo hρ0.le))
      (by linarith)
  have hB0_pos : 0 < B₀ := lt_of_lt_of_le (by have := abs_nonneg (Real.log (1 + 4 * C.Xc)); linarith)
    (hB100_bd.trans hB0_ge)
  -- Show `|familyH0 PF β₀ hβ₀ α| ≤ 1 / 4`
  set y₀ := initStateOfAlpha PF β₀ K₀ hβ₀ α
  have hy0_h : |y₀.h| ≤ 1 / 4 := by
    have hΔ0_nn : 0 ≤ Δ₀ := by unfold Δ₀ deltaScale; exact mul_nonneg (M₀.eval_nonneg ha0.le) (Real.rpow_nonneg hβ0.le _)
    have hP0_1 : 1 ≤ P₀ := by linarith only [hP0_geβ, hβ1000]
    have hΔb_le : deltaFlat ρ P₀ Δ₀ ≤ Δ₀ := by
      unfold deltaFlat
      have hpow : P₀ ^ (-omega0 ρ) ≤ 1 := by
        refine Real.rpow_le_one_of_one_le_of_nonpos hP0_1 ?_
        unfold omega0; linarith only [hp1]
      exact mul_le_of_le_one_right hΔ0_nn hpow
    have hPf_rec : Pf.recip a₀ ≤ 1 := Pf.recip_le_one hPf1 ha0.le
    have hPamp_rec : Pamp.recip a₀ ≤ 1 := Pamp.recip_le_one hPamp1 ha0.le
    have hB0_abs : |familyB0 PF β₀ hβ₀ α| ≤ 1 / 8 := by
      unfold familyB0
      have hc1 : (PF.five β₀ hβ₀).pinCoeff .frame1 = 1 := (PF.five β₀ hβ₀).2.2.2.hnorm_frame1
      have hc2 : (PF.five β₀ hβ₀).pinCoeff .frame2 = 1 := (PF.five β₀ hβ₀).2.2.2.hnorm_frame2
      have hcf := hfast β₀ hβ₀ hb_fast
      have hca := hpin_amp β₀ hβ₀ hb_cp
      obtain ⟨hα0, hα1, hα2, hα3⟩ := hα_rng
      have ht0 : |α 0 * (PF.five β₀ hβ₀).pinCoeff .frame1| ≤ 2 * Δ₀ := by
        rw [hc1, mul_one]; exact hα0.trans (by linarith only [hΔb_le])
      have ht1 : |α 1 * (PF.five β₀ hβ₀).pinCoeff .frame2| ≤ 2 * Δ₀ := by
        rw [hc2, mul_one]; exact hα1.trans (by linarith only [hΔb_le])
      have ht2 : |α 2 * (PF.five β₀ hβ₀).pinCoeff .fast| ≤ 2 * C_fast * Δ₀ := by
        rw [abs_mul]
        have hα2' : |α 2| ≤ 2 * Δ₀ := by
          have h1 : 2 * Pf.recip a₀ * Δ₀ / P₀ ≤ 2 * 1 * Δ₀ / 1 :=
            div_le_div₀ (by positivity) (by nlinarith only [hPf_rec, hΔ0_nn]) one_pos hP0_1
          linarith only [hα2, h1]
        calc |α 2| * |(PF.five β₀ hβ₀).pinCoeff .fast| ≤ (2 * Δ₀) * C_fast :=
              mul_le_mul hα2' hcf (abs_nonneg _) (by positivity)
          _ = 2 * C_fast * Δ₀ := by ring
      have ht3 : |α 3 * (PF.five β₀ hβ₀).pinCoeff .amp| ≤ 2 * Ncent.eval a₀ * Δ₀ := by
        rw [abs_mul]
        have hα3' : |α 3| ≤ 2 * P₀ * Δ₀ := by
          have h1 : 2 * Pamp.recip a₀ * P₀ * Δ₀ ≤ 2 * 1 * P₀ * Δ₀ := by
            have : 0 ≤ P₀ * Δ₀ := mul_nonneg hP0.le hΔ0_nn
            nlinarith only [hPamp_rec, this]
          linarith only [hα3, h1]
        calc |α 3| * |(PF.five β₀ hβ₀).pinCoeff .amp|
            ≤ (2 * P₀ * Δ₀) * (Ncent.eval a₀ / P₀) :=
              mul_le_mul hα3' hca (abs_nonneg _) (by positivity)
          _ = 2 * Ncent.eval a₀ * Δ₀ := by field_simp [hP0.ne']
      have hsum : |familyB0 PF β₀ hβ₀ α| ≤ Nb.eval a₀ * β₀ ^ (-(pExp ρ - 1)) := by
        have htri : |α 0 * (PF.five β₀ hβ₀).pinCoeff .frame1 + α 1 * (PF.five β₀ hβ₀).pinCoeff .frame2 +
            α 2 * (PF.five β₀ hβ₀).pinCoeff .fast + α 3 * (PF.five β₀ hβ₀).pinCoeff .amp| ≤
            |α 0 * (PF.five β₀ hβ₀).pinCoeff .frame1| + |α 1 * (PF.five β₀ hβ₀).pinCoeff .frame2| +
            |α 2 * (PF.five β₀ hβ₀).pinCoeff .fast| + |α 3 * (PF.five β₀ hβ₀).pinCoeff .amp| := by
          have t1 := abs_add_le (α 0 * (PF.five β₀ hβ₀).pinCoeff .frame1 +
            α 1 * (PF.five β₀ hβ₀).pinCoeff .frame2 + α 2 * (PF.five β₀ hβ₀).pinCoeff .fast)
            (α 3 * (PF.five β₀ hβ₀).pinCoeff .amp)
          have t2 := abs_add_le (α 0 * (PF.five β₀ hβ₀).pinCoeff .frame1 +
            α 1 * (PF.five β₀ hβ₀).pinCoeff .frame2) (α 2 * (PF.five β₀ hβ₀).pinCoeff .fast)
          have t3 := abs_add_le (α 0 * (PF.five β₀ hβ₀).pinCoeff .frame1)
            (α 1 * (PF.five β₀ hβ₀).pinCoeff .frame2)
          linarith only [t1, t2, t3]
        have heq : 2 * Δ₀ + 2 * Δ₀ + 2 * C_fast * Δ₀ + 2 * Ncent.eval a₀ * Δ₀ =
            Nb.eval a₀ * β₀ ^ (-(pExp ρ - 1)) := by
          simp only [Nb, Δ₀, deltaScale, PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const,
            PosPoly.eval_smulPos]
          have hexp : (1 : ℝ) - pExp ρ = -(pExp ρ - 1) := by ring
          rw [hexp]; ring
        unfold familyB0; linarith only [htri, ht0, ht1, ht2, ht3, heq]
      exact hsum.trans ((mul_le_mul_of_nonneg_right (Nb.eval_mono ha0.le hst.2.2.1)
        (Real.rpow_nonneg hβ0.le _)).trans hNb_bd)
    change |Real.log (1 + 2 * familyB0 PF β₀ hβ₀ α) / 2| ≤ 1 / 4
    rw [abs_div, abs_two]
    have h2b : |(1 + 2 * familyB0 PF β₀ hβ₀ α) - 1| ≤ 1 / 4 := by
      rw [add_sub_cancel_left, abs_mul, abs_two]; linarith only [hB0_abs]
    have hlog := abs_log_le_two_mul (h2b.trans (by norm_num))
    linarith only [hlog, h2b]
  -- Split by `|X| / y₀.lam ρ ≥ 2 * C.Xc` vs `< 2 * C.Xc`
  have hlam0_pos : 0 < y₀.lam ρ := Real.exp_pos _
  have hlam_pos : 0 < (y.state 0).lam ρ := Real.exp_pos _
  by_cases hfar : 2 * C.Xc ≤ |X| / y₀.lam ρ
  · -- Case 1: `x' = |X| / y₀.lam ρ ≥ 2 * C.Xc`: `z.1 x' = 0` and hot fuel tail `f(x') ≤ 50 e`
    set x' := |X| / y₀.lam ρ
    have hx'10 : 10 ≤ x' := by linarith only [hXc5, hfar]
    have hx'0 : 0 < x' := by linarith only [hx'10]
    have hz1_zero : (familyZ PF C β₀ hβ₀ α).1 x' = 0 := by
      unfold familyZ truncOp
      dsimp only
      rw [(isKappa1_kappa1Cutoff C.Xc).2.2.2 x' (by linarith only [hXc5, hfar]), zero_mul, zero_mul]
    rw [hF0_eq X]; unfold familyF0; dsimp only
    change (ν⁻¹ / y₀.q) * χ X * (profF ν β₀ x' + (familyZ PF C β₀ hβ₀ α).1 x') ≤ 8 * C.Kplus
    rw [hz1_zero, add_zero]
    -- Bound `profF ν β₀ x' ≤ 50 * ν * P₀^{-3} * x'^{μ/a}` via `hot_fuel_profile_family`
    obtain ⟨hα0, hα4, hhf⟩ := hHF_all β₀ hb_hf ν hν
    obtain ⟨hyZ, hyZ0⟩ := hZ_all β₀ hb_Z ν hν
    have hx'_cut : aR β₀ (mZero canonK canonK' β₀ ν) +
        20 * (1 + 3) * Real.log (Pstar (famA canonK canonK' ν β₀)) /
          Pstar (famA canonK canonK' ν β₀) ≤ x' := by
      have hR2 : aR β₀ (mZero canonK canonK' β₀ ν) < 2 := by
        obtain ⟨F_sc, _, _, _, _, _⟩ := hSc_all β₀ hb_sc ν hν _ hyZ hyZ0
        exact F_sc.hR2
      have h80 : 20 * (1 + 3) * Real.log P₀ / P₀ ≤ 1 := by
        have hsq_pos : 0 < √P₀ := Real.sqrt_pos.mpr hP0
        have hsq_ge : (160 : ℝ) ≤ √P₀ := (Real.le_sqrt' (by norm_num)).mpr (by
          have hP8 := hst.2.2.2.2.2.2.2.1; norm_num; linarith only [hP8])
        have h1 : Real.log P₀ = 2 * Real.log (√P₀) := by rw [Real.log_sqrt hP0.le]; ring
        have h2 := Real.log_le_sub_one_of_pos hsq_pos
        have h3 : √P₀ * √P₀ = P₀ := Real.mul_self_sqrt hP0.le
        have h4 : 160 * √P₀ ≤ √P₀ * √P₀ := mul_le_mul_of_nonneg_right hsq_ge hsq_pos.le
        rw [div_le_one hP0]; linarith only [h1, h2, h3, h4]
      change aR β₀ (mZero canonK canonK' β₀ ν) + 20 * (1 + 3) * Real.log P₀ / P₀ ≤ x'
      linarith only [hR2, h80, hx'10]
    have hpt := hhf x' hx'_cut
    have hE_lo : P₀ ^ 2 / (50 * x' ^ 2) ≤ Real.exp (asmW canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x') :=
      hpt.1
    have hr_hi : profR canonK canonK' ν β₀ x' ≤ P₀ ^ (-(1 : ℝ)) * x' ^ (-2 + refMu ν β₀ / a₀) :=
      hpt.2.2.2.2.2.1
    have hf_le : profF ν β₀ x' ≤ 50 * ν * P₀ ^ (-(3 : ℝ)) * x' ^ (refMu ν β₀ / a₀) := by
      have hf_eq : profF ν β₀ x' = asmF canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x' := by
        show asmF canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) |x'| = _; rw [abs_of_pos hx'0]
      have hr_eq : profR canonK canonK' ν β₀ x' =
          ν⁻¹ * Real.exp (asmW canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x') * profF ν β₀ x' := by
        rw [hf_eq]; unfold profR; simp [one_div]
      have hf0 : 0 ≤ profF ν β₀ x' := (hst.2.2.2.2.2.2.2.2.2.2.1 x' hx'0.le).1.le
      have hprod : ν⁻¹ * (P₀ ^ 2 / (50 * x' ^ 2)) * profF ν β₀ x' ≤
          P₀ ^ (-(1 : ℝ)) * x' ^ (-2 + refMu ν β₀ / a₀) := by
        calc ν⁻¹ * (P₀ ^ 2 / (50 * x' ^ 2)) * profF ν β₀ x'
            ≤ ν⁻¹ * Real.exp (asmW canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x') * profF ν β₀ x' :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE_lo (by positivity)) hf0
          _ = profR canonK canonK' ν β₀ x' := hr_eq.symm
          _ ≤ P₀ ^ (-(1 : ℝ)) * x' ^ (-2 + refMu ν β₀ / a₀) := hr_hi
      have hcoeff_pos : 0 < ν⁻¹ * (P₀ ^ 2 / (50 * x' ^ 2)) := by positivity
      have hdiv := (le_div_iff₀' hcoeff_pos).mpr hprod
      refine hdiv.trans_eq ?_
      have hP3 : P₀ ^ (-(3 : ℝ)) = P₀ ^ (-(1 : ℝ)) / P₀ ^ 2 := by
        rw [Real.rpow_neg hP0.le, Real.rpow_neg_one, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]
        field_simp [hP0.ne']
      have hx_split : x' ^ (-2 + refMu ν β₀ / a₀) = x' ^ (refMu ν β₀ / a₀) / x' ^ 2 := by
        rw [Real.rpow_add hx'0, Real.rpow_neg hx'0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]
        field_simp [hx'0.ne']
      rw [hP3, hx_split]; field_simp [hν0.ne', hP0.ne', hx'0.ne']
    -- Bound `(refMu ν β₀ / a₀) * log x' ≤ 1` using `hpL : pExp ρ < ν⁻¹`!
    have hx'_pow_le : x' ^ (refMu ν β₀ / a₀) ≤ Real.exp 1 := by
      rw [Real.rpow_def_of_pos hx'0]
      apply Real.exp_le_exp.mpr
      have hlog_x' : Real.log x' ≤ |Real.log (2 * C.R)| + 1 + B₀ := by
        have hlt : x' ≤ 2 * C.R / y₀.lam ρ := div_le_div_of_nonneg_right hX2R.le hlam0_pos.le
        have h1 := Real.log_le_log hx'0 hlt
        have h2R : Real.log (2 * C.R / y₀.lam ρ) = Real.log (2 * C.R) - Real.log (y₀.lam ρ) :=
          Real.log_div (by positivity) hlam0_pos.ne'
        rw [h2R] at h1
        have hlog_lam : Real.log (y₀.lam ρ) = (calW β₀ - B₀) / 2 + y₀.h := Real.log_exp _
        have hcalW_nn : 0 ≤ calW β₀ := by
          unfold calW
          have hlog1 : 1 ≤ Real.log β₀ := by
            have := Real.log_le_log (Real.exp_pos 1)
              (Real.exp_one_lt_d9.le.trans (by linarith only [hβ1000] : (2.7182818286 : ℝ) ≤ β₀))
            rwa [Real.log_exp] at this
          have : 0 ≤ Real.log (Real.log β₀) := Real.log_nonneg hlog1
          linarith only [hlog1, this]
        linarith only [h1, hlog_lam, hcalW_nn, le_abs_self (Real.log (2 * C.R)), (abs_le.mp hy0_h).1, hB0_pos]
      have hlog_x'_nn : 0 ≤ Real.log x' := Real.log_nonneg (by linarith only [hx'10])
      have hmu_le : refMu ν β₀ / a₀ ≤ 16 * Real.exp 7 * a₀ ^ 3 * β₀ ^ (-ν⁻¹) := by
        have hmuP : refMu ν β₀ * P₀ ≤ 16 * Real.exp 7 * a₀ ^ 3 * β₀ ^ (1 - 1 / ν) := hCF.hmuP
        have h1 : refMu ν β₀ ≤ 16 * Real.exp 7 * a₀ ^ 3 * β₀ ^ (-ν⁻¹) := by
          have h2 : refMu ν β₀ * β₀ ≤ 16 * Real.exp 7 * a₀ ^ 3 * β₀ ^ (1 - 1 / ν) :=
            (mul_le_mul_of_nonneg_left hP0_geβ hCF.hmu.le).trans hmuP
          have h3 := (le_div_iff₀ hβ0).mpr h2
          refine h3.trans_eq ?_
          rw [show (1 : ℝ) - 1 / ν = 1 + (-ν⁻¹) by rw [one_div]; ring,
            Real.rpow_add hβ0, Real.rpow_one]
          field_simp [hβ0.ne']
        have ha1 : 1 ≤ a₀ := by linarith only [hst.1]
        exact (div_le_self hCF.hmu.le ha1).trans h1
      have hlog_le_βp : Real.log x' ≤ (|Real.log (2 * C.R)| + 1 + (1 / ((ρ : ℝ) * C.Kminus)) ^ pExp ρ) *
          β₀ ^ pExp ρ := by
        have hβp1 : 1 ≤ β₀ ^ pExp ρ := Real.one_le_rpow (by linarith only [hβ1000]) (by linarith)
        have hB0_eq : (β₀ / ((ρ : ℝ) * C.Kminus)) ^ pExp ρ =
            (1 / ((ρ : ℝ) * C.Kminus)) ^ pExp ρ * β₀ ^ pExp ρ := by
          rw [show β₀ / ((ρ : ℝ) * C.Kminus) = (1 / ((ρ : ℝ) * C.Kminus)) * β₀ by ring,
            Real.mul_rpow (by positivity) hβ0.le]
        have hc_nn : 0 ≤ |Real.log (2 * C.R)| + 1 := by positivity
        nlinarith only [hlog_x', hB0_le, hB0_eq, hβp1, hc_nn]
      have hprod_le : (refMu ν β₀ / a₀) * Real.log x' ≤
          Ntail.eval a₀ * β₀ ^ (-(ν⁻¹ - pExp ρ)) := by
        have h1 := mul_le_mul hmu_le hlog_le_βp hlog_x'_nn (by positivity)
        refine h1.trans ?_
        have hrpow : β₀ ^ (-ν⁻¹) * β₀ ^ pExp ρ = β₀ ^ (-(ν⁻¹ - pExp ρ)) := by
          rw [← Real.rpow_add hβ0]; congr 1; ring
        have heq : 16 * Real.exp 7 * a₀ ^ 3 * β₀ ^ (-ν⁻¹) *
            ((|Real.log (2 * C.R)| + 1 + (1 / ((ρ : ℝ) * C.Kminus)) ^ pExp ρ) * β₀ ^ pExp ρ) =
            (16 * Real.exp 7 * (|Real.log (2 * C.R)| + 1 + (1 / ((ρ : ℝ) * C.Kminus)) ^ pExp ρ) *
              a₀ ^ 3) * β₀ ^ (-(ν⁻¹ - pExp ρ)) := by
          rw [← hrpow]; ring
        rw [heq]
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hβ0.le _)
        rw [PosPoly.eval_oneAddPow]
        have ha_cube : a₀ ^ 3 ≤ (1 + a₀) ^ 3 := pow_le_pow_left₀ ha0.le (by linarith) 3
        exact mul_le_mul_of_nonneg_left ha_cube (by positivity)
      rw [mul_comm]
      exact hprod_le.trans ((mul_le_mul_of_nonneg_right (Ntail.eval_mono ha0.le hst.2.2.1)
        (Real.rpow_nonneg hβ0.le _)).trans hNtail_bd)
    have hf_le_150 : profF ν β₀ x' ≤ 150 := by
      have hP3_le : P₀ ^ (-(3 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hP0_geβ, hβ1000]) (by norm_num)
      have he3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
      have h1 : 50 * ν * P₀ ^ (-(3 : ℝ)) ≤ 50 := by nlinarith only [hP3_le, hν2, hν0]
      calc profF ν β₀ x' ≤ 50 * ν * P₀ ^ (-(3 : ℝ)) * x' ^ (refMu ν β₀ / a₀) := hf_le
        _ ≤ 50 * 3 := mul_le_mul h1 (hx'_pow_le.trans he3) (Real.rpow_nonneg hx'0.le _) (by norm_num)
        _ = 150 := by norm_num
    have hq_eq : ν⁻¹ / y₀.q = K₀ / (ν * β₀) := by
      change ν⁻¹ / (β₀ / K₀) = _; field_simp [hν0.ne', hβ0.ne', hK0.ne']
    rw [hq_eq]
    have hχ_le : χ X ≤ 1 := (hχ.2.2.1 X).2
    have hχ_nn : 0 ≤ χ X := (hχ.2.2.1 X).1
    have hK_div : K₀ / (ν * β₀) * 150 ≤ 8 * C.Kplus := by
      have h1 : K₀ / (ν * β₀) * 150 ≤ C.Kplus / (1 / 2 * 1000) * 150 := by
        apply mul_le_mul_of_nonneg_right _ (by norm_num)
        exact (div_le_div_of_nonneg_right hKhi (by positivity)).trans
          (div_le_div_of_nonneg_left hKp.le (by norm_num) (by nlinarith only [hν1, hβ1000]))
      linarith only [h1, hKp]
    have hprod_le : K₀ / (ν * β₀) * χ X * profF ν β₀ x' ≤ K₀ / (ν * β₀) * 1 * 150 := by
      apply mul_le_mul _ hf_le_150 (hst.2.2.2.2.2.2.2.2.2.2.1 x' hx'0.le).1.le (by positivity)
      exact mul_le_mul_of_nonneg_left hχ_le (by positivity)
    linarith only [hprod_le, hK_div]
  -- Case 2: `|X| / y₀.lam ρ < 2 * C.Xc`, so `x := |X| / (y.state 0).lam ρ ≤ 4 * C.Xc`
  push Not at hfar
  set x := |X| / (y.state 0).lam ρ
  have hx0 : 0 ≤ x := div_nonneg (abs_nonneg X) hlam_pos.le
  have hlam_ratio : y₀.lam ρ / (y.state 0).lam ρ ≤ 2 := by
    have heq : y₀.lam ρ / (y.state 0).lam ρ = Real.exp (y₀.h - y.h 0) := by
      unfold ChartState.lam
      rw [← Real.exp_sub]
      congr 1
      change (calW β₀ - chartB ρ β₀ K₀) / 2 + y₀.h - ((calW β₀ - chartB ρ β₀ K₀) / 2 + y.h 0) = _
      ring
    rw [heq]
    have hdiff : y₀.h - y.h 0 ≤ 1 / 2 := by linarith only [(abs_le.mp hy0_h).2, (abs_le.mp hh0).1]
    have he2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]
    exact (Real.exp_le_exp.mpr hdiff).trans he2
  have hx_le_4Xc : x ≤ 4 * C.Xc := by
    have h1 : x = (|X| / y₀.lam ρ) * (y₀.lam ρ / (y.state 0).lam ρ) := by
      dsimp only [x]; field_simp [hlam0_pos.ne', hlam_pos.ne']
    rw [h1]
    have h2 : (|X| / y₀.lam ρ) * (y₀.lam ρ / (y.state 0).lam ρ) ≤ (2 * C.Xc) * 2 :=
      mul_le_mul hfar.le hlam_ratio (by positivity) (by positivity)
    linarith only [h2]
  -- Express `F₀ X` in terms of `(y.state 0).fullFuel ν ρ F x`:
  -- `F₀ X = F₀ |X| = F 0 |X| = F (y.τ 0) ((y.state 0).lam ρ * x) = fullFuel x / ((y.state 0).q * ν)`
  have hfull_eq : (y.state 0).fullFuel ν ρ F x = (y.state 0).q * ν * F₀ X := by
    have hx_mul : (y.state 0).lam ρ * x = |X| := mul_div_cancel₀ _ hlam_pos.ne'
    unfold ChartState.fullFuel
    rw [hx_mul]
    have hτ_eq : (y.state 0).τ = 0 := hτ0
    rw [hτ_eq, hF_init]
    congr 1
    rcases le_total 0 X with hXnn | hXnp
    · rw [abs_of_nonneg hXnn]
    · rw [abs_of_nonpos hXnp, hAdmF.even]
  have hqν_ge : β₀ / (2 * C.Kplus) ≤ (y.state 0).q * ν := by
    change β₀ / (2 * C.Kplus) ≤ (β₀ / K₀) * ν
    rw [div_mul_eq_mul_div]
    have h1 : β₀ * (1 / 2) ≤ β₀ * ν := by nlinarith only [hβ0, hν1]
    have h2 : β₀ * (1 / 2) / K₀ ≤ β₀ * ν / K₀ := div_le_div_of_nonneg_right h1 hK0.le
    have h3 : β₀ / (2 * C.Kplus) ≤ β₀ * (1 / 2) / K₀ := by
      rw [show β₀ * (1 / 2) / K₀ = β₀ / (2 * K₀) by ring]
      exact div_le_div_of_nonneg_left hβ0.le (by positivity) (by linarith only [hKhi])
    exact h3.trans h2
  -- It suffices to prove `(y.state 0).fullFuel ν ρ F x ≤ 4 * β₀`!
  suffices hff : (y.state 0).fullFuel ν ρ F x ≤ 4 * β₀ by
    rw [hfull_eq] at hff
    have hqν_pos : 0 < (y.state 0).q * ν := lt_of_lt_of_le (by positivity) hqν_ge
    have h1 : F₀ X ≤ 4 * β₀ / ((y.state 0).q * ν) := (le_div_iff₀' hqν_pos).mpr hff
    have h2 : 4 * β₀ / ((y.state 0).q * ν) ≤ 4 * β₀ / (β₀ / (2 * C.Kplus)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hqν_ge
    have h3 : 4 * β₀ / (β₀ / (2 * C.Kplus)) = 8 * C.Kplus := by field_simp [hβ0.ne']; ring
    linarith only [h1, h2, h3]
  -- Split `x ∈ [0, 4 * C.Xc]` into cold `[0, ζ₀]`, strip `[ζ₀, bh₀]`, hot `[bh₀, 4 * C.Xc]`
  set ζ₀ := cutPoint (-C.Kc) P₀
  set bh₀ := cutPoint C.Kh P₀
  have hc0 := innerC0_bounds
  have hζ₀_pos : 1 / 2 ≤ ζ₀ := by
    unfold ζ₀ cutPoint
    have hP0_le6 : P₀ ≤ 6 * β₀ * Real.log β₀ := by nlinarith only [hst.2.2.2.2.2.2.1, hst.2.2.1, hβ0]
    have hlogP_le : Real.log P₀ ≤ Real.log (6 * β₀ * Real.log β₀) := Real.log_le_log hP0 hP0_le6
    have hlogP_nn : 0 ≤ Real.log P₀ := Real.log_nonneg (by linarith only [hP0_geβ, hβ1000])
    have h1 : |(-C.Kc) * Real.log P₀ - innerC0| ≤ (|C.Kc| + 20) * Real.log (6 * β₀ * Real.log β₀) := by
      have hlog6_ge1 : 1 ≤ Real.log (6 * β₀ * Real.log β₀) := by
        have hlog1 : 1 ≤ Real.log β₀ := by
          have := Real.log_le_log (Real.exp_pos 1)
            (Real.exp_one_lt_d9.le.trans (by linarith only [hβ1000] : (2.7182818286 : ℝ) ≤ β₀))
          rwa [Real.log_exp] at this
        have h6 : Real.exp 1 ≤ 6 * β₀ * Real.log β₀ := by nlinarith [Real.exp_one_lt_d9]
        have := Real.log_le_log (Real.exp_pos 1) h6
        rwa [Real.log_exp] at this
      have ha : |(-C.Kc) * Real.log P₀| ≤ |C.Kc| * Real.log (6 * β₀ * Real.log β₀) := by
        rw [abs_mul, abs_neg, abs_of_nonneg hlogP_nn]
        exact mul_le_mul_of_nonneg_left hlogP_le (abs_nonneg _)
      have hb : |innerC0| ≤ 2 := abs_le.mpr ⟨by linarith only [hc0.1], by linarith only [hc0.2]⟩
      have ht := abs_sub ((-C.Kc) * Real.log P₀) innerC0
      nlinarith only [ht, ha, hb, hlog6_ge1]
    have h2 : |(-C.Kc) * Real.log P₀ - innerC0| / P₀ ≤ 1 / 4 := by
      have hlog1 : 1 ≤ Real.log β₀ := by
        have := Real.log_le_log (Real.exp_pos 1)
          (Real.exp_one_lt_d9.le.trans (by linarith only [hβ1000] : (2.7182818286 : ℝ) ≤ β₀))
        rwa [Real.log_exp] at this
      have hlog6_nn : 0 ≤ Real.log (6 * β₀ * Real.log β₀) :=
        Real.log_nonneg (by nlinarith only [hlog1, hβ1000])
      have h1' : (|C.Kc| + 20) * Real.log (6 * β₀ * Real.log β₀) ≤
          (|C.Kc| + |C.Kh| + 20) * Real.log (6 * β₀ * Real.log β₀) := by
        have : 0 ≤ |C.Kh| := abs_nonneg _
        nlinarith only [hlog6_nn, this]
      have hnum_nn : 0 ≤ (|C.Kc| + |C.Kh| + 20) * Real.log (6 * β₀ * Real.log β₀) :=
        mul_nonneg (by positivity) hlog6_nn
      calc |(-C.Kc) * Real.log P₀ - innerC0| / P₀
          ≤ (|C.Kc| + |C.Kh| + 20) * Real.log (6 * β₀ * Real.log β₀) / β₀ :=
            (div_le_div_of_nonneg_right (h1.trans h1') hP0.le).trans
              (div_le_div_of_nonneg_left hnum_nn hβ0 hP0_geβ)
        _ = (|C.Kc| + |C.Kh| + 20) * (Real.log (6 * β₀ * Real.log β₀) / β₀) := by ring
        _ ≤ 1 / 4 := hKc_bd
    have h2' : |((-C.Kc) * Real.log P₀ - innerC0) / P₀| ≤ 1 / 4 := by
      rwa [abs_div, abs_of_pos hP0]
    have h3 := (abs_le.mp h2').1
    linarith only [h3]
  have hlogP_ge_logβ : Real.log β₀ ≤ Real.log P₀ := Real.log_le_log hβ0 hP0_geβ
  have hζ₀_le1 : ζ₀ ≤ 1 := by
    unfold ζ₀ cutPoint
    have hKcP : 5 / 4 ≤ C.Kc * Real.log P₀ :=
      hKc_log.trans (mul_le_mul_of_nonneg_left hlogP_ge_logβ C.hKc.le)
    have hneg : (-C.Kc) * Real.log P₀ - innerC0 ≤ 0 := by linarith only [hKcP, hc0.1]
    have hdiv : ((-C.Kc) * Real.log P₀ - innerC0) / P₀ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hneg hP0.le
    linarith only [hdiv]
  have hKh0 : 0 < C.Kh := by linarith [C.hKf, C.hKh]
  have hζ₀_le_bh₀ : ζ₀ ≤ bh₀ := cutPoint_mono (by linarith only [hP0_geβ, hβ1000]) (by linarith [C.hKc, hKh0])
  rcases le_or_gt x ζ₀ with hx_cold | hx_not_cold
  · -- Subcase 2a: Cold `0 ≤ x ≤ ζ₀`
    have hfu : (y.state 0).fullFuel ν ρ F x = profF ν β₀ x + (y.state 0).rawZu ν ρ F x := by
      unfold ChartState.fullFuel ChartState.rawZu; dsimp only [ChartTraj.state]; ring
    rw [hfu]
    -- Reference fuel `profF ν β₀ x ≤ 3 * β₀`
    have hf_le : profF ν β₀ x ≤ 3 * β₀ := by
      have hf1 := (hst.2.2.2.2.2.2.2.2.2.2.1 x hx0).2
      have hlog1 : 1 ≤ Real.log β₀ := by
        have := Real.log_le_log (Real.exp_pos 1)
          (Real.exp_one_lt_d9.le.trans (by linarith only [hβ1000] : (2.7182818286 : ℝ) ≤ β₀))
        rwa [Real.log_exp] at this
      have hCGβ : (CG * 3 + 10) * Real.log β₀ ≤ β₀ := by
        have h1 : (CG * 3 + 10) * Real.log β₀ / β₀ ≤ 1 := by rwa [mul_div_assoc]
        exact (div_le_one hβ0).mp h1
      have ha3 : a₀ ≤ 3 * Real.log β₀ := hst.2.2.1
      nlinarith only [hf1, hCGβ, ha3, hCG_nn, hx_cold, hζ₀_le1, hlog1]
    -- MVT on `[x, ζ₀] ⊆ [0, ζ₀]` for `u = (y.state 0).rawZu ν ρ F`
    set u := (y.state 0).rawZu ν ρ F
    have hu_diff : Differentiable ℝ u := by
      have hu_eq : u = fun t => (y.state 0).q * ν * F₀ ((y.state 0).lam ρ * t) - profF ν β₀ t := by
        funext t; unfold u ChartState.rawZu; dsimp only [ChartTraj.state]; rw [hτ0, hF_init]
      rw [hu_eq]
      have h1 : Differentiable ℝ (fun t => (y.state 0).q * ν * F₀ ((y.state 0).lam ρ * t)) :=
        (hAdmF.smooth.differentiable (by simp)).comp (differentiable_id.const_mul _) |>.const_mul _
      have h2 : Differentiable ℝ (profF ν β₀) :=
        (hSm_all ν hν β₀ hb_sm).2.1.differentiable (by simp)
      exact h1.sub h2
    have hNcold_le : Ncold.eval a₀ * β₀ ^ (-(pExp ρ - 1)) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_right (Ncold.eval_mono ha0.le hst.2.2.1)
        (Real.rpow_nonneg hβ0.le _)).trans hNcold_bd
    have hdu_bd : ∀ t ∈ Icc x ζ₀, ‖deriv u t‖ ≤ β₀ / 2 := by
      intro t ht
      rw [Real.norm_eq_abs]
      have ht0 : t ∈ Icc 0 ζ₀ := ⟨hx0.trans ht.1, ht.2⟩
      have hN1 := (hN15.1.2 t ht0).2.2.1
      have hgw_ge : Real.exp (-(a₀ / (2 * ν))) ≤ gwNu a₀ ν t := by
        unfold gwNu
        apply Real.exp_le_exp.mpr
        have ht1 : t ^ 2 ≤ 1 := by nlinarith only [ht0.1, ht0.2, hζ₀_le1]
        have hpos : 0 ≤ a₀ / (2 * ν) := by positivity
        have heq : -(a₀ / ν * t ^ 2) / 2 = -(a₀ / (2 * ν)) * t ^ 2 := by ring
        rw [heq]; nlinarith only [ht1, hpos]
      have hmu_bd := (hst.2.2.2.2.2.2.2.2.2.2.2.1).2
      have hprod : Real.exp (-(a₀ / (2 * ν))) * |deriv u t| ≤
          Nn.eval a₀ * (2 * a₀ * √(2 * a₀ / (π * ν)) * Real.exp (-(a₀ / (2 * ν)))) * P₀ * Δ₀ := by
        have h1 : Real.exp (-(a₀ / (2 * ν))) * |deriv u t| ≤ gwNu a₀ ν t * |deriv u t| :=
          mul_le_mul_of_nonneg_right hgw_ge (abs_nonneg _)
        have hΔ0_nn : 0 ≤ Δ₀ := by unfold Δ₀ deltaScale; exact mul_nonneg (M₀.eval_nonneg ha0.le) (Real.rpow_nonneg hβ0.le _)
        have h2 : Nn.eval a₀ * refMu ν β₀ * P₀ * Δ₀ ≤
            Nn.eval a₀ * (2 * a₀ * √(2 * a₀ / (π * ν)) * Real.exp (-(a₀ / (2 * ν)))) * P₀ * Δ₀ := by
          apply mul_le_mul_of_nonneg_right _ hΔ0_nn
          apply mul_le_mul_of_nonneg_right _ hP0.le
          exact mul_le_mul_of_nonneg_left hmu_bd (Nn.eval_nonneg ha0.le)
        exact h1.trans (hN1.trans h2)
      have hdu1 : |deriv u t| ≤ Nn.eval a₀ * (2 * a₀ * √(2 * a₀ / (π * ν))) * P₀ * Δ₀ := by
        have hexp_pos : 0 < Real.exp (-(a₀ / (2 * ν))) := Real.exp_pos _
        have hrhs : Nn.eval a₀ * (2 * a₀ * √(2 * a₀ / (π * ν)) * Real.exp (-(a₀ / (2 * ν)))) * P₀ * Δ₀ =
            Real.exp (-(a₀ / (2 * ν))) * (Nn.eval a₀ * (2 * a₀ * √(2 * a₀ / (π * ν))) * P₀ * Δ₀) := by ring
        rw [hrhs] at hprod
        exact le_of_mul_le_mul_left hprod hexp_pos
      have hsqrt_split : √(2 * a₀ / (π * ν)) = √(2 / (π * ν)) * √a₀ := by
        rw [show 2 * a₀ / (π * ν) = (2 / (π * ν)) * a₀ by ring, Real.sqrt_mul (by positivity)]
      have hP_le : P₀ ≤ 2 * β₀ * a₀ := hst.2.2.2.2.2.2.1
      have ha_cub : a₀ ^ 2 * √a₀ ≤ (1 + a₀) ^ 3 := by
        have hs : √a₀ ≤ 1 + a₀ := by
          have hsq : 0 ≤ (√a₀ - 1) ^ 2 := sq_nonneg _
          have hs2 : √a₀ ^ 2 = a₀ := Real.sq_sqrt ha0.le
          nlinarith only [hsq, hs2]
        have ha2 : a₀ ^ 2 ≤ (1 + a₀) ^ 2 := pow_le_pow_left₀ ha0.le (by linarith) 2
        calc a₀ ^ 2 * √a₀ ≤ (1 + a₀) ^ 2 * (1 + a₀) := mul_le_mul ha2 hs (Real.sqrt_nonneg _) (by positivity)
          _ = (1 + a₀) ^ 3 := by ring
      have hΔ0_nn : 0 ≤ Δ₀ := by unfold Δ₀ deltaScale; exact mul_nonneg (M₀.eval_nonneg ha0.le) (Real.rpow_nonneg hβ0.le _)
      have hdu2 : Nn.eval a₀ * (2 * a₀ * √(2 * a₀ / (π * ν))) * P₀ * Δ₀ ≤
          (Ncold.eval a₀ * β₀ ^ (-(pExp ρ - 1))) * β₀ := by
        have hstep1 : Nn.eval a₀ * (2 * a₀ * √(2 * a₀ / (π * ν))) * P₀ * Δ₀ ≤
            Nn.eval a₀ * (2 * a₀ * √(2 * a₀ / (π * ν))) * (2 * β₀ * a₀) * Δ₀ := by
          apply mul_le_mul_of_nonneg_right _ hΔ0_nn
          exact mul_le_mul_of_nonneg_left hP_le (mul_nonneg (Nn.eval_nonneg ha0.le) (by positivity))
        refine hstep1.trans ?_
        rw [hsqrt_split]
        have hLHS : Nn.eval a₀ * (2 * a₀ * (√(2 / (π * ν)) * √a₀)) * (2 * β₀ * a₀) * Δ₀ =
            (Nn.eval a₀ * M₀.eval a₀) * (4 * √(2 / (π * ν)) * (a₀ ^ 2 * √a₀)) *
              β₀ ^ (-(pExp ρ - 1)) * β₀ := by
          unfold Δ₀ deltaScale
          rw [show (1 : ℝ) - pExp ρ = -(pExp ρ - 1) by ring]; ring
        rw [hLHS]
        have hfac : 4 * √(2 / (π * ν)) * (a₀ ^ 2 * √a₀) ≤
            1 + 16 * √(2 / (π * ν)) * (1 + a₀) ^ 3 := by
          have h1 : 4 * √(2 / (π * ν)) * (a₀ ^ 2 * √a₀) ≤ 4 * √(2 / (π * ν)) * (1 + a₀) ^ 3 :=
            mul_le_mul_of_nonneg_left ha_cub (by positivity)
          have h2 : 0 ≤ √(2 / (π * ν)) * (1 + a₀) ^ 3 := by positivity
          linarith only [h1, h2]
        have hRHS : (Ncold.eval a₀ * β₀ ^ (-(pExp ρ - 1))) * β₀ =
            (Nn.eval a₀ * M₀.eval a₀) * (1 + 16 * √(2 / (π * ν)) * (1 + a₀) ^ 3) *
              β₀ ^ (-(pExp ρ - 1)) * β₀ := by
          simp only [Ncold, PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const,
            PosPoly.eval_oneAddPow]
        rw [hRHS]
        apply mul_le_mul_of_nonneg_right _ hβ0.le
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hβ0.le _)
        exact mul_le_mul_of_nonneg_left hfac (mul_nonneg (Nn.eval_nonneg ha0.le) (M₀.eval_nonneg ha0.le))
      nlinarith only [hdu1, hdu2, hNcold_le, hβ0]
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := u) (f' := deriv u) (s := Icc x ζ₀) (C := β₀ / 2)
      (fun t _ => (hu_diff t).hasDerivAt.hasDerivWithinAt) hdu_bd (convex_Icc x ζ₀)
      (right_mem_Icc.mpr hx_cold) (left_mem_Icc.mpr hx_cold)
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    have hdiff_le : |u x - u ζ₀| ≤ β₀ / 2 := by
      have hlen : |x - ζ₀| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith only [hx0, hx_cold, hζ₀_le1]
      nlinarith only [hmvt, hlen, hβ0]
    have huζ_le : |u ζ₀| ≤ 1 / 2 := by
      have hN2ζ := hN15.2.1 ζ₀ ⟨le_rfl, hζ₀_le_bh₀⟩
      have h1 : |u ζ₀| ≤ Nn.eval a₀ * Δ₀ := le_trans (le_add_of_nonneg_right (abs_nonneg _)) hN2ζ.1
      have h2 : Nn.eval a₀ * Δ₀ ≤ Ncold.eval a₀ * β₀ ^ (-(pExp ρ - 1)) := by
        unfold Δ₀ deltaScale
        rw [show (1 : ℝ) - pExp ρ = -(pExp ρ - 1) by ring]
        simp only [Ncold, PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const, PosPoly.eval_oneAddPow]
        have hpos : 0 ≤ 16 * √(2 / (π * ν)) * (1 + a₀) ^ 3 := by positivity
        have hm : 0 ≤ Nn.eval a₀ * M₀.eval a₀ := mul_nonneg (Nn.eval_nonneg ha0.le) (M₀.eval_nonneg ha0.le)
        have h3 : Nn.eval a₀ * M₀.eval a₀ ≤
            Nn.eval a₀ * M₀.eval a₀ * (1 + 16 * √(2 / (π * ν)) * (1 + a₀) ^ 3) := by
          nlinarith only [hpos, hm]
        calc Nn.eval a₀ * (M₀.eval a₀ * β₀ ^ (-(pExp ρ - 1)))
            = (Nn.eval a₀ * M₀.eval a₀) * β₀ ^ (-(pExp ρ - 1)) := by ring
          _ ≤ (Nn.eval a₀ * M₀.eval a₀ * (1 + 16 * √(2 / (π * ν)) * (1 + a₀) ^ 3)) *
                β₀ ^ (-(pExp ρ - 1)) :=
              mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hβ0.le _)
      exact h1.trans (h2.trans hNcold_le)
    have hux_le : u x ≤ β₀ := by
      have h1 : u x - u ζ₀ ≤ β₀ / 2 := (abs_le.mp hdiff_le).2
      have h2 : u ζ₀ ≤ 1 / 2 := (abs_le.mp huζ_le).2
      linarith only [h1, h2, hβ1000]
    linarith only [hf_le, hux_le]
  · rcases le_or_gt x bh₀ with hx_strip | hx_hot
    · -- Subcase 2b: Strip `ζ₀ ≤ x ≤ bh₀`
      have hN2 := hN15.2.1 x ⟨hx_not_cold.le, hx_strip⟩
      have hfu : (y.state 0).fullFuel ν ρ F x = profF ν β₀ x + (y.state 0).rawZu ν ρ F x := by
        unfold ChartState.fullFuel ChartState.rawZu; dsimp only [ChartTraj.state]; ring
      rw [hfu]
      have hNn_le : Nn.eval a₀ ≤ β₀ := by
        have h1 : Nn.eval a₀ * β₀ ^ (-(1 : ℝ)) ≤ 1 :=
          (mul_le_mul_of_nonneg_right (Nn.eval_mono ha0.le hst.2.2.1) (Real.rpow_nonneg hβ0.le _)).trans hNstr_bd
        rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_one hβ0] at h1
        exact h1
      have hΔ_le : Δ₀ ≤ 1 := by
        have h1 : Nb.eval a₀ * β₀ ^ (-(pExp ρ - 1)) ≤ 1 / 8 :=
          (mul_le_mul_of_nonneg_right (Nb.eval_mono ha0.le hst.2.2.1) (Real.rpow_nonneg hβ0.le _)).trans hNb_bd
        have hM_le : M₀.eval a₀ ≤ Nb.eval a₀ := by
          simp only [Nb, PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const, PosPoly.eval_smulPos]
          have hnc : 0 ≤ Ncent.eval a₀ := Ncent.eval_nonneg ha0.le
          have hm : 0 ≤ M₀.eval a₀ := M₀.eval_nonneg ha0.le
          nlinarith only [hCf_nn, hnc, hm]
        unfold Δ₀ deltaScale
        have hexp : (1 : ℝ) - pExp ρ = -(pExp ρ - 1) := by ring
        rw [hexp]
        have h2 := mul_le_mul_of_nonneg_right hM_le (Real.rpow_nonneg hβ0.le (-(pExp ρ - 1)))
        linarith only [h1, h2]
      have hu_le : (y.state 0).rawZu ν ρ F x ≤ Nn.eval a₀ * Δ₀ := by
        have := (abs_le.mp (le_trans (le_add_of_nonneg_right (abs_nonneg _)) hN2.1)).2
        exact this
      have hf_le : profF ν β₀ x ≤ Nn.eval a₀ := hN2.2.2.2
      nlinarith only [hu_le, hf_le, hNn_le, hΔ_le, Nn.eval_nonneg ha0.le]
    · -- Subcase 2c: Hot `bh₀ < x ≤ 4 * C.Xc`
      have hx_le_2Xi : x ≤ 2 * (y.state 0).Xi ρ C.R := by
        unfold ChartState.Xi
        dsimp only [x]
        rw [show 2 * (C.R / (y.state 0).lam ρ) = (2 * C.R) / (y.state 0).lam ρ by ring]
        exact div_le_div_of_nonneg_right hX2R.le hlam_pos.le
      have hN3 := hN15.2.2.1 x ⟨hx_hot.le, hx_le_2Xi⟩
      -- Lower bound `E x = exp(profW ν β₀ x)` on `bh₀ < x ≤ 4 * C.Xc` via `profile_hyp_H` + `asm_scale`
      obtain ⟨hyZ, hyZ0⟩ := hZ_all β₀ hb_Z ν hν
      obtain ⟨ξm, hξm, hmax, _, _, hH3, _⟩ := hH_all β₀ hb_H ν hν _ hyZ hyZ0
      obtain ⟨F_sc, ξm_sc, hξm_sc, hmax_sc, _, hPr_sc⟩ := hSc_all β₀ hb_sc ν hν _ hyZ hyZ0
      have hP_eq : asmP canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) ξm =
          asmP canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) ξm_sc :=
        asmP_congr hξm hξm_sc hmax hmax_sc
      set Pm := asmP canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) ξm
      have hPm_lo : P₀ / 2 ≤ Pm := by
        have hε : 10 ^ 28 * asmEps canonK canonK' β₀ ν ≤ 1 / 2 := by
          have h1 := F_sc.hsmall
          have h2 := F_sc.Z_ge
          have h3 := F_sc.hε0
          have h4 : (2 : ℝ) ≤ cutZ β₀ ^ 5 := by
            have h5 : (1 : ℝ) ≤ cutZ β₀ := by linarith
            have h6 : cutZ β₀ ^ 1 ≤ cutZ β₀ ^ 5 := pow_le_pow_right₀ h5 (by norm_num)
            rw [pow_one] at h6; linarith
          have h7 : 10 ^ 25 * asmEps canonK canonK' β₀ ν * 2 ≤
              10 ^ 25 * asmEps canonK canonK' β₀ ν * cutZ β₀ ^ 5 :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
          linarith
        have hPr' : |Pm / P₀ - 1| ≤ 1 / 2 := by
          rw [hP_eq]; exact hPr_sc.trans hε
        have h1 : 1 / 2 ≤ Pm / P₀ := by linarith only [(abs_le.mp hPr').1]
        have h2 := (le_div_iff₀ hP0).mp h1
        linarith only [h2]
      have hE_lo : P₀ ^ 2 / (3200 * (1 + 4 * C.Xc) ^ 2) ≤ profEvalE ν β₀ x := by
        have hE_eq : profEvalE ν β₀ x = Real.exp (asmW canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x) := by
          unfold profEvalE profW; rw [abs_of_nonneg hx0]
        rw [hE_eq]
        rcases le_or_gt x 2 with hx2 | hx2
        · -- `bh₀ < x ≤ 2`: `innerC0 + Pm * (x - 1) ≥ 20`
          have hx_sub : (C.Kh * Real.log P₀ - innerC0) / P₀ ≤ x - 1 := by
            have : bh₀ = 1 + (C.Kh * Real.log P₀ - innerC0) / P₀ := rfl
            linarith only [hx_hot, this]
          have hKhP : 60 ≤ C.Kh * Real.log P₀ :=
            hKh_log.trans (mul_le_mul_of_nonneg_left hlogP_ge_logβ hKh0.le)
          have hnum_pos : 0 ≤ C.Kh * Real.log P₀ - innerC0 := by linarith only [hKhP, hc0.2]
          have hη_ge : 20 ≤ innerC0 + Pm * (x - 1) := by
            have h1 : (P₀ / 2) * ((C.Kh * Real.log P₀ - innerC0) / P₀) ≤ Pm * (x - 1) :=
              mul_le_mul hPm_lo hx_sub (div_nonneg hnum_pos hP0.le) (by linarith only [hPm_lo, hP0])
            have h2 : (P₀ / 2) * ((C.Kh * Real.log P₀ - innerC0) / P₀) =
                (C.Kh * Real.log P₀ - innerC0) / 2 := by field_simp [hP0.ne']
            linarith only [h1, h2, hKhP, hc0.1]
          have h3 := hH3.1 x hη_ge hx2
          have hf_pos : 0 < asmF canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x := by
            have := (hst.2.2.2.2.2.2.2.2.2.2.1 x hx0).1
            unfold profF at this; rwa [abs_of_nonneg hx0] at this
          have h1f : 1 - asmF canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x ≤ 1 := by linarith
          have hPm_pos : 0 < Pm := by linarith only [hPm_lo, hP0]
          have hdiv_ge : 1 / 400 ≤ Real.exp (asmW canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x) /
              (ν * Pm ^ 2) := by
            have hnn : 0 ≤ Real.exp (asmW canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x) / (ν * Pm ^ 2) := by
              positivity
            nlinarith only [h3, h1f, hnn]
          have hexp_ge : ν * Pm ^ 2 / 400 ≤ Real.exp (asmW canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x) := by
            have := (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 400) (by positivity : 0 < ν * Pm ^ 2)).mp hdiv_ge
            linarith only [this]
          have hPm2 : P₀ ^ 2 / 4 ≤ Pm ^ 2 := by nlinarith only [hPm_lo, hP0]
          have hXc1 : (1 : ℝ) ≤ (1 + 4 * C.Xc) ^ 2 := by nlinarith only [hXc5]
          have h1 : P₀ ^ 2 / 3200 ≤ ν * Pm ^ 2 / 400 := by
            have : 1 / 2 * (P₀ ^ 2 / 4) ≤ ν * Pm ^ 2 :=
              mul_le_mul (by linarith only [hν1]) hPm2 (by positivity) (by linarith only [hν1])
            linarith only [this]
          have h2 : P₀ ^ 2 / (3200 * (1 + 4 * C.Xc) ^ 2) ≤ P₀ ^ 2 / 3200 := by
            apply div_le_div_of_nonneg_left (sq_nonneg P₀) (by norm_num)
            nlinarith only [hXc1]
          exact h2.trans (h1.trans hexp_ge)
        · -- `2 < x ≤ 4 * C.Xc`
          have h3 := (hH3.2.1 x hx2.le).1
          have hPm2 : P₀ ^ 2 / 4 ≤ Pm ^ 2 := by nlinarith only [hPm_lo, hP0]
          have hx_den : (1 + x) ^ 2 ≤ (1 + 4 * C.Xc) ^ 2 :=
            pow_le_pow_left₀ (by linarith only [hx0]) (by linarith only [hx_le_4Xc]) 2
          calc P₀ ^ 2 / (3200 * (1 + 4 * C.Xc) ^ 2)
              ≤ (P₀ ^ 2 / 4) / (400 * (1 + 4 * C.Xc) ^ 2) := by
                rw [div_div]; apply div_le_div_of_nonneg_left (sq_nonneg P₀) (by positivity)
                nlinarith only [hXc5]
            _ ≤ Pm ^ 2 / (400 * (1 + x) ^ 2) := by
                exact (div_le_div_of_nonneg_right hPm2 (by positivity)).trans
                  (div_le_div_of_nonneg_left (sq_nonneg Pm) (by positivity)
                    (mul_le_mul_of_nonneg_left hx_den (by norm_num)))
            _ ≤ Real.exp (asmW canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x) := h3
      -- Deduce `lawQB ρ B₀ ((y.state 0).yh ν x) ≥ 0` via Bernoulli (`one_add_mul_le_pow`)
      have hyh_ge : -((ρ : ℝ) * B₀) ≤ (y.state 0).yh ν x := by
        have hw_ge : 2 * Real.log P₀ - Real.log (3200 * (1 + 4 * C.Xc) ^ 2) ≤ profW ν β₀ x := by
          have h1 := Real.log_le_log (by positivity : 0 < P₀ ^ 2 / (3200 * (1 + 4 * C.Xc) ^ 2)) hE_lo
          unfold profEvalE at h1
          rw [Real.log_exp, Real.log_div (pow_ne_zero 2 hP0.ne') (by positivity), Real.log_pow] at h1
          push_cast at h1; exact h1
        have hWh_le : (y.state 0).Wh ≤ 2 * Real.log P₀ + 6 := by
          change calW β₀ + 2 * y.h 0 ≤ 2 * Real.log P₀ + 6
          have h1 := (abs_le.mp hst.2.2.2.2.2.2.2.2.1).1
          have h2 := (abs_le.mp hh0).2
          linarith only [h1, h2]
        have hlog3200 : Real.log (3200 * (1 + 4 * C.Xc) ^ 2) ≤ 10 + 2 * |Real.log (1 + 4 * C.Xc)| := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
          push_cast
          have h3200 : Real.log 3200 ≤ 10 := by
            rw [Real.log_le_iff_le_exp (by norm_num)]
            have he10 : (3200 : ℝ) ≤ Real.exp 1 ^ 10 := by
              have h1 := Real.exp_one_gt_d9
              have h27 : (2.7 : ℝ) ^ 10 ≤ Real.exp 1 ^ 10 := pow_le_pow_left₀ (by norm_num) (by linarith) 10
              have h32 : (3200 : ℝ) ≤ (2.7 : ℝ) ^ 10 := by norm_num
              exact h32.trans h27
            rwa [← Real.exp_nat_mul, show ((10 : ℕ) : ℝ) * 1 = 10 by norm_num] at he10
          linarith only [h3200, le_abs_self (Real.log (1 + 4 * C.Xc))]
        have hB100 : 100 * (1 + |Real.log (1 + 4 * C.Xc)|) ≤ B₀ := hB100_bd.trans hB0_ge
        change -((ρ : ℝ) * B₀) ≤ profW ν β₀ x - (y.state 0).Wh
        nlinarith only [hw_ge, hWh_le, hlog3200, hB100, hρ2, abs_nonneg (Real.log (1 + 4 * C.Xc))]
      have hlaw_nn : 0 ≤ lawQB ρ B₀ ((y.state 0).yh ν x) := by
        unfold lawQB
        have hden : 0 < (ρ : ℝ) * B₀ := mul_pos hρ0 hB0_pos
        have hge : (-1 : ℝ) ≤ (y.state 0).yh ν x / ((ρ : ℝ) * B₀) := by
          rw [le_div_iff₀ hden]; linarith only [hyh_ge]
        have hbern := one_add_mul_le_pow (by linarith only [hge] : (-2 : ℝ) ≤ (y.state 0).yh ν x / ((ρ : ℝ) * B₀)) ρ
        have hsimp : (ρ : ℝ) * ((y.state 0).yh ν x / ((ρ : ℝ) * B₀)) = (y.state 0).yh ν x / B₀ := by
          field_simp [hρ0.ne', hB0_pos.ne']
        rw [hsimp] at hbern
        have h1 : (y.state 0).yh ν x / B₀ ≤ (1 + (y.state 0).yh ν x / ((ρ : ℝ) * B₀)) ^ ρ - 1 := by
          linarith only [hbern]
        have h2 := (div_le_iff₀ hB0_pos).mp h1
        linarith only [h2]
      have hE0_ge : P₀ ^ 2 / (3200 * (1 + 4 * C.Xc) ^ 2) ≤
          profEvalE ν β₀ x * Real.exp (lawQB ρ B₀ ((y.state 0).yh ν x)) := by
        have hexp1 : 1 ≤ Real.exp (lawQB ρ B₀ ((y.state 0).yh ν x)) := Real.one_le_exp hlaw_nn
        have hE_nn : 0 ≤ profEvalE ν β₀ x := (Real.exp_pos _).le
        nlinarith only [hE_lo, hexp1, hE_nn]
      have hE0_inv : (profEvalE ν β₀ x * Real.exp (lawQB ρ B₀ ((y.state 0).yh ν x)))⁻¹ ≤
          3200 * (1 + 4 * C.Xc) ^ 2 := by
        have h1 : 1 / (3200 * (1 + 4 * C.Xc) ^ 2) ≤
            profEvalE ν β₀ x * Real.exp (lawQB ρ B₀ ((y.state 0).yh ν x)) := by
          have hP1 : (1 : ℝ) ≤ P₀ ^ 2 := by nlinarith only [hP0_geβ, hβ1000]
          exact (div_le_div_of_nonneg_right hP1 (by positivity)).trans hE0_ge
        have h2 := inv_anti₀ (by positivity : (0 : ℝ) < 1 / (3200 * (1 + 4 * C.Xc) ^ 2)) h1
        simpa [one_div, inv_inv] using h2
      have hbh_pos : 0 < bh₀ := lt_of_lt_of_le (by linarith only [hζ₀_pos]) hζ₀_le_bh₀
      have hsqrt_le1 : √(bh₀ / x) ≤ 1 := by
        rw [Real.sqrt_le_one, div_le_one (hbh_pos.trans hx_hot)]; exact hx_hot.le
      have hPJf_le1 : P₀ ^ (-C.Jf) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hP0_geβ, hβ1000])
          (by linarith [C.hH, C.hJf])
      have hNhot_le : Nhot.eval a₀ * β₀ ^ (-(2 * (pExp ρ - 1))) ≤ 1 :=
        (mul_le_mul_of_nonneg_right (Nhot.eval_mono ha0.le hst.2.2.1)
          (Real.rpow_nonneg hβ0.le _)).trans hNhot_bd
      have hFbar_le1 : Cstar * a₀ * (Nδ.eval a₀ * Δ₀) ^ 2 * P₀ ^ (-C.Jf) *
          (profEvalE ν β₀ x * Real.exp (lawQB ρ B₀ ((y.state 0).yh ν x)))⁻¹ * √(bh₀ / x) ≤ 1 := by
        have hbase_nn : 0 ≤ Cstar * a₀ * (Nδ.eval a₀ * Δ₀) ^ 2 := by positivity
        have h1 : Cstar * a₀ * (Nδ.eval a₀ * Δ₀) ^ 2 * P₀ ^ (-C.Jf) *
            (profEvalE ν β₀ x * Real.exp (lawQB ρ B₀ ((y.state 0).yh ν x)))⁻¹ * √(bh₀ / x) ≤
            Cstar * a₀ * (Nδ.eval a₀ * Δ₀) ^ 2 * 1 * (3200 * (1 + 4 * C.Xc) ^ 2) * 1 := by
          apply mul_le_mul _ hsqrt_le1 (Real.sqrt_nonneg _) (by positivity)
          apply mul_le_mul _ hE0_inv
            (inv_nonneg.mpr (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)) (by positivity)
          exact mul_le_mul_of_nonneg_left hPJf_le1 hbase_nn
        refine h1.trans ?_
        have h2 : Cstar * a₀ * (Nδ.eval a₀ * Δ₀) ^ 2 * 1 * (3200 * (1 + 4 * C.Xc) ^ 2) * 1 ≤
            Nhot.eval a₀ * β₀ ^ (-(2 * (pExp ρ - 1))) := by
          simp only [Nhot, Δ₀, deltaScale, PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_linear]
          have hpow : (β₀ ^ (1 - pExp ρ)) ^ 2 = β₀ ^ (-(2 * (pExp ρ - 1))) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hβ0.le]; congr 1; push_cast; ring
          have hLHS : Cstar * a₀ * (Nδ.eval a₀ * (M₀.eval a₀ * β₀ ^ (1 - pExp ρ))) ^ 2 * 1 *
              (3200 * (1 + 4 * C.Xc) ^ 2) * 1 =
              (Cstar * 3200 * (1 + 4 * C.Xc) ^ 2 * (a₀ * ((Nδ.eval a₀ * M₀.eval a₀) *
                (Nδ.eval a₀ * M₀.eval a₀)))) * (β₀ ^ (1 - pExp ρ)) ^ 2 := by ring
          rw [hLHS, hpow]
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hβ0.le _)
          have hnn : 0 ≤ Cstar * 3200 * (1 + 4 * C.Xc) ^ 2 := by positivity
          have hsq : 0 ≤ (Nδ.eval a₀ * M₀.eval a₀) * (Nδ.eval a₀ * M₀.eval a₀) := mul_self_nonneg _
          nlinarith only [hnn, hsq]
        exact h2.trans hNhot_le
      exact hN3.2.1.trans (hFbar_le1.trans (by linarith only [hβ1000]))

/-! ### 4. Global fuel cap and Tonelli space-time source budget -/

/-- Global fuel cap `0 ≤ F τ X ≤ Fs` on `[0, τinf) × ℝ` from `ChartCtx` and `0 ≤ F₀ ≤ Fs`. -/
theorem global_fuel_bound_of_chart {ν : ℝ} {ρ : ℕ} {F₀ T₀ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ}
    {τinf Fs : ℝ} {y : ChartTraj}
    (hν0 : 0 < ν) (hτlim : Tendsto y.τ atTop (𝓝 τinf))
    (hF₀_bd : ∀ X, 0 ≤ F₀ X ∧ F₀ X ≤ Fs)
    (hCtx : ∀ s > 0, ChartCtx ν ρ F₀ T₀ (y.τ (s + 1)) F T y 0 s) :
    ∀ τ ∈ Ico 0 τinf, ∀ X : ℝ, 0 ≤ F τ X ∧ F τ X ≤ Fs := by
  intro τ hτ X
  obtain ⟨S, hS⟩ := eventually_atTop.mp (hτlim.eventually (lt_mem_nhds hτ.2))
  set s : ℝ := max S 1
  have hs_pos : 0 < s := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hctx := hCtx s hs_pos
  have hτ_lt : τ < y.τ (s + 1) := hS (s + 1) (le_trans (le_max_left _ _) (by linarith))
  rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
  · rw [hctx.sol.initial_F X]; exact hF₀_bd X
  · have hg_cont : Continuous (expPow ρ) := Real.continuous_exp.comp (continuous_pow ρ)
    have hfl := hctx.sol.fuel_le_free_heat hν0 hg_cont (fun z => (expPow_pos ρ z).le)
      (fun Z => (hF₀_bd Z).1) hτ_pos hτ_lt X
    refine ⟨hfl.1, hfl.2.trans ?_⟩
    have hF0_cont : Continuous F₀ := by
      have h0 : F 0 = F₀ := funext hctx.sol.initial_F
      rw [← h0]
      have hmap : Continuous (fun Z : ℝ => ((0 : ℝ), Z)) := continuous_const.prodMk continuous_id
      have hcomp := hctx.sol.cont_F.comp (hmap.continuousOn (s := univ))
        (fun Z _ => ⟨⟨le_rfl, hctx.sol.pos_time⟩, mem_univ Z⟩)
      exact continuousOn_univ.mp hcomp
    have hconv := abs_heatConv_le (mul_pos hν0 hτ_pos) hF0_cont.aestronglyMeasurable
      (fun Z => by rw [abs_of_nonneg (hF₀_bd Z).1]; exact (hF₀_bd Z).2) X
    exact (le_abs_self _).trans hconv

set_option maxHeartbeats 800000 in
/-- **Tonelli space-time source budget** (`evo:terminal`, paper line 30724):
`∫⁻ σ in Ioo 0 τinf, ∫⁻ Y, ofReal (F σ Y * expPow ρ (T σ Y)) ≤ ofReal (∫ X, F₀ X)`. -/
theorem source_budget_lintegral {ν : ℝ} {ρ : ℕ} {F₀ T₀ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ}
    {τinf : ℝ} {y : ChartTraj}
    (hν0 : 0 < ν) (hF₀ : IsAdmissibleDatum F₀)
    (hτinf_pos : 0 < τinf) (hτlim : Tendsto y.τ atTop (𝓝 τinf))
    (hCtx : ∀ s > 0, ChartCtx ν ρ F₀ T₀ (y.τ (s + 1)) F T y 0 s) :
    ∫⁻ σ in Ioo 0 τinf, ∫⁻ Y, ENNReal.ofReal (F σ Y * expPow ρ (T σ Y)) ≤
      ENNReal.ofReal (∫ X, F₀ X) := by
  have hg_cont : Continuous (expPow ρ) := Real.continuous_exp.comp (continuous_pow ρ)
  have hF0_int : Integrable F₀ := hF₀.smooth.continuous.integrable_of_hasCompactSupport hF₀.compactSupport
  -- First prove the budget on every compact subinterval `(0, t)` with `0 < t < τinf`
  have hsub : ∀ t ∈ Ioo 0 τinf,
      ∫⁻ σ in Ioo 0 t, ∫⁻ Y, ENNReal.ofReal (F σ Y * expPow ρ (T σ Y)) ≤
        ENNReal.ofReal (∫ X, F₀ X) := by
    intro t ht
    obtain ⟨S, hS⟩ := eventually_atTop.mp (hτlim.eventually (lt_mem_nhds ht.2))
    set s : ℝ := max S 1
    have hctx := hCtx s (lt_of_lt_of_le one_pos (le_max_right _ _))
    have ht_lt : t < y.τ (s + 1) := hS (s + 1) (le_trans (le_max_left _ _) (by linarith))
    have hsol := hctx.sol
    obtain ⟨M, hM⟩ := hsol.bounded t ⟨ht.1.le, ht_lt⟩
    obtain ⟨G, hG0, hG⟩ := exists_bound_on_Icc hg_cont M
    have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0 ⟨le_rfl, ht.1.le⟩ 0).1
    let src : ℝ → ℝ → ℝ := fun σ Y => F σ Y * expPow ρ (T σ Y)
    have hsrc_nn : ∀ σ ∈ Ioo 0 t, ∀ Y, 0 ≤ src σ Y := fun σ hσ Y =>
      mul_nonneg (hctx.nonneg_F σ ⟨hσ.1.le, hσ.2.trans ht_lt⟩ Y) (expPow_pos ρ _).le
    have hsrc_bdd : ∀ σ ∈ Ioo 0 t, ∀ Y, |src σ Y| ≤ M * G := fun σ hσ Y => by
      have hb := hM σ ⟨hσ.1.le, hσ.2.le⟩ Y
      rw [abs_mul]; exact mul_le_mul hb.1 (hG _ hb.2) (abs_nonneg _) hM0
    have hsrc_cont : ContinuousOn (Function.uncurry src) (Ioo 0 t ×ˢ univ) := by
      have hsub_strip : Ioo 0 t ×ˢ (univ : Set ℝ) ⊆ Ico 0 (y.τ (s + 1)) ×ˢ univ :=
        prod_mono (fun σ hσ => ⟨hσ.1.le, hσ.2.trans ht_lt⟩) Subset.rfl
      exact (hsol.cont_F.mono hsub_strip).mul (hg_cont.comp_continuousOn (hsol.cont_T.mono hsub_strip))
    have hslice : ∀ σ ∈ Ioo 0 t, Continuous (src σ) := fun σ hσ => by
      have hFσ : Continuous (F σ) :=
        hsol.cont_F.comp_continuous (continuous_const.prodMk continuous_id)
          fun Y => ⟨⟨hσ.1.le, hσ.2.trans ht_lt⟩, mem_univ Y⟩
      have hTσ : Continuous (T σ) :=
        hsol.cont_T.comp_continuous (continuous_const.prodMk continuous_id)
          fun Y => ⟨⟨hσ.1.le, hσ.2.trans ht_lt⟩, mem_univ Y⟩
      exact hFσ.mul (hg_cont.comp hTσ)
    -- From `fuel_duhamel`, for EVERY `X`:
    -- `∫⁻ σ in Ioo 0 t, ∫⁻ Y, ofReal (G(ν(t - σ), X - Y) * src σ Y) ≤ ∫⁻ Y, ofReal (G(ν t, X - Y) * F₀ Y)`
    have hpt_X : ∀ X : ℝ,
        ∫⁻ σ in Ioo 0 t, ∫⁻ Y, ENNReal.ofReal (heatKernel (ν * (t - σ)) (X - Y) * src σ Y) ≤
          ∫⁻ Y, ENNReal.ofReal (heatKernel (ν * t) (X - Y) * F₀ Y) := by
      intro X
      have hduh := hsol.fuel_duhamel hν0 hg_cont ht.1 ht_lt X
      have hFt_nn : 0 ≤ F t X := hctx.nonneg_F t ⟨ht.1.le, ht_lt⟩ X
      have hle_real : (∫ σ in (0 : ℝ)..t, ∫ Y, heatKernel (ν * (t - σ)) (X - Y) * src σ Y) ≤
          ∫ Y, heatKernel (ν * t) (X - Y) * F₀ Y := by linarith only [hduh, hFt_nn]
      -- Inner Bochner integral = `lintegral` for `σ ∈ Ioo 0 t`
      have hinner_eq : ∀ σ ∈ Ioo 0 t,
          ENNReal.ofReal (∫ Y, heatKernel (ν * (t - σ)) (X - Y) * src σ Y) =
            ∫⁻ Y, ENNReal.ofReal (heatKernel (ν * (t - σ)) (X - Y) * src σ Y) := by
        intro σ hσ
        have hint_Y := integrable_heatConv (mul_pos hν0 (sub_pos.mpr hσ.2))
          (hslice σ hσ).aestronglyMeasurable (hsrc_bdd σ hσ) X
        exact ofReal_integral_eq_lintegral_ofReal hint_Y
          (Eventually.of_forall fun Y => mul_nonneg (heatKernel_nonneg _ _) (hsrc_nn σ hσ Y))
      -- Outer `Ioo 0 t` Bochner integral = `lintegral`
      have houter_int : IntegrableOn (fun σ => ∫ Y, heatKernel (ν * (t - σ)) (X - Y) * src σ Y) (Ioo 0 t) := by
        have hdom : ∀ σ ∈ Ioo 0 t, ‖∫ Y, heatKernel (ν * (t - σ)) (X - Y) * src σ Y‖ ≤ M * G := by
          intro σ hσ
          rw [Real.norm_eq_abs]
          exact abs_heatConv_le (mul_pos hν0 (sub_pos.mpr hσ.2)) (hslice σ hσ).aestronglyMeasurable
            (hsrc_bdd σ hσ) X
        have hmeas_outer : AEStronglyMeasurable
            (fun σ => ∫ Y, heatKernel (ν * (t - σ)) (X - Y) * src σ Y) (volume.restrict (Ioo 0 t)) := by
          have hjoint_meas : AEStronglyMeasurable
              (fun p : ℝ × ℝ => heatKernel (ν * (t - p.1)) (X - p.2) * src p.1 p.2)
              ((volume.restrict (Ioo 0 t)).prod volume) := by
            have hcont_k : ContinuousOn (fun p : ℝ × ℝ => heatKernel (ν * (t - p.1)) (X - p.2))
                (Ioo 0 t ×ˢ univ) := by
              intro p hp
              have ht_pos : 0 < ν * (t - p.1) := mul_pos hν0 (sub_pos.mpr hp.1.2)
              have h1 : ContinuousAt (fun q : ℝ × ℝ => (√(4 * π * (ν * (t - q.1))))⁻¹) p := by
                have hne : √(4 * π * (ν * (t - p.1))) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
                exact ((continuousAt_const.mul (continuousAt_const.mul
                  (continuousAt_const.sub continuousAt_fst))).sqrt).inv₀ hne
              have h2 : ContinuousAt (fun q : ℝ × ℝ => Real.exp (-(X - q.2) ^ 2 / (4 * (ν * (t - q.1))))) p := by
                have hne : 4 * (ν * (t - p.1)) ≠ 0 := by positivity
                exact Real.continuous_exp.continuousAt.comp
                  ((((continuousAt_const.sub continuousAt_snd).pow 2).neg).div
                    (continuousAt_const.mul (continuousAt_const.mul
                      (continuousAt_const.sub continuousAt_fst))) hne)
              exact (h1.mul h2).continuousWithinAt
            have hprod_cont : ContinuousOn (fun p : ℝ × ℝ => heatKernel (ν * (t - p.1)) (X - p.2) * src p.1 p.2)
                (Ioo 0 t ×ˢ univ) := hcont_k.mul hsrc_cont
            have hmeas := hprod_cont.aestronglyMeasurable (μ := volume.prod volume)
              (measurableSet_Ioo.prod MeasurableSet.univ)
            rwa [← Measure.restrict_prod_eq_prod_univ] at hmeas
          exact hjoint_meas.integral_prod_right'
        refine (integrableOn_const (C := M * G) (hs := measure_Ioo_lt_top.ne)).mono' hmeas_outer ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ
        exact hdom σ hσ
      have hLHS : ENNReal.ofReal (∫ σ in (0 : ℝ)..t, ∫ Y, heatKernel (ν * (t - σ)) (X - Y) * src σ Y) =
          ∫⁻ σ in Ioo 0 t, ∫⁻ Y, ENNReal.ofReal (heatKernel (ν * (t - σ)) (X - Y) * src σ Y) := by
        rw [intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo,
          ofReal_integral_eq_lintegral_ofReal houter_int]
        · refine setLIntegral_congr_fun measurableSet_Ioo fun σ hσ => hinner_eq σ hσ
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ
          exact integral_nonneg fun Y => mul_nonneg (heatKernel_nonneg _ _) (hsrc_nn σ hσ Y)
      have hRHS : ENNReal.ofReal (∫ Y, heatKernel (ν * t) (X - Y) * F₀ Y) =
          ∫⁻ Y, ENNReal.ofReal (heatKernel (ν * t) (X - Y) * F₀ Y) := by
        obtain ⟨MF, hMF⟩ := hF₀.compactSupport.exists_bound_of_continuous hF₀.smooth.continuous
        have hintF0 := integrable_heatConv (mul_pos hν0 ht.1) hF₀.smooth.continuous.aestronglyMeasurable
          (fun Y => by simpa [Real.norm_eq_abs] using hMF Y) X
        exact ofReal_integral_eq_lintegral_ofReal hintF0
          (Eventually.of_forall fun Y => mul_nonneg (heatKernel_nonneg _ _) (hF₀.nonneg Y))
      rw [← hLHS, ← hRHS]
      exact ENNReal.ofReal_le_ofReal hle_real
    -- Integrate `hpt_X` over `X ∈ ℝ` and apply Tonelli (`lintegral_lintegral_swap`)!
    have hX_int := lintegral_mono (μ := volume) hpt_X
    -- Compute RHS: `∫⁻ X, ∫⁻ Y, ofReal (G(ν t, X - Y) * F₀ Y) = ofReal (∫ Y, F₀ Y)`
    have hRHS_val : (∫⁻ X, ∫⁻ Y, ENNReal.ofReal (heatKernel (ν * t) (X - Y) * F₀ Y)) =
        ENNReal.ofReal (∫ Y, F₀ Y) := by
      have hm_rhs : AEMeasurable (Function.uncurry fun X Y =>
          ENNReal.ofReal (heatKernel (ν * t) (X - Y) * F₀ Y)) (volume.prod volume) := by
        have hc : Continuous (fun p : ℝ × ℝ => heatKernel (ν * t) (p.1 - p.2) * F₀ p.2) := by
          have hk : Continuous (heatKernel (ν * t)) := by unfold heatKernel; fun_prop
          exact (hk.comp (continuous_fst.sub continuous_snd)).mul (hF₀.smooth.continuous.comp continuous_snd)
        exact (ENNReal.continuous_ofReal.comp hc).measurable.aemeasurable
      rw [lintegral_lintegral_swap hm_rhs]
      have hinner : ∀ Y : ℝ, (∫⁻ X, ENNReal.ofReal (heatKernel (ν * t) (X - Y) * F₀ Y)) =
          ENNReal.ofReal (F₀ Y) := fun Y => by
        have h1 : ∀ X, ENNReal.ofReal (heatKernel (ν * t) (X - Y) * F₀ Y) =
            ENNReal.ofReal (heatKernel (ν * t) (X - Y)) * ENNReal.ofReal (F₀ Y) := fun X =>
          ENNReal.ofReal_mul (heatKernel_nonneg _ _)
        simp_rw [h1]
        rw [lintegral_mul_const _ (by
          have hk : Continuous (fun X => heatKernel (ν * t) (X - Y)) := by unfold heatKernel; fun_prop
          exact (ENNReal.continuous_ofReal.comp hk).measurable)]
        have hk_int : ∫⁻ X, ENNReal.ofReal (heatKernel (ν * t) (X - Y)) = 1 := by
          have hi : Integrable (fun X => heatKernel (ν * t) (X - Y)) :=
            (integrable_heatKernel (mul_pos hν0 ht.1)).comp_sub_right Y
          rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => heatKernel_nonneg _ _),
            integral_sub_right_eq_self (heatKernel (ν * t)) Y, integral_heatKernel (mul_pos hν0 ht.1),
            ENNReal.ofReal_one]
        rw [hk_int, one_mul]
      simp_rw [hinner]
      rw [← ofReal_integral_eq_lintegral_ofReal hF0_int (Eventually.of_forall hF₀.nonneg)]
    -- Compute LHS via Tonelli!
    have hLHS_val : (∫⁻ X, ∫⁻ σ in Ioo 0 t, ∫⁻ Y,
          ENNReal.ofReal (heatKernel (ν * (t - σ)) (X - Y) * src σ Y)) =
        ∫⁻ σ in Ioo 0 t, ∫⁻ Y, ENNReal.ofReal (src σ Y) := by
      have hm_1 : AEMeasurable (Function.uncurry fun X σ =>
          ∫⁻ Y, ENNReal.ofReal (heatKernel (ν * (t - σ)) (X - Y) * src σ Y))
          (volume.prod (volume.restrict (Ioo 0 t))) := by
        -- Measurability of `(X, σ, Y) ↦ ofReal (G(ν(t-σ), X-Y) * src σ Y)` on `ℝ × Ioo 0 t × ℝ`
        have hm3 : AEMeasurable (fun q : (ℝ × ℝ) × ℝ =>
            ENNReal.ofReal (heatKernel (ν * (t - q.1.2)) (q.1.1 - q.2) * src q.1.2 q.2))
            ((volume.prod (volume.restrict (Ioo 0 t))).prod volume) := by
          have hc_on : ContinuousOn (fun q : (ℝ × ℝ) × ℝ =>
              ENNReal.ofReal (heatKernel (ν * (t - q.1.2)) (q.1.1 - q.2) * src q.1.2 q.2))
              ((univ ×ˢ Ioo 0 t) ×ˢ univ) := by
            intro q hq
            have ht_pos : 0 < ν * (t - q.1.2) := mul_pos hν0 (sub_pos.mpr hq.1.2.2)
            have h1 : ContinuousAt (fun r : (ℝ × ℝ) × ℝ => (√(4 * π * (ν * (t - r.1.2))))⁻¹) q := by
              have hne : √(4 * π * (ν * (t - q.1.2))) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
              exact ((continuousAt_const.mul (continuousAt_const.mul
                (continuousAt_const.sub (continuous_snd.comp continuous_fst).continuousAt))).sqrt).inv₀ hne
            have h2 : ContinuousAt (fun r : (ℝ × ℝ) × ℝ =>
                Real.exp (-(r.1.1 - r.2) ^ 2 / (4 * (ν * (t - r.1.2))))) q := by
              have hne : 4 * (ν * (t - q.1.2)) ≠ 0 := by positivity
              exact Real.continuous_exp.continuousAt.comp
                (((((continuous_fst.comp continuous_fst).continuousAt.sub continuousAt_snd).pow 2).neg).div
                  (continuousAt_const.mul (continuousAt_const.mul
                    (continuousAt_const.sub (continuous_snd.comp continuous_fst).continuousAt))) hne)
            have h3 : ContinuousWithinAt (fun r : (ℝ × ℝ) × ℝ => src r.1.2 r.2) ((univ ×ˢ Ioo 0 t) ×ˢ univ) q := by
              have hmap : Continuous (fun r : (ℝ × ℝ) × ℝ => (r.1.2, r.2)) :=
                (continuous_snd.comp continuous_fst).prodMk continuous_snd
              exact (hsrc_cont.comp (hmap.continuousOn (s := (univ ×ˢ Ioo 0 t) ×ˢ univ))
                fun r hr => ⟨hr.1.2, mem_univ r.2⟩) q hq
            exact ENNReal.continuous_ofReal.continuousAt.comp_continuousWithinAt ((h1.mul h2).continuousWithinAt.mul h3)
          have hmeas_set : MeasurableSet (((univ : Set ℝ) ×ˢ Ioo 0 t) ×ˢ (univ : Set ℝ)) :=
            (MeasurableSet.univ.prod measurableSet_Ioo).prod MeasurableSet.univ
          have hm := hc_on.aemeasurable (μ := (volume.prod volume).prod volume) hmeas_set
          have hmeas_eq : ((volume.prod volume).prod volume).restrict (((univ : Set ℝ) ×ˢ Ioo 0 t) ×ˢ (univ : Set ℝ)) =
              (volume.prod (volume.restrict (Ioo 0 t))).prod volume := by
            rw [← Measure.prod_restrict, ← Measure.prod_restrict, Measure.restrict_univ]
          rwa [hmeas_eq] at hm
        exact hm3.lintegral_prod_right'
      rw [lintegral_lintegral_swap hm_1]
      refine setLIntegral_congr_fun measurableSet_Ioo fun σ hσ => ?_
      have hm_2 : AEMeasurable (Function.uncurry fun X Y =>
          ENNReal.ofReal (heatKernel (ν * (t - σ)) (X - Y) * src σ Y)) (volume.prod volume) := by
        have hk : Continuous (heatKernel (ν * (t - σ))) := by unfold heatKernel; fun_prop
        have hc : Continuous (fun p : ℝ × ℝ => heatKernel (ν * (t - σ)) (p.1 - p.2) * src σ p.2) :=
          (hk.comp (continuous_fst.sub continuous_snd)).mul ((hslice σ hσ).comp continuous_snd)
        exact (ENNReal.continuous_ofReal.comp hc).measurable.aemeasurable
      rw [lintegral_lintegral_swap hm_2]
      refine lintegral_congr fun Y => ?_
      have h1 : ∀ X, ENNReal.ofReal (heatKernel (ν * (t - σ)) (X - Y) * src σ Y) =
          ENNReal.ofReal (heatKernel (ν * (t - σ)) (X - Y)) * ENNReal.ofReal (src σ Y) := fun X =>
        ENNReal.ofReal_mul (heatKernel_nonneg _ _)
      simp_rw [h1]
      rw [lintegral_mul_const _ (by
        have hk : Continuous (fun X => heatKernel (ν * (t - σ)) (X - Y)) := by unfold heatKernel; fun_prop
        exact (ENNReal.continuous_ofReal.comp hk).measurable)]
      have hk_int : ∫⁻ X, ENNReal.ofReal (heatKernel (ν * (t - σ)) (X - Y)) = 1 := by
        have hpos : 0 < ν * (t - σ) := mul_pos hν0 (sub_pos.mpr hσ.2)
        have hi : Integrable (fun X => heatKernel (ν * (t - σ)) (X - Y)) :=
          (integrable_heatKernel hpos).comp_sub_right Y
        rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => heatKernel_nonneg _ _),
          integral_sub_right_eq_self (heatKernel (ν * (t - σ))) Y, integral_heatKernel hpos,
          ENNReal.ofReal_one]
      rw [hk_int, one_mul]
    rw [hLHS_val, hRHS_val] at hX_int
    exact hX_int
  -- Pass `t_n := τinf * (n + 1) / (n + 2) ↑ τinf` via monotone convergence (`lintegral_iSup`)!
  let tn : ℕ → ℝ := fun n => τinf * ((n : ℝ) + 1) / ((n : ℝ) + 2)
  have htn_mem : ∀ n, tn n ∈ Ioo 0 τinf := fun n => by
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2 : (n : ℝ) + 1 < (n : ℝ) + 2 := by linarith
    refine ⟨by dsimp only [tn]; positivity, ?_⟩
    dsimp only [tn]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith only [hτinf_pos, h2]
  have htn_mono : Monotone tn := fun m n hmn => by
    dsimp only [tn]
    have hm : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hτinf_pos, hm]
  have htn_union : (⋃ n : ℕ, Ioo 0 (tn n)) = Ioo 0 τinf := by
    ext σ
    simp only [mem_iUnion, mem_Ioo]
    constructor
    · rintro ⟨n, h1, h2⟩; exact ⟨h1, h2.trans (htn_mem n).2⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (τinf / (τinf - σ))
      refine ⟨n, h1, ?_⟩
      dsimp only [tn]
      rw [lt_div_iff₀ (by positivity)]
      have hdiff : 0 < τinf - σ := sub_pos.mpr h2
      have hgt : τinf < (n : ℝ) * (τinf - σ) := (div_lt_iff₀ hdiff).mp hn
      nlinarith only [hgt, hτinf_pos, hdiff]
  let g : ℝ → ENNReal := fun σ => ∫⁻ Y, ENNReal.ofReal (F σ Y * expPow ρ (T σ Y))
  -- Joint continuity of `(σ, Y) ↦ F σ Y * expPow ρ (T σ Y)` on the open strip `Ioo 0 τinf ×ˢ univ`
  have hcont_full : ContinuousOn (fun p : ℝ × ℝ => ENNReal.ofReal (F p.1 p.2 * expPow ρ (T p.1 p.2)))
      (Ioo 0 τinf ×ˢ univ) := by
    intro p hp
    obtain ⟨S, hS⟩ := eventually_atTop.mp (hτlim.eventually (lt_mem_nhds hp.1.2))
    set s : ℝ := max S 1
    have hctx := hCtx s (lt_of_lt_of_le one_pos (le_max_right _ _))
    have hp_lt : p.1 < y.τ (s + 1) := hS (s + 1) (le_trans (le_max_left _ _) (by linarith))
    have hsub_open : Ioo 0 (y.τ (s + 1)) ×ˢ (univ : Set ℝ) ⊆ Ico 0 (y.τ (s + 1)) ×ˢ univ :=
      prod_mono (fun σ hσ => ⟨hσ.1.le, hσ.2⟩) Subset.rfl
    have hct : ContinuousOn (fun q : ℝ × ℝ => ENNReal.ofReal (F q.1 q.2 * expPow ρ (T q.1 q.2)))
        (Ioo 0 (y.τ (s + 1)) ×ˢ univ) :=
      ENNReal.continuous_ofReal.comp_continuousOn
        ((hctx.sol.cont_F.mono hsub_open).mul
          (hg_cont.comp_continuousOn (hctx.sol.cont_T.mono hsub_open)))
    have hmem : Ioo 0 (y.τ (s + 1)) ×ˢ (univ : Set ℝ) ∈ 𝓝 p :=
      (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨hp.1.1, hp_lt⟩, mem_univ _⟩
    exact (hct.continuousAt hmem).continuousWithinAt
  have hg_aem : AEMeasurable g (volume.restrict (Ioo 0 τinf)) := by
    have hm := hcont_full.aemeasurable (μ := volume.prod volume) (measurableSet_Ioo.prod MeasurableSet.univ)
    rw [← Measure.restrict_prod_eq_prod_univ] at hm
    exact hm.lintegral_prod_right'
  have hsup_eq : ∫⁻ σ in Ioo 0 τinf, g σ = ⨆ n : ℕ, ∫⁻ σ in Ioo 0 (tn n), g σ := by
    let fn : ℕ → ℝ → ENNReal := fun n => (Ioo 0 (tn n)).indicator g
    have hfn_aem : ∀ n, AEMeasurable (fn n) (volume.restrict (Ioo 0 τinf)) := fun n =>
      hg_aem.indicator measurableSet_Ioo
    have hfn_mono : Monotone fn := fun m n hmn σ => by
      by_cases hm : σ ∈ Ioo 0 (tn m)
      · have hn : σ ∈ Ioo 0 (tn n) := ⟨hm.1, hm.2.trans_le (htn_mono hmn)⟩
        simp [fn, hm, hn]
      · simp [fn, hm]
    have hfn_sup : (fun σ => ⨆ n, fn n σ) =ᵐ[volume.restrict (Ioo 0 τinf)] g := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ
      have hσ_u : σ ∈ ⋃ n : ℕ, Ioo 0 (tn n) := htn_union.symm ▸ hσ
      obtain ⟨n₀, hn₀⟩ := mem_iUnion.mp hσ_u
      apply le_antisymm
      · exact iSup_le fun n => indicator_le_self _ _ σ
      · exact le_iSup_of_le n₀ (by simp [fn, hn₀])
    rw [← lintegral_congr_ae hfn_sup, lintegral_iSup' hfn_aem (Eventually.of_forall fun _ m n h => hfn_mono h _)]
    refine iSup_congr fun n => ?_
    rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo]
    have hsub_n : Ioo 0 (tn n) ⊆ Ioo 0 τinf := fun σ hσ => ⟨hσ.1, hσ.2.trans (htn_mem n).2⟩
    rw [inter_eq_self_of_subset_left hsub_n]
  rw [hsup_eq]
  exact iSup_le fun n => hsub (tn n) (htn_mem n)

/-- Joint continuity of the physical reaction source `(σ, Y) ↦ F σ Y * expPow ρ (T σ Y)` on
`Ioo 0 τinf ×ˢ univ`. -/
lemma source_continuousOn {ν : ℝ} {ρ : ℕ} {F₀ T₀ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ}
    {τinf : ℝ} {y : ChartTraj}
    (hτlim : Tendsto y.τ atTop (𝓝 τinf))
    (hCtx : ∀ s > 0, ChartCtx ν ρ F₀ T₀ (y.τ (s + 1)) F T y 0 s) :
    ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2 * expPow ρ (T p.1 p.2)) (Ioo 0 τinf ×ˢ univ) := by
  have hg_cont : Continuous (expPow ρ) := Real.continuous_exp.comp (continuous_pow ρ)
  intro p hp
  obtain ⟨S, hS⟩ := eventually_atTop.mp (hτlim.eventually (lt_mem_nhds hp.1.2))
  set s : ℝ := max S 1
  have hctx := hCtx s (lt_of_lt_of_le one_pos (le_max_right _ _))
  have hp_lt : p.1 < y.τ (s + 1) := hS (s + 1) (le_trans (le_max_left _ _) (by linarith))
  have hsub_open : Ioo 0 (y.τ (s + 1)) ×ˢ (univ : Set ℝ) ⊆ Ico 0 (y.τ (s + 1)) ×ˢ univ :=
    prod_mono (fun σ hσ => ⟨hσ.1.le, hσ.2⟩) Subset.rfl
  have hct : ContinuousOn (fun q : ℝ × ℝ => F q.1 q.2 * expPow ρ (T q.1 q.2))
      (Ioo 0 (y.τ (s + 1)) ×ˢ univ) :=
    (hctx.sol.cont_F.mono hsub_open).mul
      (hg_cont.comp_continuousOn (hctx.sol.cont_T.mono hsub_open))
  have hmem : Ioo 0 (y.τ (s + 1)) ×ˢ (univ : Set ℝ) ∈ 𝓝 p :=
    (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨hp.1.1, hp_lt⟩, mem_univ _⟩
  exact (hct.continuousAt hmem).continuousWithinAt

/-- Global space-time integrability of the physical reaction source `F * exp(T^ρ)` on
`(0, τinf) × ℝ`, with integral bounded by `∫ F₀`. -/
theorem source_integrableOn {ν : ℝ} {ρ : ℕ} {F₀ T₀ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ}
    {τinf : ℝ} {y : ChartTraj}
    (hν0 : 0 < ν) (hF₀ : IsAdmissibleDatum F₀)
    (hτinf_pos : 0 < τinf) (hτlim : Tendsto y.τ atTop (𝓝 τinf))
    (hCtx : ∀ s > 0, ChartCtx ν ρ F₀ T₀ (y.τ (s + 1)) F T y 0 s) :
    IntegrableOn (fun p : ℝ × ℝ => F p.1 p.2 * expPow ρ (T p.1 p.2)) (Ioo 0 τinf ×ˢ univ) := by
  have hcont := source_continuousOn hτlim hCtx
  have hmeas_set : MeasurableSet (Ioo 0 τinf ×ˢ (univ : Set ℝ)) :=
    measurableSet_Ioo.prod MeasurableSet.univ
  have haes : AEStronglyMeasurable (fun p : ℝ × ℝ => F p.1 p.2 * expPow ρ (T p.1 p.2))
      (volume.restrict (Ioo 0 τinf ×ˢ univ)) :=
    hcont.aestronglyMeasurable hmeas_set
  have hnn : ∀ p ∈ Ioo 0 τinf ×ˢ (univ : Set ℝ), 0 ≤ F p.1 p.2 * expPow ρ (T p.1 p.2) := by
    intro p hp
    obtain ⟨S, hS⟩ := eventually_atTop.mp (hτlim.eventually (lt_mem_nhds hp.1.2))
    set s : ℝ := max S 1
    have hctx := hCtx s (lt_of_lt_of_le one_pos (le_max_right _ _))
    have hp_lt : p.1 < y.τ (s + 1) := hS (s + 1) (le_trans (le_max_left _ _) (by linarith))
    exact mul_nonneg (hctx.nonneg_F p.1 ⟨hp.1.1.le, hp_lt⟩ p.2) (expPow_pos ρ _).le
  refine ⟨haes, ?_⟩
  rw [HasFiniteIntegral]
  have heq : (∫⁻ p in Ioo 0 τinf ×ˢ univ, ‖F p.1 p.2 * expPow ρ (T p.1 p.2)‖ₑ) =
      ∫⁻ p in Ioo 0 τinf ×ˢ univ, ENNReal.ofReal (F p.1 p.2 * expPow ρ (T p.1 p.2)) := by
    refine setLIntegral_congr_fun hmeas_set fun p hp => ?_
    rw [Real.eNorm_eq_ofReal (hnn p hp)]
  rw [heq]
  have hprod_meas : (volume.restrict (Ioo 0 τinf ×ˢ (univ : Set ℝ)) : Measure (ℝ × ℝ)) =
      (volume.restrict (Ioo 0 τinf)).prod volume := by
    rw [Measure.restrict_prod_eq_prod_univ]; rfl
  rw [hprod_meas]
  have haem : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal (F p.1 p.2 * expPow ρ (T p.1 p.2)))
      ((volume.restrict (Ioo 0 τinf)).prod volume) := by
    rw [← hprod_meas]
    exact (ENNReal.continuous_ofReal.comp_continuousOn hcont).aemeasurable hmeas_set
  rw [lintegral_prod _ haem]
  exact (source_budget_lintegral hν0 hF₀ hτinf_pos hτlim hCtx).trans_lt ENNReal.ofReal_lt_top

/-- Vanishing tail of the space-time source integral as `a ↑ τinf`. -/
theorem source_tail_tendsto_zero {ν : ℝ} {ρ : ℕ} {F₀ T₀ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ}
    {τinf : ℝ} {y : ChartTraj}
    (hν0 : 0 < ν) (hF₀ : IsAdmissibleDatum F₀)
    (hτinf_pos : 0 < τinf) (hτlim : Tendsto y.τ atTop (𝓝 τinf))
    (hCtx : ∀ s > 0, ChartCtx ν ρ F₀ T₀ (y.τ (s + 1)) F T y 0 s) :
    Tendsto (fun a => ∫ p in Ioo a τinf ×ˢ univ, F p.1 p.2 * expPow ρ (T p.1 p.2))
      (𝓝[<] τinf) (𝓝 0) := by
  let src : ℝ × ℝ → ℝ := fun p => F p.1 p.2 * expPow ρ (T p.1 p.2)
  have hint : IntegrableOn src (Ioo 0 τinf ×ˢ univ) :=
    source_integrableOn hν0 hF₀ hτinf_pos hτlim hCtx
  have hnn : ∀ p ∈ Ioo 0 τinf ×ˢ (univ : Set ℝ), 0 ≤ src p := by
    intro p hp
    obtain ⟨S, hS⟩ := eventually_atTop.mp (hτlim.eventually (lt_mem_nhds hp.1.2))
    set s : ℝ := max S 1
    have hctx := hCtx s (lt_of_lt_of_le one_pos (le_max_right _ _))
    have hp_lt : p.1 < y.τ (s + 1) := hS (s + 1) (le_trans (le_max_left _ _) (by linarith))
    exact mul_nonneg (hctx.nonneg_F p.1 ⟨hp.1.1.le, hp_lt⟩ p.2) (expPow_pos ρ _).le
  have hlim : Tendsto (fun a => ∫ p in Ioo 0 τinf ×ˢ univ, (Ioo a τinf ×ˢ (univ : Set ℝ)).indicator src p)
      (𝓝[<] τinf) (𝓝 (∫ _ in Ioo 0 τinf ×ˢ (univ : Set ℝ), (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence src ?_ ?_ hint ?_
    · exact Eventually.of_forall fun a =>
        hint.aestronglyMeasurable.indicator (measurableSet_Ioo.prod MeasurableSet.univ)
    · refine Eventually.of_forall fun a => ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with p hp
      by_cases hpa : p ∈ Ioo a τinf ×ˢ (univ : Set ℝ)
      · rw [indicator_of_mem hpa, Real.norm_eq_abs, abs_of_nonneg (hnn p hp)]
      · rw [indicator_of_notMem hpa, norm_zero]; exact hnn p hp
    · filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with p hp
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hp.1.2] with a ha
      rw [indicator_of_notMem]
      intro hmem; linarith only [ha.1, hmem.1.1]
  rw [integral_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hτinf_pos] with a ha
  rw [integral_indicator (measurableSet_Ioo.prod MeasurableSet.univ),
    Measure.restrict_restrict (measurableSet_Ioo.prod MeasurableSet.univ)]
  have hsub_a : Ioo a τinf ×ˢ (univ : Set ℝ) ⊆ Ioo 0 τinf ×ˢ univ :=
    prod_mono (fun σ hσ => ⟨ha.1.trans hσ.1, hσ.2⟩) Subset.rfl
  rw [inter_eq_self_of_subset_left hsub_a]

end ThermoBlowup.Dyn.Final.E


