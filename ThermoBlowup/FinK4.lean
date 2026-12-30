/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track K (Part 4): Uniform-Window `ordinarykernelv4:field`, `ambientkernelv4:theorem`,
and `artificialv4:impulse` (SEAMS S9)

Completes K1 by re-proving `ActualK4.ordinarykernelv4_field_actual` and
`ActualK4.ambientkernelv4_theorem_actual` at the cut-independent window `unifEpsStar hF`,
plus the uniform-window wrapper for `ActualK5.artificialv4_impulse_actual`.
-/
import ThermoBlowup.FinK2
import ThermoBlowup.FinK3
import ThermoBlowup.ActualK5

open MeasureTheory Set Filter Topology Complex
open ThermoBlowup.Wave2 ThermoBlowup.Actual
open scoped Real

namespace ThermoBlowup.Dyn.Final.K

set_option maxHeartbeats 1600000 in
/-- **Uniform-window `ordinarykernelv4:field`** at `unifEpsStar hF` (SEAMS S9). -/
theorem ordinarykernelv4_field_actual_at_unifEpsStar {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K')
    {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + unifEpsStar hF)
    {M H J Kg c₁ c₂ : ℝ} {ω : ℝ → ℝ}
    (hM0 : 0 < M) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 / 4 ∧
      ∀ {c : ℝ}, 0 < c → c < b →
        ∃ (KN : ℝ) (DN : ℕ) (C_mom : ℕ → ℝ) (β₀ : ℝ),
          1 ≤ KN ∧ (∀ q, 0 < C_mom q) ∧
          ∀ β ≥ β₀,
            ∃ (_ : 0 < Actual.famA K K' ν β) (_ : 0 < famP K K' ν β),
              let a := Actual.famA K K' ν β
              let P := famP K K' ν β
              let N := KN * (a + 1) ^ DN
              1 ≤ a ∧ 1 ≤ P ∧ 2 * a ≤ P ∧
              ∀ ϖ : ℝ, 2 * a ≤ ϖ → c₁ * P ≤ ϖ → ϖ ≤ c₂ * P →
                IsInvFourierCont (fun η => MordProd K K' ν β M ω ϖ ((η : ℂ) * I))
                  (KordProd K K' ν β M ω ϖ) ∧
                IsInvFourierCont (fun η => MordProdArt K K' ν β M ω ϖ ((η : ℂ) * I))
                  (KordProdFull K K' ν β M ω ϖ) ∧
                IsInvFourierCont (fun η => WMX K K' ν β M ω ϖ ((η : ℂ) * I))
                  (KW K K' ν β M ω ϖ) ∧
                IsInvFourierCont (fun η => WMXArt K K' ν β M ω ϖ ((η : ℂ) * I))
                  (KWFull K K' ν β M ω ϖ) ∧
                (∀ t : ℝ,
                  (ContinuousLinearMap.snd ℂ (X2Space a) (YSpace a P M)).comp
                    (KordProd K K' ν β M ω ϖ t) = Kord K K' ν β M ω ϖ t ∧
                  (ContinuousLinearMap.snd ℂ (X2Space a) (YSpace a P M)).comp
                    (KordProdFull K K' ν β M ω ϖ t) = KordFull K K' ν β M ω ϖ t) ∧
                ∀ q : ℕ,
                  Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖KW K K' ν β M ω ϖ t‖) volume ∧
                  Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖KWFull K K' ν β M ω ϖ t‖) volume ∧
                  Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) *
                    ‖(KW K K' ν β M ω ϖ t).comp (embG K K' ν β H J Kg)‖) volume ∧
                  Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) *
                    ‖(KWFull K K' ν β M ω ϖ t).comp (embG K K' ν β H J Kg)‖) volume ∧
                  Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) *
                    ‖(KW K K' ν β M ω ϖ t).comp (burnOp K K' ν β)‖) volume ∧
                  Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) *
                    ‖(KWFull K K' ν β M ω ϖ t).comp (burnOp K K' ν β)‖) volume ∧
                  ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖KW K K' ν β M ω ϖ t‖ ≤
                    C_mom q * N * P / a ^ q ∧
                  ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖KWFull K K' ν β M ω ϖ t‖ ≤
                    C_mom q * N * P / a ^ q ∧
                  ∫ t, |t| ^ q * Real.exp (c * a * |t|) *
                      ‖(KW K K' ν β M ω ϖ t).comp (embG K K' ν β H J Kg)‖ ≤
                    C_mom q * N * √P / a ^ q ∧
                  ∫ t, |t| ^ q * Real.exp (c * a * |t|) *
                      ‖(KWFull K K' ν β M ω ϖ t).comp (embG K K' ν β H J Kg)‖ ≤
                    C_mom q * N * √P / a ^ q ∧
                  ∫ t, |t| ^ q * Real.exp (c * a * |t|) *
                      ‖(KW K K' ν β M ω ϖ t).comp (burnOp K K' ν β)‖ ≤
                    C_mom q * N * P ^ 2 / a ^ q ∧
                  ∫ t, |t| ^ q * Real.exp (c * a * |t|) *
                      ‖(KWFull K K' ν β M ω ϖ t).comp (burnOp K K' ν β)‖ ≤
                    C_mom q * N * P ^ 2 / a ^ q := by
  obtain ⟨Cdyad, hCd0, hdyad⟩ := dyadic_three_quarter_canon
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  obtain ⟨hν1, hν2, KN_o, DN_o, β_o, hKNo1, hobs_fam⟩ :=
    family_ordinary_obs_package_at_unifEpsStar hF hL1 hL2 hM0 hω hωs hd₀
  obtain ⟨KN_c, DN_c, β_c, hKNc1, hcm_fam⟩ :=
    family_central_modes_package hF hν1 hν2 hM0 hω hωs hd₀
  let KN0 : ℝ := max KN_o KN_c
  let DN0 : ℕ := max DN_o DN_c
  have hKN01 : 1 ≤ KN0 := hKNo1.trans (le_max_left _ _)
  let KN : ℝ := KN0 ^ 8
  let DN : ℕ := 8 * DN0
  have hKN1 : 1 ≤ KN := one_le_pow₀ hKN01
  refine ⟨1 / 1024, by norm_num, by norm_num, fun {c} hc hcb => ?_⟩
  refine ⟨KN, DN, ordFieldMomConst Cdyad (1 / 1024) c c₂ 7200, max β_o β_c, hKN1,
    fun q => ordFieldMomConst_pos hCd0 hcb hc₂ (by norm_num) q, fun β hβ => ?_⟩
  obtain ⟨ha, hP0, ha1, hP1, h2aP, hU_open, hU_sub, hRQ_d, hU_d, _, _,
    hpin_bd, hFaX_bd, hFaY_bd, hburn_bd, hRQ_lo, hRQ_hi, _, _, hobs_lo, hobs_hi⟩ :=
    hobs_fam β ((le_max_left _ _).trans hβ)
  obtain ⟨_, _, _, _, _, _, _, _, hφ_dom, hPi_sum, _, _, _, _, hφX_bd, hψ_bd, _, _, hpin_split⟩ :=
    hcm_fam β ((le_max_right _ _).trans hβ)
  let a := Actual.famA K K' ν β
  let P := famP K K' ν β
  let N0 := KN0 * (a + 1) ^ DN0
  let N := KN * (a + 1) ^ DN
  have ha0 : 0 < a := ha
  have hP0_let : 0 < P := hP0
  have ha1_pos : 1 ≤ a + 1 := by linarith
  have hN01 : 1 ≤ N0 := one_le_mul_of_one_le_of_one_le hKN01 (one_le_pow₀ ha1_pos)
  have hNo_le : KN_o * (a + 1) ^ DN_o ≤ N0 :=
    mul_le_mul (le_max_left _ _) (pow_le_pow_right₀ ha1_pos (le_max_left _ _)) (by positivity) (by positivity)
  have hNc_le : KN_c * (a + 1) ^ DN_c ≤ N0 :=
    mul_le_mul (le_max_right _ _) (pow_le_pow_right₀ ha1_pos (le_max_right _ _)) (by positivity) (by positivity)
  have hN07_le : N0 ^ 7 ≤ N := by
    have h8 : N0 ^ 8 = N := by unfold N N0 KN DN; rw [mul_pow, ← pow_mul]; ring
    rw [← h8]; exact pow_le_pow_right₀ hN01 (by norm_num)
  have hN08_eq : N0 ^ 7 * N0 = N := by
    unfold N N0 KN DN; rw [← pow_succ, mul_pow, ← pow_mul]; ring
  have hbc : 0 < (1 / 1024 : ℝ) - c := by linarith
  refine ⟨ha, hP0, ha1, hP1, h2aP, fun ϖ hϖa hϖ1 hϖ2 => ?_⟩
  have hϖ0 : 0 < ϖ := by linarith
  have hϖ_sub0 : 0 < ϖ - a := by linarith
  have hϖ_over : ϖ / (ϖ - a) ≤ 2 := by rw [div_le_iff₀ hϖ_sub0]; linarith
  -- First obtain `IsInvFourierCont` for `Kord` and `KordFull` from `ordinarykernelv4_pointwise_step`
  let φX : Fin 2 → X2Space a :=
    ![(Canon.phiS K K' ν β hν1 hν2.le ha).1, (Canon.phiA K K' ν β hν1 hν2.le ha).1]
  let ψ : Fin 2 → X2Space a →L[ℂ] ℂ :=
    ![Canon.psiS K K' ν β hν1 hν2.le ha, Canon.psiA K K' ν β hν1 hν2.le ha]
  obtain ⟨hKord_ifc, _, hKordFull_ifc, _, -, -⟩ :=
    ordinarykernelv4_pointwise_step (Cstar := 7200) (N := N0)
      ha hP0 ha1 hP1 hc hcb (by norm_num) hc₁ hϖa hϖ1 hϖ2 (by norm_num) hN01 hCd0 @hdyad
      hU_open hU_sub hRQ_d hU_d
      (hpin_bd.trans (div_le_div_of_nonneg_right hNo_le hP0.le))
      (hFaY_bd.trans (mul_le_mul_of_nonneg_right hNo_le hP0.le))
      (fun z hz hR => (hRQ_lo z hz hR).trans (mul_le_mul_of_nonneg_right hNo_le (by positivity)))
      (fun z hz hR => (hRQ_hi z hz hR).trans (mul_le_mul_of_nonneg_right hNo_le (by positivity)))
      (fun z hz hR => (hobs_lo z hz hR).trans (mul_le_mul_of_nonneg_right hNo_le (by positivity)))
      (fun z hz hR => (hobs_hi z hz hR).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hNo_le (Real.sqrt_nonneg P)) (by positivity)))
      φX ψ hφ_dom hPi_sum
      (fun i => (hψ_bd i).trans hNc_le)
      (fun i => ⟨(hpin_split i (hφ_dom i)).1.trans (div_le_div_of_nonneg_right hNc_le hP0.le),
        (hpin_split i (hφ_dom i)).2.trans (div_le_div_of_nonneg_right hNc_le hP0.le)⟩)
  -- Invert `WMX z = RQ z - (kM z).smulRight Actual.Fa` via `hdyad`
  obtain ⟨hV_open, hV_sub, -, hk_diff, -, hpin_diff, hband⟩ :=
    ordinarykernelv4_bands_uniform (b := 1 / 1024) (Cstar := 7200) (N := N0)
      ha1 hP1 (by norm_num) hϖa hϖ2 (by norm_num) hN01 hU_open hU_sub
      (RQ K K' ν β) (Uobs K K' ν β M) hRQ_d hU_d (pinY0 K K' ν β M ω) (FaY0 K K' ν β M)
      (hpin_bd.trans (div_le_div_of_nonneg_right hNo_le hP0.le))
      (hFaY_bd.trans (mul_le_mul_of_nonneg_right hNo_le hP0.le))
      (fun z hz hR => (hRQ_lo z hz hR).trans (mul_le_mul_of_nonneg_right hNo_le (by positivity)))
      (fun z hz hR => (hRQ_hi z hz hR).trans (mul_le_mul_of_nonneg_right hNo_le (by positivity)))
      (fun z hz hR => (hobs_lo z hz hR).trans (mul_le_mul_of_nonneg_right hNo_le (by positivity)))
      (fun z hz hR => (hobs_hi z hz hR).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hNo_le (Real.sqrt_nonneg P)) (by positivity)))
  set V : Set ℂ := {z : ℂ | |z.re| < a / 64} ∩ {z : ℂ | -(ϖ / 2) < z.re}
  set Bmax : ℝ := max (ordinaryBandConst c₂ 7200 0)
    (max (ordinaryBandConst c₂ 7200 1) (ordinaryBandConst c₂ 7200 2))
  have hBmax0 : 0 < Bmax := lt_of_lt_of_le (ordinaryBandConst_pos hc₂ (by norm_num) 0) (le_max_left _ _)
  have hRQ_diff : DifferentiableOn ℂ (RQ K K' ν β) V := fun z hz =>
    (hRQ_d z hz.1).differentiableAt.differentiableWithinAt
  set Lx : (X2Space a →L[ℂ] ℂ) →L[ℂ] (X2Space a →L[ℂ] X2Space a) :=
    (ContinuousLinearMap.smulRightL ℂ (X2Space a) (X2Space a)).flip (Actual.Fa K K' ν β)
  have hWMX_diff : DifferentiableOn ℂ (WMX K K' ν β M ω ϖ) V :=
    hRQ_diff.sub (Lx.differentiable.comp_differentiableOn hk_diff)
  have hRQ_unif : ∀ z : ℂ, |z.re| ≤ (1 / 1024 : ℝ) * a →
      ‖RQ K K' ν β z‖ ≤ N0 * (a + |z.im|) ^ (-(3 : ℝ) / 4) := fun z hz => by
    have hR1 : 1 ≤ a + |z.im| := by linarith [abs_nonneg z.im]
    rcases le_or_gt (a + |z.im|) (7200 * P ^ 2) with hR | hR
    · exact (hRQ_lo z hz hR).trans (mul_le_mul_of_nonneg_right hNo_le (by positivity))
    · exact ((hRQ_hi z hz hR.le).trans (mul_le_mul_of_nonneg_right hNo_le (by positivity))).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)) (by positivity))
  have hpin_unif : ∀ m ≤ 2, ∀ z : ℂ, |z.re| ≤ (1 / 1024 : ℝ) * a →
      ‖iteratedDeriv m (pinM K K' ν β M ω) z‖ ≤
        Bmax * N0 ^ 6 * (a + |z.im|) ^ (-(3 * ((m : ℝ) + 1) / 4)) := by
    intro m hm z hz
    set R := a + |z.im|
    have hR1 : 1 ≤ R := by unfold R; linarith [abs_nonneg z.im]
    have hCm : ordinaryBandConst c₂ 7200 m ≤ Bmax := by
      unfold Bmax; interval_cases m
      · exact le_max_left _ _
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
    have hNm : N0 ^ (m + 4) ≤ N0 ^ 6 := pow_le_pow_right₀ hN01 (by omega)
    have hPinv : P ^ (-(1 : ℝ) / 2) ≤ 1 := by
      calc P ^ (-(1 : ℝ) / 2) ≤ P ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
        _ = 1 := Real.rpow_zero P
    have hRpow : R ^ (-(3 : ℝ) / 4 - (m : ℝ)) ≤ R ^ (-(3 * ((m : ℝ) + 1) / 4)) :=
      Real.rpow_le_rpow_of_exponent_le hR1 (by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith)
    obtain ⟨hlo, hhi⟩ := hband m z hz
    rcases le_or_gt R (7200 * P ^ 2) with hR | hR
    · exact (hlo hR).2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul hCm hNm (by positivity) hBmax0.le) (by positivity))
    · calc ‖iteratedDeriv m (pinM K K' ν β M ω) z‖
          ≤ ordinaryBandConst c₂ 7200 m * N0 ^ (m + 4) * P ^ (-(1 : ℝ) / 2) * R ^ (-(3 : ℝ) / 4 - (m : ℝ)) :=
            (hhi hR.le).2
        _ ≤ (Bmax * N0 ^ 6) * 1 * R ^ (-(3 * ((m : ℝ) + 1) / 4)) :=
            mul_le_mul (mul_le_mul (mul_le_mul hCm hNm (by positivity) hBmax0.le) hPinv (by positivity) (by positivity))
              hRpow (by positivity) (by positivity)
        _ = Bmax * N0 ^ 6 * R ^ (-(3 * ((m : ℝ) + 1) / 4)) := by ring
  obtain ⟨_, _, hφ1_diff, -, hfilt_bd⟩ := Wave2.scalar_filter_deriv_bounds ha0 (by norm_num : (1 / 1024 : ℝ) ≤ 1 / 4) hϖa
  have hk_unif : ∀ j ≤ 2, ∀ z : ℂ, |z.re| ≤ (1 / 1024 : ℝ) * a →
      ‖iteratedDeriv j (kM K K' ν β M ω ϖ) z‖ ≤
        1536 * Bmax * N0 ^ 6 * (a + |z.im|) ^ (-(3 * ((j : ℝ) + 1) / 4)) := by
    intro j hj z hz
    set R := a + |z.im|
    have hR1 : 1 ≤ R := by unfold R; linarith [abs_nonneg z.im]
    have hR0 : 0 < R := by linarith
    have hpin_diff' : DifferentiableOn ℂ (pinM K K' ν β M ω) V := hpin_diff
    change ‖iteratedDeriv j (fun w : ℂ => ((ϖ : ℂ) / (w + (ϖ : ℂ))) • pinM K K' ν β M ω w) z‖ ≤ _
    rw [Wave2.iteratedDeriv_smul_holo hV_open (hφ1_diff.mono inter_subset_right) hpin_diff' j z (hV_sub z hz)]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ k ∈ Finset.range (j + 1),
        ‖(j.choose k : ℂ) • (iteratedDeriv k (fun w : ℂ => (ϖ : ℂ) / (w + (ϖ : ℂ))) z •
            iteratedDeriv (j - k) (pinM K K' ν β M ω) z)‖ ≤
          512 * Bmax * N0 ^ 6 * R ^ (-(3 * ((j : ℝ) + 1) / 4)) := by
      intro k hk
      have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [norm_smul, norm_smul, Complex.norm_natCast]
      have h1 := (hfilt_bd k z hz).1
      have h2 := hpin_unif (j - k) (by omega) z hz
      have hc_le : (j.choose k : ℝ) ≤ 4 := by
        exact_mod_cast (Nat.choose_le_two_pow j k).trans (by interval_cases j <;> norm_num)
      have hf4 : (k.factorial : ℝ) * (4 : ℝ) ^ (k + 1) ≤ 128 := by
        have : k ≤ 2 := by omega
        interval_cases k <;> norm_num
      have hRexp : R ^ (-(k : ℝ)) * R ^ (-(3 * (((j - k : ℕ) : ℝ) + 1) / 4)) ≤
          R ^ (-(3 * ((j : ℝ) + 1) / 4)) := by
        rw [← Real.rpow_add hR0]
        refine Real.rpow_le_rpow_of_exponent_le hR1 ?_
        rw [Nat.cast_sub hkj]; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
      calc (j.choose k : ℝ) * (‖iteratedDeriv k (fun w : ℂ => (ϖ : ℂ) / (w + (ϖ : ℂ))) z‖ *
              ‖iteratedDeriv (j - k) (pinM K K' ν β M ω) z‖)
          ≤ 4 * (((k.factorial : ℝ) * (4 : ℝ) ^ (k + 1) * R ^ (-(k : ℝ))) *
              (Bmax * N0 ^ 6 * R ^ (-(3 * (((j - k : ℕ) : ℝ) + 1) / 4)))) :=
            mul_le_mul hc_le (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) (by positivity) (by norm_num)
        _ = (4 * ((k.factorial : ℝ) * (4 : ℝ) ^ (k + 1))) * (Bmax * N0 ^ 6) *
              (R ^ (-(k : ℝ)) * R ^ (-(3 * (((j - k : ℕ) : ℝ) + 1) / 4))) := by ring
        _ ≤ (4 * 128) * (Bmax * N0 ^ 6) * R ^ (-(3 * ((j : ℝ) + 1) / 4)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf4 (by norm_num)) (by positivity))
              hRexp (by positivity) (by positivity)
        _ = 512 * Bmax * N0 ^ 6 * R ^ (-(3 * ((j : ℝ) + 1) / 4)) := by ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hj3 : ((j + 1 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast Nat.succ_le_succ hj
    calc ((j + 1 : ℕ) : ℝ) * (512 * Bmax * N0 ^ 6 * R ^ (-(3 * ((j : ℝ) + 1) / 4)))
        ≤ 3 * (512 * Bmax * N0 ^ 6 * R ^ (-(3 * ((j : ℝ) + 1) / 4))) :=
          mul_le_mul_of_nonneg_right hj3 (by positivity)
      _ = 1536 * Bmax * N0 ^ 6 * R ^ (-(3 * ((j : ℝ) + 1) / 4)) := by ring
  have hiter_RQ := Wave2.iteratedDeriv_multiplier_eq hU_open hRQ_d hRQ_d
  have hWMX_unif : ∀ j ≤ 2, ∀ z : ℂ, |z.re| ≤ (1 / 1024 : ℝ) * a →
      ‖iteratedDeriv j (WMX K K' ν β M ω ϖ) z‖ ≤
        (2 + 1536 * Bmax) * N0 ^ 7 * P * (a + |z.im|) ^ (-(3 * ((j : ℝ) + 1) / 4)) := by
    intro j hj z hz
    set R := a + |z.im|
    have hR0 : 0 < R := by unfold R; linarith [abs_nonneg z.im]
    have hiter_sub : ∀ n : ℕ, ∀ w ∈ V,
        iteratedDeriv n (WMX K K' ν β M ω ϖ) w =
          iteratedDeriv n (RQ K K' ν β) w - Lx (iteratedDeriv n (kM K K' ν β M ω ϖ) w) := by
      intro n
      induction n with
      | zero => intro w _; simp [iteratedDeriv_zero, WMX, Lx]
      | succ n ih =>
        intro w hw
        rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ]
        have hev : iteratedDeriv n (WMX K K' ν β M ω ϖ) =ᶠ[𝓝 w]
            fun u => iteratedDeriv n (RQ K K' ν β) u - Lx (iteratedDeriv n (kM K K' ν β M ω ϖ) u) := by
          filter_upwards [hV_open.mem_nhds hw] with u hu; exact ih u hu
        rw [hev.deriv_eq]
        have hRQ_n : DifferentiableOn ℂ (iteratedDeriv n (RQ K K' ν β)) V := by
          clear ih hev; induction n with
          | zero => simpa [iteratedDeriv_zero] using hRQ_diff
          | succ m ihm => simpa [iteratedDeriv_succ] using ihm.deriv hV_open
        have hk_n : DifferentiableOn ℂ (iteratedDeriv n (kM K K' ν β M ω ϖ)) V := by
          clear ih hev hRQ_n; induction n with
          | zero =>
              have hk_diff' : DifferentiableOn ℂ (kM K K' ν β M ω ϖ) V := hk_diff
              simpa [iteratedDeriv_zero] using hk_diff'
          | succ m ihm => simpa [iteratedDeriv_succ] using ihm.deriv hV_open
        exact ((hRQ_n.differentiableAt (hV_open.mem_nhds hw)).hasDerivAt.sub
          (Lx.hasFDerivAt.comp_hasDerivAt w (hk_n.differentiableAt (hV_open.mem_nhds hw)).hasDerivAt)).deriv
    rw [hiter_sub j z (hV_sub z hz)]
    have hRQ_j : ‖iteratedDeriv j (RQ K K' ν β) z‖ ≤
        2 * N0 ^ 7 * P * R ^ (-(3 * ((j : ℝ) + 1) / 4)) := by
      rw [hiter_RQ j z (hU_sub z hz), norm_smul, norm_mul, norm_pow, norm_neg, norm_one,
        one_pow, one_mul, Complex.norm_natCast]
      have hpow : ‖RQ K K' ν β z ^ j * RQ K K' ν β z‖ ≤ (N0 * R ^ (-(3 : ℝ) / 4)) ^ (j + 1) := by
        rw [← pow_succ]
        exact clm_opNorm_pow_le (RQ K K' ν β z) (hRQ_unif z hz) (j + 1)
      have hpow' : (N0 * R ^ (-(3 : ℝ) / 4)) ^ (j + 1) =
          N0 ^ (j + 1) * R ^ (-(3 * ((j : ℝ) + 1) / 4)) := by
        rw [mul_pow, ← Real.rpow_natCast (R ^ (-(3 : ℝ) / 4)) (j + 1), ← Real.rpow_mul hR0.le]
        congr 2; push_cast; ring
      have hfac2 : (j.factorial : ℝ) ≤ 2 := by interval_cases j <;> norm_num
      have hN1 : N0 ^ (j + 1) ≤ N0 ^ 7 := pow_le_pow_right₀ hN01 (by omega)
      calc (j.factorial : ℝ) * ‖RQ K K' ν β z ^ j * RQ K K' ν β z‖
          ≤ 2 * (N0 ^ (j + 1) * R ^ (-(3 * ((j : ℝ) + 1) / 4))) :=
            mul_le_mul hfac2 (hpow.trans_eq hpow') (norm_nonneg _) (by norm_num)
        _ ≤ 2 * (N0 ^ 7 * P * R ^ (-(3 * ((j : ℝ) + 1) / 4))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (hN1.trans (le_mul_of_one_le_right (by positivity) hP1)) (by positivity)) (by norm_num)
        _ = 2 * N0 ^ 7 * P * R ^ (-(3 * ((j : ℝ) + 1) / 4)) := by ring
    have hLx_j : ‖Lx (iteratedDeriv j (kM K K' ν β M ω ϖ) z)‖ ≤
        1536 * Bmax * N0 ^ 7 * P * R ^ (-(3 * ((j : ℝ) + 1) / 4)) := by
      have hFaX0 : ‖Actual.Fa K K' ν β‖ ≤ N0 * P := hFaX_bd.trans (mul_le_mul_of_nonneg_right hNo_le hP0.le)
      calc ‖(iteratedDeriv j (kM K K' ν β M ω ϖ) z).smulRight (Actual.Fa K K' ν β)‖
          ≤ ‖iteratedDeriv j (kM K K' ν β M ω ϖ) z‖ * ‖Actual.Fa K K' ν β‖ :=
            opNorm_smulRight_le _ _
        _ ≤ (1536 * Bmax * N0 ^ 6 * R ^ (-(3 * ((j : ℝ) + 1) / 4))) * (N0 * P) :=
            mul_le_mul (hk_unif j hj z hz) hFaX0 (norm_nonneg _) (by positivity)
        _ = 1536 * Bmax * (N0 ^ 6 * N0) * P * R ^ (-(3 * ((j : ℝ) + 1) / 4)) := by ring
        _ = 1536 * Bmax * N0 ^ 7 * P * R ^ (-(3 * ((j : ℝ) + 1) / 4)) := by rw [← pow_succ]
    exact (norm_sub_le _ _).trans (by linarith)
  obtain ⟨hKWX_ifc, -, hKWX_mom⟩ := hdyad ha1 hc hcb
    (D := (2 + 1536 * Bmax) * N0 ^ 7 * P) (by positivity) hV_open hV_sub hWMX_diff fun z hz => by
    refine ⟨?_, ?_, ?_⟩
    · have h0 := hWMX_unif 0 (by norm_num) z hz
      rw [iteratedDeriv_zero] at h0
      exact h0.trans_eq (by congr 2; norm_num)
    · have h1 := hWMX_unif 1 (by norm_num) z hz
      rw [iteratedDeriv_one] at h1
      exact h1.trans_eq (by congr 2; norm_num)
    · have h2 := hWMX_unif 2 (by norm_num) z hz
      rw [iteratedDeriv_succ, iteratedDeriv_one] at h2
      exact h2.trans_eq (by congr 2; norm_num)
  -- Identify `KordProd` and `KW`
  let KWX_c := invFourierCont (fun η => WMX K K' ν β M ω ϖ ((η : ℂ) * I))
  have hKordProd_cand : IsInvFourierCont (fun η => MordProd K K' ν β M ω ϖ ((η : ℂ) * I))
      (fun t => (KWX_c t).prod (Kord K K' ν β M ω ϖ t)) :=
    isInvFourierCont_prod hKWX_ifc hKord_ifc
  have hKordProd_eq : KordProd K K' ν β M ω ϖ = fun t => (KWX_c t).prod (Kord K K' ν β M ω ϖ t) :=
    invFourierCont_eq_of_spec hKordProd_cand
  have hKordProd_ifc : IsInvFourierCont (fun η => MordProd K K' ν β M ω ϖ ((η : ℂ) * I))
      (KordProd K K' ν β M ω ϖ) := by rw [hKordProd_eq]; exact hKordProd_cand
  have hKW_eq : KW K K' ν β M ω ϖ = KWX_c := by
    funext t; unfold KW; rw [hKordProd_eq]
    exact ContinuousLinearMap.ext fun g => rfl
  have hKW_ifc : IsInvFourierCont (fun η => WMX K K' ν β M ω ϖ ((η : ℂ) * I)) (KW K K' ν β M ω ϖ) := by
    rw [hKW_eq]; exact hKWX_ifc
  -- Full artificial field kernel `KWFull = KW + causalExpKernel a VX_a + causalExpKernel ϖ VX_ϖ`
  let φY : Fin 2 → Actual.Y0Space a P M := fun i => Actual.toY0 (M := M) ha (Actual.prof K K' ν β) hP0 (φX i) (hφ_dom i)
  let cc : Fin 2 → ℂ := fun i => pinY0 K K' ν β M ω (φY i)
  let r_wa : ℂ := ((ϖ : ℂ) / ((ϖ : ℂ) - (a : ℂ)))
  let VX_a : X2Space a →L[ℂ] X2Space a :=
    ∑ i : Fin 2, ((ψ i).smulRight (φX i) - (r_wa * cc i) • (ψ i).smulRight (Actual.Fa K K' ν β))
  let VX_ϖ : X2Space a →L[ℂ] X2Space a :=
    ∑ i : Fin 2, (r_wa * cc i) • (ψ i).smulRight (Actual.Fa K K' ν β)
  have hPiY0 := PiCenY0_eq_sum_modes (M := M) ha hP0 φX ψ hφ_dom hPi_sum
  have hWMXArt_eq : (fun η : ℝ => WMXArt K K' ν β M ω ϖ ((η : ℂ) * I)) =
      fun η : ℝ => WMX K K' ν β M ω ϖ ((η : ℂ) * I) +
        ((((η : ℂ) * I + (a : ℂ))⁻¹ • VX_a) + (((η : ℂ) * I + (ϖ : ℂ))⁻¹ • VX_ϖ)) := by
    funext η
    set z : ℂ := (η : ℂ) * I
    have hza : z + (a : ℂ) ≠ 0 := fun h0 => by
      have := congrArg Complex.re h0; simp [z] at this; linarith
    have hzϖ : z + (ϖ : ℂ) ≠ 0 := fun h0 => by
      have := congrArg Complex.re h0; simp [z] at this; linarith
    have hϖaC : (ϖ : ℂ) - (a : ℂ) ≠ 0 := by
      have : ((ϖ - a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hϖ_sub0.ne'
      simpa using this
    obtain ⟨hpf_k, -⟩ := partial_frac_filter hza hzϖ hϖaC
    refine ContinuousLinearMap.ext fun g => ?_
    simp only [WMXArt, WMX, Rart, kMArt, kM, pinMArt, pinM, UobsArt, sub_apply,
      add_apply, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, hPi_sum g, hPiY0,
      map_add, map_smul, smul_eq_mul, smul_smul, VX_a, VX_ϖ, r_wa, Fin.sum_univ_two]
    exact central_filter_split_X hza hzϖ hϖaC (RQ K K' ν β z g) (Actual.Fa K K' ν β)
      (φX 0) (φX 1) (pinY0 K K' ν β M ω (Uobs K K' ν β M z g)) (cc 0) (cc 1) (ψ 0 g) (ψ 1 g)
  let KWXFull_cand : ℝ → X2Space a →L[ℂ] X2Space a :=
    fun t => KW K K' ν β M ω ϖ t + (causalExpKernel a VX_a t + causalExpKernel ϖ VX_ϖ t)
  have hKWXFull_ifc : IsInvFourierCont (fun η => WMXArt K K' ν β M ω ϖ ((η : ℂ) * I)) KWXFull_cand := by
    rw [hWMXArt_eq]
    exact isInvFourierCont_add hKW_ifc
      (isInvFourierCont_add (isInvFourierCont_causalExpKernel ha0 VX_a)
        (isInvFourierCont_causalExpKernel hϖ0 VX_ϖ))
  have hKordProdFull_cand : IsInvFourierCont (fun η => MordProdArt K K' ν β M ω ϖ ((η : ℂ) * I))
      (fun t => (KWXFull_cand t).prod (KordFull K K' ν β M ω ϖ t)) :=
    isInvFourierCont_prod hKWXFull_ifc hKordFull_ifc
  have hKordProdFull_eq : KordProdFull K K' ν β M ω ϖ =
      fun t => (KWXFull_cand t).prod (KordFull K K' ν β M ω ϖ t) :=
    invFourierCont_eq_of_spec hKordProdFull_cand
  have hKordProdFull_ifc : IsInvFourierCont (fun η => MordProdArt K K' ν β M ω ϖ ((η : ℂ) * I))
      (KordProdFull K K' ν β M ω ϖ) := by rw [hKordProdFull_eq]; exact hKordProdFull_cand
  have hKWFull_eq : KWFull K K' ν β M ω ϖ = KWXFull_cand := by
    funext t; unfold KWFull; rw [hKordProdFull_eq]
    exact ContinuousLinearMap.ext fun g => rfl
  have hKWFull_ifc : IsInvFourierCont (fun η => WMXArt K K' ν β M ω ϖ ((η : ℂ) * I))
      (KWFull K K' ν β M ω ϖ) := by rw [hKWFull_eq]; exact hKWXFull_ifc
  -- Norm bounds on `VX_a` and `VX_ϖ`
  have hrwa_norm : ‖r_wa‖ ≤ 2 := by
    have h1 : ‖r_wa‖ = ϖ / (ϖ - a) := by
      unfold r_wa
      rw [show (ϖ : ℂ) - (a : ℂ) = ((ϖ - a : ℝ) : ℂ) by push_cast; rfl, norm_div,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hϖ0.le, Real.norm_of_nonneg hϖ_sub0.le]
    rw [h1]; exact hϖ_over
  have hP0_let : 0 < P := hP0
  have hFaX0 : ‖Actual.Fa K K' ν β‖ ≤ N0 * P := hFaX_bd.trans (mul_le_mul_of_nonneg_right hNo_le hP0.le)
  have hV_term : ∀ i : Fin 2, ‖(r_wa * cc i) • (ψ i).smulRight (Actual.Fa K K' ν β)‖ ≤ 2 * N0 ^ 3 := fun i => by
    rw [norm_smul, norm_mul]
    have hsr : ‖(ψ i).smulRight (Actual.Fa K K' ν β)‖ ≤ N0 ^ 2 * P :=
      (opNorm_smulRight_le _ _).trans
        ((mul_le_mul ((hψ_bd i).trans hNc_le) hFaX0 (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have hci : ‖cc i‖ ≤ N0 / P := (hpin_split i (hφ_dom i)).1.trans (div_le_div_of_nonneg_right hNc_le hP0.le)
    calc ‖r_wa‖ * ‖cc i‖ * ‖(ψ i).smulRight (Actual.Fa K K' ν β)‖
        ≤ (2 * (N0 / P)) * (N0 ^ 2 * P) :=
          mul_le_mul (mul_le_mul hrwa_norm hci (norm_nonneg _) (by norm_num)) hsr (norm_nonneg _) (by positivity)
      _ = 2 * N0 ^ 3 := by field_simp [hP0_let.ne']
  have hVXa_norm : ‖VX_a‖ ≤ 6 * N0 ^ 7 * P := by
    refine (norm_sum_le _ _).trans ?_
    rw [Fin.sum_univ_two]
    have hbi : ∀ i : Fin 2, ‖(ψ i).smulRight (φX i) - (r_wa * cc i) • (ψ i).smulRight (Actual.Fa K K' ν β)‖ ≤
        3 * N0 ^ 7 * P := fun i => by
      refine (norm_sub_le _ _).trans ?_
      have h1 : ‖(ψ i).smulRight (φX i)‖ ≤ N0 ^ 2 :=
        (opNorm_smulRight_le _ _).trans
          ((mul_le_mul ((hψ_bd i).trans hNc_le) ((hφX_bd i).trans hNc_le) (norm_nonneg _) (by positivity)).trans_eq (by ring))
      have h2 := hV_term i
      have hN27 : N0 ^ 2 ≤ N0 ^ 7 := pow_le_pow_right₀ hN01 (by norm_num)
      have hN37 : N0 ^ 3 ≤ N0 ^ 7 := pow_le_pow_right₀ hN01 (by norm_num)
      have hN7P : N0 ^ 7 ≤ N0 ^ 7 * P := le_mul_of_one_le_right (by positivity) hP1
      linarith
    exact (add_le_add (hbi 0) (hbi 1)).trans_eq (by ring)
  have hVXϖ_norm : ‖VX_ϖ‖ ≤ 6 * N0 ^ 7 * P := by
    refine (norm_sum_le _ _).trans ?_
    rw [Fin.sum_univ_two]
    have hN37 : N0 ^ 3 ≤ N0 ^ 7 := pow_le_pow_right₀ hN01 (by norm_num)
    have hN7P : N0 ^ 7 ≤ N0 ^ 7 * P := le_mul_of_one_le_right (by positivity) hP1
    have hN7P0 : 0 ≤ N0 ^ 7 * P := by positivity
    linarith [hV_term 0, hV_term 1]
  -- Embeddings `embG` (`≤ P^{-1/2}`) and `burnOp` (`≤ N0 * P`)
  have hemb_norm : ‖embG K K' ν β H J Kg‖ ≤ P ^ (-(1 / 2 : ℝ)) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    calc ‖embG K K' ν β H J Kg v‖ ≤ ‖v‖ / √P := BurnRows.norm_embX_le (a := a) hP0 v
      _ = P ^ (-(1 / 2 : ℝ)) * ‖v‖ := by
          rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hP0.le, mul_comm]
  have hburn_norm : ‖burnOp K K' ν β‖ ≤ N0 * P :=
    hburn_bd.trans (mul_le_mul_of_nonneg_right hNo_le hP0.le)
  have hcompG_norm : ‖(ContinuousLinearMap.compL ℂ (GSpace a P H J Kg) (X2Space a) (X2Space a)).flip
      (embG K K' ν β H J Kg)‖ ≤ P ^ (-(1 / 2 : ℝ)) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun T => ?_
    exact (ContinuousLinearMap.opNorm_comp_le T (embG K K' ν β H J Kg)).trans
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hemb_norm (norm_nonneg T))
  have hcompB_norm : ‖(ContinuousLinearMap.compL ℂ (XSpace a) (X2Space a) (X2Space a)).flip
      (burnOp K K' ν β)‖ ≤ N0 * P := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun T => ?_
    exact (ContinuousLinearMap.opNorm_comp_le T (burnOp K K' ν β)).trans
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hburn_norm (norm_nonneg T))
  refine ⟨hKordProd_ifc, hKordProdFull_ifc, hKW_ifc, hKWFull_ifc, fun t => ?_, fun q => ?_⟩
  · constructor
    · rw [hKordProd_eq]; exact ContinuousLinearMap.ext fun g => rfl
    · rw [hKordProdFull_eq]; exact ContinuousLinearMap.ext fun g => rfl
  · have hKW_m : Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖KW K K' ν β M ω ϖ t‖) volume ∧
        ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖KW K K' ν β M ω ϖ t‖ ≤
          ordFieldMomConst Cdyad (1 / 1024) c c₂ 7200 q * N0 ^ 7 * P / a ^ q := by
      rw [hKW_eq]
      refine ⟨(hKWX_mom q).1, (hKWX_mom q).2.trans ?_⟩
      unfold ordFieldMomConst
      rw [mul_pow]
      have h1 : Cdyad * (q.factorial : ℝ) / (((1 / 1024 : ℝ) - c) ^ q * a ^ q) *
          ((2 + 1536 * Bmax) * N0 ^ 7 * P) =
          (Cdyad * (2 + 1536 * Bmax) / ((1 / 1024 : ℝ) - c) ^ q) * (q.factorial : ℝ) * N0 ^ 7 * P / a ^ q := by
        field_simp [hbc.ne', ha0.ne']
      rw [h1]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have : 0 ≤ 12 * (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) * N0 ^ 7 * P := by positivity
      linarith
    have hxa := causalExpKernel_moment_le ha1 hc.le (by linarith) le_rfl VX_a q
    have ha_le_ϖ : a ≤ ϖ := by linarith only [hϖa, ha0]
    have hxϖ := causalExpKernel_moment_le ha1 hc.le (by linarith) ha_le_ϖ VX_ϖ q
    have hxa_bd : ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖causalExpKernel a VX_a t‖ ≤
        6 * (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) * N0 ^ 7 * P / a ^ q := by
      refine hxa.2.trans ?_
      calc (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) / (a * a ^ q) * ‖VX_a‖
          ≤ (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) / (1 * a ^ q) * (6 * N0 ^ 7 * P) :=
            mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_right ha1 (by positivity))) hVXa_norm (norm_nonneg _) (by positivity)
        _ = 6 * (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) * N0 ^ 7 * P / a ^ q := by rw [one_mul]; ring
    have hxϖ_bd : ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖causalExpKernel ϖ VX_ϖ t‖ ≤
        6 * (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) * N0 ^ 7 * P / a ^ q := by
      refine hxϖ.2.trans ?_
      calc (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) / (ϖ * a ^ q) * ‖VX_ϖ‖
          ≤ (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) / (1 * a ^ q) * (6 * N0 ^ 7 * P) :=
            mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_right (by linarith) (by positivity))) hVXϖ_norm (norm_nonneg _) (by positivity)
        _ = 6 * (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) * N0 ^ 7 * P / a ^ q := by rw [one_mul]; ring
    have hcen_m := moment_add_le hxa.1 hxϖ.1 hxa_bd hxϖ_bd
      ((isInvFourierCont_causalExpKernel ha0 VX_a).1.aestronglyMeasurable.add
        (isInvFourierCont_causalExpKernel hϖ0 VX_ϖ).1.aestronglyMeasurable)
    have hKWFull_m : Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖KWFull K K' ν β M ω ϖ t‖) volume ∧
        ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖KWFull K K' ν β M ω ϖ t‖ ≤
          ordFieldMomConst Cdyad (1 / 1024) c c₂ 7200 q * N0 ^ 7 * P / a ^ q := by
      have hKW_int1 : Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖KW K K' ν β M ω ϖ t‖) volume := by
        rw [hKW_eq]; exact (hKWX_mom q).1
      have hKW_bd1 : ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖KW K K' ν β M ω ϖ t‖ ≤
          Cdyad * (q.factorial : ℝ) / (((1 / 1024 : ℝ) - c) * a) ^ q * ((2 + 1536 * Bmax) * N0 ^ 7 * P) := by
        rw [hKW_eq]; exact (hKWX_mom q).2
      have hsum := moment_add_le hKW_int1 hcen_m.1 hKW_bd1 hcen_m.2
        (hKW_ifc.1.aestronglyMeasurable.add
          ((isInvFourierCont_causalExpKernel ha0 VX_a).1.aestronglyMeasurable.add
            (isInvFourierCont_causalExpKernel hϖ0 VX_ϖ).1.aestronglyMeasurable))
      rw [hKWFull_eq]
      refine ⟨hsum.1, hsum.2.trans ?_⟩
      unfold ordFieldMomConst
      rw [mul_pow]
      have h1 : Cdyad * (q.factorial : ℝ) / (((1 / 1024 : ℝ) - c) ^ q * a ^ q) *
          ((2 + 1536 * Bmax) * N0 ^ 7 * P) =
          (Cdyad * (2 + 1536 * Bmax) / ((1 / 1024 : ℝ) - c) ^ q) * (q.factorial : ℝ) * N0 ^ 7 * P / a ^ q := by
        field_simp [hbc.ne', ha0.ne']
      rw [h1]
      exact le_of_eq (by ring)
    have hG_red := moment_comp_clm_le
      ((ContinuousLinearMap.compL ℂ (GSpace a P H J Kg) (X2Space a) (X2Space a)).flip (embG K K' ν β H J Kg))
      hcompG_norm hKW_m.1 hKW_m.2 hKW_ifc.1.aestronglyMeasurable
    have hG_full := moment_comp_clm_le
      ((ContinuousLinearMap.compL ℂ (GSpace a P H J Kg) (X2Space a) (X2Space a)).flip (embG K K' ν β H J Kg))
      hcompG_norm hKWFull_m.1 hKWFull_m.2 hKWFull_ifc.1.aestronglyMeasurable
    have hB_red := moment_comp_clm_le
      ((ContinuousLinearMap.compL ℂ (XSpace a) (X2Space a) (X2Space a)).flip (burnOp K K' ν β))
      hcompB_norm hKW_m.1 hKW_m.2 hKW_ifc.1.aestronglyMeasurable
    have hB_full := moment_comp_clm_le
      ((ContinuousLinearMap.compL ℂ (XSpace a) (X2Space a) (X2Space a)).flip (burnOp K K' ν β))
      hcompB_norm hKWFull_m.1 hKWFull_m.2 hKWFull_ifc.1.aestronglyMeasurable
    have hPsqrt : P ^ (-(1 / 2 : ℝ)) * P = √P := by
      calc P ^ (-(1 / 2 : ℝ)) * P = P ^ (-(1 / 2 : ℝ)) * P ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = P ^ (-(1 / 2 : ℝ) + 1) := (Real.rpow_add hP0 _ _).symm
        _ = √P := by rw [Real.sqrt_eq_rpow]; norm_num
    have hCm0 := (ordFieldMomConst_pos hCd0 hcb hc₂ (by norm_num : (0 : ℝ) < 7200) q).le
    refine ⟨hKW_m.1, hKWFull_m.1, hG_red.1, hG_full.1, hB_red.1, hB_full.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hKW_m.2.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN07_le hCm0) hP0.le) (by positivity))
    · exact hKWFull_m.2.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN07_le hCm0) hP0.le) (by positivity))
    · refine hG_red.2.trans ?_
      calc P ^ (-(1 / 2 : ℝ)) * (ordFieldMomConst Cdyad (1 / 1024) c c₂ 7200 q * N0 ^ 7 * P / a ^ q)
          = ordFieldMomConst Cdyad (1 / 1024) c c₂ 7200 q * N0 ^ 7 * (P ^ (-(1 / 2 : ℝ)) * P) / a ^ q := by ring
        _ = ordFieldMomConst Cdyad (1 / 1024) c c₂ 7200 q * N0 ^ 7 * √P / a ^ q := by rw [hPsqrt]
        _ ≤ ordFieldMomConst Cdyad (1 / 1024) c c₂ 7200 q * N * √P / a ^ q :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hN07_le hCm0) (Real.sqrt_nonneg P)) (by positivity)
    · refine hG_full.2.trans ?_
      calc P ^ (-(1 / 2 : ℝ)) * (ordFieldMomConst Cdyad (1 / 1024) c c₂ 7200 q * N0 ^ 7 * P / a ^ q)
          = ordFieldMomConst Cdyad (1 / 1024) c c₂ 7200 q * N0 ^ 7 * (P ^ (-(1 / 2 : ℝ)) * P) / a ^ q := by ring
        _ = ordFieldMomConst Cdyad (1 / 1024) c c₂ 7200 q * N0 ^ 7 * √P / a ^ q := by rw [hPsqrt]
        _ ≤ ordFieldMomConst Cdyad (1 / 1024) c c₂ 7200 q * N * √P / a ^ q :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hN07_le hCm0) (Real.sqrt_nonneg P)) (by positivity)
    · refine hB_red.2.trans_eq ?_
      change N0 * P * (ordFieldMomConst Cdyad (1 / 1024) c c₂ 7200 q * N0 ^ 7 * P / a ^ q) =
        ordFieldMomConst Cdyad (1 / 1024) c c₂ 7200 q * N * P ^ 2 / a ^ q
      rw [← hN08_eq]; ring
    · refine hB_full.2.trans_eq ?_
      change N0 * P * (ordFieldMomConst Cdyad (1 / 1024) c c₂ 7200 q * N0 ^ 7 * P / a ^ q) =
        ordFieldMomConst Cdyad (1 / 1024) c c₂ 7200 q * N * P ^ 2 / a ^ q
      rw [← hN08_eq]; ring



/-- **Headline uniform-window `ordinarykernelv4_field_actual_unif` (SEAMS S9)**. -/
theorem ordinarykernelv4_field_actual_unif {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') :
    ∃ ε_star : ℝ, 0 < ε_star ∧
      ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
        ∀ {M H J Kg c₁ c₂ : ℝ} {ω : ℝ → ℝ},
          0 < M → 0 < c₁ → c₁ ≤ c₂ →
          Continuous ω → (∀ η, 1 ≤ |η| → ω η = 0) →
          (∫ η, ω η * deriv innerTheta η ≠ 0) →
          ∃ b : ℝ, 0 < b ∧ b ≤ 1 / 4 ∧
            ∀ {c : ℝ}, 0 < c → c < b →
              ∃ (KN : ℝ) (DN : ℕ) (C_mom : ℕ → ℝ) (β₀ : ℝ),
                1 ≤ KN ∧ (∀ q, 0 < C_mom q) ∧
                ∀ β ≥ β₀,
                  ∃ (_ : 0 < Actual.famA K K' ν β) (_ : 0 < famP K K' ν β),
                    let a := Actual.famA K K' ν β
                    let P := famP K K' ν β
                    let N := KN * (a + 1) ^ DN
                    1 ≤ a ∧ 1 ≤ P ∧ 2 * a ≤ P ∧
                    ∀ ϖ : ℝ, 2 * a ≤ ϖ → c₁ * P ≤ ϖ → ϖ ≤ c₂ * P →
                      IsInvFourierCont (fun η => MordProd K K' ν β M ω ϖ ((η : ℂ) * I))
                        (KordProd K K' ν β M ω ϖ) ∧
                      IsInvFourierCont (fun η => MordProdArt K K' ν β M ω ϖ ((η : ℂ) * I))
                        (KordProdFull K K' ν β M ω ϖ) ∧
                      IsInvFourierCont (fun η => WMX K K' ν β M ω ϖ ((η : ℂ) * I))
                        (KW K K' ν β M ω ϖ) ∧
                      IsInvFourierCont (fun η => WMXArt K K' ν β M ω ϖ ((η : ℂ) * I))
                        (KWFull K K' ν β M ω ϖ) ∧
                      (∀ t : ℝ,
                        (ContinuousLinearMap.snd ℂ (X2Space a) (YSpace a P M)).comp
                          (KordProd K K' ν β M ω ϖ t) = Kord K K' ν β M ω ϖ t ∧
                        (ContinuousLinearMap.snd ℂ (X2Space a) (YSpace a P M)).comp
                          (KordProdFull K K' ν β M ω ϖ t) = KordFull K K' ν β M ω ϖ t) ∧
                      ∀ q : ℕ,
                        Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖KW K K' ν β M ω ϖ t‖) volume ∧
                        Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖KWFull K K' ν β M ω ϖ t‖) volume ∧
                        Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) *
                          ‖(KW K K' ν β M ω ϖ t).comp (embG K K' ν β H J Kg)‖) volume ∧
                        Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) *
                          ‖(KWFull K K' ν β M ω ϖ t).comp (embG K K' ν β H J Kg)‖) volume ∧
                        Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) *
                          ‖(KW K K' ν β M ω ϖ t).comp (burnOp K K' ν β)‖) volume ∧
                        Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) *
                          ‖(KWFull K K' ν β M ω ϖ t).comp (burnOp K K' ν β)‖) volume ∧
                        ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖KW K K' ν β M ω ϖ t‖ ≤
                          C_mom q * N * P / a ^ q ∧
                        ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖KWFull K K' ν β M ω ϖ t‖ ≤
                          C_mom q * N * P / a ^ q ∧
                        ∫ t, |t| ^ q * Real.exp (c * a * |t|) *
                            ‖(KW K K' ν β M ω ϖ t).comp (embG K K' ν β H J Kg)‖ ≤
                          C_mom q * N * √P / a ^ q ∧
                        ∫ t, |t| ^ q * Real.exp (c * a * |t|) *
                            ‖(KWFull K K' ν β M ω ϖ t).comp (embG K K' ν β H J Kg)‖ ≤
                          C_mom q * N * √P / a ^ q ∧
                        ∫ t, |t| ^ q * Real.exp (c * a * |t|) *
                            ‖(KW K K' ν β M ω ϖ t).comp (burnOp K K' ν β)‖ ≤
                          C_mom q * N * P ^ 2 / a ^ q ∧
                        ∫ t, |t| ^ q * Real.exp (c * a * |t|) *
                            ‖(KWFull K K' ν β M ω ϖ t).comp (burnOp K K' ν β)‖ ≤
                          C_mom q * N * P ^ 2 / a ^ q :=
  ⟨unifEpsStar hF, unifEpsStar_pos hF,
    fun {_ν} h1 h2 {_M _H _J _Kg _c₁ _c₂} {_ω} hM hc₁ hc₁₂ hω hωs hd =>
      ordinarykernelv4_field_actual_at_unifEpsStar hF h1 h2 hM hc₁ hc₁₂ hω hωs hd⟩

set_option maxHeartbeats 1600000 in
/-- **Uniform-window `ambientkernelv4:theorem`** at `unifEpsStar hF` (SEAMS S9). -/
theorem ambientkernelv4_theorem_actual_at_unifEpsStar {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K')
    {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + unifEpsStar hF)
    {M H J Kg c₁ c₂ : ℝ} {ω : ℝ → ℝ}
    (hM0 : 0 < M) (hH6 : 6 ≤ H) (hJ0 : 0 ≤ J) (hKg0 : 0 ≤ Kg)
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ (c KN : ℝ) (DN : ℕ) (C_mom : ℕ → ℝ) (β₀ : ℝ),
      0 < c ∧ 1 ≤ KN ∧ (∀ q, 0 < C_mom q) ∧
      ∀ β ≥ β₀,
        ∃ (_ : 0 < Actual.famA K K' ν β) (_ : 0 < famP K K' ν β),
          let a := Actual.famA K K' ν β
          let P := famP K K' ν β
          let N := KN * (a + 1) ^ DN
          1 ≤ a ∧ 1 ≤ P ∧ 2 * a ≤ P ∧
          ∀ ϖ : ℝ, 2 * a ≤ ϖ → c₁ * P ≤ ϖ → ϖ ≤ c₂ * P →
            IsInvFourierCont (fun η => MrawPrep K K' ν β H J Kg ((η : ℂ) * I)) (Uprep K K' ν β H J Kg) ∧
            IsInvFourierCont (fun η => MrawPrepArt K K' ν β H J Kg ((η : ℂ) * I)) (UprepFull K K' ν β H J Kg) ∧
            IsInvFourierCont (fun η => MrawBurn K K' ν β ((η : ℂ) * I)) (Uburn K K' ν β) ∧
            IsInvFourierCont (fun η => MrawBurnArt K K' ν β ((η : ℂ) * I)) (UburnFull K K' ν β) ∧
            IsInvFourierCont (fun η => (kM K K' ν β M ω ϖ ((η : ℂ) * I)).comp (embG K K' ν β H J Kg))
              (kPrepRate K K' ν β M H J Kg ω ϖ) ∧
            IsInvFourierCont (fun η => (kM K K' ν β M ω ϖ ((η : ℂ) * I)).comp (burnOp K K' ν β))
              (kBurnRate K K' ν β M ω ϖ) ∧
            IsInvFourierCont (fun η => MfiltPrepX K K' ν β M H J Kg ω ϖ ((η : ℂ) * I))
              (Wprep K K' ν β M H J Kg ω ϖ) ∧
            IsInvFourierCont (fun η => MfiltPrepXArt K K' ν β M H J Kg ω ϖ ((η : ℂ) * I))
              (WprepFull K K' ν β M H J Kg ω ϖ) ∧
            IsInvFourierCont (fun η => MfiltBurnX K K' ν β M ω ϖ ((η : ℂ) * I))
              (Wburn K K' ν β M ω ϖ) ∧
            IsInvFourierCont (fun η => MfiltBurnXArt K K' ν β M ω ϖ ((η : ℂ) * I))
              (WburnFull K K' ν β M ω ϖ) ∧
            (∀ t : ℝ,
              Wprep K K' ν β M H J Kg ω ϖ t =
                Uprep K K' ν β H J Kg t - (kPrepRate K K' ν β M H J Kg ω ϖ t).smulRight (Actual.Fa K K' ν β) ∧
              Wburn K K' ν β M ω ϖ t =
                Uburn K K' ν β t - (kBurnRate K K' ν β M ω ϖ t).smulRight (Actual.Fa K K' ν β)) ∧
            ∀ q : ℕ,
              Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖Uprep K K' ν β H J Kg t‖) volume ∧
              Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖UprepFull K K' ν β H J Kg t‖) volume ∧
              Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖Uburn K K' ν β t‖) volume ∧
              Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖UburnFull K K' ν β t‖) volume ∧
              Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖kPrepRate K K' ν β M H J Kg ω ϖ t‖) volume ∧
              Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖kBurnRate K K' ν β M ω ϖ t‖) volume ∧
              Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖Wprep K K' ν β M H J Kg ω ϖ t‖) volume ∧
              Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖Wburn K K' ν β M ω ϖ t‖) volume ∧
              Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖WprepFull K K' ν β M H J Kg ω ϖ t‖) volume ∧
              Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖WburnFull K K' ν β M ω ϖ t‖) volume ∧
              ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖Uprep K K' ν β H J Kg t‖ ≤
                C_mom q * N / (√P * a ^ q) ∧
              ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖UprepFull K K' ν β H J Kg t‖ ≤
                C_mom q * N / (√P * a ^ q) ∧
              ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖Uburn K K' ν β t‖ ≤
                C_mom q * N / a ^ q ∧
              ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖UburnFull K K' ν β t‖ ≤
                C_mom q * N / a ^ q ∧
              ∫ t, |t| ^ q * Real.exp (c * a * |t|) *
                  (‖kPrepRate K K' ν β M H J Kg ω ϖ t‖ + ‖kBurnRate K K' ν β M ω ϖ t‖) ≤
                C_mom q * N / (P * a ^ q) ∧
              ∫ t, |t| ^ q * Real.exp (c * a * |t|) *
                  (‖Wprep K K' ν β M H J Kg ω ϖ t‖ + ‖Wburn K K' ν β M ω ϖ t‖) ≤
                C_mom q * N / a ^ q ∧
              ∫ t, |t| ^ q * Real.exp (c * a * |t|) *
                  (‖WprepFull K K' ν β M H J Kg ω ϖ t‖ + ‖WburnFull K K' ν β M ω ϖ t‖) ≤
                C_mom q * N / a ^ q := by
  obtain ⟨C34, hC34, hdyad34⟩ := dyadic_three_quarter_canon
  obtain ⟨C12, hC12, hdyad12⟩ := dyadic_half_canon
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  obtain ⟨hν1, hν2, KN_o, DN_o, β_o, hKNo1, hobs_fam⟩ :=
    family_ordinary_obs_package_at_unifEpsStar hF hL1 hL2 hM0 hω hωs hd₀
  obtain ⟨_, _, b_fk, c_fk, KN_fk, DN_fk, β_fk, hcfk0, hcfk_lt, hbfk1024, hKNfk1, hfk_fam⟩ :=
    family_filtered_and_central_bounds_at_unifEpsStar hF hL1 hL2 hM0 hH6 hJ0 hKg0 hω hωs hd₀
  obtain ⟨KN_c, DN_c, β_c, hKNc1, hcm_fam⟩ :=
    family_central_modes_package hF hν1 hν2 hM0 hω hωs hd₀
  let KN0 : ℝ := max (max KN_o KN_fk) KN_c
  let DN0 : ℕ := max (max DN_o DN_fk) DN_c
  have hKN01 : 1 ≤ KN0 := hKNo1.trans ((le_max_left _ _).trans (le_max_left _ _))
  let KN : ℝ := KN0 ^ 3
  let DN : ℕ := 3 * DN0
  have hKN1 : 1 ≤ KN := one_le_pow₀ hKN01
  have hcfk1024 : c_fk < 1 / 1024 := hcfk_lt.trans hbfk1024
  refine ⟨c_fk, KN, DN, ambMomConst C34 C12 b_fk c_fk c₂, max (max β_o β_fk) β_c,
    hcfk0, hKN1, fun q => ambMomConst_pos hC34 hC12 hcfk_lt hcfk1024 hc₂ q, fun β hβ => ?_⟩
  obtain ⟨ha, hP0, ha1, hP1, h2aP, hU_open, hU_sub, hRQ_d, -, -, -,
    -, hFaX_bd, -, -, hRQ_lo, hRQ_hi, hburn_lo, hburn_hi, -, -⟩ :=
    hobs_fam β ((le_max_left _ _).trans ((le_max_left _ _).trans hβ))
  obtain ⟨_, _, _, _, _, -, -, -, -, -, -, hKprep_ifc, -, hKpin_ifc, -, hfk_mom⟩ :=
    hfk_fam β ((le_max_right _ _).trans ((le_max_left _ _).trans hβ))
  obtain ⟨_, _, _, _, _, _, _, _, hφ_dom, hPi_sum, _, _, _, _, hφX_bd, _, hψ_burn, hψ_emb, hpin_split⟩ :=
    hcm_fam β ((le_max_right _ _).trans hβ)
  let a := Actual.famA K K' ν β
  let P := famP K K' ν β
  let N0 := KN0 * (a + 1) ^ DN0
  let N := KN * (a + 1) ^ DN
  have ha0 : 0 < a := ha
  have hP0_let : 0 < P := hP0
  have ha1_pos : 1 ≤ a + 1 := by linarith
  have hN01 : 1 ≤ N0 := one_le_mul_of_one_le_of_one_le hKN01 (one_le_pow₀ ha1_pos)
  have hNo_le : KN_o * (a + 1) ^ DN_o ≤ N0 :=
    mul_le_mul ((le_max_left _ _).trans (le_max_left _ _))
      (pow_le_pow_right₀ ha1_pos ((le_max_left _ _).trans (le_max_left _ _))) (by positivity) (by positivity)
  have hNfk_le : KN_fk * (a + 1) ^ DN_fk ≤ N0 :=
    mul_le_mul ((le_max_right _ _).trans (le_max_left _ _))
      (pow_le_pow_right₀ ha1_pos ((le_max_right _ _).trans (le_max_left _ _))) (by positivity) (by positivity)
  have hNc_le : KN_c * (a + 1) ^ DN_c ≤ N0 :=
    mul_le_mul (le_max_right _ _) (pow_le_pow_right₀ ha1_pos (le_max_right _ _)) (by positivity) (by positivity)
  have hN03_eq : N0 ^ 3 = N := by unfold N N0 KN DN; rw [mul_pow, ← pow_mul]; ring
  have hN0_le : N0 ≤ N := by rw [← hN03_eq]; exact le_self_pow₀ hN01 (by norm_num)
  have hN02_le : N0 ^ 2 ≤ N := by rw [← hN03_eq]; exact pow_le_pow_right₀ hN01 (by norm_num)
  have hFaX0 : ‖Actual.Fa K K' ν β‖ ≤ N0 * P := hFaX_bd.trans (mul_le_mul_of_nonneg_right hNo_le hP0.le)
  have hbc1024 : 0 < (1 / 1024 : ℝ) - c_fk := by linarith
  have hbc_fk : 0 < b_fk - c_fk := by linarith
  have hP_sqrt_inv : P ^ (-(1 / 2 : ℝ)) = 1 / √P := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hP0_let.le]; ring
  have hemb_norm : ‖embG K K' ν β H J Kg‖ ≤ 1 / √P := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    calc ‖embG K K' ν β H J Kg v‖ ≤ ‖v‖ / √P := BurnRows.norm_embX_le (a := a) hP0 v
      _ = (1 / √P) * ‖v‖ := by ring
  -- 1. Invert `MrawPrep` via `hdyad34` (`Uprep`)
  have hRQ_unif : ∀ z : ℂ, |z.re| ≤ (1 / 1024 : ℝ) * a →
      ‖RQ K K' ν β z‖ ≤ N0 * (a + |z.im|) ^ (-(3 : ℝ) / 4) := fun z hz => by
    have hR1 : 1 ≤ a + |z.im| := by linarith [abs_nonneg z.im]
    rcases le_or_gt (a + |z.im|) (7200 * P ^ 2) with hR | hR
    · exact (hRQ_lo z hz hR).trans (mul_le_mul_of_nonneg_right hNo_le (by positivity))
    · exact ((hRQ_hi z hz hR.le).trans (mul_le_mul_of_nonneg_right hNo_le (by positivity))).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)) (by positivity))
  have hMp_d : ∀ z ∈ {z : ℂ | |z.re| < a / 64},
      HasDerivAt (MrawPrep K K' ν β H J Kg) (-((RQ K K' ν β z).comp (MrawPrep K K' ν β H J Kg z))) z :=
    fun z hz => by
      have hcomp := ((ContinuousLinearMap.compL ℂ (GSpace a P H J Kg) (X2Space a) (X2Space a)).flip
        (embG K K' ν β H J Kg)).hasFDerivAt.comp_hasDerivAt z (hRQ_d z hz)
      refine hcomp.congr_deriv ?_; refine ContinuousLinearMap.ext fun x => ?_
      simp [MrawPrep, ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.mul_def]
  have hMp_diff : DifferentiableOn ℂ (MrawPrep K K' ν β H J Kg) {z : ℂ | |z.re| < a / 64} :=
    fun z hz => (hMp_d z hz).differentiableAt.differentiableWithinAt
  have hiter_Mp := Wave2.iteratedDeriv_comp_resolvent_left hU_open hRQ_d hMp_d
  have hMp_unif : ∀ j ≤ 2, ∀ z : ℂ, |z.re| ≤ (1 / 1024 : ℝ) * a →
      ‖iteratedDeriv j (MrawPrep K K' ν β H J Kg) z‖ ≤
        (2 * N0 ^ 3 / √P) * (a + |z.im|) ^ (-(3 * ((j : ℝ) + 1) / 4)) := by
    intro j hj z hz
    set R := a + |z.im|
    have hR0 : 0 < R := by unfold R; linarith [abs_nonneg z.im]
    rw [hiter_Mp j z (hU_sub z hz), norm_smul, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul, Complex.norm_natCast]
    have hpow : ‖RQ K K' ν β z ^ j‖ ≤ N0 ^ j * R ^ (-(3 : ℝ) / 4 * (j : ℝ)) := by
      have h1 := clm_opNorm_pow_le (RQ K K' ν β z) (hRQ_unif z hz) j
      rwa [mul_pow, ← Real.rpow_natCast (R ^ (-(3 : ℝ) / 4)) j, ← Real.rpow_mul hR0.le] at h1
    have hMp0 : ‖MrawPrep K K' ν β H J Kg z‖ ≤ (N0 / √P) * R ^ (-(3 : ℝ) / 4) := by
      calc ‖(RQ K K' ν β z).comp (embG K K' ν β H J Kg)‖
          ≤ ‖RQ K K' ν β z‖ * ‖embG K K' ν β H J Kg‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (N0 * R ^ (-(3 : ℝ) / 4)) * (1 / √P) := mul_le_mul (hRQ_unif z hz) hemb_norm (norm_nonneg _) (by positivity)
        _ = (N0 / √P) * R ^ (-(3 : ℝ) / 4) := by ring
    have hfac2 : (j.factorial : ℝ) ≤ 2 := by interval_cases j <;> norm_num
    have hN1 : N0 ^ j * N0 ≤ N0 ^ 3 := by rw [← pow_succ]; exact pow_le_pow_right₀ hN01 (by omega)
    have hRcomb : R ^ (-(3 : ℝ) / 4 * (j : ℝ)) * R ^ (-(3 : ℝ) / 4) = R ^ (-(3 * ((j : ℝ) + 1) / 4)) := by
      rw [← Real.rpow_add hR0]; congr 1; ring
    calc (j.factorial : ℝ) * ‖(RQ K K' ν β z ^ j).comp (MrawPrep K K' ν β H J Kg z)‖
        ≤ (j.factorial : ℝ) * (‖RQ K K' ν β z ^ j‖ * ‖MrawPrep K K' ν β H J Kg z‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (by positivity)
      _ ≤ 2 * ((N0 ^ j * R ^ (-(3 : ℝ) / 4 * (j : ℝ))) * ((N0 / √P) * R ^ (-(3 : ℝ) / 4))) :=
          mul_le_mul hfac2 (mul_le_mul hpow hMp0 (norm_nonneg _) (by positivity)) (by positivity) (by norm_num)
      _ = (2 * (N0 ^ j * N0) / √P) * (R ^ (-(3 : ℝ) / 4 * (j : ℝ)) * R ^ (-(3 : ℝ) / 4)) := by ring
      _ ≤ (2 * N0 ^ 3 / √P) * R ^ (-(3 * ((j : ℝ) + 1) / 4)) := by
          rw [hRcomb]
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN1 (by norm_num)) (Real.sqrt_nonneg P))
            (by positivity)
  obtain ⟨hUp_ifc, -, hUp_mom⟩ := hdyad34 ha1 hcfk0 hcfk1024 (D := 2 * N0 ^ 3 / √P) (by positivity)
    hU_open hU_sub hMp_diff fun z hz => by
    refine ⟨?_, ?_, ?_⟩
    · have h0 := hMp_unif 0 (by norm_num) z hz
      rw [iteratedDeriv_zero] at h0
      exact h0.trans_eq (by congr 2; norm_num)
    · have h1 := hMp_unif 1 (by norm_num) z hz
      rw [iteratedDeriv_one] at h1
      exact h1.trans_eq (by congr 2; norm_num)
    · have h2 := hMp_unif 2 (by norm_num) z hz
      rw [iteratedDeriv_succ, iteratedDeriv_one] at h2
      exact h2.trans_eq (by congr 2; norm_num)
  -- 2. Invert `MrawBurn` via `hdyad12` (`Uburn`)
  have hMb_d : ∀ z ∈ {z : ℂ | |z.re| < a / 64},
      HasDerivAt (MrawBurn K K' ν β) (-((RQ K K' ν β z).comp (MrawBurn K K' ν β z))) z :=
    fun z hz => by
      have hcomp := ((ContinuousLinearMap.compL ℂ (XSpace a) (X2Space a) (X2Space a)).flip
        (burnOp K K' ν β)).hasFDerivAt.comp_hasDerivAt z (hRQ_d z hz)
      refine hcomp.congr_deriv ?_; refine ContinuousLinearMap.ext fun x => ?_
      simp [MrawBurn, ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.mul_def]
  have hMb_diff : DifferentiableOn ℂ (MrawBurn K K' ν β) {z : ℂ | |z.re| < a / 64} :=
    fun z hz => (hMb_d z hz).differentiableAt.differentiableWithinAt
  have hiter_Mb := Wave2.iteratedDeriv_comp_resolvent_left hU_open hRQ_d hMb_d
  have hMb_0 : ∀ z : ℂ, |z.re| ≤ (1 / 1024 : ℝ) * a →
      ‖MrawBurn K K' ν β z‖ ≤ N0 * (a + |z.im|) ^ (-(1 : ℝ) / 2) := by
    intro z hz
    set R := a + |z.im|
    have hR0 : 0 < R := by unfold R; linarith [abs_nonneg z.im]
    rcases le_or_gt R (7200 * P ^ 2) with hR | hR
    · exact (hburn_lo z hz hR).trans (mul_le_mul_of_nonneg_right hNo_le (by positivity))
    · have hP_le : P ≤ R ^ ((1 : ℝ) / 2) := by
        have h1 : P ^ 2 ≤ R := by linarith
        have h2 := Real.sqrt_le_sqrt h1
        rwa [Real.sqrt_sq hP0.le, Real.sqrt_eq_rpow] at h2
      have hRexp : R ^ ((1 : ℝ) / 2) * R ^ (-(1 : ℝ)) = R ^ (-(1 : ℝ) / 2) := by
        rw [← Real.rpow_add hR0]; congr 1; norm_num
      calc ‖MrawBurn K K' ν β z‖ ≤ N0 * P * R ^ (-(1 : ℝ)) :=
            (hburn_hi z hz hR.le).trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hNo_le hP0.le) (by positivity))
        _ ≤ N0 * R ^ ((1 : ℝ) / 2) * R ^ (-(1 : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP_le (by positivity)) (by positivity)
        _ = N0 * (R ^ ((1 : ℝ) / 2) * R ^ (-(1 : ℝ))) := by ring
        _ = N0 * R ^ (-(1 : ℝ) / 2) := by rw [hRexp]
  have hMb_unif : ∀ j ≤ 2, ∀ z : ℂ, |z.re| ≤ (1 / 1024 : ℝ) * a →
      ‖iteratedDeriv j (MrawBurn K K' ν β) z‖ ≤
        (2 * N0 ^ 3) * (a + |z.im|) ^ (-(1 : ℝ) / 2 - (3 : ℝ) / 4 * (j : ℝ)) := by
    intro j hj z hz
    set R := a + |z.im|
    have hR0 : 0 < R := by unfold R; linarith [abs_nonneg z.im]
    rw [hiter_Mb j z (hU_sub z hz), norm_smul, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul, Complex.norm_natCast]
    have hpow : ‖RQ K K' ν β z ^ j‖ ≤ N0 ^ j * R ^ (-(3 : ℝ) / 4 * (j : ℝ)) := by
      have h1 := clm_opNorm_pow_le (RQ K K' ν β z) (hRQ_unif z hz) j
      rwa [mul_pow, ← Real.rpow_natCast (R ^ (-(3 : ℝ) / 4)) j, ← Real.rpow_mul hR0.le] at h1
    have hfac2 : (j.factorial : ℝ) ≤ 2 := by interval_cases j <;> norm_num
    have hN1 : N0 ^ j * N0 ≤ N0 ^ 3 := by rw [← pow_succ]; exact pow_le_pow_right₀ hN01 (by omega)
    have hRcomb : R ^ (-(3 : ℝ) / 4 * (j : ℝ)) * R ^ (-(1 : ℝ) / 2) =
        R ^ (-(1 : ℝ) / 2 - (3 : ℝ) / 4 * (j : ℝ)) := by
      rw [← Real.rpow_add hR0]; congr 1; ring
    calc (j.factorial : ℝ) * ‖(RQ K K' ν β z ^ j).comp (MrawBurn K K' ν β z)‖
        ≤ (j.factorial : ℝ) * (‖RQ K K' ν β z ^ j‖ * ‖MrawBurn K K' ν β z‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (by positivity)
      _ ≤ 2 * ((N0 ^ j * R ^ (-(3 : ℝ) / 4 * (j : ℝ))) * (N0 * R ^ (-(1 : ℝ) / 2))) :=
          mul_le_mul hfac2 (mul_le_mul hpow (hMb_0 z hz) (norm_nonneg _) (by positivity)) (by positivity) (by norm_num)
      _ = (2 * (N0 ^ j * N0)) * (R ^ (-(3 : ℝ) / 4 * (j : ℝ)) * R ^ (-(1 : ℝ) / 2)) := by ring
      _ ≤ (2 * N0 ^ 3) * R ^ (-(1 : ℝ) / 2 - (3 : ℝ) / 4 * (j : ℝ)) := by
          rw [hRcomb]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN1 (by norm_num)) (by positivity)
  obtain ⟨hUb_ifc, -, hUb_mom⟩ := hdyad12 ha1 hcfk0 hcfk1024 (D := 2 * N0 ^ 3) (by positivity)
    hU_open hU_sub hMb_diff fun z hz => by
    refine ⟨?_, ?_, ?_⟩
    · have h0 := hMb_unif 0 (by norm_num) z hz
      rw [iteratedDeriv_zero] at h0
      exact h0.trans_eq (by congr 2; norm_num)
    · have h1 := hMb_unif 1 (by norm_num) z hz
      rw [iteratedDeriv_one] at h1
      exact h1.trans_eq (by congr 2; norm_num)
    · have h2 := hMb_unif 2 (by norm_num) z hz
      rw [iteratedDeriv_succ, iteratedDeriv_one] at h2
      exact h2.trans_eq (by congr 2; norm_num)
  -- 3. Extract rate-`P` prepared scalar kernel `kPrepP = (fst ∘ snd) ∘ Kprep`
  let L_k : (GSpace a P H J Kg →L[ℂ] YSpace a P M) →L[ℂ] (GSpace a P H J Kg →L[ℂ] ℂ) :=
    ContinuousLinearMap.compL ℂ (GSpace a P H J Kg) (YSpace a P M) ℂ
      ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ (Actual.Y0Space a P M) (ℂ × ℂ)))
  have hLk_norm : ‖L_k‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => ?_
    rw [one_mul]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun v => ?_
    exact ((norm_fst_le _).trans (norm_snd_le (T v))).trans (T.le_opNorm v)
  let kPrepP : ℝ → GSpace a P H J Kg →L[ℂ] ℂ := fun t => L_k (Kprep K K' ν β M H J Kg ω t)
  have hkPrepP_ifc : IsInvFourierCont
      (fun η => (kM K K' ν β M ω P ((η : ℂ) * I)).comp (embG K K' ν β H J Kg)) kPrepP := by
    have h1 := isInvFourierCont_comp_clm L_k hKprep_ifc
    have hMeq : (fun η : ℝ => L_k (Mprep K K' ν β M H J Kg ω P ((η : ℂ) * I))) =
        fun η : ℝ => (kM K K' ν β M ω P ((η : ℂ) * I)).comp (embG K K' ν β H J Kg) := by
      funext η; exact ContinuousLinearMap.ext fun v => rfl
    rwa [hMeq] at h1
  have hkPrepP_mom : ∀ q : ℕ,
      Integrable (fun t => |t| ^ q * Real.exp (c_fk * a * |t|) * ‖kPrepP t‖) volume ∧
      ∫ t, |t| ^ q * Real.exp (c_fk * a * |t|) * ‖kPrepP t‖ ≤
        N0 * (q.factorial : ℝ) / (b_fk - c_fk) ^ q / (P * a ^ q) := fun q => by
    have h1 := moment_comp_clm_le L_k hLk_norm (hfk_mom q).1 (hfk_mom q).2.1 hKprep_ifc.1.aestronglyMeasurable
    refine ⟨h1.1, h1.2.trans ?_⟩
    rw [one_mul]
    exact div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hNfk_le (Nat.cast_nonneg _)) (by positivity))
      (by positivity)
  have hKpin_mom' : ∀ q : ℕ,
      Integrable (fun t => |t| ^ q * Real.exp (c_fk * a * |t|) * ‖Kpin K K' ν β M ω t‖) volume ∧
      ∫ t, |t| ^ q * Real.exp (c_fk * a * |t|) * ‖Kpin K K' ν β M ω t‖ ≤
        N0 * (q.factorial : ℝ) / (b_fk - c_fk) ^ q / (P * a ^ q) := fun q =>
    ⟨(hfk_mom q).2.2.2.2.1, (hfk_mom q).2.2.2.2.2.trans
      (div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hNfk_le (Nat.cast_nonneg _)) (by positivity))
        (by positivity))⟩
  -- Central mode data for `UprepFull, UburnFull, WprepFull, WburnFull`
  let φX : Fin 2 → X2Space a :=
    ![(Canon.phiS K K' ν β hν1 hν2.le ha).1, (Canon.phiA K K' ν β hν1 hν2.le ha).1]
  let ψ : Fin 2 → X2Space a →L[ℂ] ℂ :=
    ![Canon.psiS K K' ν β hν1 hν2.le ha, Canon.psiA K K' ν β hν1 hν2.le ha]
  let φY : Fin 2 → Actual.Y0Space a P M := fun i => Actual.toY0 (M := M) ha (Actual.prof K K' ν β) hP0 (φX i) (hφ_dom i)
  let cc : Fin 2 → ℂ := fun i => pinY0 K K' ν β M ω (φY i)
  have hPiY0 := PiCenY0_eq_sum_modes (M := M) ha hP0 φX ψ hφ_dom hPi_sum
  refine ⟨ha, hP0, ha1, hP1, h2aP, fun ϖ hϖa hϖ1 hϖ2 => ?_⟩
  have hϖ0 : 0 < ϖ := by linarith
  have hϖ_sub0 : 0 < ϖ - a := by linarith
  have hϖ_over : ϖ / (ϖ - a) ≤ 2 := by rw [div_le_iff₀ hϖ_sub0]; linarith
  have hca0 : 0 ≤ c_fk * a := by positivity
  have hca_ϖ : c_fk * a ≤ ϖ / 2 := by nlinarith
  -- 4. Identify `kPrepRate` via rate-change identity from `kPrepP`, and `kBurnRate` via `causalExpConv ϖ Kpin`
  let kPrep_cand : ℝ → GSpace a P H J Kg →L[ℂ] ℂ := fun t =>
    ((ϖ / P : ℝ) : ℂ) • kPrepP t +
      ((1 - ϖ / P : ℝ) : ℂ) • (if t = 0 then 0 else Wave2.causalExpConv ϖ kPrepP t)
  have hkPrep_cand_ifc : IsInvFourierCont
      (fun η => (kM K K' ν β M ω ϖ ((η : ℂ) * I)).comp (embG K K' ν β H J Kg)) kPrep_cand := by
    have hconv := isInvFourierCont_causalExpConv hϖ0 hkPrepP_ifc
    have hsum := isInvFourierCont_add
      (isInvFourierCont_smul ((ϖ / P : ℝ) : ℂ) hkPrepP_ifc)
      (isInvFourierCont_smul ((1 - ϖ / P : ℝ) : ℂ) hconv)
    have hMeq : (fun η : ℝ =>
        ((ϖ / P : ℝ) : ℂ) • ((kM K K' ν β M ω P ((η : ℂ) * I)).comp (embG K K' ν β H J Kg)) +
        ((1 - ϖ / P : ℝ) : ℂ) • (((ϖ : ℂ) / ((η : ℂ) * I + (ϖ : ℂ))) •
          ((kM K K' ν β M ω P ((η : ℂ) * I)).comp (embG K K' ν β H J Kg)))) =
        fun η : ℝ => (kM K K' ν β M ω ϖ ((η : ℂ) * I)).comp (embG K K' ν β H J Kg) := by
      funext η
      set z : ℂ := (η : ℂ) * I
      have hzP : z + (P : ℂ) ≠ 0 := fun h0 => by
        have := congrArg Complex.re h0; simp [z] at this; linarith
      have hzϖ : z + (ϖ : ℂ) ≠ 0 := fun h0 => by
        have := congrArg Complex.re h0; simp [z] at this; linarith
      have hrc := rate_change_identity (Complex.ofReal_ne_zero.mpr hP0.ne') hzP hzϖ
      refine ContinuousLinearMap.ext fun v => ?_
      simp only [kM, add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
      push_cast
      linear_combination (pinM K K' ν β M ω z (embG K K' ν β H J Kg v)) * hrc.symm
    rwa [hMeq] at hsum
  have hkPrep_eq : kPrepRate K K' ν β M H J Kg ω ϖ = kPrep_cand :=
    invFourierCont_eq_of_spec hkPrep_cand_ifc
  have hkPrep_ifc : IsInvFourierCont
      (fun η => (kM K K' ν β M ω ϖ ((η : ℂ) * I)).comp (embG K K' ν β H J Kg))
      (kPrepRate K K' ν β M H J Kg ω ϖ) := by rw [hkPrep_eq]; exact hkPrep_cand_ifc
  let kBurn_cand : ℝ → XSpace a →L[ℂ] ℂ := fun t =>
    if t = 0 then 0 else Wave2.causalExpConv ϖ (Kpin K K' ν β M ω) t
  have hkBurn_cand_ifc : IsInvFourierCont
      (fun η => (kM K K' ν β M ω ϖ ((η : ℂ) * I)).comp (burnOp K K' ν β)) kBurn_cand := by
    have h1 := isInvFourierCont_causalExpConv hϖ0 hKpin_ifc
    have hMeq : (fun η : ℝ => ((ϖ : ℂ) / ((η : ℂ) * I + (ϖ : ℂ))) • Mpin K K' ν β M ω ((η : ℂ) * I)) =
        fun η : ℝ => (kM K K' ν β M ω ϖ ((η : ℂ) * I)).comp (burnOp K K' ν β) := by
      funext η; exact ContinuousLinearMap.ext fun u => by simp [kM, Mpin]
    rwa [hMeq] at h1
  have hkBurn_eq : kBurnRate K K' ν β M ω ϖ = kBurn_cand :=
    invFourierCont_eq_of_spec hkBurn_cand_ifc
  have hkBurn_ifc : IsInvFourierCont
      (fun η => (kM K K' ν β M ω ϖ ((η : ℂ) * I)).comp (burnOp K K' ν β))
      (kBurnRate K K' ν β M ω ϖ) := by rw [hkBurn_eq]; exact hkBurn_cand_ifc
  -- 5. Identify `Wprep = Uprep - kPrepRate • Actual.Fa` and `Wburn = Uburn - kBurnRate • Actual.Fa`
  have hWprep_cand : IsInvFourierCont (fun η => MfiltPrepX K K' ν β M H J Kg ω ϖ ((η : ℂ) * I))
      (fun t => Uprep K K' ν β H J Kg t - (kPrepRate K K' ν β M H J Kg ω ϖ t).smulRight (Actual.Fa K K' ν β)) := by
    have h1 := isInvFourierCont_sub hUp_ifc (isInvFourierCont_smulRight (Actual.Fa K K' ν β) hkPrep_ifc)
    have hMeq : (fun η : ℝ => MrawPrep K K' ν β H J Kg ((η : ℂ) * I) -
        ((kM K K' ν β M ω ϖ ((η : ℂ) * I)).comp (embG K K' ν β H J Kg)).smulRight (Actual.Fa K K' ν β)) =
        fun η : ℝ => MfiltPrepX K K' ν β M H J Kg ω ϖ ((η : ℂ) * I) := by
      funext η; exact ContinuousLinearMap.ext fun v => by simp [MfiltPrepX, WMX, MrawPrep]
    rwa [hMeq] at h1
  have hWprep_eq : Wprep K K' ν β M H J Kg ω ϖ =
      fun t => Uprep K K' ν β H J Kg t - (kPrepRate K K' ν β M H J Kg ω ϖ t).smulRight (Actual.Fa K K' ν β) :=
    invFourierCont_eq_of_spec hWprep_cand
  have hWprep_ifc : IsInvFourierCont (fun η => MfiltPrepX K K' ν β M H J Kg ω ϖ ((η : ℂ) * I))
      (Wprep K K' ν β M H J Kg ω ϖ) := by rw [hWprep_eq]; exact hWprep_cand
  have hWburn_cand : IsInvFourierCont (fun η => MfiltBurnX K K' ν β M ω ϖ ((η : ℂ) * I))
      (fun t => Uburn K K' ν β t - (kBurnRate K K' ν β M ω ϖ t).smulRight (Actual.Fa K K' ν β)) := by
    have h1 := isInvFourierCont_sub hUb_ifc (isInvFourierCont_smulRight (Actual.Fa K K' ν β) hkBurn_ifc)
    have hMeq : (fun η : ℝ => MrawBurn K K' ν β ((η : ℂ) * I) -
        ((kM K K' ν β M ω ϖ ((η : ℂ) * I)).comp (burnOp K K' ν β)).smulRight (Actual.Fa K K' ν β)) =
        fun η : ℝ => MfiltBurnX K K' ν β M ω ϖ ((η : ℂ) * I) := by
      funext η; exact ContinuousLinearMap.ext fun u => by simp [MfiltBurnX, WMX, MrawBurn]
    rwa [hMeq] at h1
  have hWburn_eq : Wburn K K' ν β M ω ϖ =
      fun t => Uburn K K' ν β t - (kBurnRate K K' ν β M ω ϖ t).smulRight (Actual.Fa K K' ν β) :=
    invFourierCont_eq_of_spec hWburn_cand
  have hWburn_ifc : IsInvFourierCont (fun η => MfiltBurnX K K' ν β M ω ϖ ((η : ℂ) * I))
      (Wburn K K' ν β M ω ϖ) := by rw [hWburn_eq]; exact hWburn_cand
  -- 6. Identify the four full artificial kernels `UprepFull, UburnFull, WprepFull, WburnFull`
  let r_wa : ℂ := (ϖ : ℂ) / ((ϖ : ℂ) - (a : ℂ))
  let VG_raw : GSpace a P H J Kg →L[ℂ] X2Space a :=
    ∑ i : Fin 2, ((ψ i).comp (embG K K' ν β H J Kg)).smulRight (φX i)
  let VB_raw : XSpace a →L[ℂ] X2Space a :=
    ∑ i : Fin 2, ((ψ i).comp (burnOp K K' ν β)).smulRight (φX i)
  let VG_fil : GSpace a P H J Kg →L[ℂ] X2Space a :=
    ∑ i : Fin 2, (r_wa * cc i) • ((ψ i).comp (embG K K' ν β H J Kg)).smulRight (Actual.Fa K K' ν β)
  let VB_fil : XSpace a →L[ℂ] X2Space a :=
    ∑ i : Fin 2, (r_wa * cc i) • ((ψ i).comp (burnOp K K' ν β)).smulRight (Actual.Fa K K' ν β)
  have hUprepFull_eq_M : (fun η : ℝ => MrawPrepArt K K' ν β H J Kg ((η : ℂ) * I)) =
      fun η : ℝ => MrawPrep K K' ν β H J Kg ((η : ℂ) * I) + (((η : ℂ) * I + (a : ℂ))⁻¹ • VG_raw) := by
    funext η; refine ContinuousLinearMap.ext fun v => ?_
    simp only [MrawPrepArt, MrawPrep, Rart, VG_raw, ContinuousLinearMap.comp_apply, add_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply, hPi_sum, Fin.sum_univ_two, smul_add]
    rfl
  have hUburnFull_eq_M : (fun η : ℝ => MrawBurnArt K K' ν β ((η : ℂ) * I)) =
      fun η : ℝ => MrawBurn K K' ν β ((η : ℂ) * I) + (((η : ℂ) * I + (a : ℂ))⁻¹ • VB_raw) := by
    funext η; refine ContinuousLinearMap.ext fun u => ?_
    simp only [MrawBurnArt, MrawBurn, Rart, VB_raw, ContinuousLinearMap.comp_apply, add_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply, hPi_sum, Fin.sum_univ_two, smul_add]
    rfl
  have hWprepFull_eq_M : (fun η : ℝ => MfiltPrepXArt K K' ν β M H J Kg ω ϖ ((η : ℂ) * I)) =
      fun η : ℝ => MfiltPrepX K K' ν β M H J Kg ω ϖ ((η : ℂ) * I) +
        ((((η : ℂ) * I + (a : ℂ))⁻¹ • (VG_raw - VG_fil)) + (((η : ℂ) * I + (ϖ : ℂ))⁻¹ • VG_fil)) := by
    funext η
    set z : ℂ := (η : ℂ) * I
    have hza : z + (a : ℂ) ≠ 0 := fun h0 => by
      have := congrArg Complex.re h0; simp [z] at this; linarith
    have hzϖ : z + (ϖ : ℂ) ≠ 0 := fun h0 => by
      have := congrArg Complex.re h0; simp [z] at this; linarith
    have hϖaC : (ϖ : ℂ) - (a : ℂ) ≠ 0 := by
      have : ((ϖ - a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hϖ_sub0.ne'
      simpa using this
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [MfiltPrepXArt, MfiltPrepX, WMXArt, WMX, Rart, kMArt, kM, pinMArt, pinM, UobsArt,
      ContinuousLinearMap.comp_apply, sub_apply, add_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply, hPi_sum, hPiY0,
      map_add, map_smul, smul_eq_mul, smul_smul, VG_raw, VG_fil,
      r_wa, Fin.sum_univ_two]
    exact central_filter_split_X2 hza hzϖ hϖaC (RQ K K' ν β z (embG K K' ν β H J Kg v))
      (Actual.Fa K K' ν β) (φX 0) (φX 1) (pinY0 K K' ν β M ω (Uobs K K' ν β M z (embG K K' ν β H J Kg v)))
      (cc 0) (cc 1) (ψ 0 (embG K K' ν β H J Kg v)) (ψ 1 (embG K K' ν β H J Kg v))
  have hWburnFull_eq_M : (fun η : ℝ => MfiltBurnXArt K K' ν β M ω ϖ ((η : ℂ) * I)) =
      fun η : ℝ => MfiltBurnX K K' ν β M ω ϖ ((η : ℂ) * I) +
        ((((η : ℂ) * I + (a : ℂ))⁻¹ • (VB_raw - VB_fil)) + (((η : ℂ) * I + (ϖ : ℂ))⁻¹ • VB_fil)) := by
    funext η
    set z : ℂ := (η : ℂ) * I
    have hza : z + (a : ℂ) ≠ 0 := fun h0 => by
      have := congrArg Complex.re h0; simp [z] at this; linarith
    have hzϖ : z + (ϖ : ℂ) ≠ 0 := fun h0 => by
      have := congrArg Complex.re h0; simp [z] at this; linarith
    have hϖaC : (ϖ : ℂ) - (a : ℂ) ≠ 0 := by
      have : ((ϖ - a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hϖ_sub0.ne'
      simpa using this
    refine ContinuousLinearMap.ext fun u => ?_
    simp only [MfiltBurnXArt, MfiltBurnX, WMXArt, WMX, Rart, kMArt, kM, pinMArt, pinM, UobsArt,
      ContinuousLinearMap.comp_apply, sub_apply, add_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply, hPi_sum, hPiY0,
      map_add, map_smul, smul_eq_mul, smul_smul, VB_raw, VB_fil,
      r_wa, Fin.sum_univ_two]
    exact central_filter_split_X2 hza hzϖ hϖaC (RQ K K' ν β z (burnOp K K' ν β u))
      (Actual.Fa K K' ν β) (φX 0) (φX 1) (pinY0 K K' ν β M ω (Uobs K K' ν β M z (burnOp K K' ν β u)))
      (cc 0) (cc 1) (ψ 0 (burnOp K K' ν β u)) (ψ 1 (burnOp K K' ν β u))
  have hUpFull_cand : IsInvFourierCont (fun η => MrawPrepArt K K' ν β H J Kg ((η : ℂ) * I))
      (fun t => Uprep K K' ν β H J Kg t + causalExpKernel a VG_raw t) := by
    rw [hUprepFull_eq_M]
    exact isInvFourierCont_add hUp_ifc (isInvFourierCont_causalExpKernel ha0 VG_raw)
  have hUpFull_eq : UprepFull K K' ν β H J Kg =
      fun t => Uprep K K' ν β H J Kg t + causalExpKernel a VG_raw t :=
    invFourierCont_eq_of_spec hUpFull_cand
  have hUpFull_ifc : IsInvFourierCont (fun η => MrawPrepArt K K' ν β H J Kg ((η : ℂ) * I))
      (UprepFull K K' ν β H J Kg) := by rw [hUpFull_eq]; exact hUpFull_cand
  have hUbFull_cand : IsInvFourierCont (fun η => MrawBurnArt K K' ν β ((η : ℂ) * I))
      (fun t => Uburn K K' ν β t + causalExpKernel a VB_raw t) := by
    rw [hUburnFull_eq_M]
    exact isInvFourierCont_add hUb_ifc (isInvFourierCont_causalExpKernel ha0 VB_raw)
  have hUbFull_eq : UburnFull K K' ν β =
      fun t => Uburn K K' ν β t + causalExpKernel a VB_raw t :=
    invFourierCont_eq_of_spec hUbFull_cand
  have hUbFull_ifc : IsInvFourierCont (fun η => MrawBurnArt K K' ν β ((η : ℂ) * I))
      (UburnFull K K' ν β) := by rw [hUbFull_eq]; exact hUbFull_cand
  have hWpFull_cand : IsInvFourierCont (fun η => MfiltPrepXArt K K' ν β M H J Kg ω ϖ ((η : ℂ) * I))
      (fun t => Wprep K K' ν β M H J Kg ω ϖ t +
        (causalExpKernel a (VG_raw - VG_fil) t + causalExpKernel ϖ VG_fil t)) := by
    rw [hWprepFull_eq_M]
    exact isInvFourierCont_add hWprep_ifc
      (isInvFourierCont_add (isInvFourierCont_causalExpKernel ha0 (VG_raw - VG_fil))
        (isInvFourierCont_causalExpKernel hϖ0 VG_fil))
  have hWpFull_eq : WprepFull K K' ν β M H J Kg ω ϖ =
      fun t => Wprep K K' ν β M H J Kg ω ϖ t +
        (causalExpKernel a (VG_raw - VG_fil) t + causalExpKernel ϖ VG_fil t) :=
    invFourierCont_eq_of_spec hWpFull_cand
  have hWpFull_ifc : IsInvFourierCont (fun η => MfiltPrepXArt K K' ν β M H J Kg ω ϖ ((η : ℂ) * I))
      (WprepFull K K' ν β M H J Kg ω ϖ) := by rw [hWpFull_eq]; exact hWpFull_cand
  have hWbFull_cand : IsInvFourierCont (fun η => MfiltBurnXArt K K' ν β M ω ϖ ((η : ℂ) * I))
      (fun t => Wburn K K' ν β M ω ϖ t +
        (causalExpKernel a (VB_raw - VB_fil) t + causalExpKernel ϖ VB_fil t)) := by
    rw [hWburnFull_eq_M]
    exact isInvFourierCont_add hWburn_ifc
      (isInvFourierCont_add (isInvFourierCont_causalExpKernel ha0 (VB_raw - VB_fil))
        (isInvFourierCont_causalExpKernel hϖ0 VB_fil))
  have hWbFull_eq : WburnFull K K' ν β M ω ϖ =
      fun t => Wburn K K' ν β M ω ϖ t +
        (causalExpKernel a (VB_raw - VB_fil) t + causalExpKernel ϖ VB_fil t) :=
    invFourierCont_eq_of_spec hWbFull_cand
  have hWbFull_ifc : IsInvFourierCont (fun η => MfiltBurnXArt K K' ν β M ω ϖ ((η : ℂ) * I))
      (WburnFull K K' ν β M ω ϖ) := by rw [hWbFull_eq]; exact hWbFull_cand
  -- Norm bounds on `VG_raw, VB_raw, VG_fil, VB_fil`
  have hrwa_norm : ‖r_wa‖ ≤ 2 := by
    have h1 : ‖r_wa‖ = ϖ / (ϖ - a) := by
      unfold r_wa
      rw [show (ϖ : ℂ) - (a : ℂ) = ((ϖ - a : ℝ) : ℂ) by push_cast; rfl, norm_div,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hϖ0.le, Real.norm_of_nonneg hϖ_sub0.le]
    rw [h1]; exact hϖ_over
  have hVG_raw_norm : ‖VG_raw‖ ≤ 2 * N0 ^ 2 / √P := by
    refine (norm_sum_le _ _).trans ?_
    rw [Fin.sum_univ_two]
    have hbi : ∀ i : Fin 2, ‖((ψ i).comp (embG K K' ν β H J Kg)).smulRight (φX i)‖ ≤ N0 ^ 2 / √P := fun i => by
      refine (opNorm_smulRight_le _ _).trans ?_
      have h1 : ‖(ψ i).comp (embG K K' ν β H J Kg)‖ ≤ N0 / √P := by
        have := (hψ_emb H J Kg i).trans (mul_le_mul_of_nonneg_right hNc_le (by positivity))
        rwa [hP_sqrt_inv, mul_one_div] at this
      calc ‖(ψ i).comp (embG K K' ν β H J Kg)‖ * ‖φX i‖
          ≤ (N0 / √P) * N0 := mul_le_mul h1 ((hφX_bd i).trans hNc_le) (norm_nonneg _) (by positivity)
        _ = N0 ^ 2 / √P := by ring
    exact (add_le_add (hbi 0) (hbi 1)).trans_eq (by ring)
  have hVB_raw_norm : ‖VB_raw‖ ≤ 2 * N0 ^ 2 / P := by
    refine (norm_sum_le _ _).trans ?_
    rw [Fin.sum_univ_two]
    have hbi : ∀ i : Fin 2, ‖((ψ i).comp (burnOp K K' ν β)).smulRight (φX i)‖ ≤ N0 ^ 2 / P := fun i => by
      refine (opNorm_smulRight_le _ _).trans ?_
      have h1 : ‖(ψ i).comp (burnOp K K' ν β)‖ ≤ N0 / P :=
        (hψ_burn i).trans (div_le_div_of_nonneg_right hNc_le hP0.le)
      calc ‖(ψ i).comp (burnOp K K' ν β)‖ * ‖φX i‖
          ≤ (N0 / P) * N0 := mul_le_mul h1 ((hφX_bd i).trans hNc_le) (norm_nonneg _) (by positivity)
        _ = N0 ^ 2 / P := by ring
    exact (add_le_add (hbi 0) (hbi 1)).trans_eq (by ring)
  have hVG_fil_norm : ‖VG_fil‖ ≤ 4 * N0 ^ 3 / √P := by
    refine (norm_sum_le _ _).trans ?_
    rw [Fin.sum_univ_two]
    have hbi : ∀ i : Fin 2, ‖(r_wa * cc i) • ((ψ i).comp (embG K K' ν β H J Kg)).smulRight (Actual.Fa K K' ν β)‖ ≤
        2 * N0 ^ 3 / √P := fun i => by
      rw [norm_smul, norm_mul]
      have h1 : ‖(ψ i).comp (embG K K' ν β H J Kg)‖ ≤ N0 / √P := by
        have := (hψ_emb H J Kg i).trans (mul_le_mul_of_nonneg_right hNc_le (by positivity))
        rwa [hP_sqrt_inv, mul_one_div] at this
      have hsr : ‖((ψ i).comp (embG K K' ν β H J Kg)).smulRight (Actual.Fa K K' ν β)‖ ≤ N0 ^ 2 * P / √P :=
        (opNorm_smulRight_le _ _).trans
          ((mul_le_mul h1 hFaX0 (norm_nonneg _) (by positivity)).trans_eq (by ring))
      have hci : ‖cc i‖ ≤ N0 / P := (hpin_split i (hφ_dom i)).1.trans (div_le_div_of_nonneg_right hNc_le hP0.le)
      calc ‖r_wa‖ * ‖cc i‖ * ‖((ψ i).comp (embG K K' ν β H J Kg)).smulRight (Actual.Fa K K' ν β)‖
          ≤ (2 * (N0 / P)) * (N0 ^ 2 * P / √P) :=
            mul_le_mul (mul_le_mul hrwa_norm hci (norm_nonneg _) (by norm_num)) hsr (norm_nonneg _) (by positivity)
        _ = 2 * N0 ^ 3 / √P := by field_simp [hP0_let.ne', (Real.sqrt_pos.mpr hP0_let).ne']
    exact (add_le_add (hbi 0) (hbi 1)).trans_eq (by ring)
  have hVB_fil_norm : ‖VB_fil‖ ≤ 4 * N0 ^ 3 / P := by
    refine (norm_sum_le _ _).trans ?_
    rw [Fin.sum_univ_two]
    have hbi : ∀ i : Fin 2, ‖(r_wa * cc i) • ((ψ i).comp (burnOp K K' ν β)).smulRight (Actual.Fa K K' ν β)‖ ≤
        2 * N0 ^ 3 / P := fun i => by
      rw [norm_smul, norm_mul]
      have h1 : ‖(ψ i).comp (burnOp K K' ν β)‖ ≤ N0 / P :=
        (hψ_burn i).trans (div_le_div_of_nonneg_right hNc_le hP0.le)
      have hsr : ‖((ψ i).comp (burnOp K K' ν β)).smulRight (Actual.Fa K K' ν β)‖ ≤ N0 ^ 2 :=
        (opNorm_smulRight_le _ _).trans
          ((mul_le_mul h1 hFaX0 (norm_nonneg _) (by positivity)).trans_eq (by field_simp [hP0_let.ne']))
      have hci : ‖cc i‖ ≤ N0 / P := (hpin_split i (hφ_dom i)).1.trans (div_le_div_of_nonneg_right hNc_le hP0.le)
      calc ‖r_wa‖ * ‖cc i‖ * ‖((ψ i).comp (burnOp K K' ν β)).smulRight (Actual.Fa K K' ν β)‖
          ≤ (2 * (N0 / P)) * N0 ^ 2 :=
            mul_le_mul (mul_le_mul hrwa_norm hci (norm_nonneg _) (by norm_num)) hsr (norm_nonneg _) (by positivity)
        _ = 2 * N0 ^ 3 / P := by ring
    exact (add_le_add (hbi 0) (hbi 1)).trans_eq (by ring)
  -- 7. Assemble all 10 `IsInvFourierCont`, subtraction identities, and all 4 moment bounds
  refine ⟨hUp_ifc, hUpFull_ifc, hUb_ifc, hUbFull_ifc, hkPrep_ifc, hkBurn_ifc,
    hWprep_ifc, hWpFull_ifc, hWburn_ifc, hWbFull_ifc,
    fun t => ⟨congrFun hWprep_eq t, congrFun hWburn_eq t⟩, fun q => ?_⟩
  -- Scalar filter moments (`kPrepRate` and `kBurnRate`)
  have h1_le_bfk : (1 : ℝ) ≤ (b_fk - c_fk)⁻¹ := by
    have hlt : b_fk - c_fk ≤ 1 := by linarith
    exact one_le_inv₀ hbc_fk |>.mpr hlt
  have h2ϖ_le : (2 / ϖ) ^ q ≤ 1 / a ^ q := by
    have h1 : 2 / ϖ ≤ 1 / a := by
      rw [div_le_div_iff₀ hϖ0 ha0]; linarith
    calc (2 / ϖ) ^ q ≤ (1 / a) ^ q := pow_le_pow_left₀ (by positivity) h1 q
      _ = 1 / a ^ q := by rw [one_div, inv_pow, one_div]
  have hconv_P := Wave2.causal_exp_conv_moments (a := a) (c := c_fk) (q := q)
    (M₀ := N0 / P) (Mq := N0 * (q.factorial : ℝ) / (b_fk - c_fk) ^ q / (P * a ^ q))
    hϖ0 hca0 hca_ϖ hkPrepP_ifc.1.aestronglyMeasurable
    (by simpa using (hkPrepP_mom 0).1) (hkPrepP_mom q).1
    (by simpa using (hkPrepP_mom 0).2) (hkPrepP_mom q).2
  have hconv_B := Wave2.causal_exp_conv_moments (a := a) (c := c_fk) (q := q)
    (M₀ := N0 / P) (Mq := N0 * (q.factorial : ℝ) / (b_fk - c_fk) ^ q / (P * a ^ q))
    hϖ0 hca0 hca_ϖ hKpin_ifc.1.aestronglyMeasurable
    (by simpa using (hKpin_mom' 0).1) (hKpin_mom' q).1
    (by simpa using (hKpin_mom' 0).2) (hKpin_mom' q).2
  have hconv_bd : (2 : ℝ) ^ (q + 1) * (N0 * (q.factorial : ℝ) / (b_fk - c_fk) ^ q / (P * a ^ q) +
      (2 / ϖ) ^ q * (q.factorial : ℝ) * (N0 / P)) ≤
      (2 : ℝ) ^ (q + 2) * (q.factorial : ℝ) / (b_fk - c_fk) ^ q * N0 / (P * a ^ q) := by
    have hterm2 : (2 / ϖ) ^ q * (q.factorial : ℝ) * (N0 / P) ≤
        N0 * (q.factorial : ℝ) / (b_fk - c_fk) ^ q / (P * a ^ q) := by
      have h1 : (1 : ℝ) ≤ 1 / (b_fk - c_fk) ^ q := by
        rw [one_div, ← inv_pow]; exact one_le_pow₀ h1_le_bfk
      calc (2 / ϖ) ^ q * (q.factorial : ℝ) * (N0 / P)
          ≤ (1 / a ^ q) * (q.factorial : ℝ) * (N0 / P) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2ϖ_le (Nat.cast_nonneg _)) (by positivity)
        _ = (N0 * (q.factorial : ℝ) / (P * a ^ q)) * 1 := by ring
        _ ≤ (N0 * (q.factorial : ℝ) / (P * a ^ q)) * (1 / (b_fk - c_fk) ^ q) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = N0 * (q.factorial : ℝ) / (b_fk - c_fk) ^ q / (P * a ^ q) := by ring
    calc (2 : ℝ) ^ (q + 1) * (N0 * (q.factorial : ℝ) / (b_fk - c_fk) ^ q / (P * a ^ q) +
            (2 / ϖ) ^ q * (q.factorial : ℝ) * (N0 / P))
        ≤ (2 : ℝ) ^ (q + 1) * (2 * (N0 * (q.factorial : ℝ) / (b_fk - c_fk) ^ q / (P * a ^ q))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (2 : ℝ) ^ (q + 2) * (q.factorial : ℝ) / (b_fk - c_fk) ^ q * N0 / (P * a ^ q) := by
          rw [pow_succ]; ring
  have hkBurn_m : Integrable (fun t => |t| ^ q * Real.exp (c_fk * a * |t|) * ‖kBurnRate K K' ν β M ω ϖ t‖) volume ∧
      ∫ t, |t| ^ q * Real.exp (c_fk * a * |t|) * ‖kBurnRate K K' ν β M ω ϖ t‖ ≤
        (2 : ℝ) ^ (q + 2) * (q.factorial : ℝ) / (b_fk - c_fk) ^ q * N0 / (P * a ^ q) := by
    have hae : (fun t : ℝ => |t| ^ q * Real.exp (c_fk * a * |t|) * ‖kBurnRate K K' ν β M ω ϖ t‖) =ᵐ[volume]
        fun t : ℝ => |t| ^ q * Real.exp (c_fk * a * |t|) * ‖Wave2.causalExpConv ϖ (Kpin K K' ν β M ω) t‖ := by
      have hne : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [hne] with t ht
      rw [hkBurn_eq]; simp [kBurn_cand, ht]
    refine ⟨hconv_B.2.1.congr hae.symm, ?_⟩
    rw [integral_congr_ae hae]
    exact hconv_B.2.2.trans hconv_bd
  have hkPrep_m : Integrable (fun t => |t| ^ q * Real.exp (c_fk * a * |t|) * ‖kPrepRate K K' ν β M H J Kg ω ϖ t‖) volume ∧
      ∫ t, |t| ^ q * Real.exp (c_fk * a * |t|) * ‖kPrepRate K K' ν β M H J Kg ω ϖ t‖ ≤
        (1 + 2 * c₂) * (2 : ℝ) ^ (q + 2) * (q.factorial : ℝ) / (b_fk - c_fk) ^ q * N0 / (P * a ^ q) := by
    have hϖP_le : ϖ / P ≤ c₂ := (div_le_iff₀ hP0).mpr hϖ2
    have h1ϖP_le : |1 - ϖ / P| ≤ 1 + c₂ := by
      have h0 : 0 ≤ ϖ / P := by positivity
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hae_conv : (fun t : ℝ => |t| ^ q * Real.exp (c_fk * a * |t|) *
        ‖if t = 0 then (0 : GSpace a P H J Kg →L[ℂ] ℂ) else Wave2.causalExpConv ϖ kPrepP t‖) =ᵐ[volume]
        fun t : ℝ => |t| ^ q * Real.exp (c_fk * a * |t|) * ‖Wave2.causalExpConv ϖ kPrepP t‖ := by
      have hne : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [hne] with t ht; simp [ht]
    have hconv_P0 : Integrable (fun t => |t| ^ q * Real.exp (c_fk * a * |t|) *
        ‖if t = 0 then (0 : GSpace a P H J Kg →L[ℂ] ℂ) else Wave2.causalExpConv ϖ kPrepP t‖) volume ∧
        ∫ t, |t| ^ q * Real.exp (c_fk * a * |t|) *
          ‖if t = 0 then (0 : GSpace a P H J Kg →L[ℂ] ℂ) else Wave2.causalExpConv ϖ kPrepP t‖ ≤
          (2 : ℝ) ^ (q + 2) * (q.factorial : ℝ) / (b_fk - c_fk) ^ q * N0 / (P * a ^ q) := by
      refine ⟨hconv_P.2.1.congr hae_conv.symm, ?_⟩
      rw [integral_congr_ae hae_conv]; exact hconv_P.2.2.trans hconv_bd
    have hsm1 := moment_comp_clm_le (((ϖ / P : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (GSpace a P H J Kg →L[ℂ] ℂ))
      (B_L := c₂)
      (by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (by positivity)).trans (by linarith))
      (hkPrepP_mom q).1 (hkPrepP_mom q).2 hkPrepP_ifc.1.aestronglyMeasurable
    have hsm2 := moment_comp_clm_le (((1 - ϖ / P : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (GSpace a P H J Kg →L[ℂ] ℂ))
      (B_L := 1 + c₂)
      (by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
          exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (abs_nonneg _)).trans (by linarith))
      hconv_P0.1 hconv_P0.2 (isInvFourierCont_causalExpConv hϖ0 hkPrepP_ifc).1.aestronglyMeasurable
    have hsum := moment_add_le hsm1.1 hsm2.1 hsm1.2 hsm2.2 (by
      have hmeas_eq : (fun t => (((ϖ / P : ℝ) : ℂ) • ContinuousLinearMap.id ℂ _ ) (kPrepP t) +
          (((1 - ϖ / P : ℝ) : ℂ) • ContinuousLinearMap.id ℂ _)
            (if t = 0 then 0 else Wave2.causalExpConv ϖ kPrepP t)) = kPrep_cand := by
        funext t; simp [kPrep_cand]
      rw [hmeas_eq]; exact hkPrep_cand_ifc.1.aestronglyMeasurable)
    have heq_f : ∀ t, (((ϖ / P : ℝ) : ℂ) • ContinuousLinearMap.id ℂ _) (kPrepP t) +
        (((1 - ϖ / P : ℝ) : ℂ) • ContinuousLinearMap.id ℂ _)
          (if t = 0 then 0 else Wave2.causalExpConv ϖ kPrepP t) = kPrepRate K K' ν β M H J Kg ω ϖ t := fun t => by
      rw [hkPrep_eq]; simp [kPrep_cand]
    simp_rw [heq_f] at hsum
    refine ⟨hsum.1, hsum.2.trans ?_⟩
    have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (q + 2) := one_le_pow₀ (by norm_num)
    have h1 : c₂ * (N0 * (q.factorial : ℝ) / (b_fk - c_fk) ^ q / (P * a ^ q)) ≤
        c₂ * ((2 : ℝ) ^ (q + 2) * (q.factorial : ℝ) / (b_fk - c_fk) ^ q * N0 / (P * a ^ q)) := by
      have hpos : 0 ≤ N0 * (q.factorial : ℝ) / (b_fk - c_fk) ^ q / (P * a ^ q) := by positivity
      calc c₂ * (N0 * (q.factorial : ℝ) / (b_fk - c_fk) ^ q / (P * a ^ q))
          ≤ c₂ * ((2 : ℝ) ^ (q + 2) * (N0 * (q.factorial : ℝ) / (b_fk - c_fk) ^ q / (P * a ^ q))) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hpos h2ge1) hc₂.le
        _ = c₂ * ((2 : ℝ) ^ (q + 2) * (q.factorial : ℝ) / (b_fk - c_fk) ^ q * N0 / (P * a ^ q)) := by ring
    exact (add_le_add h1 le_rfl).trans_eq (by ring)
  -- Reduced `Wprep` and `Wburn` moments
  have hL_FaG : ‖(ContinuousLinearMap.smulRightL ℂ (GSpace a P H J Kg) (X2Space a)).flip (Actual.Fa K K' ν β)‖ ≤
      N0 * P := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun T => ?_
    exact (opNorm_smulRight_le T (Actual.Fa K K' ν β)).trans
      ((mul_le_mul_of_nonneg_left hFaX0 (norm_nonneg T)).trans_eq (by ring))
  have hL_FaB : ‖(ContinuousLinearMap.smulRightL ℂ (XSpace a) (X2Space a)).flip (Actual.Fa K K' ν β)‖ ≤
      N0 * P := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun T => ?_
    exact (opNorm_smulRight_le T (Actual.Fa K K' ν β)).trans
      ((mul_le_mul_of_nonneg_left hFaX0 (norm_nonneg T)).trans_eq (by ring))
  have hkPFa := moment_comp_clm_le
    ((ContinuousLinearMap.smulRightL ℂ (GSpace a P H J Kg) (X2Space a)).flip (Actual.Fa K K' ν β))
    hL_FaG hkPrep_m.1 hkPrep_m.2 hkPrep_ifc.1.aestronglyMeasurable
  have hkBFa := moment_comp_clm_le
    ((ContinuousLinearMap.smulRightL ℂ (XSpace a) (X2Space a)).flip (Actual.Fa K K' ν β))
    hL_FaB hkBurn_m.1 hkBurn_m.2 hkBurn_ifc.1.aestronglyMeasurable
  have hWprep_m := moment_sub_le (hUp_mom q).1 hkPFa.1 (hUp_mom q).2 hkPFa.2
    (by have h1 : (fun t => Uprep K K' ν β H J Kg t -
          ((ContinuousLinearMap.smulRightL ℂ (GSpace a P H J Kg) (X2Space a)).flip (Actual.Fa K K' ν β))
            (kPrepRate K K' ν β M H J Kg ω ϖ t)) = Wprep K K' ν β M H J Kg ω ϖ := by
          rw [hWprep_eq]; rfl
        exact h1 ▸ hWprep_ifc.1.aestronglyMeasurable)
  have hWburn_m := moment_sub_le (hUb_mom q).1 hkBFa.1 (hUb_mom q).2 hkBFa.2
    (by have h1 : (fun t => Uburn K K' ν β t -
          ((ContinuousLinearMap.smulRightL ℂ (XSpace a) (X2Space a)).flip (Actual.Fa K K' ν β))
            (kBurnRate K K' ν β M ω ϖ t)) = Wburn K K' ν β M ω ϖ := by
          rw [hWburn_eq]; rfl
        exact h1 ▸ hWburn_ifc.1.aestronglyMeasurable)
  -- Central exponential moments for `UprepFull, UburnFull, WprepFull, WburnFull`
  have ha_le_ϖ : a ≤ ϖ := by linarith only [hϖa, ha0]
  have hc_Upg := causalExpKernel_moment_le ha1 hcfk0.le (by linarith) le_rfl VG_raw q
  have hc_Ubg := causalExpKernel_moment_le ha1 hcfk0.le (by linarith) le_rfl VB_raw q
  have hc_Wpa := causalExpKernel_moment_le ha1 hcfk0.le (by linarith) le_rfl (VG_raw - VG_fil) q
  have hc_Wpϖ := causalExpKernel_moment_le ha1 hcfk0.le (by linarith) ha_le_ϖ VG_fil q
  have hc_Wba := causalExpKernel_moment_le ha1 hcfk0.le (by linarith) le_rfl (VB_raw - VB_fil) q
  have hc_Wbϖ := causalExpKernel_moment_le ha1 hcfk0.le (by linarith) ha_le_ϖ VB_fil q
  have hUpFull_m := moment_add_le (hUp_mom q).1 hc_Upg.1 (hUp_mom q).2 hc_Upg.2
    (hUp_ifc.1.aestronglyMeasurable.add (isInvFourierCont_causalExpKernel ha0 VG_raw).1.aestronglyMeasurable)
  have hUbFull_m := moment_add_le (hUb_mom q).1 hc_Ubg.1 (hUb_mom q).2 hc_Ubg.2
    (hUb_ifc.1.aestronglyMeasurable.add (isInvFourierCont_causalExpKernel ha0 VB_raw).1.aestronglyMeasurable)
  have hWp_cen := moment_add_le hc_Wpa.1 hc_Wpϖ.1 hc_Wpa.2 hc_Wpϖ.2
    ((isInvFourierCont_causalExpKernel ha0 (VG_raw - VG_fil)).1.aestronglyMeasurable.add
      (isInvFourierCont_causalExpKernel hϖ0 VG_fil).1.aestronglyMeasurable)
  have hWb_cen := moment_add_le hc_Wba.1 hc_Wbϖ.1 hc_Wba.2 hc_Wbϖ.2
    ((isInvFourierCont_causalExpKernel ha0 (VB_raw - VB_fil)).1.aestronglyMeasurable.add
      (isInvFourierCont_causalExpKernel hϖ0 VB_fil).1.aestronglyMeasurable)
  have hWpFull_m := moment_add_le hWprep_m.1 hWp_cen.1 hWprep_m.2 hWp_cen.2
    ((hUp_ifc.1.aestronglyMeasurable.sub
        (((ContinuousLinearMap.smulRightL ℂ (GSpace a P H J Kg) (X2Space a)).flip (Actual.Fa K K' ν β)).continuous.comp_aestronglyMeasurable
          hkPrep_ifc.1.aestronglyMeasurable)).add
      ((isInvFourierCont_causalExpKernel ha0 (VG_raw - VG_fil)).1.aestronglyMeasurable.add
        (isInvFourierCont_causalExpKernel hϖ0 VG_fil).1.aestronglyMeasurable))
  have hWbFull_m := moment_add_le hWburn_m.1 hWb_cen.1 hWburn_m.2 hWb_cen.2
    ((hUb_ifc.1.aestronglyMeasurable.sub
        (((ContinuousLinearMap.smulRightL ℂ (XSpace a) (X2Space a)).flip (Actual.Fa K K' ν β)).continuous.comp_aestronglyMeasurable
          hkBurn_ifc.1.aestronglyMeasurable)).add
      ((isInvFourierCont_causalExpKernel ha0 (VB_raw - VB_fil)).1.aestronglyMeasurable.add
        (isInvFourierCont_causalExpKernel hϖ0 VB_fil).1.aestronglyMeasurable))
  -- Helper clean numerical bounds
  have hUp_red_bd : C34 * (q.factorial : ℝ) / (((1 / 1024 : ℝ) - c_fk) * a) ^ q * (2 * N0 ^ 3 / √P) =
      (2 * C34 / ((1 / 1024 : ℝ) - c_fk) ^ q) * (q.factorial : ℝ) * N / (√P * a ^ q) := by
    rw [mul_pow, hN03_eq]; field_simp [hbc1024.ne', ha0.ne', (Real.sqrt_pos.mpr hP0).ne']
  have hUb_red_bd : C12 * (q.factorial : ℝ) / (((1 / 1024 : ℝ) - c_fk) * a) ^ q * (2 * N0 ^ 3) =
      (2 * C12 / ((1 / 1024 : ℝ) - c_fk) ^ q) * (q.factorial : ℝ) * N / a ^ q := by
    rw [mul_pow, hN03_eq]; field_simp [hbc1024.ne', ha0.ne']
  have hsqrtP_ge1 : 1 ≤ √P := Real.one_le_sqrt.mpr hP1
  have hVG_c_bd : (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) / (a * a ^ q) * ‖VG_raw‖ ≤
      2 * (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) * N / (√P * a ^ q) := by
    calc (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) / (a * a ^ q) * ‖VG_raw‖
        ≤ (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) / (1 * a ^ q) * (2 * N0 ^ 2 / √P) :=
          mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_right ha1 (by positivity))) hVG_raw_norm (norm_nonneg _) (by positivity)
      _ = 2 * (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) * N0 ^ 2 / (√P * a ^ q) := by rw [one_mul]; ring
      _ ≤ 2 * (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) * N / (√P * a ^ q) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN02_le (by positivity)) (by positivity)
  have hVB_c_bd : (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) / (a * a ^ q) * ‖VB_raw‖ ≤
      2 * (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) * N / a ^ q := by
    calc (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) / (a * a ^ q) * ‖VB_raw‖
        ≤ (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) / (1 * a ^ q) * (2 * N0 ^ 2 / P) :=
          mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_right ha1 (by positivity))) hVB_raw_norm (norm_nonneg _) (by positivity)
      _ = 2 * (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) * (N0 ^ 2 / P) / a ^ q := by rw [one_mul]; ring
      _ ≤ 2 * (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) * N / a ^ q :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            ((div_le_self (by positivity) hP1).trans hN02_le) (by positivity)) (by positivity)
  have hWp_cen_bd : (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) / (a * a ^ q) * ‖VG_raw - VG_fil‖ +
      (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) / (ϖ * a ^ q) * ‖VG_fil‖ ≤
      10 * (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) * N / a ^ q := by
    have hdiff : ‖VG_raw - VG_fil‖ ≤ 6 * N := by
      have h1 := norm_sub_le VG_raw VG_fil
      have h2 : 2 * N0 ^ 2 / √P ≤ 2 * N :=
        (div_le_self (by positivity) hsqrtP_ge1).trans (mul_le_mul_of_nonneg_left hN02_le (by norm_num))
      have h3 : 4 * N0 ^ 3 / √P ≤ 4 * N :=
        (div_le_self (by positivity) hsqrtP_ge1).trans (by rw [hN03_eq])
      linarith only [h1, hVG_raw_norm, hVG_fil_norm, h2, h3]
    have hfil : ‖VG_fil‖ ≤ 4 * N :=
      hVG_fil_norm.trans ((div_le_self (by positivity) hsqrtP_ge1).trans (by rw [hN03_eq]))
    have ht1 : (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) / (a * a ^ q) * ‖VG_raw - VG_fil‖ ≤
        6 * (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) * N / a ^ q :=
      (mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_right ha1 (by positivity))) hdiff (norm_nonneg _) (by positivity)).trans_eq
          (by rw [one_mul]; ring)
    have ht2 : (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) / (ϖ * a ^ q) * ‖VG_fil‖ ≤
        4 * (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) * N / a ^ q :=
      (mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_right (ha1.trans ha_le_ϖ) (by positivity))) hfil (norm_nonneg _) (by positivity)).trans_eq
          (by rw [one_mul]; ring)
    exact (add_le_add ht1 ht2).trans_eq (by ring)
  have hWb_cen_bd : (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) / (a * a ^ q) * ‖VB_raw - VB_fil‖ +
      (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) / (ϖ * a ^ q) * ‖VB_fil‖ ≤
      10 * (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) * N / a ^ q := by
    have hdiff : ‖VB_raw - VB_fil‖ ≤ 6 * N := by
      have h1 := norm_sub_le VB_raw VB_fil
      have h2 : 2 * N0 ^ 2 / P ≤ 2 * N :=
        (div_le_self (by positivity) hP1).trans (mul_le_mul_of_nonneg_left hN02_le (by norm_num))
      have h3 : 4 * N0 ^ 3 / P ≤ 4 * N := (div_le_self (by positivity) hP1).trans (by rw [hN03_eq])
      linarith only [h1, hVB_raw_norm, hVB_fil_norm, h2, h3]
    have hfil : ‖VB_fil‖ ≤ 4 * N :=
      hVB_fil_norm.trans ((div_le_self (by positivity) hP1).trans (by rw [hN03_eq]))
    have ht1 : (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) / (a * a ^ q) * ‖VB_raw - VB_fil‖ ≤
        6 * (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) * N / a ^ q :=
      (mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_right ha1 (by positivity))) hdiff (norm_nonneg _) (by positivity)).trans_eq
          (by rw [one_mul]; ring)
    have ht2 : (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) / (ϖ * a ^ q) * ‖VB_fil‖ ≤
        4 * (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) * N / a ^ q :=
      (mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_right (ha1.trans ha_le_ϖ) (by positivity))) hfil (norm_nonneg _) (by positivity)).trans_eq
          (by rw [one_mul]; ring)
    exact (add_le_add ht1 ht2).trans_eq (by ring)
  have hWprep_int : Integrable (fun t => |t| ^ q * Real.exp (c_fk * a * |t|) *
      ‖Wprep K K' ν β M H J Kg ω ϖ t‖) volume := by rw [hWprep_eq]; exact hWprep_m.1
  have hWburn_int : Integrable (fun t => |t| ^ q * Real.exp (c_fk * a * |t|) *
      ‖Wburn K K' ν β M ω ϖ t‖) volume := by rw [hWburn_eq]; exact hWburn_m.1
  have hWpFull_fun_eq : (fun t => (invFourierCont (fun η => MrawPrep K K' ν β H J Kg ((η : ℂ) * I)) t -
        ((ContinuousLinearMap.smulRightL ℂ (GSpace a P H J Kg) (X2Space a)).flip (Actual.Fa K K' ν β))
          (kPrepRate K K' ν β M H J Kg ω ϖ t)) +
        (causalExpKernel a (VG_raw - VG_fil) t + causalExpKernel ϖ VG_fil t)) =
        WprepFull K K' ν β M H J Kg ω ϖ := by rw [hWpFull_eq, hWprep_eq]; rfl
  have hWbFull_fun_eq : (fun t => (invFourierCont (fun η => MrawBurn K K' ν β ((η : ℂ) * I)) t -
        ((ContinuousLinearMap.smulRightL ℂ (XSpace a) (X2Space a)).flip (Actual.Fa K K' ν β))
          (kBurnRate K K' ν β M ω ϖ t)) +
        (causalExpKernel a (VB_raw - VB_fil) t + causalExpKernel ϖ VB_fil t)) =
        WburnFull K K' ν β M ω ϖ := by rw [hWbFull_eq, hWburn_eq]; rfl
  have hWpFull_int : Integrable (fun t => |t| ^ q * Real.exp (c_fk * a * |t|) *
      ‖WprepFull K K' ν β M H J Kg ω ϖ t‖) volume := by
    rw [← hWpFull_fun_eq]; exact hWpFull_m.1
  have hWbFull_int : Integrable (fun t => |t| ^ q * Real.exp (c_fk * a * |t|) *
      ‖WburnFull K K' ν β M ω ϖ t‖) volume := by
    rw [← hWbFull_fun_eq]; exact hWbFull_m.1
  refine ⟨(hUp_mom q).1, by rw [hUpFull_eq]; exact hUpFull_m.1,
    (hUb_mom q).1, by rw [hUbFull_eq]; exact hUbFull_m.1,
    hkPrep_m.1, hkBurn_m.1, hWprep_int, hWburn_int, hWpFull_int, hWbFull_int,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (`ambientkernelv4:rawprep`) reduced
    refine (hUp_mom q).2.trans ?_
    rw [hUp_red_bd]; unfold ambMomConst
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hnn : 0 ≤ ((2 * C34 + 4 * C12) / ((1 / 1024 : ℝ) - c_fk) ^ q +
        16 * (1 + c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q +
        32 * (2 : ℝ) ^ (q + 1)) * (q.factorial : ℝ) * N := by positivity
    have heq : (4 * (C34 + C12) / ((1 / 1024 : ℝ) - c_fk) ^ q +
          16 * (1 + c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q + 32 * (2 : ℝ) ^ (q + 1)) *
          (q.factorial : ℝ) * N =
        (2 * C34 / ((1 / 1024 : ℝ) - c_fk) ^ q) * (q.factorial : ℝ) * N +
        ((2 * C34 + 4 * C12) / ((1 / 1024 : ℝ) - c_fk) ^ q +
          16 * (1 + c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q +
          32 * (2 : ℝ) ^ (q + 1)) * (q.factorial : ℝ) * N := by ring
    linarith only [hnn, heq]
  · -- (`ambientkernelv4:rawprep`) full
    rw [hUpFull_eq]
    refine hUpFull_m.2.trans ?_
    rw [hUp_red_bd]; unfold ambMomConst
    refine (add_le_add le_rfl hVG_c_bd).trans ?_
    have hsum_div : (2 * C34 / ((1 / 1024 : ℝ) - c_fk) ^ q) * (q.factorial : ℝ) * N / (√P * a ^ q) +
        2 * (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) * N / (√P * a ^ q) =
        ((2 * C34 / ((1 / 1024 : ℝ) - c_fk) ^ q + 2 * (2 : ℝ) ^ (q + 1)) * (q.factorial : ℝ) * N) /
          (√P * a ^ q) := by ring
    rw [hsum_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hnn : 0 ≤ ((2 * C34 + 4 * C12) / ((1 / 1024 : ℝ) - c_fk) ^ q +
        16 * (1 + c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q +
        30 * (2 : ℝ) ^ (q + 1)) * (q.factorial : ℝ) * N := by positivity
    have heq : (4 * (C34 + C12) / ((1 / 1024 : ℝ) - c_fk) ^ q +
          16 * (1 + c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q + 32 * (2 : ℝ) ^ (q + 1)) *
          (q.factorial : ℝ) * N =
        (2 * C34 / ((1 / 1024 : ℝ) - c_fk) ^ q + 2 * (2 : ℝ) ^ (q + 1)) * (q.factorial : ℝ) * N +
        ((2 * C34 + 4 * C12) / ((1 / 1024 : ℝ) - c_fk) ^ q +
          16 * (1 + c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q +
          30 * (2 : ℝ) ^ (q + 1)) * (q.factorial : ℝ) * N := by ring
    linarith only [hnn, heq]
  · -- (`ambientkernelv4:rawburn`) reduced
    refine (hUb_mom q).2.trans ?_
    rw [hUb_red_bd]; unfold ambMomConst
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hnn : 0 ≤ ((4 * C34 + 2 * C12) / ((1 / 1024 : ℝ) - c_fk) ^ q +
        16 * (1 + c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q +
        32 * (2 : ℝ) ^ (q + 1)) * (q.factorial : ℝ) * N := by positivity
    have heq : (4 * (C34 + C12) / ((1 / 1024 : ℝ) - c_fk) ^ q +
          16 * (1 + c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q + 32 * (2 : ℝ) ^ (q + 1)) *
          (q.factorial : ℝ) * N =
        (2 * C12 / ((1 / 1024 : ℝ) - c_fk) ^ q) * (q.factorial : ℝ) * N +
        ((4 * C34 + 2 * C12) / ((1 / 1024 : ℝ) - c_fk) ^ q +
          16 * (1 + c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q +
          32 * (2 : ℝ) ^ (q + 1)) * (q.factorial : ℝ) * N := by ring
    linarith only [hnn, heq]
  · -- (`ambientkernelv4:rawburn`) full
    rw [hUbFull_eq]
    refine hUbFull_m.2.trans ?_
    rw [hUb_red_bd]; unfold ambMomConst
    refine (add_le_add le_rfl hVB_c_bd).trans ?_
    have hsum_div : (2 * C12 / ((1 / 1024 : ℝ) - c_fk) ^ q) * (q.factorial : ℝ) * N / a ^ q +
        2 * (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) * N / a ^ q =
        ((2 * C12 / ((1 / 1024 : ℝ) - c_fk) ^ q + 2 * (2 : ℝ) ^ (q + 1)) * (q.factorial : ℝ) * N) /
          a ^ q := by ring
    rw [hsum_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hnn : 0 ≤ ((4 * C34 + 2 * C12) / ((1 / 1024 : ℝ) - c_fk) ^ q +
        16 * (1 + c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q +
        30 * (2 : ℝ) ^ (q + 1)) * (q.factorial : ℝ) * N := by positivity
    have heq : (4 * (C34 + C12) / ((1 / 1024 : ℝ) - c_fk) ^ q +
          16 * (1 + c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q + 32 * (2 : ℝ) ^ (q + 1)) *
          (q.factorial : ℝ) * N =
        (2 * C12 / ((1 / 1024 : ℝ) - c_fk) ^ q + 2 * (2 : ℝ) ^ (q + 1)) * (q.factorial : ℝ) * N +
        ((4 * C34 + 2 * C12) / ((1 / 1024 : ℝ) - c_fk) ^ q +
          16 * (1 + c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q +
          30 * (2 : ℝ) ^ (q + 1)) * (q.factorial : ℝ) * N := by ring
    linarith only [hnn, heq]
  · -- (`ambientkernelv4:k`)
    have hsplit : (fun t : ℝ => |t| ^ q * Real.exp (c_fk * a * |t|) *
        (‖kPrepRate K K' ν β M H J Kg ω ϖ t‖ + ‖kBurnRate K K' ν β M ω ϖ t‖)) =
        fun t : ℝ => |t| ^ q * Real.exp (c_fk * a * |t|) * ‖kPrepRate K K' ν β M H J Kg ω ϖ t‖ +
          |t| ^ q * Real.exp (c_fk * a * |t|) * ‖kBurnRate K K' ν β M ω ϖ t‖ := by funext t; ring
    rw [hsplit, integral_add hkPrep_m.1 hkBurn_m.1]
    have hsum := add_le_add hkPrep_m.2 hkBurn_m.2
    refine hsum.trans ?_
    unfold ambMomConst
    have h2 : (1 + 2 * c₂) * (2 : ℝ) ^ (q + 2) * (q.factorial : ℝ) / (b_fk - c_fk) ^ q * N0 / (P * a ^ q) +
        (2 : ℝ) ^ (q + 2) * (q.factorial : ℝ) / (b_fk - c_fk) ^ q * N0 / (P * a ^ q) =
        ((2 + 2 * c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q * (q.factorial : ℝ) * N0) / (P * a ^ q) := by ring
    rw [h2]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hNle : ((2 + 2 * c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q * (q.factorial : ℝ)) * N0 ≤
        ((2 + 2 * c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q * (q.factorial : ℝ)) * N :=
      mul_le_mul_of_nonneg_left hN0_le (by positivity)
    have hpos : 0 ≤ (4 * (C34 + C12) / ((1 / 1024 : ℝ) - c_fk) ^ q +
        14 * (1 + c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q +
        32 * (2 : ℝ) ^ (q + 1)) * (q.factorial : ℝ) * N := by positivity
    have heq : (4 * (C34 + C12) / ((1 / 1024 : ℝ) - c_fk) ^ q +
          16 * (1 + c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q + 32 * (2 : ℝ) ^ (q + 1)) *
          (q.factorial : ℝ) * N =
        ((2 + 2 * c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q * (q.factorial : ℝ)) * N +
        (4 * (C34 + C12) / ((1 / 1024 : ℝ) - c_fk) ^ q +
          14 * (1 + c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q +
          32 * (2 : ℝ) ^ (q + 1)) * (q.factorial : ℝ) * N := by ring
    linarith only [hNle, hpos, heq]
  · -- (`ambientkernelv4:filtered`) reduced
    have hsplit : (fun t : ℝ => |t| ^ q * Real.exp (c_fk * a * |t|) *
        (‖Wprep K K' ν β M H J Kg ω ϖ t‖ + ‖Wburn K K' ν β M ω ϖ t‖)) =
        fun t : ℝ => |t| ^ q * Real.exp (c_fk * a * |t|) * ‖Wprep K K' ν β M H J Kg ω ϖ t‖ +
          |t| ^ q * Real.exp (c_fk * a * |t|) * ‖Wburn K K' ν β M ω ϖ t‖ := by funext t; ring
    rw [hsplit, integral_add hWprep_int hWburn_int]
    have hp1 : ∫ t, |t| ^ q * Real.exp (c_fk * a * |t|) * ‖Wprep K K' ν β M H J Kg ω ϖ t‖ ≤
        (2 * C34 / ((1 / 1024 : ℝ) - c_fk) ^ q) * (q.factorial : ℝ) * N / a ^ q +
        (1 + 2 * c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q * (q.factorial : ℝ) * N / a ^ q := by
      rw [hWprep_eq]
      refine hWprep_m.2.trans ?_
      rw [hUp_red_bd]
      have ha_t1 : (2 * C34 / ((1 / 1024 : ℝ) - c_fk) ^ q) * (q.factorial : ℝ) * N / (√P * a ^ q) ≤
          (2 * C34 / ((1 / 1024 : ℝ) - c_fk) ^ q) * (q.factorial : ℝ) * N / a ^ q := by
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        exact le_mul_of_one_le_left (by positivity) hsqrtP_ge1
      have ha_t2 : N0 * P * ((1 + 2 * c₂) * (2 : ℝ) ^ (q + 2) * (q.factorial : ℝ) / (b_fk - c_fk) ^ q * N0 / (P * a ^ q)) ≤
          (1 + 2 * c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q * (q.factorial : ℝ) * N / a ^ q := by
        have heq : N0 * P * ((1 + 2 * c₂) * (2 : ℝ) ^ (q + 2) * (q.factorial : ℝ) / (b_fk - c_fk) ^ q * N0 / (P * a ^ q)) =
            (1 + 2 * c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q * (q.factorial : ℝ) * N0 ^ 2 / a ^ q := by
          field_simp [hP0_let.ne', hbc_fk.ne', ha0.ne']
        rw [heq]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN02_le (by positivity)) (by positivity)
      exact add_le_add ha_t1 ha_t2
    have hb1 : ∫ t, |t| ^ q * Real.exp (c_fk * a * |t|) * ‖Wburn K K' ν β M ω ϖ t‖ ≤
        (2 * C12 / ((1 / 1024 : ℝ) - c_fk) ^ q) * (q.factorial : ℝ) * N / a ^ q +
        (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q * (q.factorial : ℝ) * N / a ^ q := by
      rw [hWburn_eq]
      refine hWburn_m.2.trans ?_
      rw [hUb_red_bd]
      have ha_t2 : N0 * P * ((2 : ℝ) ^ (q + 2) * (q.factorial : ℝ) / (b_fk - c_fk) ^ q * N0 / (P * a ^ q)) ≤
          (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q * (q.factorial : ℝ) * N / a ^ q := by
        have heq : N0 * P * ((2 : ℝ) ^ (q + 2) * (q.factorial : ℝ) / (b_fk - c_fk) ^ q * N0 / (P * a ^ q)) =
            (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q * (q.factorial : ℝ) * N0 ^ 2 / a ^ q := by
          field_simp [hP0_let.ne', hbc_fk.ne', ha0.ne']
        rw [heq]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN02_le (by positivity)) (by positivity)
      exact add_le_add le_rfl ha_t2
    have htot := add_le_add hp1 hb1
    refine htot.trans ?_
    unfold ambMomConst
    have hpos : 0 ≤ (2 * (C34 + C12) / ((1 / 1024 : ℝ) - c_fk) ^ q +
        14 * (1 + c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q +
        32 * (2 : ℝ) ^ (q + 1)) * (q.factorial : ℝ) * N / a ^ q := by positivity
    have hlin : (2 * C34 / ((1 / 1024 : ℝ) - c_fk) ^ q) * (q.factorial : ℝ) * N / a ^ q +
        (1 + 2 * c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q * (q.factorial : ℝ) * N / a ^ q +
        ((2 * C12 / ((1 / 1024 : ℝ) - c_fk) ^ q) * (q.factorial : ℝ) * N / a ^ q +
          (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q * (q.factorial : ℝ) * N / a ^ q) =
        (2 * (C34 + C12) / ((1 / 1024 : ℝ) - c_fk) ^ q +
          2 * (1 + c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q) * (q.factorial : ℝ) * N / a ^ q := by ring
    rw [hlin]
    have hsplit_rhs : (4 * (C34 + C12) / ((1 / 1024 : ℝ) - c_fk) ^ q +
        16 * (1 + c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q + 32 * (2 : ℝ) ^ (q + 1)) *
        (q.factorial : ℝ) * N / a ^ q =
        (2 * (C34 + C12) / ((1 / 1024 : ℝ) - c_fk) ^ q +
          2 * (1 + c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q) * (q.factorial : ℝ) * N / a ^ q +
        (2 * (C34 + C12) / ((1 / 1024 : ℝ) - c_fk) ^ q +
          14 * (1 + c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q +
          32 * (2 : ℝ) ^ (q + 1)) * (q.factorial : ℝ) * N / a ^ q := by ring
    linarith only [hpos, hsplit_rhs]
  · -- (`ambientkernelv4:filtered`) full
    have hsplit : (fun t : ℝ => |t| ^ q * Real.exp (c_fk * a * |t|) *
        (‖WprepFull K K' ν β M H J Kg ω ϖ t‖ + ‖WburnFull K K' ν β M ω ϖ t‖)) =
        fun t : ℝ => |t| ^ q * Real.exp (c_fk * a * |t|) * ‖WprepFull K K' ν β M H J Kg ω ϖ t‖ +
          |t| ^ q * Real.exp (c_fk * a * |t|) * ‖WburnFull K K' ν β M ω ϖ t‖ := by funext t; ring
    rw [hsplit, integral_add hWpFull_int hWbFull_int]
    have hWpF_bd : ∫ t, |t| ^ q * Real.exp (c_fk * a * |t|) * ‖WprepFull K K' ν β M H J Kg ω ϖ t‖ ≤
        (2 * C34 / ((1 / 1024 : ℝ) - c_fk) ^ q +
          (1 + 2 * c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q +
          10 * (2 : ℝ) ^ (q + 1)) * (q.factorial : ℝ) * N / a ^ q := by
      rw [← hWpFull_fun_eq]
      refine hWpFull_m.2.trans ?_
      rw [hUp_red_bd]
      have ha_t1 : (2 * C34 / ((1 / 1024 : ℝ) - c_fk) ^ q) * (q.factorial : ℝ) * N / (√P * a ^ q) ≤
          (2 * C34 / ((1 / 1024 : ℝ) - c_fk) ^ q) * (q.factorial : ℝ) * N / a ^ q :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (le_mul_of_one_le_left (by positivity) hsqrtP_ge1)
      have ha_t2 : N0 * P * ((1 + 2 * c₂) * (2 : ℝ) ^ (q + 2) * (q.factorial : ℝ) / (b_fk - c_fk) ^ q * N0 / (P * a ^ q)) ≤
          (1 + 2 * c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q * (q.factorial : ℝ) * N / a ^ q := by
        have heq : N0 * P * ((1 + 2 * c₂) * (2 : ℝ) ^ (q + 2) * (q.factorial : ℝ) / (b_fk - c_fk) ^ q * N0 / (P * a ^ q)) =
            (1 + 2 * c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q * (q.factorial : ℝ) * N0 ^ 2 / a ^ q := by
          field_simp [hP0_let.ne', hbc_fk.ne', ha0.ne']
        rw [heq]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN02_le (by positivity)) (by positivity)
      exact (add_le_add (add_le_add ha_t1 ha_t2) hWp_cen_bd).trans_eq (by ring)
    have hWbF_bd : ∫ t, |t| ^ q * Real.exp (c_fk * a * |t|) * ‖WburnFull K K' ν β M ω ϖ t‖ ≤
        (2 * C12 / ((1 / 1024 : ℝ) - c_fk) ^ q +
          (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q +
          10 * (2 : ℝ) ^ (q + 1)) * (q.factorial : ℝ) * N / a ^ q := by
      rw [← hWbFull_fun_eq]
      refine hWbFull_m.2.trans ?_
      rw [hUb_red_bd]
      have ha_t2 : N0 * P * ((2 : ℝ) ^ (q + 2) * (q.factorial : ℝ) / (b_fk - c_fk) ^ q * N0 / (P * a ^ q)) ≤
          (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q * (q.factorial : ℝ) * N / a ^ q := by
        have heq : N0 * P * ((2 : ℝ) ^ (q + 2) * (q.factorial : ℝ) / (b_fk - c_fk) ^ q * N0 / (P * a ^ q)) =
            (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q * (q.factorial : ℝ) * N0 ^ 2 / a ^ q := by
          field_simp [hP0_let.ne', hbc_fk.ne', ha0.ne']
        rw [heq]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN02_le (by positivity)) (by positivity)
      exact (add_le_add (add_le_add le_rfl ha_t2) hWb_cen_bd).trans_eq (by ring)
    refine (add_le_add hWpF_bd hWbF_bd).trans ?_
    unfold ambMomConst
    have hpos : 0 ≤ (2 * (C34 + C12) / ((1 / 1024 : ℝ) - c_fk) ^ q +
        14 * (1 + c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q +
        12 * (2 : ℝ) ^ (q + 1)) * (q.factorial : ℝ) * N / a ^ q := by positivity
    have hcomb : (2 * C34 / ((1 / 1024 : ℝ) - c_fk) ^ q +
          (1 + 2 * c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q + 10 * (2 : ℝ) ^ (q + 1)) *
          (q.factorial : ℝ) * N / a ^ q +
        (2 * C12 / ((1 / 1024 : ℝ) - c_fk) ^ q +
          (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q + 10 * (2 : ℝ) ^ (q + 1)) *
          (q.factorial : ℝ) * N / a ^ q +
        (2 * (C34 + C12) / ((1 / 1024 : ℝ) - c_fk) ^ q +
          14 * (1 + c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q +
          12 * (2 : ℝ) ^ (q + 1)) * (q.factorial : ℝ) * N / a ^ q =
        (4 * (C34 + C12) / ((1 / 1024 : ℝ) - c_fk) ^ q +
          16 * (1 + c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q +
          32 * (2 : ℝ) ^ (q + 1)) * (q.factorial : ℝ) * N / a ^ q := by ring
    linarith only [hpos, hcomb]



/-- **Headline uniform-window `ambientkernelv4_theorem_actual_unif` (SEAMS S9)**. -/
theorem ambientkernelv4_theorem_actual_unif {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') :
    ∃ ε_star : ℝ, 0 < ε_star ∧
      ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
        ∀ {M H J Kg c₁ c₂ : ℝ} {ω : ℝ → ℝ},
          0 < M → 6 ≤ H → 0 ≤ J → 0 ≤ Kg → 0 < c₁ → c₁ ≤ c₂ →
          Continuous ω → (∀ η, 1 ≤ |η| → ω η = 0) →
          (∫ η, ω η * deriv innerTheta η ≠ 0) →
          ∃ (c KN : ℝ) (DN : ℕ) (C_mom : ℕ → ℝ) (β₀ : ℝ),
            0 < c ∧ 1 ≤ KN ∧ (∀ q, 0 < C_mom q) ∧
            ∀ β ≥ β₀,
              ∃ (_ : 0 < Actual.famA K K' ν β) (_ : 0 < famP K K' ν β),
                let a := Actual.famA K K' ν β
                let P := famP K K' ν β
                let N := KN * (a + 1) ^ DN
                1 ≤ a ∧ 1 ≤ P ∧ 2 * a ≤ P ∧
                ∀ ϖ : ℝ, 2 * a ≤ ϖ → c₁ * P ≤ ϖ → ϖ ≤ c₂ * P →
                  IsInvFourierCont (fun η => MrawPrep K K' ν β H J Kg ((η : ℂ) * I)) (Uprep K K' ν β H J Kg) ∧
                  IsInvFourierCont (fun η => MrawPrepArt K K' ν β H J Kg ((η : ℂ) * I)) (UprepFull K K' ν β H J Kg) ∧
                  IsInvFourierCont (fun η => MrawBurn K K' ν β ((η : ℂ) * I)) (Uburn K K' ν β) ∧
                  IsInvFourierCont (fun η => MrawBurnArt K K' ν β ((η : ℂ) * I)) (UburnFull K K' ν β) ∧
                  IsInvFourierCont (fun η => (kM K K' ν β M ω ϖ ((η : ℂ) * I)).comp (embG K K' ν β H J Kg))
                    (kPrepRate K K' ν β M H J Kg ω ϖ) ∧
                  IsInvFourierCont (fun η => (kM K K' ν β M ω ϖ ((η : ℂ) * I)).comp (burnOp K K' ν β))
                    (kBurnRate K K' ν β M ω ϖ) ∧
                  IsInvFourierCont (fun η => MfiltPrepX K K' ν β M H J Kg ω ϖ ((η : ℂ) * I))
                    (Wprep K K' ν β M H J Kg ω ϖ) ∧
                  IsInvFourierCont (fun η => MfiltPrepXArt K K' ν β M H J Kg ω ϖ ((η : ℂ) * I))
                    (WprepFull K K' ν β M H J Kg ω ϖ) ∧
                  IsInvFourierCont (fun η => MfiltBurnX K K' ν β M ω ϖ ((η : ℂ) * I))
                    (Wburn K K' ν β M ω ϖ) ∧
                  IsInvFourierCont (fun η => MfiltBurnXArt K K' ν β M ω ϖ ((η : ℂ) * I))
                    (WburnFull K K' ν β M ω ϖ) ∧
                  (∀ t : ℝ,
                    Wprep K K' ν β M H J Kg ω ϖ t =
                      Uprep K K' ν β H J Kg t - (kPrepRate K K' ν β M H J Kg ω ϖ t).smulRight (Actual.Fa K K' ν β) ∧
                    Wburn K K' ν β M ω ϖ t =
                      Uburn K K' ν β t - (kBurnRate K K' ν β M ω ϖ t).smulRight (Actual.Fa K K' ν β)) ∧
                  ∀ q : ℕ,
                    Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖Uprep K K' ν β H J Kg t‖) volume ∧
                    Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖UprepFull K K' ν β H J Kg t‖) volume ∧
                    Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖Uburn K K' ν β t‖) volume ∧
                    Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖UburnFull K K' ν β t‖) volume ∧
                    Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖kPrepRate K K' ν β M H J Kg ω ϖ t‖) volume ∧
                    Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖kBurnRate K K' ν β M ω ϖ t‖) volume ∧
                    Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖Wprep K K' ν β M H J Kg ω ϖ t‖) volume ∧
                    Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖Wburn K K' ν β M ω ϖ t‖) volume ∧
                    Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖WprepFull K K' ν β M H J Kg ω ϖ t‖) volume ∧
                    Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖WburnFull K K' ν β M ω ϖ t‖) volume ∧
                    ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖Uprep K K' ν β H J Kg t‖ ≤
                      C_mom q * N / (√P * a ^ q) ∧
                    ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖UprepFull K K' ν β H J Kg t‖ ≤
                      C_mom q * N / (√P * a ^ q) ∧
                    ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖Uburn K K' ν β t‖ ≤
                      C_mom q * N / a ^ q ∧
                    ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖UburnFull K K' ν β t‖ ≤
                      C_mom q * N / a ^ q ∧
                    ∫ t, |t| ^ q * Real.exp (c * a * |t|) *
                        (‖kPrepRate K K' ν β M H J Kg ω ϖ t‖ + ‖kBurnRate K K' ν β M ω ϖ t‖) ≤
                      C_mom q * N / (P * a ^ q) ∧
                    ∫ t, |t| ^ q * Real.exp (c * a * |t|) *
                        (‖Wprep K K' ν β M H J Kg ω ϖ t‖ + ‖Wburn K K' ν β M ω ϖ t‖) ≤
                      C_mom q * N / a ^ q ∧
                    ∫ t, |t| ^ q * Real.exp (c * a * |t|) *
                        (‖WprepFull K K' ν β M H J Kg ω ϖ t‖ + ‖WburnFull K K' ν β M ω ϖ t‖) ≤
                      C_mom q * N / a ^ q :=
  ⟨unifEpsStar hF, unifEpsStar_pos hF,
    fun {_ν} h1 h2 {_M _H _J _Kg _c₁ _c₂} {_ω} hM hH hJ hKg hc₁ hc₁₂ hω hωs hd =>
      ambientkernelv4_theorem_actual_at_unifEpsStar hF h1 h2 hM hH hJ hKg hc₁ hc₁₂ hω hωs hd⟩

/-- **Uniform-window wrapper for `ActualK5.artificialv4_impulse_actual`** (holds on the entire
range `1/2 ≤ ν < 1`, hence a fortiori for `1 < ν⁻¹ < 1 + unifEpsStar hF`). -/
theorem artificialv4_impulse_actual_unif {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') :
    ∀ {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1),
      ∀ {M c₁ c₂ : ℝ} {ω : ℝ → ℝ},
        0 < M → 0 < c₁ → c₁ ≤ c₂ →
        Continuous ω → (∀ η, 1 ≤ |η| → ω η = 0) →
        (∫ η, ω η * deriv innerTheta η ≠ 0) →
        ∃ (KN : ℝ) (DN : ℕ) (β₀ : ℝ), 1 ≤ KN ∧
          ∀ β ≥ β₀,
            ∃ (ha : 0 < Actual.famA K K' ν β) (hP0 : 0 < famP K K' ν β),
              let a := Actual.famA K K' ν β
              let P := famP K K' ν β
              let N := KN * (a + 1) ^ DN
              let φ : Fin 2 → (ouDomain ha).prod (ouDomain ha) :=
                ![Canon.phiS K K' ν β hν1 hν2.le ha,
                  Canon.phiA K K' ν β hν1 hν2.le ha]
              1 ≤ a ∧ 1 ≤ P ∧ 2 * a ≤ P ∧
              ∀ i : Fin 2,
                ∃ hφ_dom : R10.pairFormDomain ha (φ i).1,
                  let φY := Actual.toY0 (M := M) ha (Actual.prof K K' ν β) hP0 (φ i).1 hφ_dom
                  let c_φ := pinY0 K K' ν β M ω φY
                  let χ_φ := φY - c_φ • FaY0 K K' ν β M
                  Aart K K' ν β ha hν1 hν2.le (φ i) = -(a : ℂ) • (φ i).1 ∧
                  (∀ t : ℝ, HasDerivAt
                    (fun s : ℝ => ((Real.exp (-(a * s)) : ℝ) : ℂ) • (φ i).1)
                    (Aart K K' ν β ha hν1 hν2.le (((Real.exp (-(a * t)) : ℝ) : ℂ) • φ i)) t) ∧
                  ∀ ϖ : ℝ, 2 * a ≤ ϖ → c₁ * P ≤ ϖ → ϖ ≤ c₂ * P →
                    let W := impulseW ϖ a c_φ χ_φ (FaY0 K K' ν β M)
                    let k := impulseK ϖ a c_φ
                    let k' := impulseK' ϖ a c_φ
                    let C₁ : ℝ := 5 + 4 / c₁
                    let C₂ : ℝ := 4 + 2 * c₂ + 2 / c₁
                    ((∀ t : ℝ, HasDerivAt k (k' t) t ∧
                        k' t = -(ϖ : ℂ) * k t + (ϖ : ℂ) * c_φ * ((Real.exp (-(a * t)) : ℝ) : ℂ)) ∧
                      k 0 = 0) ∧
                    (∀ t : ℝ, ((Real.exp (-(a * t)) : ℝ) : ℂ) • φY - k t • FaY0 K K' ν β M = W t) ∧
                    (∀ t : ℝ, 0 ≤ t →
                      ‖W t‖ + ‖k t‖ + ‖k' t‖ ≤
                        (C₁ * (1 + a) * N ^ 2 / P) * Real.exp (-(a * t)) +
                        (C₂ * N ^ 2) * Real.exp (-(ϖ * t))) ∧
                    (∀ (q : ℕ) (ω' : ℝ), 0 < ω' → ω' < 1 / 2 →
                      IntegrableOn
                        (fun t : ℝ => t ^ q * Real.exp (ω' * a * t) * (‖W t‖ + ‖k t‖ + ‖k' t‖))
                        (Ioi 0) volume ∧
                      ∫ t in Ioi (0 : ℝ), t ^ q * Real.exp (ω' * a * t) * (‖W t‖ + ‖k t‖ + ‖k' t‖) ≤
                        ((C₁ * (1 + a) / (1 - ω') ^ (q + 1) + C₂ * 2 / c₁) * (q.factorial : ℝ) * N ^ 2) /
                          (P * a ^ q)) ∧
                    (∀ lam : ℝ, -(a / 2) ≤ lam →
                      let Wlam := impulseRegW ϖ a c_φ χ_φ (FaY0 K K' ν β M) lam
                      let klam := impulseRegK ϖ a c_φ lam
                      let klam' := impulseRegK' ϖ a c_φ lam
                      (∀ t : ℝ,
                        (∫ u in Ioi (0 : ℝ), ((Real.exp (-(lam * u)) : ℝ) : ℂ) • W (t + u)) = Wlam t ∧
                        (∫ u in Ioi (0 : ℝ), ((Real.exp (-(lam * u)) : ℝ) : ℂ) * k (t + u)) = klam t ∧
                        HasDerivAt klam (klam' t) t) ∧
                      (∀ t : ℝ, 0 ≤ t →
                        ‖Wlam t‖ + ‖klam t‖ + ‖klam' t‖ ≤
                          (C₁ * (1 + a) * N ^ 2) * Real.exp (-(a * t)) / (P * (lam + a)) +
                          (C₂ * N ^ 2) * Real.exp (-(ϖ * t)) / (lam + ϖ)) ∧
                      (∀ q : ℕ,
                        IntegrableOn (fun t : ℝ => t ^ q * (‖Wlam t‖ + ‖klam t‖ + ‖klam' t‖))
                          (Ioi 0) volume ∧
                        ∫ t in Ioi (0 : ℝ), t ^ q * (‖Wlam t‖ + ‖klam t‖ + ‖klam' t‖) ≤
                          ((C₁ * (1 + a) + C₂ / c₁) * (q.factorial : ℝ) * N ^ 2) /
                            (P * a ^ q * (lam + a)))) :=
  fun {_ν} hν1 hν2 {_M _c₁ _c₂} {_ω} hM hc₁ hc₁₂ hω hωs hd =>
    Actual.artificialv4_impulse_actual hF hν1 hν2 hM hc₁ hc₁₂ hω hωs hd

end ThermoBlowup.Dyn.Final.K
