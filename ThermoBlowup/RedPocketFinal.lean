/-
Copyright (c) 2026. All rights reserved.

# Theorem `pocketv4:reduction` for the constructed family

For fixed `ν ∈ [1/2, 1)` and `N₀ ≥ 4`, for all large `β`, the constructed family satisfies the
reduction estimate `pocketv4:operatorerror`,
`‖US_zU⁻¹ - S₀ - c_out(z)u⟨v, ·⟩‖ ≤ a⁻³`, on the whole pocket annulus
`𝒜₀ = {z = 2ab : N₀ ≤ |b|ℰ_a ≤ a²/(1 - ν)}`, `ℰ_a = G(a/2)` (`pocketv4_reduction_family`).
The shift is small at the pocket scale, `μℰ_a ≤ 4` (`shift_kumG_eventually`, from
`muK_le_nu`).
-/
import ThermoBlowup.RedPocketAssembly

open MeasureTheory Set Filter Topology Complex Metric Real
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup

/-- **The shift at the pocket scale**: for fixed `ν < 1`, `μ ≤ 12a^{3/2}e^{-a/(2ν)}` implies
`μℰ_a ≤ 4` for large `a`. -/
theorem shift_kumG_eventually {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) :
    ∃ A : ℝ, 64 ≤ A ∧ ∀ a, A ≤ a → ∀ μ : ℝ, 0 ≤ μ →
      μ ≤ 12 * a * Real.sqrt a * Real.exp (-(a / (2 * ν))) → μ * kumG (a / 2) ≤ 4 := by
  have hν0 : 0 < ν := by linarith
  obtain ⟨κ, hκd⟩ : ∃ κ : ℝ, κ = 1 / (2 * ν) - 1 / 2 := ⟨_, rfl⟩
  have hκ : 0 < κ := by
    rw [hκd, sub_pos, div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ, K₀ = 2 + (7 * (672 * Real.exp 6 + 12) + 12) / 64 := ⟨_, rfl⟩
  have hK₀0 : 0 < K₀ := by rw [hK₀]; positivity
  refine ⟨max 64 (max K₀ (36 / κ ^ 2)), le_max_left _ _, fun a ha μ hμ0 hμ => ?_⟩
  have ha64 : 64 ≤ a := le_trans (le_max_left _ _) ha
  have haK : K₀ ≤ a := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ha
  have haκ : 36 / κ ^ 2 ≤ a := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ha
  have ha0 : 0 < a := by linarith
  -- `ℰ_a ≤ 6√a e^{a/2}/a`
  have hG := kumG_half_asymp (by linarith : (24 : ℝ) ≤ a)
  rw [← hK₀] at hG
  have hE0 : 0 < Real.sqrt (2 * π * a) * Real.exp (a / 2) := by positivity
  have hG2 : kumG (a / 2) * a ≤ 2 * (Real.sqrt (2 * π * a) * Real.exp (a / 2)) := by
    have := (abs_le.mp hG).2
    have h : K₀ / a ≤ 1 := by rw [div_le_one ha0]; exact haK
    have h2 : kumG (a / 2) * a / (Real.sqrt (2 * π * a) * Real.exp (a / 2)) ≤ 2 := by linarith
    rwa [div_le_iff₀ hE0] at h2
  have hs3 := sqrt_two_pi_mul_le ha0.le
  have hG3 : kumG (a / 2) * a ≤ 6 * Real.sqrt a * Real.exp (a / 2) := by
    have := mul_le_mul_of_nonneg_right hs3 (Real.exp_pos (a / 2)).le
    linarith
  have hGpos : 0 < kumG (a / 2) := kumG_pos (by linarith)
  -- `e^{κa} ≥ 18a`
  have hexp : 18 * a ≤ Real.exp (κ * a) := by
    have h1 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ κ * a by positivity)
    have h2 : 36 ≤ κ ^ 2 * a := by
      rw [div_le_iff₀ (by positivity)] at haκ; linarith
    nlinarith
  have hsa : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha0.le
  have hsplit : Real.exp (-(a / (2 * ν))) * Real.exp (a / 2) = Real.exp (-(κ * a)) := by
    rw [← Real.exp_add, hκd]; congr 1; field_simp; ring
  -- `μℰ_a·a ≤ 72a²e^{-κa} ≤ 4a`
  have key : μ * kumG (a / 2) * a ≤ 72 * a * a * Real.exp (-(κ * a)) := by
    calc μ * kumG (a / 2) * a = μ * (kumG (a / 2) * a) := by ring
      _ ≤ (12 * a * Real.sqrt a * Real.exp (-(a / (2 * ν)))) *
            (6 * Real.sqrt a * Real.exp (a / 2)) :=
          mul_le_mul hμ hG3 (by positivity) (by positivity)
      _ = 72 * a * (Real.sqrt a * Real.sqrt a) *
            (Real.exp (-(a / (2 * ν))) * Real.exp (a / 2)) := by ring
      _ = 72 * a * a * Real.exp (-(κ * a)) := by rw [hsa, hsplit]
  have h4 : 72 * a * a * Real.exp (-(κ * a)) ≤ 4 * a := by
    rw [Real.exp_neg]
    have he := Real.exp_pos (κ * a)
    rw [mul_inv_le_iff₀ he]
    nlinarith
  have := key.trans h4
  exact le_of_mul_le_mul_right (by linarith) ha0

set_option maxHeartbeats 16000000 in
/-- **Theorem `pocketv4:reduction` for the constructed family**: for fixed `ν ∈ [1/2, 1)` and
`N₀ ≥ 4`, for all large `β`, with the coupled profile `P`, the scalar resolvent families `Γ`,
`Φ`, the coupled resolvent family `R`, and the inner-scaling unitary of the maximum scale
`P_s` (with `|P_s/P_*(a) - 1| ≤ 10²⁸·2Z²/β` and `log β ≤ a`): the shift satisfies `μℰ_a ≤ 4`, and
on the pocket annulus
`N₀ ≤ |b|ℰ_a ≤ a²/(1 - ν)` (`z = 2ab`) the reduction estimate holds with error `≤ a⁻³`:
`‖US_zU⁻¹ - S₀ - c_out(z)u⟨v, ·⟩‖ ≤ a⁻³`. -/
theorem pocketv4_reduction_family {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') {ν N₀ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : 4 ≤ N₀) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile)
        (Γ Φ : ℂ → Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))
        (R : ℂ → ((Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ]
          (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))))
        (Ps : ℝ) (hPs : 0 < Ps),
        P.E = profE K K' β ν (mZero K K' β ν) ∧
        P.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
        (∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        0 ≤ P.μ ∧ P.μ * kumG ((mZero K K' β ν).2.2.2.1 / 2) ≤ 4 ∧
        |Ps / Pstar (mZero K K' β ν).2.2.2.1 - 1| ≤ 10 ^ 28 * (2 * cutZ β ^ 2 / β) ∧
        Real.log β ≤ (mZero K K' β ν).2.2.2.1 ∧
        IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ ∧
        IsResolventOn (commonLin ha hν1 hν2.le P.Vm) (nonEig (commonLin ha hν1 hν2.le P.Vm)) Φ ∧
        IsResolventOn (coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
          (P.Rm (ν := ν) (by linarith))) (nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm
          (P.Cm (ν := ν) (by linarith)) (P.Rm (ν := ν) (by linarith)))) R ∧
        (∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν (mZero K K' β ν) ξ ≤
            asmW K K' β ν (mZero K K' β ν) ξm) ∧ Ps = (asmP K K' β ν (mZero K K' β ν) ξm)) ∧
        ∀ b : ℂ, N₀ ≤ ‖b‖ * kumG ((mZero K K' β ν).2.2.2.1 / 2) →
          ‖b‖ * kumG ((mZero K K' β ν).2.2.2.1 / 2) ≤ (mZero K K' β ν).2.2.2.1 ^ 2 / (1 - ν) →
          ‖conjU (gaugeU (a := (mZero K K' β ν).2.2.2.1) (c₀ := innerC0) hPs).symm
              (schurOp (P.Sr (ν := ν) (by linarith)) P.ME
                (Γ (2 * (mZero K K' β ν).2.2.2.1 * b)) (Φ (2 * (mZero K K' β ν).2.2.2.1 * b))) -
            thresholdOp - cOut (mZero K K' β ν).2.2.2.1 ν P.μ (2 * (mZero K K' β ν).2.2.2.1 * b) •
              (innerSL ℂ vL).smulRight uL‖ ≤ 1 / (mZero K K' β ν).2.2.2.1 ^ 3 := by
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have h1ν : 0 < 1 - ν := by linarith
  obtain ⟨hΩo, hΩK, hΩ0, hΩs, hΩ1, hΩ2⟩ := frameBall_facts
  obtain ⟨β₁, Kc, hKc, hmain⟩ := lowv4_threshold_family hF hν1 hν2 (μ₀ := (1 - ν) / 400)
    (by positivity) le_rfl hΩo hΩK hΩ0 hΩs hΩ1 hΩ2
  obtain ⟨KN, hKN0, hdata⟩ := family_scale_data hF (12 * 8 + 30) (by norm_num)
  obtain ⟨C, hC, β₂, hdat⟩ := hdata (KN + 96) (by linarith)
  obtain ⟨β₃, hfuel⟩ := fuelcommonv4_family_uniform hF
  obtain ⟨β₄, hscale⟩ := asm_scale hF
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = Real.sqrt (12 * resN) := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; exact Real.sqrt_nonneg _
  obtain ⟨Cf0, hCf0⟩ : ∃ Cf0 : ℝ, Cf0 = 2 + 5 * C₁ ^ 4 + 116352 * (1 + C₁) ^ 4 := ⟨_, rfl⟩
  have hCf00 : 0 ≤ Cf0 := by rw [hCf0]; positivity
  obtain ⟨L₀, hL₀1, herr⟩ := pocket_error_eventually innerC0 C Cf0 (KN + 96) (by linarith)
    hC.le hCf00
  obtain ⟨A₁, hA₁, hout⟩ := pocket_outer hν1 hν2 hN₀
  obtain ⟨A₂, hA₂, hsc⟩ := pocket_scalars
  obtain ⟨A₃, hA₃, hshift⟩ := muK_le_nu hF
  obtain ⟨A₄, hA₄, hsk⟩ := shift_kumG_eventually hν1 hν2
  obtain ⟨L₅, hL₅⟩ := eventually_pow_le_exp_half 3 (c := 9 * (KN + 96 + |innerC0| + 1))
    (by positivity)
  set A := max (max (max A₁ A₂) (max A₃ A₄)) (max (13 * (1 + C₁)) (max L₀ (max L₅ 1))) with hAdef
  refine ⟨max (max (max β₁ β₂) (max β₃ β₄)) (Real.exp A), fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβ₁, hβ₂⟩, hβ₃, hβ₄⟩, hβe⟩ := hβ
  have hβ0 : 0 < β := lt_of_lt_of_le (Real.exp_pos _) hβe
  have hlogβ : A ≤ Real.log β := by
    rw [Real.le_log_iff_exp_le hβ0]; exact hβe
  obtain ⟨ha, Pr, Γ, Φ, R, hPE, hPμ, hPμ0, hPF, hPEc, hPFc, hPFb, HΓ, HΦ, HR, -⟩ := hmain β hβ₁
  obtain ⟨ξm, hξm, hmax, hbox, hGt, Fa, hPs0, hβP, ha5, hla, ha3, hPstar, hrel, hhot, hc0, htail,
    hcold⟩ := hdat β hβ₂ ν hνI
  obtain ⟨ha', hEm, KEf, hEK, hcn, H, -, hPf, -⟩ := hfuel β hβ₃ ν hνI
  obtain ⟨-, ξm', hξm', hmax', hPs0', hratio⟩ := hscale β hβ₄ ν hνI _ hbox hGt
  have hlogP : Real.log β ≤ Real.log (asmP K K' β ν (mZero K K' β ν) ξm) := Real.log_le_log hβ0 hβP
  have hAa : A ≤ (mZero K K' β ν).2.2.2.1 := hlogβ.trans hla
  have hAL : A ≤ Real.log (asmP K K' β ν (mZero K K' β ν) ξm) := hlogβ.trans hlogP
  have hA₁a : A₁ ≤ (mZero K K' β ν).2.2.2.1 := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_max_left _ _)) hAa
  have hA₂a : A₂ ≤ (mZero K K' β ν).2.2.2.1 := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_max_left _ _)) hAa
  have hA₃a : A₃ ≤ (mZero K K' β ν).2.2.2.1 := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_left _ _)) hAa
  have hA₄a : A₄ ≤ (mZero K K' β ν).2.2.2.1 := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_left _ _)) hAa
  have hC₁a : 13 * (1 + C₁) ≤ (mZero K K' β ν).2.2.2.1 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hAa
  have hL₀L : L₀ ≤ Real.log (asmP K K' β ν (mZero K K' β ν) ξm) := le_trans (le_trans (le_trans (le_max_left _ _)
    (le_max_right _ _)) (le_max_right _ _)) hAL
  have hL₅L : L₅ ≤ Real.log (asmP K K' β ν (mZero K K' β ν) ξm) := le_trans (le_trans (le_trans (le_trans (le_max_left _ _)
    (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) hAL
  have hL1 : 1 ≤ Real.log (asmP K K' β ν (mZero K K' β ν) ξm) := le_trans (le_trans (le_trans (le_trans (le_max_right _ _)
    (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) hAL
  have ha64 : 64 ≤ (mZero K K' β ν).2.2.2.1 := by linarith
  have ha0 : 0 < (mZero K K' β ν).2.2.2.1 := by linarith
  have hPstar0 : 0 ≤ Pstar (mZero K K' β ν).2.2.2.1 := Fa.Pb_pos.le
  -- the two maxima give the same scale, and `P ≤ 2P_*`
  have hPs' : asmP K K' β ν (mZero K K' β ν) ξm' = asmP K K' β ν (mZero K K' β ν) ξm := by
    have h1 := hmax ξm' hξm'
    have h2 := hmax' ξm hξm
    simp only [asmP]
    rw [le_antisymm h1 h2]
  have hcz : 1 ≤ cutZ β := by
    unfold cutZ; have := Fa.hlog; linarith
  have hsmall := Fa.hsmall
  have hε0 := Fa.hε0
  have hcz5 : 1 ≤ cutZ β ^ 5 := one_le_pow₀ hcz
  have hεs : 10 ^ 28 * asmEps K K' β ν ≤ 1 := by
    have : 10 ^ 25 * asmEps K K' β ν ≤ 1 / 1000 := by
      have h1 : 10 ^ 25 * asmEps K K' β ν * 1 ≤ 10 ^ 25 * asmEps K K' β ν * cutZ β ^ 5 :=
        mul_le_mul_of_nonneg_left hcz5 (by positivity)
      linarith
    linarith
  have hPup : (asmP K K' β ν (mZero K K' β ν) ξm) ≤ 2 * Pstar (mZero K K' β ν).2.2.2.1 := by
    rw [hPs'] at hratio
    have hPb := Fa.Pb_pos
    have := (abs_le.mp (hratio.trans hεs)).2
    rw [div_sub_one hPb.ne', div_le_iff₀ hPb] at this
    linarith
  -- the shift
  have hμ1 : Pr.μ ≤ 1 := hPμ0.2.trans (by linarith)
  have hzbox : |(mZero K K' β ν).2.2.1 - innerC0| ≤ 1 := by
    have h1 := Fa.hz
    have h2 : 30 * (10 ^ 25 * asmEps K K' β ν * cutZ β) ≤ 1 := by
      have h3 : 10 ^ 25 * asmEps K K' β ν * cutZ β ≤ 10 ^ 25 * asmEps K K' β ν * cutZ β ^ 5 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc cutZ β = cutZ β ^ 1 := (pow_one _).symm
          _ ≤ cutZ β ^ 5 := pow_le_pow_right₀ hcz (by norm_num)
      linarith
    linarith
  have hμE : Pr.μ * kumG ((mZero K K' β ν).2.2.2.1 / 2) ≤ 4 := by
    refine hsk (mZero K K' β ν).2.2.2.1 hA₄a Pr.μ hPμ0.1 ?_
    rw [hPμ]
    exact hshift ν hνI innerC0 (mZero K K' β ν).2.2.2.1 hA₃a _ hzbox
  -- the error bounds
  have hρ0 : 0 ≤ 10 * Pstar (mZero K K' β ν).2.2.2.1 := by positivity
  have hρP : 10 * Pstar (mZero K K' β ν).2.2.2.1 ≤ 20 * (asmP K K' β ν (mZero K K' β ν) ξm) := by linarith
  obtain ⟨hwin, -⟩ := herr (mZero K K' β ν).2.2.2.1 (asmP K K' β ν (mZero K K' β ν) ξm) ν (10 * Pstar (mZero K K' β ν).2.2.2.1) 0 0 0 hPs0 hL₀L ha64 ha3 hνI hρ0 hρP le_rfl
    (by positivity) le_rfl (by positivity) le_rfl (by positivity)
  have hfin := fun Ks Kn Cf hKs0 hKs hKn0 hKn hCfp hCf =>
    (herr (mZero K K' β ν).2.2.2.1 (asmP K K' β ν (mZero K K' β ν) ξm) ν (10 * Pstar (mZero K K' β ν).2.2.2.1) Ks Kn Cf hPs0 hL₀L ha64 ha3 hνI hρ0 hρP hKs0 hKs hKn0 hKn hCfp
      hCf).2
  -- the wide window `(mZero K K' β ν).2.2.2.1²(Z + |c₀|) ≤ P`
  have hwide : (mZero K K' β ν).2.2.2.1 ^ 2 * ((KN + 96) * Real.log (asmP K K' β ν (mZero K K' β ν) ξm) + |innerC0|) ≤ (asmP K K' β ν (mZero K K' β ν) ξm) := by
    set L := Real.log (asmP K K' β ν (mZero K K' β ν) ξm) with hLdef
    have hPexp : (asmP K K' β ν (mZero K K' β ν) ξm) = Real.exp L := (Real.exp_log hPs0).symm
    have h1 := hL₅ L hL₅L
    have h2 : Real.exp (L / 2) ≤ Real.exp L := Real.exp_le_exp.mpr (by linarith)
    have h3 : (mZero K K' β ν).2.2.2.1 ^ 2 ≤ 9 * L ^ 2 := by nlinarith
    have h4 : (KN + 96) * L + |innerC0| ≤ (KN + 96 + |innerC0| + 1) * L := by
      have := abs_nonneg innerC0; nlinarith
    calc (mZero K K' β ν).2.2.2.1 ^ 2 * ((KN + 96) * L + |innerC0|) ≤ (9 * L ^ 2) * ((KN + 96 + |innerC0| + 1) * L) :=
          mul_le_mul h3 h4 (by positivity) (by positivity)
      _ = 9 * (KN + 96 + |innerC0| + 1) * L ^ 3 := by ring
      _ ≤ Real.exp L := h1.trans h2
      _ = (asmP K K' β ν (mZero K K' β ν) ξm) := hPexp.symm
  -- the fuel resolvent near `0`
  have hVm : Pr.Vm.f = fun x => mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 - profE K K' β ν (mZero K K' β ν) x := by
    funext x
    show Pr.μ - Pr.E x = _
    rw [hPE, hPμ]
  have hzΦ : ∀ z : ℂ, -((mZero K K' β ν).2.2.2.1 / 16) ≤ z.re → z ≠ 0 → z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) :=
    fun z hz hz0 => mem_nonEig_commonLin ha hν1 hν2.le H Pr.Vm hVm hz hz0
  have hPf' : ‖commonProj (nullH ha' hνI.1 hνI.2 hcn) (hcn.toH ha')‖ ≤ C₁ := by
    rw [hC₁]; exact hPf
  have hr : ‖ContinuousLinearMap.id ℂ (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) -
      commonProj (nullH ha' hνI.1 hνI.2 hcn) (hcn.toH ha')‖ ≤ 1 + C₁ :=
    (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le hPf')
  have hP1 : 1 ≤ (asmP K K' β ν (mZero K K' β ν) ξm) := hwin.2.2.2.2.2.2.2.2.1
  have hΦadj : ∀ z : ℂ, z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) → z ≠ 0 →
      -((mZero K K' β ν).2.2.2.1 / 16) ≤ z.re → (mZero K K' β ν).2.2.2.1 ^ 2 / (asmP K K' β ν (mZero K K' β ν) ξm) ≤ ‖z‖ →
      ∀ g, ContinuousLinearMap.adjoint (Φ z) g ∈ formDomain ha ∧
        ∀ t, 0 ≤ t → ‖conjRep ha (ContinuousLinearMap.adjoint (Φ z) g) t‖ ≤ Cf0 * (asmP K K' β ν (mZero K K' β ν) ξm) ^ 4 * ‖g‖ := by
    intro z hzΦ' hz0 hzre hzP g
    obtain ⟨hmem, hpt⟩ := fuel_adjoint_point H Pr.Vm hVm HΦ hzΦ' hz0 hzre g
    refine ⟨hmem, fun t ht => (hpt t ht).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
    have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    set p := ‖commonProj (nullH ha' hνI.1 hνI.2 hcn) (hcn.toH ha')‖ with hpd
    set r := ‖ContinuousLinearMap.id ℂ (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) -
      commonProj (nullH ha' hνI.1 hνI.2 hcn) (hcn.toH ha')‖ with hrd
    have hp0 : 0 ≤ p := norm_nonneg _
    have hr0 : 0 ≤ r := norm_nonneg _
    have hzinv : 1 / ‖z‖ ≤ (asmP K K' β ν (mZero K K' β ν) ξm) / (mZero K K' β ν).2.2.2.1 ^ 2 := by
      rw [div_le_div_iff₀ hzn (by positivity)]
      have := mul_le_mul_of_nonneg_left hzP hPs0.le
      rw [mul_div_assoc', mul_div_cancel_left₀ _ hPs0.ne'] at this
      linarith
    have t1 : 5 * (mZero K K' β ν).2.2.2.1 * p ^ 4 / ‖z‖ ^ 4 ≤ 5 * C₁ ^ 4 * (asmP K K' β ν (mZero K K' β ν) ξm) ^ 4 := by
      have hz4 : 1 / ‖z‖ ^ 4 ≤ ((asmP K K' β ν (mZero K K' β ν) ξm) / (mZero K K' β ν).2.2.2.1 ^ 2) ^ 4 := by
        rw [show 1 / ‖z‖ ^ 4 = (1 / ‖z‖) ^ 4 by ring]
        exact pow_le_pow_left₀ (by positivity) hzinv 4
      have hp4 : p ^ 4 ≤ C₁ ^ 4 := pow_le_pow_left₀ hp0 hPf' 4
      have ha8 : (mZero K K' β ν).2.2.2.1 ≤ ((mZero K K' β ν).2.2.2.1 ^ 2) ^ 4 := by
        have : (mZero K K' β ν).2.2.2.1 ≤ (mZero K K' β ν).2.2.2.1 ^ 8 := le_self_pow₀ (by linarith) (by norm_num)
        calc (mZero K K' β ν).2.2.2.1 ≤ (mZero K K' β ν).2.2.2.1 ^ 8 := this
          _ = ((mZero K K' β ν).2.2.2.1 ^ 2) ^ 4 := by ring
      calc 5 * (mZero K K' β ν).2.2.2.1 * p ^ 4 / ‖z‖ ^ 4 = 5 * (mZero K K' β ν).2.2.2.1 * p ^ 4 * (1 / ‖z‖ ^ 4) := by ring
        _ ≤ 5 * ((mZero K K' β ν).2.2.2.1 ^ 2) ^ 4 * C₁ ^ 4 * ((asmP K K' β ν (mZero K K' β ν) ξm) / (mZero K K' β ν).2.2.2.1 ^ 2) ^ 4 := by gcongr
        _ = 5 * C₁ ^ 4 * (asmP K K' β ν (mZero K K' β ν) ξm) ^ 4 := by field_simp
    have t2 : 116352 * r ^ 4 / ((mZero K K' β ν).2.2.2.1 + ‖z‖) ^ 3 ≤ 116352 * (1 + C₁) ^ 4 := by
      have h1 : 1 ≤ ((mZero K K' β ν).2.2.2.1 + ‖z‖) ^ 3 := one_le_pow₀ (by linarith)
      have hr4 : r ^ 4 ≤ (1 + C₁) ^ 4 := pow_le_pow_left₀ hr0 hr 4
      calc 116352 * r ^ 4 / ((mZero K K' β ν).2.2.2.1 + ‖z‖) ^ 3 ≤ 116352 * r ^ 4 := div_le_self (by positivity) h1
        _ ≤ 116352 * (1 + C₁) ^ 4 := by gcongr
    have hP4 : 1 ≤ (asmP K K' β ν (mZero K K' β ν) ξm) ^ 4 := one_le_pow₀ hP1
    rw [hCf0]
    have hX : 0 ≤ 116352 * (1 + C₁) ^ 4 := by positivity
    nlinarith
  have hΦP : ∀ z : ℂ, z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) → z ≠ 0 →
      -((mZero K K' β ν).2.2.2.1 / 16) ≤ z.re → (mZero K K' β ν).2.2.2.1 ^ 2 / (asmP K K' β ν (mZero K K' β ν) ξm) ≤ ‖z‖ → ‖Φ z‖ ≤ (asmP K K' β ν (mZero K K' β ν) ξm) := by
    intro z hzΦ' hz0 hzre hzP
    have h1 := fuel_opNorm_le H Pr.Vm hVm HΦ hzΦ' hz0 hzre
    have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hnum : ‖commonProj (nullH ha' hνI.1 hνI.2 hcn) (hcn.toH ha')‖ +
        12 * ‖ContinuousLinearMap.id ℂ (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) -
          commonProj (nullH ha' hνI.1 hνI.2 hcn) (hcn.toH ha')‖ ≤ 13 * (1 + C₁) := by
      linarith
    refine h1.trans ?_
    rw [div_le_iff₀ hzn]
    have h2 : 13 * (1 + C₁) ≤ (mZero K K' β ν).2.2.2.1 ^ 2 := by nlinarith
    have h3 : (mZero K K' β ν).2.2.2.1 ^ 2 ≤ (asmP K K' β ν (mZero K K' β ν) ξm) * ‖z‖ := by
      have := mul_le_mul_of_nonneg_left hzP hPs0.le
      rwa [mul_div_assoc', mul_div_cancel_left₀ _ hPs0.ne'] at this
    linarith
  -- the outer data and the scalars
  have hout' := hout (mZero K K' β ν).2.2.2.1 hA₁a Pr.μ hPμ0.1 hμE
  have hsc' : ∀ b : ℂ, N₀ ≤ ‖b‖ * kumG ((mZero K K' β ν).2.2.2.1 / 2) → _ := fun b hb =>
    hsc (mZero K K' β ν).2.2.2.1 hA₂a (asmP K K' β ν (mZero K K' β ν) ξm) ((KN + 96) * Real.log (asmP K K' β ν (mZero K K' β ν) ξm)) innerC0 N₀ b hPstar hPup hN₀ hb (by positivity)
      (by
        have h1 := hwin.2.2.2.2.1
        have h2 : |innerC0| + 1 ≤ (KN + 96) * Real.log (asmP K K' β ν (mZero K K' β ν) ξm) := hwin.2.1
        nlinarith)
      (by linarith [hwin.2.2.1])
  have htail21 : (∫ η in (innerC0 - (asmP K K' β ν (mZero K K' β ν) ξm))..(-(KN * Real.log (asmP K K' β ν (mZero K K' β ν) ξm))),
        momQ K K' β ν (mZero K K' β ν) (asmP K K' β ν (mZero K K' β ν) ξm) η * momF K K' β ν (mZero K K' β ν) (asmP K K' β ν (mZero K K' β ν) ξm) η) +
      (∫ η in Ioi (KN * Real.log (asmP K K' β ν (mZero K K' β ν) ξm)), momQ K K' β ν (mZero K K' β ν) (asmP K K' β ν (mZero K K' β ν) ξm) η * momF K K' β ν (mZero K K' β ν) (asmP K K' β ν (mZero K K' β ν) ξm) η) ≤
      (asmP K K' β ν (mZero K K' β ν) ξm) ^ (-(((20 : ℕ) : ℝ) + 1)) := by
    refine htail.trans (Real.rpow_le_rpow_of_exponent_le hP1 ?_)
    push_cast; norm_num
  have hratio' : |asmP K K' β ν (mZero K K' β ν) ξm / Pstar (mZero K K' β ν).2.2.2.1 - 1| ≤
      10 ^ 28 * (2 * cutZ β ^ 2 / β) := by
    rw [← hPs']
    exact hratio.trans (mul_le_mul_of_nonneg_left Fa.hεβ (by norm_num))
  refine ⟨ha, Pr, Γ, Φ, R, (asmP K K' β ν (mZero K K' β ν) ξm), hPs0, hPE, hPμ, hPF, hPμ0.1, hμE,
    hratio', hla, HΓ, HΦ, HR, ⟨ξm, hξm, hmax, rfl⟩, ?_⟩
  exact pocket_reduction_at (a := (mZero K K' β ν).2.2.2.1) (y := (mZero K K' β ν)) hν1 hν2 hN₀ ha Pr hPE hPμ0.1 hμ1 hPF hPEc hPFc
    hPFb hPstar0 HΓ HΦ hCf00 hzΦ hΦadj hΦP hout' hsc' hmax Fa hPs0 ha64 hPstar hrel hhot hc0
    htail21 hcold hKN0 hL1 hwin hwide hfin

end ThermoBlowup
