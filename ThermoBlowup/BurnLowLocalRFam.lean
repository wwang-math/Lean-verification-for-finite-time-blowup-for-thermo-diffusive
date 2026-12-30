/-
Copyright (c) 2026. All rights reserved.

# Lemma `burnlowv4:scalar`, the `√r` local rows, for the constructed family

The `√r` half of equation `burnlowv4:local` (`burnlowv4_local_Sr_family`): `r = ν⁻¹Ef` is split
as `s₁ + s₂`, `s₁ = √r` on the window `[x(-Z), x(Z))` where `f ≤ 2ϑ ≤ 2(1 + Z)` (the relative
comparison `extcutv4:relative` and `ϑ(η) ≤ 1 + |η|`), so `s₁² ≤ (2(1 + Z)/ν)E`, and `s₂ = √r`
outside it with `r ≤ P^{-28}`: below the window from the cold smallness `E ≤ P^{-30}` and
`f ≤ f(0) = βν ≤ P` (`profile_H1_fuel`), beyond it from the hot reaction tail
`r ≤ P_*^{-40}x^{-2+μ/a}` of `hot_fuel_profile_family` (the window reaches past
`R + 860 log P_*/P_*`). The split local row (`burnlow_local_split_at`) and the Gaussian factor then
give `|(Φ_z√rh)(x(η))| ≤ Ca‖h‖_X` on `|η| ≤ M log P`.
-/
import ThermoBlowup.BurnLowLocalR
import ThermoBlowup.BurnLowLocalFam

open MeasureTheory Set Filter Topology Complex Metric
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup

section BurnLowLocalRArith

/-- `C a⁶ ≤ P` when `a ≤ 3 log P` and `log P ≥ 5040·729·C`. -/
lemma burnlow_a6_arith {a Ps C : ℝ} (hC : 0 ≤ C) (ha0 : 0 ≤ a) (hPs : 0 < Ps)
    (ha3 : a ≤ 3 * Real.log Ps) (hL1 : 1 ≤ Real.log Ps) (hL : 5040 * 729 * C ≤ Real.log Ps) :
    C * a ^ 6 ≤ Ps := by
  set L := Real.log Ps with hLd
  have h7 := Real.pow_div_factorial_le_exp L (by linarith) 7
  norm_num [Nat.factorial] at h7
  rw [hLd, Real.exp_log hPs] at h7
  have h6 : a ^ 6 ≤ (3 * L) ^ 6 := pow_le_pow_left₀ ha0 ha3 6
  have hL0 : 0 ≤ L := by linarith
  have hL6 : 0 ≤ L ^ 6 := by positivity
  calc C * a ^ 6 ≤ C * (3 * L) ^ 6 := mul_le_mul_of_nonneg_left h6 hC
    _ = 729 * C * L ^ 6 := by ring
    _ ≤ (L / 5040) * L ^ 6 := by
        apply mul_le_mul_of_nonneg_right _ hL6
        rw [le_div_iff₀ (by norm_num)]; linarith
    _ = L ^ 7 / 5040 := by ring
    _ ≤ Ps := h7

/-- The final arithmetic of the `√r` local rows (`Λ ≤ 4(Z + 1)`). -/
lemma burnlow_local_final_r {A Ps ν Z KW Crow Cr ε nh X Y Λ : ℝ} (hA1 : 1 ≤ A) (hPs1 : 1 ≤ Ps)
    (hν1 : 1 / 2 ≤ ν) (hZ0 : 0 ≤ Z) (hZ : Z + 1 ≤ (KW + 1) * A) (hCrow0 : 0 ≤ Crow)
    (hCrow : Crow ≤ Cr) (hε0 : 0 ≤ ε) (hε : ε ≤ Ps⁻¹) (hh : 0 ≤ nh) (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y)
    (hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ 4 * (Z + 1))
    (hY : Y ≤ Real.exp 1 * √(2 * Ps) / √(√A))
    (hX : X ≤ 2 * (Real.exp 1 * √(3024 * (Z + 1)) * √(Λ * nh ^ 2 / (ν * Ps))) +
      Crow * (√ε * nh)) :
    Y * X ≤ (8 * Real.exp 1 ^ 2 * √3024 * (KW + 1) + Real.exp 1 * √2 * Cr) * A * nh := by
  have hν0 : 0 < ν := by linarith
  have hPs0 : 0 < Ps := by linarith
  have hA0 : 0 < A := by linarith
  have hsA : 0 < √A := Real.sqrt_pos.mpr hA0
  have hssA : 0 < √(√A) := Real.sqrt_pos.mpr hsA
  have hsA1 : 1 ≤ √A := by rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt hA1
  have hssA1 : 1 ≤ √(√A) := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt hsA1
  have hKW1 : 0 ≤ KW + 1 := by
    by_contra hneg; push Not at hneg; nlinarith
  have hCr0 : 0 ≤ Cr := hCrow0.trans hCrow
  set G := Real.exp 1 * √(2 * Ps) / √(√A) with hG
  have hG0 : 0 ≤ G := by positivity
  have hYX : Y * X ≤ G * X := mul_le_mul_of_nonneg_right hY hX0
  have hνP : 0 < √(ν * Ps) := Real.sqrt_pos.mpr (by positivity)
  have e1 : √(Λ * nh ^ 2 / (ν * Ps)) = √Λ * nh / √(ν * Ps) := by
    rw [Real.sqrt_div' _ (by positivity), Real.sqrt_mul hΛ0, Real.sqrt_sq hh]
  have e2 : √(2 * Ps) = √(2 / ν) * √(ν * Ps) := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp
  have e3 : √(2 / ν) ≤ 2 := by
    have h4 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
    rw [← h4]; exact Real.sqrt_le_sqrt (by rw [div_le_iff₀ hν0]; linarith)
  have e4 : √(3024 * (Z + 1)) * √Λ ≤ √3024 * (2 * (Z + 1)) := by
    rw [Real.sqrt_mul (by norm_num), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    rw [← Real.sqrt_mul (by positivity)]
    calc √((Z + 1) * Λ) ≤ √((2 * (Z + 1)) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 2 * (Z + 1) := Real.sqrt_sq (by positivity)
  have hT1 : G * (2 * (Real.exp 1 * √(3024 * (Z + 1)) * √(Λ * nh ^ 2 / (ν * Ps)))) ≤
      8 * Real.exp 1 ^ 2 * √3024 * (KW + 1) * A * nh := by
    rw [hG, e1, e2]
    have eq : Real.exp 1 * (√(2 / ν) * √(ν * Ps)) / √(√A) *
        (2 * (Real.exp 1 * √(3024 * (Z + 1)) * (√Λ * nh / √(ν * Ps)))) =
        2 * Real.exp 1 ^ 2 * (√(3024 * (Z + 1)) * √Λ) * √(2 / ν) * nh / √(√A) := by
      field_simp
    rw [eq, div_le_iff₀ hssA]
    have h3 : 0 ≤ √(3024 : ℝ) := Real.sqrt_nonneg _
    calc 2 * Real.exp 1 ^ 2 * (√(3024 * (Z + 1)) * √Λ) * √(2 / ν) * nh
        ≤ 2 * Real.exp 1 ^ 2 * (√3024 * (2 * (Z + 1))) * 2 * nh := by gcongr
      _ = 8 * Real.exp 1 ^ 2 * √3024 * (Z + 1) * nh := by ring
      _ ≤ 8 * Real.exp 1 ^ 2 * √3024 * ((KW + 1) * A) * nh := by gcongr
      _ ≤ 8 * Real.exp 1 ^ 2 * √3024 * ((KW + 1) * A) * nh * √(√A) := by
          have : 0 ≤ 8 * Real.exp 1 ^ 2 * √3024 * ((KW + 1) * A) * nh := by positivity
          nlinarith
      _ = 8 * Real.exp 1 ^ 2 * √3024 * (KW + 1) * A * nh * √(√A) := by ring
  have hT2 : G * (Crow * (√ε * nh)) ≤ Real.exp 1 * √2 * Cr * A * nh := by
    have hse : √ε * √Ps ≤ 1 := by
      rw [← Real.sqrt_mul hε0]
      have : ε * Ps ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hε hPs0.le
        rwa [inv_mul_cancel₀ hPs0.ne'] at this
      calc √(ε * Ps) ≤ √1 := Real.sqrt_le_sqrt this
        _ = 1 := Real.sqrt_one
    have e5 : √(2 * Ps) = √2 * √Ps := Real.sqrt_mul (by norm_num) _
    rw [hG, e5]
    have h1 : Real.exp 1 * (√2 * √Ps) / √(√A) ≤ Real.exp 1 * (√2 * √Ps) := by
      rw [div_le_iff₀ hssA]
      have : 0 ≤ Real.exp 1 * (√2 * √Ps) := by positivity
      nlinarith
    calc Real.exp 1 * (√2 * √Ps) / √(√A) * (Crow * (√ε * nh))
        ≤ Real.exp 1 * (√2 * √Ps) * (Crow * (√ε * nh)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = Real.exp 1 * √2 * Crow * nh * (√ε * √Ps) := by ring
      _ ≤ Real.exp 1 * √2 * Crow * nh * 1 := by gcongr
      _ ≤ Real.exp 1 * √2 * Cr * A * nh := by
          have : Real.exp 1 * √2 * Crow * nh ≤ Real.exp 1 * √2 * Cr * nh := by gcongr
          have h2 : Real.exp 1 * √2 * Cr * nh ≤ Real.exp 1 * √2 * Cr * A * nh := by
            have : 0 ≤ Real.exp 1 * √2 * Cr * nh := by positivity
            nlinarith
          linarith
  calc Y * X ≤ G * X := hYX
    _ ≤ G * (2 * (Real.exp 1 * √(3024 * (Z + 1)) * √(Λ * nh ^ 2 / (ν * Ps))) +
          Crow * (√ε * nh)) := mul_le_mul_of_nonneg_left hX hG0
    _ = G * (2 * (Real.exp 1 * √(3024 * (Z + 1)) * √(Λ * nh ^ 2 / (ν * Ps)))) +
          G * (Crow * (√ε * nh)) := by ring
    _ ≤ 8 * Real.exp 1 ^ 2 * √3024 * (KW + 1) * A * nh + Real.exp 1 * √2 * Cr * A * nh :=
        add_le_add hT1 hT2
    _ = _ := by ring

end BurnLowLocalRArith

section BurnLowLocalRFamily

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 32000000 in
/-- **Lemma `burnlowv4:scalar`, equation `burnlowv4:local`, the `√r` rows, for the constructed
family**: for fixed `ν ∈ [1/2, 1)`, `0 < ρ ≤ 1/32` and `M ≥ 0` there is `C` such that for all
large `β`, uniformly on `Γ_ρ = {|z| = ρa}`, every `h ∈ X` and every `|η| ≤ M log P`:
`|(Φ_z√rh)(x(η))| ≤ Ca‖h‖_X`, `r = ν⁻¹F = ν⁻¹Ef`. On the window `f ≤ 2ϑ ≤ 2(1 + Z)`
(`extcutv4:relative`), below it `r ≤ ν⁻¹P^{-30}βν`, beyond it the hot reaction tail
`r ≤ P_*^{-40}` (`hot_fuel_profile_family`). -/
theorem burnlowv4_local_Sr_family (hF : ColdFamily K K') {ν ρ M : ℝ} (hν1 : 1 / 2 ≤ ν)
    (hν2 : ν < 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 32) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile)
        (Φ : ℂ → Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) (Ps : ℝ) (hPs : 0 < Ps),
        P.E = profE K K' β ν (mZero K K' β ν) ∧
        P.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
        (∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        IsResolventOn (commonLin ha hν1 hν2.le P.Vm) (nonEig (commonLin ha hν1 hν2.le P.Vm)) Φ ∧
        (∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν (mZero K K' β ν) ξ ≤
            asmW K K' β ν (mZero K K' β ν) ξm) ∧ Ps = asmP K K' β ν (mZero K K' β ν) ξm) ∧
        ∀ z : ℂ, ‖z‖ = ρ * (mZero K K' β ν).2.2.2.1 →
          ∀ h : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1), ∀ η : ℝ, |η| ≤ M * Real.log Ps →
            ‖ouRep ha (Φ z (((P.Sr (ν := ν) (by linarith)).op :
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) h)) (xof Ps innerC0 η)‖ ≤
              C * (mZero K K' β ν).2.2.2.1 * ‖h‖ := by
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨μ₀, hμ₀d⟩ : ∃ μ₀ : ℝ, μ₀ = (1 - ν) / 400 := ⟨_, rfl⟩
  have hμ₀ : 0 < μ₀ := by rw [hμ₀d]; linarith
  have hμ₀s : μ₀ ≤ (1 - ν) / 400 := hμ₀d.le
  have hμ₀1 : μ₀ ≤ 1 := by rw [hμ₀d]; linarith
  obtain ⟨hΩo, hΩK, hΩ0, hΩs, hΩ1, hΩ2⟩ :=
    lowAnnulus_facts (ρ := 1) (B := 3 / 2) (by norm_num) le_rfl le_rfl
  obtain ⟨β₁, Kc₀, -, hmain⟩ :=
    lowv4_threshold_family hF hν1 hν2 hμ₀ hμ₀s hΩo hΩK hΩ0 hΩs hΩ1 hΩ2
  obtain ⟨A₀, M₀, hA₀, hM₀1, hout⟩ := local_outer (ν := ν) (μ₀ := μ₀) hν0 hμ₀.le
    (Kb := lowAnnulusCl ρ (3 / 2)) (isCompact_lowAnnulusCl ρ (3 / 2))
    (fun b hb => lowAnnulusCl_ne hρ0 hb) (fun b hb => by have := hb.1; linarith)
  obtain ⟨KN, hKN0, hdata⟩ := family_scale_data hF 30 (by norm_num)
  obtain ⟨C₀, hC₀, β₂, hdat⟩ := hdata (KN + M + 1800) (by linarith)
  obtain ⟨CH1, hCH1, βH1, hH1⟩ := profile_H1_fuel hF (M := 10) (by norm_num)
  obtain ⟨βHF, hHF⟩ := hot_fuel_profile_family hF (Astar := 40) (by norm_num)
  obtain ⟨β₃, hfuel⟩ := fuelcommonv4_family_uniform hF
  obtain ⟨β₄, hscale⟩ := asm_scale hF
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = Real.sqrt (12 * resN) := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; exact Real.sqrt_nonneg _
  have hM₀0 : 0 ≤ M₀ := by linarith
  -- the window constant and the thresholds
  obtain ⟨KW, hKW⟩ : ∃ KW : ℝ, KW = KN + M + 1800 := ⟨_, rfl⟩
  have hKW0 : 0 ≤ KW := by rw [hKW]; linarith
  obtain ⟨L₀, hL₀⟩ : ∃ L₀ : ℝ, L₀ = max (max (max 1 (6 * 3000 * (KW + 1) * (2 * M₀ + 23)))
      ((4 * (1 + M₀) + 8) / 6)) (max (5040 * 729 * C₀) 26) := ⟨_, rfl⟩
  obtain ⟨Cr, hCr⟩ : ∃ Cr : ℝ, Cr = (2 * C₁ + 19 * (1 + C₁)) * (1 + 1 / ρ) := ⟨_, rfl⟩
  have hCr0 : 0 ≤ Cr := by rw [hCr]; positivity
  obtain ⟨C, hCd⟩ : ∃ C : ℝ, C = 8 * Real.exp 1 ^ 2 * √3024 * (KW + 1) +
      Real.exp 1 * √2 * Cr := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hCd]; positivity
  refine ⟨C, hC0, max (max (max (max β₁ β₂) (max β₃ β₄)) (max βH1 βHF))
    (Real.exp (max L₀ A₀)), fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨⟨hβ₁, hβ₂⟩, hβ₃, hβ₄⟩, hβH1, hβHF⟩, hβe⟩ := hβ
  have hβ0 : 0 < β := lt_of_lt_of_le (Real.exp_pos _) hβe
  have hlogβ : max L₀ A₀ ≤ Real.log β := by
    rw [Real.le_log_iff_exp_le hβ0]; exact hβe
  simp only [max_le_iff] at hlogβ
  obtain ⟨hlL, hlA⟩ := hlogβ
  obtain ⟨ha, Pr, Γ, Φ, -, hPE, hPμ, hPμ0, hPF, hPEc, -, -, -, HΦ, -, -⟩ := hmain β hβ₁
  obtain ⟨ξm, hξm, hmax, hbox, hGt, Fa, hPs0, hβP, h5e4, hla, ha3, hPstar, hrel, hhot, -, -,
    hcold⟩ := hdat β hβ₂ ν hνI
  obtain ⟨ξ1, hξ1, hmax1, hf0, hβν, hcoldf⟩ := hH1 β hβH1 ν hνI _ hbox hGt
  obtain ⟨hμa0, hμa1, hhotR⟩ := hHF β hβHF ν hνI
  obtain ⟨ha', hEm, KEf, hEK, hcn, H, -, hPf, -⟩ := hfuel β hβ₃ ν hνI
  obtain ⟨-, ξm', hξm', hmax', -, hratio⟩ := hscale β hβ₄ ν hνI _ hbox hGt
  -- the scale `P ≤ 2P_*`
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
  have hPup : asmP K K' β ν (mZero K K' β ν) ξm ≤ 2 * Pstar (mZero K K' β ν).2.2.2.1 := by
    rw [hPs'] at hratio
    have hPb := Fa.Pb_pos
    have := (abs_le.mp (hratio.trans hεs)).2
    rw [div_sub_one hPb.ne', div_le_iff₀ hPb] at this
    linarith
  set Ps := asmP K K' β ν (mZero K K' β ν) ξm with hPsd
  have ha400 : 400 ≤ (mZero K K' β ν).2.2.2.1 := by linarith
  have ha1 : 1 ≤ (mZero K K' β ν).2.2.2.1 := by linarith
  have hlogPs : Real.log β ≤ Real.log Ps := Real.log_le_log hβ0 hβP
  set L := Real.log Ps with hLd
  have hL1 : 1 ≤ L := by
    have : 1 ≤ L₀ := by
      rw [hL₀]; exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
    linarith
  have hLp : 6 * 3000 * (KW + 1) * (2 * M₀ + 23) ≤ L := by
    have : 6 * 3000 * (KW + 1) * (2 * M₀ + 23) ≤ L₀ := by
      rw [hL₀]; exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
    linarith
  have hLe : 4 * (1 + M₀) + 8 ≤ 6 * L := by
    have : (4 * (1 + M₀) + 8) / 6 ≤ L₀ := by
      rw [hL₀]; exact (le_max_right _ _).trans (le_max_left _ _)
    linarith
  have hLC : 5040 * 729 * C₀ ≤ L := by
    have : 5040 * 729 * C₀ ≤ L₀ := by
      rw [hL₀]; exact (le_max_left _ _).trans (le_max_right _ _)
    linarith
  have hL26 : 26 ≤ L := by
    have : (26 : ℝ) ≤ L₀ := by
      rw [hL₀]; exact (le_max_right _ _).trans (le_max_right _ _)
    linarith
  have hPsL : Ps = Real.exp L := (Real.exp_log hPs0).symm
  have hLa : L ≤ (mZero K K' β ν).2.2.2.1 := log_le_a_of_Pstar ha400 hPs0 hPup
  have haA : A₀ ≤ (mZero K K' β ν).2.2.2.1 := by linarith
  -- the window `Z = K_W log P`
  set Z := KW * L with hZd
  have hpoly := burnlow_poly_arith hKW0 hM₀0 hL1 hLp
  rw [← hPsL] at hpoly
  have hZ1 : 0 ≤ Z := by positivity
  have hbig : 3000 * (Z + 1) * (2 * M₀ + 7 * (mZero K K' β ν).2.2.2.1 + 2) ≤ Ps := by
    refine le_trans ?_ hpoly
    have : 7 * (mZero K K' β ν).2.2.2.1 ≤ 21 * L := by linarith
    gcongr
  have hZ23 : 23 ≤ Z := by
    have : 30 ≤ KW := by rw [hKW]; linarith
    nlinarith
  have hPs1 : 1 ≤ Ps := le_trans (by nlinarith) hbig
  have hc₀ := innerC0_bounds
  have hc₀2 : |innerC0| ≤ 2 := abs_le.mpr ⟨by linarith [hc₀.1], by linarith [hc₀.2]⟩
  have hZP : Z + 3 + |innerC0| ≤ Ps / 2 := by nlinarith
  have haZ : 2 * (mZero K K' β ν).2.2.2.1 * (Z + 1) ≤ Ps := by nlinarith
  have hwin : 3 * (mZero K K' β ν).2.2.2.1 * (Z + 1 + 2) ≤ Ps := by nlinarith
  -- the window facts in the form of `burnlow_local_SE_at`
  have hhot' : ∀ η ∈ Icc 0 Ps, 1 / 9 ≤ Pr.E (xof Ps innerC0 η) / (ν * Ps ^ 2) := by
    intro η hη
    have hx : 0 ≤ xof Ps innerC0 η := by
      unfold xof
      have : -(1 : ℝ) ≤ (η - innerC0) / Ps := by
        rw [le_div_iff₀ hPs0]; linarith [hη.1, hc₀.2]
      linarith
    rw [hPE, profE_xof hx]; exact hhot η hη
  have hcold' : ∀ x ∈ Icc 0 (xof Ps innerC0 (-Z)), Pr.E x ≤ Ps ^ (-(30 : ℝ)) := by
    intro x hx
    rw [hPE]
    unfold profE
    rw [max_eq_left hx.1]
    refine hcold x ⟨hx.1, hx.2.trans ?_⟩
    unfold xof
    have : KN * L ≤ Z := by rw [hZd]; nlinarith
    have := div_le_div_of_nonneg_right (show -Z - innerC0 ≤ -(KN * L) - innerC0 by linarith)
      hPs0.le
    linarith
  have hεA := burnlow_eps_arith (by linarith) hPs0 ha3 hM₀0 hLe
  refine ⟨ha, Pr, Φ, Ps, hPs0, hPE, hPμ, hPF, HΦ, ⟨ξm, hξm, hmax, rfl⟩,
    fun z hz h η hη => ?_⟩
  -- the point `z`
  have hzpos : 0 < ‖z‖ := by rw [hz]; positivity
  have hz0 : z ≠ 0 := norm_pos_iff.mp hzpos
  have hzs : ‖z‖ ≤ (mZero K K' β ν).2.2.2.1 / 32 := by rw [hz]; nlinarith
  have hzre := (abs_le.mp (Complex.abs_re_le_norm z)).1
  have hz16 : -((mZero K K' β ν).2.2.2.1 / 16) ≤ z.re := by linarith
  have hVm : Pr.Vm.f = fun x => mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 -
      profE K K' β ν (mZero K K' β ν) x := by
    funext x
    show Pr.μ - Pr.E x = _
    rw [hPE, hPμ]
  have hzΦ : z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) :=
    mem_nonEig_commonLin ha hν1 hν2.le H Pr.Vm hVm hz16 hz0
  have hΦeq := fuel_resolvent_eq H Pr.Vm hVm HΦ hzΦ hz0 hz16
  have hμ0 : 0 ≤ Pr.μ := hPμ0.1
  have hμ1 : Pr.μ ≤ 1 := hPμ0.2.trans hμ₀1
  -- the free cold data at `b = z/(2a)`
  set b := z / (2 * ((mZero K K' β ν).2.2.2.1 : ℂ)) with hbd
  have ha0c : ((mZero K K' β ν).2.2.2.1 : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (mZero K K' β ν).2.2.2.1 ≠ 0)
  have hbz : 2 * ((mZero K K' β ν).2.2.2.1 : ℂ) * b = z := by rw [hbd]; field_simp
  have hbn : ‖b‖ = ρ / 2 := by
    rw [hbd, norm_div, hz, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith),
      Complex.norm_ofNat]
    field_simp
  have hb : b ∈ lowAnnulusCl ρ (3 / 2) := by
    refine ⟨?_, by rw [hbn]; linarith, by rw [hbn]; linarith⟩
    have := (abs_le.mp (Complex.abs_re_le_norm b)).1
    rw [hbn] at this; linarith
  obtain ⟨hV, -⟩ := hout (mZero K K' β ν).2.2.2.1 haA b hb Pr.μ ⟨hμ0, hPμ0.2⟩
  have hxc : 1 / 2 ≤ xof Ps innerC0 (-(Z + 1)) := by
    unfold xof
    have : -(1 / 2 : ℝ) ≤ (-(Z + 1) - innerC0) / Ps := by
      rw [le_div_iff₀ hPs0]; linarith [le_abs_self innerC0]
    linarith
  obtain ⟨hser0, -, hev0, -⟩ := hV _ hxc
  have hzb : (2 * ((mZero K K' β ν).2.2.2.1 : ℂ) * b - (mZero K K' β ν).2.2.2.1 - Pr.μ) = z - Pr.μ - (mZero K K' β ν).2.2.2.1 := by rw [hbz]; ring
  rw [hzb] at hser0 hev0
  -- the global fuel rows
  set Crow := (2 * C₁ + 19 * (1 + C₁)) * (1 / Real.sqrt (Real.sqrt ((mZero K K' β ν).2.2.2.1 ^ 3)) +
    Real.sqrt (Real.sqrt (mZero K K' β ν).2.2.2.1) / ‖z‖) with hCrowd
  have hCrow0 : 0 ≤ Crow := by rw [hCrowd]; positivity
  have hPf' : ‖commonProj (nullH ha' hνI.1 hνI.2 hcn) (hcn.toH ha')‖ ≤ C₁ := by
    rw [hC₁]; exact hPf
  have hr : ‖ContinuousLinearMap.id ℂ (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) -
      commonProj (nullH ha' hνI.1 hνI.2 hcn) (hcn.toH ha')‖ ≤ 1 + C₁ :=
    (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le hPf')
  have hrow : ∀ g : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1), ∀ η ∈ Icc (-(Z + 1)) (Z + 1),
      ‖conjRep ha (Φ z g) (xof Ps innerC0 η)‖ ≤ Crow * ‖g‖ := by
    intro g η hη
    have hx0 : 0 ≤ xof Ps innerC0 η := by
      have := hxc.trans (show xof Ps innerC0 (-(Z + 1)) ≤ xof Ps innerC0 η by
        unfold xof
        have := div_le_div_of_nonneg_right (show -(Z + 1) - innerC0 ≤ η - innerC0 by
          linarith [hη.1]) hPs0.le
        linarith)
      linarith
    obtain ⟨k₁, k₂, hk₁, hk₂, hkg⟩ := H.fuel_kernel_row hz0 hz16 hx0
    have hf := fuel_row_arith ha hzpos hC₁0 (by linarith : (0 : ℝ) ≤ 1 + C₁) (norm_nonneg k₁)
      (norm_nonneg k₂) (hk₁.trans (by gcongr)) (hk₂.trans (by gcongr))
    have e : conjRep ha (Φ z g) (xof Ps innerC0 η) = inner ℂ (k₁ + k₂) g := by
      rw [hΦeq, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
      exact hkg g
    rw [e]
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (norm_add_le k₁ k₂).trans hf
  -- the conjugated local row on the window
  have hηw : η ∈ Icc (-(Z + 1)) (Z + 1) := by
    have h1 : M * L ≤ Z := by rw [hZd]; nlinarith
    exact ⟨by linarith [neg_abs_le η], by linarith [le_abs_self η]⟩
  -- the reaction on the window, below it and beyond it
  set x₁ := xof Ps innerC0 (-Z) with hx₁d
  set x₂ := xof Ps innerC0 Z with hx₂d
  have hx₁0 : 0 ≤ x₁ := by
    simp only [hx₁d, xof]
    have : -(1 : ℝ) ≤ (-Z - innerC0) / Ps := by
      rw [le_div_iff₀ hPs0]; linarith [le_abs_self innerC0]
    linarith
  have hx₂1 : 1 ≤ x₂ := by
    simp only [hx₂d, xof]
    have : 0 ≤ (Z - innerC0) / Ps := div_nonneg (by linarith [le_abs_self innerC0]) hPs0.le
    linarith
  have hFx : ∀ x, 0 ≤ x → Pr.F x = Pr.E x * asmF K K' β ν (mZero K K' β ν) x := by
    intro x hx; rw [hPF x, hPE, max_eq_left hx]
  have ha6 : C₀ * (mZero K K' β ν).2.2.2.1 ^ 6 ≤ Ps := burnlow_a6_arith hC₀.le (by linarith) hPs0 ha3 hL1 hLC
  set Λ := 2 * (1 + Z) / ν with hΛd
  have hΛ0 : 0 ≤ Λ := by positivity
  have hΛ4 : Λ ≤ 4 * (Z + 1) := by
    rw [hΛd, div_le_iff₀ hν0]; nlinarith
  have hFJ : ∀ x, x₁ ≤ x → x < x₂ → ν⁻¹ * Pr.F x ≤ Λ * Pr.E x := by
    intro x hx1 hx2
    have hx0 : 0 ≤ x := hx₁0.trans hx1
    set ηx := innerC0 + Ps * (x - 1) with hηxd
    have hxη : xof Ps innerC0 ηx = x := by
      simp only [hηxd, xof]; field_simp; ring
    have hηx : |ηx| ≤ Z := by
      have h1 : -Z ≤ ηx := by
        have : x₁ ≤ xof Ps innerC0 ηx := by rw [hxη]; exact hx1
        simp only [hx₁d, xof] at this
        have := (div_le_div_iff_of_pos_right hPs0).mp (by linarith : (-Z - innerC0) / Ps ≤ (ηx - innerC0) / Ps)
        linarith
      have h2 : ηx ≤ Z := by
        have : xof Ps innerC0 ηx ≤ x₂ := by rw [hxη]; exact hx2.le
        simp only [hx₂d, xof] at this
        have := (div_le_div_iff_of_pos_right hPs0).mp (by linarith : (ηx - innerC0) / Ps ≤ (Z - innerC0) / Ps)
        linarith
      exact abs_le.mpr ⟨h1, h2⟩
    have hrelx := (hrel ηx (le_trans hηx (le_of_eq (by rw [hZd, hKW])))).2
    have hθ := innerTheta_pos ηx
    have hmom : momF K K' β ν (mZero K K' β ν) Ps ηx = asmF K K' β ν (mZero K K' β ν) x := by
      rw [← hxη]; rfl
    have hfle : asmF K K' β ν (mZero K K' β ν) x ≤ 2 * (1 + Z) := by
      have h1 : C₀ * (mZero K K' β ν).2.2.2.1 ^ 6 / Ps ≤ 1 := by rw [div_le_one hPs0]; exact ha6
      have h2 := (abs_le.mp (hrelx.trans h1)).2
      rw [div_sub_one hθ.ne', div_le_one hθ] at h2
      rw [← hmom]
      have h3 := innerTheta_le_one_add_abs ηx
      linarith
    rw [hFx x hx0]
    have hE0 := Pr.hE0 x
    have hf0' : 0 ≤ asmF K K' β ν (mZero K K' β ν) x := (Fa.fpos x hx0).le
    rw [hΛd]
    calc ν⁻¹ * (Pr.E x * asmF K K' β ν (mZero K K' β ν) x)
        ≤ ν⁻¹ * (Pr.E x * (2 * (1 + Z))) := by gcongr
      _ = 2 * (1 + Z) / ν * Pr.E x := by field_simp
  -- the tails
  have hPs2 : 2 ≤ Ps := by nlinarith
  have hξ1P : asmP K K' β ν (mZero K K' β ν) ξ1 = Ps := by
    have h1 := hmax ξ1 hξ1
    have h2 := hmax1 ξm hξm
    simp only [hPsd, asmP]
    rw [le_antisymm h1 h2]
  rw [hξ1P] at hβν hcoldf
  have hcoldF : ∀ x, 0 ≤ x → x < x₁ → ν⁻¹ * Pr.F x ≤ Ps ^ (-(28 : ℝ)) := by
    intro x hx0 hx1
    have hxr : x ∈ Icc 0 (1 + (-(10 * Real.log Ps) - innerC0) / Ps) := by
      refine ⟨hx0, hx1.le.trans ?_⟩
      simp only [hx₁d, xof]
      have : 10 * L ≤ Z := by rw [hZd]; nlinarith
      have := div_le_div_of_nonneg_right (show -Z - innerC0 ≤ -(10 * Real.log Ps) - innerC0 by
        rw [← hLd]; linarith) hPs0.le
      linarith
    obtain ⟨-, -, -, hfx⟩ := hcoldf x hxr
    have hEx := hcold' x ⟨hx0, hx1.le⟩
    rw [hFx x hx0, hf0] at *
    have hE0 := Pr.hE0 x
    have hfx' : asmF K K' β ν (mZero K K' β ν) x ≤ β * ν := by rw [← hf0]; exact hfx
    have hP30 : Ps ^ (-(30 : ℝ)) = Ps ^ (-(28 : ℝ)) / Ps ^ (2 : ℝ) := by
      rw [← Real.rpow_sub hPs0]; norm_num
    have hP2 : Ps ^ (2 : ℝ) = Ps ^ 2 := by norm_cast
    have hf0'' : 0 ≤ asmF K K' β ν (mZero K K' β ν) x := (Fa.fpos x hx0).le
    have h28 : 0 ≤ Ps ^ (-(28 : ℝ)) := Real.rpow_nonneg hPs0.le _
    calc ν⁻¹ * (Pr.E x * asmF K K' β ν (mZero K K' β ν) x)
        ≤ ν⁻¹ * (Ps ^ (-(30 : ℝ)) * (β * ν)) := by gcongr
      _ = Ps ^ (-(28 : ℝ)) * (β / Ps ^ 2) := by rw [hP30, hP2]; field_simp
      _ ≤ Ps ^ (-(28 : ℝ)) * 1 := by
          gcongr
          rw [div_le_one (by positivity)]; nlinarith
      _ = Ps ^ (-(28 : ℝ)) := mul_one _
  have hPstar1 : 1 ≤ Pstar (mZero K K' β ν).2.2.2.1 := by
    obtain ⟨h1, -⟩ := Pstar_bounds ha1
    have : 1 ≤ √(mZero K K' β ν).2.2.2.1 := by
      rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt ha1
    nlinarith [Real.one_le_exp (show (0 : ℝ) ≤ (mZero K K' β ν).2.2.2.1 / 2 by linarith)]
  have hlogPstar : Real.log (Pstar (mZero K K' β ν).2.2.2.1) ≤ L + 1 := by
    rw [hLd, ← Real.log_exp 1, ← Real.log_mul hPs0.ne' (Real.exp_pos 1).ne']
    refine Real.log_le_log (by linarith) ?_
    have := Real.exp_one_gt_d9
    nlinarith
  have hthr : aR β (mZero K K' β ν) + 20 * (40 + 3) * Real.log (Pstar (famA K K' ν β)) /
      Pstar (famA K K' ν β) ≤ x₂ := by
    show 1 + (cutZ β - innerC0) / Pstar (mZero K K' β ν).2.2.2.1 + 20 * (40 + 3) * Real.log (Pstar (mZero K K' β ν).2.2.2.1) / Pstar (mZero K K' β ν).2.2.2.1 ≤ x₂
    simp only [hx₂d, xof]
    have hlP0 : 0 ≤ Real.log (Pstar (mZero K K' β ν).2.2.2.1) := Real.log_nonneg hPstar1
    have hcz6 : cutZ β ≤ 6 * L := by unfold cutZ; linarith
    have hN0 : 0 ≤ cutZ β - innerC0 + 860 * Real.log (Pstar (mZero K K' β ν).2.2.2.1) := by
      have : 0 ≤ cutZ β := by linarith
      linarith [hc₀.2]
    have hPs_le : Ps ≤ 2 * Pstar (mZero K K' β ν).2.2.2.1 := hPup
    have e : (cutZ β - innerC0) / Pstar (mZero K K' β ν).2.2.2.1 + 20 * (40 + 3) * Real.log (Pstar (mZero K K' β ν).2.2.2.1) / Pstar (mZero K K' β ν).2.2.2.1 =
        (cutZ β - innerC0 + 860 * Real.log (Pstar (mZero K K' β ν).2.2.2.1)) / Pstar (mZero K K' β ν).2.2.2.1 := by ring
    rw [add_assoc, e]
    have h1 : (cutZ β - innerC0 + 860 * Real.log (Pstar (mZero K K' β ν).2.2.2.1)) / Pstar (mZero K K' β ν).2.2.2.1 ≤
        2 * (cutZ β - innerC0 + 860 * Real.log (Pstar (mZero K K' β ν).2.2.2.1)) / Ps := by
      rw [div_le_div_iff₀ (by linarith) hPs0]; nlinarith
    have h2 : 2 * (cutZ β - innerC0 + 860 * Real.log (Pstar (mZero K K' β ν).2.2.2.1)) ≤ Z - innerC0 := by
      rw [hZd, hKW]; nlinarith [hc₀.1, hc₀.2]
    have h3 := div_le_div_of_nonneg_right h2 hPs0.le
    linarith
  have hhotF : ∀ x, x₂ ≤ x → ν⁻¹ * Pr.F x ≤ Ps ^ (-(28 : ℝ)) := by
    intro x hx
    have hx1 : 1 ≤ x := hx₂1.trans hx
    obtain ⟨-, -, -, -, -, hR, -⟩ := hhotR x (hthr.trans hx)
    have hr : ν⁻¹ * Pr.F x = profR K K' ν β x := by
      rw [hFx x (by linarith), hPE]; unfold profR profE; rw [max_eq_left (by linarith)]; ring
    rw [hr]
    refine hR.trans ?_
    have hxp : x ^ (-2 + famMu K K' ν β / famA K K' ν β) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
    have hP40 : Pstar (famA K K' ν β) ^ (-(40 : ℝ)) ≤ Ps ^ (-(28 : ℝ)) := by
      show Pstar (mZero K K' β ν).2.2.2.1 ^ (-(40 : ℝ)) ≤ Ps ^ (-(28 : ℝ))
      rw [Real.rpow_def_of_pos (by linarith), Real.rpow_def_of_pos hPs0]
      apply Real.exp_le_exp.mpr
      have h1 : Real.log Ps ≤ Real.log (Pstar (mZero K K' β ν).2.2.2.1) + Real.log 2 := by
        rw [← Real.log_mul (by linarith) (by norm_num)]
        exact Real.log_le_log hPs0 (by linarith)
      have h2 : Real.log 2 < 1 := by
        have := Real.log_two_lt_d9; linarith
      rw [← hLd] at h1 ⊢; nlinarith
    have h40 : 0 ≤ Pstar (famA K K' ν β) ^ (-(40 : ℝ)) := Real.rpow_nonneg (by
      show (0 : ℝ) ≤ Pstar (mZero K K' β ν).2.2.2.1; linarith) _
    calc Pstar (famA K K' ν β) ^ (-(40 : ℝ)) * x ^ (-2 + famMu K K' ν β / famA K K' ν β)
        ≤ Pstar (famA K K' ν β) ^ (-(40 : ℝ)) * 1 := mul_le_mul_of_nonneg_left hxp h40
      _ ≤ Ps ^ (-(28 : ℝ)) := by rw [mul_one]; exact hP40
  -- the two multipliers
  set Sr := Pr.Sr (ν := ν) (by linarith) with hSrd
  have hSrb : ∀ x, |√(ν⁻¹ * Pr.F x)| ≤ √(ν⁻¹ * Pr.KF) := Sr.bound
  set s₁ : Mult := ⟨Set.indicator (Ico x₁ x₂) (fun x => √(ν⁻¹ * Pr.F x)),
    Sr.meas.indicator measurableSet_Ico, √(ν⁻¹ * Pr.KF), Real.sqrt_nonneg _, fun x => by
      by_cases hx : x ∈ Ico x₁ x₂
      · rw [Set.indicator_of_mem hx]; exact hSrb x
      · rw [Set.indicator_of_notMem hx, abs_zero]; exact Real.sqrt_nonneg _⟩ with hs₁d
  set s₂ : Mult := ⟨Set.indicator (Ico 0 x₁ ∪ Ici x₂) (fun x => √(ν⁻¹ * Pr.F x)),
    Sr.meas.indicator (measurableSet_Ico.union measurableSet_Ici), √(Ps ^ (-(28 : ℝ))),
    Real.sqrt_nonneg _, fun x => by
      by_cases hx : x ∈ Ico 0 x₁ ∪ Ici x₂
      · rw [Set.indicator_of_mem hx, abs_of_nonneg (Real.sqrt_nonneg _)]
        refine Real.sqrt_le_sqrt ?_
        rcases hx with hx | hx
        · exact hcoldF x hx.1 hx.2
        · exact hhotF x hx
      · rw [Set.indicator_of_notMem hx, abs_zero]; exact Real.sqrt_nonneg _⟩ with hs₂d
  have hS : ∀ x, 0 < x → Sr.f x = s₁.f x + s₂.f x := by
    intro x hx
    show √(ν⁻¹ * Pr.F x) = Set.indicator (Ico x₁ x₂) (fun x => √(ν⁻¹ * Pr.F x)) x +
      Set.indicator (Ico 0 x₁ ∪ Ici x₂) (fun x => √(ν⁻¹ * Pr.F x)) x
    by_cases h1 : x₁ ≤ x
    · by_cases h2 : x < x₂
      · rw [Set.indicator_of_mem (show x ∈ Ico x₁ x₂ from ⟨h1, h2⟩),
          Set.indicator_of_notMem (fun h' : x ∈ Ico 0 x₁ ∪ Ici x₂ => by
            rcases h' with h' | h'
            · exact absurd h'.2 (not_lt.mpr h1)
            · exact absurd (mem_Ici.mp h') (not_le.mpr h2)), add_zero]
      · rw [Set.indicator_of_notMem (fun h' : x ∈ Ico x₁ x₂ => h2 h'.2),
          Set.indicator_of_mem (show x ∈ Ico 0 x₁ ∪ Ici x₂ from Or.inr (not_lt.mp h2)), zero_add]
    · rw [Set.indicator_of_notMem (fun h' : x ∈ Ico x₁ x₂ => h1 h'.1),
        Set.indicator_of_mem (show x ∈ Ico 0 x₁ ∪ Ici x₂ from Or.inl ⟨hx.le, not_le.mp h1⟩),
        zero_add]
  have hs₁0 : ∀ x, x < xof Ps innerC0 (-Z) → s₁.f x = 0 := fun x hx => by
    show Set.indicator (Ico x₁ x₂) (fun x => √(ν⁻¹ * Pr.F x)) x = 0
    exact Set.indicator_of_notMem (fun h' : x ∈ Ico x₁ x₂ => absurd h'.1 (not_le.mpr hx)) _
  have hs₁E : ∀ x, xof Ps innerC0 (-Z) ≤ x → s₁.f x ^ 2 ≤ Λ * Pr.E x := fun x hx => by
    show (Set.indicator (Ico x₁ x₂) (fun x => √(ν⁻¹ * Pr.F x)) x) ^ 2 ≤ _
    by_cases h2 : x < x₂
    · rw [Set.indicator_of_mem (show x ∈ Ico x₁ x₂ from ⟨hx, h2⟩),
        Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hν0.le) (Pr.hF0 x))]
      exact hFJ x hx h2
    · rw [Set.indicator_of_notMem (fun h' : x ∈ Ico x₁ x₂ => h2 h'.2)]
      have := Pr.hE0 x
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
  have hloc := GreenIdent.burnlow_local_split_at Pr ha ha400 hν1 hν2.le hμ0 hμ1 hPEc HΦ hzΦ hzs
    hPs0 hZ23 hZP haZ hhot' (by positivity) hcold' hM₀0 hser0 hev0 hεA hbig hCrow0 hrow
    Sr s₁ s₂ hS hΛ0 hs₁0 hs₁E h hηw
  -- the physical value
  have hηZ : |η| ≤ Z + 1 := abs_le.mpr ⟨by linarith [hηw.1], hηw.2⟩
  have hg := gauss_window_le ha400 hPs0 hPstar hc₀2 hηZ hwin
  rw [norm_ouRep_eq_conj ha]
  have hA1 : 1 ≤ (mZero K K' β ν).2.2.2.1 := by linarith
  have hsA : √(mZero K K' β ν).2.2.2.1 ≤ (mZero K K' β ν).2.2.2.1 := by
    calc √(mZero K K' β ν).2.2.2.1 ≤ √((mZero K K' β ν).2.2.2.1 * (mZero K K' β ν).2.2.2.1) := Real.sqrt_le_sqrt (by nlinarith)
      _ = (mZero K K' β ν).2.2.2.1 := Real.sqrt_mul_self (by linarith)
  have hssA : √(√(mZero K K' β ν).2.2.2.1) ≤ (mZero K K' β ν).2.2.2.1 := (Real.sqrt_le_sqrt hsA).trans hsA
  have hCrow : Crow ≤ Cr := by
    rw [hCrowd, hCr]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · have h1 : 1 ≤ (mZero K K' β ν).2.2.2.1 ^ 3 := one_le_pow₀ hA1
      have h2 : 1 ≤ √((mZero K K' β ν).2.2.2.1 ^ 3) := by
        rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt h1
      have h3 : 1 ≤ √(√((mZero K K' β ν).2.2.2.1 ^ 3)) := by
        rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt h2
      rw [div_le_one (by linarith)]; exact h3
    · rw [hz, div_le_div_iff₀ (by positivity) hρ0]
      nlinarith
  have hε0 : (0 : ℝ) ≤ Ps ^ (-(28 : ℝ)) := Real.rpow_nonneg hPs0.le _
  have hε : Ps ^ (-(28 : ℝ)) ≤ Ps⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hPs1 (by norm_num)
  have hZK : Z + 1 ≤ (KW + 1) * (mZero K K' β ν).2.2.2.1 := by rw [hZd]; nlinarith
  have hfin := burnlow_local_final_r hA1 hPs1 hν1 hZ1 hZK hCrow0 hCrow hε0 hε (norm_nonneg h)
    (norm_nonneg _) (Real.exp_pos _).le hΛ0 hΛ4 hg hloc
  rw [hCd]
  exact hfin

end BurnLowLocalRFamily

end ThermoBlowup
