/-
Copyright (c) 2026. All rights reserved.

# The localized fuel columns for the constructed family (Lemma `centralprojv4:fuelcolumn`)

On the pocket annulus `𝒜₀`, the block hypotheses of the reduction (with `M = 8`), the sharp cold
reaction bound `E ≤ P^{-126} ≤ e^{-42a}` on the cold interval, the cold Kummer data at the cut
(`pocket_cut_kummer`, at `s_c = a x_c²/(2ν)`), the fuel constant `D ≤ 1` (from the finite error
budget) and the tail mass of the profile give, through `column_core`, `‖Φ_z√r‖ ≤ 7(W + 1) + C_f` and
`‖⟨h₁, Φ_z√r·⟩‖ ≤ (221(W + 1)(a + 1)⁴ + C_f)/P` with `W = 6(1 + Z)√C_ρ` (`pocket_column_at`).
-/
import ThermoBlowup.RedPocketAssembly
import ThermoBlowup.CPColumnCore

open MeasureTheory Set Filter Topology Complex Metric Real
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup

lemma fuelD_le_blockErrG {a ν μ P c₀ Z δ M Qinf ch εE : ℝ} {z : ℂ} {E F : ℝ → ℝ} {L₁ Cc : ℝ}
    (B : BlockHyp a ν μ P c₀ Z δ M Qinf ch εE z E F) (hL₁ : 0 ≤ L₁) (hCc : 0 ≤ Cc) :
    2 * Real.sqrt (2 * Z) * fuelD a P c₀ Z δ M Qinf ch εE ≤
      blockErrG a P c₀ Z δ M Qinf ch εE L₁ Cc := by
  have hD := fuelD_nonneg B
  have := B.hZ0; have := B.hP0; have := B.ha0; have := B.hεE; have := B.hM; have := B.hδ0
  have := Crho_nonneg
  have ha1 : 0 < a - 3 / 2 := by linarith [B.ha]
  have hMa : 0 ≤ M + a := by linarith
  have hs : 0 ≤ 9 * a * Z / (2 * P) + δ := by positivity
  simp only [blockErrG]
  set D := fuelD a P c₀ Z δ M Qinf ch εE
  set s := 9 * a * Z / (2 * P) + δ
  set W := 6 * (1 + Z) * Real.sqrt Crho
  have hW : 0 ≤ W := by positivity
  have t1 : 0 ≤ 9 * s * Crho := by positivity
  have t2 : 0 ≤ L₁ * (W + D) * 3 +
    Cc * ((D + 2 * (2 + Z) * Real.exp (-(Z / 2)) * Real.sqrt Cvv + s * Real.sqrt Cvv) * 3 +
      Real.sqrt Cvv * (6 * (M + a) * Z / P + δ)) := by positivity
  have t3 : 0 ≤ 5 * M * Real.sqrt P * (2 * Real.exp a * εE) * (W + D) := by positivity
  have t4 : 0 ≤ M * εE * P ^ 3 := by positivity
  have t5 : 0 ≤ 41 * M * a ^ 2 * (39 * Z * (W + D) / Real.sqrt P +
    48 / (a - 3 / 2) * Real.sqrt P * (2 * (3 * Real.sqrt Cplus + 2) * Real.exp (-(Z / 3)) *
      Real.sqrt (2 * Z) + D)) := by positivity
  linarith

section PocketColumnAt

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 16000000 in
/-- **The localized fuel columns at one parameter of the pocket annulus** (Lemma
`centralprojv4:fuelcolumn` for the constructed family). -/
theorem pocket_column_at {β ν N₀ a : ℝ} {y : V5} (hν1 : 1 / 2 ≤ ν)
    (hν2 : ν < 1) (ha : 0 < a) (Pr : CoupledProfile)
    (hPE : Pr.E = profE K K' β ν y) (hPμ0 : 0 ≤ Pr.μ) (hPμ1 : Pr.μ ≤ 1)
    (hPF : ∀ x, Pr.F x = profE K K' β ν y x * asmF K K' β ν y (max x 0))
    (hPEc : Continuous Pr.E) (hPFc : Continuous Pr.F)
    (hPstar0 : 0 ≤ Pstar a)
    {Φ : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)}
    (HΦ : IsResolventOn (commonLin ha hν1 hν2.le Pr.Vm) (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) Φ)
    {Cf0 : ℝ} (hCf00 : 0 ≤ Cf0) {ξm KN C : ℝ}
    (hzΦ : ∀ z : ℂ, -(a / 16) ≤ z.re → z ≠ 0 →
      z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm))
    (hΦadj : ∀ z : ℂ, z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) → z ≠ 0 →
      -(a / 16) ≤ z.re → a ^ 2 / asmP K K' β ν y ξm ≤ ‖z‖ →
      ∀ g, ContinuousLinearMap.adjoint (Φ z) g ∈ formDomain ha ∧
        ∀ t, 0 ≤ t → ‖conjRep ha (ContinuousLinearMap.adjoint (Φ z) g) t‖ ≤
          Cf0 * asmP K K' β ν y ξm ^ 4 * ‖g‖)
    (hout : ∀ b : ℂ, N₀ ≤ ‖b‖ * kumG (a / 2) →
      ‖b‖ * kumG (a / 2) ≤ a ^ 2 / (1 - ν) →
      ‖b‖ ≤ 1 / 8064 ∧
      (∀ x, |x - 1| ≤ 1 / a ^ 2 →
        serSol ν a 0 (2 * a * b - a - Pr.μ) x ≠ 0 ∧
        serSol 1 a 0 (2 * a * b - a) x ≠ 0 ∧
        ‖evenV ν a (2 * a * b - a - Pr.μ) x‖ ≤ 8) ∧
      ∃ gm gm1 gm2 : ℝ → ℂ, (∀ x, HasDerivAt gm (gm1 x) x) ∧ (∀ x, HasDerivAt gm1 (gm2 x) x) ∧
        (∀ x, 1 / 2 ≤ x → gm2 x + ((a * x : ℝ) : ℂ) * gm1 x =
          (2 * a * b - a) * gm x) ∧
        (∀ x, gm x ≠ 0) ∧ recU1 a (2 * a * b - a) = gm1 1 / gm 1 ∧
        (∀ x, 1 / 2 ≤ x → ‖gm1 x / gm x + ((a * x : ℝ) : ℂ)‖ ≤ 8) ∧
        (∀ x, |x - 1| ≤ 1 / a ^ 2 →
          evenV 1 a (2 * a * b - a) x - gm1 x / gm x ≠ 0 ∧
          ‖chatC a ν Pr.μ (2 * a * b) gm gm1 x -
            cOut a ν Pr.μ (2 * a * b)‖ ≤ 2400000 * a * |x - 1|) ∧
        ‖cOut a ν Pr.μ (2 * a * b)‖ ≤ 100)
    (hsc : ∀ b : ℂ, N₀ ≤ ‖b‖ * kumG (a / 2) →
      a ^ 2 / asmP K K' β ν y ξm ≤ ‖2 * (a : ℂ) * b‖ ∧
      (hermC a 0)⁻¹ ^ 2 *
          Real.sqrt (2 * ((KN + 96) * Real.log (asmP K K' β ν y ξm)) / asmP K K' β ν y ξm) *
          Real.exp (-(a * xof (asmP K K' β ν y ξm) innerC0
            (-((KN + 96) * Real.log (asmP K K' β ν y ξm))) ^ 2) / 2) ≤
        (3 * 8 - 6) * ‖2 * (a : ℂ) * b‖ ∧
      Real.exp (-((4 * 8 + 5) * a + 13)) / (2 * (1 + 8 + 2 * a) ^ 2) ≤
        ‖2 * (a : ℂ) * b‖ * (8 / a))
    (hmax : ∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξm)
    (Fa : AsmFacts K K' β ν y) (hPs0 : 0 < asmP K K' β ν y ξm) (ha64 : 64 ≤ a)
    (hPstar : Pstar a ≤ 2 * asmP K K' β ν y ξm)
    (hrel : ∀ η, |η| ≤ (KN + 96) * Real.log (asmP K K' β ν y ξm) →
      |momQ K K' β ν y (asmP K K' β ν y ξm) η / innerQ η - 1| ≤
        C * a ^ 6 / asmP K K' β ν y ξm ∧
      |momF K K' β ν y (asmP K K' β ν y ξm) η / innerTheta η - 1| ≤
        C * a ^ 6 / asmP K K' β ν y ξm)
    (hhot : ∀ η ∈ Icc 0 (asmP K K' β ν y ξm),
      1 / 9 ≤ momQ K K' β ν y (asmP K K' β ν y ξm) η)
    (hc0 : innerC0 - asmP K K' β ν y ξm < -(KN * Real.log (asmP K K' β ν y ξm)))
    (htail : (∫ η in (innerC0 - asmP K K' β ν y ξm)..(-(KN *
        Real.log (asmP K K' β ν y ξm))),
        momQ K K' β ν y (asmP K K' β ν y ξm) η * momF K K' β ν y (asmP K K' β ν y ξm) η) +
      (∫ η in Ioi (KN * Real.log (asmP K K' β ν y ξm)),
        momQ K K' β ν y (asmP K K' β ν y ξm) η * momF K K' β ν y (asmP K K' β ν y ξm) η) ≤
      asmP K K' β ν y ξm ^ (-(((20 : ℕ) : ℝ) + 1)))
    (hcold : ∀ ξ ∈ Icc 0 (1 + (-(KN * Real.log (asmP K K' β ν y ξm)) - innerC0) /
        asmP K K' β ν y ξm),
      Real.exp (asmW K K' β ν y ξ) ≤ asmP K K' β ν y ξm ^ (-(12 * 8 + 30 : ℝ)))
    (hKN0 : 0 < KN) (hlog1 : 1 ≤ Real.log (asmP K K' β ν y ξm))
    (hwin : 21 ≤ (KN + 96) * Real.log (asmP K K' β ν y ξm) ∧
      |innerC0| + 1 ≤ (KN + 96) * Real.log (asmP K K' β ν y ξm) ∧
      4 * ((KN + 96) * Real.log (asmP K K' β ν y ξm)) ≤ asmP K K' β ν y ξm ∧
      8 * (8 + a) * ((KN + 96) * Real.log (asmP K K' β ν y ξm)) ≤ asmP K K' β ν y ξm ∧
      18 * a * ((KN + 96) * Real.log (asmP K K' β ν y ξm)) ≤ asmP K K' β ν y ξm ∧
      3 * C * a ^ 6 / asmP K K' β ν y ξm ≤ 1 / 4 ∧
      2 * Real.exp a * (1 / asmP K K' β ν y ξm ^ 13) ≤ 1 ∧
      (KN + 96) * Real.log (asmP K K' β ν y ξm) + 1 ≤ asmP K K' β ν y ξm ∧
      1 ≤ asmP K K' β ν y ξm ∧
      Real.exp (-((12 * 8 + 30) * Real.log (asmP K K' β ν y ξm))) ≤
        1 / asmP K K' β ν y ξm ^ 13 * Real.exp (-((4 * 8 + 5) * a + 13)) /
          (2 * (1 + 8 + 2 * a) ^ 2))
    (hwide : a ^ 2 * ((KN + 96) * Real.log (asmP K K' β ν y ξm) + |innerC0|) ≤
      asmP K K' β ν y ξm)
    (hfin : ∀ Ks Kn Cf : ℝ, 0 ≤ Ks → Ks ≤ 7 * a * asmP K K' β ν y ξm → 0 ≤ Kn →
      Kn ≤ 2 * asmP K K' β ν y ξm → 0 ≤ Cf → Cf ≤ Cf0 * asmP K K' β ν y ξm ^ 4 →
      blockErrG a (asmP K K' β ν y ξm) innerC0
          ((KN + 96) * Real.log (asmP K K' β ν y ξm)) (3 * C * a ^ 6 / asmP K K' β ν y ξm)
          8 (1 / 2) (1 / 9) (1 / asmP K K' β ν y ξm ^ 13)
          (2400000 * a * (((KN + 96) * Real.log (asmP K K' β ν y ξm) + |innerC0|) /
            asmP K K' β ν y ξm)) 100 +
        2 * tailErrG a Ks Kn (10 * Pstar a)
          (ν * asmP K K' β ν y ξm ^ 2 * (1 / 2)) (asmP K K' β ν y ξm) Cf
          (1 / asmP K K' β ν y ξm ^ 20) ((KN + 96) * Real.log (asmP K K' β ν y ξm) - 1) 100 ≤
        1 / a ^ 3)
    (ha3 : a ≤ 3 * Real.log (asmP K K' β ν y ξm))
    (hPup : asmP K K' β ν y ξm ≤ 2 * Pstar a)
    (hμE : Pr.μ * kumG (a / 2) ≤ 4) (ha400 : 400 ≤ a)
    (hkum : ∀ μ : ℝ, 0 ≤ μ → μ * kumG (a / 2) ≤ 4 → ∀ b : ℂ,
      N₀ ≤ ‖b‖ * kumG (a / 2) → ‖b‖ * kumG (a / 2) ≤ a ^ 2 / (1 - ν) →
      ∀ s : ℝ, a / (2 * ν) - 2 / a ≤ s → s ≤ a / (2 * ν) →
      ‖2 * (a : ℂ) * b - μ‖ ≤ 1 ∧
      ‖(2 * (a : ℂ) * b - μ) / (2 * a)‖ ≤ 1 / 4 ∧
      16 * ‖(2 * (a : ℂ) * b - μ) / (2 * a)‖ * kumW ((2 * (a : ℂ) * b - μ) / (2 * a)) s ≤ 1 ∧
      4 ≤ ‖(2 * (a : ℂ) * b - μ) / (2 * a)‖ * kumG s ∧
      12 ≤ s ∧ 2 * (7 * (672 * Real.exp 6 + 12) + 12) ≤ s ^ 3 ∧
      8 * (‖2 * (a : ℂ) * b‖ + μ) ≤ a ^ 2) :
    ∀ b : ℂ, N₀ ≤ ‖b‖ * kumG (a / 2) → ‖b‖ * kumG (a / 2) ≤ a ^ 2 / (1 - ν) →
      ‖(Φ (2 * a * b)).comp (((Pr.Sr (ν := ν) (by linarith)).op :
        Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)))‖ ≤
        7 * (6 * (1 + (KN + 96) * Real.log (asmP K K' β ν y ξm)) * Real.sqrt Crho + 1) + Cf0 ∧
      ‖(innerSL ℂ (hermiteBasis ha 1 : Lp ℂ 2 (ouMeasure a))).comp
        ((Φ (2 * a * b)).comp (((Pr.Sr (ν := ν) (by linarith)).op :
          Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))))‖ ≤
        (221 * (6 * (1 + (KN + 96) * Real.log (asmP K K' β ν y ξm)) * Real.sqrt Crho + 1) *
          (a + 1) ^ 4 + Cf0) / asmP K K' β ν y ξm := by
  have hν0 : 0 < ν := by linarith
  obtain ⟨hZ21, hc0Z, h4Z, hLPw, hτP, hδ14, hεEa, hZ1P, hP1, hcoldε⟩ := hwin
  set Ps := asmP K K' β ν y ξm with hPsdef
  set Z := (KN + 96) * Real.log Ps with hZdef
  -- the window
  have hxc : 1 / 2 ≤ xof Ps innerC0 (-Z) := by
    unfold xof
    have : -(1 / 2 : ℝ) ≤ (-Z - innerC0) / Ps := by
      rw [le_div_iff₀ hPs0]; linarith [le_abs_self innerC0]
    linarith
  have hx : ∀ η ∈ Icc (-Z) Z, 0 ≤ xof Ps innerC0 η := by
    intro η hη
    have : xof Ps innerC0 (-Z) ≤ xof Ps innerC0 η := by
      unfold xof
      have := div_le_div_of_nonneg_right (show -Z - innerC0 ≤ η - innerC0 by linarith [hη.1])
        hPs0.le
      linarith
    linarith
  have hε0 : 0 ≤ C * a ^ 6 / Ps := by
    have := hδ14
    by_contra hneg
    push_neg at hneg
    have h0 := (hrel 0 (by rw [abs_zero]; positivity)).1
    linarith [abs_nonneg (momQ K K' β ν y Ps 0 / innerQ 0 - 1)]
  have hrel' : ∀ η ∈ Icc (-Z) Z,
      |momQ K K' β ν y Ps η / innerQ η - 1| ≤ C * a ^ 6 / Ps ∧
      |momF K K' β ν y Ps η / innerTheta η - 1| ≤ C * a ^ 6 / Ps :=
    fun η hη => hrel η (abs_le.mpr ⟨hη.1, hη.2⟩)
  have h3e : 3 * C * a ^ 6 / Ps = 3 * (C * a ^ 6 / Ps) := by ring
  have hε1 : C * a ^ 6 / Ps ≤ 1 := by linarith
  have hεδ : 3 * (C * a ^ 6 / Ps) ≤ 3 * C * a ^ 6 / Ps := le_of_eq h3e.symm
  have hKNZ : KN * Real.log Ps ≤ Z - 1 := by rw [hZdef]; nlinarith
  have hFR : ∀ x, 0 < x → Pr.F x = asmR K K' β ν y x := by
    intro x hx0
    rw [hPF]
    unfold profE asmR
    rw [max_eq_left hx0.le]
  obtain ⟨hTi, hT⟩ := family_tail_mass_pow (k := 20) Fa hPs0 hKNZ (by positivity) hc0 htail hFR
  -- the cut near `x = 1`
  have hcut1 : |xof Ps innerC0 (-Z) - 1| ≤ (Z + |innerC0|) / Ps := by
    refine (one_sub_xof_le hPs0).trans ?_
    exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (by rw [abs_of_nonneg
      (by linarith : (0 : ℝ) ≤ Z)])) hPs0.le
  have hcuta : (Z + |innerC0|) / Ps ≤ 1 / a ^ 2 := by
    rw [div_le_div_iff₀ hPs0 (by positivity)]; linarith
  intro b hb1 hb2
  obtain ⟨hbsmall, hVx, gm, gm1, gm2, hm, hm1, hgode, hgnz, hrec, hgU, hcut, hcb⟩ :=
    hout b hb1 hb2
  obtain ⟨hzlow, hKp, hcoldz⟩ := hsc b hb1
  have hz : ‖2 * (a : ℂ) * b‖ = 2 * a * ‖b‖ := scaled_norm ha.le b
  have hzs : ‖2 * (a : ℂ) * b‖ ≤ a / 2 := by rw [hz]; nlinarith [norm_nonneg b]
  have hzn : ‖2 * (a : ℂ) * b‖ ≤ 8 * a := by linarith
  have hzs16 : ‖2 * (a : ℂ) * b‖ ≤ a / 16 := by rw [hz]; nlinarith [norm_nonneg b]
  have hzre : -(a / 16) ≤ (2 * (a : ℂ) * b).re := by
    have h := Complex.abs_re_le_norm (2 * (a : ℂ) * b)
    have := (abs_le.mp h).1
    linarith
  have hzpos : 0 < ‖2 * (a : ℂ) * b‖ := lt_of_lt_of_le (by positivity) hzlow
  have hz0 : 2 * (a : ℂ) * b ≠ 0 := norm_pos_iff.mp hzpos
  have hzΓ : 2 * (a : ℂ) * b ∈ nonEig (ouGenLin ha) :=
    mem_nonEig_ouGenLin ha (by linarith) hz0
  have hzΓ' : (starRingEnd ℂ) (2 * (a : ℂ) * b) ∈ nonEig (ouGenLin ha) := by
    refine mem_nonEig_ouGenLin ha (by rw [Complex.conj_re]; linarith) fun h => ?_
    have := congrArg norm h
    rw [Complex.norm_conj, norm_zero] at this
    linarith
  have hzΦ' := hzΦ _ hzre hz0
  have B : BlockHyp a ν Pr.μ Ps innerC0 Z (3 * C * a ^ 6 / Ps) 8 (1 / 2) (1 / 9)
      (1 / Ps ^ 13) (2 * (a : ℂ) * b) Pr.E Pr.F := by
    refine ⟨ha64, by norm_num, by linarith, hν1, hν2, hPμ0, hPμ1, hzre, hzn, hP1, hZ21, hc0Z,
      h4Z, hLPw, hτP, by rw [h3e]; linarith, hδ14, hPEc, Pr.hE0, by norm_num, ?_, hPFc, Pr.hF0,
      ?_, ?_,
      by norm_num, ?_, by positivity, hεEa, ?_, ?_⟩
    · intro x; rw [hPE]; exact family_hEb hν0 hmax x
    · rw [hPE]; exact family_hq hx (fun η hη => (hrel' η hη).1) (by linarith)
    · exact family_hw Fa hν0 hPs0 hx hrel' hε1 hεδ hPF
    · rw [hPE]; exact family_hmass hPs0 (by linarith) (by positivity) hZ1P hhot
    · rw [hPE]; exact family_hcold hPs0 (by linarith) hcold hcoldε
    · intro x hx'
      have hx1 : |x - 1| ≤ 1 / a ^ 2 := by
        rw [abs_of_nonpos (by linarith [hx'.2])]
        have := (abs_le.mp hcut1).1
        linarith [hcuta, hx'.1]
      exact hVx x hx1
  -- the fuel constant `D ≤ 1`
  have ha1 : 1 ≤ a := by linarith
  have hfin0 := hfin 0 0 0 le_rfl (by positivity) le_rfl (by positivity) le_rfl (by positivity)
  have hD1 : fuelD a Ps innerC0 Z (3 * C * a ^ 6 / Ps) 8 (1 / 2) (1 / 9) (1 / Ps ^ 13) ≤ 1 := by
    have h1 := fuelD_le_blockErrG B (L₁ := 2400000 * a * ((Z + |innerC0|) / Ps)) (Cc := 100)
      (by positivity) (by norm_num)
    have h2 : 0 ≤ tailErrG a 0 0 (10 * Pstar a) (ν * Ps ^ 2 * (1 / 2)) Ps 0 (1 / Ps ^ 20)
        (Z - 1) 100 := by
      unfold tailErrG; have := Crho_nonneg; have := Cvv_nonneg; positivity
    exact fuelD_le_one_of (fuelD_nonneg B) (by linarith) ha1 h2 h1 hfin0
  -- the sharp cold bound `E ≤ P^{-126} ≤ e^{-42a}`
  have hEcold : ∀ x ∈ Icc 0 (xof Ps innerC0 (-Z)), Pr.E x ≤ Real.exp (-(42 * a)) := by
    intro x hx
    rw [hPE]
    refine (family_hcold hPs0 (by linarith [hKNZ]) hcold le_rfl x hx).trans ?_
    apply Real.exp_le_exp.mpr
    linarith
  -- the cut and its Kummer data
  have hxc1 : xof Ps innerC0 (-Z) ≤ 1 := B.xc_le
  have hxc0 : 0 < xof Ps innerC0 (-Z) := B.xc_pos
  have hxcl : 1 - 1 / a ^ 2 ≤ xof Ps innerC0 (-Z) := by
    have := (abs_le.mp (hcut1.trans hcuta)).1; linarith
  have hx2 := xc_sq_lower ha1 hxcl
  obtain ⟨hsc1, hsc2⟩ := cut_s_bounds ha1 hν1 hxc0.le hxc1 hx2
  obtain ⟨hzL, hb', hw', hB', hsX', hs3', h8⟩ := hkum Pr.μ hPμ0 hμE b hb1 hb2 _ hsc1 hsc2
  -- the column
  exact column_core Pr ha hν1 hν2 HΦ hzΦ' B hP1 ha400 hPup hPstar hD1 hEcold hxcl hzL hb' hw' hB'
    hsX' hs3' h8 hTi hT hCf00 (hΦadj _ hzΦ' hz0 hzre hzlow)

end PocketColumnAt

end ThermoBlowup
