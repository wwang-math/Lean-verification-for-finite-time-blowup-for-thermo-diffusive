/-
Copyright (c) 2026. All rights reserved.

# The fixed-low column for the constructed family (Lemma `fixedlowv4:localized`)

At a point `z = 2ab`, `|b| = ρ/2` (`0 < ρ ≤ 1/32`), of the fixed low circle `|z| = ρa`, the block
hypotheses of the low-annulus reduction hold for the constructed family with the outer bound `M` of
the low annulus, the cold suppression `E ≤ P^{-(12M + 30)} ≤ e^{-20a}`, the finite error budget
gives `D ≤ 1`, and the compact-parameter Kummer ratio of the cold continuation gives, through
`fl_column_core`, the fixed-low fuel column `‖Φ_z√r‖ ≤ (5(W + 1)(C_r + 1) + C_f)/√P`
(`fl_column_at`).
-/
import ThermoBlowup.RedFamilyFrame
import ThermoBlowup.RedPocketFamily
import ThermoBlowup.FLColumnCore
import ThermoBlowup.FLKummer
import ThermoBlowup.CPColumnFamily

open MeasureTheory Set Filter Topology Complex Metric
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup

section FLColumnAt

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 16000000 in
/-- **The fixed-low fuel column at a point of the fixed low circle** (Lemma
`fixedlowv4:localized`, the first term of `fixedlowv4:column`, for the constructed family). -/
theorem fl_column_at {K K' : ℝ → ℝ → ℝ} {β ν μ₀ ρ B : ℝ} {y : V5} (hν1 : 1 / 2 ≤ ν)
    (hν2 : ν < 1) (hμ₀1 : μ₀ ≤ 1) (ha : 0 < y.2.2.2.1) (Pr : CoupledProfile)
    (hPE : Pr.E = profE K K' β ν y) (hPμ0 : Pr.μ ∈ Icc 0 μ₀)
    (hPF : ∀ x, Pr.F x = profE K K' β ν y x * asmF K K' β ν y (max x 0))
    (hPEc : Continuous Pr.E) (hPFc : Continuous Pr.F)
    {Φ : ℂ → Lp ℂ 2 (ouMeasure y.2.2.2.1) →L[ℂ] Lp ℂ 2 (ouMeasure y.2.2.2.1)}
    (HΦ : IsResolventOn (commonLin ha hν1 hν2.le Pr.Vm) (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) Φ)
    {Cf : ℝ} (hCf0 : 0 ≤ Cf) {M M₀ : ℝ} (hM₀1 : 1 ≤ M₀) (hM₀M : M₀ ≤ M)
    (haM : 8 * M ≤ y.2.2.2.1) (hMρ : 2 ≤ M * ρ) (hMB : 2 * B ≤ M)
    (hzΦ : ∀ z : ℂ, -(y.2.2.2.1 / 16) ≤ z.re → z ≠ 0 →
      z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm))
    (hΦadj : ∀ z : ℂ, z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) → z ≠ 0 →
      -(y.2.2.2.1 / 16) ≤ z.re → y.2.2.2.1 ≤ M * ‖z‖ →
      ∀ g, ContinuousLinearMap.adjoint (Φ z) g ∈ formDomain ha ∧
        ∀ t, 0 ≤ t → ‖conjRep ha (ContinuousLinearMap.adjoint (Φ z) g) t‖ ≤ Cf * ‖g‖)
    {ξm KN C : ℝ}
    (hout : ∀ b ∈ lowAnnulusCl ρ B, ∀ μ ∈ Icc 0 μ₀,
      (∀ x, 1 / 2 ≤ x → serSol ν y.2.2.2.1 0 (2 * y.2.2.2.1 * b - y.2.2.2.1 - μ) x ≠ 0 ∧
        serSol 1 y.2.2.2.1 0 (2 * y.2.2.2.1 * b - y.2.2.2.1) x ≠ 0 ∧
        ‖serSol1 ν y.2.2.2.1 0 (2 * y.2.2.2.1 * b - y.2.2.2.1 - μ) x /
          serSol ν y.2.2.2.1 0 (2 * y.2.2.2.1 * b - y.2.2.2.1 - μ) x‖ ≤ M₀ ∧
        ‖serSol1 1 y.2.2.2.1 0 (2 * y.2.2.2.1 * b - y.2.2.2.1) x /
          serSol 1 y.2.2.2.1 0 (2 * y.2.2.2.1 * b - y.2.2.2.1) x‖ ≤ M₀) ∧
      ∃ gm gm1 gm2 : ℝ → ℂ, (∀ x, HasDerivAt gm (gm1 x) x) ∧ (∀ x, HasDerivAt gm1 (gm2 x) x) ∧
        (∀ x, 1 / 2 ≤ x → gm2 x + ((y.2.2.2.1 * x : ℝ) : ℂ) * gm1 x =
          (2 * y.2.2.2.1 * b - y.2.2.2.1) * gm x) ∧
        (∀ x, gm x ≠ 0) ∧ recU1 y.2.2.2.1 (2 * y.2.2.2.1 * b - y.2.2.2.1) = gm1 1 / gm 1 ∧
        (∀ x, 1 / 2 ≤ x → ‖gm1 x / gm x + ((y.2.2.2.1 * x : ℝ) : ℂ)‖ ≤ M₀))
    (hmax : ∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξm)
    (Fa : AsmFacts K K' β ν y) (hPs0 : 0 < asmP K K' β ν y ξm) (ha64 : 64 ≤ y.2.2.2.1)
    (hPstar : Pstar y.2.2.2.1 ≤ 2 * asmP K K' β ν y ξm)
    (hrel : ∀ η, |η| ≤ (KN + 96) * Real.log (asmP K K' β ν y ξm) →
      |momQ K K' β ν y (asmP K K' β ν y ξm) η / innerQ η - 1| ≤
        C * y.2.2.2.1 ^ 6 / asmP K K' β ν y ξm ∧
      |momF K K' β ν y (asmP K K' β ν y ξm) η / innerTheta η - 1| ≤
        C * y.2.2.2.1 ^ 6 / asmP K K' β ν y ξm)
    (hhot : ∀ η ∈ Icc 0 (asmP K K' β ν y ξm),
      1 / 9 ≤ momQ K K' β ν y (asmP K K' β ν y ξm) η)
    (hc0 : innerC0 - asmP K K' β ν y ξm < -(KN * Real.log (asmP K K' β ν y ξm)))
    (htail : (∫ η in (innerC0 - asmP K K' β ν y ξm)..(-(KN *
        Real.log (asmP K K' β ν y ξm))),
        momQ K K' β ν y (asmP K K' β ν y ξm) η * momF K K' β ν y (asmP K K' β ν y ξm) η) +
      (∫ η in Ioi (KN * Real.log (asmP K K' β ν y ξm)),
        momQ K K' β ν y (asmP K K' β ν y ξm) η * momF K K' β ν y (asmP K K' β ν y ξm) η) ≤
      asmP K K' β ν y ξm ^ (-(13 : ℝ)))
    (hcold : ∀ ξ ∈ Icc 0 (1 + (-(KN * Real.log (asmP K K' β ν y ξm)) - innerC0) /
        asmP K K' β ν y ξm),
      Real.exp (asmW K K' β ν y ξ) ≤ asmP K K' β ν y ξm ^ (-(12 * M + 30)))
    (hKN0 : 0 < KN) (hlog1 : 1 ≤ Real.log (asmP K K' β ν y ξm))
    (hwin : 21 ≤ (KN + 96) * Real.log (asmP K K' β ν y ξm) ∧
      |innerC0| + 1 ≤ (KN + 96) * Real.log (asmP K K' β ν y ξm) ∧
      4 * ((KN + 96) * Real.log (asmP K K' β ν y ξm)) ≤ asmP K K' β ν y ξm ∧
      8 * (M + y.2.2.2.1) * ((KN + 96) * Real.log (asmP K K' β ν y ξm)) ≤ asmP K K' β ν y ξm ∧
      18 * y.2.2.2.1 * ((KN + 96) * Real.log (asmP K K' β ν y ξm)) ≤ asmP K K' β ν y ξm ∧
      3 * C * y.2.2.2.1 ^ 6 / asmP K K' β ν y ξm ≤ 1 / 4 ∧
      2 * Real.exp y.2.2.2.1 * (1 / asmP K K' β ν y ξm ^ 13) ≤ 1 ∧
      (KN + 96) * Real.log (asmP K K' β ν y ξm) + 1 ≤ asmP K K' β ν y ξm ∧
      1 ≤ asmP K K' β ν y ξm ∧ M * Cf ≤ asmP K K' β ν y ξm ∧
      Real.exp (-((12 * M + 30) * Real.log (asmP K K' β ν y ξm))) ≤
        1 / asmP K K' β ν y ξm ^ 13 * Real.exp (-((4 * M + 5) * y.2.2.2.1 + 13)) /
          (2 * (1 + M + 2 * y.2.2.2.1) ^ 2))
    (hfin : blockErr y.2.2.2.1 (asmP K K' β ν y ξm) innerC0
        ((KN + 96) * Real.log (asmP K K' β ν y ξm)) (3 * C * y.2.2.2.1 ^ 6 / asmP K K' β ν y ξm)
        M (1 / 2) (1 / 9) (1 / asmP K K' β ν y ξm ^ 13) +
      2 * tailErrL1 y.2.2.2.1 M (10 * Pstar y.2.2.2.1) (ν * asmP K K' β ν y ξm ^ 2 * (1 / 2))
        (asmP K K' β ν y ξm) Cf (1 / asmP K K' β ν y ξm ^ 12)
        ((KN + 96) * Real.log (asmP K K' β ν y ξm) - 1) ≤
      1 / y.2.2.2.1 ^ 3)
    (htail21 : (∫ η in (innerC0 - asmP K K' β ν y ξm)..(-(KN *
        Real.log (asmP K K' β ν y ξm))),
        momQ K K' β ν y (asmP K K' β ν y ξm) η * momF K K' β ν y (asmP K K' β ν y ξm) η) +
      (∫ η in Ioi (KN * Real.log (asmP K K' β ν y ξm)),
        momQ K K' β ν y (asmP K K' β ν y ξm) η * momF K K' β ν y (asmP K K' β ν y ξm) η) ≤
      asmP K K' β ν y ξm ^ (-(((20 : ℕ) : ℝ) + 1)))
    (ha3 : y.2.2.2.1 ≤ 3 * Real.log (asmP K K' β ν y ξm)) (ha400 : 400 ≤ y.2.2.2.1)
    (hM3 : 3 ≤ M) (hρ0 : 0 < ρ) (hρs : ρ ≤ 1 / 32) (hρB : ρ ≤ B)
    {Cr : ℝ} (hCr0 : 0 ≤ Cr)
    (hkum : ∀ lam : ℂ, ρ / 4 ≤ ‖lam / (2 * y.2.2.2.1)‖ → ‖lam / (2 * y.2.2.2.1)‖ ≤ ρ →
      ∀ X ∈ Icc (1 / 2 : ℝ) 1, freeH ν y.2.2.2.1 (lam - y.2.2.2.1) X ≠ 0 ∧
        ∀ x ∈ Icc (0 : ℝ) X, ‖freeH ν y.2.2.2.1 (lam - y.2.2.2.1) x‖ ≤
          Cr * Real.exp (-(y.2.2.2.1 * (X ^ 2 - x ^ 2) / (2 * ν))) *
            ‖freeH ν y.2.2.2.1 (lam - y.2.2.2.1) X‖) :
    ∀ b : ℂ, ‖b‖ = ρ / 2 →
      ‖(Φ (2 * y.2.2.2.1 * b)).comp ((Pr.Sr (ν := ν) (by linarith)).op :
        Lp ℂ 2 (ouMeasure y.2.2.2.1) →L[ℂ] Lp ℂ 2 (ouMeasure y.2.2.2.1))‖ ≤
        (5 * (6 * (1 + (KN + 96) * Real.log (asmP K K' β ν y ξm)) * Real.sqrt Crho + 1) *
          (Cr + 1) + Cf) / Real.sqrt (asmP K K' β ν y ξm) := by
  have hν0 : 0 < ν := by linarith
  obtain ⟨hZ21, hc0Z, h4Z, hLPw, hτP, hδ14, hεEa, hZ1P, hP1, -, hcoldε⟩ := hwin
  have hM1 : 1 ≤ M := hM₀1.trans hM₀M
  set Ps := asmP K K' β ν y ξm with hPsdef
  set Z := (KN + 96) * Real.log Ps with hZdef
  have hPstar0 : 0 ≤ Pstar y.2.2.2.1 := Fa.Pb_pos.le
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
  have hε0 : 0 ≤ C * y.2.2.2.1 ^ 6 / Ps := by
    have := hδ14
    have h3 : 3 * C * y.2.2.2.1 ^ 6 / Ps = 3 * (C * y.2.2.2.1 ^ 6 / Ps) := by ring
    by_contra hneg
    push_neg at hneg
    -- if `C a⁶/P < 0` the relative bounds fail at `η = 0`
    have h0 := (hrel 0 (by rw [abs_zero]; positivity)).1
    linarith [abs_nonneg (momQ K K' β ν y Ps 0 / innerQ 0 - 1)]
  have hrel' : ∀ η ∈ Icc (-Z) Z,
      |momQ K K' β ν y Ps η / innerQ η - 1| ≤ C * y.2.2.2.1 ^ 6 / Ps ∧
      |momF K K' β ν y Ps η / innerTheta η - 1| ≤ C * y.2.2.2.1 ^ 6 / Ps :=
    fun η hη => hrel η (abs_le.mpr ⟨hη.1, hη.2⟩)
  have h3e : 3 * C * y.2.2.2.1 ^ 6 / Ps = 3 * (C * y.2.2.2.1 ^ 6 / Ps) := by ring
  have hε1 : C * y.2.2.2.1 ^ 6 / Ps ≤ 1 := by linarith
  have hεδ : 3 * (C * y.2.2.2.1 ^ 6 / Ps) ≤ 3 * C * y.2.2.2.1 ^ 6 / Ps := le_of_eq h3e.symm
  have hKNZ : KN * Real.log Ps ≤ Z - 1 := by rw [hZdef]; nlinarith
  have hFR : ∀ x, 0 < x → Pr.F x = asmR K K' β ν y x := by
    intro x hx0
    rw [hPF]
    unfold profE asmR
    rw [max_eq_left hx0.le]
  obtain ⟨hTi, hT⟩ := family_tail_mass_pow (k := 20) Fa hPs0 hKNZ (by positivity) hc0 htail21 hFR
  intro b hb
  have hbρ : ρ / 4 ≤ ‖b‖ := by rw [hb]; linarith
  have hbB : ‖b‖ ≤ B := by rw [hb]; linarith
  have hbre : -(1 / 32) ≤ b.re := by
    have h1 := Complex.abs_re_le_norm b
    have := neg_abs_le b.re
    rw [hb] at h1; linarith
  have hbc : b ∈ lowAnnulusCl ρ B := ⟨hbre, hbρ, hbB⟩
  have hzre : -(y.2.2.2.1 / 16) ≤ (2 * (y.2.2.2.1 : ℂ) * b).re := by
    rw [scaled_re]; nlinarith
  have hzM : y.2.2.2.1 ≤ M * ‖2 * (y.2.2.2.1 : ℂ) * b‖ := by
    rw [scaled_norm ha.le, hb]
    nlinarith
  have hzn : ‖2 * (y.2.2.2.1 : ℂ) * b‖ ≤ M * y.2.2.2.1 := by
    rw [scaled_norm ha.le, hb]; nlinarith
  have hzρ : ‖2 * (y.2.2.2.1 : ℂ) * b‖ = ρ * y.2.2.2.1 := by
    rw [scaled_norm ha.le, hb]; ring
  have hzpos : 0 < ‖2 * (y.2.2.2.1 : ℂ) * b‖ := by rw [hzρ]; positivity
  have hz0 : 2 * (y.2.2.2.1 : ℂ) * b ≠ 0 := norm_pos_iff.mp hzpos
  have hzΦ' := hzΦ _ (by linarith) hz0
  obtain ⟨hV, gm, gm1, gm2, hm, hm1, hgode, hgnz, hrec, hgU⟩ := hout b hbc Pr.μ hPμ0
  have B : BlockHyp y.2.2.2.1 ν Pr.μ Ps innerC0 Z (3 * C * y.2.2.2.1 ^ 6 / Ps) M (1 / 2) (1 / 9)
      (1 / Ps ^ 13) (2 * (y.2.2.2.1 : ℂ) * b) Pr.E Pr.F := by
    refine ⟨ha64, hM1, haM, hν1, hν2, hPμ0.1, hPμ0.2.trans hμ₀1, hzre, hzn, hP1, hZ21, hc0Z,
      h4Z, hLPw, hτP, by rw [h3e]; linarith, hδ14, hPEc, Pr.hE0, by norm_num, ?_, hPFc, Pr.hF0,
      ?_, ?_,
      by norm_num, ?_, by positivity, hεEa, ?_, ?_⟩
    · intro x; rw [hPE]; exact family_hEb hν0 hmax x
    · rw [hPE]; exact family_hq hx (fun η hη => (hrel' η hη).1) (by linarith)
    · exact family_hw Fa hν0 hPs0 hx hrel' hε1 hεδ hPF
    · rw [hPE]; exact family_hmass hPs0 (by linarith) (by positivity) hZ1P hhot
    · rw [hPE]; exact family_hcold hPs0 (by linarith) hcold hcoldε
    · intro x hx'
      obtain ⟨h1, h2, h3, -⟩ := hV x (le_trans hxc hx'.1)
      exact ⟨h1, h2, h3.trans hM₀M⟩
  -- the fuel constant `D ≤ 1`
  have ha1 : 1 ≤ y.2.2.2.1 := by linarith
  have hD1 : fuelD y.2.2.2.1 Ps innerC0 Z (3 * C * y.2.2.2.1 ^ 6 / Ps) M (1 / 2) (1 / 9)
      (1 / Ps ^ 13) ≤ 1 := by
    have h1 := fuelD_le_blockErrG B (L₁ := 200 * M ^ 2 * (Z + |innerC0|) / Ps) (Cc := 1)
      (by positivity) (by norm_num)
    rw [← blockErr_eq] at h1
    have h2 : 0 ≤ tailErrL1 y.2.2.2.1 M (10 * Pstar y.2.2.2.1) (ν * Ps ^ 2 * (1 / 2)) Ps Cf
        (1 / Ps ^ 12) ((KN + 96) * Real.log Ps - 1) := by
      unfold tailErrL1; have := Crho_nonneg; have := Cvv_nonneg; positivity
    exact fuelD_le_one_of (fuelD_nonneg B) (by linarith) ha1 h2 h1 hfin
  -- the sharp cold bound `E ≤ e^{-20a}`
  have hEcold : ∀ x ∈ Icc 0 (xof Ps innerC0 (-Z)), Pr.E x ≤ Real.exp (-(20 * y.2.2.2.1)) := by
    intro x hx
    rw [hPE]
    refine family_hcold hPs0 (by linarith [hKNZ]) hcold ?_ x hx
    apply Real.exp_le_exp.mpr
    have hL0 : 0 ≤ Real.log Ps := by linarith
    nlinarith
  -- the Kummer ratio of the cold continuation
  have hxc1 : xof Ps innerC0 (-Z) ≤ 1 := B.xc_le
  have hμ1 : Pr.μ ≤ 1 := hPμ0.2.trans hμ₀1
  have hμ0 : 0 ≤ Pr.μ := hPμ0.1
  have hlam : (2 * (y.2.2.2.1 : ℂ) * b - Pr.μ) / (2 * y.2.2.2.1) =
      b - ((Pr.μ / (2 * y.2.2.2.1) : ℝ) : ℂ) := by
    have ha' : (y.2.2.2.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    push_cast
    field_simp
  have hsh : ‖((Pr.μ / (2 * y.2.2.2.1) : ℝ) : ℂ)‖ ≤ ρ / 4 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      div_le_iff₀ (by positivity)]
    nlinarith
  have hl1 : ρ / 4 ≤ ‖(2 * (y.2.2.2.1 : ℂ) * b - Pr.μ) / (2 * y.2.2.2.1)‖ := by
    rw [hlam]
    have := norm_sub_norm_le b ((Pr.μ / (2 * y.2.2.2.1) : ℝ) : ℂ)
    rw [hb] at this
    linarith
  have hl2 : ‖(2 * (y.2.2.2.1 : ℂ) * b - Pr.μ) / (2 * y.2.2.2.1)‖ ≤ ρ := by
    rw [hlam]
    have := norm_sub_le b ((Pr.μ / (2 * y.2.2.2.1) : ℝ) : ℂ)
    rw [hb] at this
    linarith
  have hCr := (hkum (2 * (y.2.2.2.1 : ℂ) * b - Pr.μ) hl1 hl2 (xof Ps innerC0 (-Z))
    ⟨hxc, hxc1⟩).2
  -- the remaining inputs
  have hzL : ‖2 * (y.2.2.2.1 : ℂ) * b - (Pr.μ : ℂ)‖ ≤ y.2.2.2.1 := by
    refine (norm_sub_le _ _).trans ?_
    rw [hzρ, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ0]
    nlinarith
  have h8 : 8 * (‖2 * (y.2.2.2.1 : ℂ) * b‖ + Pr.μ) ≤ y.2.2.2.1 ^ 2 := by
    rw [hzρ]; nlinarith
  have hadj := hΦadj _ hzΦ' hz0 hzre hzM
  have hCfP : Cf ≤ Cf * Ps ^ 4 := le_mul_of_one_le_right hCf0 (one_le_pow₀ hP1)
  have hadj' : ∀ g, ContinuousLinearMap.adjoint (Φ (2 * y.2.2.2.1 * b)) g ∈ formDomain ha ∧
      ∀ t, 0 ≤ t → ‖conjRep ha (ContinuousLinearMap.adjoint (Φ (2 * y.2.2.2.1 * b)) g) t‖ ≤
        Cf * Ps ^ 4 * ‖g‖ := fun g =>
    ⟨(hadj g).1, fun t ht => ((hadj g).2 t ht).trans
      (mul_le_mul_of_nonneg_right hCfP (norm_nonneg _))⟩
  exact fl_column_core Pr ha hν1 hν2 HΦ hzΦ' B hP1 ha400 hD1 hEcold hzL hCr0 hCr h8 hTi hT hCf0
    hadj'

end FLColumnAt

end ThermoBlowup
