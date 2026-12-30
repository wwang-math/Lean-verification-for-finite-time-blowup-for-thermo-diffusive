/-
Copyright (c) 2026. All rights reserved.

# Theorem `interresv4:theorem`: ordinary coupled resolvent without a positive power of `P`

Completes **Theorem `interresv4:theorem`** (paper lines 8091–8233) for every `ν ∈ [1/2, 1)` and
every strip width `c_strip ∈ (0, 1/4]` (in particular every `0 < c_strip ≤ 1/32` of the paper):

* `trans_column_family`: localized column bound `‖Φ_z √r‖ ≤ C_col √(a/P_s)` and total reaction
  mass bound `∫_{Ioi 0} ν⁻¹ F ≤ 3 P_s` on the wide transition strip (`Re z ≥ -(a/4)`,
  `248832 a ≤ (1 - ν)|z - a|`, `|z - a| ≤ C₀ a²`);
* `sector_column_family`: localized column bound `‖Φ_z √r‖ ≤ C_col √(a/P_s)` on the sector
  intermediate range (`Re z ≥ -(a/4)`, `A_sec a² ≤ |z| ≤ P_s²/a¹²`);
* `interresv4_theorem_family`: there exist fixed `M, C > 0` and `β₀` such that for all `β ≥ β₀`,
  uniformly on `Re z ≥ -c_strip a`, `M a ≤ R = |z| ≤ P_s² / a¹²`:
  1. `z ∈ nonEig` for the thermal, fuel, and coupled operators (ordinary coupled resolvent `R z`
     exists);
  2. (`interresv4:bound`) `‖R z‖ ≤ C / R + C √a (1 + a² / R)² R⁻³/⁴`;
  3. (`interresv4:theorem`, polynomial-in-`a` consequence) `‖R z‖ ≤ 2 C (a + 1)³` with no
     positive power of `P_s`.
-/
import ThermoBlowup.SpecChain5

open MeasureTheory Set Filter Topology Complex
open scoped Real ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup.SpecChain

open SectorGreen SectorGreen.Robin SectorGreen.Native CutIdent AgmonScalar SectorFrame GreenIdent
  SectorRed TransRed TransRedW

/-! ### Helper: `transTailErr` and `sectorTailErr` are nonnegative -/

section TailNonneg

lemma tailErrG_nonneg {a Ks Kn ρi KE Kf Cf T Z₁ Cc : ℝ} (_ha : 0 < a) (hKs : 0 ≤ Ks)
    (hKn : 0 ≤ Kn) (hρi : 0 ≤ ρi) (hKE : 0 ≤ KE) (hKf : 0 ≤ Kf) (hCf : 0 ≤ Cf)
    (_hT : 0 ≤ T) (hCc : 0 ≤ Cc) :
    0 ≤ tailErrG a Ks Kn ρi KE Kf Cf T Z₁ Cc := by
  unfold tailErrG
  positivity

end TailNonneg

/-! ### Localized column bounds for the constructed family in both sub-regions -/

section ColumnFamily

set_option maxHeartbeats 4000000 in
/-- **Transition-range localized column and total reaction mass** for the constructed family:
on `Re z ≥ -(a/4)`, `248832 a ≤ (1 - ν)|z - a|`, `|z - a| ≤ C₀ a²`, we have
`∫_{Ioi 0} ν⁻¹ F ≤ 3 P_s` and `‖Φ_z √r‖ ≤ C_col √(a / P_s)`. -/
theorem trans_column_family {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') {ν C₀ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hC₀ : 0 < C₀) :
    ∃ β₀ C_col : ℝ, 0 < C_col ∧ ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile)
        (Φ : ℂ → Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))
        (Ps : ℝ) (hPs : 0 < Ps),
        P.E = profE K K' β ν (mZero K K' β ν) ∧
        P.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
        P.μ ∈ Icc (0 : ℝ) 1 ∧
        (∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        IsResolventOn (commonLin ha hν1 hν2.le P.Vm)
          (nonEig (commonLin ha hν1 hν2.le P.Vm)) Φ ∧
        (∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν (mZero K K' β ν) ξ ≤
            asmW K K' β ν (mZero K K' β ν) ξm) ∧ Ps = asmP K K' β ν (mZero K K' β ν) ξm) ∧
        IntegrableOn (fun x => ν⁻¹ * P.F x) (Ioi 0) ∧
        ∫ x in Ioi 0, ν⁻¹ * P.F x ≤ 3 * Ps ∧
        ∀ z : ℂ, -((mZero K K' β ν).2.2.2.1 / 4) ≤ z.re →
          248832 * (mZero K K' β ν).2.2.2.1 ≤ (1 - ν) * ‖z - ((mZero K K' β ν).2.2.2.1 : ℂ)‖ →
          ‖z - ((mZero K K' β ν).2.2.2.1 : ℂ)‖ ≤ C₀ * (mZero K K' β ν).2.2.2.1 ^ 2 →
          z ∈ nonEig (commonLin ha hν1 hν2.le P.Vm) ∧
          ‖(Φ z).comp ((P.Sr (lt_of_lt_of_le (by norm_num) hν1)).op :
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ ≤
            C_col * Real.sqrt ((mZero K K' β ν).2.2.2.1 / Ps) := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨KN, hKN0, hdata⟩ := family_scale_data hF 13 (by norm_num)
  obtain ⟨C, hC, β₁, hdat⟩ := hdata (KN + 96) (by linarith only [hKN0])
  obtain ⟨β₂, hcp⟩ := coupledProfile_family hF
  obtain ⟨β₃, hmu⟩ := family_a_mu_large hF 9216 one_pos
  obtain ⟨β₄, hscale⟩ := asm_scale hF
  obtain ⟨L₀, CN, hL₀1, hCN0, herr⟩ :=
    trans_reduction_error_eventually_wide C₀ innerC0 C (KN + 96) hC₀.le
      (by linarith only [hKN0]) hC.le
  set C_col : ℝ := 10 * (6 * Real.sqrt Crho + 1) * (KN + 97) + 1 with hCcold
  have hCcol0 : 0 < C_col := by have := Crho_nonneg; positivity
  refine ⟨max (max (max β₁ β₂) (max β₃ β₄)) (max (Real.exp L₀) 64), C_col, hCcol0, fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβ₁, hβ₂⟩, ⟨hβ₃, hβ₄⟩⟩, ⟨hβe, hβ64⟩⟩ := hβ
  set a := (mZero K K' β ν).2.2.2.1
  have hβ0 : 0 < β := by linarith
  have hlL₀ : L₀ ≤ Real.log β := by rw [Real.le_log_iff_exp_le hβ0]; exact hβe
  obtain ⟨ξm, hξm, hmax, hbox, hGt, Fa, hPs0, hβP, _ha5, _hla, ha3, hPstar, hrel, hhot, hc0, htail,
    hcold⟩ := hdat β hβ₁ ν hνI
  obtain ⟨Pr, hPE, -, hPμ, hPF, hPEc, hPFc, hPFb⟩ := hcp β hβ₂ ν hνI
  obtain ⟨ha9, hμpos, hμ1⟩ := hmu β hβ₃ ν hνI
  obtain ⟨-, ξm', hξm', hmax', -, hratio⟩ := hscale β hβ₄ ν hνI _ hbox hGt
  have ha : 0 < a := by linarith only [ha9]
  have hPμ0 : Pr.μ ∈ Icc (0 : ℝ) 1 := by rw [hPμ]; exact ⟨hμpos.le, hμ1⟩
  obtain ⟨Γ, HΓ, -, -, -⟩ := thermal_resolvent_family ha
  obtain ⟨Φ, HΦ, -, -, -⟩ := fuel_resolvent_family ha hν1 hν2.le Pr.Vm
  set Ps := asmP K K' β ν (mZero K K' β ν) ξm with hPsdef
  set Z := (KN + 96) * Real.log Ps with hZdef
  have hPs64 : 64 ≤ Ps := le_trans hβ64 hβP
  have hPs' : asmP K K' β ν (mZero K K' β ν) ξm' = Ps := by
    simp only [hPsdef, asmP]
    rw [le_antisymm (hmax ξm' hξm') (hmax' ξm hξm)]
  have hcz : 1 ≤ cutZ β := by unfold cutZ; have := Fa.hlog; linarith only [this]
  have hεs : 10 ^ 28 * asmEps K K' β ν ≤ 1 := by
    have hsmallF := Fa.hsmall; have hε0 := Fa.hε0
    have h1 : 10 ^ 25 * asmEps K K' β ν * 1 ≤ 10 ^ 25 * asmEps K K' β ν * cutZ β ^ 5 :=
      mul_le_mul_of_nonneg_left (one_le_pow₀ hcz) (by positivity)
    linarith only [hsmallF, h1]
  have hPup : Ps ≤ 2 * Pstar a := by
    rw [hPs'] at hratio
    have hPb := Fa.Pb_pos
    have h1 := (abs_le.mp (hratio.trans hεs)).2
    rw [div_sub_one hPb.ne', div_le_iff₀ hPb] at h1
    linarith only [h1]
  have hlogPa : Real.log Ps ≤ a := by
    obtain ⟨-, hPhi⟩ := Pstar_bounds (show (1 : ℝ) ≤ a by linarith only [ha9])
    exact log_le_of_le_sqrt_exp (by linarith only [ha9]) hPs0 (by linarith only [hPup, hPhi])
  have hlogP : Real.log β ≤ Real.log Ps := Real.log_le_log hβ0 hβP
  have hLP : L₀ ≤ Real.log Ps := le_trans hlL₀ hlogP
  have hPstar0 : 0 ≤ Pstar a := Fa.Pb_pos.le
  obtain ⟨hwin, hfin, hsmall, -⟩ := herr a Ps ν (10 * Pstar a) hPs0 hLP ha9 ha3 hlogPa hνI
    (by positivity) (by linarith only [hPstar])
  obtain ⟨hZ21, hc0Z, h8Z, hLPw, hτP, hδ14, hεEa, hZ1P, hP1⟩ := hwin
  rw [← hZdef] at hZ21 hc0Z h8Z hLPw hτP hZ1P hfin
  have hlog1 : 1 ≤ Real.log Ps := le_trans hL₀1 hLP
  have hKNZ : KN * Real.log Ps ≤ Z - 1 := by rw [hZdef]; nlinarith only [hlog1]
  have hFR : ∀ x, 0 < x → Pr.F x = asmR K K' β ν (mZero K K' β ν) x := fun x hx0 => by
    rw [hPF]; unfold profE asmR; rw [max_eq_left hx0.le]
  obtain ⟨hTi, hT⟩ := family_tail_mass Fa hPs0 hKNZ (by positivity) hc0 htail hFR
  have hxc : 1 / 2 ≤ xof Ps innerC0 (-Z) := by
    unfold xof
    have h1 : -(1 / 2 : ℝ) ≤ (-Z - innerC0) / Ps := by
      have habs := le_abs_self innerC0
      rw [le_div_iff₀ hPs0]; linarith only [h8Z, hc0Z, habs, hPs0]
    linarith only [h1]
  have hx : ∀ η ∈ Icc (-Z) Z, 0 ≤ xof Ps innerC0 η := fun η hη => by
    have h1 : xof Ps innerC0 (-Z) ≤ xof Ps innerC0 η := by
      unfold xof
      have h2 := div_le_div_of_nonneg_right
        (show -Z - innerC0 ≤ η - innerC0 by linarith only [hη.1]) hPs0.le
      linarith only [h2]
    linarith only [hxc, h1]
  have hrel' : ∀ η ∈ Icc (-Z) Z,
      |momQ K K' β ν (mZero K K' β ν) Ps η / innerQ η - 1| ≤ C * a ^ 6 / Ps ∧
      |momF K K' β ν (mZero K K' β ν) Ps η / innerTheta η - 1| ≤ C * a ^ 6 / Ps :=
    fun η hη => hrel η (abs_le.mpr ⟨hη.1, hη.2⟩)
  have h3e : 3 * C * a ^ 6 / Ps = 3 * (C * a ^ 6 / Ps) := by ring
  have hε0' : 0 ≤ C * a ^ 6 / Ps := by positivity
  have hε1 : C * a ^ 6 / Ps ≤ 1 := by linarith only [hδ14, h3e, hε0']
  have hεδ : 3 * (C * a ^ 6 / Ps) ≤ 3 * C * a ^ 6 / Ps := le_of_eq h3e.symm
  have hεδ1 : C * a ^ 6 / Ps ≤ 3 * C * a ^ 6 / Ps := by linarith only [hε0', h3e]
  have hcoldε : Real.exp (-((13 : ℝ) * Real.log Ps)) ≤ 1 / Ps ^ 13 := by
    rw [one_div_pow_eq_exp hPs0 13]; push_cast; exact le_rfl
  have hEb' : ∀ x, Pr.E x ≤ ν * Ps ^ 2 * (1 / 2) := fun x => by
    rw [hPE]; exact family_hEb hν0 hmax x
  have hq' : ∀ η ∈ Icc (-Z) Z, |Pr.E (xof Ps innerC0 η) / (ν * Ps ^ 2) - innerQ η| ≤
      (3 * C * a ^ 6 / Ps) * innerQ η := by
    rw [hPE]; exact family_hq hx (fun η hη => (hrel' η hη).1) hεδ1
  have hw' : ∀ η ∈ Icc (-Z) Z, |Real.sqrt (ν⁻¹ * Pr.F (xof Ps innerC0 η)) / Ps - uVec η| ≤
      (3 * C * a ^ 6 / Ps) * uVec η :=
    family_hw Fa hν0 hPs0 hx hrel' hε1 hεδ hPF
  have hmass' : ∀ η ∈ Icc 20 (Z + 1), 1 / 9 ≤ Pr.E (xof Ps innerC0 η) / (ν * Ps ^ 2) := by
    rw [hPE]; exact family_hmass hPs0 (by linarith only [hxc]) (by positivity) hZ1P hhot
  have hcold' : ∀ x ∈ Icc 0 (xof Ps innerC0 (-Z)), Pr.E x ≤ 1 / Ps ^ 13 := by
    rw [hPE]; exact family_hcold hPs0 (by linarith only [hKNZ]) hcold hcoldε
  have hT_1 : ∫ x in Ioi 0 ∩ tailSet Ps innerC0 (Z - 1), ν⁻¹ * Pr.F x ≤ 1 := by
    refine hT.trans ?_
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ hP1
  have hxc_Z1 : 0 < xof Ps innerC0 (-(Z - 1)) := by
    have : xof Ps innerC0 (-Z) ≤ xof Ps innerC0 (-(Z - 1)) := by
      unfold xof
      have := div_le_div_of_nonneg_right (show -Z - innerC0 ≤ -(Z - 1) - innerC0 by linarith) hPs0.le
      linarith
    linarith
  have hw_Z1 : ∀ η ∈ Icc (-(Z - 1)) (Z - 1),
      |Real.sqrt (ν⁻¹ * Pr.F (xof Ps innerC0 η)) / Ps - uVec η| ≤ 1 / 4 * uVec η := fun η hη => by
    have hηZ : η ∈ Icc (-Z) Z := ⟨by linarith [hη.1], by linarith [hη.2]⟩
    exact (hw' η hηZ).trans (mul_le_mul_of_nonneg_right hδ14 (by unfold uVec; positivity))
  obtain ⟨hFi, hFm⟩ := total_reaction_mass_le hν0 hP1 (by linarith) hxc_Z1 hPFc Pr.hF0 hw_Z1
    hTi hT_1
  refine ⟨ha, Pr, Φ, Ps, hPs0, hPE, hPμ, hPμ0, hPF, HΦ, ⟨ξm, hξm, hmax, rfl⟩, hFi, hFm,
    fun z hzre hM hCz => ?_⟩
  have hre' : -((1 / 4 : ℝ) * a) ≤ z.re := by linarith
  obtain ⟨-, -, -, -, -, -, -, h4c, -, hR576⟩ :=
    trans_region_facts_wide (by linarith) hν1 hν2 (by norm_num) (by norm_num) hC₀.le hre' hM hCz
  have hwZ : WideZ a z := ⟨1 / 4, by norm_num, hre', h4c⟩
  have hzΓ : z ∈ nonEig (ouGenLin ha) := mem_nonEig_ouGenLin_wide ha hwZ
  have hVμ : ∀ x, Pr.Vm.f x ≤ Pr.μ := fun x => by
    show Pr.μ - Pr.E x ≤ Pr.μ; linarith [Pr.hE0 x]
  have hzΦ : z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) :=
    mem_nonEig_commonLin_trans ha hν1 hν2.le Pr.Vm hVμ (by linarith [hPμ0.2])
      (by norm_num) hre' h4c
  have hGood : (thermalData ha).Good z := ⟨by linarith, by linarith⟩
  obtain ⟨-, -, -, -, -, hΦcol⟩ := kOp_point_bound Pr ha (by linarith) hν1 hν2.le hPμ0.1 hPμ0.2
    HΓ HΦ hGood hzΓ hzΦ
  have hΦadj : ∀ g, ContinuousLinearMap.adjoint (Φ z) g ∈ formDomain ha ∧
      ∀ y, 0 ≤ y → ‖conjRep ha (ContinuousLinearMap.adjoint (Φ z) g) y‖ ≤ 64 * ‖g‖ := fun g => by
    refine ⟨(hΦcol g).1, fun y hy => ((hΦcol g).2 y hy).trans ?_⟩
    have hR1 : 1 ≤ ‖z‖ := by linarith
    have hr1 : ‖z‖ ^ (-(3 / 4 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hR1 (by norm_num)
    have h64 : 64 * ‖z‖ ^ (-(3 / 4 : ℝ)) ≤ 64 := by linarith
    exact mul_le_mul_of_nonneg_right h64 (norm_nonneg g)
  have B : TransBlockHypW a ν Pr.μ Ps innerC0 Z (3 * C * a ^ 6 / Ps) C₀ (1 / 2) (1 / 9)
      (1 / Ps ^ 13) z Pr.E Pr.F :=
    ⟨ha9, hC₀.le, hν1, hν2, hPμ0.1, hPμ0.2, hzre, hM, hCz, hP1, hZ21, hc0Z, h8Z, hLPw, hτP,
      by positivity, hδ14, hPEc, Pr.hE0, by norm_num, hEb', hPFc, Pr.hF0, hq', hw',
      by norm_num, hmass', by positivity, hεEa, hcold'⟩
  have hFD1 : transFuelD a Ps innerC0 Z (3 * C * a ^ 6 / Ps) C₀ (1 / 2) (1 / 9) (1 / Ps ^ 13) ≤ 1 := by
    have h1 := transFuelD_le_transBlockErrW B
    have h2 : 0 ≤ transTailErr a (10 * Pstar a) (ν * Ps ^ 2 * (1 / 2)) (1 / Ps ^ 12) (Z - 1) := by
      unfold transTailErr
      exact tailErrG_nonneg ha (by norm_num) (by positivity) (by positivity) (by positivity)
        (by positivity) (by norm_num) (by positivity) (by norm_num)
    have h3 : CN * a ^ 18 / Ps ≤ 1 := by
      have ha3_ge : 1 ≤ a ^ 3 := one_le_pow₀ (by linarith only [ha9])
      exact hsmall.trans (div_le_one_of_le₀ ha3_ge (by positivity))
    linarith only [h1, h2, hfin, h3]
  have hcol := trans_column_bound Pr ha hν1 hν2 HΦ hzΦ B hFD1 (by linarith) (by linarith)
    hTi hT hΦadj
  refine ⟨hzΦ, hcol.trans ?_⟩
  -- Bound `10(6√Crho + 1)(1 + Z) / √(a Ps) + 64 √(Ps · Ps⁻¹³) ≤ C_col √(a / Ps)`
  have h1Z : 1 + Z ≤ (KN + 97) * a := by
    rw [hZdef]
    have h1 : (KN + 96) * Real.log Ps ≤ (KN + 96) * a :=
      mul_le_mul_of_nonneg_left hlogPa (by positivity)
    linarith only [h1, ha9]
  have hterm1 : 10 * (6 * Real.sqrt Crho + 1) * (1 + Z) / Real.sqrt (a * Ps) ≤
      10 * (6 * Real.sqrt Crho + 1) * (KN + 97) * Real.sqrt (a / Ps) := by
    have haP : Real.sqrt (a * Ps) = Real.sqrt a * Real.sqrt Ps := Real.sqrt_mul ha.le Ps
    have hdiv : Real.sqrt (a / Ps) = Real.sqrt a / Real.sqrt Ps := Real.sqrt_div ha.le Ps
    have hC0' : 0 ≤ 10 * (6 * Real.sqrt Crho + 1) := by have := Crho_nonneg; positivity
    have hstep : 10 * (6 * Real.sqrt Crho + 1) * (1 + Z) / Real.sqrt (a * Ps) ≤
        10 * (6 * Real.sqrt Crho + 1) * ((KN + 97) * a) / Real.sqrt (a * Ps) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1Z hC0') (Real.sqrt_nonneg _)
    refine hstep.trans (le_of_eq ?_)
    rw [haP, hdiv]
    calc 10 * (6 * Real.sqrt Crho + 1) * ((KN + 97) * a) / (Real.sqrt a * Real.sqrt Ps)
        = 10 * (6 * Real.sqrt Crho + 1) * (KN + 97) * (a / Real.sqrt a) / Real.sqrt Ps := by ring
      _ = 10 * (6 * Real.sqrt Crho + 1) * (KN + 97) * Real.sqrt a / Real.sqrt Ps := by
          rw [Real.div_sqrt]
      _ = 10 * (6 * Real.sqrt Crho + 1) * (KN + 97) * (Real.sqrt a / Real.sqrt Ps) := by ring
  have hterm2 : 64 * Real.sqrt (1 / Ps ^ 12) ≤ Real.sqrt (a / Ps) := by
    have hPs_id : (1 : ℝ) / Ps ^ 12 = (1 / Ps ^ 6) ^ 2 := by ring
    rw [hPs_id, Real.sqrt_sq (by positivity), Real.sqrt_div ha.le Ps]
    have h64 : 64 * (1 / Ps ^ 6) ≤ 1 / Real.sqrt Ps := by
      have hsP : 0 < Real.sqrt Ps := Real.sqrt_pos.mpr hPs0
      have hsP_le : Real.sqrt Ps ≤ Ps := by
        calc Real.sqrt Ps ≤ Real.sqrt (Ps ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hP1])
          _ = Ps := Real.sqrt_sq hPs0.le
      have hPs5 : 64 ≤ Ps ^ 5 := by
        calc (64 : ℝ) ≤ Ps := hPs64
          _ ≤ Ps ^ 5 := le_self_pow₀ hP1 (by norm_num)
      rw [mul_one_div, div_le_div_iff₀ (by positivity) hsP]
      calc 64 * Real.sqrt Ps ≤ Ps ^ 5 * Ps := mul_le_mul hPs5 hsP_le hsP.le (by positivity)
        _ = 1 * Ps ^ 6 := by ring
    have ha1_sq : 1 ≤ Real.sqrt a := Real.one_le_sqrt.mpr (by linarith only [ha9])
    have h1 : 1 / Real.sqrt Ps ≤ Real.sqrt a / Real.sqrt Ps :=
      div_le_div_of_nonneg_right ha1_sq (Real.sqrt_nonneg _)
    linarith only [h64, h1]
  rw [hCcold]
  have hsum : (10 * (6 * Real.sqrt Crho + 1) * (KN + 97) + 1) * Real.sqrt (a / Ps) =
      10 * (6 * Real.sqrt Crho + 1) * (KN + 97) * Real.sqrt (a / Ps) + Real.sqrt (a / Ps) := by
    ring
  linarith only [hterm1, hterm2, hsum]

set_option maxHeartbeats 4000000 in
/-- **Sector-range localized column** for the constructed family:
on `Re z ≥ -(a/4)`, `A_sec a² ≤ |z| ≤ P_s² / a¹²`, `‖Φ_z √r‖ ≤ C_col √(a / P_s)`. -/
theorem sector_column_family {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') {ν : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) :
    ∃ A_sec β₀ C_col : ℝ, 2 ≤ A_sec ∧ 0 < C_col ∧ ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile)
        (Φ : ℂ → Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))
        (Ps : ℝ) (hPs : 0 < Ps),
        P.E = profE K K' β ν (mZero K K' β ν) ∧
        P.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
        P.μ ∈ Icc (0 : ℝ) 1 ∧
        (∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        IsResolventOn (commonLin ha hν1 hν2.le P.Vm)
          (nonEig (commonLin ha hν1 hν2.le P.Vm)) Φ ∧
        (∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν (mZero K K' β ν) ξ ≤
            asmW K K' β ν (mZero K K' β ν) ξm) ∧ Ps = asmP K K' β ν (mZero K K' β ν) ξm) ∧
        ∀ z : ℂ, -((mZero K K' β ν).2.2.2.1 / 4) ≤ z.re →
          A_sec * (mZero K K' β ν).2.2.2.1 ^ 2 ≤ ‖z‖ →
          ‖z‖ ≤ Ps ^ 2 / (mZero K K' β ν).2.2.2.1 ^ 12 →
          z ∈ nonEig (commonLin ha hν1 hν2.le P.Vm) ∧
          ‖(Φ z).comp ((P.Sr (lt_of_lt_of_le (by norm_num) hν1)).op :
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ ≤
            C_col * Real.sqrt ((mZero K K' β ν).2.2.2.1 / Ps) := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have h1ν : 0 < 1 - ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨KN, hKN0, hdata⟩ := family_scale_data hF 26 (by norm_num)
  obtain ⟨C, hC, β₁, hdat⟩ := hdata (4 * (KN + 96)) (by linarith)
  obtain ⟨β₂, hcp⟩ := coupledProfile_family hF
  obtain ⟨β₃, hmu⟩ := family_a_mu_large hF 9216 one_pos
  obtain ⟨β₄, hscale⟩ := asm_scale hF
  obtain ⟨Cq, _, β₅, hdir⟩ := directHyp_at_max hF
  obtain ⟨L₀, C_sec, CN_sec, hL₀1, hCsec0, hCNsec0, herr⟩ :=
    sector_error_eventually innerC0 C KN hKN0 hC.le
  obtain ⟨L_th, hL_th⟩ := eventually_pow_le_exp_half 10 (c := 2 * CN_sec * 3 ^ 10 + 1) (by positivity)
  set L_req : ℝ := max (max L₀ L_th) (Real.sqrt (Real.sqrt (2 * C_sec)) + 1) with hLreqd
  set A_sec : ℝ := 497664 / (1 - ν) with hAsecd
  have hAsec2 : 2 ≤ A_sec := by
    rw [hAsecd, le_div_iff₀ h1ν]; linarith
  set C_col : ℝ := 10 * (6 * Real.sqrt Crho + 1) * (4 * (KN + 96) + 1) + 1 with hCcold
  have hCcol0 : 0 < C_col := by have := Crho_nonneg; positivity
  refine ⟨A_sec, max (max (max β₁ β₂) (max β₃ β₄)) (max (max β₅ (Real.exp L_req)) 64),
    C_col, hAsec2, hCcol0, fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβ₁, hβ₂⟩, ⟨hβ₃, hβ₄⟩⟩, ⟨⟨hβ₅, hβe⟩, hβ64⟩⟩ := hβ
  set a := (mZero K K' β ν).2.2.2.1
  have hβ0 : 0 < β := by linarith
  have hlReq : L_req ≤ Real.log β := by rw [Real.le_log_iff_exp_le hβ0]; exact hβe
  obtain ⟨ξm, hξm, hmax, hbox, hGt, Fa, hPs0, hβP, _ha5, _hla, ha3, hPstar, hrel, _hhot, hc0,
    htail, hcold⟩ := hdat β hβ₁ ν hνI
  obtain ⟨Pr, hPE, -, hPμ, hPF, hPEc, hPFc, hPFb⟩ := hcp β hβ₂ ν hνI
  obtain ⟨ha9, hμpos, hμ1⟩ := hmu β hβ₃ ν hνI
  obtain ⟨-, ξm', hξm', hmax', -, hratio⟩ := hscale β hβ₄ ν hνI _ hbox hGt
  have ha : 0 < a := by linarith only [ha9]
  have ha800 : 800 ≤ a := by linarith only [ha9]
  have hPμ0 : Pr.μ ∈ Icc (0 : ℝ) 1 := by rw [hPμ]; exact ⟨hμpos.le, hμ1⟩
  obtain ⟨Γ, HΓ, -, -, -⟩ := thermal_resolvent_family ha
  obtain ⟨Φ, HΦ, -, -, -⟩ := fuel_resolvent_family ha hν1 hν2.le Pr.Vm
  set Ps := asmP K K' β ν (mZero K K' β ν) ξm with hPsdef
  set Z₁ := (KN + 96) * Real.log Ps with hZ₁def
  set Z := 4 * Z₁ with hZdef
  have hPs64 : 64 ≤ Ps := le_trans hβ64 hβP
  have hDir := hdir β hβ₅ ν hν1 hν2 ξm hξm hmax
  have hPs' : asmP K K' β ν (mZero K K' β ν) ξm' = Ps := by
    simp only [hPsdef, asmP]
    rw [le_antisymm (hmax ξm' hξm') (hmax' ξm hξm)]
  have hcz : 1 ≤ cutZ β := by unfold cutZ; have := Fa.hlog; linarith only [this]
  have hεs : 10 ^ 28 * asmEps K K' β ν ≤ 1 := by
    have hsmallF := Fa.hsmall; have hε0 := Fa.hε0
    have h1 : 10 ^ 25 * asmEps K K' β ν * 1 ≤ 10 ^ 25 * asmEps K K' β ν * cutZ β ^ 5 :=
      mul_le_mul_of_nonneg_left (one_le_pow₀ hcz) (by positivity)
    linarith only [hsmallF, h1]
  have hPup : Ps ≤ 2 * Pstar a := by
    rw [hPs'] at hratio
    have hPb := Fa.Pb_pos
    have h1 := (abs_le.mp (hratio.trans hεs)).2
    rw [div_sub_one hPb.ne', div_le_iff₀ hPb] at h1
    linarith only [h1]
  have hlogPa : Real.log Ps ≤ a := by
    obtain ⟨-, hPhi⟩ := Pstar_bounds (show (1 : ℝ) ≤ a by linarith only [ha9])
    exact log_le_of_le_sqrt_exp (by linarith only [ha9]) hPs0 (by linarith only [hPup, hPhi])
  have hlogP : Real.log β ≤ Real.log Ps := Real.log_le_log hβ0 hβP
  have hLP_req : L_req ≤ Real.log Ps := le_trans hlReq hlogP
  have hLP : L₀ ≤ Real.log Ps :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hLP_req
  have hLP_th : L_th ≤ Real.log Ps :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hLP_req
  have hLP_C : Real.sqrt (Real.sqrt (2 * C_sec)) + 1 ≤ Real.log Ps :=
    le_trans (le_max_right _ _) hLP_req
  have hlog1 : 1 ≤ Real.log Ps := le_trans hL₀1 hLP
  have hPstar0 : 0 ≤ Pstar a := Fa.Pb_pos.le
  have hP1 : 1 ≤ Ps := by linarith
  have hsmall_sec : C_sec / a ^ 4 + CN_sec * a ^ 10 / Ps ≤ 1 := by
    have h1 : C_sec / a ^ 4 ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hsq1 : Real.sqrt (2 * C_sec) ≤ Real.log Ps ^ 2 := by
        have := pow_le_pow_left₀ (Real.sqrt_nonneg _)
          (by linarith : Real.sqrt (Real.sqrt (2 * C_sec)) ≤ Real.log Ps) 2
        rwa [Real.sq_sqrt (by positivity)] at this
      have hsq2 : 2 * C_sec ≤ Real.log Ps ^ 4 := by
        have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq1 2
        rw [Real.sq_sqrt (by positivity)] at this
        linarith [show (Real.log Ps ^ 2) ^ 2 = Real.log Ps ^ 4 by ring]
      have ha4 : Real.log Ps ^ 4 ≤ a ^ 4 := pow_le_pow_left₀ (by linarith) hlogPa 4
      linarith
    have h2 : CN_sec * a ^ 10 / Ps ≤ 1 / 2 := by
      have ha10 : a ^ 10 ≤ (3 * Real.log Ps) ^ 10 := pow_le_pow_left₀ ha.le ha3 10
      rw [mul_pow] at ha10
      have h3 : 2 * CN_sec * a ^ 10 ≤ (2 * CN_sec * 3 ^ 10 + 1) * Real.log Ps ^ 10 := by
        have := mul_le_mul_of_nonneg_left ha10 (by positivity : 0 ≤ 2 * CN_sec)
        have : 0 ≤ Real.log Ps ^ 10 := by positivity
        linarith
      have hPexp : Real.exp (Real.log Ps / 2) ≤ Ps :=
        (Real.exp_le_exp.mpr (by linarith)).trans (Real.exp_log hPs0).le
      have h4 : 2 * CN_sec * a ^ 10 ≤ Ps :=
        h3.trans ((hL_th (Real.log Ps) hLP_th).trans hPexp)
      rw [div_le_div_iff₀ hPs0 (by norm_num)]; linarith
    linarith
  have htail13 : (∫ η in (innerC0 - Ps)..(-(KN * Real.log Ps)),
        momQ K K' β ν (mZero K K' β ν) Ps η * momF K K' β ν (mZero K K' β ν) Ps η) +
      (∫ η in Ioi (KN * Real.log Ps),
        momQ K K' β ν (mZero K K' β ν) Ps η * momF K K' β ν (mZero K K' β ν) Ps η) ≤
      Ps ^ (-(13 : ℝ)) :=
    htail.trans (Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num))
  have hKNZ₁ : KN * Real.log Ps ≤ Z₁ := by rw [hZ₁def]; nlinarith only [hlog1]
  have hFR : ∀ x, 0 < x → Pr.F x = asmR K K' β ν (mZero K K' β ν) x := fun x hx0 => by
    rw [hPF]; unfold profE asmR; rw [max_eq_left hx0.le]
  obtain ⟨hTi, hT⟩ := family_tail_mass Fa hPs0 hKNZ₁ (by positivity) hc0 htail13 hFR
  have hPEmax : ∀ x, Pr.E (max x 0) = Pr.E x := fun x => by
    rw [hPE]; unfold profE; rw [max_eq_left (le_max_right x 0)]
  have hEb' : ∀ x, Pr.E x ≤ ν * Ps ^ 2 * (1 / 2) := fun x => by
    rw [hPE]; exact family_hEb hν0 hmax x
  have hZeq : Z = 4 * (KN + 96) * Real.log Ps := by rw [hZdef, hZ₁def]; ring
  have hrel' : ∀ η ∈ Icc (-Z) Z,
      |momQ K K' β ν (mZero K K' β ν) Ps η / innerQ η - 1| ≤ C * a ^ 6 / Ps ∧
      |momF K K' β ν (mZero K K' β ν) Ps η / innerTheta η - 1| ≤ C * a ^ 6 / Ps := fun η hη => by
    have habs : |η| ≤ 4 * (KN + 96) * Real.log Ps := by rw [← hZeq]; exact abs_le.mpr hη
    exact hrel η habs
  have hcoldε : Real.exp (-((26 : ℝ) * Real.log Ps)) ≤ 1 / Ps ^ 26 := by
    rw [one_div_pow_eq_exp hPs0 26]; push_cast; exact le_rfl
  have hKNZ : KN * Real.log Ps ≤ Z := by rw [hZeq]; nlinarith only [hKN0, hlog1]
  have hcold' : ∀ x ∈ Icc 0 (xof Ps innerC0 (-Z)), Pr.E x ≤ 1 / Ps ^ 26 := by
    rw [hPE]; exact family_hcold hPs0 hKNZ hcold hcoldε
  refine ⟨ha, Pr, Φ, Ps, hPs0, hPE, hPμ, hPμ0, hPF, HΦ, ⟨ξm, hξm, hmax, rfl⟩,
    fun z hzre hzlo hzhi => ?_⟩
  have hR_sec : 497664 * a ^ 2 ≤ (1 - ν) * ‖z‖ := by
    rw [hAsecd, div_mul_eq_mul_div, div_le_iff₀ h1ν] at hzlo; linarith only [hzlo]
  have hzlo' : 497664 * a ^ 2 ≤ ‖z‖ := by
    have : (1 - ν) * ‖z‖ ≤ ‖z‖ := by have := norm_nonneg z; nlinarith only [hν1, this]
    linarith only [hR_sec, this]
  have hre_sec : -((1 / 192 : ℝ) * ‖z‖) ≤ z.re := by nlinarith only [hzre, hzlo', ha9]
  obtain ⟨hwin, hfin⟩ := herr a Ps ν (10 * Pstar a) z hPs0 hLP ha800 hlogPa ha3 hDir.hPa.1 hνI
    (by positivity) (by linarith only [hPstar]) hzlo' hzhi
  rw [← hZ₁def, ← hZdef] at hwin hfin
  obtain ⟨hZ21, hc0Z, h4Z, hZP4, h18aZ, h160a, h8LPz, hδ14, hε1, -, hZ₁Z⟩ := hwin
  have hxc : 1 / 2 ≤ xof Ps innerC0 (-Z) := by
    unfold xof
    have h1 : -(1 / 2 : ℝ) ≤ (-Z - innerC0) / Ps := by
      have habs := le_abs_self innerC0
      rw [le_div_iff₀ hPs0]; linarith only [h4Z, hc0Z, habs, hPs0]
    linarith only [h1]
  have hx : ∀ η ∈ Icc (-Z) Z, 0 ≤ xof Ps innerC0 η := fun η hη => by
    have h1 : xof Ps innerC0 (-Z) ≤ xof Ps innerC0 η := by
      unfold xof
      have h2 := div_le_div_of_nonneg_right
        (show -Z - innerC0 ≤ η - innerC0 by linarith only [hη.1]) hPs0.le
      linarith only [h2]
    linarith only [hxc, h1]
  have h3e : 3 * C * a ^ 6 / Ps = 3 * (C * a ^ 6 / Ps) := by ring
  have hε0' : 0 ≤ C * a ^ 6 / Ps := by positivity
  have hε1' : C * a ^ 6 / Ps ≤ 1 := by linarith only [hδ14, h3e, hε0']
  have hεδ : 3 * (C * a ^ 6 / Ps) ≤ 3 * C * a ^ 6 / Ps := le_of_eq h3e.symm
  have hεδ1 : C * a ^ 6 / Ps ≤ 3 * C * a ^ 6 / Ps := by linarith only [hε0', h3e]
  have hq' : ∀ η ∈ Icc (-Z) Z, |Pr.E (xof Ps innerC0 η) / (ν * Ps ^ 2) - innerQ η| ≤
      (3 * C * a ^ 6 / Ps) * innerQ η := by
    rw [hPE]; exact family_hq hx (fun η hη => (hrel' η hη).1) hεδ1
  have hw' : ∀ η ∈ Icc (-Z) Z, |Real.sqrt (ν⁻¹ * Pr.F (xof Ps innerC0 η)) / Ps - uVec η| ≤
      (3 * C * a ^ 6 / Ps) * uVec η :=
    family_hw Fa hν0 hPs0 hx hrel' hε1' hεδ hPF
  have hDir' : DirectHyp a ν Pr.μ Ps innerC0 Cq Pr.E Pr.F
      (asmF K K' β ν (mZero K K' β ν)) (asmF' K K' β ν (mZero K K' β ν)) := by
    rw [hPE, hPμ]
    have hFeq : Pr.F = fun x => profE K K' β ν (mZero K K' β ν) x *
        asmF K K' β ν (mZero K K' β ν) (max x 0) := funext hPF
    rw [hFeq]; exact hDir
  have haZ2 : 2 * a * Z ≤ Ps := by linarith only [h18aZ, mul_nonneg ha.le (show 0 ≤ Z by linarith only [hZ21])]
  have hZ23 : 23 ≤ Z := by rw [hZdef, hZ₁def]; nlinarith only [hKN0, hlog1]
  have hC0_le2 : |innerC0| ≤ 2 := by
    have := innerC0_bounds; rw [abs_le]; constructor <;> linarith only [this.1, this.2]
  obtain ⟨Ccut, hNP, hNc₀, hNa, hNν, hNμ, hNz, hNch, hNσ, hCZ, hCε, hNq, hCD, hhaP, hθn,
    hgc_c, hgc1_c, hgc_ode⟩ :=
    sector_cutRows_of_data hDir' hC0_le2 hZ23 hc0Z hZP4 haZ2 h160a (by positivity) hε1 hcold'
      (by norm_num) (by norm_num : (1 / 192 : ℝ) ≤ 1 / 192) hre_sec hR_sec
  have hCD_V : ∀ x, Ccut.D.V x = Pr.μ - Pr.E x := fun x => by
    rw [hCD]; show Pr.μ - Pr.E (max x 0) = Pr.μ - Pr.E x; rw [hPEmax]
  have hCD_ν : Ccut.D.ν = ν := by rw [hCD]; rfl
  have B : SectorBlockHyp a ν Pr.μ Ps innerC0 Z (Z₁ + 1) (3 * C * a ^ 6 / Ps) (1 / Ps ^ 26)
      z Pr.E Pr.F Ccut :=
    ⟨ha800, hν1, hν2, hPμ0.1, hPμ0.2, hP1, by linarith, by linarith, hZ₁Z, hc0Z, h4Z, h18aZ,
      h8LPz, by positivity, hδ14, hPEc, Pr.hE0, hEb', hPFc, Pr.hF0, hq', hw', by positivity, hε1,
      hcold', hNP, hNc₀, hNa, hNν, hNμ, hNz, hNch, hCZ, hCε, hNq, hCD_V, hCD_ν,
      by rw [hNσ], hR_sec, hhaP, hθn, hgc_c, hgc1_c, hgc_ode⟩
  have hGood : (thermalData ha).Good z :=
    ⟨by nlinarith only [hzre, hzlo', ha9], by nlinarith only [hzlo', ha9]⟩
  have hzΓ : z ∈ nonEig (ouGenLin ha) := fun u hu => by
    have h0 : z • (u : Lp ℂ 2 (ouMeasure a)) -
        commonOp (thermalData ha).ha (thermalData ha).hν1 (thermalData ha).hν2
          (thermalData ha).V (thermalData ha).hV (thermalData ha).hK0
          (thermalData ha).hK u = 0 := by
      rw [thermal_op ha u]
      show z • (u : Lp ℂ 2 (ouMeasure a)) - ouGenLin ha u = 0
      rw [hu, sub_self]
    exact ScalarData.inj hGood u h0
  have hVμ : ∀ x, Pr.Vm.f x ≤ Pr.μ := fun x => by
    show Pr.μ - Pr.E x ≤ Pr.μ; linarith [Pr.hE0 x]
  have hzΦ : z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) := fun u hu => by
    let D : ScalarData a := {
      ha := ha, ν := ν, hν1 := hν1, hν2 := hν2.le,
      V := Pr.Vm.f, hV := Pr.Vm.meas, K := Pr.Vm.K, hK0 := Pr.Vm.K0, hK := Pr.Vm.bound,
      μ := Pr.μ, hVμ := hVμ, hμa := by linarith [hPμ0.2] }
    have hD : D.Good z := hGood
    have h0 : z • (u : Lp ℂ 2 (ouMeasure a)) -
        commonOp D.ha D.hν1 D.hν2 D.V D.hV D.hK0 D.hK u = 0 := by
      show z • (u : Lp ℂ 2 (ouMeasure a)) - commonLin ha hν1 hν2.le Pr.Vm u = 0
      rw [hu, sub_self]
    exact ScalarData.inj hD u h0
  obtain ⟨-, -, -, -, -, hΦcol⟩ := kOp_point_bound Pr ha (by linarith) hν1 hν2.le hPμ0.1 hPμ0.2
    HΓ HΦ hGood hzΓ hzΦ
  have hΦadj : ∀ g, ContinuousLinearMap.adjoint (Φ z) g ∈ formDomain ha ∧
      ∀ y, 0 ≤ y → ‖conjRep ha (ContinuousLinearMap.adjoint (Φ z) g) y‖ ≤ 64 * ‖g‖ := fun g => by
    refine ⟨(hΦcol g).1, fun y hy => ((hΦcol g).2 y hy).trans ?_⟩
    have hR1 : 1 ≤ ‖z‖ := by nlinarith only [hzlo', ha9]
    have hr1 : ‖z‖ ^ (-(3 / 4 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hR1 (by norm_num)
    have h64 : 64 * ‖z‖ ^ (-(3 / 4 : ℝ)) ≤ 64 := by linarith
    exact mul_le_mul_of_nonneg_right h64 (norm_nonneg g)
  have hFD1 : sectorFuelD Ps Z (Z₁ + 1) (3 * C * a ^ 6 / Ps) z ≤ 1 := by
    have h1 := sectorFuelD_le_sectorBlockErr (a := a) (ν := ν) (P := Ps) (c₀ := innerC0)
      (Z := Z) (Y := Z₁ + 1) (δ := 3 * C * a ^ 6 / Ps) (εE := 1 / Ps ^ 26) (z := z)
      ha hν0 hPs0 (by linarith only [hZ21]) (by positivity) (by positivity)
    have h2 : 0 ≤ sectorTailErr a (10 * Pstar a) (ν * Ps ^ 2 * (1 / 2))
        (1 / Ps ^ 12) Z₁ z := by
      unfold sectorTailErr
      exact tailErrG_nonneg ha (by norm_num) (by positivity) (by positivity) (by positivity)
        (by positivity) (by norm_num) (by positivity) (by norm_num)
    linarith only [h1, h2, hfin, hsmall_sec]
  have hcol := sector_column_bound Pr ha ha9 hν1 hν2 HΦ hzΦ B hzre hFD1 (by rw [hZ₁def]; positivity)
    le_rfl hTi hT hΦadj
  refine ⟨hzΦ, hcol.trans ?_⟩
  have h1Z : 1 + Z ≤ (4 * (KN + 96) + 1) * a := by
    rw [hZeq]
    have h1 : 4 * (KN + 96) * Real.log Ps ≤ 4 * (KN + 96) * a :=
      mul_le_mul_of_nonneg_left hlogPa (by positivity)
    linarith only [h1, ha9]
  have hterm1 : 10 * (6 * Real.sqrt Crho + 1) * (1 + Z) / Real.sqrt (a * Ps) ≤
      10 * (6 * Real.sqrt Crho + 1) * (4 * (KN + 96) + 1) * Real.sqrt (a / Ps) := by
    have haP : Real.sqrt (a * Ps) = Real.sqrt a * Real.sqrt Ps := Real.sqrt_mul ha.le Ps
    have hdiv : Real.sqrt (a / Ps) = Real.sqrt a / Real.sqrt Ps := Real.sqrt_div ha.le Ps
    have hC0' : 0 ≤ 10 * (6 * Real.sqrt Crho + 1) := by have := Crho_nonneg; positivity
    have hstep : 10 * (6 * Real.sqrt Crho + 1) * (1 + Z) / Real.sqrt (a * Ps) ≤
        10 * (6 * Real.sqrt Crho + 1) * ((4 * (KN + 96) + 1) * a) / Real.sqrt (a * Ps) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1Z hC0') (Real.sqrt_nonneg _)
    refine hstep.trans (le_of_eq ?_)
    rw [haP, hdiv]
    calc 10 * (6 * Real.sqrt Crho + 1) * ((4 * (KN + 96) + 1) * a) / (Real.sqrt a * Real.sqrt Ps)
        = 10 * (6 * Real.sqrt Crho + 1) * (4 * (KN + 96) + 1) * (a / Real.sqrt a) / Real.sqrt Ps := by
          ring
      _ = 10 * (6 * Real.sqrt Crho + 1) * (4 * (KN + 96) + 1) * Real.sqrt a / Real.sqrt Ps := by
          rw [Real.div_sqrt]
      _ = 10 * (6 * Real.sqrt Crho + 1) * (4 * (KN + 96) + 1) * (Real.sqrt a / Real.sqrt Ps) := by
          ring
  have hterm2 : 64 * Real.sqrt (1 / Ps ^ 12) ≤ Real.sqrt (a / Ps) := by
    have hPs_id : (1 : ℝ) / Ps ^ 12 = (1 / Ps ^ 6) ^ 2 := by ring
    rw [hPs_id, Real.sqrt_sq (by positivity), Real.sqrt_div ha.le Ps]
    have h64 : 64 * (1 / Ps ^ 6) ≤ 1 / Real.sqrt Ps := by
      have hsP : 0 < Real.sqrt Ps := Real.sqrt_pos.mpr hPs0
      have hsP_le : Real.sqrt Ps ≤ Ps := by
        calc Real.sqrt Ps ≤ Real.sqrt (Ps ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hP1])
          _ = Ps := Real.sqrt_sq hPs0.le
      have hPs5 : 64 ≤ Ps ^ 5 := by
        calc (64 : ℝ) ≤ Ps := hPs64
          _ ≤ Ps ^ 5 := le_self_pow₀ hP1 (by norm_num)
      rw [mul_one_div, div_le_div_iff₀ (by positivity) hsP]
      calc 64 * Real.sqrt Ps ≤ Ps ^ 5 * Ps := mul_le_mul hPs5 hsP_le hsP.le (by positivity)
        _ = 1 * Ps ^ 6 := by ring
    have ha1_sq : 1 ≤ Real.sqrt a := Real.one_le_sqrt.mpr (by linarith only [ha9])
    have h1 : 1 / Real.sqrt Ps ≤ Real.sqrt a / Real.sqrt Ps :=
      div_le_div_of_nonneg_right ha1_sq (Real.sqrt_nonneg _)
    linarith only [h64, h1]
  rw [hCcold]
  have hsum : (10 * (6 * Real.sqrt Crho + 1) * (4 * (KN + 96) + 1) + 1) * Real.sqrt (a / Ps) =
      10 * (6 * Real.sqrt Crho + 1) * (4 * (KN + 96) + 1) * Real.sqrt (a / Ps) +
        Real.sqrt (a / Ps) := by ring
  linarith only [hterm1, hterm2, hsum]

end ColumnFamily

/-! ### Theorem `interresv4:theorem` for the constructed family -/

section InterResTheorem

set_option maxHeartbeats 2000000 in
/-- **Theorem `interresv4:theorem` for the constructed family** (paper lines 8091–8233):
for any `ColdFamily K K'`, every `ν ∈ [1/2, 1)`, and every strip width `c_strip ∈ (0, 1/4]`
(in particular every `0 < c_strip ≤ 1/32` of the paper), there exist fixed `M, C, β₀ > 0` such
that for all `β ≥ β₀`, uniformly on `Re z ≥ -c_strip * a`, `M a ≤ R = |z| ≤ P_s² / a¹²`:
1. `z ∈ nonEig` for the thermal, fuel, and coupled operators (ordinary coupled resolvent `R z`
   exists);
2. (`interresv4:bound`) `‖R z‖ ≤ C / R + C √a (1 + a² / R)² R⁻³/⁴`;
3. (`interresv4:theorem`, polynomial-in-`a` consequence) `‖R z‖ ≤ 2 C (a + 1)³` with no positive
   power of `P_s`. -/
theorem interresv4_theorem_family {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') {ν c_strip : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hcs0 : 0 < c_strip) (hcs : c_strip ≤ 1 / 4) :
    ∃ M C β₀ : ℝ, 0 < M ∧ 0 < C ∧
      ∀ β ≥ β₀,
        ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile)
          (Γ Φ : ℂ → Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))
          (R : ℂ → (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)))
          (Ps : ℝ) (hPs : 0 < Ps),
          P.E = profE K K' β ν (mZero K K' β ν) ∧
          P.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
          P.μ ∈ Icc (0 : ℝ) 1 ∧
          (∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x *
            asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
          IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ ∧
          IsResolventOn (commonLin ha hν1 hν2.le P.Vm)
            (nonEig (commonLin ha hν1 hν2.le P.Vm)) Φ ∧
          IsResolventOn (coupledLin ha hν1 hν2.le P.Vm P.Bm
            (P.Cm (lt_of_lt_of_le (by norm_num) hν1))
            (P.Rm (lt_of_lt_of_le (by norm_num) hν1)))
            (nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm
              (P.Cm (lt_of_lt_of_le (by norm_num) hν1))
              (P.Rm (lt_of_lt_of_le (by norm_num) hν1)))) R ∧
          (∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν (mZero K K' β ν) ξ ≤
              asmW K K' β ν (mZero K K' β ν) ξm) ∧ Ps = asmP K K' β ν (mZero K K' β ν) ξm) ∧
          ∀ z : ℂ, -(c_strip * (mZero K K' β ν).2.2.2.1) ≤ z.re →
            M * (mZero K K' β ν).2.2.2.1 ≤ ‖z‖ →
            ‖z‖ ≤ Ps ^ 2 / (mZero K K' β ν).2.2.2.1 ^ 12 →
            z ∈ nonEig (ouGenLin ha) ∧
            z ∈ nonEig (commonLin ha hν1 hν2.le P.Vm) ∧
            z ∈ nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm
              (P.Cm (lt_of_lt_of_le (by norm_num) hν1))
              (P.Rm (lt_of_lt_of_le (by norm_num) hν1))) ∧
            ‖R z‖ ≤ C / ‖z‖ +
              C * Real.sqrt (mZero K K' β ν).2.2.2.1 *
                (1 + (mZero K K' β ν).2.2.2.1 ^ 2 / ‖z‖) ^ 2 * ‖z‖ ^ (-(3 / 4 : ℝ)) ∧
            ‖R z‖ ≤ 2 * C * ((mZero K K' β ν).2.2.2.1 + 1) ^ 3 := by
  have _ := hcs0
  have h1ν : 0 < 1 - ν := by linarith
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  obtain ⟨A_sec₁, β_sec, _, _, C_inv_sec, hAsec₁2, -, -, hCinv_sec0, hsec⟩ :=
    sectorcoupledv4_reduction_family hF hν1 hν2
  obtain ⟨A_sec₂, β_scol, C_col₂, hAsec₂2, hCcol₂0, hscol⟩ :=
    sector_column_family hF hν1 hν2
  set A_cut : ℝ := max A_sec₁ A_sec₂ with hAcutd
  set C₀ : ℝ := A_cut + 2 with hC₀d
  have hC₀ : 0 < C₀ := by rw [hC₀d, hAcutd]; linarith [le_max_left A_sec₁ A_sec₂]
  obtain ⟨β_tr, _, _, -, -, htr⟩ := transv4_family_wide_uniform hF hC₀
  obtain ⟨β_tcol, C_col₁, hCcol₁0, htcol⟩ := trans_column_family hF hν1 hν2 hC₀
  obtain ⟨β_a, ha_big⟩ := family_a_mu_large hF 9216 one_pos
  set M : ℝ := max (248832 / (1 - ν) + 2) 1000 with hMd
  have hM0 : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  set C_col : ℝ := max C_col₁ C_col₂ with hCcold
  have hCcol0 : 0 < C_col := lt_of_lt_of_le hCcol₁0 (le_max_left _ _)
  set C_BS : ℝ := max C_inv_sec (872 * rankOneConst / (1 - ν)) with hCBSd
  have hCBS0 : 0 < C_BS := lt_of_lt_of_le hCinv_sec0 (le_max_left _ _)
  set C : ℝ := max 176 (4032 * C_col * C_BS) with hCd
  have hC0 : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨M, C, max (max (max β_sec β_scol) (max β_tr β_tcol)) β_a, hM0, hC0, fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβ_sec, hβ_scol⟩, ⟨hβ_tr, hβ_tcol⟩⟩, hβ_a⟩ := hβ
  set a := (mZero K K' β ν).2.2.2.1
  obtain ⟨ha, Pr, Γ, Φ, R, Ps, hPs0, hPE, hPμ, hPμ0, hPF, HΓ, HΦ, HR, ⟨ξm, hξm, hmax, hPs_eq⟩,
    hsec_z⟩ := hsec β hβ_sec
  obtain ⟨_, Pr_tr, Γ_tr, Φ_tr, Ps_tr, hPs_tr0, hPE_tr, hPμ_tr, _, hPF_tr, HΓ_tr, HΦ_tr,
    ⟨ξm_tr, hξm_tr, hmax_tr, hPs_tr_eq⟩, -, htr_z⟩ := htr β hβ_tr ν hν1 hν2
  obtain ⟨_, Pr_tc, Φ_tc, Ps_tc, hPs_tc0, hPE_tc, hPμ_tc, _, hPF_tc, HΦ_tc,
    ⟨ξm_tc, hξm_tc, hmax_tc, hPs_tc_eq⟩, hFi_tc, hFm_tc, htcol_z⟩ := htcol β hβ_tcol
  obtain ⟨_, Pr_sc, Φ_sc, Ps_sc, hPs_sc0, hPE_sc, hPμ_sc, _, hPF_sc, HΦ_sc,
    ⟨ξm_sc, hξm_sc, hmax_sc, hPs_sc_eq⟩, hscol_z⟩ := hscol β hβ_scol
  obtain ⟨ha9, -, -⟩ := ha_big β hβ_a ν ⟨hν1, hν2.le⟩
  have ha1 : 1 ≤ a := by linarith
  -- Identify all `Ps` values and profile fields
  have hPs_tr : Ps_tr = Ps := by
    rw [hPs_tr_eq, hPs_eq]; unfold asmP
    rw [le_antisymm (hmax_tr ξm hξm) (hmax ξm_tr hξm_tr)]
  have hPs_tc : Ps_tc = Ps := by
    rw [hPs_tc_eq, hPs_eq]; unfold asmP
    rw [le_antisymm (hmax_tc ξm hξm) (hmax ξm_tc hξm_tc)]
  have hPs_sc : Ps_sc = Ps := by
    rw [hPs_sc_eq, hPs_eq]; unfold asmP
    rw [le_antisymm (hmax_sc ξm hξm) (hmax ξm_sc hξm_sc)]
  have hFi : IntegrableOn (fun x => ν⁻¹ * Pr.F x) (Ioi 0) :=
    hFi_tc.congr_fun (fun x _ => by dsimp only; rw [hPF_tc x, hPF x]) measurableSet_Ioi
  have hFm : ∫ x in Ioi 0, ν⁻¹ * Pr.F x ≤ 3 * Ps := by
    have heq : ∫ x in Ioi 0, ν⁻¹ * Pr.F x = ∫ x in Ioi 0, ν⁻¹ * Pr_tc.F x :=
      setIntegral_congr_fun measurableSet_Ioi fun x _ => by rw [hPF x, hPF_tc x]
    rw [heq, ← hPs_tc]; exact hFm_tc
  refine ⟨ha, Pr, Γ, Φ, R, Ps, hPs0, hPE, hPμ, hPμ0, hPF, HΓ, HΦ, HR, ⟨ξm, hξm, hmax, hPs_eq⟩,
    fun z hzre hzlo hzhi => ?_⟩
  have hre4 : -(a / 4) ≤ z.re := by
    have : c_strip * a ≤ (1 / 4) * a := mul_le_mul_of_nonneg_right hcs ha.le
    linarith
  have hR1000 : 1000 * a ≤ ‖z‖ := le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ha.le) hzlo
  have hRpos : 0 < ‖z‖ := by linarith
  have hR1 : 1 ≤ ‖z‖ := by linarith
  have hGood : (thermalData ha).Good z := ⟨by linarith, by linarith⟩
  -- Obtain `(hzΓ, hzΦ, hzL, huS, hW_bd, hcol_bd)` in both cases
  have hcases : z ∈ nonEig (ouGenLin ha) ∧
      z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) ∧
      z ∈ nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)) ∧
      IsUnit (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z)) ∧
      ‖Ring.inverse (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z))‖ ≤
        C_BS * (1 + a ^ 2 / ‖z‖) ^ 2 ∧
      ‖(Φ z).comp ((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))‖ ≤
        C_col * Real.sqrt (a / Ps) := by
    rcases le_or_gt ‖z‖ (A_cut * a ^ 2) with hlo | hhi
    · -- Case 1: `M a ≤ ‖z‖ ≤ A_cut a²`
      have hza_ge : ‖z‖ - a ≤ ‖z - (a : ℂ)‖ := by
        have h1 := norm_sub_norm_le z (a : ℂ)
        rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha] at h1
      have hza_le : ‖z - (a : ℂ)‖ ≤ ‖z‖ + a := by
        have h1 := norm_sub_le z (a : ℂ)
        rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha] at h1
      have hza_half : ‖z‖ / 2 ≤ ‖z - (a : ℂ)‖ := by linarith
      have hza_M : 248832 * a ≤ (1 - ν) * ‖z - (a : ℂ)‖ := by
        have hM1 : 248832 / (1 - ν) + 2 ≤ M := le_max_left _ _
        have h1 : (248832 / (1 - ν) + 2) * a ≤ ‖z‖ :=
          le_trans (mul_le_mul_of_nonneg_right hM1 ha.le) hzlo
        have h2 : 248832 / (1 - ν) * a ≤ ‖z - (a : ℂ)‖ := by linarith
        rw [div_mul_eq_mul_div, div_le_iff₀ h1ν] at h2
        linarith
      have hza_hi : ‖z - (a : ℂ)‖ ≤ C₀ * a ^ 2 := by
        rw [hC₀d]; nlinarith only [hza_le, hlo, ha9]
      obtain ⟨hzΓ, hzΦ_tr, -, huŠ_tr, huS_tr, hinvŠ_tr, -, -⟩ := htr_z z hre4 hza_M hza_hi
      obtain ⟨hzΦ, hSeq⟩ := schurOp_eq_of_profile ha hν1 hν2.le (by rw [hPE_tr, hPE])
        (by rw [hPμ_tr, hPμ]) (fun x => by rw [hPF_tr x, hPF x]) HΓ_tr HΓ HΦ_tr HΦ hzΓ hzΦ_tr
      have hUeq : gaugeU (a := a) (c₀ := innerC0) hPs_tr0 =
          gaugeU (a := a) (c₀ := innerC0) hPs0 := by subst hPs_tr; rfl
      rw [hUeq, hSeq] at huŠ_tr hinvŠ_tr
      rw [hSeq] at huS_tr
      have hzL := sector_coupled_nonEig Pr ha hν1 hν2.le HΓ HΦ hzΓ hzΦ huS_tr
      have hratio : (a ^ 2 + ‖z - (a : ℂ)‖) ^ 2 / ‖z - (a : ℂ)‖ ^ 2 ≤
          4 * (1 + a ^ 2 / ‖z‖) ^ 2 := by
        have hzap : 0 < ‖z - (a : ℂ)‖ := by linarith
        have h1 : (a ^ 2 + ‖z - (a : ℂ)‖) / ‖z - (a : ℂ)‖ = 1 + a ^ 2 / ‖z - (a : ℂ)‖ := by
          field_simp; ring
        have h2 : a ^ 2 / ‖z - (a : ℂ)‖ ≤ 2 * (a ^ 2 / ‖z‖) := by
          rw [mul_div_assoc', div_le_div_iff₀ hzap hRpos]; nlinarith only [hza_half, sq_nonneg a]
        have h3 : (a ^ 2 + ‖z - (a : ℂ)‖) / ‖z - (a : ℂ)‖ ≤ 2 * (1 + a ^ 2 / ‖z‖) := by linarith
        have h4 := pow_le_pow_left₀ (by positivity) h3 2
        rw [div_pow, mul_pow] at h4
        linarith [show (2 : ℝ) ^ 2 * (1 + a ^ 2 / ‖z‖) ^ 2 = 4 * (1 + a ^ 2 / ‖z‖) ^ 2 by ring]
      have hinvŠ_bd : ‖Ring.inverse (1 - conjU (gaugeU (a := a) (c₀ := innerC0) hPs0).symm
          (schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z)))‖ ≤ C_BS * (1 + a ^ 2 / ‖z‖) ^ 2 := by
        have hK0 : 0 ≤ 218 * rankOneConst / (1 - ν) := by have := rankOneConst_pos; positivity
        calc _ ≤ (218 * rankOneConst / (1 - ν)) * ((a ^ 2 + ‖z - (a : ℂ)‖) ^ 2 /
              ‖z - (a : ℂ)‖ ^ 2) := hinvŠ_tr
          _ ≤ (218 * rankOneConst / (1 - ν)) * (4 * (1 + a ^ 2 / ‖z‖) ^ 2) :=
              mul_le_mul_of_nonneg_left hratio hK0
          _ = (872 * rankOneConst / (1 - ν)) * (1 + a ^ 2 / ‖z‖) ^ 2 := by ring
          _ ≤ C_BS * (1 + a ^ 2 / ‖z‖) ^ 2 :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
      have hW_bd : ‖Ring.inverse (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z))‖ ≤
          C_BS * (1 + a ^ 2 / ‖z‖) ^ 2 := by
        set U := gaugeU (a := a) (c₀ := innerC0) hPs0
        obtain ⟨_, hinvU⟩ := conjU_isUnit U huŠ_tr
        have hS : conjU U (1 - conjU U.symm (schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z))) =
            1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z) := by
          rw [conjU_sub, conjU_one, conjU_symm_conjU]
        rw [hS] at hinvU; rw [hinvU]
        exact (norm_conjU_le U _).trans hinvŠ_bd
      obtain ⟨hzΦ_tc, hcol_tc⟩ := htcol_z z hre4 hza_M hza_hi
      have hCL_tc : commonLin ha hν1 hν2.le Pr_tc.Vm = commonLin ha hν1 hν2.le Pr.Vm :=
        commonLin_eq_of_profile ha hν1 hν2.le (by rw [hPE_tc, hPE]) (by rw [hPμ_tc, hPμ])
      have hΦ_tc_eq : Φ_tc z = Φ z := by
        have HΦ' : IsResolventOn (commonLin ha hν1 hν2.le Pr_tc.Vm)
            (nonEig (commonLin ha hν1 hν2.le Pr_tc.Vm)) Φ := by rw [hCL_tc]; exact HΦ
        exact isResolventOn_eq_at HΦ_tc HΦ' hzΦ_tc
      have hSr_tc_eq : ((Pr_tc.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) =
          (Pr.Sr hν0).op :=
        mult_op_eq_of_fun fun x => by
          show Real.sqrt (ν⁻¹ * Pr_tc.F x) = Real.sqrt (ν⁻¹ * Pr.F x); rw [hPF_tc x, hPF x]
      rw [hΦ_tc_eq, hSr_tc_eq, hPs_tc] at hcol_tc
      exact ⟨hzΓ, hzΦ, hzL, huS_tr, hW_bd, hcol_tc.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))⟩
    · -- Case 2: `A_cut a² < ‖z‖ ≤ Ps² / a¹²`
      have hlo₁ : A_sec₁ * a ^ 2 ≤ ‖z‖ := by
        have : A_sec₁ ≤ A_cut := le_max_left _ _
        nlinarith only [hhi, this, sq_nonneg a]
      have hlo₂ : A_sec₂ * a ^ 2 ≤ ‖z‖ := by
        have : A_sec₂ ≤ A_cut := le_max_right _ _
        nlinarith only [hhi, this, sq_nonneg a]
      have hre_sec : -((1 / 192 : ℝ) * ‖z‖) ≤ z.re := by nlinarith only [hre4, hR1000, ha9]
      obtain ⟨hzΓ, hzΦ, hzL, -, -, huS, -, hinvS⟩ :=
        hsec_z (1 / 192) (by norm_num) le_rfl z hre_sec hlo₁ hzhi
      have hW_bd : ‖Ring.inverse (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z))‖ ≤
          C_BS * (1 + a ^ 2 / ‖z‖) ^ 2 := by
        have h1 : (1 : ℝ) ≤ (1 + a ^ 2 / ‖z‖) ^ 2 := by
          have : 0 ≤ a ^ 2 / ‖z‖ := by positivity
          nlinarith only [this]
        calc _ ≤ C_inv_sec := hinvS
          _ ≤ C_BS := le_max_left _ _
          _ ≤ C_BS * (1 + a ^ 2 / ‖z‖) ^ 2 := le_mul_of_one_le_right hCBS0.le h1
      obtain ⟨hzΦ_sc, hcol_sc⟩ := hscol_z z hre4 hlo₂ (by rwa [hPs_sc])
      have hCL_sc : commonLin ha hν1 hν2.le Pr_sc.Vm = commonLin ha hν1 hν2.le Pr.Vm :=
        commonLin_eq_of_profile ha hν1 hν2.le (by rw [hPE_sc, hPE]) (by rw [hPμ_sc, hPμ])
      have hΦ_sc_eq : Φ_sc z = Φ z := by
        have HΦ' : IsResolventOn (commonLin ha hν1 hν2.le Pr_sc.Vm)
            (nonEig (commonLin ha hν1 hν2.le Pr_sc.Vm)) Φ := by rw [hCL_sc]; exact HΦ
        exact isResolventOn_eq_at HΦ_sc HΦ' hzΦ_sc
      have hSr_sc_eq : ((Pr_sc.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) =
          (Pr.Sr hν0).op :=
        mult_op_eq_of_fun fun x => by
          show Real.sqrt (ν⁻¹ * Pr_sc.F x) = Real.sqrt (ν⁻¹ * Pr.F x); rw [hPF_sc x, hPF x]
      rw [hΦ_sc_eq, hSr_sc_eq, hPs_sc] at hcol_sc
      exact ⟨hzΓ, hzΦ, hzL, huS, hW_bd, hcol_sc.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))⟩
  obtain ⟨hzΓ, hzΦ, hzL, huS, hW_bd, hcol_bd⟩ := hcases
  -- Combine scalar, row, column, and BS inverse bounds via `coupled_eq_elimSol` + `elim_bound_rc`
  obtain ⟨hΦn, hΓn, hKn, hΓrow, hKrow, -⟩ := kOp_point_bound Pr ha ha1 hν1 hν2.le hPμ0.1 hPμ0.2
    HΓ HΦ hGood hzΓ hzΦ
  have hμz : 3 * Pr.μ ≤ ‖z‖ := by linarith [hPμ0.2]
  have hsqrt3P : Real.sqrt (3 * Ps) ≤ 2 * Real.sqrt Ps := by
    rw [Real.sqrt_mul (by norm_num) Ps]
    have h3 : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    exact mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _)
  have hρΓ : ∀ x, ‖(Pr.Sr hν0).op (Γ z x)‖ ≤
      (128 * Real.sqrt Ps * ‖z‖ ^ (-(3 / 4 : ℝ))) * ‖x‖ := fun x => by
    have h1 := row_norm_of_point Pr ha hν0 (by positivity) (by positivity)
      (hΓrow x).1 (hΓrow x).2 hFi hFm
    refine h1.trans ?_
    calc 64 * ‖z‖ ^ (-(3 / 4 : ℝ)) * ‖x‖ * Real.sqrt (3 * Ps)
        ≤ 64 * ‖z‖ ^ (-(3 / 4 : ℝ)) * ‖x‖ * (2 * Real.sqrt Ps) :=
          mul_le_mul_of_nonneg_left hsqrt3P (by positivity)
      _ = 128 * Real.sqrt Ps * ‖z‖ ^ (-(3 / 4 : ℝ)) * ‖x‖ := by ring
  have hρK : ∀ x, ‖(Pr.Sr hν0).op (Γ z (x - Pr.ME.op (Φ z x)))‖ ≤
      (256 * Real.sqrt Ps * ‖z‖ ^ (-(3 / 4 : ℝ))) * ‖x‖ := fun x => by
    have h1 := row_norm_of_point Pr ha hν0 (by positivity) (by positivity)
      (hKrow x).1 (hKrow x).2 hFi hFm
    refine h1.trans ?_
    calc 128 * ‖z‖ ^ (-(3 / 4 : ℝ)) * ‖x‖ * Real.sqrt (3 * Ps)
        ≤ 128 * ‖z‖ ^ (-(3 / 4 : ℝ)) * ‖x‖ * (2 * Real.sqrt Ps) :=
          mul_le_mul_of_nonneg_left hsqrt3P (by positivity)
      _ = 256 * Real.sqrt Ps * ‖z‖ ^ (-(3 / 4 : ℝ)) * ‖x‖ := by ring
  have hκΦ : ∀ x, ‖Φ z ((Pr.Sr hν0).op x)‖ ≤ (C_col * Real.sqrt (a / Ps)) * ‖x‖ := fun x =>
    (((Φ z).comp (Pr.Sr hν0).op).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right hcol_bd (norm_nonneg x))
  have hκK : ∀ x, ‖Γ z ((Pr.Sr hν0).op x - Pr.ME.op (Φ z ((Pr.Sr hν0).op x)))‖ ≤
      (7 / 2 * C_col * Real.sqrt (a / Ps)) * ‖x‖ := fun x => by
    rw [frameOp_eq_kOp Pr ha hν1 hν2.le HΓ HΦ hGood hzΓ hzΦ hPμ0.1 hμz]
    calc ‖frameOp ha z hGood.ne_zero ν Pr.μ (Φ z ((Pr.Sr hν0).op x))‖
        ≤ 7 / 2 * ‖Φ z ((Pr.Sr hν0).op x)‖ :=
          norm_frameOp_apply_le ha hGood hν1 hν2.le hPμ0.1 hμz _
      _ ≤ 7 / 2 * (C_col * Real.sqrt (a / Ps) * ‖x‖) := by gcongr; exact hκΦ x
      _ = 7 / 2 * C_col * Real.sqrt (a / Ps) * ‖x‖ := by ring
  have hReq := coupled_eq_elimSol Pr ha hν1 hν2.le hν0 HΓ HΦ HR hzΓ hzΦ hzL huS
  have hR_bound : ‖R z‖ ≤ C / ‖z‖ +
      C * Real.sqrt a * (1 + a ^ 2 / ‖z‖) ^ 2 * ‖z‖ ^ (-(3 / 4 : ℝ)) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
    rw [hReq]
    have hrc := elim_bound_rc (Pr.Sr hν0) Pr.ME (Γ z) (Φ z)
      (Ring.inverse (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z)))
      hΦn hΓn (by positivity) hKn (by positivity) hρΓ (by positivity) hρK
      (by positivity) hκΦ (by positivity) hκK hW_bd hν1 hν2.le g
    refine hrc.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg g))
    have hsqrt_cancel : Real.sqrt (a / Ps) * Real.sqrt Ps = Real.sqrt a := by
      rw [Real.sqrt_div ha.le Ps, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hPs0).ne']
    have hterm_eq : (16 / ‖z‖ + (3 * (16 / ‖z‖) + 2 * (56 / ‖z‖)) +
        (C_col * Real.sqrt (a / Ps) + 7 / 2 * C_col * Real.sqrt (a / Ps)) *
          (C_BS * (1 + a ^ 2 / ‖z‖) ^ 2 *
            (3 * (128 * Real.sqrt Ps * ‖z‖ ^ (-(3 / 4 : ℝ))) +
              2 * (256 * Real.sqrt Ps * ‖z‖ ^ (-(3 / 4 : ℝ)))))) =
        176 / ‖z‖ + (4032 * C_col * C_BS) * Real.sqrt a * (1 + a ^ 2 / ‖z‖) ^ 2 *
          ‖z‖ ^ (-(3 / 4 : ℝ)) := by
      calc _ = 176 / ‖z‖ + (4032 * C_col * C_BS) * (Real.sqrt (a / Ps) * Real.sqrt Ps) *
            (1 + a ^ 2 / ‖z‖) ^ 2 * ‖z‖ ^ (-(3 / 4 : ℝ)) := by ring
        _ = _ := by rw [hsqrt_cancel]
    rw [hterm_eq]
    have hC1 : 176 ≤ C := le_max_left _ _
    have hC2 : 4032 * C_col * C_BS ≤ C := le_max_right _ _
    have hpart1 : 176 / ‖z‖ ≤ C / ‖z‖ := div_le_div_of_nonneg_right hC1 hRpos.le
    have hpart2 : (4032 * C_col * C_BS) * Real.sqrt a * (1 + a ^ 2 / ‖z‖) ^ 2 *
        ‖z‖ ^ (-(3 / 4 : ℝ)) ≤ C * Real.sqrt a * (1 + a ^ 2 / ‖z‖) ^ 2 * ‖z‖ ^ (-(3 / 4 : ℝ)) := by
      gcongr
    linarith
  -- Polynomial-in-`a` consequence (no positive power of `Ps`)
  have hR_poly : ‖R z‖ ≤ 2 * C * (a + 1) ^ 3 := by
    have hp1 : (1 + a ^ 2 / ‖z‖) ^ 2 ≤ (1 + a / M) ^ 2 := interres_polynomial ha hM0 hzlo
    have hM1 : 1 ≤ M := le_trans (by norm_num) (le_max_right _ _)
    have hp2 : (1 + a / M) ^ 2 ≤ (a + 1) ^ 2 := by
      have : a / M ≤ a := div_le_self ha.le hM1
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hsq_le : Real.sqrt a ≤ a + 1 := by
      calc Real.sqrt a ≤ Real.sqrt ((a + 1) ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [ha])
        _ = a + 1 := Real.sqrt_sq (by linarith only [ha])
    have hr1 : ‖z‖ ^ (-(3 / 4 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hR1 (by norm_num)
    have hinv1 : C / ‖z‖ ≤ C * (a + 1) ^ 3 := by
      have h1 : C / ‖z‖ ≤ C := div_le_self hC0.le hR1
      have h2 : (1 : ℝ) ≤ (a + 1) ^ 3 := one_le_pow₀ (by linarith only [ha])
      nlinarith only [h1, h2, hC0]
    have hsec1 : C * Real.sqrt a * (1 + a ^ 2 / ‖z‖) ^ 2 * ‖z‖ ^ (-(3 / 4 : ℝ)) ≤
        C * (a + 1) ^ 3 := by
      calc C * Real.sqrt a * (1 + a ^ 2 / ‖z‖) ^ 2 * ‖z‖ ^ (-(3 / 4 : ℝ))
          ≤ C * (a + 1) * (a + 1) ^ 2 * 1 :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hsq_le hC0.le) (hp1.trans hp2)
              (by positivity) (by positivity)) hr1 (by positivity) (by positivity)
        _ = C * (a + 1) ^ 3 := by ring
    linarith only [hR_bound, hinv1, hsec1]
  exact ⟨hzΓ, hzΦ, hzL, hR_bound, hR_poly⟩

end InterResTheorem

end ThermoBlowup.SpecChain
