/-
Copyright (c) 2026. All rights reserved.

# The localized fuel column in Hilbert–Schmidt form (Lemma `centralprojv4:fuelcolumn`)

The strip column (`column_strip`) is refined into its three pieces for every continuous strip
source (`column_strip_pieces`): the pointwise strip level, and the cold and hot integrals
controlled by the point values at `x_c` and `x_Z`. With the general row lemma
`hs_of_pieces` and the adjoint columns of the tail (`hs_of_adjoint_cols`) this gives the
Hilbert–Schmidt bound `‖Φ_z√r‖_HS ≤ Q₁√colFac + C_f√T` (`column_full_hs`), and with the explicit
scales `‖Φ_z√r‖_HS ≤ 7(W + 1) + C_f` (`column_core_hs`).
-/
import ThermoBlowup.CPColumnCore
import ThermoBlowup.HSPieces

open MeasureTheory Set Filter Topology Complex
open scoped ComplexConjugate InnerProductSpace ENNReal Real

namespace ThermoBlowup

section ColumnPieces

variable {a ν P c₀ Z δ M Qinf ch εE : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- The cold factor `3(4/B² + (256/π)s_cm_c + T²)/m_c` of `colFac`. -/
noncomputable def colKc (a ν xc : ℝ) (lam : ℂ) (T : ℝ) : ℝ :=
  3 * (4 / (‖lam / (2 * a)‖ * kumG (a * xc ^ 2 / (2 * ν))) ^ 2 +
    256 / π * (a * xc ^ 2 / (2 * ν)) * ouW a xc + T ^ 2) / ouW a xc

lemma colFac_split (a ν xc xZ : ℝ) (lam : ℂ) (T : ℝ) :
    colFac a ν xc xZ lam T = colKc a ν xc lam T + (xZ - xc) + 2 / (a * xZ) := by
  unfold colFac colKc; ring

lemma colKc_nonneg {a ν : ℝ} (ha : 0 ≤ a) (hν : 0 < ν) (xc : ℝ) (lam : ℂ) (T : ℝ) :
    0 ≤ colKc a ν xc lam T := by
  unfold colKc
  have := ouW_pos a xc
  have := Real.pi_pos
  positivity

set_option maxHeartbeats 4000000 in
/-- **The three pieces of the localized fuel column** for a continuous strip source. -/
theorem column_strip_pieces (Pr : CoupledProfile) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    {Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΦ : IsResolventOn (commonLin ha hν1 hν2.le Pr.Vm) (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) Φ)
    {z : ℂ} (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm))
    (B : BlockHyp a ν Pr.μ P c₀ Z δ M Qinf ch εE z Pr.E Pr.F)
    {εc L : ℝ} (hEcold : ∀ x ∈ Icc 0 (xof P c₀ (-Z)), Pr.E x ≤ εc)
    (hzL : ‖z - (Pr.μ : ℂ)‖ ≤ L)
    (hAc : ν⁻¹ * εc * xof P c₀ (-Z) * Real.exp (2 * (1 + 2 * (a + L + εc))) *
      (1 + (M + 2 * a)) * Real.exp (a * xof P c₀ (-Z) ^ 2 / (2 * ν)) ≤ 1 / 2)
    (hb : ‖(z - Pr.μ) / (2 * a)‖ ≤ 1 / 4)
    (hw : 16 * ‖(z - Pr.μ) / (2 * a)‖ *
      kumW ((z - Pr.μ) / (2 * a)) (a * xof P c₀ (-Z) ^ 2 / (2 * ν)) ≤ 1)
    (hB : 4 ≤ ‖(z - Pr.μ) / (2 * a)‖ * kumG (a * xof P c₀ (-Z) ^ 2 / (2 * ν)))
    (hsX : 12 ≤ a * xof P c₀ (-Z) ^ 2 / (2 * ν))
    (hs3 : 2 * (7 * (672 * Real.exp 6 + 12) + 12) ≤ (a * xof P c₀ (-Z) ^ 2 / (2 * ν)) ^ 3)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθa : 8 * θ ≤ a)
    (hre : ∀ x ∈ Ici (xof P c₀ Z),
      0 ≤ (z - Pr.μ).re + ((2 * a * θ - 4 * ν * θ ^ 2) * x ^ 2 - 2 * ν * θ))
    {h : ℝ → ℂ} (hh : Continuous h) (hhs : ∀ t, t ∉ Icc (-Z) Z → h t = 0) :
    (∀ x ∈ Icc (xof P c₀ (-Z)) (xof P c₀ Z), Real.exp (-(a * x ^ 2) / 4) *
        ‖ouRep ha (Φ z ((Pr.Sr B.hν0).op ((gaugeU (a := a) (c₀ := c₀) B.hP0).symm
          (toL2 hh hhs)))) x‖ ≤ colQ a ν P c₀ Z δ M Qinf ch εE ‖toL2 hh hhs‖) ∧
    (∫ x in Ioc 0 (xof P c₀ (-Z)), ouW a x * ‖ouRep ha (Φ z ((Pr.Sr B.hν0).op
        ((gaugeU (a := a) (c₀ := c₀) B.hP0).symm (toL2 hh hhs)))) x‖ ^ 2 ≤
      colKc a ν (xof P c₀ (-Z)) (z - Pr.μ) (coldT a L εc (coldDelta a ν M L εc (xof P c₀ (-Z)))) *
        (Real.exp (-(a * xof P c₀ (-Z) ^ 2) / 4) * ‖ouRep ha (Φ z ((Pr.Sr B.hν0).op
          ((gaugeU (a := a) (c₀ := c₀) B.hP0).symm (toL2 hh hhs)))) (xof P c₀ (-Z))‖) ^ 2) ∧
    (∫ x in Ioi (xof P c₀ Z), ouW a x * ‖ouRep ha (Φ z ((Pr.Sr B.hν0).op
        ((gaugeU (a := a) (c₀ := c₀) B.hP0).symm (toL2 hh hhs)))) x‖ ^ 2 ≤
      2 / (a * xof P c₀ Z) *
        (Real.exp (-(a * xof P c₀ Z ^ 2) / 4) * ‖ouRep ha (Φ z ((Pr.Sr B.hν0).op
          ((gaugeU (a := a) (c₀ := c₀) B.hP0).symm (toL2 hh hhs)))) (xof P c₀ Z)‖) ^ 2) := by
  have hν := B.hν0
  have hP0 := B.hP0
  have hZ0 := B.hZ0
  have hZZ : -Z ≤ Z := by linarith
  have ha64 := B.ha
  have hεE := B.hεE
  have hM1 := B.hM
  set μ := Pr.μ with hμd
  set Sr := Pr.Sr hν with hSrd
  set U := gaugeU (a := a) (c₀ := c₀) hP0 with hUd
  set hL := toL2 hh hhs with hhLd
  set Gv := Sr.op (U.symm hL) with hGvd
  set xc := xof P c₀ (-Z) with hxcd
  set xZ := xof P c₀ Z with hxZd
  set Gr : ℝ → ℂ := gaugeSrc a ν P c₀ Pr.F h with hGrd
  have hZP' : c₀ - P / 2 < -Z := by linarith [B.hZP, B.hc₀, le_abs_self c₀]
  have hGG : (Gv : ℝ → ℂ) =ᵐ[ouMeasure a] Gr := sr_gauge_ae (a := a) hP0 Sr hh hhs hZP'
  have hxc0 : 0 < xc := B.xc_pos
  have hxc1 : xc ≤ 1 := B.xc_le
  have hxZ1 : 1 ≤ xZ := B.xZ_ge
  have hxcZ : xc ≤ xZ := B.xof_mono hZZ
  have hhv : ∀ t, t ∉ Ioo (-Z) Z → h t = 0 := fun t ht => vanish_closed hh hhs ht
  have hGr0 : ∀ x ∈ Icc 0 xc, Gr x = 0 := fun x hx => gaugeSrc_zero_out B hhv (Or.inl hx.2)
  have hGrZ : ∀ x, xZ ≤ x → Gr x = 0 := fun x hx => gaugeSrc_zero_out B hhv (Or.inr hx)
  have hGrc : Continuous Gr := continuous_gaugeSrc B.hFc hh
  have hVm' : ∀ x, Pr.Vm.f x = μ - Pr.E x := fun x => rfl
  have hVc : Continuous Pr.Vm.f := continuous_const.sub B.hEc
  -- the domain element
  set u : ouDomain ha := ⟨Φ z Gv, HΦ.mem z hzΦ Gv⟩ with hud
  have huG : z • (u : 𝓗) - commonLin ha hν1 hν2.le Pr.Vm u = Gv := HΦ.right z hzΦ Gv
  set ur : ℝ → ℂ := ouRep ha (Φ z Gv) with hurd
  set ud : ℝ → ℂ := ouRepD ha (Φ z Gv) with hudd
  have hrepu := ouRep_spec ha (mem_formDomain_of_ouDomain ha u)
  have hdomu := ouRep_domain ha u
  have hurc : ContinuousOn ur (Ici 0) := hrepu.1
  have hurae : ((Φ z Gv : 𝓗) : ℝ → ℂ) =ᵐ[ouMeasure a] ur := hrepu.2.1
  have hurd' : ∀ x, 0 < x → HasDerivAt ur (ud x) x := hdomu.2.2.1
  have hsq := domain_sq_facts ha u hxc0.le
  have hsq0 := domain_sq_facts ha u le_rfl
  have hu₁ : ∀ x, 0 < x → HasDerivAt ud ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * ud x +
      (z - μ + Pr.E x) * ur x - Gr x)) x :=
    fun x hx => fuel_sol_classical ha hν1 hν2.le hVm' hVc u huG hGrc.continuousOn hGG hx
  -- the Robin data at `x_c`
  have hVx := B.hV xc ⟨le_rfl, hxc1⟩
  have hser : serSol ν a 0 (z - μ - a) xc ≠ 0 := by
    rw [sub_right_comm z (μ : ℂ) (a : ℂ)]; exact hVx.1
  set Hν := freeH1 ν a (z - μ - a) xc / freeH ν a (z - μ - a) xc with hHνd
  have hHν : Hν = evenV ν a (z - a - μ) xc + ((a * xc / ν : ℝ) : ℂ) := by
    rw [hHνd, freeH1_div_freeH hν hser, sub_right_comm z (μ : ℂ) (a : ℂ)]; rfl
  have hHc : 2 * Real.exp a * εE + a * xc / (2 * ν) ≤ Hν.re := by
    rw [hHν, Complex.add_re, Complex.ofReal_re]
    have h1 : -M ≤ (evenV ν a (z - a - μ) xc).re := by
      have := Complex.abs_re_le_norm (evenV ν a (z - a - μ) xc)
      have := neg_abs_le (evenV ν a (z - a - μ) xc).re
      linarith [hVx.2.2]
    have h2 : a / 4 ≤ a * xc / (2 * ν) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith [B.hν2, B.xc_ge]
    have h3 : a * xc / ν = 2 * (a * xc / (2 * ν)) := by field_simp
    rw [h3]
    linarith [B.hεEa, B.haM]
  have hHcn : ‖Hν‖ ≤ M + 2 * a := by
    rw [hHν]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have : a * xc / ν ≤ 2 * a := by rw [div_le_iff₀ hν]; nlinarith
    linarith [hVx.2.2]
  have hHne : freeH ν a (z - μ - a) xc ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') hser
  have hzμ : ‖z - (μ : ℂ)‖ ≤ M * a + 1 := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg B.hμ0]; linarith [B.hz, B.hμ1]
  have hR0 : 0 < 1 + M + 2 * a := by linarith
  -- the block Robin condition (as in `red_block_core`)
  set εb := εE * Real.exp (-((4 * M + 5) * a + 13)) / (2 * (1 + M + 2 * a) ^ 2) with hεbd
  have hεb0 : 0 ≤ εb := div_nonneg (mul_nonneg hεE (Real.exp_pos _).le) (by positivity)
  have hεbe : 2 * (1 + M + 2 * a) ^ 2 * εb = εE * Real.exp (-((4 * M + 5) * a + 13)) := by
    rw [hεbd]; field_simp
  have hεE1 : εE ≤ 1 / 2 := by
    have h1 : 1 ≤ Real.exp a := Real.one_le_exp (by linarith)
    nlinarith [B.hεEa, mul_le_mul_of_nonneg_right h1 hεE]
  have hεb1 : εb ≤ 1 / 4 := by
    have he1 : Real.exp (-((4 * M + 5) * a + 13)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h2 : 2 ≤ 2 * (1 + M + 2 * a) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left he1 hεE, mul_le_mul_of_nonneg_right h2 hεb0]
  have hAb := cold_defect_le (ν := ν) (εc := εb) (xc := xc) (L := M * a + 1) (h := ‖Hν‖) ha.le
    (by linarith) hν1 hxc0.le hxc1 hεE hεb0 hεb1 hεbe.le le_rfl (norm_nonneg _) hHcn
  have hA : ν⁻¹ * εb * xc * Real.exp (2 * (1 + 2 * (a + (M * a + 1) + εb))) * (1 + ‖Hν‖) *
      Real.exp (a * xc ^ 2 / (2 * ν)) ≤ 1 / 2 := by
    refine hAb.trans ?_
    rw [div_le_iff₀ hR0]
    nlinarith [hεE1]
  have hrob0 := fuel_cold_robin_gen ha hν1 hν2.le hVm' hVc B.hEc u huG hGrc.continuousOn hGG
    (ε := εb) (L := M * a + 1) hxc0.le hxc1 hGr0 (fun x _ => B.hE0 x) (fun x hx => B.hcold x hx)
    hzμ hHne hA
  have hrob : ‖ud xc - Hν * ur xc‖ ≤ 2 * Real.exp a * εE * ‖ur xc‖ := by
    refine hrob0.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have hR1 : 1 + ‖Hν‖ ≤ 1 + M + 2 * a := by linarith
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hAb (by norm_num)) hR1 (by positivity)
      (mul_nonneg (by norm_num) (div_nonneg hεE hR0.le))).trans ?_
    have e : 2 * (εE / (1 + M + 2 * a)) * (1 + M + 2 * a) = 2 * εE := by field_simp
    rw [e]
    have h1 : 1 ≤ Real.exp a := Real.one_le_exp (by linarith)
    nlinarith
  have hfuel : ∀ η ∈ Icc (-Z) Z, ‖fW a ν P c₀ (Kn a ν P c₀ Z) ur η -
      idealSol (fun t => (wB a ν P c₀ Z Pr.F t : ℂ) * h t) (-Z) Z η‖ ≤
      fuelD a P c₀ Z δ M Qinf ch εE * Real.sqrt (∫ t in (-Z)..Z, ‖h t‖ ^ 2) :=
    block_fuel B hh hhs hurd' hu₁ hsq.1 hsq.2.1 hsq.2.2 hrob hHc hHcn
  -- the sharp cold Robin defect
  have hεc0 : 0 ≤ εc := (B.hE0 0).trans (hEcold 0 ⟨le_rfl, hxc0.le⟩)
  have hAc' : ν⁻¹ * εc * xc * Real.exp (2 * (1 + 2 * (a + L + εc))) * (1 + ‖Hν‖) *
      Real.exp (a * xc ^ 2 / (2 * ν)) ≤ 1 / 2 := by
    refine le_trans ?_ hAc
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hrobc := fuel_cold_robin_gen ha hν1 hν2.le hVm' hVc B.hEc u huG hGrc.continuousOn hGG
    (ε := εc) (L := L) hxc0.le hxc1 hGr0 (fun x _ => B.hE0 x) hEcold hzL hHne hAc'
  have hD : ‖ud xc - ur xc / freeH ν a (z - μ - a) xc * freeH1 ν a (z - μ - a) xc‖ ≤
      coldDelta a ν M L εc xc * ‖ur xc‖ := by
    have e : ur xc / freeH ν a (z - μ - a) xc * freeH1 ν a (z - μ - a) xc = Hν * ur xc := by
      rw [hHνd]; ring
    rw [e]
    refine hrobc.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    unfold coldDelta
    have hR1 : 1 + ‖Hν‖ ≤ 1 + (M + 2 * a) := by linarith
    have hX0 : 0 ≤ ν⁻¹ * εc * xc * Real.exp (2 * (1 + 2 * (a + L + εc))) := by positivity
    have h1 : ν⁻¹ * εc * xc * Real.exp (2 * (1 + 2 * (a + L + εc))) * (1 + ‖Hν‖) *
        Real.exp (a * xc ^ 2 / (2 * ν)) ≤ ν⁻¹ * εc * xc *
          Real.exp (2 * (1 + 2 * (a + L + εc))) * (1 + (M + 2 * a)) *
          Real.exp (a * xc ^ 2 / (2 * ν)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR1 hX0) (Real.exp_pos _).le
    have h0 : 0 ≤ ν⁻¹ * εc * xc * Real.exp (2 * (1 + 2 * (a + L + εc))) * (1 + ‖Hν‖) *
        Real.exp (a * xc ^ 2 / (2 * ν)) := by positivity
    calc 2 * (ν⁻¹ * εc * xc * Real.exp (2 * (1 + 2 * (a + L + εc))) * (1 + ‖Hν‖) *
          Real.exp (a * xc ^ 2 / (2 * ν))) * (1 + ‖Hν‖)
        ≤ 2 * (ν⁻¹ * εc * xc * Real.exp (2 * (1 + 2 * (a + L + εc))) *
          (1 + (M + 2 * a)) * Real.exp (a * xc ^ 2 / (2 * ν))) * (1 + (M + 2 * a)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) hR1 (by positivity)
            (by positivity)
      _ = _ := rfl
  -- the strip level
  set Hn := Real.sqrt (∫ t in (-Z)..Z, ‖h t‖ ^ 2) with hHnd
  have hHnL : ‖hL‖ = Hn := norm_toL2 hZZ hh hhs
  set W := 6 * (1 + Z) * Real.sqrt Crho with hWd
  set D := fuelD a P c₀ Z δ M Qinf ch εE with hDd
  have hD0 : 0 ≤ D := fuelD_nonneg B
  have hσc : Continuous fun t => (wB a ν P c₀ Z Pr.F t : ℂ) * h t :=
    (Complex.continuous_ofReal.comp (continuous_wB B.hFc)).mul hh
  have hσs : ∀ t, t ∉ Icc (-Z) Z → (wB a ν P c₀ Z Pr.F t : ℂ) * h t = 0 :=
    fun t ht => by rw [hhs t ht, mul_zero]
  have hσb : ∀ t ∈ Icc (-Z) Z, ‖(wB a ν P c₀ Z Pr.F t : ℂ) * h t‖ ≤ 2 * uVec t * ‖h t‖ := by
    intro t ht
    obtain ⟨-, h0, h2⟩ := B.wB_bounds ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  have hideal := (idealSol_bounds hZ0 hσc hσs hh hσb).1
  have hQ : ∀ x ∈ Icc xc xZ, Real.exp (-(a * x ^ 2) / 4) * ‖ur x‖ ≤
      colQ a ν P c₀ Z δ M Qinf ch εE ‖hL‖ := by
    intro x hx
    obtain ⟨hηJ, hxη⟩ := B.eta_mem hx
    set η := c₀ + P * (x - 1) with hηd
    have h1 := hfuel η hηJ
    have h2 := hideal η hηJ
    have hfW : ‖fW a ν P c₀ (Kn a ν P c₀ Z) ur η‖ ≤ (W + D) * Hn := by
      have := norm_sub_norm_le (fW a ν P c₀ (Kn a ν P c₀ Z) ur η)
        (idealSol (fun t => (wB a ν P c₀ Z Pr.F t : ℂ) * h t) (-Z) Z η)
      nlinarith
    have hKn := Kn_natW (a := a) (P := P) (c₀ := c₀) (Z := Z) hν η
    have hnorm : ‖fW a ν P c₀ (Kn a ν P c₀ Z) ur η‖ = ν * Real.sqrt P *
        Real.exp (-(a * x ^ 2) / 4) * Real.exp (-tExp a ν P c₀ Z η) * ‖ur x‖ := by
      unfold fW
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hKn, hxη,
        abs_of_nonneg (by positivity)]
    obtain ⟨ht0, -, ht1⟩ := B.tExp_bounds hηJ
    have hsP : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP0
    have hνP : 0 < ν * Real.sqrt P := by positivity
    rw [hnorm] at hfW
    unfold colQ
    rw [hHnL]
    show Real.exp (-(a * x ^ 2) / 4) * ‖ur x‖ ≤ Real.exp (1 / 12) * (W + D) * Hn / (ν * Real.sqrt P)
    have e1 : Real.exp (-tExp a ν P c₀ Z η) * Real.exp (tExp a ν P c₀ Z η) = 1 := by
      rw [← Real.exp_add]; simp
    have hte : Real.exp (tExp a ν P c₀ Z η) ≤ Real.exp (1 / 12) := Real.exp_le_exp.mpr ht1
    rw [le_div_iff₀ hνP]
    have hWD : 0 ≤ (W + D) * Hn := by
      have : 0 ≤ W := by positivity
      have : 0 ≤ Hn := Real.sqrt_nonneg _
      positivity
    calc Real.exp (-(a * x ^ 2) / 4) * ‖ur x‖ * (ν * Real.sqrt P)
        = (ν * Real.sqrt P * Real.exp (-(a * x ^ 2) / 4) * Real.exp (-tExp a ν P c₀ Z η) *
            ‖ur x‖) * Real.exp (tExp a ν P c₀ Z η) := by
          rw [show ν * Real.sqrt P * Real.exp (-(a * x ^ 2) / 4) * Real.exp (-tExp a ν P c₀ Z η) *
            ‖ur x‖ * Real.exp (tExp a ν P c₀ Z η) = ν * Real.sqrt P * Real.exp (-(a * x ^ 2) / 4) *
            ‖ur x‖ * (Real.exp (-tExp a ν P c₀ Z η) * Real.exp (tExp a ν P c₀ Z η)) by ring, e1]
          ring
      _ ≤ ((W + D) * Hn) * Real.exp (1 / 12) :=
          mul_le_mul hfW hte (Real.exp_pos _).le hWD
      _ = Real.exp (1 / 12) * (W + D) * Hn := by ring
  -- the ODE pieces
  have hcold : ∀ x ∈ Ioc 0 xc, HasDerivAt ud ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * ud x +
      ((z - μ) + Pr.E x) * ur x)) x := by
    intro x hx
    have h := hu₁ x hx.1
    rw [hGr0 x ⟨hx.1.le, hx.2⟩, sub_zero] at h
    exact h
  have hhot : ∀ x ∈ Ici xZ, HasDerivAt ud ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * ud x +
      ((z - μ) + Pr.E x) * ur x)) x := by
    intro x hx
    have h := hu₁ x (lt_of_lt_of_le (by linarith) (mem_Ici.mp hx))
    rw [hGrZ x hx, sub_zero] at h
    exact h
  have hudc : ContinuousOn ud (Ici 0) := hdomu.1
  have hL0 : 0 ≤ L := (norm_nonneg _).trans hzL
  have hδD0 : 0 ≤ coldDelta a ν M L εc xc := by unfold coldDelta; positivity
  have hxZ0 : 0 < xZ := by linarith
  have hsubZ : Ioi xZ ⊆ Ioi xc := Ioi_subset_Ioi hxcZ
  have hlam : z - (μ : ℂ) - (a : ℂ) = (z - μ) - a := rfl
  -- the three pieces
  have hsub0 : Ioi xZ ⊆ Ioi 0 := Ioi_subset_Ioi (by linarith)
  refine ⟨hQ, ?_, ?_⟩
  · -- the cold piece
    set Bc := ‖(z - μ) / (2 * a)‖ * kumG (a * xc ^ 2 / (2 * ν)) with hBcd
    set Tc := coldT a L εc (coldDelta a ν M L εc xc) with hTcd
    have hcoldI : ∫ x in Ioc 0 xc, ouW a x * ‖ur x‖ ^ 2 ≤ 3 * ‖ur xc‖ ^ 2 *
        (4 / Bc ^ 2 + 256 / π * (a * xc ^ 2 / (2 * ν)) * ouW a xc + Tc ^ 2) := by
      rw [← intervalIntegral.integral_of_le hxc0.le]
      have h := cold_integral_bound ha hν1 hν2.le hxc0.le hxc1 hzL (fun x hx => hurd' x hx.1)
        hcold (hurc.mono Icc_subset_Ici_self) (hudc.mono Icc_subset_Ici_self)
        (fun x _ => B.hE0 x) hEcold hb hw hB hsX hs3 hδD0 hD
      refine h.trans ?_
      have h0 : 0 ≤ 3 * ‖ur xc‖ ^ 2 *
          (4 / Bc ^ 2 + 256 / π * (a * xc ^ 2 / (2 * ν)) * Real.exp (-(a * xc ^ 2 / 2)) +
            Tc ^ 2) := by
        have := Real.pi_pos
        positivity
      have e : Real.exp (-(a * xc ^ 2 / 2)) = ouW a xc := rfl
      rw [← e]
      calc xc * (3 * ‖ur xc‖ ^ 2 *
            (4 / Bc ^ 2 + 256 / π * (a * xc ^ 2 / (2 * ν)) * Real.exp (-(a * xc ^ 2 / 2)) +
              ((coldDelta a ν M L εc xc + 10 * εc / (1 + 2 * (a + L + εc))) *
                Real.exp (1 + 2 * (a + L + εc))) ^ 2))
          = xc * (3 * ‖ur xc‖ ^ 2 *
            (4 / Bc ^ 2 + 256 / π * (a * xc ^ 2 / (2 * ν)) * Real.exp (-(a * xc ^ 2 / 2)) +
              Tc ^ 2)) := by rw [hTcd]; rfl
        _ ≤ 1 * (3 * ‖ur xc‖ ^ 2 *
            (4 / Bc ^ 2 + 256 / π * (a * xc ^ 2 / (2 * ν)) * Real.exp (-(a * xc ^ 2 / 2)) +
              Tc ^ 2)) := mul_le_mul_of_nonneg_right hxc1 h0
        _ = _ := one_mul _
    have hmc : 0 < ouW a xc := ouW_pos a xc
    have e2 : (Real.exp (-(a * xc ^ 2) / 4) * ‖ur xc‖) ^ 2 = ouW a xc * ‖ur xc‖ ^ 2 := by
      rw [mul_pow, sqrt_ouW]
    rw [e2]
    refine hcoldI.trans (le_of_eq ?_)
    unfold colKc
    rw [← hBcd]
    field_simp
  · -- the hot piece
    have h := hot_integral_bound ha hν1 hν2 hxZ0 hθ0 hθa
      (fun x hx => hurd' x (lt_of_lt_of_le hxZ0 hx)) hhot B.hEc.continuousOn
      (fun x _ => B.hE0 x) (fun x _ => B.hEb x) hre (hsq0.1.mono_set hsub0)
      (hsq.2.1.mono_set hsubZ) (hsq.2.2.mono_set hsubZ)
    rw [mul_comm (2 / (a * xZ))]
    exact h


/-- A finite Hermite sum is represented by the corresponding sum of Hermite functions. -/
lemma coeFn_hermite_finsum (ha : 0 < a) (s : Finset ℕ) (c : ℕ → ℂ) :
    ((∑ n ∈ s, c n • hermiteBasis ha n : 𝓗) : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun x => ∑ n ∈ s, c n * (hermFun a n x : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℂ 2 (ouMeasure a)] with x hx
    rw [hx]; rfl
  | insert n s hn ih =>
    rw [Finset.sum_insert hn]
    filter_upwards [Lp.coeFn_add (c n • hermiteBasis ha n) (∑ m ∈ s, c m • hermiteBasis ha m),
      Lp.coeFn_smul (c n) (hermiteBasis ha n), hermiteBasis_apply ha n, ih] with x h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, Finset.sum_insert hn, smul_eq_mul]

set_option maxHeartbeats 16000000 in
/-- **Lemma `centralprojv4:fuelcolumn`** (Hilbert–Schmidt form):
`‖Φ_z√r‖_HS ≤ Q₁√colFac + C_f√T`. -/
theorem column_full_hs (Pr : CoupledProfile) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    {Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΦ : IsResolventOn (commonLin ha hν1 hν2.le Pr.Vm) (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) Φ)
    {z : ℂ} (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm))
    (B : BlockHyp a ν Pr.μ P c₀ Z δ M Qinf ch εE z Pr.E Pr.F)
    {εc L : ℝ} (hEcold : ∀ x ∈ Icc 0 (xof P c₀ (-Z)), Pr.E x ≤ εc)
    (hzL : ‖z - (Pr.μ : ℂ)‖ ≤ L)
    (hAc : ν⁻¹ * εc * xof P c₀ (-Z) * Real.exp (2 * (1 + 2 * (a + L + εc))) *
      (1 + (M + 2 * a)) * Real.exp (a * xof P c₀ (-Z) ^ 2 / (2 * ν)) ≤ 1 / 2)
    (hb : ‖(z - Pr.μ) / (2 * a)‖ ≤ 1 / 4)
    (hw : 16 * ‖(z - Pr.μ) / (2 * a)‖ *
      kumW ((z - Pr.μ) / (2 * a)) (a * xof P c₀ (-Z) ^ 2 / (2 * ν)) ≤ 1)
    (hB : 4 ≤ ‖(z - Pr.μ) / (2 * a)‖ * kumG (a * xof P c₀ (-Z) ^ 2 / (2 * ν)))
    (hsX : 12 ≤ a * xof P c₀ (-Z) ^ 2 / (2 * ν))
    (hs3 : 2 * (7 * (672 * Real.exp 6 + 12) + 12) ≤ (a * xof P c₀ (-Z) ^ 2 / (2 * ν)) ^ 3)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθa : 8 * θ ≤ a)
    (hre : ∀ x ∈ Ici (xof P c₀ Z),
      0 ≤ (z - Pr.μ).re + ((2 * a * θ - 4 * ν * θ ^ 2) * x ^ 2 - 2 * ν * θ))
    {Z₁ T Cf : ℝ} (hZ₁ : 0 ≤ Z₁) (hZ₁Z : Z₁ + 1 ≤ Z)
    (hTi : IntegrableOn (fun x => ν⁻¹ * Pr.F x) (Ioi 0 ∩ tailSet P c₀ Z₁))
    (hT : ∫ x in Ioi 0 ∩ tailSet P c₀ Z₁, ν⁻¹ * Pr.F x ≤ T) (hCf0 : 0 ≤ Cf)
    (hΦadj : ∀ g, ContinuousLinearMap.adjoint (Φ z) g ∈ formDomain ha ∧
      ∀ y, 0 ≤ y → ‖conjRep ha (ContinuousLinearMap.adjoint (Φ z) g) y‖ ≤ Cf * ‖g‖) :
    BasisTrace.IsHS (hermiteBasis ha) ((Φ z).comp ((Pr.Sr B.hν0).op : 𝓗 →L[ℂ] 𝓗)) ∧
    BasisTrace.hsNorm (hermiteBasis ha) ((Φ z).comp ((Pr.Sr B.hν0).op : 𝓗 →L[ℂ] 𝓗)) ≤
      colQ a ν P c₀ Z δ M Qinf ch εE 1 * Real.sqrt (colFac a ν (xof P c₀ (-Z)) (xof P c₀ Z)
        (z - Pr.μ) (coldT a L εc (coldDelta a ν M L εc (xof P c₀ (-Z))))) +
        Cf * Real.sqrt T := by
  have hν := B.hν0
  have hP0 := B.hP0
  have hZ0 := B.hZ0
  set Sr := Pr.Sr hν with hSrd
  set U := gaugeU (a := a) (c₀ := c₀) hP0 with hUd
  set xc := xof P c₀ (-Z) with hxcd
  set xZ := xof P c₀ Z with hxZd
  set Tc := coldT a L εc (coldDelta a ν M L εc xc) with hTcd
  set Q₁ := colQ a ν P c₀ Z δ M Qinf ch εE 1 with hQ₁d
  have hxc0 : 0 < xc := B.xc_pos
  have hxZ1 : 1 ≤ xZ := B.xZ_ge
  have hxcZ : xc ≤ xZ := B.xof_mono (by linarith)
  have hQ₁0 : 0 ≤ Q₁ := colQ_nonneg B
  have hZP' : c₀ - P / 2 < -Z := by linarith [B.hZP, B.hc₀, le_abs_self c₀]
  -- the cutoff in `x`
  set χ : ℝ → ℝ := fun x => cutχ Z₁ (gEta P c₀ x) with hχd
  have hχm : Measurable χ := (continuous_cutχ Z₁).measurable.comp measurable_gEta
  have hχb : ∀ x, |χ x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (cutχ_nonneg _ _)]; exact cutχ_le_one _ _
  have h1χb : ∀ x, |1 - χ x| ≤ 1 := fun x => by
    have h0 := cutχ_nonneg Z₁ (gEta P c₀ x)
    have h1 := cutχ_le_one Z₁ (gEta P c₀ x)
    rw [abs_of_nonneg (by simp only [hχd]; linarith)]
    simp only [hχd]; linarith
  set Mχ := mulOp (μ := ouMeasure a) χ hχm zero_le_one hχb with hMχd
  set M1χ := mulOp (μ := ouMeasure a) (fun x => 1 - χ x) (measurable_const.sub hχm) zero_le_one
    h1χb with hM1χd
  set A₁ := (Φ z).comp ((Sr.op : 𝓗 →L[ℂ] 𝓗).comp Mχ) with hA₁d
  set A₂ := (Φ z).comp ((Sr.op : 𝓗 →L[ℂ] 𝓗).comp M1χ) with hA₂d
  have hsum : (Φ z).comp (Sr.op : 𝓗 →L[ℂ] 𝓗) = A₁ + A₂ := by
    ext1 g
    simp only [hA₁d, hA₂d, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply]
    rw [← map_add, ← map_add]
    congr 2
    apply Lp.ext
    filter_upwards [mulOp_ae (μ := ouMeasure a) χ hχm zero_le_one hχb g,
      mulOp_ae (μ := ouMeasure a) (fun x => 1 - χ x) (measurable_const.sub hχm) zero_le_one h1χb g,
      Lp.coeFn_add (Mχ g) (M1χ g)] with x h1 h2 h3
    rw [h3, Pi.add_apply, h1, h2]; push_cast; ring
  -- the strip sources of finite Hermite sums
  have hsrc : ∀ (s : Finset ℕ) (c : ℕ → ℂ), ∃ (h : ℝ → ℂ) (hh : Continuous h)
      (hhs : ∀ t, t ∉ Icc (-Z) Z → h t = 0),
      A₁ (∑ n ∈ s, c n • hermiteBasis ha n) = Φ z (Sr.op (U.symm (toL2 hh hhs))) ∧
      ‖toL2 hh hhs‖ ≤ ‖∑ n ∈ s, c n • hermiteBasis ha n‖ := by
    intro s c
    set g := ∑ n ∈ s, c n • hermiteBasis ha n with hgd
    set gc : ℝ → ℂ := fun x => ∑ n ∈ s, c n * (hermFun a n x : ℂ) with hgcd
    have hgcc : Continuous gc := continuous_finsetSum _ fun n _ =>
      continuous_const.mul (Complex.continuous_ofReal.comp (continuous_hermFun a n))
    set h : ℝ → ℂ := fun η => ((cutχ Z₁ η : ℝ) : ℂ) *
      ((Real.sqrt (ouW a (1 + (η - c₀) / P) / P) : ℝ) : ℂ) * gc (1 + (η - c₀) / P) with hhd
    have hhc : Continuous h := by
      have h1 : Continuous fun η : ℝ => 1 + (η - c₀) / P := by fun_prop
      have h2 : Continuous fun η : ℝ => Real.sqrt (ouW a (1 + (η - c₀) / P) / P) :=
        (((continuous_ouW a).comp h1).div_const P).sqrt
      exact ((Complex.continuous_ofReal.comp (continuous_cutχ Z₁)).mul
        (Complex.continuous_ofReal.comp h2)).mul (hgcc.comp h1)
    have hout : ∀ t, Z₁ + 1 ≤ |t| → h t = 0 := fun t ht => by
      simp only [hhd]; rw [cutχ_eq_zero ht]; simp
    have hhs : ∀ t, t ∉ Icc (-Z) Z → h t = 0 := fun t ht => by
      refine hout t ?_
      by_contra hlt
      push_neg at hlt
      apply ht
      constructor <;> linarith [neg_abs_le t, le_abs_self t]
    have hU : toL2 hhc hhs = U (Mχ g) := by
      apply Lp.ext
      filter_upwards [toL2_ae hhc hhs, gaugeU_ae (c₀ := c₀) hP0 (Mχ g),
        ae_comp_gXi (c₀ := c₀) hP0 (mulOp_ae (μ := ouMeasure a) χ hχm zero_le_one hχb g),
        ae_comp_gXi (c₀ := c₀) hP0 (coeFn_hermite_finsum ha s c)] with η h1 h2 h3 h4
      rw [h1, h2]
      unfold uFun
      rw [h3]
      rw [h4]
      simp only [hχd, gEta_gXi hP0]
      by_cases hη : c₀ - P / 2 ≤ η
      · rw [gXi_of_ge hη, gXi'_of_ge hη]
        simp only [hhd, hgcd]
        rw [show 1 / P * ouW a (1 + (η - c₀) / P) = ouW a (1 + (η - c₀) / P) / P by ring]
        ring
      · have hη' : η < c₀ - P / 2 := not_le.mp hη
        have hz0 : Z₁ + 1 ≤ |η| := by
          rw [abs_of_neg (by linarith)]; linarith
        rw [hout η hz0, cutχ_eq_zero hz0]
        simp
    refine ⟨h, hhc, hhs, ?_, ?_⟩
    · show Φ z (Sr.op (Mχ g)) = Φ z (Sr.op (U.symm (toL2 hhc hhs)))
      rw [hU, LinearIsometryEquiv.symm_apply_apply]
    · rw [hU, LinearIsometryEquiv.norm_map]
      refine (norm_mulOp_apply_le (a := a) hχm zero_le_one hχb g).trans ?_
      rw [one_mul]
  have hpieces := fun (h : ℝ → ℂ) (hh : Continuous h) (hhs : ∀ t, t ∉ Icc (-Z) Z → h t = 0) =>
    column_strip_pieces Pr ha hν1 hν2 HΦ hzΦ B hEcold hzL hAc hb hw hB hsX hs3 hθ0 hθa hre hh hhs
  -- the strip part
  have hA₁f : ∀ g, A₁ g ∈ formDomain ha := fun g =>
    mem_formDomain_of_ouDomain ha ⟨_, HΦ.mem z hzΦ _⟩
  have hsingle : ∀ n, (∑ m ∈ ({n} : Finset ℕ), (fun _ => (1 : ℂ)) m • hermiteBasis ha m) =
      hermiteBasis ha n := fun n => by simp
  have hKc0 : 0 ≤ colKc a ν xc (z - Pr.μ) Tc := colKc_nonneg ha.le hν _ _ _
  have hKh0 : 0 ≤ 2 / (a * xZ) := by positivity
  obtain ⟨hIs₁, hN₁⟩ := hs_of_pieces ha A₁ hA₁f hxc0.le hxcZ hQ₁0 hKc0 hKh0
    (fun s c x hx => by
      obtain ⟨h, hh, hhs, heq, hn⟩ := hsrc s c
      have hp := (hpieces h hh hhs).1 x hx
      rw [heq]
      refine hp.trans ?_
      rw [colQ_eq]
      exact mul_le_mul_of_nonneg_left hn hQ₁0)
    (fun n => by
      obtain ⟨h, hh, hhs, heq, -⟩ := hsrc {n} (fun _ => 1)
      rw [hsingle] at heq
      rw [heq]
      exact (hpieces h hh hhs).2.1)
    (fun n => by
      obtain ⟨h, hh, hhs, heq, -⟩ := hsrc {n} (fun _ => 1)
      rw [hsingle] at heq
      rw [heq]
      exact (hpieces h hh hhs).2.2)
  -- the tail part through the columns of the adjoint
  have hrow : ∀ y, 0 ≤ y → ∃ k : 𝓗, ‖k‖ ^ 4 ≤ Cf ^ 4 ∧
      ∀ g, conjRep ha (ContinuousLinearMap.adjoint (Φ z) g) y = inner ℂ k g := by
    intro y hy
    refine point_kernel_row ha (ContinuousLinearMap.adjoint (Φ z)) (fun g => (hΦadj g).1) hy
      (by positivity) (fun g => ?_)
    have := (hΦadj g).2 y hy
    calc ‖conjRep ha (ContinuousLinearMap.adjoint (Φ z) g) y‖ ^ 4 ≤ (Cf * ‖g‖) ^ 4 :=
          pow_le_pow_left₀ (norm_nonneg _) this 4
      _ = Cf ^ 4 * ‖g‖ ^ 4 := by ring
  choose! J hJn hJ using hrow
  have hJn' : ∀ y, 0 ≤ y → ‖J y‖ ≤ Cf := fun y hy =>
    (pow_le_pow_iff_left₀ (norm_nonneg _) hCf0 (by norm_num)).mp (hJn y hy)
  have hMs : ContinuousLinearMap.adjoint (Sr.op : 𝓗 →L[ℂ] 𝓗) = Sr.op :=
    adjoint_mulOp' Sr.f Sr.meas Sr.K0 Sr.bound
  have hM1 : ContinuousLinearMap.adjoint M1χ = M1χ := adjoint_mulOp' _ _ _ _
  have hA₂adj : ∀ g, ContinuousLinearMap.adjoint A₂ g =
      M1χ (Sr.op (ContinuousLinearMap.adjoint (Φ z) g)) := by
    intro g
    simp only [hA₂d, ContinuousLinearMap.adjoint_comp, hMs, hM1, ContinuousLinearMap.comp_apply]
  set w : ℝ → ℝ := fun y => (1 - χ y) * Sr.f y with hwd
  have hcol : ∀ g, ∀ᵐ y ∂(volume.restrict (Ioi 0)),
      (Real.exp (-(a * y ^ 2) / 4) : ℂ) * (ContinuousLinearMap.adjoint A₂ g : ℝ → ℂ) y =
        inner ℂ ((w y : ℂ) • J y) g := by
    intro g
    obtain ⟨-, hrep, -⟩ := ouRep_spec ha (hΦadj g).1
    have e1 := mulOp_ae (μ := ouMeasure a) (fun x => 1 - χ x) (measurable_const.sub hχm)
      zero_le_one h1χb (Sr.op (ContinuousLinearMap.adjoint (Φ z) g))
    have e2 := Sr.op_ae (μ := ouMeasure a) (ContinuousLinearMap.adjoint (Φ z) g)
    filter_upwards [ae_restrict_of_ae_ouMeasure (a := a) e1,
      ae_restrict_of_ae_ouMeasure (a := a) e2, ae_restrict_of_ae_ouMeasure (a := a) hrep,
      ae_restrict_mem measurableSet_Ioi] with y h1 h2 h3 hy
    rw [hA₂adj, h1, h2, h3, inner_smul_left, ← hJ y (le_of_lt hy) g, Complex.conj_ofReal]
    unfold conjRep
    simp only [hwd]
    push_cast
    ring
  -- the tail weight
  have hxZ12 : 1 / 2 ≤ xof P c₀ (-Z₁) := le_trans B.xc_ge (B.xof_mono (by linarith))
  have hχ1 : ∀ y, 0 < y → y ∉ tailSet P c₀ Z₁ → χ y = 1 := by
    intro y hy hyt
    simp only [tailSet, mem_union, mem_Iic, mem_Ici, not_or, not_le] at hyt
    have hy12 : 1 / 2 ≤ y := le_trans hxZ12 hyt.1.le
    simp only [hχd]
    rw [gEta_of_ge hy12]
    apply cutχ_eq_one
    have h1 := hyt.1
    have h2 := hyt.2
    unfold xof at h1 h2
    rw [abs_le]
    constructor
    · have : (-Z₁ - c₀) / P < y - 1 := by linarith
      rw [div_lt_iff₀ hP0] at this; nlinarith
    · have : y - 1 < (Z₁ - c₀) / P := by linarith
      rw [lt_div_iff₀ hP0] at this; nlinarith
  have hSq : ∀ x, Sr.f x ^ 2 = ν⁻¹ * Pr.F x := fun x => by
    show Real.sqrt (ν⁻¹ * Pr.F x) ^ 2 = _
    rw [Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hν.le) (Pr.hF0 x))]
  have hpt : ∀ y ∈ Ioi (0 : ℝ), ENNReal.ofReal (‖(w y : ℂ) • J y‖ ^ 2) ≤
      ENNReal.ofReal (Cf ^ 2 * (tailSet P c₀ Z₁).indicator (fun x => ν⁻¹ * Pr.F x) y) := by
    intro y hy
    apply ENNReal.ofReal_le_ofReal
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have hJy := hJn' y (le_of_lt hy)
    have hJ2 : ‖J y‖ ^ 2 ≤ Cf ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hJy 2
    by_cases hyt : y ∈ tailSet P c₀ Z₁
    · rw [Set.indicator_of_mem hyt]
      have hw2 : w y ^ 2 ≤ ν⁻¹ * Pr.F y := by
        simp only [hwd]
        rw [mul_pow, hSq]
        have h0 := cutχ_nonneg Z₁ (gEta P c₀ y)
        have h1 := cutχ_le_one Z₁ (gEta P c₀ y)
        have h2 : (1 - χ y) ^ 2 ≤ 1 := by
          simp only [hχd]; nlinarith
        have h3 : 0 ≤ ν⁻¹ * Pr.F y := mul_nonneg (inv_nonneg.mpr hν.le) (Pr.hF0 y)
        nlinarith
      have hw0 : 0 ≤ w y ^ 2 := sq_nonneg _
      nlinarith
    · rw [Set.indicator_of_notMem hyt]
      have : w y = 0 := by simp only [hwd]; rw [hχ1 y hy hyt]; ring
      rw [this]; simp
  have hind : IntegrableOn ((tailSet P c₀ Z₁).indicator (fun x => ν⁻¹ * Pr.F x)) (Ioi 0) := by
    rw [IntegrableOn, integrable_indicator_iff (measurableSet_tailSet P c₀ Z₁),
      IntegrableOn, Measure.restrict_restrict (measurableSet_tailSet P c₀ Z₁), inter_comm]
    exact hTi
  have hint : ∫⁻ y in Ioi 0, ENNReal.ofReal (‖(w y : ℂ) • J y‖ ^ 2) ≤
      ENNReal.ofReal (Cf ^ 2 * T) := by
    refine (setLIntegral_mono' measurableSet_Ioi hpt).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hind.const_mul (Cf ^ 2))
      (ae_of_all _ fun y => mul_nonneg (sq_nonneg _) (Set.indicator_nonneg
        (fun x _ => mul_nonneg (inv_nonneg.mpr hν.le) (Pr.hF0 x)) y))]
    apply ENNReal.ofReal_le_ofReal
    rw [integral_const_mul, setIntegral_indicator (measurableSet_tailSet P c₀ Z₁)]
    exact mul_le_mul_of_nonneg_left hT (sq_nonneg _)
  have hT0 : 0 ≤ T := le_trans (setIntegral_nonneg (measurableSet_Ioi.inter
    (measurableSet_tailSet P c₀ Z₁)) fun x _ => mul_nonneg (inv_nonneg.mpr hν.le) (Pr.hF0 x)) hT
  obtain ⟨hIs₂, hN₂⟩ := hs_of_adjoint_cols ha A₂ (fun y => (w y : ℂ) • J y) hcol
    (by positivity) hint
  -- the sum
  obtain ⟨hIs, hN⟩ := hsNorm_add_le (hermiteBasis ha) hIs₁ hIs₂
  rw [hsum]
  refine ⟨hIs, hN.trans (add_le_add ?_ ?_)⟩
  · rw [colFac_split]; exact hN₁
  · rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hCf0] at hN₂; exact hN₂

end ColumnPieces

section ColumnCoreHS

variable {a ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

set_option maxHeartbeats 4000000 in
/-- **Lemma `centralprojv4:fuelcolumn`** in Hilbert–Schmidt form with the explicit scales:
`‖Φ_z√r‖_HS ≤ 7(W + 1) + C_f`, `W = 6(1 + Z)√C_ρ`. -/
theorem column_core_hs (Pr : CoupledProfile) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    {Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΦ : IsResolventOn (commonLin ha hν1 hν2.le Pr.Vm) (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) Φ)
    {z : ℂ} (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm)) {Ps Z C Cf0 : ℝ}
    (B : BlockHyp a ν Pr.μ Ps innerC0 Z (3 * C * a ^ 6 / Ps) 8 (1 / 2) (1 / 9) (1 / Ps ^ 13) z
      Pr.E Pr.F)
    (hPs1 : 1 ≤ Ps) (ha400 : 400 ≤ a) (hPup : Ps ≤ 2 * Pstar a) (hPstar : Pstar a ≤ 2 * Ps)
    (hD1 : fuelD a Ps innerC0 Z (3 * C * a ^ 6 / Ps) 8 (1 / 2) (1 / 9) (1 / Ps ^ 13) ≤ 1)
    (hEcold : ∀ x ∈ Icc 0 (xof Ps innerC0 (-Z)), Pr.E x ≤ Real.exp (-(42 * a)))
    (hxcl : 1 - 1 / a ^ 2 ≤ xof Ps innerC0 (-Z))
    (hzL : ‖z - (Pr.μ : ℂ)‖ ≤ 1)
    (hb' : ‖(z - Pr.μ) / (2 * a)‖ ≤ 1 / 4)
    (hw' : 16 * ‖(z - Pr.μ) / (2 * a)‖ *
      kumW ((z - Pr.μ) / (2 * a)) (a * xof Ps innerC0 (-Z) ^ 2 / (2 * ν)) ≤ 1)
    (hB' : 4 ≤ ‖(z - Pr.μ) / (2 * a)‖ * kumG (a * xof Ps innerC0 (-Z) ^ 2 / (2 * ν)))
    (hsX' : 12 ≤ a * xof Ps innerC0 (-Z) ^ 2 / (2 * ν))
    (hs3' : 2 * (7 * (672 * Real.exp 6 + 12) + 12) ≤ (a * xof Ps innerC0 (-Z) ^ 2 / (2 * ν)) ^ 3)
    (h8 : 8 * (‖z‖ + Pr.μ) ≤ a ^ 2)
    (hTi : IntegrableOn (fun x => ν⁻¹ * Pr.F x) (Ioi 0 ∩ tailSet Ps innerC0 (Z - 1)))
    (hT : ∫ x in Ioi 0 ∩ tailSet Ps innerC0 (Z - 1), ν⁻¹ * Pr.F x ≤ 1 / Ps ^ 20)
    (hCf00 : 0 ≤ Cf0)
    (hΦadj : ∀ g, ContinuousLinearMap.adjoint (Φ z) g ∈ formDomain ha ∧
      ∀ y, 0 ≤ y → ‖conjRep ha (ContinuousLinearMap.adjoint (Φ z) g) y‖ ≤ Cf0 * Ps ^ 4 * ‖g‖) :
    BasisTrace.IsHS (hermiteBasis ha) ((Φ z).comp ((Pr.Sr B.hν0).op : 𝓗 →L[ℂ] 𝓗)) ∧
    BasisTrace.hsNorm (hermiteBasis ha) ((Φ z).comp ((Pr.Sr B.hν0).op : 𝓗 →L[ℂ] 𝓗)) ≤
      7 * (6 * (1 + Z) * Real.sqrt Crho + 1) + Cf0 := by
  have hν0 : 0 < ν := by linarith
  have hPs0 : 0 < Ps := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hZ21 := B.hZ
  have hxc1 : xof Ps innerC0 (-Z) ≤ 1 := B.xc_le
  have hxc0 : 0 < xof Ps innerC0 (-Z) := B.xc_pos
  have hxZ1 : 1 ≤ xof Ps innerC0 Z := B.xZ_ge
  have hxZ2 : xof Ps innerC0 Z ≤ 3 / 2 := B.xZ_le
  have hxcZ : xof Ps innerC0 (-Z) ≤ xof Ps innerC0 Z := B.xof_mono (by linarith)
  set εc := Real.exp (-(42 * a)) with hεcd
  have hεc0 : 0 ≤ εc := (Real.exp_pos _).le
  have hεc1 : εc ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hx2 : 1 - 2 / a ^ 2 ≤ xof Ps innerC0 (-Z) ^ 2 := by
    have h0 : 0 ≤ 1 - 1 / a ^ 2 := by
      have : 1 / a ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
      linarith
    have h1 := pow_le_pow_left₀ h0 hxcl 2
    have h2 : (1 - 1 / a ^ 2) ^ 2 = 1 - 2 / a ^ 2 + (1 / a ^ 2) ^ 2 := by ring
    nlinarith [sq_nonneg (1 / a ^ 2)]
  have hxc2 : xof Ps innerC0 (-Z) ^ 2 ≤ 1 := by nlinarith
  have hsc2 : a * xof Ps innerC0 (-Z) ^ 2 / (2 * ν) ≤ a := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  -- exponential helpers
  have hexpa : 9 + 2 * a ≤ Real.exp a := by
    have h2 : a ^ 2 / 2 ≤ Real.exp a := by
      have := Real.quadratic_le_exp_of_nonneg ha.le
      nlinarith
    nlinarith
  have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
    have h := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith
  -- the Robin smallness
  have hAc : ν⁻¹ * εc * xof Ps innerC0 (-Z) * Real.exp (2 * (1 + 2 * (a + 1 + εc))) *
      (1 + (8 + 2 * a)) * Real.exp (a * xof Ps innerC0 (-Z) ^ 2 / (2 * ν)) ≤ 1 / 2 := by
    have hνi : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith
    have he1 : Real.exp (2 * (1 + 2 * (a + 1 + εc))) ≤ Real.exp (4 * a + 10) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have he2 : Real.exp (a * xof Ps innerC0 (-Z) ^ 2 / (2 * ν)) ≤ Real.exp a :=
      Real.exp_le_exp.mpr hsc2
    have hbig : 2 * (9 + 2 * a) * Real.exp (4 * a + 10) * Real.exp a ≤ Real.exp (42 * a) / 2 := by
      have h1 : 2 * (9 + 2 * a) * Real.exp (4 * a + 10) * Real.exp a ≤
          Real.exp 2 * Real.exp a * Real.exp (4 * a + 10) * Real.exp a / 2 := by
        have := mul_le_mul hexp2 hexpa (by linarith) (Real.exp_pos 2).le
        have h3 : 0 ≤ Real.exp (4 * a + 10) * Real.exp a := by positivity
        nlinarith
      have h2 : Real.exp 2 * Real.exp a * Real.exp (4 * a + 10) * Real.exp a =
          Real.exp (6 * a + 12) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
      rw [h2] at h1
      have h3 : Real.exp (6 * a + 12) ≤ Real.exp (42 * a) := Real.exp_le_exp.mpr (by linarith)
      linarith
    have hx0 := hxc0.le
    rw [show (1 : ℝ) + (8 + 2 * a) = 9 + 2 * a by ring]
    calc ν⁻¹ * εc * xof Ps innerC0 (-Z) * Real.exp (2 * (1 + 2 * (a + 1 + εc))) *
          (9 + 2 * a) * Real.exp (a * xof Ps innerC0 (-Z) ^ 2 / (2 * ν))
        ≤ 2 * εc * 1 * Real.exp (4 * a + 10) * (9 + 2 * a) * Real.exp a := by
          gcongr
      _ = εc * (2 * (9 + 2 * a) * Real.exp (4 * a + 10) * Real.exp a) := by ring
      _ ≤ εc * (Real.exp (42 * a) / 2) := mul_le_mul_of_nonneg_left hbig hεc0
      _ = 1 / 2 := by
          rw [hεcd, mul_div_assoc', ← Real.exp_add]; simp
  -- the hot weight
  set θ := (‖z‖ + Pr.μ) / a with hθd
  have hμ0 := B.hμ0
  have hθ0 : 0 ≤ θ := by positivity
  have haθ : a * θ = ‖z‖ + Pr.μ := by rw [hθd]; field_simp
  have hθa : 8 * θ ≤ a := by nlinarith
  have hre : ∀ x ∈ Ici (xof Ps innerC0 Z),
      0 ≤ (z - Pr.μ).re + ((2 * a * θ - 4 * ν * θ ^ 2) * x ^ 2 - 2 * ν * θ) := by
    intro x hx
    have hx1 : 1 ≤ x := le_trans hxZ1 hx
    have hre1 : -(a * θ) ≤ (z - Pr.μ).re := by
      have h1 := Complex.abs_re_le_norm (z - Pr.μ)
      have h2 : ‖z - Pr.μ‖ ≤ ‖z‖ + Pr.μ := by
        refine (norm_sub_le _ _).trans ?_
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ0]
      have := neg_abs_le (z - Pr.μ).re
      linarith
    have hθ2 : 4 * ν * θ ^ 2 ≤ a * θ / 2 := by
      have : 4 * ν * θ ^ 2 ≤ 4 * θ ^ 2 := by nlinarith
      nlinarith
    have hx2' : 1 ≤ x ^ 2 := by nlinarith
    have hc0' : 0 ≤ 2 * a * θ - 4 * ν * θ ^ 2 := by nlinarith
    have h4 : 2 * a * θ - 4 * ν * θ ^ 2 ≤ (2 * a * θ - 4 * ν * θ ^ 2) * x ^ 2 := by nlinarith
    have h5 : 2 * ν * θ ≤ a * θ / 2 := by nlinarith
    nlinarith
  -- the column
  have hZ₁ : 0 ≤ Z - 1 := by linarith
  obtain ⟨hIs, hκ⟩ := column_full_hs Pr ha hν1 hν2 HΦ hzΦ B hEcold hzL hAc hb' hw' hB' hsX' hs3'
    hθ0 hθa hre hZ₁ (by linarith) hTi hT (by positivity : (0 : ℝ) ≤ Cf0 * Ps ^ 4) hΦadj
  -- the scales
  obtain ⟨hmc_inv, hmcP, hPse⟩ := core_scales ha400 hPup hPstar hx2 hxc2
  have hQ₁ := colQ_one_le hν0 hPs0 hD1
  have hTc : coldT a 1 εc (coldDelta a ν 8 1 εc (xof Ps innerC0 (-Z))) ≤
      Real.exp (18 - 33 * a) := coldT_core ha400 hν1 hxc0.le hxc1 hsc2
  have hTc1 : coldT a 1 εc (coldDelta a ν 8 1 εc (xof Ps innerC0 (-Z))) ≤ 1 :=
    hTc.trans (Real.exp_le_one_iff.mpr (by linarith))
  have hTc0 : 0 ≤ coldT a 1 εc (coldDelta a ν 8 1 εc (xof Ps innerC0 (-Z))) :=
    coldT_nonneg ha.le zero_le_one hεc0 (by unfold coldDelta; have := hxc0.le; positivity)
  have hP378 : 378 * a ≤ Ps := by
    have h6 := B.hτP
    have h7 : 18 * a * 21 ≤ 18 * a * Z := mul_le_mul_of_nonneg_left hZ21 (by positivity)
    linarith
  have hxZc : xof Ps innerC0 Z - xof Ps innerC0 (-Z) ≤ 1 := by
    rw [B.xof_sub, div_le_one hPs0]; linarith [B.hZP]
  have hW0 : 0 ≤ 6 * (1 + Z) * Real.sqrt Crho :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (Real.sqrt_nonneg _)
  have hcF := colFac_core ha400 hν1 hxc0 hxZ1 hxZc hsc2 hB' hTc0 hTc1 hmc_inv hP378
  have hk1 := col_kappa_core hν1 hPs0 hW0 hQ₁ hcF
  have hk2 := core_tail_le hCf00 hPs1
  have hk3 : Cf0 / Ps ≤ Cf0 := div_le_self hCf00 hPs1
  exact ⟨hIs, hκ.trans (add_le_add hk1 (hk2.trans hk3))⟩

end ColumnCoreHS

end ThermoBlowup
