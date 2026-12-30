/-
Copyright (c) 2026. All rights reserved.

# The localized fuel columns of the resolvent (Lemma `centralprojv4:fuelcolumn`)

For a source `√rU⁻¹h` with `h` supported in the strip `J = [-Z, Z]`, the output `u = Φ_z√rU⁻¹h`
of the common-weight fuel resolvent is controlled on the strip by the inner fuel comparison
(`block_fuel`, `idealSol_bounds`): `e^{-ax²/4}|u(x)| ≤ Q = e^{1/12}(W + D)‖h‖/(ν√P)` there
(`column_strip_point`). The cold Robin condition at `x_c` with a sharp cold reaction bound `ε_c`
(`fuel_cold_robin_gen`) and the hot weight `θ` then give, through `column_integral_bound` and
`column_moment_bound`, the squared Gaussian norm `‖u‖² ≤ Q²·colFac` and the first Hermite
moment `|⟨h₁, u⟩| ≤ Q·momFac/C₁` (`column_strip`).
-/
import ThermoBlowup.CPColumn
import ThermoBlowup.RedBlockFinal

open MeasureTheory Set Filter Topology Complex
open scoped ComplexConjugate InnerProductSpace

namespace ThermoBlowup

section ColumnRes

variable {a ν P c₀ Z δ M Qinf ch εE : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- The strip level `Q = e^{1/12}(W + D)‖h‖/(ν√P)` of the localized column. -/
noncomputable def colQ (a ν P c₀ Z δ M Qinf ch εE Hn : ℝ) : ℝ :=
  Real.exp (1 / 12) * (6 * (1 + Z) * Real.sqrt Crho + fuelD a P c₀ Z δ M Qinf ch εE) * Hn /
    (ν * Real.sqrt P)

/-- The sharp cold Robin defect. -/
noncomputable def coldDelta (a ν M L εc xc : ℝ) : ℝ :=
  2 * (ν⁻¹ * εc * xc * Real.exp (2 * (1 + 2 * (a + L + εc))) * (1 + (M + 2 * a)) *
    Real.exp (a * xc ^ 2 / (2 * ν))) * (1 + (M + 2 * a))

/-- `h₁(x) = (ax² - 1)/C₁`. -/
lemma hermFun_one (ha : 0 ≤ a) (x : ℝ) : hermFun a 1 x = (a * x ^ 2 - 1) / hermC a 1 := by
  unfold hermFun
  have h2 : Polynomial.hermite 2 = Polynomial.X ^ 2 - 1 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Polynomial.hermite_succ, Polynomial.hermite_one]
    simp only [Polynomial.derivative_X]
    ring
  rw [show 2 * 1 = 2 by norm_num, h2]
  simp only [map_sub, map_pow, Polynomial.aeval_X, map_one]
  rw [mul_pow, Real.sq_sqrt ha]

set_option maxHeartbeats 4000000 in
/-- **The localized fuel column** (Lemma `centralprojv4:fuelcolumn` for strip sources): for `h`
supported in `J`, `u = Φ_z√rU⁻¹h` has `‖u‖² ≤ Q²·colFac` and `|⟨h₁, u⟩| ≤ C₁⁻¹Q·momFac`. -/
theorem column_strip (Pr : CoupledProfile) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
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
    ‖Φ z ((Pr.Sr B.hν0).op ((gaugeU (a := a) (c₀ := c₀) B.hP0).symm (toL2 hh hhs)))‖ ^ 2 ≤
      colQ a ν P c₀ Z δ M Qinf ch εE ‖toL2 hh hhs‖ ^ 2 *
        colFac a ν (xof P c₀ (-Z)) (xof P c₀ Z) (z - Pr.μ)
          (coldT a L εc (coldDelta a ν M L εc (xof P c₀ (-Z)))) ∧
    ‖⟪hermiteBasis ha 1,
        Φ z ((Pr.Sr B.hν0).op ((gaugeU (a := a) (c₀ := c₀) B.hP0).symm (toL2 hh hhs)))⟫_ℂ‖ ≤
      (hermC a 1)⁻¹ * (colQ a ν P c₀ Z δ M Qinf ch εE ‖toL2 hh hhs‖ *
        momFac a ν (xof P c₀ (-Z)) (xof P c₀ Z)
          (coldT a L εc (coldDelta a ν M L εc (xof P c₀ (-Z))))) := by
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
  -- the two estimates
  have hint := column_integral_bound ha hν1 hν2 hxc0.le hxc1 hxcZ hxZ0 (lam := z - μ)
    (L := L) (ε := εc) (δD := coldDelta a ν M L εc xc) (KE := ν * P ^ 2 * Qinf) (θ := θ)
    hzL hurd' hcold hhot hurc hudc B.hEc B.hE0 hEcold B.hEb hb hw hB hsX hs3 hδD0 hD hθ0 hθa hre
    hsq0.1 (hsq.2.1.mono_set hsubZ) (hsq.2.2.mono_set hsubZ) hQ
  have hmom := column_moment_bound ha hν1 hν2 hxc0.le hxc1 hxcZ hxZ0 (lam := z - μ)
    (L := L) (ε := εc) (δD := coldDelta a ν M L εc xc) (KE := ν * P ^ 2 * Qinf) (θ := θ)
    hzL hurd' hcold hhot hurc hudc B.hEc B.hE0 hEcold B.hEb hb hw hB hsX hs3 hδD0 hD hθ0 hθa hre
    hsq0.1 (hsq.2.1.mono_set hsubZ) (hsq.2.2.mono_set hsubZ) hQ
  refine ⟨?_, ?_⟩
  · rw [norm_sq_eq_setIntegral (Φ z Gv) hurae]
    exact hint
  · have hh1 : ((hermiteBasis ha 1 : 𝓗) : ℝ → ℂ) =ᵐ[ouMeasure a]
        fun x => (((a * x ^ 2 - 1) / hermC a 1 : ℝ) : ℂ) := by
      filter_upwards [hermiteBasis_apply ha 1] with x hx
      rw [hx, hermFun_one ha.le]
    rw [inner_eq_setIntegral _ _ hh1 hurae]
    have e : (fun x => (ouW a x : ℂ) * (conj (((((a * x ^ 2 - 1) / hermC a 1 : ℝ)) : ℂ)) * ur x)) =
        fun x => ((hermC a 1)⁻¹ : ℂ) * ((ouW a x : ℂ) * (((a * x ^ 2 - 1 : ℝ) : ℂ) * ur x)) := by
      funext x
      rw [Complex.conj_ofReal]
      push_cast
      ring
    rw [e, integral_const_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hermC_pos ha 1)]
    exact mul_le_mul_of_nonneg_left hmom (inv_nonneg.mpr (hermC_pos ha 1).le)

end ColumnRes

end ThermoBlowup
