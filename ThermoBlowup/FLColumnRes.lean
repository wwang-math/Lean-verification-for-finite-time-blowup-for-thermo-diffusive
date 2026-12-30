/-
Copyright (c) 2026. All rights reserved.

# The fixed-low fuel column (Lemma `fixedlowv4:localized`, equation `fixedlowv4:column`)

For `z` on the fixed low circle the localized strip column (`column_strip_fl`, through the inner fuel
comparison of the block hypotheses, the sharp cold Robin defect and the Kummer ratio of the cold
continuation) and the tail bound through the adjoint point estimate give the operator bound
`‖Φ_z√r‖ ≤ Q₁√colFacR + C_f√T` (`column_full_fl`), with `Q₁ = O(P^{-1/2})` up to the strip width.
-/
import ThermoBlowup.FLColumn
import ThermoBlowup.CPColumnFull

open MeasureTheory Set Filter Topology Complex
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup

local notation "L2R" => Lp ℂ 2 (volume : Measure ℝ)

section FLColumnRes

variable {a ν P c₀ Z δ M Qinf ch εE : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

set_option maxHeartbeats 4000000 in
/-- **The localized fuel column on the fixed low circle** (Lemma `fixedlowv4:localized`, Step 3,
for strip sources): for `h` supported in `J`, `u = Φ_z√rU⁻¹h` has `‖u‖² ≤ Q²·colFacR`. -/
theorem column_strip_fl (Pr : CoupledProfile) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    {Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΦ : IsResolventOn (commonLin ha hν1 hν2.le Pr.Vm) (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) Φ)
    {z : ℂ} (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm))
    (B : BlockHyp a ν Pr.μ P c₀ Z δ M Qinf ch εE z Pr.E Pr.F)
    {εc L : ℝ} (hEcold : ∀ x ∈ Icc 0 (xof P c₀ (-Z)), Pr.E x ≤ εc)
    (hzL : ‖z - (Pr.μ : ℂ)‖ ≤ L)
    (hAc : ν⁻¹ * εc * xof P c₀ (-Z) * Real.exp (2 * (1 + 2 * (a + L + εc))) *
      (1 + (M + 2 * a)) * Real.exp (a * xof P c₀ (-Z) ^ 2 / (2 * ν)) ≤ 1 / 2)
    {Cr : ℝ} (hCr : ∀ x ∈ Icc 0 (xof P c₀ (-Z)), ‖freeH ν a (z - Pr.μ - a) x‖ ≤
      Cr * Real.exp (-(a * (xof P c₀ (-Z) ^ 2 - x ^ 2) / (2 * ν))) *
        ‖freeH ν a (z - Pr.μ - a) (xof P c₀ (-Z))‖)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθa : 8 * θ ≤ a)
    (hre : ∀ x ∈ Ici (xof P c₀ Z),
      0 ≤ (z - Pr.μ).re + ((2 * a * θ - 4 * ν * θ ^ 2) * x ^ 2 - 2 * ν * θ))
    {h : ℝ → ℂ} (hh : Continuous h) (hhs : ∀ t, t ∉ Icc (-Z) Z → h t = 0) :
    ‖Φ z ((Pr.Sr B.hν0).op ((gaugeU (a := a) (c₀ := c₀) B.hP0).symm (toL2 hh hhs)))‖ ^ 2 ≤
      colQ a ν P c₀ Z δ M Qinf ch εE ‖toL2 hh hhs‖ ^ 2 *
        colFacR a (xof P c₀ (-Z)) (xof P c₀ Z) Cr
          (coldTr a L εc (coldDelta a ν M L εc (xof P c₀ (-Z))) Cr) := by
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
  -- the estimate
  have hint := column_integral_ratio ha hν1 hν2 hxc0.le hxc1 hxcZ hxZ0 (lam := z - μ)
    (L := L) (ε := εc) (δD := coldDelta a ν M L εc xc) (KE := ν * P ^ 2 * Qinf) (θ := θ)
    hzL hurd' hcold hhot hurc hudc B.hEc B.hE0 hEcold B.hEb hHne hCr hδD0 hD hθ0 hθa hre
    hsq0.1 (hsq.2.1.mono_set hsubZ) (hsq.2.2.mono_set hsubZ) hQ
  rw [norm_sq_eq_setIntegral (Φ z Gv) hurae]
  exact hint

set_option maxHeartbeats 4000000 in
/-- **The fixed-low fuel column as an operator** (Lemma `fixedlowv4:localized`, the first term of
`fixedlowv4:column`): `‖Φ_z√r‖ ≤ Q₁√colFacR + C_f√T`. -/
theorem column_full_fl (Pr : CoupledProfile) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    {Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΦ : IsResolventOn (commonLin ha hν1 hν2.le Pr.Vm) (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) Φ)
    {z : ℂ} (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm))
    (B : BlockHyp a ν Pr.μ P c₀ Z δ M Qinf ch εE z Pr.E Pr.F)
    {εc L : ℝ} (hEcold : ∀ x ∈ Icc 0 (xof P c₀ (-Z)), Pr.E x ≤ εc)
    (hzL : ‖z - (Pr.μ : ℂ)‖ ≤ L)
    (hAc : ν⁻¹ * εc * xof P c₀ (-Z) * Real.exp (2 * (1 + 2 * (a + L + εc))) *
      (1 + (M + 2 * a)) * Real.exp (a * xof P c₀ (-Z) ^ 2 / (2 * ν)) ≤ 1 / 2)
    {Cr : ℝ} (hCr : ∀ x ∈ Icc 0 (xof P c₀ (-Z)), ‖freeH ν a (z - Pr.μ - a) x‖ ≤
      Cr * Real.exp (-(a * (xof P c₀ (-Z) ^ 2 - x ^ 2) / (2 * ν))) *
        ‖freeH ν a (z - Pr.μ - a) (xof P c₀ (-Z))‖)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθa : 8 * θ ≤ a)
    (hre : ∀ x ∈ Ici (xof P c₀ Z),
      0 ≤ (z - Pr.μ).re + ((2 * a * θ - 4 * ν * θ ^ 2) * x ^ 2 - 2 * ν * θ))
    {Z₁ T Cf : ℝ} (hZ₁ : 0 ≤ Z₁) (hZ₁Z : Z₁ + 1 ≤ Z)
    (hTi : IntegrableOn (fun x => ν⁻¹ * Pr.F x) (Ioi 0 ∩ tailSet P c₀ Z₁))
    (hT : ∫ x in Ioi 0 ∩ tailSet P c₀ Z₁, ν⁻¹ * Pr.F x ≤ T) (hCf0 : 0 ≤ Cf)
    (hΦadj : ∀ g, ContinuousLinearMap.adjoint (Φ z) g ∈ formDomain ha ∧
      ∀ y, 0 ≤ y → ‖conjRep ha (ContinuousLinearMap.adjoint (Φ z) g) y‖ ≤ Cf * ‖g‖) :
    ‖(Φ z).comp ((Pr.Sr B.hν0).op : 𝓗 →L[ℂ] 𝓗)‖ ≤
      colQ a ν P c₀ Z δ M Qinf ch εE 1 * Real.sqrt (colFacR a (xof P c₀ (-Z)) (xof P c₀ Z) Cr
        (coldTr a L εc (coldDelta a ν M L εc (xof P c₀ (-Z))) Cr)) + Cf * Real.sqrt T := by
  have hν := B.hν0
  have hP0 := B.hP0
  have hZ0 := B.hZ0
  set Sr := Pr.Sr hν with hSrd
  set U := gaugeU (a := a) (c₀ := c₀) hP0 with hUd
  set xc := xof P c₀ (-Z) with hxcd
  set xZ := xof P c₀ Z with hxZd
  set Tc := coldTr a L εc (coldDelta a ν M L εc xc) Cr with hTcd
  set Q₁ := colQ a ν P c₀ Z δ M Qinf ch εE 1 with hQ₁d
  set cF := colFacR a xc xZ Cr Tc with hcFd
  have hxc0 : 0 < xc := B.xc_pos
  have hxZ1 : 1 ≤ xZ := B.xZ_ge
  have hxcZ : xc ≤ xZ := B.xof_mono (by linarith)
  have hQ₁0 : 0 ≤ Q₁ := colQ_nonneg B
  have hcF0 : 0 ≤ cF := by
    rw [hcFd]; unfold colFacR
    have := ouW_pos a xc
    have : 0 ≤ xZ - xc := by linarith
    have : 0 < a * xZ := by positivity
    positivity
  have hεc0 : 0 ≤ εc := (B.hE0 0).trans (hEcold 0 ⟨le_rfl, hxc0.le⟩)
  have hM0 : 0 ≤ M := by linarith [B.hM]
  have hL0 : 0 ≤ L := (norm_nonneg _).trans hzL
  have hsT := Real.sqrt_nonneg T
  -- the tail data
  have hxZ12 : 1 / 2 ≤ xof P c₀ (-Z₁) := le_trans B.xc_ge (B.xof_mono (by linarith))
  have hSr0 : ∀ x, 0 ≤ Sr.f x := fun x => Real.sqrt_nonneg _
  have hSq : ∀ x, Sr.f x ^ 2 = ν⁻¹ * Pr.F x := fun x => by
    show Real.sqrt (ν⁻¹ * Pr.F x) ^ 2 = _
    rw [Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hν.le) (Pr.hF0 x))]
  have hTi' : IntegrableOn (fun x => Sr.f x ^ 2) (Ioi 0 ∩ tailSet P c₀ Z₁) := by
    simp only [hSq]; exact hTi
  have hT' : ∫ x in Ioi 0 ∩ tailSet P c₀ Z₁, Sr.f x ^ 2 ≤ T := by
    simp only [hSq]; exact hT
  set A : 𝓗 →L[ℂ] 𝓗 := (Φ z).comp (Sr.op : 𝓗 →L[ℂ] 𝓗) with hAd
  set AU : L2R →L[ℂ] 𝓗 := A.comp (U.symm.toContinuousLinearEquiv : L2R →L[ℂ] 𝓗) with hAUd
  have hAU : ∀ G : L2R, AU G = Φ z (Sr.op (U.symm G)) := fun G => rfl
  -- the tail bound
  have htail : ∀ (h : ℝ → ℂ) (hh : Continuous h) {p q : ℝ} (hhs : ∀ t, t ∉ Icc p q → h t = 0),
      (∀ t ∈ Icc (-Z₁) Z₁, h t = 0) → ‖AU (toL2 hh hhs)‖ ≤ Cf * Real.sqrt T * ‖toL2 hh hhs‖ := by
    intro h hh p q hhs hh0
    set w := AU (toL2 hh hhs) with hwd
    have hpair := pair_point_tail (c₀ := c₀) ha hP0 Sr hSr0 hxZ12 hTi' hT' (hΦadj w).1
      (hΦadj w).2 hh hhs hh0
    have e : ⟪ContinuousLinearMap.adjoint (Φ z) w, (Sr.op (U.symm (toL2 hh hhs)) : 𝓗)⟫_ℂ =
        ⟪w, w⟫_ℂ := by
      rw [ContinuousLinearMap.adjoint_inner_left]; rfl
    rw [e, inner_self_eq_norm_sq_to_K] at hpair
    simp only [norm_pow, RCLike.norm_ofReal, Complex.norm_real, abs_norm, Real.norm_eq_abs]
      at hpair
    rcases (norm_nonneg w).eq_or_lt with h0 | h0
    · rw [← h0]; exact mul_nonneg (mul_nonneg hCf0 hsT) (norm_nonneg _)
    · have : ‖w‖ * ‖w‖ ≤ (Cf * Real.sqrt T * ‖toL2 hh hhs‖) * ‖w‖ := by
        rw [← sq]; nlinarith
      exact le_of_mul_le_mul_right this h0
  -- the cutoff split of a compactly supported source
  have hsplit : ∀ R, Z ≤ R → ∀ (g : ℝ → ℂ) (hg : Continuous g)
      (hgs : ∀ t, t ∉ Icc (-R) R → g t = 0),
      ‖AU (toL2 hg hgs)‖ ≤ (Q₁ * Real.sqrt cF + Cf * Real.sqrt T) * ‖toL2 hg hgs‖ := by
    intro R hR g hg hgs
    have hRR : -R ≤ R := by linarith
    have hχc : Continuous (cutχ Z₁) := continuous_cutχ Z₁
    have hχ1 : ∀ t, ‖((cutχ Z₁ t : ℝ) : ℂ)‖ ≤ 1 := fun t => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (cutχ_nonneg _ _)]
      exact cutχ_le_one _ _
    have hχ2 : ∀ t, ‖((1 - cutχ Z₁ t : ℝ) : ℂ)‖ ≤ 1 := fun t => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [cutχ_le_one Z₁ t])]
      linarith [cutχ_nonneg Z₁ t]
    have hout : ∀ t, t ∉ Icc (-Z) Z → Z₁ + 1 ≤ |t| := fun t ht => by
      by_contra hlt
      push_neg at hlt
      apply ht
      constructor <;> linarith [neg_abs_le t, le_abs_self t]
    set g₁ : ℝ → ℂ := fun t => ((cutχ Z₁ t : ℝ) : ℂ) * g t with hg₁d
    set g₂ : ℝ → ℂ := fun t => ((1 - cutχ Z₁ t : ℝ) : ℂ) * g t with hg₂d
    have hg₁c : Continuous g₁ := (Complex.continuous_ofReal.comp hχc).mul hg
    have hg₂c : Continuous g₂ := (Complex.continuous_ofReal.comp (continuous_const.sub hχc)).mul hg
    have hg₁s : ∀ t, t ∉ Icc (-R) R → g₁ t = 0 := fun t ht => by
      simp only [hg₁d]; rw [hgs t ht, mul_zero]
    have hg₂s : ∀ t, t ∉ Icc (-R) R → g₂ t = 0 := fun t ht => by
      simp only [hg₂d]; rw [hgs t ht, mul_zero]
    have hg₁Z : ∀ t, t ∉ Icc (-Z) Z → g₁ t = 0 := fun t ht => by
      simp only [hg₁d]; rw [cutχ_eq_zero (hout t ht), Complex.ofReal_zero, zero_mul]
    have hg₂0 : ∀ t ∈ Icc (-Z₁) Z₁, g₂ t = 0 := fun t ht => by
      simp only [hg₂d]
      rw [cutχ_eq_one (abs_le.mpr ⟨ht.1, ht.2⟩), sub_self, Complex.ofReal_zero, zero_mul]
    have hG : toL2 hg hgs = toL2 hg₁c hg₁s + toL2 hg₂c hg₂s :=
      toL2_split hg hgs hg₁c hg₁s hg₂c hg₂s fun t => by
        simp only [hg₁d, hg₂d]; push_cast; ring
    have hn₁ : ‖toL2 hg₁c hg₁s‖ ≤ ‖toL2 hg hgs‖ := norm_toL2_le_of hRR hg₁c hg₁s hg hgs fun t => by
      simp only [hg₁d]; rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 t)
    have hn₂ : ‖toL2 hg₂c hg₂s‖ ≤ ‖toL2 hg hgs‖ := norm_toL2_le_of hRR hg₂c hg₂s hg hgs fun t => by
      simp only [hg₂d]; rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hχ2 t)
    -- the strip part
    have hstrip := column_strip_fl Pr ha hν1 hν2 HΦ hzΦ B hEcold hzL hAc hCr hθ0 hθa hre
      hg₁c hg₁Z
    have he₁ : toL2 hg₁c hg₁s = toL2 hg₁c hg₁Z := toL2_eq_of_supp hg₁c hg₁s hg₁Z
    rw [← he₁, colQ_eq] at hstrip
    have hs1 := hstrip
    have hs1' : ‖AU (toL2 hg₁c hg₁s)‖ ≤ Q₁ * Real.sqrt cF * ‖toL2 hg hgs‖ := by
      rw [hAU]
      have h1 : ‖Φ z (Sr.op (U.symm (toL2 hg₁c hg₁s)))‖ ≤ Q₁ * ‖toL2 hg₁c hg₁s‖ * Real.sqrt cF := by
        have h2 := Real.sqrt_le_sqrt hs1
        rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq
          (mul_nonneg hQ₁0 (norm_nonneg _))] at h2
        exact h2
      calc ‖Φ z (Sr.op (U.symm (toL2 hg₁c hg₁s)))‖ ≤ Q₁ * ‖toL2 hg₁c hg₁s‖ * Real.sqrt cF := h1
        _ ≤ Q₁ * ‖toL2 hg hgs‖ * Real.sqrt cF := by gcongr
        _ = Q₁ * Real.sqrt cF * ‖toL2 hg hgs‖ := by ring
    -- the tail part
    have ht := htail g₂ hg₂c hg₂s hg₂0
    have ht' : ‖AU (toL2 hg₂c hg₂s)‖ ≤ Cf * Real.sqrt T * ‖toL2 hg hgs‖ :=
      ht.trans (mul_le_mul_of_nonneg_left hn₂ (mul_nonneg hCf0 hsT))
    have hsum : AU (toL2 hg hgs) = AU (toL2 hg₁c hg₁s) + AU (toL2 hg₂c hg₂s) := by
      rw [hG, map_add]
    rw [hsum]
    refine (norm_add_le _ _).trans ?_
    have := add_le_add hs1' ht'
    linarith
  refine (opNorm_le_comp_symm U A).trans ?_
  exact opNorm_le_of_Cc_vec (R₀ := Z) (by positivity) fun R hR g hg hgs => hsplit R hR g hg hgs

end FLColumnRes

end ThermoBlowup
