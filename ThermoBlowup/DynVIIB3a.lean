/-
Copyright (c) 2026. All rights reserved.

# Track EVIIB (Part 3a): Shared Classical Eigenfunction ODE, Flux, Norm, and Pin Bridge

Exports reusable classical eigenfunction `C²` ODE regularity, tail flux identities, `x2Norm`/`y0Norm`
equivalences, `(H5)` pin denominator and functional bounds, Gaussian polynomial tail bounds, and
profile baseline scale lemmas (zero `Need.*` hypotheses) for `DynVIIB3a1.lean` (`#55 uc8:fastcol`),
`DynVIIB3a2.lean` (`#41 uc8:pinned`), and `DynVIIB3b.lean`.
-/
import ThermoBlowup.DynVIIB1
import ThermoBlowup.FuelClassical
import ThermoBlowup.ElementaryTools
import ThermoBlowup.StripGrowth
import ThermoBlowup.UC8Pairings
import ThermoBlowup.FastLocHot
import ThermoBlowup.WeightedEnergy
import ThermoBlowup.PreparedFamily

open Real Set Filter Topology MeasureTheory Complex Metric
open ThermoBlowup.Dyn

namespace ThermoBlowup.Dyn.VIIB

/-! ### 1. Shared Classical Eigenfunction ODE, Flux, Norm, and Pin Bridge -/

section SharedBridge

/-- An even function `g` continuous on `[0, ∞)` with derivative `g1` on `(0, ∞)` continuous on
`[0, ∞)` and `g1 0 = 0` is everywhere differentiable on `ℝ` with odd continuous derivative. -/
lemma even_hasDerivAt_all {g g1 : ℝ → ℝ}
    (heven : ∀ x, g (-x) = g x)
    (hgc : ContinuousOn g (Ici 0))
    (hg1c : ContinuousOn g1 (Ici 0))
    (hg10 : g1 0 = 0)
    (hgd : ∀ x, 0 < x → HasDerivAt g (g1 x) x) :
    let G1 : ℝ → ℝ := fun x => if 0 ≤ x then g1 x else -g1 (-x)
    (∀ x : ℝ, HasDerivAt g (G1 x) x) ∧ Continuous G1 ∧ G1 0 = 0 := by
  intro G1
  have hG10 : G1 0 = 0 := by simp [G1, hg10]
  have hderiv : ∀ x : ℝ, HasDerivAt g (G1 x) x := by
    intro x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hpos : 0 < -x := neg_pos.mpr hx
      have h1 : HasDerivAt (fun t => g (-t)) (g1 (-x) * (-1)) x :=
        (hgd (-x) hpos).comp x (hasDerivAt_neg x)
      have heq : (fun t => g (-t)) = g := funext heven
      rw [heq] at h1
      have hG : G1 x = g1 (-x) * (-1) := by simp [G1, not_le.mpr hx]
      rwa [hG]
    · rw [hG10, hasDerivAt_iff_tendsto_slope_zero]
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hc0 : ContinuousWithinAt g1 (Ici 0) 0 := hg1c 0 (mem_Ici.mpr le_rfl)
      rw [Metric.continuousWithinAt_iff] at hc0
      obtain ⟨δ, hδ, hball⟩ := hc0 ε hε
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ),
        self_mem_nhdsWithin] with t ht hne
      simp only [mem_compl_iff, mem_singleton_iff] at hne
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      rw [Real.dist_eq, sub_zero, smul_eq_mul]
      have habs : 0 < |t| := abs_pos.mpr hne
      have hcc : ContinuousOn g (Icc 0 |t|) := hgc.mono (fun y hy => hy.1)
      have hdd : ∀ y ∈ Ioo 0 |t|, HasDerivAt g (g1 y) y := fun y hy => hgd y hy.1
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g g1 habs hcc hdd
      have hξ_dist : dist ξ 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hξ.1]
        exact lt_trans hξ.2 ht
      have hg1ξ : |g1 ξ| < ε := by
        have h := hball (mem_Ici.mpr hξ.1.le) hξ_dist
        rwa [hg10, Real.dist_eq, sub_zero] at h
      have heq_slope : |t⁻¹ * (g t - g 0)| = |g1 ξ| := by
        rcases lt_or_gt_of_ne hne with htneg | htpos
        · have hab : |t| = -t := abs_of_neg htneg
          rw [hab, sub_zero] at hslope
          have hgt : g (-t) = g t := heven t
          rw [hgt] at hslope
          have h1 : t⁻¹ * (g t - g 0) = -g1 ξ := by
            rw [hslope]; field_simp [hne]
          rw [h1, abs_neg]
        · have hab : |t| = t := abs_of_pos htpos
          rw [hab, sub_zero] at hslope
          have h1 : t⁻¹ * (g t - g 0) = g1 ξ := by
            rw [hslope]; field_simp [hne]
          rw [h1]
      rw [zero_add, heq_slope]; exact hg1ξ
    · have hG : G1 x = g1 x := by simp [G1, hx.le]
      rw [hG]; exact hgd x hx
  have hcont : Continuous G1 := by
    rw [continuous_iff_continuousAt]
    intro x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hev : G1 =ᶠ[𝓝 x] (fun t => -g1 (-t)) := by
        filter_upwards [Iio_mem_nhds hx] with t ht
        simp [G1, not_le.mpr (mem_Iio.mp ht)]
      rw [continuousAt_congr hev]
      exact ((hg1c.continuousAt (Ici_mem_nhds (neg_pos.mpr hx))).comp
        continuous_neg.continuousAt).neg
    · rw [Metric.continuousAt_iff]
      intro ε hε
      have hc0 := Metric.continuousWithinAt_iff.mp (hg1c 0 (mem_Ici.mpr le_rfl)) ε hε
      obtain ⟨δ, hδ, hball⟩ := hc0
      refine ⟨δ, hδ, fun t ht => ?_⟩
      rw [hG10, Real.dist_eq, sub_zero]
      rw [Real.dist_eq, sub_zero] at ht
      by_cases ht0 : 0 ≤ t
      · simp only [G1, ht0, ↓reduceIte]
        have h := hball (mem_Ici.mpr ht0) (by rw [Real.dist_eq, sub_zero]; exact ht)
        rwa [hg10, Real.dist_eq, sub_zero] at h
      · simp only [G1, ht0, ↓reduceIte, abs_neg]
        have h := hball (x := -t) (mem_Ici.mpr (by linarith)) (by rw [Real.dist_eq, sub_zero, abs_neg]; exact ht)
        rwa [hg10, Real.dist_eq, sub_zero] at h
    · have hev : G1 =ᶠ[𝓝 x] g1 := by
        filter_upwards [Ioi_mem_nhds hx] with t ht
        simp [G1, le_of_lt (mem_Ioi.mp ht)]
      rw [continuousAt_congr hev]
      exact hg1c.continuousAt (Ici_mem_nhds hx)
  exact ⟨hderiv, hcont, hG10⟩

/-- An odd function `g1` continuous on `[0, ∞)` with `g1 0 = 0` and derivative `g2` on `(0, ∞)`
continuous on `[0, ∞)` is everywhere differentiable on `ℝ` with even continuous derivative
`x ↦ g2 |x|`. -/
lemma odd_hasDerivAt_all {g1 g2 : ℝ → ℝ}
    (hodd : ∀ x, g1 (-x) = -g1 x)
    (hg1c : ContinuousOn g1 (Ici 0))
    (hg10 : g1 0 = 0)
    (hg2c : ContinuousOn g2 (Ici 0))
    (hg1d : ∀ x, 0 < x → HasDerivAt g1 (g2 x) x) :
    (∀ x : ℝ, HasDerivAt g1 (g2 |x|) x) ∧ Continuous (fun x => g2 |x|) := by
  have hderiv : ∀ x : ℝ, HasDerivAt g1 (g2 |x|) x := by
    intro x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hpos : 0 < -x := neg_pos.mpr hx
      have h1 : HasDerivAt (fun t => -g1 (-t)) (-(g2 (-x) * (-1))) x :=
        ((hg1d (-x) hpos).comp x (hasDerivAt_neg x)).neg
      have heq : (fun t => -g1 (-t)) = g1 := funext fun t => by rw [hodd t, neg_neg]
      rw [heq] at h1
      rw [abs_of_neg hx]
      exact h1.congr_deriv (by ring)
    · rw [abs_zero, hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hg2c 0 (mem_Ici.mpr le_rfl)) ε hε
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ),
        self_mem_nhdsWithin] with t ht hne
      simp only [mem_compl_iff, mem_singleton_iff] at hne
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      rw [smul_eq_mul, hg10, sub_zero]
      have habs : 0 < |t| := abs_pos.mpr hne
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g1 g2 habs
        (hg1c.mono fun y hy => hy.1) (fun y hy => hg1d y hy.1)
      have hξ_dist : dist ξ 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hξ.1]
        exact lt_trans hξ.2 ht
      have hg2ξ : dist (g2 ξ) (g2 0) < ε := hball (mem_Ici.mpr hξ.1.le) hξ_dist
      have heq_slope : t⁻¹ * g1 t = g2 ξ := by
        rcases lt_or_gt_of_ne hne with htneg | htpos
        · rw [abs_of_neg htneg, hg10, sub_zero, hodd t] at hslope
          rw [hslope]; field_simp [hne]; ring
        · rw [abs_of_pos htpos, hg10, sub_zero] at hslope
          rw [hslope]; field_simp [hne]; ring
      rw [zero_add, heq_slope]; exact hg2ξ
    · rw [abs_of_pos hx]; exact hg1d x hx
  have hcont : Continuous (fun x => g2 |x|) :=
    hg2c.comp_continuous continuous_abs (fun x => abs_nonneg x)
  exact ⟨hderiv, hcont⟩

/-- Two continuous functions on `[0, ∞)` that agree a.e. w.r.t. `ouMeasure a` agree at every
`x ≥ 0`. -/
lemma eqOn_Ici_of_ae_ouMeasure {a : ℝ} {f g : ℝ → ℂ}
    (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0))
    (hae : f =ᵐ[ouMeasure a] g) : ∀ x ≥ 0, f x = g x := by
  have hae_vol : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))), f x = g x := by
    have hae' : ∀ᵐ x ∂(ouMeasure a), f x = g x := hae
    unfold ouMeasure at hae'
    rw [ae_withDensity_iff (measurable_ouDensity a)] at hae'
    filter_upwards [hae'] with x hx
    exact hx (ENNReal.ofReal_pos.mpr (ouW_pos a x)).ne'
  have hIoi : EqOn f g (Ioi (0 : ℝ)) := by
    intro x hx
    by_contra hne
    have hopen : IsOpen {t : ℝ | 0 < t ∧ f t ≠ g t} := by
      have hcont_sub : ContinuousOn (fun t => f t - g t) (Ioi 0) :=
        (hf.sub hg).mono Ioi_subset_Ici_self
      have h1 : IsOpen ((Ioi (0 : ℝ)) ∩ (fun t => f t - g t) ⁻¹' {0}ᶜ) :=
        hcont_sub.isOpen_inter_preimage isOpen_Ioi isOpen_compl_singleton
      convert h1 using 1
      ext t; simp [sub_ne_zero]
    have hmem : x ∈ {t : ℝ | 0 < t ∧ f t ≠ g t} := ⟨hx, hne⟩
    have hpos : 0 < volume {t : ℝ | 0 < t ∧ f t ≠ g t} := hopen.measure_pos volume ⟨x, hmem⟩
    have hsub : {t : ℝ | 0 < t ∧ f t ≠ g t} ⊆ Ioi (0 : ℝ) ∩ {t | f t ≠ g t} := fun _ h => h
    have hzero : volume.restrict (Ioi (0 : ℝ)) {t | f t ≠ g t} = 0 := by
      rwa [ae_iff] at hae_vol
    rw [Measure.restrict_apply' measurableSet_Ioi] at hzero
    have hle : volume {t : ℝ | 0 < t ∧ f t ≠ g t} ≤ volume ({t | f t ≠ g t} ∩ Ioi 0) :=
      measure_mono (fun t ht => ⟨ht.2, ht.1⟩)
    rw [hzero] at hle
    exact hpos.ne' (le_antisymm hle bot_le)
  intro x hx
  rcases eq_or_lt_of_le hx with rfl | hpos
  · have htf : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
      (hf 0 (mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have htg : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) :=
      (hg 0 (mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have heq : f =ᶠ[𝓝[>] 0] g :=
      Filter.eventuallyEq_of_mem self_mem_nhdsWithin (fun t ht => hIoi ht)
    exact tendsto_nhds_unique htf (htg.congr' heq.symm)
  · exact hIoi hpos

/-- For `β` large enough (independent of `C`), the constructed profile `(refA, refP, refMu,
profF, profEvalE)` has all baseline positivity, continuity, scale, and hot-region bounds. -/
lemma profile_baseline_large {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) :
    ∃ βreg : ℝ, 2 ≤ βreg ∧ ∀ β ≥ βreg,
      let a := refA ν β
      let P := refP ν β
      let μ := refMu ν β
      50000 ≤ a ∧ 10 ^ 8 ≤ P ∧ β ≤ P ∧ P ≤ Real.exp a ∧ Real.log β ≤ Real.log P ∧
      Real.log P ≤ a ∧ 0 < μ ∧ μ ≤ a / 4 ∧
      (∀ x ≥ 0, 0 < profF ν β x ∧ 0 < profEvalE ν β x) ∧
      ContinuousOn (profF ν β) (Ici 0) ∧ ContinuousOn (profF' ν β) (Ici 0) ∧
      ContinuousOn (profW ν β) (Ici 0) ∧ ContinuousOn (profW' ν β) (Ici 0) ∧
      ContinuousOn (profEvalE ν β) (Ici 0) ∧
      Continuous (profE canonK canonK' β ν (mZero canonK canonK' β ν)) ∧
      Continuous (fun x => profE canonK canonK' β ν (mZero canonK canonK' β ν) x *
        asmF canonK canonK' β ν (mZero canonK canonK' β ν) (max x 0)) ∧
      (∀ x ≥ cutPoint 7 P,
        |refFaU ν β x| ≤ 5 * P * profF ν β x ∧
        |x * profW' ν β x| ≤ 3 ∧
        profEvalE ν β x ≤ 6 * P ^ 2 / x ^ 2) := by
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨βR, hR⟩ := rel_facts canonColdFamily
  refine ⟨max (max βZ βR) 2, le_max_right _ _, fun β hβ => ?_⟩
  have hβZ : βZ ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hβR : βR ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hβ2 : 2 ≤ β := le_trans (le_max_right _ _) hβ
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨hy, hy0⟩ := hZ β hβZ ν hνI
  obtain ⟨F, G⟩ := hR β hβR ν hνI _ hy hy0
  set y := mZero canonK canonK' β ν with hydef
  have ha_eq : refA ν β = y.2.2.2.1 := rfl
  have hP_eq : refP ν β = Pstar y.2.2.2.1 := rfl
  have hμ_eq : refMu ν β = mMu canonK ν y.2.2.2.1 y.2.2.1 := rfl
  set a := refA ν β
  set P := refP ν β
  set μ := refMu ν β
  have ha50 : 50000 ≤ a := F.ha
  have hP8 : 10 ^ 8 ≤ P := F.hPb
  have hP0 : 0 < P := F.Pb_pos
  have hβ0 : 0 < β := F.hβ
  have hPβ : β ≤ P := by have := (abs_le.mp F.hPβ).1; nlinarith
  have hPea : P ≤ Real.exp a := by
    obtain ⟨-, hPs2⟩ := Pstar_scale (by linarith : (1 : ℝ) ≤ a)
    have h8 : 8 ≤ √a := by
      rw [show (8 : ℝ) = √64 by rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    have hsa : 4 * √a ≤ a / 2 := by
      have := Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ a); nlinarith
    have hea : a / 2 ≤ Real.exp (a / 2) := by linarith [Real.add_one_le_exp (a / 2)]
    calc P ≤ 4 * √a * Real.exp (a / 2) := hPs2
      _ ≤ a / 2 * Real.exp (a / 2) := mul_le_mul_of_nonneg_right hsa (Real.exp_pos _).le
      _ ≤ Real.exp (a / 2) * Real.exp (a / 2) := mul_le_mul_of_nonneg_right hea (Real.exp_pos _).le
      _ = Real.exp a := by rw [← Real.exp_add]; ring_nf
  have hlogβP : Real.log β ≤ Real.log P := Real.log_le_log hβ0 hPβ
  have hlogPa : Real.log P ≤ a := by
    have := Real.log_le_log hP0 hPea; rwa [Real.log_exp] at this
  obtain ⟨hμ0, hμa⟩ := F.hμ
  have hfc_asm : ContinuousOn (asmF canonK canonK' β ν y) (Ici 0) := fun x hx =>
    (F.ode x hx).1.continuousAt.continuousWithinAt
  have hf'c_asm : ContinuousOn (asmF' canonK canonK' β ν y) (Ici 0) := fun x hx =>
    (F.ode x hx).2.1.continuousAt.continuousWithinAt
  have hwc_asm : ContinuousOn (asmW canonK canonK' β ν y) (Ici 0) := fun x hx =>
    (F.ode x hx).2.2.1.continuousAt.continuousWithinAt
  have hw'c_asm : ContinuousOn (asmW' canonK canonK' β ν y) (Ici 0) := fun x hx =>
    (F.ode x hx).2.2.2.continuousAt.continuousWithinAt
  have hfc : ContinuousOn (profF ν β) (Ici 0) :=
    hfc_asm.congr fun x hx => by unfold profF; rw [abs_of_nonneg (mem_Ici.mp hx)]
  have hf'c : ContinuousOn (profF' ν β) (Ici 0) :=
    hf'c_asm.congr fun x hx => by unfold profF'; simp [mem_Ici.mp hx, ← hydef]
  have hwc : ContinuousOn (profW ν β) (Ici 0) :=
    hwc_asm.congr fun x hx => by unfold profW; rw [abs_of_nonneg (mem_Ici.mp hx)]
  have hw'c : ContinuousOn (profW' ν β) (Ici 0) :=
    hw'c_asm.congr fun x hx => by unfold profW'; simp [mem_Ici.mp hx, ← hydef]
  have hEc : ContinuousOn (profEvalE ν β) (Ici 0) := Real.continuous_exp.comp_continuousOn hwc
  have hprofE_c : Continuous (profE canonK canonK' β ν y) :=
    Real.continuous_exp.comp (hwc_asm.comp_continuous (continuous_id.max continuous_const)
      (fun x => le_max_right x 0))
  have hprofFmax_c : Continuous (fun x => asmF canonK canonK' β ν y (max x 0)) :=
    hfc_asm.comp_continuous (continuous_id.max continuous_const) (fun x => le_max_right x 0)
  refine ⟨ha50, hP8, hPβ, hPea, hlogβP, hlogPa, hμ0, by linarith, fun x hx => ?_,
    hfc, hf'c, hwc, hw'c, hEc, hprofE_c, hprofE_c.mul hprofFmax_c, fun x hx => ?_⟩
  · unfold profF profEvalE
    rw [abs_of_nonneg hx]
    exact ⟨F.fpos x hx, Real.exp_pos _⟩
  · have hRe : aR β y = 1 + (cutZ β - innerC0) / P := by
      have hR' := F.hηR
      rw [← hP_eq] at hR'
      field_simp [hP0.ne']; linarith
    have hlogP_pos : 0 < Real.log P := Real.log_pos (by linarith)
    have hZ6 : cutZ β = 6 * Real.log β := rfl
    have hRx : aR β y < x := by
      rw [hRe, hZ6]
      unfold cutPoint at hx
      have hnum : 6 * Real.log β - innerC0 < 7 * Real.log P - innerC0 := by linarith
      have hdiv := div_lt_div_of_pos_right hnum hP0
      linarith
    have hx0 : 0 ≤ x := le_trans (by linarith [F.hR1]) hRx.le
    obtain ⟨hd1, hd2⟩ := F.hot_deriv G hRx
    have hEhot := (F.hotE x hRx.le).2
    refine ⟨?_, ?_, ?_⟩
    · unfold refFaU profF' profF
      simp only [hx0, ↓reduceIte, abs_neg, abs_of_nonneg hx0]
      exact hd1
    · unfold profW'; simp only [hx0, ↓reduceIte]; exact hd2
    · unfold profEvalE profW; rw [abs_of_nonneg hx0]; exact hEhot

/-- **Classical `C²` ODE regularity of every eigenvector `S.phi j`** of `D.linOp` (`FuelClassical` +
`OuterClassical` + `OUFunctions.ouRep_domain`). -/
lemma phi_classical_ode {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) :
    ∃ βcls : ℝ, βmin ≤ βcls ∧ ∀ β (hβ : βmin ≤ β), βcls ≤ β →
      let a := refA ν β
      let μ := refMu ν β
      let D := PF.coupled β hβ
      let S := PF.five β hβ
      let E := profEvalE ν β
      let f := profF ν β
      ∀ j : ModeIdx,
        let u := S.phiU j
        let v := S.phiV j
        let lam := S.eig j
        ∃ u1 u2 v1 v2 : ℝ → ℝ,
          (∀ x, HasDerivAt u (u1 x) x) ∧ (∀ x, HasDerivAt u1 (u2 x) x) ∧
          (∀ x, HasDerivAt v (v1 x) x) ∧ (∀ x, HasDerivAt v1 (v2 x) x) ∧
          Continuous u1 ∧ Continuous u2 ∧ Continuous v1 ∧ Continuous v2 ∧
          u1 0 = 0 ∧ v1 0 = 0 ∧
          (∀ x ≥ 0, u1 x = (ouRepD D.ha (S.phi j : H2Space a).1 x).re ∧
            v1 x = (ouRepD D.ha (S.phi j : H2Space a).2 x).re) ∧
          (∀ x ≥ 0,
            odeOp ν (fun t => a * t) (fun _ => lam - μ) u x = -(E x * (u x + f x * v x)) ∧
            odeOp 1 (fun t => a * t) (fun _ => lam) v x = ν⁻¹ * (E x * (u x + f x * v x)) ∧
            odeOp ν (fun t => a * t) (fun t => lam - μ + E t) u x = -(E x * f x * v x) ∧
            odeOp 1 (fun t => a * t) (fun t => lam - ν⁻¹ * E t * f t) v x = ν⁻¹ * E x * u x ∧
            lam * u x - (ν * u2 x - a * x * u1 x) - μ * u x + E x * (u x + f x * v x) = 0 ∧
            lam * v x - (v2 x - a * x * v1 x) - ν⁻¹ * E x * (u x + f x * v x) = 0) := by
  obtain ⟨βreg, -, hreg⟩ := profile_baseline_large hν1 hν2
  refine ⟨max βmin βreg, le_max_left _ _, fun β hβ hβs => ?_⟩
  have hβreg : βreg ≤ β := le_trans (le_max_right _ _) hβs
  obtain ⟨-, -, -, -, -, -, -, -, -, hfc, -, -, -, hEc, hprofE_c, hprofF_c, -⟩ := hreg β hβreg
  set a := refA ν β
  set μ := refMu ν β
  set D := PF.coupled β hβ
  set S := PF.five β hβ
  set E := profEvalE ν β
  set f := profF ν β
  have hν0 : 0 < ν := by linarith
  have hVc : Continuous D.prof.Vm.f := by
    show Continuous (fun x => D.prof.μ - D.prof.E x)
    rw [D.hE_eq]; exact continuous_const.sub hprofE_c
  have hβc : Continuous D.prof.Bm.f := by
    show Continuous (fun x => -D.prof.F x)
    rw [D.hF_eq]; exact hprofF_c.neg
  have hγc : Continuous (D.prof.Cm (ν := ν) hν0).f := by
    show Continuous (fun x => ν⁻¹ * D.prof.E x)
    rw [D.hE_eq]; exact continuous_const.mul hprofE_c
  have hρc : Continuous (D.prof.Rm (ν := ν) hν0).f := by
    show Continuous (fun x => ν⁻¹ * D.prof.F x)
    rw [D.hF_eq]; exact continuous_const.mul hprofF_c
  dsimp only
  intro j
  set u := S.phiU j
  set v := S.phiV j
  set lam := S.eig j
  set φ1 : ouDomain D.ha := ⟨(S.phi j : H2Space a).1, (Submodule.mem_prod.mp (S.phi j).2).1⟩
  set φ2 : ouDomain D.ha := ⟨(S.phi j : H2Space a).2, (Submodule.mem_prod.mp (S.phi j).2).2⟩
  obtain ⟨hu1c, hu10, hud_pos, -⟩ := ouRep_domain D.ha φ1
  obtain ⟨hv1c, hv10, hvd_pos, -⟩ := ouRep_domain D.ha φ2
  have huc_rep : ContinuousOn (ouRep D.ha (S.phi j : H2Space a).1) (Ici 0) :=
    (ouRep_spec D.ha (mem_formDomain_of_ouDomain D.ha φ1)).1
  have hvc_rep : ContinuousOn (ouRep D.ha (S.phi j : H2Space a).2) (Ici 0) :=
    (ouRep_spec D.ha (mem_formDomain_of_ouDomain D.ha φ2)).1
  have huc : ContinuousOn u (Ici 0) :=
    (Complex.continuous_re.comp_continuousOn huc_rep).congr fun x hx => by
      simp [u, FiveModeData.phiU, abs_of_nonneg (mem_Ici.mp hx)]
  have hvc : ContinuousOn v (Ici 0) :=
    (Complex.continuous_re.comp_continuousOn hvc_rep).congr fun x hx => by
      simp [v, FiveModeData.phiV, abs_of_nonneg (mem_Ici.mp hx)]
  have hud_re : ∀ x, 0 < x → HasDerivAt u ((ouRepD D.ha (S.phi j : H2Space a).1 x).re) x := by
    intro x hx
    have h1 : HasDerivAt (fun t => (ouRep D.ha (S.phi j : H2Space a).1 t).re)
        ((ouRepD D.ha (S.phi j : H2Space a).1 x).re) x :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hud_pos x hx)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with t ht
    simp [u, FiveModeData.phiU, abs_of_pos (mem_Ioi.mp ht)]
  have hvd_re : ∀ x, 0 < x → HasDerivAt v ((ouRepD D.ha (S.phi j : H2Space a).2 x).re) x := by
    intro x hx
    have h1 : HasDerivAt (fun t => (ouRep D.ha (S.phi j : H2Space a).2 t).re)
        ((ouRepD D.ha (S.phi j : H2Space a).2 x).re) x :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hvd_pos x hx)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with t ht
    simp [v, FiveModeData.phiV, abs_of_pos (mem_Ioi.mp ht)]
  have hu10_re : (ouRepD D.ha (S.phi j : H2Space a).1 0).re = 0 := by
    change (ouRepD D.ha (φ1 : HSpace a) 0).re = 0; rw [hu10]; rfl
  have hv10_re : (ouRepD D.ha (S.phi j : H2Space a).2 0).re = 0 := by
    change (ouRepD D.ha (φ2 : HSpace a) 0).re = 0; rw [hv10]; rfl
  obtain ⟨hu_d, hu1_cont, hu1_zero⟩ := even_hasDerivAt_all
    (g := u) (g1 := fun x => (ouRepD D.ha (S.phi j : H2Space a).1 x).re)
    (fun x => by simp [u, FiveModeData.phiU]) huc
    (Complex.continuous_re.comp_continuousOn hu1c) hu10_re hud_re
  obtain ⟨hv_d, hv1_cont, hv1_zero⟩ := even_hasDerivAt_all
    (g := v) (g1 := fun x => (ouRepD D.ha (S.phi j : H2Space a).2 x).re)
    (fun x => by simp [v, FiveModeData.phiV]) hvc
    (Complex.continuous_re.comp_continuousOn hv1c) hv10_re hvd_re
  set u1 : ℝ → ℝ := fun x =>
    if 0 ≤ x then (ouRepD D.ha (S.phi j : H2Space a).1 x).re
    else -(ouRepD D.ha (S.phi j : H2Space a).1 (-x)).re
  set v1 : ℝ → ℝ := fun x =>
    if 0 ≤ x then (ouRepD D.ha (S.phi j : H2Space a).2 x).re
    else -(ouRepD D.ha (S.phi j : H2Space a).2 (-x)).re
  -- Second derivatives on `(0, ∞)` from `coupled_fuel_classical` and `coupled_thermal_classical`
  set u2_pos : ℝ → ℝ := fun x =>
    ν⁻¹ * (a * x * u1 x + (lam - μ + E x) * u x + E x * f x * v x)
  set v2_pos : ℝ → ℝ := fun x =>
    a * x * v1 x + lam * v x - ν⁻¹ * E x * (u x + f x * v x)
  have hu2_cont_pos : ContinuousOn u2_pos (Ici 0) :=
    continuousOn_const.mul ((((continuousOn_const.mul continuousOn_id).mul hu1_cont.continuousOn).add
      (((continuousOn_const.add hEc).mul huc))).add ((hEc.mul hfc).mul hvc))
  have hv2_cont_pos : ContinuousOn v2_pos (Ici 0) :=
    (((continuousOn_const.mul continuousOn_id).mul hv1_cont.continuousOn).add
      (continuousOn_const.mul hvc)).sub
      ((continuousOn_const.mul hEc).mul (huc.add (hfc.mul hvc)))
  have heig : coupledOp D.ha D.hν1 D.hν2 D.prof.Vm D.prof.Bm
      (D.prof.Cm (ν := ν) hν0) (D.prof.Rm (ν := ν) hν0) (S.phi j) =
      (lam : ℂ) • (S.phi j : H2Space a) := S.hphi_eig j
  have hu1_d_pos : ∀ x, 0 < x → HasDerivAt u1 (u2_pos x) x := by
    intro x hx
    have hc := coupled_fuel_classical D.ha D.hν1 D.hν2 D.prof.Vm D.prof.Bm
      (D.prof.Cm hν0) (D.prof.Rm hν0) hVc hβc (S.phi j) heig hx
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hc
    have hev : u1 =ᶠ[𝓝 x] fun t => (ouRepD D.ha (S.phi j : H2Space a).1 t).re := by
      filter_upwards [Ioi_mem_nhds hx] with t ht; simp [u1, (mem_Ioi.mp ht).le]
    refine (hre.congr_of_eventuallyEq hev).congr_deriv ?_
    have hreal := S.hphi_real j x hx.le
    have hE_at : D.prof.E x = E x := by
      rw [D.hE_eq, ← profEvalE_eq_profE hx.le]
    have hF_at : D.prof.F x = E x * f x := by
      rw [D.hF_eq]; dsimp only; rw [← profEvalE_eq_profE hx.le, max_eq_left hx.le]
      unfold f profF; rw [abs_of_nonneg hx.le]
    have hμ_at : D.prof.μ = μ := D.hμ_eq
    have hVm_at : D.prof.Vm.f x = μ - E x := by show D.prof.μ - D.prof.E x = _; rw [hμ_at, hE_at]
    have hBm_at : D.prof.Bm.f x = -(E x * f x) := by show -D.prof.F x = _; rw [hF_at]
    have hu_at : ouRep D.ha (S.phi j : H2Space a).1 x = (u x : ℂ) := by
      apply Complex.ext
      · simp [u, FiveModeData.phiU, abs_of_pos hx]
      · simp [hreal.1]
    have hv_at : ouRep D.ha (S.phi j : H2Space a).2 x = (v x : ℂ) := by
      apply Complex.ext
      · simp [v, FiveModeData.phiV, abs_of_pos hx]
      · simp [hreal.2]
    have hu1_at : (ouRepD D.ha (S.phi j : H2Space a).1 x).re = u1 x := by simp [u1, hx.le]
    simp only [Complex.reCLM_apply, hVm_at, hBm_at, hu_at, hv_at]
    rw [show ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * ouRepD D.ha (S.phi j : H2Space a).1 x +
        ((lam : ℂ) * (u x : ℂ) - ((-(E x * f x) : ℝ) : ℂ) * (v x : ℂ)) -
        ((μ - E x : ℝ) : ℂ) * (u x : ℂ))).re =
      ν⁻¹ * (a * x * (ouRepD D.ha (S.phi j : H2Space a).1 x).re +
        (lam * u x - (-(E x * f x)) * v x) - (μ - E x) * u x) by
      simp [Complex.mul_re, Complex.add_re, Complex.sub_re]]
    rw [hu1_at]; unfold u2_pos; ring
  have hv1_d_pos : ∀ x, 0 < x → HasDerivAt v1 (v2_pos x) x := by
    intro x hx
    have hc := coupled_thermal_classical D.ha D.hν1 D.hν2 D.prof.Vm D.prof.Bm
      (D.prof.Cm hν0) (D.prof.Rm hν0) hγc hρc (S.phi j) heig hx
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hc
    have hev : v1 =ᶠ[𝓝 x] fun t => (ouRepD D.ha (S.phi j : H2Space a).2 t).re := by
      filter_upwards [Ioi_mem_nhds hx] with t ht; simp [v1, (mem_Ioi.mp ht).le]
    refine (hre.congr_of_eventuallyEq hev).congr_deriv ?_
    have hreal := S.hphi_real j x hx.le
    have hE_at : D.prof.E x = E x := by
      rw [D.hE_eq, ← profEvalE_eq_profE hx.le]
    have hF_at : D.prof.F x = E x * f x := by
      rw [D.hF_eq]; dsimp only; rw [← profEvalE_eq_profE hx.le, max_eq_left hx.le]
      unfold f profF; rw [abs_of_nonneg hx.le]
    have hCm_at : (D.prof.Cm hν0).f x = ν⁻¹ * E x := by show ν⁻¹ * D.prof.E x = _; rw [hE_at]
    have hRm_at : (D.prof.Rm hν0).f x = ν⁻¹ * (E x * f x) := by show ν⁻¹ * D.prof.F x = _; rw [hF_at]
    have hu_at : ouRep D.ha (S.phi j : H2Space a).1 x = (u x : ℂ) := by
      apply Complex.ext
      · simp [u, FiveModeData.phiU, abs_of_pos hx]
      · simp [hreal.1]
    have hv_at : ouRep D.ha (S.phi j : H2Space a).2 x = (v x : ℂ) := by
      apply Complex.ext
      · simp [v, FiveModeData.phiV, abs_of_pos hx]
      · simp [hreal.2]
    have hv1_at : (ouRepD D.ha (S.phi j : H2Space a).2 x).re = v1 x := by simp [v1, hx.le]
    simp only [Complex.reCLM_apply, hCm_at, hRm_at, hu_at, hv_at]
    rw [show (((a * x : ℝ) : ℂ) * ouRepD D.ha (S.phi j : H2Space a).2 x +
        ((lam : ℂ) * (v x : ℂ) - ((ν⁻¹ * E x : ℝ) : ℂ) * (u x : ℂ) -
          ((ν⁻¹ * (E x * f x) : ℝ) : ℂ) * (v x : ℂ))).re =
      a * x * (ouRepD D.ha (S.phi j : H2Space a).2 x).re +
        (lam * v x - (ν⁻¹ * E x) * u x - (ν⁻¹ * (E x * f x)) * v x) by
      simp [Complex.mul_re, Complex.add_re, Complex.sub_re]]
    rw [hv1_at]; unfold v2_pos; ring
  have hu1_odd : ∀ x, u1 (-x) = -u1 x := fun x => by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · simp [u1, not_le.mpr hx, (neg_pos.mpr hx).le]
    · simp [u1, hu10_re]
    · simp [u1, hx.le, not_le.mpr (neg_neg_of_pos hx)]
  have hv1_odd : ∀ x, v1 (-x) = -v1 x := fun x => by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · simp [v1, not_le.mpr hx, (neg_pos.mpr hx).le]
    · simp [v1, hv10_re]
    · simp [v1, hx.le, not_le.mpr (neg_neg_of_pos hx)]
  obtain ⟨hu1_d, hu2_cont⟩ := odd_hasDerivAt_all hu1_odd hu1_cont.continuousOn hu1_zero
    hu2_cont_pos hu1_d_pos
  obtain ⟨hv1_d, hv2_cont⟩ := odd_hasDerivAt_all hv1_odd hv1_cont.continuousOn hv1_zero
    hv2_cont_pos hv1_d_pos
  refine ⟨u1, fun x => u2_pos |x|, v1, fun x => v2_pos |x|,
    hu_d, hu1_d, hv_d, hv1_d, hu1_cont, hu2_cont, hv1_cont, hv2_cont,
    hu1_zero, hv1_zero, fun x hx => ⟨by simp [u1, hx], by simp [v1, hx]⟩, fun x hx => ?_⟩
  have hdu : deriv u = u1 := funext fun t => (hu_d t).deriv
  have hdv : deriv v = v1 := funext fun t => (hv_d t).deriv
  have hdu2 : deriv (deriv u) x = u2_pos x := by rw [hdu, (hu1_d x).deriv, abs_of_nonneg hx]
  have hdv2 : deriv (deriv v) x = v2_pos x := by rw [hdv, (hv1_d x).deriv, abs_of_nonneg hx]
  have hu2_eq : ν * u2_pos x = a * x * u1 x + (lam - μ + E x) * u x + E x * f x * v x := by
    unfold u2_pos; field_simp [hν0.ne']
  have hv2_eq : v2_pos x = a * x * v1 x + lam * v x - ν⁻¹ * E x * (u x + f x * v x) := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold odeOp; rw [hdu2, hdu]; linarith
  · unfold odeOp; rw [hdv2, hdv]; linarith
  · unfold odeOp; rw [hdu2, hdu]; linarith
  · unfold odeOp; rw [hdv2, hdv]; linarith
  · dsimp only; rw [abs_of_nonneg hx]; linarith
  · dsimp only; rw [abs_of_nonneg hx]; linarith

/-- **Tail flux identity** from polynomial growth: if `y` is `C²` on `[0, ∞)` with
`odeOp d (a x) (fun _ => lam) y = g` and `y, y', g` grow polynomially (`g` continuous), then
`d * m_d(x) * y'(x) = - ∫_x^∞ m_d(t) * (lam * y(t) - g(t)) dt` for all `x > 0`. -/
lemma flux_tail_of_poly {d a lam x : ℝ} {y y1 y2 g : ℝ → ℝ}
    (hd : 0 < d) (ha : 0 < a) (hx : 0 < x)
    (hy1 : ∀ t ≥ 0, HasDerivAt y (y1 t) t)
    (hy2 : ∀ t ≥ 0, HasDerivAt y1 (y2 t) t)
    (hode : ∀ t ≥ 0, -d * y2 t + a * t * y1 t + lam * y t = g t)
    (hgc : ContinuousOn g (Ici 0))
    (py : PolyGrowth y) (py1 : PolyGrowth y1) (pg : PolyGrowth g) :
    d * gmL a (1 / d) x * y1 x = -∫ t in Ioi x, gmL a (1 / d) t * (lam * y t - g t) := by
  have had : 0 < a / d := div_pos ha hd
  have hgm : ∀ t, gmL a (1 / d) t = gw (a / d) t := fun t => by
    unfold gmL gw; congr 1; ring
  simp_rw [hgm]
  set F : ℝ → ℝ := fun t => d * gw (a / d) t * y1 t
  set f' : ℝ → ℝ := fun t => gw (a / d) t * (lam * y t - g t)
  have hFd : ∀ t ∈ Ici x, HasDerivAt F (f' t) t := by
    intro t ht
    have ht0 : 0 ≤ t := le_trans hx.le ht
    have hgw := hasDerivAt_gw (a / d) t
    have h1 := (hgw.const_mul d).mul (hy2 t ht0)
    refine h1.congr_deriv ?_
    have hode_t := hode t ht0
    have e1 : d * (-(a / d * t) * gw (a / d) t) = -(a * t) * gw (a / d) t := by
      field_simp [hd.ne']
    have e2 : d * (-(a / d * t) * gw (a / d) t) * y1 t + d * gw (a / d) t * y2 t =
        gw (a / d) t * (d * y2 t - a * t * y1 t) := by rw [e1]; ring
    rw [e2]; simp only [f']; linear_combination -(gw (a / d) t) * hode_t
  have hF0 : Tendsto F atTop (𝓝 0) := by
    have h := (py1.const_mul d).tendsto_mul_gw had
    refine h.congr fun t => ?_; simp only [F]; ring
  have hfc : ContinuousOn (fun t => lam * y t - g t) (Ici 0) :=
    (continuousOn_const.mul fun t ht => (hy1 t ht).continuousAt.continuousWithinAt).sub hgc
  have hp_rhs : PolyGrowth (fun t => lam * y t - g t) := (py.const_mul lam).sub pg
  have hint : IntegrableOn f' (Ioi x) := by
    have h0 := hp_rhs.integrableOn had hfc
    refine (h0.mono_set (Ioi_subset_Ioi hx.le)).congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [f']; ring
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hFd hint hF0
  linarith

/-- Equivalence of `H2Space a` product norm and `x2Norm a (S.phiU j) (S.phiV j)` for real
eigenfunctions `S.phi j`, plus the immediate Riesz bound on `‖S.psi j‖`. -/
lemma x2Norm_phi_equiv {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (j : ModeIdx) :
    ‖(S.phi j : H2Space a)‖ ≤ x2Norm a (S.phiU j) (S.phiV j) ∧
    x2Norm a (S.phiU j) (S.phiV j) ≤ √2 * ‖(S.phi j : H2Space a)‖ ∧
    (0 < x2Norm a (S.phiU j) (S.phiV j) →
      ‖S.psi j‖ ≤ √2 * ‖rieszP D.res (S.eig j : ℂ) (S.rad j)‖ /
        x2Norm a (S.phiU j) (S.phiV j)) := by
  set φ1 : ouDomain D.ha := ⟨(S.phi j : H2Space a).1, (Submodule.mem_prod.mp (S.phi j).2).1⟩
  set φ2 : ouDomain D.ha := ⟨(S.phi j : H2Space a).2, (Submodule.mem_prod.mp (S.phi j).2).2⟩
  have h1 : ‖(S.phi j : H2Space a).1‖ ^ 2 = ∫ x in Ioi 0, (S.phiU j x) ^ 2 * gw a x := by
    rw [norm_sq_eq_integral_ouRep D.ha (mem_formDomain_of_ouDomain D.ha φ1), integral_ouMeasure a]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hr := (S.hphi_real j x hx.le).1
    have heq : ouRep D.ha (S.phi j : H2Space a).1 x = (S.phiU j x : ℂ) := by
      apply Complex.ext
      · simp [FiveModeData.phiU, abs_of_pos (mem_Ioi.mp hx)]
      · simp [hr]
    rw [heq, Complex.norm_real, Real.norm_eq_abs, sq_abs, smul_eq_mul, ouW_eq_exp]
    unfold gw; ring
  have h2 : ‖(S.phi j : H2Space a).2‖ ^ 2 = ∫ x in Ioi 0, (S.phiV j x) ^ 2 * gw a x := by
    rw [norm_sq_eq_integral_ouRep D.ha (mem_formDomain_of_ouDomain D.ha φ2), integral_ouMeasure a]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hr := (S.hphi_real j x hx.le).2
    have heq : ouRep D.ha (S.phi j : H2Space a).2 x = (S.phiV j x : ℂ) := by
      apply Complex.ext
      · simp [FiveModeData.phiV, abs_of_pos (mem_Ioi.mp hx)]
      · simp [hr]
    rw [heq, Complex.norm_real, Real.norm_eq_abs, sq_abs, smul_eq_mul, ouW_eq_exp]
    unfold gw; ring
  have hi1 : IntegrableOn (fun x => (S.phiU j x) ^ 2 * gw a x) (Ioi 0) := by
    have hmem := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp (S.phi j : H2Space a).1)
    have hae := (ouRep_spec D.ha (mem_formDomain_of_ouDomain D.ha φ1)).2.1
    have hcongr : Integrable (fun x => ‖ouRep D.ha (S.phi j : H2Space a).1 x‖ ^ 2) (ouMeasure a) :=
      hmem.congr (hae.mono fun x hx => by
        change ‖((φ1 : HSpace a) : ℝ → ℂ) x‖ ^ 2 = ‖ouRep D.ha (φ1 : HSpace a) x‖ ^ 2; rw [hx])
    unfold ouMeasure at hcongr
    rw [integrable_withDensity_iff (measurable_ouDensity a)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hcongr
    have hcongr' : IntegrableOn (fun x => ‖ouRep D.ha (S.phi j : H2Space a).1 x‖ ^ 2 *
        (ENNReal.ofReal (ouW a x)).toReal) (Ioi 0) volume := hcongr
    refine hcongr'.congr_fun (fun x hx => ?_) measurableSet_Ioi
    have hr := (S.hphi_real j x (mem_Ioi.mp hx).le).1
    have heq : ouRep D.ha (S.phi j : H2Space a).1 x = (S.phiU j x : ℂ) := by
      apply Complex.ext
      · simp [FiveModeData.phiU, abs_of_pos (mem_Ioi.mp hx)]
      · simp [hr]
    dsimp only
    rw [ENNReal.toReal_ofReal (ouW_pos a x).le, heq, ouW_eq_exp]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    unfold gw; ring
  have hi2 : IntegrableOn (fun x => (S.phiV j x) ^ 2 * gw a x) (Ioi 0) := by
    have hmem := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp (S.phi j : H2Space a).2)
    have hae := (ouRep_spec D.ha (mem_formDomain_of_ouDomain D.ha φ2)).2.1
    have hcongr : Integrable (fun x => ‖ouRep D.ha (S.phi j : H2Space a).2 x‖ ^ 2) (ouMeasure a) :=
      hmem.congr (hae.mono fun x hx => by
        change ‖((φ2 : HSpace a) : ℝ → ℂ) x‖ ^ 2 = ‖ouRep D.ha (φ2 : HSpace a) x‖ ^ 2; rw [hx])
    unfold ouMeasure at hcongr
    rw [integrable_withDensity_iff (measurable_ouDensity a)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hcongr
    have hcongr' : IntegrableOn (fun x => ‖ouRep D.ha (S.phi j : H2Space a).2 x‖ ^ 2 *
        (ENNReal.ofReal (ouW a x)).toReal) (Ioi 0) volume := hcongr
    refine hcongr'.congr_fun (fun x hx => ?_) measurableSet_Ioi
    have hr := (S.hphi_real j x (mem_Ioi.mp hx).le).2
    have heq : ouRep D.ha (S.phi j : H2Space a).2 x = (S.phiV j x : ℂ) := by
      apply Complex.ext
      · simp [FiveModeData.phiV, abs_of_pos (mem_Ioi.mp hx)]
      · simp [hr]
    dsimp only
    rw [ENNReal.toReal_ofReal (ouW_pos a x).le, heq, ouW_eq_exp]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    unfold gw; ring
  have hsum : ∫ x in Ioi 0, ((S.phiU j x) ^ 2 + (S.phiV j x) ^ 2) * gw a x =
      ‖(S.phi j : H2Space a).1‖ ^ 2 + ‖(S.phi j : H2Space a).2‖ ^ 2 := by
    rw [h1, h2, ← integral_add hi1 hi2]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
  have hx2 : x2Norm a (S.phiU j) (S.phiV j) =
      √(‖(S.phi j : H2Space a).1‖ ^ 2 + ‖(S.phi j : H2Space a).2‖ ^ 2) := by
    unfold x2Norm; rw [hsum]
  have hlo : ‖(S.phi j : H2Space a)‖ ≤ x2Norm a (S.phiU j) (S.phiV j) := by
    rw [hx2, Prod.norm_def]
    refine max_le ?_ ?_
    · conv_lhs => rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖(S.phi j : H2Space a).2‖])
    · conv_lhs => rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖(S.phi j : H2Space a).1‖])
  have hhi : x2Norm a (S.phiU j) (S.phiV j) ≤ √2 * ‖(S.phi j : H2Space a)‖ := by
    rw [hx2, ← Real.sqrt_sq (norm_nonneg (S.phi j : H2Space a)), ← Real.sqrt_mul (by norm_num)]
    apply Real.sqrt_le_sqrt
    have a1 : ‖(S.phi j : H2Space a).1‖ ≤ ‖(S.phi j : H2Space a)‖ := norm_fst_le _
    have a2 : ‖(S.phi j : H2Space a).2‖ ≤ ‖(S.phi j : H2Space a)‖ := norm_snd_le _
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) a1 2, pow_le_pow_left₀ (norm_nonneg _) a2 2]
  refine ⟨hlo, hhi, fun hxpos => ?_⟩
  have hφpos : 0 < ‖(S.phi j : H2Space a)‖ := by
    by_contra hle; push Not at hle
    have h0 : ‖(S.phi j : H2Space a)‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [h0, mul_zero] at hhi; linarith
  have hpsi_le : ‖S.psi j‖ ≤ ‖rieszP D.res (S.eig j : ℂ) (S.rad j)‖ / ‖(S.phi j : H2Space a)‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun U => ?_
    have h := congrArg norm (S.hpsi_riesz j U)
    rw [norm_smul] at h
    have h2' := (rieszP D.res (S.eig j : ℂ) (S.rad j)).le_opNorm U
    rw [h] at h2'
    rw [div_mul_eq_mul_div, le_div_iff₀ hφpos]
    exact h2'
  refine hpsi_le.trans ?_
  rw [div_le_div_iff₀ hφpos hxpos]
  calc ‖rieszP D.res (S.eig j : ℂ) (S.rad j)‖ * x2Norm a (S.phiU j) (S.phiV j)
      ≤ ‖rieszP D.res (S.eig j : ℂ) (S.rad j)‖ * (√2 * ‖(S.phi j : H2Space a)‖) :=
        mul_le_mul_of_nonneg_left hhi (norm_nonneg _)
    _ = √2 * ‖rieszP D.res (S.eig j : ℂ) (S.rad j)‖ * ‖(S.phi j : H2Space a)‖ := by ring

/-- Exact pin denominator lower bound `1 / 2 ≤ R10.pinNormDenom wPin P (profW' ν β)` and pin
functional bound `|pinFnAt wPin ν β u v| ≤ C_pin / P * S` directly from `IsPinWeight wPin` and
`(H5)` (zero `Need.*`). -/
lemma pin_bounds_of_H5 {ν : ℝ} {wPin : ℝ → ℝ} (hwPin : IsPinWeight wPin)
    (Np : PosPoly) :
    let d0 := |∫ η, wPin η * deriv innerTheta η|
    let W1 := ∫ η, |wPin η|
    ∃ Cpin : ℝ, 0 < Cpin ∧
    ∀ {β P a Z : ℝ},
      0 < a → 0 < P → 1 ≤ Z →
      ContinuousOn (profW' ν β) (Ici 0) →
      4 * (|innerC0| + 1) ≤ P →
      4 * d0⁻¹ * Np.eval a * W1 ≤ P →
      (∀ x ≥ 0, |etaCoord P x| ≤ Z →
        |refFaU ν β x / P - (-(deriv innerTheta (etaCoord P x)))| +
          |refFaV ν β x / P - deriv innerTheta (etaCoord P x)| ≤ Np.eval a / P) →
      1 / 2 ≤ R10.pinNormDenom wPin P (profW' ν β) ∧
      ∀ (_u v : ℝ → ℝ) (S : ℝ),
        (∀ x ≥ 0, |etaCoord P x| ≤ 1 → |v x| ≤ S) →
        |pinRaw wPin P v / R10.pinNormDenom wPin P (profW' ν β)| ≤ Cpin / P * S := by
  set d0 := |∫ η, wPin η * deriv innerTheta η|
  set W1 := ∫ η, |wPin η|
  have hd0_pos : 0 < d0 := abs_pos.mpr hwPin.2.2
  have hW1_nn : 0 ≤ W1 := integral_nonneg fun _ => abs_nonneg _
  refine ⟨2 * d0⁻¹ * W1 + 1, by positivity, fun {β P a Z} ha hP hZ1 hw'c hPc hPbig hH5 => ?_⟩
  have hpos : ∀ x, |innerC0 + P * (x - 1)| ≤ 1 → 0 < x := by
    intro x hx
    have h1 := (abs_le.mp hx).1
    have h2 : -(|innerC0| + 1) ≤ P * (x - 1) := by linarith [le_abs_self innerC0]
    have h3 : -P / 2 < P * (x - 1) := by linarith [abs_nonneg innerC0]
    nlinarith
  have hden : 1 / 2 ≤ R10.pinNormDenom wPin P (profW' ν β) := by
    set d := ∫ η, wPin η * deriv innerTheta η
    have hd_ne : d ≠ 0 := hwPin.2.2
    have hV : ∀ x, |innerC0 + P * (x - 1)| ≤ 1 →
        |(-(x * profW' ν β x) - 2) - P * deriv innerTheta (innerC0 + P * (x - 1))| ≤ Np.eval a := by
      intro x hx
      have hxpos := hpos x hx
      have h5 := hH5 x hxpos.le (hx.trans hZ1)
      have h5v : |refFaV ν β x / P - deriv innerTheta (innerC0 + P * (x - 1))| ≤ Np.eval a / P :=
        le_trans (le_add_of_nonneg_left (abs_nonneg _)) h5
      have heq : (-(x * profW' ν β x) - 2) - P * deriv innerTheta (innerC0 + P * (x - 1)) =
          P * (refFaV ν β x / P - deriv innerTheta (innerC0 + P * (x - 1))) := by
        unfold refFaV; field_simp [hP.ne']
      rw [heq, abs_mul, abs_of_pos hP]
      calc P * |refFaV ν β x / P - deriv innerTheta (innerC0 + P * (x - 1))|
          ≤ P * (Np.eval a / P) := mul_le_mul_of_nonneg_left h5v hP.le
        _ = Np.eval a := by field_simp [hP.ne']
    have hpin_theta : pinRaw wPin P (fun x => P * deriv innerTheta (innerC0 + P * (x - 1))) = 1 := by
      unfold pinRaw
      have hset : ∫ x in Ioi (0 : ℝ), wPin (innerC0 + P * (x - 1)) *
          (P * deriv innerTheta (innerC0 + P * (x - 1))) =
          ∫ x, wPin (innerC0 + P * (x - 1)) * (P * deriv innerTheta (innerC0 + P * (x - 1))) := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        have h1 : ¬ |innerC0 + P * (x - 1)| ≤ 1 := fun h => hx (hpos x h)
        push Not at h1
        rw [hwPin.2.1 _ h1.le, zero_mul]
      rw [hset]
      have hcomp : ∫ x, wPin (innerC0 + P * (x - 1)) *
          (P * deriv innerTheta (innerC0 + P * (x - 1))) =
          P * ∫ x, (fun η => wPin η * deriv innerTheta η) (innerC0 + P * (x - 1)) := by
        rw [← integral_const_mul]; congr 1; funext x; ring
      rw [hcomp, integral_comp_pin (fun η => wPin η * deriv innerTheta η) innerC0 hP]
      have hd_ne' : (∫ η, wPin η * deriv innerTheta η) ≠ 0 := hd_ne
      field_simp [hP.ne', hd_ne']
    have hcd : Continuous (fun η => deriv innerTheta η) := by
      have : (fun η => deriv innerTheta η) = fun η => -√(innerF (innerTheta η)) :=
        funext fun η => (hasDerivAt_innerTheta η).deriv
      rw [this]
      exact ((continuous_innerF.comp continuous_innerTheta).sqrt).neg
    have hcomp_c : Continuous (fun x => P * deriv innerTheta (innerC0 + P * (x - 1))) :=
      continuous_const.mul (hcd.comp (by fun_prop))
    have hint_th : IntegrableOn (fun x => wPin (innerC0 + P * (x - 1)) *
        (P * deriv innerTheta (innerC0 + P * (x - 1)))) (Ioi 0) :=
      (pin_prod_integrable hP hwPin.1.continuous hwPin.2.1
        (fun x _ => hcomp_c.continuousAt)).integrableOn
    have hint_Fa : IntegrableOn (fun x => wPin (innerC0 + P * (x - 1)) *
        (-(x * profW' ν β x) - 2)) (Ioi 0) := by
      refine (pin_prod_integrable hP hwPin.1.continuous hwPin.2.1 fun x hx => ?_).integrableOn
      have hxpos := hpos x hx
      have hc1 : ContinuousAt (profW' ν β) x := hw'c.continuousAt (Ici_mem_nhds hxpos)
      exact ((continuousAt_id.mul hc1).neg).sub continuousAt_const
    have hdiff : |R10.pinNormDenom wPin P (profW' ν β) - 1| ≤ 1 / 2 := by
      conv_lhs => rw [← hpin_theta]
      unfold R10.pinNormDenom pinRaw
      rw [← mul_sub, ← integral_sub hint_Fa hint_th]
      have hpt : ∀ x, |wPin (innerC0 + P * (x - 1)) * (-(x * profW' ν β x) - 2) -
          wPin (innerC0 + P * (x - 1)) * (P * deriv innerTheta (innerC0 + P * (x - 1)))| ≤
          |wPin (innerC0 + P * (x - 1))| * Np.eval a := by
        intro x
        rw [← mul_sub, abs_mul]
        by_cases hx : |innerC0 + P * (x - 1)| ≤ 1
        · exact mul_le_mul_of_nonneg_left (hV x hx) (abs_nonneg _)
        · push Not at hx; rw [hwPin.2.1 _ hx.le]; simp
      have hmaj : Integrable (fun x => |wPin (innerC0 + P * (x - 1))| * Np.eval a) :=
        pin_prod_integrable (ω := fun t => |wPin t|) (V := fun _ => Np.eval a) hP
          (continuous_abs.comp hwPin.1.continuous) (fun η h => by simp [hwPin.2.1 η h])
          (fun _ _ => continuousAt_const)
      have hint_bd : |∫ x in Ioi (0 : ℝ), (wPin (innerC0 + P * (x - 1)) * (-(x * profW' ν β x) - 2) -
          wPin (innerC0 + P * (x - 1)) * (P * deriv innerTheta (innerC0 + P * (x - 1))))| ≤
          Np.eval a * W1 / P := by
        have h1 : ‖∫ x in Ioi (0 : ℝ), (wPin (innerC0 + P * (x - 1)) * (-(x * profW' ν β x) - 2) -
            wPin (innerC0 + P * (x - 1)) * (P * deriv innerTheta (innerC0 + P * (x - 1))))‖ ≤
            ∫ x in Ioi (0 : ℝ), |wPin (innerC0 + P * (x - 1))| * Np.eval a :=
          norm_integral_le_of_norm_le hmaj.integrableOn
            ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x _ => by
              rw [Real.norm_eq_abs]; exact hpt x))
        rw [Real.norm_eq_abs] at h1
        have h2 : ∫ x in Ioi (0 : ℝ), |wPin (innerC0 + P * (x - 1))| * Np.eval a =
            Np.eval a * W1 / P := by
          have hset : ∫ x in Ioi (0 : ℝ), |wPin (innerC0 + P * (x - 1))| * Np.eval a =
              ∫ x, |wPin (innerC0 + P * (x - 1))| * Np.eval a := by
            apply setIntegral_eq_integral_of_forall_compl_eq_zero
            intro x hx
            have h1' : ¬ |innerC0 + P * (x - 1)| ≤ 1 := fun h => hx (hpos x h)
            push Not at h1'
            rw [hwPin.2.1 _ h1'.le]; simp
          rw [hset, integral_mul_const, integral_comp_pin (fun t => |wPin t|) innerC0 hP]
          simp only [W1]; ring
        linarith
      rw [abs_mul, abs_inv]
      calc d0⁻¹ * |∫ x in Ioi (0 : ℝ), _| ≤ d0⁻¹ * (Np.eval a * W1 / P) :=
            mul_le_mul_of_nonneg_left hint_bd (inv_nonneg.mpr hd0_pos.le)
        _ = (d0⁻¹ * Np.eval a * W1) / P := by ring
        _ ≤ 1 / 2 := by rw [div_le_iff₀ hP]; linarith
    linarith [(abs_le.mp hdiff).1]
  refine ⟨hden, fun u v S hS => ?_⟩
  have hbdC := R10.pinRawC_bound (ω := wPin) (V := fun x => (v x : ℂ)) (P := P) (S := S)
    hP hwPin.1.continuous hwPin.2.1 hpos fun x hx => by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hS x (hpos x hx).le hx
  rw [R10.pinRawC_ofReal, Complex.norm_real, Real.norm_eq_abs] at hbdC
  have hS0 : 0 ≤ S := by
    have hx1 : 0 ≤ (1 : ℝ) + (0 - innerC0) / P := by
      have h1 : |innerC0 + P * ((1 + (0 - innerC0) / P) - 1)| ≤ 1 := by
        have : innerC0 + P * ((1 + (0 - innerC0) / P) - 1) = 0 := by field_simp [hP.ne']; ring
        rw [this, abs_zero]; norm_num
      exact (hpos _ h1).le
    have h1 : |etaCoord P (1 + (0 - innerC0) / P)| ≤ 1 := by
      unfold etaCoord
      have : innerC0 + P * ((1 + (0 - innerC0) / P) - 1) = 0 := by field_simp [hP.ne']; ring
      rw [this, abs_zero]; norm_num
    exact le_trans (abs_nonneg _) (hS _ hx1 h1)
  rw [abs_div, abs_of_pos (by linarith : 0 < R10.pinNormDenom wPin P (profW' ν β))]
  calc |pinRaw wPin P v| / R10.pinNormDenom wPin P (profW' ν β)
      ≤ |pinRaw wPin P v| / (1 / 2) := div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hden
    _ = 2 * |pinRaw wPin P v| := by ring
    _ ≤ 2 * (d0⁻¹ * S * W1 / P) := mul_le_mul_of_nonneg_left hbdC (by norm_num)
    _ = (2 * d0⁻¹ * W1) / P * S := by ring
    _ ≤ (2 * d0⁻¹ * W1 + 1) / P * S := by
        apply mul_le_mul_of_nonneg_right _ hS0
        exact div_le_div_of_nonneg_right (by linarith) hP.le

/-- `S.pinCoeff j = pinFnAt wPin ν β (S.phiU j) (S.phiV j)` for every mode `j`. -/
lemma pinCoeff_eq_pinFnAt {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (j : ModeIdx) :
    S.pinCoeff j = pinFnAt wPin ν β (S.phiU j) (S.phiV j) := by
  unfold FiveModeData.pinCoeff pinFnAt R10.pinX R10.pinRawX R10.pinRawC pinRaw
  have heq : ∫ x in Ioi (0 : ℝ),
      (wPin (innerC0 + refP ν β * (x - 1)) : ℂ) * ouRep D.ha (S.phi j : H2Space a).2 x =
      ((∫ x in Ioi (0 : ℝ), wPin (innerC0 + refP ν β * (x - 1)) * S.phiV j x : ℝ) : ℂ) := by
    have hcongr : ∫ x in Ioi (0 : ℝ),
        (wPin (innerC0 + refP ν β * (x - 1)) : ℂ) * ouRep D.ha (S.phi j : H2Space a).2 x =
        ∫ x in Ioi (0 : ℝ), ((wPin (innerC0 + refP ν β * (x - 1)) * S.phiV j x : ℝ) : ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have hr := (S.hphi_real j x (mem_Ioi.mp hx).le).2
      have hrep : ouRep D.ha (S.phi j : H2Space a).2 x = (S.phiV j x : ℂ) := by
        apply Complex.ext
        · simp [FiveModeData.phiV, abs_of_pos (mem_Ioi.mp hx)]
        · simp [hr]
      rw [hrep, Complex.ofReal_mul]
    rw [hcongr]
    exact integral_ofReal
  rw [heq, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]

/-- `ouRep` of `refColAt ν β a` equals `(refFaU ν β, refFaV ν β)` pointwise on `[0, ∞)`. -/
lemma ouRep_refColAt_eq {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D)
    (hf'c : ContinuousOn (profF' ν β) (Ici 0)) (hw'c : ContinuousOn (profW' ν β) (Ici 0))
    (hFa_poly : ∃ CF : ℝ, ∀ x ≥ 0, |refFaU ν β x| + |refFaV ν β x| ≤ CF * (1 + x)) :
    ∀ x ≥ 0,
      ouRep D.ha (refColAt ν β a).1 x = (refFaU ν β x : ℂ) ∧
      ouRep D.ha (refColAt ν β a).2 x = (refFaV ν β x : ℂ) := by
  obtain ⟨CF, hCF⟩ := hFa_poly
  have hCF0 : 0 ≤ CF := by
    have := hCF 0 le_rfl; linarith [abs_nonneg (refFaU ν β 0), abs_nonneg (refFaV ν β 0)]
  have hmemU : MemLp (fun x => ((-(x * profF' ν β x) : ℝ) : ℂ)) 2 (ouMeasure a) := by
    have hcont : ContinuousOn (fun x => ((-(x * profF' ν β x) : ℝ) : ℂ)) (Ici 0) :=
      Complex.continuous_ofReal.comp_continuousOn ((continuousOn_id.mul hf'c).neg)
    have hmeas : AEStronglyMeasurable (fun x => ((-(x * profF' ν β x) : ℝ) : ℂ)) (ouMeasure a) := by
      unfold ouMeasure
      exact ((hcont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi).mono_ac
        (withDensity_absolutelyContinuous _ _)
    rw [memLp_two_iff_integrable_sq_norm hmeas]
    have hpg0 : PolyGrowth (refFaU ν β) := ⟨CF, 1, fun x hx => by
      rw [pow_one]; exact le_trans (le_add_of_nonneg_right (abs_nonneg _)) (hCF x hx)⟩
    have hpg : PolyGrowth (fun x => (refFaU ν β x) ^ 2) := hpg0.pow 2
    have hi := hpg.integrableOn D.ha ((continuousOn_id.mul hf'c).neg.pow 2)
    unfold ouMeasure
    rw [integrable_withDensity_iff (measurable_ouDensity a)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine hi.congr_fun (fun x _ => ?_) measurableSet_Ioi
    rw [ENNReal.toReal_ofReal (ouW_pos a x).le, ouW_eq_exp]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    unfold refFaU gw; ring
  have hmemV : MemLp (fun x => ((-(x * profW' ν β x) - 2 : ℝ) : ℂ)) 2 (ouMeasure a) := by
    have hcont : ContinuousOn (fun x => ((-(x * profW' ν β x) - 2 : ℝ) : ℂ)) (Ici 0) :=
      Complex.continuous_ofReal.comp_continuousOn (((continuousOn_id.mul hw'c).neg).sub continuousOn_const)
    have hmeas : AEStronglyMeasurable (fun x => ((-(x * profW' ν β x) - 2 : ℝ) : ℂ)) (ouMeasure a) := by
      unfold ouMeasure
      exact ((hcont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi).mono_ac
        (withDensity_absolutelyContinuous _ _)
    rw [memLp_two_iff_integrable_sq_norm hmeas]
    have hpg0 : PolyGrowth (refFaV ν β) := ⟨CF, 1, fun x hx => by
      rw [pow_one]; exact le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hCF x hx)⟩
    have hpg : PolyGrowth (fun x => (refFaV ν β x) ^ 2) := hpg0.pow 2
    have hi := hpg.integrableOn D.ha (((continuousOn_id.mul hw'c).neg.sub continuousOn_const).pow 2)
    unfold ouMeasure
    rw [integrable_withDensity_iff (measurable_ouDensity a)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine hi.congr_fun (fun x _ => ?_) measurableSet_Ioi
    rw [ENNReal.toReal_ofReal (ouW_pos a x).le, ouW_eq_exp]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    unfold refFaV gw; ring
  have hfd := R10.pairFormDomain.of_ouDomain S.hFa_dom
  have hae1 : ouRep D.ha (refColAt ν β a).1 =ᵐ[ouMeasure a] fun x => (refFaU ν β x : ℂ) := by
    have h1 := (ouRep_spec D.ha hfd.1).2.1
    have h2 : ((refColAt ν β a).1 : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (refFaU ν β x : ℂ) :=
      R10.toLpOU_coeFn_of_memLp hmemU
    exact h1.symm.trans h2
  have hae2 : ouRep D.ha (refColAt ν β a).2 =ᵐ[ouMeasure a] fun x => (refFaV ν β x : ℂ) := by
    have h1 := (ouRep_spec D.ha hfd.2).2.1
    have h2 : ((refColAt ν β a).2 : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (refFaV ν β x : ℂ) :=
      R10.toLpOU_coeFn_of_memLp hmemV
    exact h1.symm.trans h2
  have heq1 := eqOn_Ici_of_ae_ouMeasure (ouRep_spec D.ha hfd.1).1
    (Complex.continuous_ofReal.comp_continuousOn (continuousOn_id.mul hf'c).neg) hae1
  have heq2 := eqOn_Ici_of_ae_ouMeasure (ouRep_spec D.ha hfd.2).1
    (Complex.continuous_ofReal.comp_continuousOn ((continuousOn_id.mul hw'c).neg.sub continuousOn_const))
    hae2
  exact fun x hx => ⟨heq1 x hx, heq2 x hx⟩

/-- Exact equality `R10.y0Norm D.ha D.prof P M U = y0FnNorm a P M (profEvalE ν β) u v` when `U`
lies in `pairFormDomain D.ha` and has real continuous representatives `(u, v)` on `[0, ∞)`. -/
lemma y0Norm_eq_y0FnNorm_of_real {ν β a P M : ℝ} {D : ProfileCoupledData ν β a}
    {U : H2Space a} {u v : ℝ → ℝ}
    (hU : R10.pairFormDomain D.ha U)
    (hu : ∀ x ≥ 0, ouRep D.ha U.1 x = (u x : ℂ))
    (hv : ∀ x ≥ 0, ouRep D.ha U.2 x = (v x : ℂ)) :
    R10.y0Norm D.ha D.prof P M U = y0FnNorm a P M (profEvalE ν β) u v := by
  unfold R10.y0Norm y0FnNorm
  congr 1
  · unfold R10.stripSup stripSupFn
    congr 1; ext r; simp only [Set.mem_image, R10.obsStrip, stripSet, etaCoord, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x, hx, ?_⟩
      rw [Prod.norm_def, hu x hx.1, hv x hx.1, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x, hx, ?_⟩
      rw [Prod.norm_def, hu x hx.1, hv x hx.1, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
  · congr 1
    have hsq : ‖(D.prof.SE.op : HSpace a →L[ℂ] HSpace a) U.1‖ ^ 2 =
        ∫ x in Ioi (0 : ℝ), (√(profEvalE ν β x) * u x) ^ 2 * gw a x := by
      have h1 := norm_sq_mulOp_ouRep D.ha D.prof.SE.meas D.prof.SE.K0 D.prof.SE.bound hU.1
      change ‖(D.prof.SE.op : HSpace a →L[ℂ] HSpace a) U.1‖ ^ 2 = _ at h1
      rw [h1, integral_ouMeasure a]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have hx0 : 0 ≤ x := le_of_lt hx
      have hE : D.prof.E x = profEvalE ν β x := by rw [D.hE_eq, ← profEvalE_eq_profE hx0]
      show ouW a x • (√(D.prof.E x) ^ 2 * ‖ouRep D.ha U.1 x‖ ^ 2) = _
      rw [hE, hu x hx0, Complex.norm_real, Real.norm_eq_abs, sq_abs, smul_eq_mul, ouW_eq_exp]
      unfold gw; ring
    unfold xNorm
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Tail integral of `(1 + x)^k * gw a x` on `(R, ∞)` for `R ≥ 1, a ≥ 2 (k + 1)`:
`∫_R^∞ (1 + x)^k e^{-ax²/2} dx ≤ 2^{k+2} * R^k * e^{-aR²/2} / a`. -/
lemma gaussian_poly_tail_bound {a R : ℝ} {k : ℕ} (ha : 2 * (k + 1 : ℝ) ≤ a) (hR : 1 ≤ R) :
    ∫ x in Ioi R, (1 + x) ^ k * gw a x ≤ (2 : ℝ) ^ (k + 1) * R ^ k * gw a R := by
  have ha0 : 0 < a := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hR0 : 0 < R := by linarith
  have hi_lhs : IntegrableOn (fun x => (1 + x) ^ k * gw a x) (Ioi R) :=
    ((PolyGrowth.const 1 |>.add PolyGrowth.id').pow k |>.integrableOn ha0
      ((continuousOn_const.add continuousOn_id).pow k)).mono_set (Ioi_subset_Ioi hR0.le)
  have h1 : ∀ x ∈ Ioi R, (1 + x) ^ k * gw a x ≤
      (2 : ℝ) ^ k * R ^ k * gw a R * Real.exp (-(x - R)) := by
    intro x hx
    have hxR : R < x := hx
    have hx1 : 1 ≤ x := by linarith
    have h1x : 1 + x ≤ 2 * x := by linarith
    have hxk : (1 + x) ^ k ≤ 2 ^ k * x ^ k := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) h1x k
    have hxR_e : x / R ≤ Real.exp (x - R) := by
      have h := Real.add_one_le_exp (x - R)
      have hdiv : x / R ≤ x - R + 1 := by
        rw [div_le_iff₀ hR0]
        nlinarith
      linarith
    have hxRk : x ^ k ≤ R ^ k * Real.exp ((k : ℝ) * (x - R)) := by
      have hp := pow_le_pow_left₀ (by positivity) hxR_e k
      rw [div_pow, div_le_iff₀ (pow_pos hR0 k), ← Real.exp_nat_mul] at hp
      linarith
    have hgw : gw a x ≤ gw a R * Real.exp (-(a * R * (x - R))) := by
      unfold gw
      rw [← Real.exp_add, Real.exp_le_exp]
      have : 2 * R * (x - R) ≤ x ^ 2 - R ^ 2 := by nlinarith [sq_nonneg (x - R)]
      nlinarith
    have hexp_comb : Real.exp ((k : ℝ) * (x - R)) * Real.exp (-(a * R * (x - R))) ≤
        Real.exp (-(x - R)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have : (k : ℝ) + 1 ≤ a * R := by nlinarith
      nlinarith
    calc (1 + x) ^ k * gw a x
        ≤ (2 ^ k * (R ^ k * Real.exp ((k : ℝ) * (x - R)))) *
            (gw a R * Real.exp (-(a * R * (x - R)))) :=
          mul_le_mul (hxk.trans (mul_le_mul_of_nonneg_left hxRk (by positivity))) hgw
            (gw_pos a x).le (by positivity)
      _ = 2 ^ k * R ^ k * gw a R * (Real.exp ((k : ℝ) * (x - R)) * Real.exp (-(a * R * (x - R)))) := by
          ring
      _ ≤ 2 ^ k * R ^ k * gw a R * Real.exp (-(x - R)) :=
          mul_le_mul_of_nonneg_left hexp_comb (mul_nonneg (by positivity) (gw_pos a R).le)
  have hi_rhs : IntegrableOn (fun x => (2 : ℝ) ^ k * R ^ k * gw a R * Real.exp (-(x - R))) (Ioi R) := by
    have := integrableOn_exp_shift_Ioi (k := 1) (c := R) (x := R) one_pos
    exact (this.congr_fun (fun x _ => by ring_nf) measurableSet_Ioi).const_mul _
  have hint := setIntegral_mono_on hi_lhs hi_rhs measurableSet_Ioi h1
  rw [integral_const_mul] at hint
  have hval : ∫ x in Ioi R, Real.exp (-(x - R)) = 1 := by
    have := integral_exp_shift_Ioi (k := 1) (c := R) (x := R) one_pos
    simp only [neg_mul, one_mul, sub_self, neg_zero, Real.exp_zero, div_one] at this
    exact this
  rw [hval, mul_one] at hint
  have : (2 : ℝ) ^ k ≤ 2 ^ (k + 1) := by rw [pow_succ]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k]
  nlinarith [mul_nonneg (pow_nonneg hR0.le k) (gw_pos a R).le]

/-- `P_*(a) ≥ exp(a / 3)` for all `a ≥ 50000`. -/
lemma Pstar_ge_exp_div_three {a : ℝ} (ha : 50000 ≤ a) : Real.exp (a / 3) ≤ Pstar a := by
  obtain ⟨h1, -⟩ := Pstar_scale (by linarith : (1 : ℝ) ≤ a)
  exact (Real.exp_le_exp.mpr (by linarith : a / 3 ≤ a / 2)).trans (by linarith)

/-- Any polynomial `M * a ^ D` is dominated by `exp (a / 12)` and `M * exp (-cf * exp (a / 3))`
by `exp (-a * (H + 12))` for all sufficiently large `a`. -/
lemma exists_A0_dom {M : ℝ} (hM : 0 < M) (D : ℕ) {cf H : ℝ} (hcf : 0 < cf) (hH : 0 ≤ H) :
    ∃ A0 : ℝ, 50000 ≤ A0 ∧ ∀ a ≥ A0,
      M * a ^ D ≤ Real.exp (a / 12) ∧
      M * Real.exp (-(cf * Real.exp (a / 3))) ≤ Real.exp (-(a * (H + 12))) := by
  have h1 := (isLittleO_pow_exp_pos_mul_atTop D (show (0 : ℝ) < 1 / 12 by norm_num)).bound
    (show (0 : ℝ) < M⁻¹ by positivity)
  have h2 : ∀ᶠ a : ℝ in atTop,
      a * (H + 12) + Real.log M ≤ cf * Real.exp (a / 3) := by
    have h2' := (isLittleO_pow_exp_pos_mul_atTop 1 (show (0 : ℝ) < 1 / 3 by norm_num)).bound
      (show (0 : ℝ) < cf / (H + 13 + |Real.log M|) by positivity)
    filter_upwards [h2', eventually_ge_atTop (1 : ℝ)] with a ha ha1
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le, pow_one] at ha
    have hpos : 0 < H + 13 + |Real.log M| := by positivity
    have hmul : (H + 13 + |Real.log M|) * a ≤ cf * Real.exp (1 / 3 * a) := by
      have := mul_le_mul_of_nonneg_left ha hpos.le
      have heq : (H + 13 + |Real.log M|) * (cf / (H + 13 + |Real.log M|) * Real.exp (1 / 3 * a)) =
          cf * Real.exp (1 / 3 * a) := by field_simp [hpos.ne']
      linarith
    rw [show 1 / 3 * a = a / 3 by ring] at hmul
    nlinarith [le_abs_self (Real.log M), abs_nonneg (Real.log M)]
  obtain ⟨A0, hA0⟩ := eventually_atTop.mp ((h1.and h2).and (eventually_ge_atTop (50000 : ℝ)))
  refine ⟨A0, (hA0 A0 le_rfl).2, fun a ha => ?_⟩
  obtain ⟨⟨h1a, h2a⟩, _⟩ := hA0 a ha
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le] at h1a
  constructor
  · have := mul_le_mul_of_nonneg_left h1a hM.le
    rw [← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul, show 1 / 12 * a = a / 12 by ring] at this
    exact this
  · rw [← Real.exp_log hM, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)

/-- `p.eval a ≤ p.eval 1 * a ^ p.deg` for `a ≥ 1`. -/
lemma PosPoly.eval_le_eval_one_mul_pow (p : PosPoly) {a : ℝ} (ha : 1 ≤ a) :
    p.eval a ≤ p.eval 1 * a ^ p.deg := by
  unfold PosPoly.eval
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [Finset.mem_range] at hk
  have h1 : a ^ k ≤ a ^ p.deg := pow_le_pow_right₀ ha (Nat.lt_succ_iff.mp hk)
  simpa [one_pow, mul_one] using mul_le_mul_of_nonneg_left h1 (p.nonneg k)

end SharedBridge


end ThermoBlowup.Dyn.VIIB
