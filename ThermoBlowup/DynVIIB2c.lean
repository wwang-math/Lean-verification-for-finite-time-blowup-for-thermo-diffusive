/-
Copyright (c) 2026. All rights reserved.

# Track EVIIB (Part 2c): Central ODE (`#51 uc8:centralODE`)

Proves `linOpPt_refFa` and `uc8_centralODE_of` (decomposed into focused helpers for `MemLp`,
uniform polynomial envelope on inner/outer regions, and `C²` even compactly-supported cutoff fields).
-/
import ThermoBlowup.DynVIIB2b

open Real Set Filter Topology MeasureTheory Complex Metric
open ThermoBlowup.Dyn ThermoBlowup.Sectorial ThermoBlowup.SemigroupReal

namespace ThermoBlowup.Dyn.VIIB

section CentralODE

/-- Pointwise identity `(𝓛_β - 2 a) F_a = 2 μ F_0` for the canonical steady profile on `x ≥ 0`. -/
lemma linOpPt_refFa {ν β : ℝ} (hν0 : 0 < ν)
    (hSP : SteadyProfile (refA ν β) (refMu ν β) ν
      (asmF canonK canonK' β ν (mZero canonK canonK' β ν))
      (asmF' canonK canonK' β ν (mZero canonK canonK' β ν))
      (asmW canonK canonK' β ν (mZero canonK canonK' β ν))
      (asmW' canonK canonK' β ν (mZero canonK canonK' β ν))) (x : ℝ) :
    linOpPtU ν β (refFaU ν β) (refFaV ν β) x =
      2 * refA ν β * refFaU ν β x + 2 * refMu ν β * refF0U ν β x ∧
    linOpPtV ν β (refFaU ν β) (refFaV ν β) x =
      2 * refA ν β * refFaV ν β x := by
  set a := refA ν β
  set μ := refMu ν β
  set f := asmF canonK canonK' β ν (mZero canonK canonK' β ν)
  set f' := asmF' canonK canonK' β ν (mZero canonK canonK' β ν)
  set w := asmW canonK canonK' β ν (mZero canonK canonK' β ν)
  set w' := asmW' canonK canonK' β ν (mZero canonK canonK' β ν)
  have hf_eq : profF ν β = evenExt f := rfl
  have hw_eq : profW ν β = evenExt w := rfl
  have hf'_eq : profF' ν β = oddExt f' := rfl
  have hw'_eq : profW' ν β = oddExt w' := rfl
  have hst := fun y => steady_even hSP hν0 y
  -- First and second derivatives of `refFaU y = -(y * oddExt f' y)` and `refFaV y = -(y * oddExt w' y) - 2`
  have hd_FaU : ∀ y, HasDerivAt (refFaU ν β) (-(oddExt f' y + y * steadyF2 a μ ν f f' w |y|)) y := by
    intro y
    have h1 := ((hasDerivAt_id y).mul (hst y).2.1).neg
    refine h1.congr_deriv ?_; simp only [id_eq]; ring
  have hd_FaV : ∀ y, HasDerivAt (refFaV ν β) (-(oddExt w' y + y * steadyW2 a ν f w w' |y|)) y := by
    intro y
    have h1 := (((hasDerivAt_id y).mul (hst y).2.2.2.1).neg).sub_const 2
    refine h1.congr_deriv ?_; simp only [id_eq]; ring
  -- Notice `steadyF2 ... |y| = (a * y * oddExt f' y - (μ - exp (evenExt w y)) * evenExt f y) / ν`
  have hF2_eq : ∀ y, steadyF2 a μ ν f f' w |y| =
      (a * y * oddExt f' y - (μ - Real.exp (evenExt w y)) * evenExt f y) / ν := by
    intro y
    have h5 := (hst y).2.2.2.2.1
    field_simp [hν0.ne']; linarith
  have hW2_eq : ∀ y, steadyW2 a ν f w w' |y| =
      a * y * oddExt w' y - 1 / ν * Real.exp (evenExt w y) * evenExt f y + 2 * a := by
    intro y
    linarith [(hst y).2.2.2.2.2]
  have hd_F2 : HasDerivAt (fun y => steadyF2 a μ ν f f' w |y|)
      ((a * oddExt f' x + a * x * steadyF2 a μ ν f f' w |x| -
        (-(Real.exp (evenExt w x) * oddExt w' x)) * evenExt f x -
        (μ - Real.exp (evenExt w x)) * oddExt f' x) / ν) x := by
    have hfn : (fun y => steadyF2 a μ ν f f' w |y|) =
        fun y => (a * y * oddExt f' y - (μ - Real.exp (evenExt w y)) * evenExt f y) / ν :=
      funext hF2_eq
    rw [hfn]
    have h1 : HasDerivAt (fun y => a * y * oddExt f' y)
        (a * oddExt f' x + a * x * steadyF2 a μ ν f f' w |x|) x := by
      have := ((hasDerivAt_id x).const_mul a).mul (hst x).2.1
      refine this.congr_deriv ?_; simp only [id_eq]; ring
    have h2 : HasDerivAt (fun y => (μ - Real.exp (evenExt w y)) * evenExt f y)
        ((-(Real.exp (evenExt w x) * oddExt w' x)) * evenExt f x +
          (μ - Real.exp (evenExt w x)) * oddExt f' x) x := by
      have he : HasDerivAt (fun y => Real.exp (evenExt w y))
          (Real.exp (evenExt w x) * oddExt w' x) x := (hst x).2.2.1.exp
      have hsub : HasDerivAt (fun y => μ - Real.exp (evenExt w y))
          (-(Real.exp (evenExt w x) * oddExt w' x)) x := (hasDerivAt_const x μ).sub he |>.congr_deriv (by ring)
      exact hsub.mul (hst x).1
    exact ((h1.sub h2).div_const ν).congr_deriv (by ring)
  have hd_W2 : HasDerivAt (fun y => steadyW2 a ν f w w' |y|)
      (a * oddExt w' x + a * x * steadyW2 a ν f w w' |x| -
        1 / ν * (Real.exp (evenExt w x) * oddExt w' x * evenExt f x +
          Real.exp (evenExt w x) * oddExt f' x)) x := by
    have hfn : (fun y => steadyW2 a ν f w w' |y|) =
        fun y => a * y * oddExt w' y - 1 / ν * Real.exp (evenExt w y) * evenExt f y + 2 * a :=
      funext hW2_eq
    rw [hfn]
    have h1 : HasDerivAt (fun y => a * y * oddExt w' y)
        (a * oddExt w' x + a * x * steadyW2 a ν f w w' |x|) x := by
      have := ((hasDerivAt_id x).const_mul a).mul (hst x).2.2.2.1
      refine this.congr_deriv ?_; simp only [id_eq]; ring
    have h2 : HasDerivAt (fun y => 1 / ν * Real.exp (evenExt w y) * evenExt f y)
        (1 / ν * (Real.exp (evenExt w x) * oddExt w' x * evenExt f x +
          Real.exp (evenExt w x) * oddExt f' x)) x := by
      have he : HasDerivAt (fun y => Real.exp (evenExt w y))
          (Real.exp (evenExt w x) * oddExt w' x) x := (hst x).2.2.1.exp
      have h3 := (he.const_mul (1 / ν)).mul (hst x).1
      refine h3.congr_deriv ?_; ring
    exact ((h1.sub h2).add_const (2 * a)).congr_deriv (by ring)
  have hd2_FaU : deriv (deriv (refFaU ν β)) x =
      -(2 * steadyF2 a μ ν f f' w |x| + x * ((a * oddExt f' x + a * x * steadyF2 a μ ν f f' w |x| -
        (-(Real.exp (evenExt w x) * oddExt w' x)) * evenExt f x -
        (μ - Real.exp (evenExt w x)) * oddExt f' x) / ν)) := by
    have heq : deriv (refFaU ν β) = fun y => -(oddExt f' y + y * steadyF2 a μ ν f f' w |y|) :=
      funext fun y => (hd_FaU y).deriv
    rw [heq]
    have h2 : HasDerivAt (fun y => -(oddExt f' y + y * steadyF2 a μ ν f f' w |y|))
        (-(steadyF2 a μ ν f f' w |x| + (1 * steadyF2 a μ ν f f' w |x| +
          x * ((a * oddExt f' x + a * x * steadyF2 a μ ν f f' w |x| -
            (-(Real.exp (evenExt w x) * oddExt w' x)) * evenExt f x -
            (μ - Real.exp (evenExt w x)) * oddExt f' x) / ν)))) x :=
      ((hst x).2.1.add ((hasDerivAt_id x).mul hd_F2)).neg
    rw [h2.deriv]; ring
  have hd2_FaV : deriv (deriv (refFaV ν β)) x =
      -(2 * steadyW2 a ν f w w' |x| + x * (a * oddExt w' x + a * x * steadyW2 a ν f w w' |x| -
        1 / ν * (Real.exp (evenExt w x) * oddExt w' x * evenExt f x +
          Real.exp (evenExt w x) * oddExt f' x))) := by
    have heq : deriv (refFaV ν β) = fun y => -(oddExt w' y + y * steadyW2 a ν f w w' |y|) :=
      funext fun y => (hd_FaV y).deriv
    rw [heq]
    have h2 : HasDerivAt (fun y => -(oddExt w' y + y * steadyW2 a ν f w w' |y|))
        (-(steadyW2 a ν f w w' |x| + (1 * steadyW2 a ν f w w' |x| +
          x * (a * oddExt w' x + a * x * steadyW2 a ν f w w' |x| -
            1 / ν * (Real.exp (evenExt w x) * oddExt w' x * evenExt f x +
              Real.exp (evenExt w x) * oddExt f' x))))) x :=
      ((hst x).2.2.2.1.add ((hasDerivAt_id x).mul hd_W2)).neg
    rw [h2.deriv]; ring
  constructor
  · unfold linOpPtU profEvalE
    rw [(hd_FaU x).deriv, hd2_FaU, hF2_eq x]
    unfold refFaU refFaV refF0U
    change ν * _ - a * x * _ + μ * _ - Real.exp (evenExt w x) * _ = _
    rw [hf'_eq, hw'_eq, hf_eq]
    field_simp [hν0.ne']; ring
  · unfold linOpPtV profEvalE
    rw [(hd_FaV x).deriv, hd2_FaV, hW2_eq x]
    unfold refFaU refFaV
    change _ - a * x * _ + ν⁻¹ * Real.exp (evenExt w x) * _ = _
    rw [hf'_eq, hw'_eq, hf_eq]
    field_simp [hν0.ne']; ring


set_option maxHeartbeats 600000 in
private lemma centralODE_aug_memLp {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    {ρ : ℕ} {R : ℝ} {χ : ℝ → ℝ} {F₀ T₀ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ} {τmax : ℝ}
    {y : ChartTraj} {s₀ S s Mprof : ℝ}
    (hν0 : 0 < ν) (hχ : IsPhysCutoff R χ)
    (hCtx : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S) (hs_cc : s ∈ Icc s₀ S)
    (hβ : βmin ≤ y.β s) (ha0 : 0 < refA ν (y.β s))
    (hSP : SteadyProfile (refA ν (y.β s)) (refMu ν (y.β s)) ν
      (asmF canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν))
      (asmF' canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν))
      (asmW canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν))
      (asmW' canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν)))
    (hMprof0 : 0 ≤ Mprof)
    (hMprof_s : ∀ x ≥ 0,
      (|profF ν (y.β s) x| + |profW ν (y.β s) x| + |profF' ν (y.β s) x| + |profW' ν (y.β s) x| +
        |refFaU ν (y.β s) x| + |refFaV ν (y.β s) x| + |refSdotU ν (y.β s) x| + |refSdotV ν (y.β s) x| +
        |refFaDotU ν (y.β s) x| + |refFaDotV ν (y.β s) x| ≤ Mprof * (1 + x) ^ 4) ∧
      (∀ hβ' : βmin ≤ y.β s, ∀ i ∈ centralModes,
        |(PF.five (y.β s) hβ').phiU i x| + |(PF.five (y.β s) hβ').phiV i x| ≤ Mprof * (1 + x) ^ 4)) :
    (MemLp (fun x => ((y.state s).augUu ν ρ χ F x : ℂ)) 2 (ouMeasure (refA ν (y.β s))) ∧
     MemLp (fun x => ((y.state s).augUv ν ρ χ T x : ℂ)) 2 (ouMeasure (refA ν (y.β s)))) ∧
    (∀ i ∈ centralModes,
      MemLp (fun x => (((PF.five (y.β s) hβ).phiU i x : ℝ) : ℂ)) 2 (ouMeasure (refA ν (y.β s))) ∧
      MemLp (fun x => (((PF.five (y.β s) hβ).phiV i x : ℝ) : ℂ)) 2 (ouMeasure (refA ν (y.β s)))) ∧
    MemLp (fun x => ((y.state s).remRu PF ρ χ F T hβ x : ℂ)) 2 (ouMeasure (refA ν (y.β s))) ∧
    MemLp (fun x => ((y.state s).remRv PF ρ χ F T hβ x : ℂ)) 2 (ouMeasure (refA ν (y.β s))) := by
  have haug_mem : MemLp (fun x => ((y.state s).augUu ν ρ χ F x : ℂ)) 2 (ouMeasure (refA ν (y.β s))) ∧
      MemLp (fun x => ((y.state s).augUv ν ρ χ T x : ℂ)) 2 (ouMeasure (refA ν (y.β s))) := by
    have hτ := hCtx.τ_mem s hs_cc
    have hF_m : Measurable (F (y.τ s)) :=
      (hCtx.sol.cont_F.comp_continuous (continuous_const.prodMk continuous_id)
        (fun x => ⟨hτ, mem_univ _⟩)).measurable
    have hT_m : Measurable (T (y.τ s)) :=
      (hCtx.sol.cont_T.comp_continuous (continuous_const.prodMk continuous_id)
        (fun x => ⟨hτ, mem_univ _⟩)).measurable
    have hSP := hSP
    have hf_m : Measurable (profF ν (y.β s)) :=
      (continuous_iff_continuousAt.mpr fun x => (steady_even hSP hν0 x).1.continuousAt).measurable
    have hw_m : Measurable (profW ν (y.β s)) :=
      (continuous_iff_continuousAt.mpr fun x => (steady_even hSP hν0 x).2.2.1.continuousAt).measurable
    have hFaU_m : Measurable (refFaU ν (y.β s)) := by
      unfold refFaU
      exact (measurable_id.mul (continuous_iff_continuousAt.mpr fun x =>
        (steady_even hSP hν0 x).2.1.continuousAt).measurable).neg
    have hFaV_m : Measurable (refFaV ν (y.β s)) := by
      unfold refFaV
      exact ((measurable_id.mul (continuous_iff_continuousAt.mpr fun x =>
        (steady_even hSP hν0 x).2.2.2.1.continuousAt).measurable).neg).sub_const 2
    have hχ_m : Measurable (fun x => χ ((y.state s).lam ρ * x)) :=
      (hχ.1.continuous.comp (continuous_const.mul continuous_id)).measurable
    obtain ⟨Mb, hMb⟩ := hCtx.sol.bounded (y.τ s) hτ
    have hMb0 : 0 ≤ Mb := le_trans (abs_nonneg _) (hMb (y.τ s) ⟨hτ.1, le_rfl⟩ 0).1
    constructor
    · refine memLp_of_poly_bound
        (M := |(y.state s).q * ν| * Mb + (1 + |(y.state s).b|) * Mprof) (k := 4) ha0 (by positivity) ?_ fun x hx => ?_
      · unfold ChartState.augUu ChartState.cutVu ChartState.rawZu
        exact (hχ_m.mul (((hF_m.comp (measurable_const.mul measurable_id)).const_mul _).sub hf_m)).add
          (hFaU_m.const_mul _)
      · obtain ⟨hp1, _⟩ := hMprof_s x hx
        have h1x : 1 ≤ (1 + x) ^ 4 := one_le_pow₀ (by linarith)
        have hχ1 : |χ ((y.state s).lam ρ * x)| ≤ 1 := by
          rw [abs_of_nonneg (hχ.2.2.1 _).1]; exact (hχ.2.2.1 _).2
        have hFbd : |F (y.τ s) ((y.state s).lam ρ * x)| ≤ Mb := (hMb (y.τ s) ⟨hτ.1, le_rfl⟩ _).1
        have hf_bd : |profF ν (y.β s) x| ≤ Mprof * (1 + x) ^ 4 := by
          linarith [abs_nonneg (profW ν (y.β s) x), abs_nonneg (profF' ν (y.β s) x),
            abs_nonneg (profW' ν (y.β s) x), abs_nonneg (refFaU ν (y.β s) x),
            abs_nonneg (refFaV ν (y.β s) x), abs_nonneg (refSdotU ν (y.β s) x),
            abs_nonneg (refSdotV ν (y.β s) x), abs_nonneg (refFaDotU ν (y.β s) x),
            abs_nonneg (refFaDotV ν (y.β s) x)]
        have hFa_bd : |refFaU ν (y.β s) x| ≤ Mprof * (1 + x) ^ 4 := by
          linarith [abs_nonneg (profF ν (y.β s) x), abs_nonneg (profW ν (y.β s) x),
            abs_nonneg (profF' ν (y.β s) x), abs_nonneg (profW' ν (y.β s) x),
            abs_nonneg (refFaV ν (y.β s) x), abs_nonneg (refSdotU ν (y.β s) x),
            abs_nonneg (refSdotV ν (y.β s) x), abs_nonneg (refFaDotU ν (y.β s) x),
            abs_nonneg (refFaDotV ν (y.β s) x)]
        unfold ChartState.augUu ChartState.cutVu ChartState.rawZu
        have hτs : (y.state s).τ = y.τ s := rfl
        have hβs : (y.state s).β = y.β s := rfl
        rw [hτs, hβs]
        have h1 := abs_add_le (χ ((y.state s).lam ρ * x) * ((y.state s).q * ν * F (y.τ s) ((y.state s).lam ρ * x) - profF ν (y.β s) x))
          ((y.state s).b * refFaU ν (y.β s) x)
        rw [abs_mul, abs_mul] at h1
        have h2 : |(y.state s).q * ν * F (y.τ s) ((y.state s).lam ρ * x) - profF ν (y.β s) x| ≤
            |(y.state s).q * ν| * Mb + Mprof * (1 + x) ^ 4 := by
          have := abs_sub ((y.state s).q * ν * F (y.τ s) ((y.state s).lam ρ * x)) (profF ν (y.β s) x)
          rw [abs_mul] at this
          have h2a := mul_le_mul_of_nonneg_left hFbd (abs_nonneg ((y.state s).q * ν))
          linarith
        have h3 := mul_le_mul hχ1 h2 (abs_nonneg _) zero_le_one
        have h4 := mul_le_mul_of_nonneg_left hFa_bd (abs_nonneg (y.state s).b)
        have h5 : |(y.state s).q * ν| * Mb ≤ |(y.state s).q * ν| * Mb * (1 + x) ^ 4 :=
          le_mul_of_one_le_right (mul_nonneg (abs_nonneg _) hMb0) h1x
        linarith
    · refine memLp_of_poly_bound
        (M := |(y.state s).q| * (Mb + |(y.state s).Theta ρ|) + |(y.state s).Wh| + (1 + |(y.state s).b|) * Mprof)
        (k := 4) ha0 (by positivity) ?_ fun x hx => ?_
      · unfold ChartState.augUv ChartState.cutVv ChartState.rawZv
        exact (hχ_m.mul (((((hT_m.comp (measurable_const.mul measurable_id)).sub_const _).const_mul _).sub hw_m).add_const _)).add
          (hFaV_m.const_mul _)
      · obtain ⟨hp1, _⟩ := hMprof_s x hx
        have h1x : 1 ≤ (1 + x) ^ 4 := one_le_pow₀ (by linarith)
        have hχ1 : |χ ((y.state s).lam ρ * x)| ≤ 1 := by
          rw [abs_of_nonneg (hχ.2.2.1 _).1]; exact (hχ.2.2.1 _).2
        have hTbd : |T (y.τ s) ((y.state s).lam ρ * x)| ≤ Mb := (hMb (y.τ s) ⟨hτ.1, le_rfl⟩ _).2
        have hw_bd : |profW ν (y.β s) x| ≤ Mprof * (1 + x) ^ 4 := by
          linarith [abs_nonneg (profF ν (y.β s) x), abs_nonneg (profF' ν (y.β s) x),
            abs_nonneg (profW' ν (y.β s) x), abs_nonneg (refFaU ν (y.β s) x),
            abs_nonneg (refFaV ν (y.β s) x), abs_nonneg (refSdotU ν (y.β s) x),
            abs_nonneg (refSdotV ν (y.β s) x), abs_nonneg (refFaDotU ν (y.β s) x),
            abs_nonneg (refFaDotV ν (y.β s) x)]
        have hFa_bd : |refFaV ν (y.β s) x| ≤ Mprof * (1 + x) ^ 4 := by
          linarith [abs_nonneg (profF ν (y.β s) x), abs_nonneg (profW ν (y.β s) x),
            abs_nonneg (profF' ν (y.β s) x), abs_nonneg (profW' ν (y.β s) x),
            abs_nonneg (refFaU ν (y.β s) x), abs_nonneg (refSdotU ν (y.β s) x),
            abs_nonneg (refSdotV ν (y.β s) x), abs_nonneg (refFaDotU ν (y.β s) x),
            abs_nonneg (refFaDotV ν (y.β s) x)]
        unfold ChartState.augUv ChartState.cutVv ChartState.rawZv
        have hτs : (y.state s).τ = y.τ s := rfl
        have hβs : (y.state s).β = y.β s := rfl
        rw [hτs, hβs]
        have h1 := abs_add_le (χ ((y.state s).lam ρ * x) *
          ((y.state s).q * (T (y.τ s) ((y.state s).lam ρ * x) - (y.state s).Theta ρ) - profW ν (y.β s) x + (y.state s).Wh))
          ((y.state s).b * refFaV ν (y.β s) x)
        rw [abs_mul, abs_mul] at h1
        have h2 : |(y.state s).q * (T (y.τ s) ((y.state s).lam ρ * x) - (y.state s).Theta ρ) - profW ν (y.β s) x + (y.state s).Wh| ≤
            |(y.state s).q| * (Mb + |(y.state s).Theta ρ|) + |(y.state s).Wh| + Mprof * (1 + x) ^ 4 := by
          have t1 := abs_add_le ((y.state s).q * (T (y.τ s) ((y.state s).lam ρ * x) - (y.state s).Theta ρ) - profW ν (y.β s) x) (y.state s).Wh
          have t2 := abs_sub ((y.state s).q * (T (y.τ s) ((y.state s).lam ρ * x) - (y.state s).Theta ρ)) (profW ν (y.β s) x)
          rw [abs_mul] at t2
          have t3 := abs_sub (T (y.τ s) ((y.state s).lam ρ * x)) ((y.state s).Theta ρ)
          have t4 := mul_le_mul_of_nonneg_left
            (show |T (y.τ s) ((y.state s).lam ρ * x) - (y.state s).Theta ρ| ≤ Mb + |(y.state s).Theta ρ| by linarith)
            (abs_nonneg (y.state s).q)
          linarith
        have h3 := mul_le_mul hχ1 h2 (abs_nonneg _) zero_le_one
        have h4 := mul_le_mul_of_nonneg_left hFa_bd (abs_nonneg (y.state s).b)
        have h5 : |(y.state s).q| * (Mb + |(y.state s).Theta ρ|) + |(y.state s).Wh| ≤
            (|(y.state s).q| * (Mb + |(y.state s).Theta ρ|) + |(y.state s).Wh|) * (1 + x) ^ 4 :=
          le_mul_of_one_le_right (add_nonneg (mul_nonneg (abs_nonneg _) (by positivity)) (abs_nonneg _)) h1x
        linarith
  have hphi_mem : ∀ i ∈ centralModes,
      MemLp (fun x => (((PF.five (y.β s) hβ).phiU i x : ℝ) : ℂ)) 2 (ouMeasure (refA ν (y.β s))) ∧
      MemLp (fun x => (((PF.five (y.β s) hβ).phiV i x : ℝ) : ℂ)) 2 (ouMeasure (refA ν (y.β s))) := by
    intro i hi
    have hdom := ((PF.five (y.β s) hβ).phi i).2
    have hcu : Continuous ((PF.five (y.β s) hβ).phiU i) := by
      unfold FiveModeData.phiU
      exact Complex.continuous_re.comp
        ((continuousOn_ouRep _ (mem_formDomain_of_ouDomain _ ⟨_, hdom.1⟩)).comp_continuous
          continuous_abs fun x => abs_nonneg x)
    have hcv : Continuous ((PF.five (y.β s) hβ).phiV i) := by
      unfold FiveModeData.phiV
      exact Complex.continuous_re.comp
        ((continuousOn_ouRep _ (mem_formDomain_of_ouDomain _ ⟨_, hdom.2⟩)).comp_continuous
          continuous_abs fun x => abs_nonneg x)
    exact ⟨memLp_of_poly_bound (M := Mprof) (k := 4) ha0 hMprof0 hcu.measurable fun x hx => by
        linarith [(hMprof_s x hx).2 hβ i hi, abs_nonneg ((PF.five (y.β s) hβ).phiV i x)],
      memLp_of_poly_bound (M := Mprof) (k := 4) ha0 hMprof0 hcv.measurable fun x hx => by
        linarith [(hMprof_s x hx).2 hβ i hi, abs_nonneg ((PF.five (y.β s) hβ).phiU i x)]⟩
  have hRu_mem : MemLp (fun x => ((y.state s).remRu PF ρ χ F T hβ x : ℂ)) 2 (ouMeasure (refA ν (y.β s))) := by
    unfold ChartState.remRu
    have hw := (hphi_mem .weak (by simp [centralModes])).1.const_mul (((y.state s).modeQ PF ρ χ F T hβ .weak : ℝ) : ℂ)
    have ha := (hphi_mem .amp (by simp [centralModes])).1.const_mul (((y.state s).modeQ PF ρ χ F T hβ .amp : ℝ) : ℂ)
    convert (haug_mem.1.sub hw).sub ha using 1
    ext x; simp only [Pi.sub_apply, Complex.ofReal_sub, Complex.ofReal_mul]; rfl
  have hRv_mem : MemLp (fun x => ((y.state s).remRv PF ρ χ F T hβ x : ℂ)) 2 (ouMeasure (refA ν (y.β s))) := by
    unfold ChartState.remRv
    have hw := (hphi_mem .weak (by simp [centralModes])).2.const_mul (((y.state s).modeQ PF ρ χ F T hβ .weak : ℝ) : ℂ)
    have ha := (hphi_mem .amp (by simp [centralModes])).2.const_mul (((y.state s).modeQ PF ρ χ F T hβ .amp : ℝ) : ℂ)
    convert (haug_mem.2.sub hw).sub ha using 1
    ext x; simp only [Pi.sub_apply, Complex.ofReal_sub, Complex.ofReal_mul]; rfl
  exact ⟨haug_mem, hphi_mem, hRu_mem, hRv_mem⟩

set_option maxHeartbeats 800000 in
private lemma centralODE_inner_linV {ν : ℝ} {ρ : ℕ} {R : ℝ} {χ : ℝ → ℝ}
    {F₀ T₀ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ} {τmax : ℝ} {y : ChartTraj} {s₀ S t x : ℝ}
    {XM lamMax Ma Mμ Mq Mχ1 Mχ2 MF1 MT1 MF2 MT2 MprofX ME MZu MZv MZu1 MZv1 MZu2 MZv2 MlinV : ℝ}
    (hν12 : 1 / 2 ≤ ν) (hν1 : ν < 1) (hχ : IsPhysCutoff R χ)
    (hCtx : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S) (ht_oo : t ∈ Ioo s₀ S)
    (hSP : SteadyProfile (refA ν (y.β t)) (refMu ν (y.β t)) ν
      (asmF canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν))
      (asmF' canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν))
      (asmW canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν))
      (asmW' canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν)))
    (hx : 0 ≤ x) (hxXM : x ≤ XM) (hXM0 : 0 < XM)
    (hlamt0 : 0 < (y.state t).lam ρ) (hlamt_hi : (y.state t).lam ρ ≤ lamMax) (hlamMax0 : 0 ≤ lamMax)
    (hMa0 : 0 ≤ Ma) (hMμ0 : 0 ≤ Mμ) (hMq0 : 0 ≤ Mq)
    (hMχ10 : 0 ≤ Mχ1) (hMχ20 : 0 ≤ Mχ2)
    (hMprofX0 : 0 ≤ MprofX) (hME0 : 0 ≤ ME)
    (hMZu0 : 0 ≤ MZu) (hMZv0 : 0 ≤ MZv)
    (hMZu10 : 0 ≤ MZu1) (hMZv10 : 0 ≤ MZv1) (hMZu20 : 0 ≤ MZu2) (hMZv20 : 0 ≤ MZv2)
    (hMZu1_eq : MZu1 = Mq * ν * lamMax * MF1 + MprofX)
    (hMZv1_eq : MZv1 = Mq * lamMax * MT1 + MprofX)
    (hMZu2_eq : MZu2 = Mq * ν * lamMax ^ 2 * MF2 + (Ma * XM * MprofX + (Mμ + ME) * MprofX) / ν)
    (hMZv2_eq : MZv2 = Mq * lamMax ^ 2 * MT2 + (Ma * XM * MprofX + ν⁻¹ * ME * MprofX + 2 * Ma))
    (hMlinV_eq : MlinV = 2 * (lamMax ^ 2 * Mχ2 * (MZu + MZv) + 2 * lamMax * Mχ1 * (MZu1 + MZv1) +
        (MZu2 + MZv2)) + Ma * XM * (lamMax * Mχ1 * (MZu + MZv) + (MZu1 + MZv1)) +
        Mμ * MZu + 3 * ME * (MZu + MprofX * MZv))
    (hqt : 0 < (y.state t).q ∧ (y.state t).q ≤ Mq)
    (hat : 0 < refA ν (y.β t) ∧ refA ν (y.β t) ≤ Ma)
    (hμt : 0 < refMu ν (y.β t) ∧ refMu ν (y.β t) ≤ Mμ)
    (hEt : profEvalE ν (y.β t) x ≤ ME)
    (hprofX : |profF ν (y.β t) x| + |profW ν (y.β t) x| + |profF' ν (y.β t) x| + |profW' ν (y.β t) x| +
        |refFaU ν (y.β t) x| + |refFaV ν (y.β t) x| + |refSdotU ν (y.β t) x| + |refSdotV ν (y.β t) x| +
        |refFaDotU ν (y.β t) x| + |refFaDotV ν (y.β t) x| ≤ MprofX)
    (hZu_le : |(y.state t).rawZu ν ρ F x| ≤ MZu)
    (hZv_le : |(y.state t).rawZv ν ρ T x| ≤ MZv)
    (hMF1x : |dSpace F (y.τ t) ((y.state t).lam ρ * x)| ≤ MF1)
    (hMT1x : |dSpace T (y.τ t) ((y.state t).lam ρ * x)| ≤ MT1)
    (hMF2x : |dSpace2 F (y.τ t) ((y.state t).lam ρ * x)| ≤ MF2)
    (hMT2x : |dSpace2 T (y.τ t) ((y.state t).lam ρ * x)| ≤ MT2)
    (hχ1' : |deriv χ ((y.state t).lam ρ * x)| ≤ Mχ1)
    (hχ2' : |deriv (deriv χ) ((y.state t).lam ρ * x)| ≤ Mχ2) :
    |deriv ((y.state t).rawZu ν ρ F) x| ≤ MZu1 ∧
    |deriv ((y.state t).rawZv ν ρ T) x| ≤ MZv1 ∧
    |deriv ((y.state t).cutVu ν ρ χ F) x| ≤ lamMax * Mχ1 * MZu + MZu1 ∧
    |deriv ((y.state t).cutVv ν ρ χ T) x| ≤ lamMax * Mχ1 * MZv + MZv1 ∧
    (linOpPtU ν (y.β t) ((y.state t).augUu ν ρ χ F) ((y.state t).augUv ν ρ χ T) x =
        linOpPtU ν (y.β t) ((y.state t).cutVu ν ρ χ F) ((y.state t).cutVv ν ρ χ T) x +
        (y.state t).b * linOpPtU ν (y.β t) (refFaU ν (y.β t)) (refFaV ν (y.β t)) x ∧
     linOpPtV ν (y.β t) ((y.state t).augUu ν ρ χ F) ((y.state t).augUv ν ρ χ T) x =
        linOpPtV ν (y.β t) ((y.state t).cutVu ν ρ χ F) ((y.state t).cutVv ν ρ χ T) x +
        (y.state t).b * linOpPtV ν (y.β t) (refFaU ν (y.β t)) (refFaV ν (y.β t)) x) ∧
    |linOpPtU ν (y.β t) ((y.state t).cutVu ν ρ χ F) ((y.state t).cutVv ν ρ χ T) x| +
      |linOpPtV ν (y.β t) ((y.state t).cutVu ν ρ χ F) ((y.state t).cutVv ν ρ χ T) x| ≤ MlinV := by
  have hν0 : 0 < ν := by linarith
  have hχ_c2 : ContDiff ℝ 2 χ := hχ.1.of_le (by simp)
  let u : ℝ → ℝ → ℝ := fun τ' z => (y.state τ').augUu ν ρ χ F z
  let v : ℝ → ℝ → ℝ := fun τ' z => (y.state τ').augUv ν ρ χ T z
  have hF_c2 := hCtx.sol.contDiffSpace_F (y.τ t) (hCtx.τ_mem_Ioo ht_oo)
  have hT_c2 := hCtx.sol.contDiffSpace_T (y.τ t) (hCtx.τ_mem_Ioo ht_oo)
  have hF1_c1 : ContDiff ℝ 1 (deriv (F (y.τ t))) := ((contDiff_succ_iff_deriv (n := 1)).mp hF_c2).2.2
  have hT1_c1 : ContDiff ℝ 1 (deriv (T (y.τ t))) := ((contDiff_succ_iff_deriv (n := 1)).mp hT_c2).2.2
  have hχ1_c1 : ContDiff ℝ 1 (deriv χ) := ((contDiff_succ_iff_deriv (n := 1)).mp hχ_c2).2.2
  have hd_Zu : ∀ z, HasDerivAt ((y.state t).rawZu ν ρ F)
      ((y.state t).q * ν * (y.state t).lam ρ * dSpace F (y.τ t) ((y.state t).lam ρ * z) -
        profF' ν (y.β t) z) z := fun z => by
    unfold ChartState.rawZu dSpace
    have h1 := ((hF_c2.differentiable two_ne_zero ((y.state t).lam ρ * z)).hasDerivAt.comp z
      ((hasDerivAt_id z).const_mul ((y.state t).lam ρ))).const_mul ((y.state t).q * ν)
    refine (h1.sub (steady_even hSP hν0 z).1).congr_deriv ?_
    have hF' : oddExt (asmF' canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν)) z = profF' ν (y.β t) z := rfl
    rw [hF']; ring
  have hd_Zv : ∀ z, HasDerivAt ((y.state t).rawZv ν ρ T)
      ((y.state t).q * (y.state t).lam ρ * dSpace T (y.τ t) ((y.state t).lam ρ * z) -
        profW' ν (y.β t) z) z := fun z => by
    unfold ChartState.rawZv dSpace
    have h1 := (((hT_c2.differentiable two_ne_zero ((y.state t).lam ρ * z)).hasDerivAt.comp z
      ((hasDerivAt_id z).const_mul ((y.state t).lam ρ))).sub_const ((y.state t).Theta ρ)).const_mul (y.state t).q
    refine ((h1.sub (steady_even hSP hν0 z).2.2.1).add_const (y.state t).Wh).congr_deriv ?_
    have hW' : oddExt (asmW' canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν)) z = profW' ν (y.β t) z := rfl
    rw [hW']; ring
  have hd2_Zu : deriv (deriv ((y.state t).rawZu ν ρ F)) x =
      (y.state t).q * ν * (y.state t).lam ρ ^ 2 * dSpace2 F (y.τ t) ((y.state t).lam ρ * x) -
        steadyF2 (refA ν (y.β t)) (refMu ν (y.β t)) ν
          (asmF canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν))
          (asmF' canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν))
          (asmW canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν)) |x| := by
    have heq : deriv ((y.state t).rawZu ν ρ F) = fun z =>
        (y.state t).q * ν * (y.state t).lam ρ * dSpace F (y.τ t) ((y.state t).lam ρ * z) -
          profF' ν (y.β t) z := funext fun z => (hd_Zu z).deriv
    rw [heq]
    have hdF1 : HasDerivAt (dSpace F (y.τ t)) (dSpace2 F (y.τ t) ((y.state t).lam ρ * x)) ((y.state t).lam ρ * x) := by
      unfold dSpace dSpace2
      exact (hF1_c1.differentiable one_ne_zero _).hasDerivAt
    have h1 := (hdF1.comp x ((hasDerivAt_id x).const_mul ((y.state t).lam ρ))).const_mul ((y.state t).q * ν * (y.state t).lam ρ)
    have h2 : HasDerivAt (fun z => (y.state t).q * ν * (y.state t).lam ρ * dSpace F (y.τ t) ((y.state t).lam ρ * z) -
          profF' ν (y.β t) z)
        ((y.state t).q * ν * (y.state t).lam ρ * (dSpace2 F (y.τ t) ((y.state t).lam ρ * x) * ((y.state t).lam ρ * 1)) -
          steadyF2 (refA ν (y.β t)) (refMu ν (y.β t)) ν
            (asmF canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν))
            (asmF' canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν))
            (asmW canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν)) |x|) x :=
      h1.sub (steady_even hSP hν0 x).2.1
    rw [h2.deriv]; ring
  have hd2_Zv : deriv (deriv ((y.state t).rawZv ν ρ T)) x =
      (y.state t).q * (y.state t).lam ρ ^ 2 * dSpace2 T (y.τ t) ((y.state t).lam ρ * x) -
        steadyW2 (refA ν (y.β t)) ν
          (asmF canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν))
          (asmW canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν))
          (asmW' canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν)) |x| := by
    have heq : deriv ((y.state t).rawZv ν ρ T) = fun z =>
        (y.state t).q * (y.state t).lam ρ * dSpace T (y.τ t) ((y.state t).lam ρ * z) -
          profW' ν (y.β t) z := funext fun z => (hd_Zv z).deriv
    rw [heq]
    have hdT1 : HasDerivAt (dSpace T (y.τ t)) (dSpace2 T (y.τ t) ((y.state t).lam ρ * x)) ((y.state t).lam ρ * x) := by
      unfold dSpace dSpace2
      exact (hT1_c1.differentiable one_ne_zero _).hasDerivAt
    have h1 := (hdT1.comp x ((hasDerivAt_id x).const_mul ((y.state t).lam ρ))).const_mul ((y.state t).q * (y.state t).lam ρ)
    have h2 : HasDerivAt (fun z => (y.state t).q * (y.state t).lam ρ * dSpace T (y.τ t) ((y.state t).lam ρ * z) -
          profW' ν (y.β t) z)
        ((y.state t).q * (y.state t).lam ρ * (dSpace2 T (y.τ t) ((y.state t).lam ρ * x) * ((y.state t).lam ρ * 1)) -
          steadyW2 (refA ν (y.β t)) ν
            (asmF canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν))
            (asmW canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν))
            (asmW' canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν)) |x|) x :=
      h1.sub (steady_even hSP hν0 x).2.2.2.1
    rw [h2.deriv]; ring
  -- Bounds on `deriv Zu, deriv Zv, deriv2 Zu, deriv2 Zv`
  have hdZu_le : |deriv ((y.state t).rawZu ν ρ F) x| ≤ MZu1 := by
    rw [(hd_Zu x).deriv]
    have h1 := hMF1x
    have hf' : |profF' ν (y.β t) x| ≤ MprofX := by
      linarith [abs_nonneg (profF ν (y.β t) x), abs_nonneg (profW ν (y.β t) x),
        abs_nonneg (profW' ν (y.β t) x), abs_nonneg (refFaU ν (y.β t) x),
        abs_nonneg (refFaV ν (y.β t) x), abs_nonneg (refSdotU ν (y.β t) x),
        abs_nonneg (refSdotV ν (y.β t) x), abs_nonneg (refFaDotU ν (y.β t) x),
        abs_nonneg (refFaDotV ν (y.β t) x)]
    have htri := abs_sub ((y.state t).q * ν * (y.state t).lam ρ * dSpace F (y.τ t) ((y.state t).lam ρ * x)) (profF' ν (y.β t) x)
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hqt.1, abs_of_pos hν0, abs_of_pos hlamt0] at htri
    have hmul : (y.state t).q * ν * (y.state t).lam ρ * |dSpace F (y.τ t) ((y.state t).lam ρ * x)| ≤ Mq * ν * lamMax * MF1 :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hqt.2 hν0.le) hlamt_hi hlamt0.le (by positivity))
        h1 (abs_nonneg _) (by positivity)
    rw [hMZu1_eq]; linarith
  have hdZv_le : |deriv ((y.state t).rawZv ν ρ T) x| ≤ MZv1 := by
    rw [(hd_Zv x).deriv]
    have h1 := hMT1x
    have hw' : |profW' ν (y.β t) x| ≤ MprofX := by
      linarith [abs_nonneg (profF ν (y.β t) x), abs_nonneg (profW ν (y.β t) x),
        abs_nonneg (profF' ν (y.β t) x), abs_nonneg (refFaU ν (y.β t) x),
        abs_nonneg (refFaV ν (y.β t) x), abs_nonneg (refSdotU ν (y.β t) x),
        abs_nonneg (refSdotV ν (y.β t) x), abs_nonneg (refFaDotU ν (y.β t) x),
        abs_nonneg (refFaDotV ν (y.β t) x)]
    have htri := abs_sub ((y.state t).q * (y.state t).lam ρ * dSpace T (y.τ t) ((y.state t).lam ρ * x)) (profW' ν (y.β t) x)
    rw [abs_mul, abs_mul, abs_of_pos hqt.1, abs_of_pos hlamt0] at htri
    have hmul : (y.state t).q * (y.state t).lam ρ * |dSpace T (y.τ t) ((y.state t).lam ρ * x)| ≤ Mq * lamMax * MT1 :=
      mul_le_mul (mul_le_mul hqt.2 hlamt_hi hlamt0.le (by positivity)) h1 (abs_nonneg _) (by positivity)
    rw [hMZv1_eq]; linarith
  have hd2Zu_le : |deriv (deriv ((y.state t).rawZu ν ρ F)) x| ≤ MZu2 := by
    rw [hd2_Zu]
    have h1 := hMF2x
    have hF2 : |steadyF2 (refA ν (y.β t)) (refMu ν (y.β t)) ν
        (asmF canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν))
        (asmF' canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν))
        (asmW canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν)) (|x|)| ≤
        (Ma * XM * MprofX + (Mμ + ME) * MprofX) / ν := by
      unfold steadyF2
      rw [abs_div, abs_of_pos hν0]
      apply div_le_div_of_nonneg_right _ hν0.le
      rw [abs_of_nonneg hx]
      have hf' : |asmF' canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) x| ≤ MprofX := by
        have : profF' ν (y.β t) x = asmF' canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) x := by
          unfold profF'; simp [hx]
        rw [← this]
        linarith [abs_nonneg (profF ν (y.β t) x), abs_nonneg (profW ν (y.β t) x),
          abs_nonneg (profW' ν (y.β t) x), abs_nonneg (refFaU ν (y.β t) x),
          abs_nonneg (refFaV ν (y.β t) x), abs_nonneg (refSdotU ν (y.β t) x),
          abs_nonneg (refSdotV ν (y.β t) x), abs_nonneg (refFaDotU ν (y.β t) x),
          abs_nonneg (refFaDotV ν (y.β t) x)]
      have hf : |asmF canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) x| ≤ MprofX := by
        have : profF ν (y.β t) x = asmF canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) x := by
          unfold profF; rw [abs_of_nonneg hx]
        rw [← this]
        linarith [abs_nonneg (profW ν (y.β t) x), abs_nonneg (profF' ν (y.β t) x),
          abs_nonneg (profW' ν (y.β t) x), abs_nonneg (refFaU ν (y.β t) x),
          abs_nonneg (refFaV ν (y.β t) x), abs_nonneg (refSdotU ν (y.β t) x),
          abs_nonneg (refSdotV ν (y.β t) x), abs_nonneg (refFaDotU ν (y.β t) x),
          abs_nonneg (refFaDotV ν (y.β t) x)]
      have hE : Real.exp (asmW canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) x) ≤ ME := by
        have : profEvalE ν (y.β t) x = Real.exp (asmW canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) x) := by
          unfold profEvalE profW; rw [abs_of_nonneg hx]
        rwa [← this]
      have t1 := abs_sub (refA ν (y.β t) * x * asmF' canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) x)
        ((refMu ν (y.β t) - Real.exp (asmW canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) x)) *
          asmF canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) x)
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hat.1, abs_of_nonneg hx] at t1
      have hsub : |refMu ν (y.β t) - Real.exp (asmW canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) x)| ≤ Mμ + ME := by
        have := abs_sub (refMu ν (y.β t)) (Real.exp (asmW canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) x))
        rw [abs_of_pos hμt.1, abs_of_pos (Real.exp_pos _)] at this; linarith
      have hm1 : refA ν (y.β t) * x * |asmF' canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) x| ≤ Ma * XM * MprofX :=
        mul_le_mul (mul_le_mul hat.2 hxXM hx (by positivity)) hf' (abs_nonneg _) (by positivity)
      have hm2 : |refMu ν (y.β t) - Real.exp (asmW canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) x)| *
          |asmF canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) x| ≤ (Mμ + ME) * MprofX :=
        mul_le_mul hsub hf (abs_nonneg _) (by positivity)
      linarith
    have htri := abs_sub ((y.state t).q * ν * (y.state t).lam ρ ^ 2 * dSpace2 F (y.τ t) ((y.state t).lam ρ * x))
      (steadyF2 (refA ν (y.β t)) (refMu ν (y.β t)) ν
        (asmF canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν))
        (asmF' canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν))
        (asmW canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν)) (|x|))
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hqt.1, abs_of_pos hν0, abs_of_pos (sq_pos_of_pos hlamt0)] at htri
    have hmul : (y.state t).q * ν * (y.state t).lam ρ ^ 2 * |dSpace2 F (y.τ t) ((y.state t).lam ρ * x)| ≤ Mq * ν * lamMax ^ 2 * MF2 :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hqt.2 hν0.le)
        (pow_le_pow_left₀ hlamt0.le hlamt_hi 2) (sq_nonneg _) (by positivity)) h1 (abs_nonneg _) (by positivity)
    rw [hMZu2_eq]; linarith
  have hd2Zv_le : |deriv (deriv ((y.state t).rawZv ν ρ T)) x| ≤ MZv2 := by
    rw [hd2_Zv]
    have h1 := hMT2x
    have hW2 : |steadyW2 (refA ν (y.β t)) ν
        (asmF canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν))
        (asmW canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν))
        (asmW' canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν)) (|x|)| ≤
        Ma * XM * MprofX + ν⁻¹ * ME * MprofX + 2 * Ma := by
      unfold steadyW2; rw [abs_of_nonneg hx]
      have hw' : |asmW' canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) x| ≤ MprofX := by
        have : profW' ν (y.β t) x = asmW' canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) x := by
          unfold profW'; simp [hx]
        rw [← this]
        linarith [abs_nonneg (profF ν (y.β t) x), abs_nonneg (profW ν (y.β t) x),
          abs_nonneg (profF' ν (y.β t) x), abs_nonneg (refFaU ν (y.β t) x),
          abs_nonneg (refFaV ν (y.β t) x), abs_nonneg (refSdotU ν (y.β t) x),
          abs_nonneg (refSdotV ν (y.β t) x), abs_nonneg (refFaDotU ν (y.β t) x),
          abs_nonneg (refFaDotV ν (y.β t) x)]
      have hf : |asmF canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) x| ≤ MprofX := by
        have : profF ν (y.β t) x = asmF canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) x := by
          unfold profF; rw [abs_of_nonneg hx]
        rw [← this]
        linarith [abs_nonneg (profW ν (y.β t) x), abs_nonneg (profF' ν (y.β t) x),
          abs_nonneg (profW' ν (y.β t) x), abs_nonneg (refFaU ν (y.β t) x),
          abs_nonneg (refFaV ν (y.β t) x), abs_nonneg (refSdotU ν (y.β t) x),
          abs_nonneg (refSdotV ν (y.β t) x), abs_nonneg (refFaDotU ν (y.β t) x),
          abs_nonneg (refFaDotV ν (y.β t) x)]
      have hE : Real.exp (asmW canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) x) ≤ ME := by
        have : profEvalE ν (y.β t) x = Real.exp (asmW canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) x) := by
          unfold profEvalE profW; rw [abs_of_nonneg hx]
        rwa [← this]
      have t1 := abs_add_le (refA ν (y.β t) * x * asmW' canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) x -
        1 / ν * Real.exp (asmW canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) x) *
          asmF canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) x) (2 * refA ν (y.β t))
      have t2 := abs_sub (refA ν (y.β t) * x * asmW' canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) x)
        (1 / ν * Real.exp (asmW canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) x) *
          asmF canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) x)
      simp only [abs_mul, abs_of_pos hat.1, abs_of_nonneg hx,
        abs_of_pos (one_div_pos.mpr hν0), abs_of_pos (Real.exp_pos _), abs_of_pos (by linarith : 0 < 2 * refA ν (y.β t))] at t1 t2
      have hm1 : refA ν (y.β t) * x * |asmW' canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) x| ≤ Ma * XM * MprofX :=
        mul_le_mul (mul_le_mul hat.2 hxXM hx (by positivity)) hw' (abs_nonneg _) (by positivity)
      have hm2 : 1 / ν * Real.exp (asmW canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) x) *
          |asmF canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) x| ≤ ν⁻¹ * ME * MprofX := by
        rw [one_div]; exact mul_le_mul (mul_le_mul_of_nonneg_left hE (inv_nonneg.mpr hν0.le)) hf (abs_nonneg _) (by positivity)
      linarith
    have htri := abs_sub ((y.state t).q * (y.state t).lam ρ ^ 2 * dSpace2 T (y.τ t) ((y.state t).lam ρ * x))
      (steadyW2 (refA ν (y.β t)) ν
        (asmF canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν))
        (asmW canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν))
        (asmW' canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν)) (|x|))
    rw [abs_mul, abs_mul, abs_of_pos hqt.1, abs_of_pos (sq_pos_of_pos hlamt0)] at htri
    have hmul : (y.state t).q * (y.state t).lam ρ ^ 2 * |dSpace2 T (y.τ t) ((y.state t).lam ρ * x)| ≤ Mq * lamMax ^ 2 * MT2 :=
      mul_le_mul (mul_le_mul hqt.2 (pow_le_pow_left₀ hlamt0.le hlamt_hi 2) (sq_nonneg _) (by positivity)) h1 (abs_nonneg _) (by positivity)
    rw [hMZv2_eq]; linarith
  -- Now bound `|u t x| + |v t x| + |du t x| + |dv t x| ≤ Min ≤ 2 * (Mout + Min + 1) * (1 + x)^4`
  have hχ01 := hχ.2.2.1 ((y.state t).lam ρ * x)
  have hVu_le : |(y.state t).cutVu ν ρ χ F x| ≤ MZu := by
    unfold ChartState.cutVu; rw [abs_mul, abs_of_nonneg hχ01.1]
    exact (mul_le_mul hχ01.2 hZu_le (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
  have hVv_le : |(y.state t).cutVv ν ρ χ T x| ≤ MZv := by
    unfold ChartState.cutVv; rw [abs_mul, abs_of_nonneg hχ01.1]
    exact (mul_le_mul hχ01.2 hZv_le (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
  -- Derivatives of `cutVu, cutVv`
  have hd_χ : ∀ z, HasDerivAt (fun w => χ ((y.state t).lam ρ * w))
      ((y.state t).lam ρ * deriv χ ((y.state t).lam ρ * z)) z := fun z => by
    have := ((hχ.1.differentiable (by simp) _).hasDerivAt.comp z
      ((hasDerivAt_id z).const_mul ((y.state t).lam ρ)))
    refine this.congr_deriv ?_; simp only [id_eq, mul_one]; ring
  have hd_Vu : ∀ z, HasDerivAt ((y.state t).cutVu ν ρ χ F)
      ((y.state t).lam ρ * deriv χ ((y.state t).lam ρ * z) * (y.state t).rawZu ν ρ F z +
        χ ((y.state t).lam ρ * z) * deriv ((y.state t).rawZu ν ρ F) z) z := fun z => by
    exact ((hd_χ z).mul (hd_Zu z)).congr_deriv (by rw [(hd_Zu z).deriv])
  have hd_Vv : ∀ z, HasDerivAt ((y.state t).cutVv ν ρ χ T)
      ((y.state t).lam ρ * deriv χ ((y.state t).lam ρ * z) * (y.state t).rawZv ν ρ T z +
        χ ((y.state t).lam ρ * z) * deriv ((y.state t).rawZv ν ρ T) z) z := fun z => by
    exact ((hd_χ z).mul (hd_Zv z)).congr_deriv (by rw [(hd_Zv z).deriv])
  have hd2_Vu : deriv (deriv ((y.state t).cutVu ν ρ χ F)) x =
      (y.state t).lam ρ ^ 2 * deriv (deriv χ) ((y.state t).lam ρ * x) * (y.state t).rawZu ν ρ F x +
      2 * (y.state t).lam ρ * deriv χ ((y.state t).lam ρ * x) * deriv ((y.state t).rawZu ν ρ F) x +
      χ ((y.state t).lam ρ * x) * deriv (deriv ((y.state t).rawZu ν ρ F)) x := by
    have heq : deriv ((y.state t).cutVu ν ρ χ F) = fun z =>
        (y.state t).lam ρ * deriv χ ((y.state t).lam ρ * z) * (y.state t).rawZu ν ρ F z +
          χ ((y.state t).lam ρ * z) * deriv ((y.state t).rawZu ν ρ F) z := funext fun z => (hd_Vu z).deriv
    rw [heq]
    have hdχ1 : HasDerivAt (fun z => (y.state t).lam ρ * deriv χ ((y.state t).lam ρ * z))
        ((y.state t).lam ρ ^ 2 * deriv (deriv χ) ((y.state t).lam ρ * x)) x := by
      have := ((hχ1_c1.differentiable one_ne_zero _).hasDerivAt.comp x
        ((hasDerivAt_id x).const_mul ((y.state t).lam ρ))).const_mul ((y.state t).lam ρ)
      refine this.congr_deriv ?_; simp only [id_eq, mul_one]; ring
    have hdZ1 : HasDerivAt (deriv ((y.state t).rawZu ν ρ F)) (deriv (deriv ((y.state t).rawZu ν ρ F)) x) x := by
      have hfn : deriv ((y.state t).rawZu ν ρ F) = fun z =>
          (y.state t).q * ν * (y.state t).lam ρ * dSpace F (y.τ t) ((y.state t).lam ρ * z) - profF' ν (y.β t) z :=
        funext fun z => (hd_Zu z).deriv
      have hdF1 : HasDerivAt (dSpace F (y.τ t)) (dSpace2 F (y.τ t) ((y.state t).lam ρ * x)) ((y.state t).lam ρ * x) := by
        unfold dSpace dSpace2; exact (hF1_c1.differentiable one_ne_zero _).hasDerivAt
      have h1 : HasDerivAt (fun z => (y.state t).q * ν * (y.state t).lam ρ * dSpace F (y.τ t) ((y.state t).lam ρ * z) -
          profF' ν (y.β t) z) _ x :=
        ((hdF1.comp x ((hasDerivAt_id x).const_mul ((y.state t).lam ρ))).const_mul
          ((y.state t).q * ν * (y.state t).lam ρ)).sub (steady_even hSP hν0 x).2.1
      rw [← hfn] at h1
      exact h1.congr_deriv h1.deriv.symm
    have htot := (hdχ1.mul (hd_Zu x)).add ((hd_χ x).mul hdZ1)
    have htd := htot.deriv
    rw [← (hd_Zu x).deriv] at htd
    exact htd.trans (by ring)
  have hd2_Vv : deriv (deriv ((y.state t).cutVv ν ρ χ T)) x =
      (y.state t).lam ρ ^ 2 * deriv (deriv χ) ((y.state t).lam ρ * x) * (y.state t).rawZv ν ρ T x +
      2 * (y.state t).lam ρ * deriv χ ((y.state t).lam ρ * x) * deriv ((y.state t).rawZv ν ρ T) x +
      χ ((y.state t).lam ρ * x) * deriv (deriv ((y.state t).rawZv ν ρ T)) x := by
    have heq : deriv ((y.state t).cutVv ν ρ χ T) = fun z =>
        (y.state t).lam ρ * deriv χ ((y.state t).lam ρ * z) * (y.state t).rawZv ν ρ T z +
          χ ((y.state t).lam ρ * z) * deriv ((y.state t).rawZv ν ρ T) z := funext fun z => (hd_Vv z).deriv
    rw [heq]
    have hdχ1 : HasDerivAt (fun z => (y.state t).lam ρ * deriv χ ((y.state t).lam ρ * z))
        ((y.state t).lam ρ ^ 2 * deriv (deriv χ) ((y.state t).lam ρ * x)) x := by
      have := ((hχ1_c1.differentiable one_ne_zero _).hasDerivAt.comp x
        ((hasDerivAt_id x).const_mul ((y.state t).lam ρ))).const_mul ((y.state t).lam ρ)
      refine this.congr_deriv ?_; simp only [id_eq, mul_one]; ring
    have hdZ1 : HasDerivAt (deriv ((y.state t).rawZv ν ρ T)) (deriv (deriv ((y.state t).rawZv ν ρ T)) x) x := by
      have hfn : deriv ((y.state t).rawZv ν ρ T) = fun z =>
          (y.state t).q * (y.state t).lam ρ * dSpace T (y.τ t) ((y.state t).lam ρ * z) - profW' ν (y.β t) z :=
        funext fun z => (hd_Zv z).deriv
      have hdT1 : HasDerivAt (dSpace T (y.τ t)) (dSpace2 T (y.τ t) ((y.state t).lam ρ * x)) ((y.state t).lam ρ * x) := by
        unfold dSpace dSpace2; exact (hT1_c1.differentiable one_ne_zero _).hasDerivAt
      have h1 : HasDerivAt (fun z => (y.state t).q * (y.state t).lam ρ * dSpace T (y.τ t) ((y.state t).lam ρ * z) -
          profW' ν (y.β t) z) _ x :=
        ((hdT1.comp x ((hasDerivAt_id x).const_mul ((y.state t).lam ρ))).const_mul
          ((y.state t).q * (y.state t).lam ρ)).sub (steady_even hSP hν0 x).2.2.2.1
      rw [← hfn] at h1
      exact h1.congr_deriv h1.deriv.symm
    have htot := (hdχ1.mul (hd_Zv x)).add ((hd_χ x).mul hdZ1)
    have htd := htot.deriv
    rw [← (hd_Zv x).deriv] at htd
    exact htd.trans (by ring)
  -- Linearity of `linOpPtU/V` on `u = cutV + b F_a`
  have hlin_split : linOpPtU ν (y.β t) (u t) (v t) x =
        linOpPtU ν (y.β t) ((y.state t).cutVu ν ρ χ F) ((y.state t).cutVv ν ρ χ T) x +
        (y.state t).b * linOpPtU ν (y.β t) (refFaU ν (y.β t)) (refFaV ν (y.β t)) x ∧
      linOpPtV ν (y.β t) (u t) (v t) x =
        linOpPtV ν (y.β t) ((y.state t).cutVu ν ρ χ F) ((y.state t).cutVv ν ρ χ T) x +
        (y.state t).b * linOpPtV ν (y.β t) (refFaU ν (y.β t)) (refFaV ν (y.β t)) x := by
    have hdFaU_all : ∀ z, DifferentiableAt ℝ (refFaU ν (y.β t)) z := fun z => by
      unfold refFaU; exact ((differentiableAt_id.mul (steady_even hSP hν0 z).2.1.differentiableAt).neg)
    have hdFaV_all : ∀ z, DifferentiableAt ℝ (refFaV ν (y.β t)) z := fun z => by
      unfold refFaV; exact ((differentiableAt_id.mul (steady_even hSP hν0 z).2.2.2.1.differentiableAt).neg.sub_const 2)
    have hd2FaU : DifferentiableAt ℝ (deriv (refFaU ν (y.β t))) x := by
      have hda : ∀ z, HasDerivAt (refFaU ν (y.β t))
          (-(profF' ν (y.β t) z + z * steadyF2 (refA ν (y.β t)) (refMu ν (y.β t)) ν
            (asmF canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν))
            (asmF' canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν))
            (asmW canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν)) |z|)) z := fun z => by
        have := ((hasDerivAt_id z).mul (steady_even hSP hν0 z).2.1).neg
        refine this.congr_deriv ?_; simp only [id_eq, one_mul]; rfl
      have heq : deriv (refFaU ν (y.β t)) = fun z =>
          -(profF' ν (y.β t) z + z * ((refA ν (y.β t) * z * profF' ν (y.β t) z -
            (refMu ν (y.β t) - Real.exp (profW ν (y.β t) z)) * profF ν (y.β t) z) / ν)) := by
        funext z; rw [(hda z).deriv]; congr 2
        have h5 : ν * steadyF2 (refA ν (y.β t)) (refMu ν (y.β t)) ν
            (asmF canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν))
            (asmF' canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν))
            (asmW canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν)) |z| -
            refA ν (y.β t) * z * profF' ν (y.β t) z =
            (Real.exp (profW ν (y.β t) z) - refMu ν (y.β t)) * profF ν (y.β t) z :=
          (steady_even hSP hν0 z).2.2.2.2.1
        have hF2 : steadyF2 (refA ν (y.β t)) (refMu ν (y.β t)) ν
            (asmF canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν))
            (asmF' canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν))
            (asmW canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν)) |z| =
          (refA ν (y.β t) * z * profF' ν (y.β t) z -
            (refMu ν (y.β t) - Real.exp (profW ν (y.β t) z)) * profF ν (y.β t) z) / ν := by
          field_simp [hν0.ne']; linarith
        rw [hF2]
      rw [heq]
      have d1 : DifferentiableAt ℝ (profF' ν (y.β t)) x := (steady_even hSP hν0 x).2.1.differentiableAt
      have d2 : DifferentiableAt ℝ (profF ν (y.β t)) x := (steady_even hSP hν0 x).1.differentiableAt
      have d3 : DifferentiableAt ℝ (profW ν (y.β t)) x := (steady_even hSP hν0 x).2.2.1.differentiableAt
      exact (d1.add (differentiableAt_id.mul ((((differentiableAt_id.const_mul _).mul d1).sub
        ((differentiableAt_const _ |>.sub d3.exp).mul d2)).div_const ν))).neg
    have hd2FaV : DifferentiableAt ℝ (deriv (refFaV ν (y.β t))) x := by
      have hda : ∀ z, HasDerivAt (refFaV ν (y.β t))
          (-(profW' ν (y.β t) z + z * steadyW2 (refA ν (y.β t)) ν
            (asmF canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν))
            (asmW canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν))
            (asmW' canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν)) |z|)) z := fun z => by
        have := (((hasDerivAt_id z).mul (steady_even hSP hν0 z).2.2.2.1).neg).sub_const 2
        refine this.congr_deriv ?_; simp only [id_eq, one_mul]; rfl
      have heq : deriv (refFaV ν (y.β t)) = fun z =>
          -(profW' ν (y.β t) z + z * (refA ν (y.β t) * z * profW' ν (y.β t) z -
            1 / ν * Real.exp (profW ν (y.β t) z) * profF ν (y.β t) z + 2 * refA ν (y.β t))) := by
        funext z; rw [(hda z).deriv]; congr 3
        have h6 : steadyW2 (refA ν (y.β t)) ν
            (asmF canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν))
            (asmW canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν))
            (asmW' canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν)) |z| -
            refA ν (y.β t) * z * profW' ν (y.β t) z =
            2 * refA ν (y.β t) - 1 / ν * Real.exp (profW ν (y.β t) z) * profF ν (y.β t) z :=
          (steady_even hSP hν0 z).2.2.2.2.2
        linarith
      rw [heq]
      have d1 : DifferentiableAt ℝ (profW' ν (y.β t)) x := (steady_even hSP hν0 x).2.2.2.1.differentiableAt
      have d2 : DifferentiableAt ℝ (profF ν (y.β t)) x := (steady_even hSP hν0 x).1.differentiableAt
      have d3 : DifferentiableAt ℝ (profW ν (y.β t)) x := (steady_even hSP hν0 x).2.2.1.differentiableAt
      exact (d1.add (differentiableAt_id.mul ((((differentiableAt_id.const_mul _).mul d1).sub
        ((d3.exp.const_mul (1 / ν)).mul d2)).add_const _))).neg
    have hd2Vu_diff : DifferentiableAt ℝ (deriv ((y.state t).cutVu ν ρ χ F)) x := by
      have heq : deriv ((y.state t).cutVu ν ρ χ F) = fun z =>
          (y.state t).lam ρ * deriv χ ((y.state t).lam ρ * z) * (y.state t).rawZu ν ρ F z +
            χ ((y.state t).lam ρ * z) * deriv ((y.state t).rawZu ν ρ F) z := funext fun z => (hd_Vu z).deriv
      rw [heq]
      have hdZ1 : DifferentiableAt ℝ (deriv ((y.state t).rawZu ν ρ F)) x := by
        have hfn : deriv ((y.state t).rawZu ν ρ F) = fun z =>
            (y.state t).q * ν * (y.state t).lam ρ * dSpace F (y.τ t) ((y.state t).lam ρ * z) - profF' ν (y.β t) z :=
          funext fun z => (hd_Zu z).deriv
        rw [hfn]
        have hdF1 : DifferentiableAt ℝ (dSpace F (y.τ t)) ((y.state t).lam ρ * x) :=
          hF1_c1.differentiable one_ne_zero _
        exact ((hdF1.comp x (differentiableAt_id.const_mul _)).const_mul _).sub (steady_even hSP hν0 x).2.1.differentiableAt
      have dχ0 := (hχ.1.differentiable (by simp) ((y.state t).lam ρ * x)).comp x (differentiableAt_id.const_mul _)
      have dχ1 := (hχ1_c1.differentiable one_ne_zero ((y.state t).lam ρ * x)).comp x (differentiableAt_id.const_mul _)
      exact ((dχ1.const_mul _).mul (hd_Zu x).differentiableAt).add (dχ0.mul hdZ1)
    have hd2Vv_diff : DifferentiableAt ℝ (deriv ((y.state t).cutVv ν ρ χ T)) x := by
      have heq : deriv ((y.state t).cutVv ν ρ χ T) = fun z =>
          (y.state t).lam ρ * deriv χ ((y.state t).lam ρ * z) * (y.state t).rawZv ν ρ T z +
            χ ((y.state t).lam ρ * z) * deriv ((y.state t).rawZv ν ρ T) z := funext fun z => (hd_Vv z).deriv
      rw [heq]
      have hdZ1 : DifferentiableAt ℝ (deriv ((y.state t).rawZv ν ρ T)) x := by
        have hfn : deriv ((y.state t).rawZv ν ρ T) = fun z =>
            (y.state t).q * (y.state t).lam ρ * dSpace T (y.τ t) ((y.state t).lam ρ * z) - profW' ν (y.β t) z :=
          funext fun z => (hd_Zv z).deriv
        rw [hfn]
        have hdT1 : DifferentiableAt ℝ (dSpace T (y.τ t)) ((y.state t).lam ρ * x) :=
          hT1_c1.differentiable one_ne_zero _
        exact ((hdT1.comp x (differentiableAt_id.const_mul _)).const_mul _).sub (steady_even hSP hν0 x).2.2.2.1.differentiableAt
      have dχ0 := (hχ.1.differentiable (by simp) ((y.state t).lam ρ * x)).comp x (differentiableAt_id.const_mul _)
      have dχ1 := (hχ1_c1.differentiable one_ne_zero ((y.state t).lam ρ * x)).comp x (differentiableAt_id.const_mul _)
      exact ((dχ1.const_mul _).mul (hd_Zv x).differentiableAt).add (dχ0.mul hdZ1)
    have hdu_eq : deriv (u t) = fun z => deriv ((y.state t).cutVu ν ρ χ F) z + (y.state t).b * deriv (refFaU ν (y.β t)) z :=
      funext fun z =>
        ((hd_Vu z).differentiableAt.hasDerivAt.add ((hdFaU_all z).hasDerivAt.const_mul (y.state t).b)).deriv
    have hdv_eq : deriv (v t) = fun z => deriv ((y.state t).cutVv ν ρ χ T) z + (y.state t).b * deriv (refFaV ν (y.β t)) z :=
      funext fun z =>
        ((hd_Vv z).differentiableAt.hasDerivAt.add ((hdFaV_all z).hasDerivAt.const_mul (y.state t).b)).deriv
    have hd2u_eq : deriv (deriv (u t)) x = deriv (deriv ((y.state t).cutVu ν ρ χ F)) x +
        (y.state t).b * deriv (deriv (refFaU ν (y.β t))) x := by
      rw [hdu_eq]
      exact (hd2Vu_diff.hasDerivAt.add (hd2FaU.hasDerivAt.const_mul (y.state t).b)).deriv
    have hd2v_eq : deriv (deriv (v t)) x = deriv (deriv ((y.state t).cutVv ν ρ χ T)) x +
        (y.state t).b * deriv (deriv (refFaV ν (y.β t))) x := by
      rw [hdv_eq]
      exact (hd2Vv_diff.hasDerivAt.add (hd2FaV.hasDerivAt.const_mul (y.state t).b)).deriv
    constructor
    · unfold linOpPtU; rw [hd2u_eq, hdu_eq]
      unfold u v ChartState.augUu ChartState.augUv
      have hβt : (y.state t).β = y.β t := rfl; rw [hβt]; ring
    · unfold linOpPtV; rw [hd2v_eq, hdv_eq]
      unfold u v ChartState.augUu ChartState.augUv
      have hβt : (y.state t).β = y.β t := rfl; rw [hβt]; ring
  -- Bound `linOpPtU/V (cutV)` and `sourceGU_u'/v'` by `MlinV` and `Msrc`
  have hdVu_le : |deriv ((y.state t).cutVu ν ρ χ F) x| ≤ lamMax * Mχ1 * MZu + MZu1 := by
    rw [(hd_Vu x).deriv]
    have h1 := abs_add_le ((y.state t).lam ρ * deriv χ ((y.state t).lam ρ * x) * (y.state t).rawZu ν ρ F x)
      (χ ((y.state t).lam ρ * x) * deriv ((y.state t).rawZu ν ρ F) x)
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hlamt0, abs_of_nonneg hχ01.1] at h1
    have hm1 : (y.state t).lam ρ * |deriv χ ((y.state t).lam ρ * x)| * |(y.state t).rawZu ν ρ F x| ≤ lamMax * Mχ1 * MZu :=
      mul_le_mul (mul_le_mul hlamt_hi hχ1' (abs_nonneg _) (by positivity)) hZu_le (abs_nonneg _) (by positivity)
    have hm2 : χ ((y.state t).lam ρ * x) * |deriv ((y.state t).rawZu ν ρ F) x| ≤ MZu1 :=
      (mul_le_mul hχ01.2 hdZu_le (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
    linarith
  have hdVv_le : |deriv ((y.state t).cutVv ν ρ χ T) x| ≤ lamMax * Mχ1 * MZv + MZv1 := by
    rw [(hd_Vv x).deriv]
    have h1 := abs_add_le ((y.state t).lam ρ * deriv χ ((y.state t).lam ρ * x) * (y.state t).rawZv ν ρ T x)
      (χ ((y.state t).lam ρ * x) * deriv ((y.state t).rawZv ν ρ T) x)
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hlamt0, abs_of_nonneg hχ01.1] at h1
    have hm1 : (y.state t).lam ρ * |deriv χ ((y.state t).lam ρ * x)| * |(y.state t).rawZv ν ρ T x| ≤ lamMax * Mχ1 * MZv :=
      mul_le_mul (mul_le_mul hlamt_hi hχ1' (abs_nonneg _) (by positivity)) hZv_le (abs_nonneg _) (by positivity)
    have hm2 : χ ((y.state t).lam ρ * x) * |deriv ((y.state t).rawZv ν ρ T) x| ≤ MZv1 :=
      (mul_le_mul hχ01.2 hdZv_le (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
    linarith
  have hd2Vu_le : |deriv (deriv ((y.state t).cutVu ν ρ χ F)) x| ≤
      lamMax ^ 2 * Mχ2 * MZu + 2 * lamMax * Mχ1 * MZu1 + MZu2 := by
    rw [hd2_Vu]
    have t1 := abs_add_le ((y.state t).lam ρ ^ 2 * deriv (deriv χ) ((y.state t).lam ρ * x) * (y.state t).rawZu ν ρ F x +
      2 * (y.state t).lam ρ * deriv χ ((y.state t).lam ρ * x) * deriv ((y.state t).rawZu ν ρ F) x)
      (χ ((y.state t).lam ρ * x) * deriv (deriv ((y.state t).rawZu ν ρ F)) x)
    have t2 := abs_add_le ((y.state t).lam ρ ^ 2 * deriv (deriv χ) ((y.state t).lam ρ * x) * (y.state t).rawZu ν ρ F x)
      (2 * (y.state t).lam ρ * deriv χ ((y.state t).lam ρ * x) * deriv ((y.state t).rawZu ν ρ F) x)
    simp only [abs_mul, abs_of_pos (sq_pos_of_pos hlamt0),
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hlamt0, abs_of_nonneg hχ01.1] at t1 t2
    have hm1 : (y.state t).lam ρ ^ 2 * |deriv (deriv χ) ((y.state t).lam ρ * x)| * |(y.state t).rawZu ν ρ F x| ≤
        lamMax ^ 2 * Mχ2 * MZu :=
      mul_le_mul (mul_le_mul (pow_le_pow_left₀ hlamt0.le hlamt_hi 2) hχ2' (abs_nonneg _) (by positivity))
        hZu_le (abs_nonneg _) (by positivity)
    have hm2 : 2 * (y.state t).lam ρ * |deriv χ ((y.state t).lam ρ * x)| * |deriv ((y.state t).rawZu ν ρ F) x| ≤
        2 * lamMax * Mχ1 * MZu1 :=
      mul_le_mul (mul_le_mul (by linarith) hχ1' (abs_nonneg _) (by positivity)) hdZu_le (abs_nonneg _) (by positivity)
    have hm3 : χ ((y.state t).lam ρ * x) * |deriv (deriv ((y.state t).rawZu ν ρ F)) x| ≤ MZu2 :=
      (mul_le_mul hχ01.2 hd2Zu_le (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
    linarith
  have hd2Vv_le : |deriv (deriv ((y.state t).cutVv ν ρ χ T)) x| ≤
      lamMax ^ 2 * Mχ2 * MZv + 2 * lamMax * Mχ1 * MZv1 + MZv2 := by
    rw [hd2_Vv]
    have t1 := abs_add_le ((y.state t).lam ρ ^ 2 * deriv (deriv χ) ((y.state t).lam ρ * x) * (y.state t).rawZv ν ρ T x +
      2 * (y.state t).lam ρ * deriv χ ((y.state t).lam ρ * x) * deriv ((y.state t).rawZv ν ρ T) x)
      (χ ((y.state t).lam ρ * x) * deriv (deriv ((y.state t).rawZv ν ρ T)) x)
    have t2 := abs_add_le ((y.state t).lam ρ ^ 2 * deriv (deriv χ) ((y.state t).lam ρ * x) * (y.state t).rawZv ν ρ T x)
      (2 * (y.state t).lam ρ * deriv χ ((y.state t).lam ρ * x) * deriv ((y.state t).rawZv ν ρ T) x)
    simp only [abs_mul, abs_of_pos (sq_pos_of_pos hlamt0),
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hlamt0, abs_of_nonneg hχ01.1] at t1 t2
    have hm1 : (y.state t).lam ρ ^ 2 * |deriv (deriv χ) ((y.state t).lam ρ * x)| * |(y.state t).rawZv ν ρ T x| ≤
        lamMax ^ 2 * Mχ2 * MZv :=
      mul_le_mul (mul_le_mul (pow_le_pow_left₀ hlamt0.le hlamt_hi 2) hχ2' (abs_nonneg _) (by positivity))
        hZv_le (abs_nonneg _) (by positivity)
    have hm2 : 2 * (y.state t).lam ρ * |deriv χ ((y.state t).lam ρ * x)| * |deriv ((y.state t).rawZv ν ρ T) x| ≤
        2 * lamMax * Mχ1 * MZv1 :=
      mul_le_mul (mul_le_mul (by linarith) hχ1' (abs_nonneg _) (by positivity)) hdZv_le (abs_nonneg _) (by positivity)
    have hm3 : χ ((y.state t).lam ρ * x) * |deriv (deriv ((y.state t).rawZv ν ρ T)) x| ≤ MZv2 :=
      (mul_le_mul hχ01.2 hd2Zv_le (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
    linarith
  have hlinV_bd : |linOpPtU ν (y.β t) ((y.state t).cutVu ν ρ χ F) ((y.state t).cutVv ν ρ χ T) x| +
      |linOpPtV ν (y.β t) ((y.state t).cutVu ν ρ χ F) ((y.state t).cutVv ν ρ χ T) x| ≤ MlinV := by
    have hνi : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith
    have hf_le : |profF ν (y.β t) x| ≤ MprofX := by
      linarith [abs_nonneg (profW ν (y.β t) x), abs_nonneg (profF' ν (y.β t) x),
        abs_nonneg (profW' ν (y.β t) x), abs_nonneg (refFaU ν (y.β t) x),
        abs_nonneg (refFaV ν (y.β t) x), abs_nonneg (refSdotU ν (y.β t) x),
        abs_nonneg (refSdotV ν (y.β t) x), abs_nonneg (refFaDotU ν (y.β t) x),
        abs_nonneg (refFaDotV ν (y.β t) x)]
    have hreact : profEvalE ν (y.β t) x * |(y.state t).cutVu ν ρ χ F x + profF ν (y.β t) x * (y.state t).cutVv ν ρ χ T x| ≤
        ME * (MZu + MprofX * MZv) := by
      have h1 : |(y.state t).cutVu ν ρ χ F x + profF ν (y.β t) x * (y.state t).cutVv ν ρ χ T x| ≤ MZu + MprofX * MZv := by
        have htr := abs_add_le ((y.state t).cutVu ν ρ χ F x) (profF ν (y.β t) x * (y.state t).cutVv ν ρ χ T x)
        rw [abs_mul] at htr
        have hfv := mul_le_mul hf_le hVv_le (abs_nonneg _) hMprofX0
        linarith
      exact mul_le_mul hEt h1 (abs_nonneg _) hME0
    have hlu : |linOpPtU ν (y.β t) ((y.state t).cutVu ν ρ χ F) ((y.state t).cutVv ν ρ χ T) x| ≤
        (lamMax ^ 2 * Mχ2 * MZu + 2 * lamMax * Mχ1 * MZu1 + MZu2) +
        Ma * XM * (lamMax * Mχ1 * MZu + MZu1) + Mμ * MZu + ME * (MZu + MprofX * MZv) := by
      unfold linOpPtU
      have t1 := abs_sub (ν * deriv (deriv ((y.state t).cutVu ν ρ χ F)) x - refA ν (y.β t) * x * deriv ((y.state t).cutVu ν ρ χ F) x +
        refMu ν (y.β t) * (y.state t).cutVu ν ρ χ F x)
        (profEvalE ν (y.β t) x * ((y.state t).cutVu ν ρ χ F x + profF ν (y.β t) x * (y.state t).cutVv ν ρ χ T x))
      have t2 := abs_add_le (ν * deriv (deriv ((y.state t).cutVu ν ρ χ F)) x - refA ν (y.β t) * x * deriv ((y.state t).cutVu ν ρ χ F) x)
        (refMu ν (y.β t) * (y.state t).cutVu ν ρ χ F x)
      have t3 := abs_sub (ν * deriv (deriv ((y.state t).cutVu ν ρ χ F)) x)
        (refA ν (y.β t) * x * deriv ((y.state t).cutVu ν ρ χ F) x)
      simp only [abs_mul, abs_of_pos hν0, abs_of_pos hat.1,
        abs_of_nonneg hx, abs_of_pos hμt.1, abs_of_pos (show 0 < profEvalE ν (y.β t) x from Real.exp_pos _)] at t1 t2 t3
      have hm1 : ν * |deriv (deriv ((y.state t).cutVu ν ρ χ F)) x| ≤
          lamMax ^ 2 * Mχ2 * MZu + 2 * lamMax * Mχ1 * MZu1 + MZu2 := by
        have hmul := mul_le_mul hν1.le hd2Vu_le (abs_nonneg _) zero_le_one
        rw [one_mul] at hmul; exact hmul
      have hm2 : refA ν (y.β t) * x * |deriv ((y.state t).cutVu ν ρ χ F) x| ≤ Ma * XM * (lamMax * Mχ1 * MZu + MZu1) :=
        mul_le_mul (mul_le_mul hat.2 hxXM hx (by positivity)) hdVu_le (abs_nonneg _) (by positivity)
      have hm3 : refMu ν (y.β t) * |(y.state t).cutVu ν ρ χ F x| ≤ Mμ * MZu :=
        mul_le_mul hμt.2 hVu_le (abs_nonneg _) (by positivity)
      linarith
    have hlv : |linOpPtV ν (y.β t) ((y.state t).cutVu ν ρ χ F) ((y.state t).cutVv ν ρ χ T) x| ≤
        (lamMax ^ 2 * Mχ2 * MZv + 2 * lamMax * Mχ1 * MZv1 + MZv2) +
        Ma * XM * (lamMax * Mχ1 * MZv + MZv1) + 2 * (ME * (MZu + MprofX * MZv)) := by
      unfold linOpPtV
      have t1 := abs_add_le (deriv (deriv ((y.state t).cutVv ν ρ χ T)) x - refA ν (y.β t) * x * deriv ((y.state t).cutVv ν ρ χ T) x)
        (ν⁻¹ * profEvalE ν (y.β t) x * ((y.state t).cutVu ν ρ χ F x + profF ν (y.β t) x * (y.state t).cutVv ν ρ χ T x))
      have t2 := abs_sub (deriv (deriv ((y.state t).cutVv ν ρ χ T)) x)
        (refA ν (y.β t) * x * deriv ((y.state t).cutVv ν ρ χ T) x)
      simp only [abs_mul, abs_of_pos hat.1, abs_of_nonneg hx,
        abs_of_pos (inv_pos.mpr hν0), abs_of_pos (show 0 < profEvalE ν (y.β t) x from Real.exp_pos _)] at t1 t2
      have hm2 : refA ν (y.β t) * x * |deriv ((y.state t).cutVv ν ρ χ T) x| ≤ Ma * XM * (lamMax * Mχ1 * MZv + MZv1) :=
        mul_le_mul (mul_le_mul hat.2 hxXM hx (by positivity)) hdVv_le (abs_nonneg _) (by positivity)
      have hm3 : ν⁻¹ * profEvalE ν (y.β t) x * |(y.state t).cutVu ν ρ χ F x + profF ν (y.β t) x * (y.state t).cutVv ν ρ χ T x| ≤
          2 * (ME * (MZu + MprofX * MZv)) := by
        rw [mul_assoc]; exact mul_le_mul hνi hreact (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) (by norm_num)
      linarith
    have hnn1 : 0 ≤ lamMax ^ 2 * Mχ2 * (MZu + MZv) + 2 * lamMax * Mχ1 * (MZu1 + MZv1) + (MZu2 + MZv2) := by positivity
    have he_lin : ((lamMax ^ 2 * Mχ2 * MZu + 2 * lamMax * Mχ1 * MZu1 + MZu2) +
        Ma * XM * (lamMax * Mχ1 * MZu + MZu1) + Mμ * MZu + ME * (MZu + MprofX * MZv)) +
        ((lamMax ^ 2 * Mχ2 * MZv + 2 * lamMax * Mχ1 * MZv1 + MZv2) +
        Ma * XM * (lamMax * Mχ1 * MZv + MZv1) + 2 * (ME * (MZu + MprofX * MZv))) +
        (lamMax ^ 2 * Mχ2 * (MZu + MZv) + 2 * lamMax * Mχ1 * (MZu1 + MZv1) + (MZu2 + MZv2)) = MlinV := by
      rw [hMlinV_eq]; ring
    linarith
  exact ⟨hdZu_le, hdZv_le, hdVu_le, hdVv_le, hlin_split, hlinV_bd⟩

set_option maxHeartbeats 800000 in
private lemma centralODE_inner_src {ν : ℝ} {ρ : ℕ} {R : ℝ} {χ : ℝ → ℝ}
    {F : ℝ → ℝ → ℝ} {T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ S t x : ℝ}
    {XM lamMax Ma Mμ MB Bmin' Mb_sc Me Mε Mc Mh' MWh Mprof MprofX ME Mχ1 Mχ2 MZu MZv MZu1 MZv1 MQB_arg MQB MNexp MlinV Msrc Min : ℝ}
    (hν12 : 1 / 2 ≤ ν) (hν1 : ν < 1) (hρ : 2 ≤ ρ) (hχ : IsPhysCutoff R χ)
    (hx : 0 ≤ x) (hxXM : x ≤ XM) (hXM0 : 0 < XM) (h1x_le : (1 + x) ^ 4 ≤ (1 + XM) ^ 4)
    (hlamt0 : 0 < (y.state t).lam ρ) (hlamt_hi : (y.state t).lam ρ ≤ lamMax) (hlamMax0 : 0 ≤ lamMax)
    (hMa0 : 0 ≤ Ma) (hMμ0 : 0 ≤ Mμ) (hMB0 : 0 ≤ MB) (hBmin'_pos : 0 < Bmin')
    (hMb_sc0 : 0 ≤ Mb_sc) (hMe0 : 0 ≤ Me) (hMε0 : 0 ≤ Mε) (hMc0 : 0 ≤ Mc)
    (hMh'0 : 0 ≤ Mh') (hMWh0 : 0 ≤ MWh) (hMprof0 : 0 ≤ Mprof) (hMprofX0 : 0 ≤ MprofX)
    (hME0 : 0 ≤ ME) (hMχ10 : 0 ≤ Mχ1) (hMχ20 : 0 ≤ Mχ2)
    (hMZu0 : 0 ≤ MZu) (hMZv0 : 0 ≤ MZv) (hMZu10 : 0 ≤ MZu1) (hMZv10 : 0 ≤ MZv1)
    (hMQB_arg0 : 0 ≤ MQB_arg) (hMNexp0 : 0 ≤ MNexp)
    (hMlinV0 : 0 ≤ MlinV) (hMsrc0 : 0 ≤ Msrc)
    (hMprofX_eq : MprofX = Mprof * (1 + XM) ^ 4 + 1)
    (hMQB_arg_eq : MQB_arg = MprofX + MWh + MZv)
    (hMQB_eq : MQB = MB * ((1 + MQB_arg / ((ρ : ℝ) * Bmin')) ^ ρ + 1) + MQB_arg)
    (hMNexp_eq : MNexp = 2 * ME * (MprofX + MZu) * (Real.exp (MZv + MQB) + 2 + MZv))
    (hMsrc_eq : Msrc = Mc * XM * (lamMax * Mχ1 * (MZu + MZv) + (MZu1 + MZv1)) + 4 * MNexp +
        Me * (2 * MprofX) + Mε * (MprofX + MWh) + Mμ * MZu +
        Mb_sc * Me * MprofX + Mb_sc * (2 * Mh' + Mε) * MprofX +
        2 * (lamMax ^ 2 * Mχ2 * (MZu + MZv) + 2 * lamMax * Mχ1 * (MZu1 + MZv1)) +
        2 * (Mc * MprofX + 2 * Mμ * Mb_sc * MprofX + Me * 2 * MprofX + Mε * (MprofX + MWh)))
    (hMin_eq : Min = (MZu + MZv + 2 * Mb_sc * MprofX) +
        (MlinV + Mb_sc * (4 * Ma * MprofX + 2 * Mμ * MprofX) + Mε * (MZu + MZv + 2 * Mb_sc * MprofX) + 2 * Msrc) + 1)
    (hh't : |derivWithin y.h (Icc s₀ S) t| ≤ Mh')
    (hbt : |(y.state t).b| ≤ Mb_sc)
    (hat : 0 < refA ν (y.β t) ∧ refA ν (y.β t) ≤ Ma)
    (hμt : 0 < refMu ν (y.β t) ∧ refMu ν (y.β t) ≤ Mμ)
    (hBt : Bmin' ≤ (y.state t).B ρ ∧ (y.state t).B ρ ≤ MB)
    (het : |(y.state t).speedE ν ρ| ≤ Me)
    (hεt : |(y.state t).eps ν ρ| ≤ Mε)
    (hct : |y.cVelOn ν (Icc s₀ S) t| ≤ Mc)
    (hWht : |(y.state t).Wh| ≤ MWh)
    (hEt : profEvalE ν (y.β t) x ≤ ME)
    (hprofX : |profF ν (y.β t) x| + |profW ν (y.β t) x| + |profF' ν (y.β t) x| + |profW' ν (y.β t) x| +
        |refFaU ν (y.β t) x| + |refFaV ν (y.β t) x| + |refSdotU ν (y.β t) x| + |refSdotV ν (y.β t) x| +
        |refFaDotU ν (y.β t) x| + |refFaDotV ν (y.β t) x| ≤ MprofX)
    (hFaU_le : |refFaU ν (y.β t) x| ≤ Mprof * (1 + x) ^ 4)
    (hFaV_le : |refFaV ν (y.β t) x| ≤ Mprof * (1 + x) ^ 4)
    (hFaDotU_le : |refFaDotU ν (y.β t) x| ≤ Mprof * (1 + x) ^ 4)
    (hFaDotV_le : |refFaDotV ν (y.β t) x| ≤ Mprof * (1 + x) ^ 4)
    (hFa_lin : linOpPtU ν (y.β t) (refFaU ν (y.β t)) (refFaV ν (y.β t)) x =
        2 * refA ν (y.β t) * refFaU ν (y.β t) x + 2 * refMu ν (y.β t) * refF0U ν (y.β t) x ∧
      linOpPtV ν (y.β t) (refFaU ν (y.β t)) (refFaV ν (y.β t)) x =
        2 * refA ν (y.β t) * refFaV ν (y.β t) x)
    (hZu_le : |(y.state t).rawZu ν ρ F x| ≤ MZu)
    (hZv_le : |(y.state t).rawZv ν ρ T x| ≤ MZv)
    (hdZu_le : |deriv ((y.state t).rawZu ν ρ F) x| ≤ MZu1)
    (hdZv_le : |deriv ((y.state t).rawZv ν ρ T) x| ≤ MZv1)
    (hdVu_le : |deriv ((y.state t).cutVu ν ρ χ F) x| ≤ lamMax * Mχ1 * MZu + MZu1)
    (hdVv_le : |deriv ((y.state t).cutVv ν ρ χ T) x| ≤ lamMax * Mχ1 * MZv + MZv1)
    (hχ1' : |deriv χ ((y.state t).lam ρ * x)| ≤ Mχ1)
    (hχ2' : |deriv (deriv χ) ((y.state t).lam ρ * x)| ≤ Mχ2)
    (hlin_split : linOpPtU ν (y.β t) ((y.state t).augUu ν ρ χ F) ((y.state t).augUv ν ρ χ T) x =
        linOpPtU ν (y.β t) ((y.state t).cutVu ν ρ χ F) ((y.state t).cutVv ν ρ χ T) x +
        (y.state t).b * linOpPtU ν (y.β t) (refFaU ν (y.β t)) (refFaV ν (y.β t)) x ∧
      linOpPtV ν (y.β t) ((y.state t).augUu ν ρ χ F) ((y.state t).augUv ν ρ χ T) x =
        linOpPtV ν (y.β t) ((y.state t).cutVu ν ρ χ F) ((y.state t).cutVv ν ρ χ T) x +
        (y.state t).b * linOpPtV ν (y.β t) (refFaU ν (y.β t)) (refFaV ν (y.β t)) x)
    (hlinV_bd : |linOpPtU ν (y.β t) ((y.state t).cutVu ν ρ χ F) ((y.state t).cutVv ν ρ χ T) x| +
        |linOpPtV ν (y.β t) ((y.state t).cutVu ν ρ χ F) ((y.state t).cutVv ν ρ χ T) x| ≤ MlinV) :
    let u : ℝ → ℝ → ℝ := fun τ' z => (y.state τ').augUu ν ρ χ F z
    let v : ℝ → ℝ → ℝ := fun τ' z => (y.state τ').augUv ν ρ χ T z
    let du : ℝ → ℝ → ℝ := fun τ' z =>
      linOpPtU ν (y.β τ') (u τ') (v τ') z + (y.state τ').eps ν ρ * u τ' z +
        y.sourceGU_u' ν ρ χ F T (Icc s₀ S) τ' z
    let dv : ℝ → ℝ → ℝ := fun τ' z =>
      linOpPtV ν (y.β τ') (u τ') (v τ') z + (y.state τ').eps ν ρ * v τ' z +
        y.sourceGU_v' ν ρ χ F T (Icc s₀ S) τ' z
    |u t x| + |v t x| + |du t x| + |dv t x| ≤ 2 * Min := by
  intro u v du dv
  have hν0 : 0 < ν := by linarith
  have hχ01 := hχ.2.2.1 ((y.state t).lam ρ * x)
  have hVu_le : |(y.state t).cutVu ν ρ χ F x| ≤ MZu := by
    unfold ChartState.cutVu; rw [abs_mul, abs_of_nonneg hχ01.1]
    exact (mul_le_mul hχ01.2 hZu_le (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
  have hVv_le : |(y.state t).cutVv ν ρ χ T x| ≤ MZv := by
    unfold ChartState.cutVv; rw [abs_mul, abs_of_nonneg hχ01.1]
    exact (mul_le_mul hχ01.2 hZv_le (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
  have hu_le : |u t x| ≤ MZu + Mb_sc * MprofX := by
    unfold u ChartState.augUu
    have hFa : |refFaU ν (y.β t) x| ≤ MprofX := by rw [hMprofX_eq]; linarith [hFaU_le, mul_le_mul_of_nonneg_left h1x_le hMprof0]
    calc |(y.state t).cutVu ν ρ χ F x + (y.state t).b * refFaU ν (y.β t) x|
        ≤ |(y.state t).cutVu ν ρ χ F x| + |(y.state t).b| * |refFaU ν (y.β t) x| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ MZu + Mb_sc * MprofX := add_le_add hVu_le (mul_le_mul hbt hFa (abs_nonneg _) (by positivity))
  have hv_le : |v t x| ≤ MZv + Mb_sc * MprofX := by
    unfold v ChartState.augUv
    have hFa : |refFaV ν (y.β t) x| ≤ MprofX := by rw [hMprofX_eq]; linarith [hFaV_le, mul_le_mul_of_nonneg_left h1x_le hMprof0]
    calc |(y.state t).cutVv ν ρ χ T x + (y.state t).b * refFaV ν (y.β t) x|
        ≤ |(y.state t).cutVv ν ρ χ T x| + |(y.state t).b| * |refFaV ν (y.β t) x| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ MZv + Mb_sc * MprofX := add_le_add hVv_le (mul_le_mul hbt hFa (abs_nonneg _) (by positivity))
  have hN_bd : |nonlinExpU ν ρ χ F T (y.state t) x| + |nonlinExpV ν ρ χ F T (y.state t) x| ≤ 3 * MNexp := by
    have hQB_le : |lawQB ρ ((y.state t).B ρ) ((y.state t).yh ν x + (y.state t).rawZv ν ρ T x)| ≤ MQB := by
      have hz : |(y.state t).yh ν x + (y.state t).rawZv ν ρ T x| ≤ MQB_arg := by
        rw [hMQB_arg_eq]; unfold ChartState.yh
        have hw : |profW ν (y.β t) x| ≤ MprofX := by
          linarith [abs_nonneg (profF ν (y.β t) x), abs_nonneg (profF' ν (y.β t) x),
            abs_nonneg (profW' ν (y.β t) x), abs_nonneg (refFaU ν (y.β t) x),
            abs_nonneg (refFaV ν (y.β t) x), abs_nonneg (refSdotU ν (y.β t) x),
            abs_nonneg (refSdotV ν (y.β t) x), abs_nonneg (refFaDotU ν (y.β t) x),
            abs_nonneg (refFaDotV ν (y.β t) x)]
        have t1 := abs_add_le (profW ν (y.β t) x - (y.state t).Wh) ((y.state t).rawZv ν ρ T x)
        have t2 := abs_sub (profW ν (y.β t) x) (y.state t).Wh
        change |profW ν (y.β t) x - (y.state t).Wh + (y.state t).rawZv ν ρ T x| ≤ _
        linarith
      rw [hMQB_eq]; unfold lawQB
      have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (by omega : 0 < ρ)
      have hBpos' : 0 < (y.state t).B ρ := lt_of_lt_of_le hBmin'_pos hBt.1
      have h1 : |1 + ((y.state t).yh ν x + (y.state t).rawZv ν ρ T x) / ((ρ : ℝ) * (y.state t).B ρ)| ≤
          1 + MQB_arg / ((ρ : ℝ) * Bmin') := by
        have hdiv : |((y.state t).yh ν x + (y.state t).rawZv ν ρ T x) / ((ρ : ℝ) * (y.state t).B ρ)| ≤
            MQB_arg / ((ρ : ℝ) * Bmin') := by
          rw [abs_div, abs_of_pos (mul_pos hρ0 hBpos')]
          exact div_le_div₀ (by positivity) hz (mul_pos hρ0 hBmin'_pos) (mul_le_mul_of_nonneg_left hBt.1 hρ0.le)
        calc |1 + ((y.state t).yh ν x + (y.state t).rawZv ν ρ T x) / ((ρ : ℝ) * (y.state t).B ρ)|
            ≤ |(1 : ℝ)| + |((y.state t).yh ν x + (y.state t).rawZv ν ρ T x) / ((ρ : ℝ) * (y.state t).B ρ)| :=
              abs_add_le _ _
          _ ≤ 1 + MQB_arg / ((ρ : ℝ) * Bmin') := by rw [abs_one]; linarith
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 ρ
      rw [← abs_pow] at h2
      have h3 : |(1 + ((y.state t).yh ν x + (y.state t).rawZv ν ρ T x) / ((ρ : ℝ) * (y.state t).B ρ)) ^ ρ - 1| ≤
          (1 + MQB_arg / ((ρ : ℝ) * Bmin')) ^ ρ + 1 := by
        have := abs_sub ((1 + ((y.state t).yh ν x + (y.state t).rawZv ν ρ T x) / ((ρ : ℝ) * (y.state t).B ρ)) ^ ρ) 1
        rw [abs_one] at this; linarith
      have h4 := abs_sub ((y.state t).B ρ * ((1 + ((y.state t).yh ν x + (y.state t).rawZv ν ρ T x) / ((ρ : ℝ) * (y.state t).B ρ)) ^ ρ - 1))
        ((y.state t).yh ν x + (y.state t).rawZv ν ρ T x)
      rw [abs_mul, abs_of_pos hBpos'] at h4
      have hmul := mul_le_mul hBt.2 h3 (abs_nonneg _) (by positivity)
      linarith
    have hNu : |nonlinExpU ν ρ χ F T (y.state t) x| ≤ MNexp := by
      rw [hMNexp_eq]; unfold nonlinExpU burnDensity
      have hE : √(profEvalE ν (y.β t) x) * √(profEvalE ν (y.β t) x) = profEvalE ν (y.β t) x :=
        Real.mul_self_sqrt (Real.exp_pos _).le
      have hE' : |-(√(profEvalE ν (y.β t) x) * (χ ((y.state t).lam ρ * x) * √(profEvalE ν (y.β t) x) *
          ((profF ν (y.β t) x + (y.state t).rawZu ν ρ F x) *
            Real.exp ((y.state t).rawZv ν ρ T x + lawQB ρ ((y.state t).B ρ) ((y.state t).yh ν x + (y.state t).rawZv ν ρ T x)) -
            profF ν (y.β t) x - (y.state t).rawZu ν ρ F x - profF ν (y.β t) x * (y.state t).rawZv ν ρ T x)))| =
          χ ((y.state t).lam ρ * x) * profEvalE ν (y.β t) x *
          |(profF ν (y.β t) x + (y.state t).rawZu ν ρ F x) *
            Real.exp ((y.state t).rawZv ν ρ T x + lawQB ρ ((y.state t).B ρ) ((y.state t).yh ν x + (y.state t).rawZv ν ρ T x)) -
            profF ν (y.β t) x - (y.state t).rawZu ν ρ F x - profF ν (y.β t) x * (y.state t).rawZv ν ρ T x| := by
        rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hχ01.1]
        linear_combination χ ((y.state t).lam ρ * x) *
          |(profF ν (y.β t) x + (y.state t).rawZu ν ρ F x) *
            Real.exp ((y.state t).rawZv ν ρ T x + lawQB ρ ((y.state t).B ρ) ((y.state t).yh ν x + (y.state t).rawZv ν ρ T x)) -
            profF ν (y.β t) x - (y.state t).rawZu ν ρ F x - profF ν (y.β t) x * (y.state t).rawZv ν ρ T x| * hE
      dsimp only
      have hβt : (y.state t).β = y.β t := rfl
      rw [hβt, hE']
      have hf : |profF ν (y.β t) x| ≤ MprofX := by
        linarith [abs_nonneg (profW ν (y.β t) x), abs_nonneg (profF' ν (y.β t) x),
          abs_nonneg (profW' ν (y.β t) x), abs_nonneg (refFaU ν (y.β t) x),
          abs_nonneg (refFaV ν (y.β t) x), abs_nonneg (refSdotU ν (y.β t) x),
          abs_nonneg (refSdotV ν (y.β t) x), abs_nonneg (refFaDotU ν (y.β t) x),
          abs_nonneg (refFaDotV ν (y.β t) x)]
      have hbr : |(profF ν (y.β t) x + (y.state t).rawZu ν ρ F x) *
          Real.exp ((y.state t).rawZv ν ρ T x + lawQB ρ ((y.state t).B ρ) ((y.state t).yh ν x + (y.state t).rawZv ν ρ T x)) -
          profF ν (y.β t) x - (y.state t).rawZu ν ρ F x - profF ν (y.β t) x * (y.state t).rawZv ν ρ T x| ≤
          (MprofX + MZu) * (Real.exp (MZv + MQB) + 2 + MZv) := by
        have hfu : |profF ν (y.β t) x + (y.state t).rawZu ν ρ F x| ≤ MprofX + MZu :=
          (abs_add_le _ _).trans (add_le_add hf hZu_le)
        have hexp : Real.exp ((y.state t).rawZv ν ρ T x + lawQB ρ ((y.state t).B ρ) ((y.state t).yh ν x + (y.state t).rawZv ν ρ T x)) ≤
            Real.exp (MZv + MQB) :=
          Real.exp_le_exp.mpr (by linarith [(abs_le.mp hZv_le).2, (abs_le.mp hQB_le).2])
        have h1 := abs_sub ((profF ν (y.β t) x + (y.state t).rawZu ν ρ F x) *
          Real.exp ((y.state t).rawZv ν ρ T x + lawQB ρ ((y.state t).B ρ) ((y.state t).yh ν x + (y.state t).rawZv ν ρ T x)) -
          (profF ν (y.β t) x + (y.state t).rawZu ν ρ F x)) (profF ν (y.β t) x * (y.state t).rawZv ν ρ T x)
        have h2 := abs_sub ((profF ν (y.β t) x + (y.state t).rawZu ν ρ F x) *
          Real.exp ((y.state t).rawZv ν ρ T x + lawQB ρ ((y.state t).B ρ) ((y.state t).yh ν x + (y.state t).rawZv ν ρ T x)))
          (profF ν (y.β t) x + (y.state t).rawZu ν ρ F x)
        rw [abs_mul, abs_of_pos (Real.exp_pos _)] at h2
        rw [abs_mul] at h1
        have hm1 := mul_le_mul hfu hexp (Real.exp_pos _).le (by positivity)
        have hm2 : |profF ν (y.β t) x| * |(y.state t).rawZv ν ρ T x| ≤ (MprofX + MZu) * MZv :=
          mul_le_mul (by linarith [show (0 : ℝ) ≤ MZu by positivity]) hZv_le (abs_nonneg _) (by positivity)
        have e : (profF ν (y.β t) x + (y.state t).rawZu ν ρ F x) *
            Real.exp ((y.state t).rawZv ν ρ T x + lawQB ρ ((y.state t).B ρ) ((y.state t).yh ν x + (y.state t).rawZv ν ρ T x)) -
            profF ν (y.β t) x - (y.state t).rawZu ν ρ F x - profF ν (y.β t) x * (y.state t).rawZv ν ρ T x =
            (profF ν (y.β t) x + (y.state t).rawZu ν ρ F x) *
            Real.exp ((y.state t).rawZv ν ρ T x + lawQB ρ ((y.state t).B ρ) ((y.state t).yh ν x + (y.state t).rawZv ν ρ T x)) -
            (profF ν (y.β t) x + (y.state t).rawZu ν ρ F x) - profF ν (y.β t) x * (y.state t).rawZv ν ρ T x := by ring
        have e2 : (MprofX + MZu) * (Real.exp (MZv + MQB) + 2 + MZv) =
            (MprofX + MZu) * Real.exp (MZv + MQB) + (MprofX + MZu) + (MprofX + MZu) + (MprofX + MZu) * MZv := by ring
        rw [e, e2]; linarith [show (0 : ℝ) ≤ MprofX + MZu by positivity]
      have hχE : χ ((y.state t).lam ρ * x) * profEvalE ν (y.β t) x ≤ 2 * ME := by
        have := mul_le_mul hχ01.2 hEt (Real.exp_pos _).le zero_le_one; linarith [show (0 : ℝ) ≤ ME by positivity]
      exact (mul_le_mul hχE hbr (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hNv : |nonlinExpV ν ρ χ F T (y.state t) x| ≤ 2 * MNexp := by
      have heq : nonlinExpV ν ρ χ F T (y.state t) x = -(ν⁻¹) * nonlinExpU ν ρ χ F T (y.state t) x := by
        unfold nonlinExpU nonlinExpV; ring
      rw [heq, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hν0)]
      have hνi : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith
      exact mul_le_mul hνi hNu (abs_nonneg _) (by norm_num)
    linarith
  -- Bound `sourceGU_u'` and `sourceGU_v'` via `sourceGU_u'_eq_nonlinExpU` / `sourceGU_v'_eq_nonlinExpV`
  have hsrc_bd : |y.sourceGU_u' ν ρ χ F T (Icc s₀ S) t x| + |y.sourceGU_v' ν ρ χ F T (Icc s₀ S) t x| ≤ 2 * Msrc := by
    rw [y.sourceGU_u'_eq_nonlinExpU ν ρ χ F T (Icc s₀ S) t x,
      y.sourceGU_v'_eq_nonlinExpV ν ρ χ F T (Icc s₀ S) t x]
    have h1χ : |1 - χ ((y.state t).lam ρ * x)| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
    have hdilU : |y.cVelOn ν (Icc s₀ S) t * dilOp ((y.state t).cutVu ν ρ χ F) x| ≤ Mc * XM * (lamMax * Mχ1 * MZu + MZu1) := by
      unfold dilOp; rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg hx]
      exact (mul_le_mul hct (mul_le_mul hxXM hdVu_le (abs_nonneg _) hXM0.le) (by positivity) (by positivity)).trans_eq (by ring)
    have hdilV : |y.cVelOn ν (Icc s₀ S) t * dilOp ((y.state t).cutVv ν ρ χ T) x| ≤ Mc * XM * (lamMax * Mχ1 * MZv + MZv1) := by
      unfold dilOp; rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg hx]
      exact (mul_le_mul hct (mul_le_mul hxXM hdVv_le (abs_nonneg _) hXM0.le) (by positivity) (by positivity)).trans_eq (by ring)
    have hcommU : |ν * ((y.state t).lam ρ ^ 2 * deriv (deriv χ) ((y.state t).lam ρ * x) * (y.state t).rawZu ν ρ F x +
        2 * (y.state t).lam ρ * deriv χ ((y.state t).lam ρ * x) * deriv ((y.state t).rawZu ν ρ F) x)| ≤
        lamMax ^ 2 * Mχ2 * MZu + 2 * lamMax * Mχ1 * MZu1 := by
      rw [abs_mul, abs_of_pos hν0]
      have h1 := abs_add_le ((y.state t).lam ρ ^ 2 * deriv (deriv χ) ((y.state t).lam ρ * x) * (y.state t).rawZu ν ρ F x)
        (2 * (y.state t).lam ρ * deriv χ ((y.state t).lam ρ * x) * deriv ((y.state t).rawZu ν ρ F) x)
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos hlamt0),
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hlamt0] at h1
      have hm1 := mul_le_mul (mul_le_mul (pow_le_pow_left₀ hlamt0.le hlamt_hi 2) hχ2' (abs_nonneg _) (by positivity)) hZu_le (abs_nonneg _) (by positivity)
      have hm2 := mul_le_mul (mul_le_mul (by linarith : 2 * (y.state t).lam ρ ≤ 2 * lamMax) hχ1' (abs_nonneg _) (by positivity)) hdZu_le (abs_nonneg _) (by positivity)
      have hsum : |(y.state t).lam ρ ^ 2 * deriv (deriv χ) ((y.state t).lam ρ * x) * (y.state t).rawZu ν ρ F x +
          2 * (y.state t).lam ρ * deriv χ ((y.state t).lam ρ * x) * deriv ((y.state t).rawZu ν ρ F) x| ≤
          lamMax ^ 2 * Mχ2 * MZu + 2 * lamMax * Mχ1 * MZu1 := by linarith
      have hmul := mul_le_mul hν1.le hsum (abs_nonneg _) zero_le_one
      rw [one_mul] at hmul; exact hmul
    have hcommV : |(y.state t).lam ρ ^ 2 * deriv (deriv χ) ((y.state t).lam ρ * x) * (y.state t).rawZv ν ρ T x +
        2 * (y.state t).lam ρ * deriv χ ((y.state t).lam ρ * x) * deriv ((y.state t).rawZv ν ρ T) x| ≤
        lamMax ^ 2 * Mχ2 * MZv + 2 * lamMax * Mχ1 * MZv1 := by
      have h1 := abs_add_le ((y.state t).lam ρ ^ 2 * deriv (deriv χ) ((y.state t).lam ρ * x) * (y.state t).rawZv ν ρ T x)
        (2 * (y.state t).lam ρ * deriv χ ((y.state t).lam ρ * x) * deriv ((y.state t).rawZv ν ρ T) x)
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos hlamt0),
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hlamt0] at h1
      have hm1 := mul_le_mul (mul_le_mul (pow_le_pow_left₀ hlamt0.le hlamt_hi 2) hχ2' (abs_nonneg _) (by positivity)) hZv_le (abs_nonneg _) (by positivity)
      have hm2 := mul_le_mul (mul_le_mul (by linarith : 2 * (y.state t).lam ρ ≤ 2 * lamMax) hχ1' (abs_nonneg _) (by positivity)) hdZv_le (abs_nonneg _) (by positivity)
      linarith
    have hf0 : |refF0U ν (y.β t) x| ≤ MprofX := by
      unfold refF0U; linarith [abs_nonneg (profW ν (y.β t) x), abs_nonneg (profF' ν (y.β t) x),
        abs_nonneg (profW' ν (y.β t) x), abs_nonneg (refFaU ν (y.β t) x), abs_nonneg (refFaV ν (y.β t) x),
        abs_nonneg (refSdotU ν (y.β t) x), abs_nonneg (refSdotV ν (y.β t) x),
        abs_nonneg (refFaDotU ν (y.β t) x), abs_nonneg (refFaDotV ν (y.β t) x)]
    have hsdu : |refSdotU ν (y.β t) x| ≤ MprofX := by
      linarith [abs_nonneg (profF ν (y.β t) x), abs_nonneg (profW ν (y.β t) x), abs_nonneg (profF' ν (y.β t) x),
        abs_nonneg (profW' ν (y.β t) x), abs_nonneg (refFaU ν (y.β t) x), abs_nonneg (refFaV ν (y.β t) x),
        abs_nonneg (refSdotV ν (y.β t) x), abs_nonneg (refFaDotU ν (y.β t) x), abs_nonneg (refFaDotV ν (y.β t) x)]
    have hsdv : |refSdotV ν (y.β t) x| ≤ MprofX := by
      linarith [abs_nonneg (profF ν (y.β t) x), abs_nonneg (profW ν (y.β t) x), abs_nonneg (profF' ν (y.β t) x),
        abs_nonneg (profW' ν (y.β t) x), abs_nonneg (refFaU ν (y.β t) x), abs_nonneg (refFaV ν (y.β t) x),
        abs_nonneg (refSdotU ν (y.β t) x), abs_nonneg (refFaDotU ν (y.β t) x), abs_nonneg (refFaDotV ν (y.β t) x)]
    have hFaU' : |refFaU ν (y.β t) x| ≤ MprofX := by rw [hMprofX_eq]; linarith [hFaU_le, mul_le_mul_of_nonneg_left h1x_le hMprof0]
    have hFaV' : |refFaV ν (y.β t) x| ≤ MprofX := by rw [hMprofX_eq]; linarith [hFaV_le, mul_le_mul_of_nonneg_left h1x_le hMprof0]
    have hFaDU' : |refFaDotU ν (y.β t) x| ≤ MprofX := by rw [hMprofX_eq]; linarith [hFaDotU_le, mul_le_mul_of_nonneg_left h1x_le hMprof0]
    have hFaDV' : |refFaDotV ν (y.β t) x| ≤ MprofX := by rw [hMprofX_eq]; linarith [hFaDotV_le, mul_le_mul_of_nonneg_left h1x_le hMprof0]
    have hyh_le : |(y.state t).yh ν x| ≤ MprofX + MWh := by
      unfold ChartState.yh
      have hw : |profW ν (y.β t) x| ≤ MprofX := by
        linarith [abs_nonneg (profF ν (y.β t) x), abs_nonneg (profF' ν (y.β t) x), abs_nonneg (profW' ν (y.β t) x),
          abs_nonneg (refFaU ν (y.β t) x), abs_nonneg (refFaV ν (y.β t) x), abs_nonneg (refSdotU ν (y.β t) x),
          abs_nonneg (refSdotV ν (y.β t) x), abs_nonneg (refFaDotU ν (y.β t) x), abs_nonneg (refFaDotV ν (y.β t) x)]
      exact (abs_sub _ _).trans (add_le_add hw hWht)
    -- Triangle inequality on both `sourceGU_u'` and `sourceGU_v'`
    have hSu : |y.cVelOn ν (Icc s₀ S) t * dilOp ((y.state t).cutVu ν ρ χ F) x +
        nonlinExpU ν ρ χ F T (y.state t) x +
        (y.state t).speedE ν ρ * (refF0U ν (y.β t) x - refSdotU ν (y.β t) x) -
        (y.state t).mu ν * (y.state t).cutVu ν ρ χ F x +
        (y.state t).b * (y.state t).speedE ν ρ * refFaDotU ν (y.β t) x +
        (y.state t).b * (2 * derivWithin y.h (Icc s₀ S) t - (y.state t).eps ν ρ) * refFaU ν (y.β t) x -
        ν * ((y.state t).lam ρ ^ 2 * deriv (deriv χ) ((y.state t).lam ρ * x) * (y.state t).rawZu ν ρ F x +
          2 * (y.state t).lam ρ * deriv χ ((y.state t).lam ρ * x) * deriv ((y.state t).rawZu ν ρ F) x) -
        (1 - χ ((y.state t).lam ρ * x)) * (y.cVelOn ν (Icc s₀ S) t * refFaU ν (y.β t) x +
          2 * (y.state t).mu ν * (y.state t).b * refF0U ν (y.β t) x +
          (y.state t).speedE ν ρ * (refF0U ν (y.β t) x - refSdotU ν (y.β t) x))| ≤ Msrc := by
      have hb1 : |(y.state t).speedE ν ρ * (refF0U ν (y.β t) x - refSdotU ν (y.β t) x)| ≤ Me * (2 * MprofX) := by
        rw [abs_mul]; exact mul_le_mul het ((abs_sub _ _).trans (by linarith)) (abs_nonneg _) (by positivity)
      have hb2 : |(y.state t).mu ν * (y.state t).cutVu ν ρ χ F x| ≤ Mμ * MZu := by
        have hμ_eq : (y.state t).mu ν = refMu ν (y.β t) := rfl
        rw [hμ_eq, abs_mul, abs_of_pos hμt.1]; exact mul_le_mul hμt.2 hVu_le (abs_nonneg _) (by positivity)
      have hb3 : |(y.state t).b * (y.state t).speedE ν ρ * refFaDotU ν (y.β t) x| ≤ Mb_sc * Me * MprofX := by
        rw [abs_mul, abs_mul]; exact mul_le_mul (mul_le_mul hbt het (abs_nonneg _) (by positivity)) hFaDU' (abs_nonneg _) (by positivity)
      have hb4 : |(y.state t).b * (2 * derivWithin y.h (Icc s₀ S) t - (y.state t).eps ν ρ) * refFaU ν (y.β t) x| ≤
          Mb_sc * (2 * Mh' + Mε) * MprofX := by
        rw [abs_mul, abs_mul]
        have h2h : |2 * derivWithin y.h (Icc s₀ S) t - (y.state t).eps ν ρ| ≤ 2 * Mh' + Mε := by
          have := abs_sub (2 * derivWithin y.h (Icc s₀ S) t) ((y.state t).eps ν ρ)
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this; linarith
        exact mul_le_mul (mul_le_mul hbt h2h (abs_nonneg _) (by positivity)) hFaU' (abs_nonneg _) (by positivity)
      have hb5 : |(1 - χ ((y.state t).lam ρ * x)) * (y.cVelOn ν (Icc s₀ S) t * refFaU ν (y.β t) x +
          2 * (y.state t).mu ν * (y.state t).b * refF0U ν (y.β t) x +
          (y.state t).speedE ν ρ * (refF0U ν (y.β t) x - refSdotU ν (y.β t) x))| ≤
          Mc * MprofX + 2 * Mμ * Mb_sc * MprofX + Me * (2 * MprofX) := by
        rw [abs_mul]
        have hcF : |y.cVelOn ν (Icc s₀ S) t * refFaU ν (y.β t) x| ≤ Mc * MprofX := by
          rw [abs_mul]; exact mul_le_mul hct hFaU' (abs_nonneg _) (by positivity)
        have hmbF : |2 * (y.state t).mu ν * (y.state t).b * refF0U ν (y.β t) x| ≤ 2 * Mμ * Mb_sc * MprofX := by
          have hμ_eq : (y.state t).mu ν = refMu ν (y.β t) := rfl
          rw [hμ_eq, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hμt.1]
          exact mul_le_mul (mul_le_mul (by linarith) hbt (abs_nonneg _) (by positivity)) hf0 (abs_nonneg _) (by positivity)
        have hin : |y.cVelOn ν (Icc s₀ S) t * refFaU ν (y.β t) x +
            2 * (y.state t).mu ν * (y.state t).b * refF0U ν (y.β t) x +
            (y.state t).speedE ν ρ * (refF0U ν (y.β t) x - refSdotU ν (y.β t) x)| ≤
            Mc * MprofX + 2 * Mμ * Mb_sc * MprofX + Me * (2 * MprofX) := by
          have t1 := abs_add_le (y.cVelOn ν (Icc s₀ S) t * refFaU ν (y.β t) x +
            2 * (y.state t).mu ν * (y.state t).b * refF0U ν (y.β t) x)
            ((y.state t).speedE ν ρ * (refF0U ν (y.β t) x - refSdotU ν (y.β t) x))
          have t2 := abs_add_le (y.cVelOn ν (Icc s₀ S) t * refFaU ν (y.β t) x)
            (2 * (y.state t).mu ν * (y.state t).b * refF0U ν (y.β t) x)
          linarith
        exact (mul_le_mul h1χ hin (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
      have htri := abs_sub (y.cVelOn ν (Icc s₀ S) t * dilOp ((y.state t).cutVu ν ρ χ F) x +
        nonlinExpU ν ρ χ F T (y.state t) x +
        (y.state t).speedE ν ρ * (refF0U ν (y.β t) x - refSdotU ν (y.β t) x) -
        (y.state t).mu ν * (y.state t).cutVu ν ρ χ F x +
        (y.state t).b * (y.state t).speedE ν ρ * refFaDotU ν (y.β t) x +
        (y.state t).b * (2 * derivWithin y.h (Icc s₀ S) t - (y.state t).eps ν ρ) * refFaU ν (y.β t) x -
        ν * ((y.state t).lam ρ ^ 2 * deriv (deriv χ) ((y.state t).lam ρ * x) * (y.state t).rawZu ν ρ F x +
          2 * (y.state t).lam ρ * deriv χ ((y.state t).lam ρ * x) * deriv ((y.state t).rawZu ν ρ F) x))
        ((1 - χ ((y.state t).lam ρ * x)) * (y.cVelOn ν (Icc s₀ S) t * refFaU ν (y.β t) x +
          2 * (y.state t).mu ν * (y.state t).b * refF0U ν (y.β t) x +
          (y.state t).speedE ν ρ * (refF0U ν (y.β t) x - refSdotU ν (y.β t) x)))
      have htri2 := abs_sub (y.cVelOn ν (Icc s₀ S) t * dilOp ((y.state t).cutVu ν ρ χ F) x +
        nonlinExpU ν ρ χ F T (y.state t) x +
        (y.state t).speedE ν ρ * (refF0U ν (y.β t) x - refSdotU ν (y.β t) x) -
        (y.state t).mu ν * (y.state t).cutVu ν ρ χ F x +
        (y.state t).b * (y.state t).speedE ν ρ * refFaDotU ν (y.β t) x +
        (y.state t).b * (2 * derivWithin y.h (Icc s₀ S) t - (y.state t).eps ν ρ) * refFaU ν (y.β t) x)
        (ν * ((y.state t).lam ρ ^ 2 * deriv (deriv χ) ((y.state t).lam ρ * x) * (y.state t).rawZu ν ρ F x +
          2 * (y.state t).lam ρ * deriv χ ((y.state t).lam ρ * x) * deriv ((y.state t).rawZu ν ρ F) x))
      have htri3 := abs_add_le (y.cVelOn ν (Icc s₀ S) t * dilOp ((y.state t).cutVu ν ρ χ F) x +
        nonlinExpU ν ρ χ F T (y.state t) x +
        (y.state t).speedE ν ρ * (refF0U ν (y.β t) x - refSdotU ν (y.β t) x) -
        (y.state t).mu ν * (y.state t).cutVu ν ρ χ F x +
        (y.state t).b * (y.state t).speedE ν ρ * refFaDotU ν (y.β t) x)
        ((y.state t).b * (2 * derivWithin y.h (Icc s₀ S) t - (y.state t).eps ν ρ) * refFaU ν (y.β t) x)
      have htri4 := abs_add_le (y.cVelOn ν (Icc s₀ S) t * dilOp ((y.state t).cutVu ν ρ χ F) x +
        nonlinExpU ν ρ χ F T (y.state t) x +
        (y.state t).speedE ν ρ * (refF0U ν (y.β t) x - refSdotU ν (y.β t) x) -
        (y.state t).mu ν * (y.state t).cutVu ν ρ χ F x)
        ((y.state t).b * (y.state t).speedE ν ρ * refFaDotU ν (y.β t) x)
      have htri5 := abs_sub (y.cVelOn ν (Icc s₀ S) t * dilOp ((y.state t).cutVu ν ρ χ F) x +
        nonlinExpU ν ρ χ F T (y.state t) x +
        (y.state t).speedE ν ρ * (refF0U ν (y.β t) x - refSdotU ν (y.β t) x))
        ((y.state t).mu ν * (y.state t).cutVu ν ρ χ F x)
      have htri6 := abs_add_le (y.cVelOn ν (Icc s₀ S) t * dilOp ((y.state t).cutVu ν ρ χ F) x +
        nonlinExpU ν ρ χ F T (y.state t) x)
        ((y.state t).speedE ν ρ * (refF0U ν (y.β t) x - refSdotU ν (y.β t) x))
      have htri7 := abs_add_le (y.cVelOn ν (Icc s₀ S) t * dilOp ((y.state t).cutVu ν ρ χ F) x)
        (nonlinExpU ν ρ χ F T (y.state t) x)
      rw [hMsrc_eq]
      have hMe2 : Me * (2 * MprofX) = Me * 2 * MprofX := by ring
      have hnn_d : 0 ≤ Mc * XM * (lamMax * Mχ1 * MZv + MZv1) := by positivity
      have hnn_cu : 0 ≤ lamMax ^ 2 * Mχ2 * MZu + 2 * lamMax * Mχ1 * MZu1 := by positivity
      have hnn_c : 0 ≤ lamMax ^ 2 * Mχ2 * MZv + 2 * lamMax * Mχ1 * MZv1 := by positivity
      have hnn_e : 0 ≤ Mε * (MprofX + MWh) := by positivity
      have hnn_n : 0 ≤ MNexp := by positivity
      have hnn_f : 0 ≤ Mc * MprofX + 2 * Mμ * Mb_sc * MprofX + Me * 2 * MprofX + Mε * (MprofX + MWh) := by positivity
      linarith [hN_bd, abs_nonneg (nonlinExpV ν ρ χ F T (y.state t) x)]
    have hSv : |y.cVelOn ν (Icc s₀ S) t * dilOp ((y.state t).cutVv ν ρ χ T) x +
        nonlinExpV ν ρ χ F T (y.state t) x +
        (y.state t).eps ν ρ * (y.state t).yh ν x - (y.state t).speedE ν ρ * refSdotV ν (y.β t) x +
        (y.state t).b * (y.state t).speedE ν ρ * refFaDotV ν (y.β t) x +
        (y.state t).b * (2 * derivWithin y.h (Icc s₀ S) t - (y.state t).eps ν ρ) * refFaV ν (y.β t) x -
        ((y.state t).lam ρ ^ 2 * deriv (deriv χ) ((y.state t).lam ρ * x) * (y.state t).rawZv ν ρ T x +
          2 * (y.state t).lam ρ * deriv χ ((y.state t).lam ρ * x) * deriv ((y.state t).rawZv ν ρ T) x) -
        (1 - χ ((y.state t).lam ρ * x)) * (y.cVelOn ν (Icc s₀ S) t * refFaV ν (y.β t) x +
          (y.state t).eps ν ρ * (y.state t).yh ν x - (y.state t).speedE ν ρ * refSdotV ν (y.β t) x)| ≤ Msrc := by
      have hb1 : |(y.state t).eps ν ρ * (y.state t).yh ν x| ≤ Mε * (MprofX + MWh) := by
        rw [abs_mul]; exact mul_le_mul hεt hyh_le (abs_nonneg _) (by positivity)
      have hb2 : |(y.state t).speedE ν ρ * refSdotV ν (y.β t) x| ≤ Me * MprofX := by
        rw [abs_mul]; exact mul_le_mul het hsdv (abs_nonneg _) (by positivity)
      have hb3 : |(y.state t).b * (y.state t).speedE ν ρ * refFaDotV ν (y.β t) x| ≤ Mb_sc * Me * MprofX := by
        rw [abs_mul, abs_mul]; exact mul_le_mul (mul_le_mul hbt het (abs_nonneg _) (by positivity)) hFaDV' (abs_nonneg _) (by positivity)
      have hb4 : |(y.state t).b * (2 * derivWithin y.h (Icc s₀ S) t - (y.state t).eps ν ρ) * refFaV ν (y.β t) x| ≤
          Mb_sc * (2 * Mh' + Mε) * MprofX := by
        rw [abs_mul, abs_mul]
        have h2h : |2 * derivWithin y.h (Icc s₀ S) t - (y.state t).eps ν ρ| ≤ 2 * Mh' + Mε := by
          have := abs_sub (2 * derivWithin y.h (Icc s₀ S) t) ((y.state t).eps ν ρ)
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this; linarith
        exact mul_le_mul (mul_le_mul hbt h2h (abs_nonneg _) (by positivity)) hFaV' (abs_nonneg _) (by positivity)
      have hb5 : |(1 - χ ((y.state t).lam ρ * x)) * (y.cVelOn ν (Icc s₀ S) t * refFaV ν (y.β t) x +
          (y.state t).eps ν ρ * (y.state t).yh ν x - (y.state t).speedE ν ρ * refSdotV ν (y.β t) x)| ≤
          Mc * MprofX + Mε * (MprofX + MWh) + Me * MprofX := by
        rw [abs_mul]
        have hcF : |y.cVelOn ν (Icc s₀ S) t * refFaV ν (y.β t) x| ≤ Mc * MprofX := by
          rw [abs_mul]; exact mul_le_mul hct hFaV' (abs_nonneg _) (by positivity)
        have hin : |y.cVelOn ν (Icc s₀ S) t * refFaV ν (y.β t) x +
            (y.state t).eps ν ρ * (y.state t).yh ν x - (y.state t).speedE ν ρ * refSdotV ν (y.β t) x| ≤
            Mc * MprofX + Mε * (MprofX + MWh) + Me * MprofX := by
          have t1 := abs_sub (y.cVelOn ν (Icc s₀ S) t * refFaV ν (y.β t) x +
            (y.state t).eps ν ρ * (y.state t).yh ν x) ((y.state t).speedE ν ρ * refSdotV ν (y.β t) x)
          have t2 := abs_add_le (y.cVelOn ν (Icc s₀ S) t * refFaV ν (y.β t) x)
            ((y.state t).eps ν ρ * (y.state t).yh ν x)
          linarith
        exact (mul_le_mul h1χ hin (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
      have htri := abs_sub (y.cVelOn ν (Icc s₀ S) t * dilOp ((y.state t).cutVv ν ρ χ T) x +
        nonlinExpV ν ρ χ F T (y.state t) x +
        (y.state t).eps ν ρ * (y.state t).yh ν x - (y.state t).speedE ν ρ * refSdotV ν (y.β t) x +
        (y.state t).b * (y.state t).speedE ν ρ * refFaDotV ν (y.β t) x +
        (y.state t).b * (2 * derivWithin y.h (Icc s₀ S) t - (y.state t).eps ν ρ) * refFaV ν (y.β t) x -
        ((y.state t).lam ρ ^ 2 * deriv (deriv χ) ((y.state t).lam ρ * x) * (y.state t).rawZv ν ρ T x +
          2 * (y.state t).lam ρ * deriv χ ((y.state t).lam ρ * x) * deriv ((y.state t).rawZv ν ρ T) x))
        ((1 - χ ((y.state t).lam ρ * x)) * (y.cVelOn ν (Icc s₀ S) t * refFaV ν (y.β t) x +
          (y.state t).eps ν ρ * (y.state t).yh ν x - (y.state t).speedE ν ρ * refSdotV ν (y.β t) x))
      have htri2 := abs_sub (y.cVelOn ν (Icc s₀ S) t * dilOp ((y.state t).cutVv ν ρ χ T) x +
        nonlinExpV ν ρ χ F T (y.state t) x +
        (y.state t).eps ν ρ * (y.state t).yh ν x - (y.state t).speedE ν ρ * refSdotV ν (y.β t) x +
        (y.state t).b * (y.state t).speedE ν ρ * refFaDotV ν (y.β t) x +
        (y.state t).b * (2 * derivWithin y.h (Icc s₀ S) t - (y.state t).eps ν ρ) * refFaV ν (y.β t) x)
        ((y.state t).lam ρ ^ 2 * deriv (deriv χ) ((y.state t).lam ρ * x) * (y.state t).rawZv ν ρ T x +
          2 * (y.state t).lam ρ * deriv χ ((y.state t).lam ρ * x) * deriv ((y.state t).rawZv ν ρ T) x)
      have htri3 := abs_add_le (y.cVelOn ν (Icc s₀ S) t * dilOp ((y.state t).cutVv ν ρ χ T) x +
        nonlinExpV ν ρ χ F T (y.state t) x +
        (y.state t).eps ν ρ * (y.state t).yh ν x - (y.state t).speedE ν ρ * refSdotV ν (y.β t) x +
        (y.state t).b * (y.state t).speedE ν ρ * refFaDotV ν (y.β t) x)
        ((y.state t).b * (2 * derivWithin y.h (Icc s₀ S) t - (y.state t).eps ν ρ) * refFaV ν (y.β t) x)
      have htri4 := abs_add_le (y.cVelOn ν (Icc s₀ S) t * dilOp ((y.state t).cutVv ν ρ χ T) x +
        nonlinExpV ν ρ χ F T (y.state t) x +
        (y.state t).eps ν ρ * (y.state t).yh ν x - (y.state t).speedE ν ρ * refSdotV ν (y.β t) x)
        ((y.state t).b * (y.state t).speedE ν ρ * refFaDotV ν (y.β t) x)
      have htri5 := abs_sub (y.cVelOn ν (Icc s₀ S) t * dilOp ((y.state t).cutVv ν ρ χ T) x +
        nonlinExpV ν ρ χ F T (y.state t) x +
        (y.state t).eps ν ρ * (y.state t).yh ν x)
        ((y.state t).speedE ν ρ * refSdotV ν (y.β t) x)
      have htri6 := abs_add_le (y.cVelOn ν (Icc s₀ S) t * dilOp ((y.state t).cutVv ν ρ χ T) x +
        nonlinExpV ν ρ χ F T (y.state t) x)
        ((y.state t).eps ν ρ * (y.state t).yh ν x)
      have htri7 := abs_add_le (y.cVelOn ν (Icc s₀ S) t * dilOp ((y.state t).cutVv ν ρ χ T) x)
        (nonlinExpV ν ρ χ F T (y.state t) x)
      rw [hMsrc_eq]
      have hMe2 : Me * (2 * MprofX) = Me * 2 * MprofX := by ring
      have hnn_d : 0 ≤ Mc * XM * (lamMax * Mχ1 * MZu + MZu1) := by positivity
      have hnn_c : 0 ≤ lamMax ^ 2 * Mχ2 * MZu + 2 * lamMax * Mχ1 * MZu1 := by positivity
      have hnn_cv : 0 ≤ lamMax ^ 2 * Mχ2 * MZv + 2 * lamMax * Mχ1 * MZv1 := by positivity
      have hnn_m : 0 ≤ Mμ * MZu := by positivity
      have hnn_me : 0 ≤ Me * MprofX := by positivity
      have hnn_n : 0 ≤ MNexp := by positivity
      have hnn_mb : 0 ≤ 2 * Mμ * Mb_sc * MprofX := by positivity
      have hnn_f : 0 ≤ Mc * MprofX + 2 * Mμ * Mb_sc * MprofX + Me * 2 * MprofX + Mε * (MprofX + MWh) := by positivity
      linarith [hN_bd, abs_nonneg (nonlinExpU ν ρ χ F T (y.state t) x)]
    linarith
  -- Combine for `|u| + |v| + |du| + |dv|` on `[0, XM]`
  have hduv_le : |du t x| + |dv t x| ≤
      2 * MlinV + Mb_sc * (4 * Ma * MprofX + 2 * Mμ * MprofX) +
        Mε * (MZu + MZv + 2 * Mb_sc * MprofX) + 2 * Msrc := by
    have hFa_bd : |(y.state t).b * linOpPtU ν (y.β t) (refFaU ν (y.β t)) (refFaV ν (y.β t)) x| +
        |(y.state t).b * linOpPtV ν (y.β t) (refFaU ν (y.β t)) (refFaV ν (y.β t)) x| ≤
        Mb_sc * (4 * Ma * MprofX + 2 * Mμ * MprofX) := by
      rw [hFa_lin.1, hFa_lin.2, abs_mul, abs_mul]
      have h1 : |2 * refA ν (y.β t) * refFaU ν (y.β t) x + 2 * refMu ν (y.β t) * refF0U ν (y.β t) x| ≤
          2 * Ma * MprofX + 2 * Mμ * MprofX := by
        have hf0 : |refF0U ν (y.β t) x| ≤ MprofX := by
          unfold refF0U; linarith [abs_nonneg (profW ν (y.β t) x), abs_nonneg (profF' ν (y.β t) x),
            abs_nonneg (profW' ν (y.β t) x), abs_nonneg (refFaU ν (y.β t) x), abs_nonneg (refFaV ν (y.β t) x),
            abs_nonneg (refSdotU ν (y.β t) x), abs_nonneg (refSdotV ν (y.β t) x),
            abs_nonneg (refFaDotU ν (y.β t) x), abs_nonneg (refFaDotV ν (y.β t) x)]
        have hFaU' : |refFaU ν (y.β t) x| ≤ MprofX := by rw [hMprofX_eq]; linarith [hFaU_le, mul_le_mul_of_nonneg_left h1x_le hMprof0]
        have t1 := abs_add_le (2 * refA ν (y.β t) * refFaU ν (y.β t) x) (2 * refMu ν (y.β t) * refF0U ν (y.β t) x)
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hat.1, abs_of_pos hμt.1] at t1
        have hma := mul_le_mul (show 2 * refA ν (y.β t) ≤ 2 * Ma by linarith) hFaU' (abs_nonneg _) (by positivity)
        have hmm := mul_le_mul (show 2 * refMu ν (y.β t) ≤ 2 * Mμ by linarith) hf0 (abs_nonneg _) (by positivity)
        linarith
      have h2 : |2 * refA ν (y.β t) * refFaV ν (y.β t) x| ≤ 2 * Ma * MprofX := by
        have hFaV' : |refFaV ν (y.β t) x| ≤ MprofX := by rw [hMprofX_eq]; linarith [hFaV_le, mul_le_mul_of_nonneg_left h1x_le hMprof0]
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hat.1]
        exact mul_le_mul (show 2 * refA ν (y.β t) ≤ 2 * Ma by linarith) hFaV' (abs_nonneg _) (by positivity)
      have hm1 := mul_le_mul hbt h1 (abs_nonneg _) (by positivity)
      have hm2 := mul_le_mul hbt h2 (abs_nonneg _) (by positivity)
      linarith
    have hdu_t : |du t x| ≤ |linOpPtU ν (y.β t) ((y.state t).cutVu ν ρ χ F) ((y.state t).cutVv ν ρ χ T) x| +
        |(y.state t).b * linOpPtU ν (y.β t) (refFaU ν (y.β t)) (refFaV ν (y.β t)) x| +
        Mε * (MZu + Mb_sc * MprofX) + |y.sourceGU_u' ν ρ χ F T (Icc s₀ S) t x| := by
      show |linOpPtU ν (y.β t) (u t) (v t) x + (y.state t).eps ν ρ * u t x + y.sourceGU_u' ν ρ χ F T (Icc s₀ S) t x| ≤ _
      rw [hlin_split.1]
      have t1 := abs_add_le (linOpPtU ν (y.β t) ((y.state t).cutVu ν ρ χ F) ((y.state t).cutVv ν ρ χ T) x +
        (y.state t).b * linOpPtU ν (y.β t) (refFaU ν (y.β t)) (refFaV ν (y.β t)) x +
        (y.state t).eps ν ρ * u t x) (y.sourceGU_u' ν ρ χ F T (Icc s₀ S) t x)
      have t2 := abs_add_le (linOpPtU ν (y.β t) ((y.state t).cutVu ν ρ χ F) ((y.state t).cutVv ν ρ χ T) x +
        (y.state t).b * linOpPtU ν (y.β t) (refFaU ν (y.β t)) (refFaV ν (y.β t)) x) ((y.state t).eps ν ρ * u t x)
      have t3 := abs_add_le (linOpPtU ν (y.β t) ((y.state t).cutVu ν ρ χ F) ((y.state t).cutVv ν ρ χ T) x)
        ((y.state t).b * linOpPtU ν (y.β t) (refFaU ν (y.β t)) (refFaV ν (y.β t)) x)
      rw [abs_mul] at t2
      have hm := mul_le_mul hεt hu_le (abs_nonneg _) (by positivity)
      linarith
    have hdv_t : |dv t x| ≤ |linOpPtV ν (y.β t) ((y.state t).cutVu ν ρ χ F) ((y.state t).cutVv ν ρ χ T) x| +
        |(y.state t).b * linOpPtV ν (y.β t) (refFaU ν (y.β t)) (refFaV ν (y.β t)) x| +
        Mε * (MZv + Mb_sc * MprofX) + |y.sourceGU_v' ν ρ χ F T (Icc s₀ S) t x| := by
      show |linOpPtV ν (y.β t) (u t) (v t) x + (y.state t).eps ν ρ * v t x + y.sourceGU_v' ν ρ χ F T (Icc s₀ S) t x| ≤ _
      rw [hlin_split.2]
      have t1 := abs_add_le (linOpPtV ν (y.β t) ((y.state t).cutVu ν ρ χ F) ((y.state t).cutVv ν ρ χ T) x +
        (y.state t).b * linOpPtV ν (y.β t) (refFaU ν (y.β t)) (refFaV ν (y.β t)) x +
        (y.state t).eps ν ρ * v t x) (y.sourceGU_v' ν ρ χ F T (Icc s₀ S) t x)
      have t2 := abs_add_le (linOpPtV ν (y.β t) ((y.state t).cutVu ν ρ χ F) ((y.state t).cutVv ν ρ χ T) x +
        (y.state t).b * linOpPtV ν (y.β t) (refFaU ν (y.β t)) (refFaV ν (y.β t)) x) ((y.state t).eps ν ρ * v t x)
      have t3 := abs_add_le (linOpPtV ν (y.β t) ((y.state t).cutVu ν ρ χ F) ((y.state t).cutVv ν ρ χ T) x)
        ((y.state t).b * linOpPtV ν (y.β t) (refFaU ν (y.β t)) (refFaV ν (y.β t)) x)
      rw [abs_mul] at t2
      have hm := mul_le_mul hεt hv_le (abs_nonneg _) (by positivity)
      linarith
    have hlinV_le2 : |linOpPtU ν (y.β t) ((y.state t).cutVu ν ρ χ F) ((y.state t).cutVv ν ρ χ T) x| +
        |linOpPtV ν (y.β t) ((y.state t).cutVu ν ρ χ F) ((y.state t).cutVv ν ρ χ T) x| ≤ 2 * MlinV := by
      linarith [hlinV_bd, show (0 : ℝ) ≤ MlinV by positivity]
    linarith
  have hMin_le : |u t x| + |v t x| + |du t x| + |dv t x| ≤ 2 * Min := by
    have he : 2 * Min = 2 * (MZu + MZv + 2 * Mb_sc * MprofX) + 2 * MlinV +
        2 * (Mb_sc * (4 * Ma * MprofX + 2 * Mμ * MprofX)) +
        2 * (Mε * (MZu + MZv + 2 * Mb_sc * MprofX)) + 4 * Msrc + 2 := by rw [hMin_eq]; ring
    have hnn_z : 0 ≤ MZu + MZv + 2 * Mb_sc * MprofX := by positivity
    have hnn_f : 0 ≤ Mb_sc * (4 * Ma * MprofX + 2 * Mμ * MprofX) := by positivity
    have hnn_e : 0 ≤ Mε * (MZu + MZv + 2 * Mb_sc * MprofX) := by positivity
    linarith
  exact hMin_le

set_option maxHeartbeats 600000 in
private lemma centralODE_outer_env {ν : ℝ} {ρ : ℕ} {R : ℝ} {χ : ℝ → ℝ}
    {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ S t x : ℝ}
    {lamMin XM Ma Mb_sc Me Mc Mh' Mprof Mout : ℝ}
    (hR : 0 < R) (hχ : IsPhysCutoff R χ)
    (hx : 0 ≤ x) (hxXM : XM < x) (hXM_eq : XM = 2 * R / lamMin + 1)
    (hlamMin0 : 0 < lamMin) (hlamt_ge : lamMin ≤ (y.state t).lam ρ)
    (hMa0 : 0 ≤ Ma) (hMb_sc0 : 0 ≤ Mb_sc) (hMe0 : 0 ≤ Me) (hMc0 : 0 ≤ Mc)
    (hMh'0 : 0 ≤ Mh') (hMprof0 : 0 ≤ Mprof)
    (hMout_eq : Mout = (Mb_sc + (2 * Ma * Mb_sc + Mc + 2 * Mb_sc * Mh') + Mb_sc * Me + 1) * (Mprof + 1))
    (hh't : |derivWithin y.h (Icc s₀ S) t| ≤ Mh')
    (hbt : |(y.state t).b| ≤ Mb_sc)
    (hat : 0 < refA ν (y.β t) ∧ refA ν (y.β t) ≤ Ma)
    (het : |(y.state t).speedE ν ρ| ≤ Me)
    (hct : |y.cVelOn ν (Icc s₀ S) t| ≤ Mc)
    (hFa_lin : linOpPtU ν (y.β t) (refFaU ν (y.β t)) (refFaV ν (y.β t)) x =
        2 * refA ν (y.β t) * refFaU ν (y.β t) x + 2 * refMu ν (y.β t) * refF0U ν (y.β t) x ∧
      linOpPtV ν (y.β t) (refFaU ν (y.β t)) (refFaV ν (y.β t)) x =
        2 * refA ν (y.β t) * refFaV ν (y.β t) x)
    (hFaU_le : |refFaU ν (y.β t) x| ≤ Mprof * (1 + x) ^ 4)
    (hFaV_le : |refFaV ν (y.β t) x| ≤ Mprof * (1 + x) ^ 4)
    (hFaDotU_le : |refFaDotU ν (y.β t) x| ≤ Mprof * (1 + x) ^ 4)
    (hFaDotV_le : |refFaDotV ν (y.β t) x| ≤ Mprof * (1 + x) ^ 4) :
    let u : ℝ → ℝ → ℝ := fun τ' z => (y.state τ').augUu ν ρ χ F z
    let v : ℝ → ℝ → ℝ := fun τ' z => (y.state τ').augUv ν ρ χ T z
    let du : ℝ → ℝ → ℝ := fun τ' z =>
      linOpPtU ν (y.β τ') (u τ') (v τ') z + (y.state τ').eps ν ρ * u τ' z +
        y.sourceGU_u' ν ρ χ F T (Icc s₀ S) τ' z
    let dv : ℝ → ℝ → ℝ := fun τ' z =>
      linOpPtV ν (y.β τ') (u τ') (v τ') z + (y.state τ').eps ν ρ * v τ' z +
        y.sourceGU_v' ν ρ χ F T (Icc s₀ S) τ' z
    |u t x| + |v t x| + |du t x| + |dv t x| ≤ 2 * Mout * (1 + x) ^ 4 := by
  intro u v du dv
  have hχ_c2 : ContDiff ℝ 2 χ := hχ.1.of_le (by simp)
  have hχ_ev : (fun z => χ ((y.state t).lam ρ * z)) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [eventually_gt_nhds (show 2 * R / lamMin < x by linarith)] with z hz
    apply hχ.2.2.2.2
    have hz0 : 0 < z := lt_trans (by positivity) hz
    rw [abs_of_nonneg (mul_nonneg (lt_of_lt_of_le hlamMin0 hlamt_ge).le hz0.le)]
    have h1 : 2 * R < lamMin * z := by linarith [(div_lt_iff₀ hlamMin0).mp hz]
    have h2 : lamMin * z ≤ (y.state t).lam ρ * z := mul_le_mul_of_nonneg_right hlamt_ge hz0.le
    linarith
  have hχ0 : χ ((y.state t).lam ρ * x) = 0 := hχ_ev.eq_of_nhds
  have hχ'0 : deriv χ ((y.state t).lam ρ * x) = 0 := by
    have h1 : deriv (fun z => χ ((y.state t).lam ρ * z)) x = 0 := by
      rw [hχ_ev.deriv_eq, deriv_const]
    have h2 : deriv (fun z => χ ((y.state t).lam ρ * z)) x =
        (y.state t).lam ρ * deriv χ ((y.state t).lam ρ * x) := by
      have hcomp := ((hχ.1.differentiable (by simp) _).hasDerivAt.comp x
        ((hasDerivAt_id x).const_mul ((y.state t).lam ρ))).deriv
      change deriv (fun z => χ ((y.state t).lam ρ * z)) x =
        deriv χ ((y.state t).lam ρ * x) * ((y.state t).lam ρ * 1) at hcomp
      linarith
    have hprod : (y.state t).lam ρ * deriv χ ((y.state t).lam ρ * x) = 0 := by linarith
    exact (mul_eq_zero.mp hprod).resolve_left (Real.exp_pos _).ne'
  have hχ''0 : deriv (deriv χ) ((y.state t).lam ρ * x) = 0 := by
    have hχ'_ev : (fun z => deriv χ ((y.state t).lam ρ * z)) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [eventually_gt_nhds (show 2 * R / lamMin < x by linarith)] with z hz
      have hz_ev : (fun w => χ ((y.state t).lam ρ * w)) =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [eventually_gt_nhds hz] with w hw
        apply hχ.2.2.2.2
        have hw0 : 0 < w := lt_trans (by positivity) hw
        rw [abs_of_nonneg (mul_nonneg (lt_of_lt_of_le hlamMin0 hlamt_ge).le hw0.le)]
        have h1 : 2 * R < lamMin * w := by linarith [(div_lt_iff₀ hlamMin0).mp hw]
        exact (mul_le_mul_of_nonneg_right hlamt_ge hw0.le).trans' h1.le
      have h1 : deriv (fun w => χ ((y.state t).lam ρ * w)) z = 0 := by rw [hz_ev.deriv_eq, deriv_const]
      have h2 : deriv (fun w => χ ((y.state t).lam ρ * w)) z = (y.state t).lam ρ * deriv χ ((y.state t).lam ρ * z) := by
        have hcomp := ((hχ.1.differentiable (by simp) _).hasDerivAt.comp z
          ((hasDerivAt_id z).const_mul ((y.state t).lam ρ))).deriv
        change deriv (fun w => χ ((y.state t).lam ρ * w)) z =
          deriv χ ((y.state t).lam ρ * z) * ((y.state t).lam ρ * 1) at hcomp
        linarith
      have hprod : (y.state t).lam ρ * deriv χ ((y.state t).lam ρ * z) = 0 := by linarith
      exact (mul_eq_zero.mp hprod).resolve_left (Real.exp_pos _).ne'
    have h1 : deriv (fun z => deriv χ ((y.state t).lam ρ * z)) x = 0 := by rw [hχ'_ev.deriv_eq, deriv_const]
    have h2 : deriv (fun z => deriv χ ((y.state t).lam ρ * z)) x =
        (y.state t).lam ρ * deriv (deriv χ) ((y.state t).lam ρ * x) := by
      have hχ1_c1 : ContDiff ℝ 1 (deriv χ) := ((contDiff_succ_iff_deriv (n := 1)).mp hχ_c2).2.2
      have hcomp := ((hχ1_c1.differentiable one_ne_zero _).hasDerivAt.comp x
        ((hasDerivAt_id x).const_mul ((y.state t).lam ρ))).deriv
      change deriv (fun z => deriv χ ((y.state t).lam ρ * z)) x =
        deriv (deriv χ) ((y.state t).lam ρ * x) * ((y.state t).lam ρ * 1) at hcomp
      linarith
    have hprod : (y.state t).lam ρ * deriv (deriv χ) ((y.state t).lam ρ * x) = 0 := by linarith
    exact (mul_eq_zero.mp hprod).resolve_left (Real.exp_pos _).ne'
  have hVu_ev : (y.state t).cutVu ν ρ χ F =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hχ_ev] with z hz; unfold ChartState.cutVu; rw [hz, zero_mul]
  have hVv_ev : (y.state t).cutVv ν ρ χ T =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hχ_ev] with z hz; unfold ChartState.cutVv; rw [hz, zero_mul]
  have hu_ev : u t =ᶠ[𝓝 x] fun z => (y.state t).b * refFaU ν (y.β t) z := by
    filter_upwards [hVu_ev] with z hz; unfold u ChartState.augUu; rw [hz, zero_add]; rfl
  have hv_ev : v t =ᶠ[𝓝 x] fun z => (y.state t).b * refFaV ν (y.β t) z := by
    filter_upwards [hVv_ev] with z hz; unfold v ChartState.augUv; rw [hz, zero_add]; rfl
  have hu_x : u t x = (y.state t).b * refFaU ν (y.β t) x := hu_ev.eq_of_nhds
  have hv_x : v t x = (y.state t).b * refFaV ν (y.β t) x := hv_ev.eq_of_nhds
  have hlin_u : linOpPtU ν (y.β t) (u t) (v t) x =
      (y.state t).b * (2 * refA ν (y.β t) * refFaU ν (y.β t) x + 2 * refMu ν (y.β t) * refF0U ν (y.β t) x) := by
    have hd1 : deriv (u t) =ᶠ[𝓝 x] fun z => (y.state t).b * deriv (refFaU ν (y.β t)) z := by
      filter_upwards [hu_ev.deriv] with z hz; rw [hz, deriv_const_mul_field]
    have hd2 : deriv (deriv (u t)) x = (y.state t).b * deriv (deriv (refFaU ν (y.β t))) x := by
      rw [hd1.deriv_eq, deriv_const_mul_field]
    unfold linOpPtU; rw [hd2, hd1.eq_of_nhds, hu_x, hv_x, ← hFa_lin.1]; unfold linOpPtU; ring
  have hlin_v : linOpPtV ν (y.β t) (u t) (v t) x =
      (y.state t).b * (2 * refA ν (y.β t) * refFaV ν (y.β t) x) := by
    have hd1 : deriv (v t) =ᶠ[𝓝 x] fun z => (y.state t).b * deriv (refFaV ν (y.β t)) z := by
      filter_upwards [hv_ev.deriv] with z hz; rw [hz, deriv_const_mul_field]
    have hd2 : deriv (deriv (v t)) x = (y.state t).b * deriv (deriv (refFaV ν (y.β t))) x := by
      rw [hd1.deriv_eq, deriv_const_mul_field]
    unfold linOpPtV; rw [hd2, hd1.eq_of_nhds, hu_x, hv_x, ← hFa_lin.2]; unfold linOpPtV; ring
  have hdu_x : du t x = (2 * refA ν (y.β t) * (y.state t).b - y.cVelOn ν (Icc s₀ S) t +
      2 * (y.state t).b * derivWithin y.h (Icc s₀ S) t) * refFaU ν (y.β t) x +
      (y.state t).b * (y.state t).speedE ν ρ * refFaDotU ν (y.β t) x := by
    show linOpPtU ν (y.β t) (u t) (v t) x + (y.state t).eps ν ρ * u t x +
      y.sourceGU_u' ν ρ χ F T (Icc s₀ S) t x = _
    rw [y.sourceGU_u'_eq_nonlinExpU ν ρ χ F T (Icc s₀ S) t x]
    rw [hlin_u, hu_x, hχ0, hχ'0, hχ''0]
    have hVu0 : (y.state t).cutVu ν ρ χ F x = 0 := hVu_ev.eq_of_nhds
    have hdil0 : dilOp ((y.state t).cutVu ν ρ χ F) x = 0 := by
      unfold dilOp; rw [hVu_ev.deriv_eq, deriv_const, mul_zero, neg_zero]
    have hN0 : nonlinExpU ν ρ χ F T (y.state t) x = 0 := by
      unfold nonlinExpU burnDensity; rw [hχ0]; ring
    have hμ_eq : (y.state t).mu ν = refMu ν (y.β t) := rfl
    rw [hVu0, hdil0, hN0, hμ_eq]; ring
  have hdv_x : dv t x = (2 * refA ν (y.β t) * (y.state t).b - y.cVelOn ν (Icc s₀ S) t +
      2 * (y.state t).b * derivWithin y.h (Icc s₀ S) t) * refFaV ν (y.β t) x +
      (y.state t).b * (y.state t).speedE ν ρ * refFaDotV ν (y.β t) x := by
    show linOpPtV ν (y.β t) (u t) (v t) x + (y.state t).eps ν ρ * v t x +
      y.sourceGU_v' ν ρ χ F T (Icc s₀ S) t x = _
    rw [y.sourceGU_v'_eq_nonlinExpV ν ρ χ F T (Icc s₀ S) t x]
    rw [hlin_v, hv_x, hχ0, hχ'0, hχ''0]
    have hdil0 : dilOp ((y.state t).cutVv ν ρ χ T) x = 0 := by
      unfold dilOp; rw [hVv_ev.deriv_eq, deriv_const, mul_zero, neg_zero]
    have hN0 : nonlinExpV ν ρ χ F T (y.state t) x = 0 := by
      unfold nonlinExpV burnDensity; rw [hχ0]; ring
    rw [hdil0, hN0]; ring
  have hcoeff : |2 * refA ν (y.β t) * (y.state t).b - y.cVelOn ν (Icc s₀ S) t +
      2 * (y.state t).b * derivWithin y.h (Icc s₀ S) t| ≤ 2 * Ma * Mb_sc + Mc + 2 * Mb_sc * Mh' := by
    have t1 := abs_add_le (2 * refA ν (y.β t) * (y.state t).b - y.cVelOn ν (Icc s₀ S) t)
      (2 * (y.state t).b * derivWithin y.h (Icc s₀ S) t)
    have t2 := abs_sub (2 * refA ν (y.β t) * (y.state t).b) (y.cVelOn ν (Icc s₀ S) t)
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hat.1] at t2
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at t1
    have hm1 := mul_le_mul (by linarith : 2 * refA ν (y.β t) ≤ 2 * Ma) hbt (abs_nonneg _) (by positivity)
    have hm2 := mul_le_mul (by linarith : 2 * |(y.state t).b| ≤ 2 * Mb_sc) hh't (abs_nonneg _) (by positivity)
    linarith
  have h1 : |u t x| + |v t x| ≤ 2 * Mb_sc * (Mprof * (1 + x) ^ 4) := by
    rw [hu_x, hv_x, abs_mul, abs_mul]
    have hm1 := mul_le_mul hbt hFaU_le (abs_nonneg _) (by positivity)
    have hm2 := mul_le_mul hbt hFaV_le (abs_nonneg _) (by positivity)
    linarith
  have h2 : |du t x| + |dv t x| ≤ 2 * ((2 * Ma * Mb_sc + Mc + 2 * Mb_sc * Mh') + Mb_sc * Me) * (Mprof * (1 + x) ^ 4) := by
    rw [hdu_x, hdv_x]
    have hu1 := abs_add_le ((2 * refA ν (y.β t) * (y.state t).b - y.cVelOn ν (Icc s₀ S) t +
      2 * (y.state t).b * derivWithin y.h (Icc s₀ S) t) * refFaU ν (y.β t) x)
      ((y.state t).b * (y.state t).speedE ν ρ * refFaDotU ν (y.β t) x)
    have hv1 := abs_add_le ((2 * refA ν (y.β t) * (y.state t).b - y.cVelOn ν (Icc s₀ S) t +
      2 * (y.state t).b * derivWithin y.h (Icc s₀ S) t) * refFaV ν (y.β t) x)
      ((y.state t).b * (y.state t).speedE ν ρ * refFaDotV ν (y.β t) x)
    rw [abs_mul, abs_mul, abs_mul] at hu1 hv1
    have hm1 := mul_le_mul hcoeff hFaU_le (abs_nonneg _) (by positivity)
    have hm2 := mul_le_mul (mul_le_mul hbt het (abs_nonneg _) (by positivity)) hFaDotU_le (abs_nonneg _) (by positivity)
    have hm3 := mul_le_mul hcoeff hFaV_le (abs_nonneg _) (by positivity)
    have hm4 := mul_le_mul (mul_le_mul hbt het (abs_nonneg _) (by positivity)) hFaDotV_le (abs_nonneg _) (by positivity)
    linarith
  have htot : |u t x| + |v t x| + |du t x| + |dv t x| ≤ 2 * Mout * (1 + x) ^ 4 := by
    have hMp : Mprof * (1 + x) ^ 4 ≤ (Mprof + 1) * (1 + x) ^ 4 := by
      have := mul_le_mul_of_nonneg_right (show Mprof ≤ Mprof + 1 by linarith) (by positivity : (0 : ℝ) ≤ (1 + x) ^ 4)
      exact this
    have hfac : 0 ≤ Mb_sc + (2 * Ma * Mb_sc + Mc + 2 * Mb_sc * Mh') + Mb_sc * Me := by positivity
    have h3 : 2 * (Mb_sc + (2 * Ma * Mb_sc + Mc + 2 * Mb_sc * Mh') + Mb_sc * Me) * (Mprof * (1 + x) ^ 4) ≤
        2 * Mout * (1 + x) ^ 4 := by
      have hstep1 := mul_le_mul_of_nonneg_left hMp (by linarith : 0 ≤ 2 * (Mb_sc + (2 * Ma * Mb_sc + Mc + 2 * Mb_sc * Mh') + Mb_sc * Me))
      have hstep2 := mul_le_mul_of_nonneg_right
        (show 2 * (Mb_sc + (2 * Ma * Mb_sc + Mc + 2 * Mb_sc * Mh') + Mb_sc * Me) ≤
          2 * (Mb_sc + (2 * Ma * Mb_sc + Mc + 2 * Mb_sc * Mh') + Mb_sc * Me + 1) by linarith)
        (by positivity : (0 : ℝ) ≤ (Mprof + 1) * (1 + x) ^ 4)
      calc 2 * (Mb_sc + (2 * Ma * Mb_sc + Mc + 2 * Mb_sc * Mh') + Mb_sc * Me) * (Mprof * (1 + x) ^ 4)
          ≤ 2 * (Mb_sc + (2 * Ma * Mb_sc + Mc + 2 * Mb_sc * Mh') + Mb_sc * Me) * ((Mprof + 1) * (1 + x) ^ 4) := hstep1
        _ ≤ 2 * (Mb_sc + (2 * Ma * Mb_sc + Mc + 2 * Mb_sc * Mh') + Mb_sc * Me + 1) * ((Mprof + 1) * (1 + x) ^ 4) := hstep2
        _ = 2 * Mout * (1 + x) ^ 4 := by rw [hMout_eq]; ring
    linarith
  exact htot

set_option maxHeartbeats 800000 in
private lemma centralODE_uniform_env {ν : ℝ} {ρ : ℕ} {R : ℝ} {χ : ℝ → ℝ}
    {F₀ T₀ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ} {τmax : ℝ} {y : ChartTraj} {s₀ S s δ Mprof : ℝ}
    (hν12 : 1 / 2 ≤ ν) (hν1 : ν < 1) (hρ : 2 ≤ ρ) (hR : 0 < R) (hχ : IsPhysCutoff R χ)
    (hCtx : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S)
    (hδ0 : 0 < δ) (hsub_oo : Icc (s - δ) (s + δ) ⊆ Ioo s₀ S)
    (hst : ∀ t ∈ Icc s₀ S, SteadyProfile (refA ν (y.β t)) (refMu ν (y.β t)) ν
      (asmF canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν))
      (asmF' canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν))
      (asmW canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν))
      (asmW' canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν)))
    (hsc : ∀ t ∈ Icc s₀ S,
      let a := refA ν (y.β t)
      let P := refP ν (y.β t)
      let μ := refMu ν (y.β t)
      50000 ≤ a ∧ Real.log (y.β t) ≤ a ∧ a ≤ 3 * Real.log (y.β t) ∧
      10 ^ 6 ≤ Real.log (y.β t) ∧ 10 ^ 8 ≤ P ∧ y.β t ≤ P ∧
      P ≤ 2 * y.β t * a ∧ Real.exp (a / 2) ≤ P ∧ P ≤ 4 * √a * Real.exp (a / 2) ∧
      Real.log P ≤ a ∧ 0 < μ ∧
      μ * P ≤ 16 * Real.exp 7 * a ^ 3 * (y.β t) ^ (1 - 1 / ν) ∧
      μ * P ^ (1 / ν) ≤ 1024 * a ^ 3 ∧
      (∃ a' : ℝ, HasDerivAt (refA ν) a' (y.β t) ∧ 9 / 5 ≤ y.β t * a' ∧ y.β t * a' ≤ 11 / 5 ∧
        |y.β t * a' - 2| ≤ 4 * 10 ^ 4 / a) ∧
      (∃ P' : ℝ, HasDerivAt (refP ν) P' (y.β t) ∧ |y.β t * P'| ≤ 3 * P ∧
        |y.β t * P' / P - 1| ≤ 4 * 10 ^ 4 / a))
    (hMprof0 : 0 ≤ Mprof)
    (hMprof_bd : ∀ t ∈ Icc s₀ S, ∀ x ≥ 0,
      |profF ν (y.β t) x| + |profW ν (y.β t) x| + |profF' ν (y.β t) x| + |profW' ν (y.β t) x| +
        |refFaU ν (y.β t) x| + |refFaV ν (y.β t) x| + |refSdotU ν (y.β t) x| + |refSdotV ν (y.β t) x| +
        |refFaDotU ν (y.β t) x| + |refFaDotV ν (y.β t) x| ≤ Mprof * (1 + x) ^ 4) :
    let u : ℝ → ℝ → ℝ := fun τ' z => (y.state τ').augUu ν ρ χ F z
    let v : ℝ → ℝ → ℝ := fun τ' z => (y.state τ').augUv ν ρ χ T z
    let du : ℝ → ℝ → ℝ := fun τ' z =>
      linOpPtU ν (y.β τ') (u τ') (v τ') z + (y.state τ').eps ν ρ * u τ' z +
        y.sourceGU_u' ν ρ χ F T (Icc s₀ S) τ' z
    let dv : ℝ → ℝ → ℝ := fun τ' z =>
      linOpPtV ν (y.β τ') (u τ') (v τ') z + (y.state τ').eps ν ρ * v τ' z +
        y.sourceGU_v' ν ρ χ F T (Icc s₀ S) τ' z
    ∃ (M : ℝ) (k : ℕ), ∀ t ∈ Icc (s - δ) (s + δ), ∀ x ≥ 0,
      |u t x| + |v t x| + |du t x| + |dv t x| ≤ M * (1 + x) ^ k := by
  intro u v du dv
  have hν0 : 0 < ν := by linarith
  have hsub_cc : Icc (s - δ) (s + δ) ⊆ Icc s₀ S := fun t ht => Ioo_subset_Icc_self (hsub_oo ht)
  have hne_δ : (Icc (s - δ) (s + δ)).Nonempty := ⟨s, by linarith, by linarith⟩
  have hcont_β : ContinuousOn y.β (Icc (s - δ) (s + δ)) := hCtx.cont_β.mono hsub_cc
  have hcont_K : ContinuousOn y.K (Icc (s - δ) (s + δ)) := hCtx.cont_K.mono hsub_cc
  have hcont_h : ContinuousOn y.h (Icc (s - δ) (s + δ)) := hCtx.cont_h.mono hsub_cc
  have hcont_h' : ContinuousOn (derivWithin y.h (Icc s₀ S)) (Icc (s - δ) (s + δ)) :=
    hCtx.continuousOn_hDeriv.mono hsub_cc
  have hcont_τ : ContinuousOn y.τ (Icc (s - δ) (s + δ)) := hCtx.cont_τ.mono hsub_cc
  have hcont_lam : ContinuousOn (fun t => (y.state t).lam ρ) (Icc (s - δ) (s + δ)) := by
    unfold ChartState.lam chartB calW
    have hβ1 : ∀ t ∈ Icc (s - δ) (s + δ), 1 < y.β t := fun t ht => hCtx.β_gt_one t (hsub_cc ht)
    have hK0 : ∀ t ∈ Icc (s - δ) (s + δ), 0 < y.K t := fun t ht => hCtx.K_pos t (hsub_cc ht)
    have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (by omega : 0 < ρ)
    refine Real.continuous_exp.comp_continuousOn ?_
    refine ContinuousOn.add (ContinuousOn.div_const ?_ 2) hcont_h
    refine ContinuousOn.sub ?_ ?_
    · exact (continuousOn_const.mul (hcont_β.log fun t ht => (lt_trans zero_lt_one (hβ1 t ht)).ne')).add
        (continuousOn_const.mul ((hcont_β.log fun t ht => (lt_trans zero_lt_one (hβ1 t ht)).ne').log
          fun t ht => (Real.log_pos (hβ1 t ht)).ne'))
    · exact (hcont_β.div (continuousOn_const.mul hcont_K) fun t ht => (mul_pos hρ0 (hK0 t ht)).ne').rpow_const
        fun t ht => Or.inl (div_pos (lt_trans zero_lt_one (hβ1 t ht)) (mul_pos hρ0 (hK0 t ht))).ne'
  obtain ⟨t_lmin, ht_lmin, hlam_min⟩ := isCompact_Icc.exists_isMinOn hne_δ hcont_lam
  obtain ⟨t_lmax, ht_lmax, hlam_max⟩ := isCompact_Icc.exists_isMaxOn hne_δ hcont_lam
  set lamMin := (y.state t_lmin).lam ρ
  set lamMax := (y.state t_lmax).lam ρ
  have hlamMin0 : 0 < lamMin := Real.exp_pos _
  -- Uniform cutoff support radius `X_M = 2 R / lamMin + 1`
  set XM : ℝ := 2 * R / lamMin + 1
  have hXM0 : 0 < XM := by positivity
  -- Compact bounds on `τ, F, T, dSpace, dSpace2` on `Icc (s - δ) (s + δ) × Icc 0 XM`
  have hmap_τX : ContinuousOn (fun p : ℝ × ℝ => (y.τ p.1, (y.state p.1).lam ρ * p.2))
      (Icc (s - δ) (s + δ) ×ˢ Icc 0 XM) :=
    (hcont_τ.comp (continuousOn_fst (s := Icc (s - δ) (s + δ) ×ˢ Icc 0 XM)) (fun p hp => hp.1)).prodMk
      ((hcont_lam.comp (continuousOn_fst (s := Icc (s - δ) (s + δ) ×ˢ Icc 0 XM)) (fun p hp => hp.1)).mul
        continuousOn_snd)
  have hmap_in : MapsTo (fun p : ℝ × ℝ => (y.τ p.1, (y.state p.1).lam ρ * p.2))
      (Icc (s - δ) (s + δ) ×ˢ Icc 0 XM) (Ioo 0 τmax ×ˢ univ) :=
    fun p hp => ⟨hCtx.τ_mem_Ioo (hsub_oo hp.1), mem_univ _⟩
  have hmap_in_co : MapsTo (fun p : ℝ × ℝ => (y.τ p.1, (y.state p.1).lam ρ * p.2))
      (Icc (s - δ) (s + δ) ×ˢ Icc 0 XM) (Ico 0 τmax ×ˢ univ) :=
    fun p hp => ⟨⟨(hCtx.τ_mem_Ioo (hsub_oo hp.1)).1.le, (hCtx.τ_mem_Ioo (hsub_oo hp.1)).2⟩, mem_univ _⟩
  have hK_cpt : IsCompact (Icc (s - δ) (s + δ) ×ˢ Icc 0 XM) := isCompact_Icc.prod isCompact_Icc
  have hK_ne : (Icc (s - δ) (s + δ) ×ˢ Icc 0 XM).Nonempty := ⟨(s, 0), ⟨by linarith, by linarith⟩, ⟨le_rfl, hXM0.le⟩⟩
  have hbd_on : ∀ f : ℝ × ℝ → ℝ, ContinuousOn f (Icc (s - δ) (s + δ) ×ˢ Icc 0 XM) →
      ∃ C ≥ 0, ∀ t ∈ Icc (s - δ) (s + δ), ∀ x ∈ Icc 0 XM, |f (t, x)| ≤ C := by
    intro f hf
    obtain ⟨p, _, hp⟩ := hK_cpt.exists_isMaxOn hK_ne hf.abs
    exact ⟨max |f p| 0, le_max_right _ _, fun t ht x hx => le_trans (hp ⟨ht, hx⟩) (le_max_left _ _)⟩
  have hbd_t : ∀ f : ℝ → ℝ, ContinuousOn f (Icc (s - δ) (s + δ)) →
      ∃ C ≥ 0, ∀ t ∈ Icc (s - δ) (s + δ), |f t| ≤ C := by
    intro f hf
    obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn hne_δ hf.abs
    exact ⟨max |f t₀| 0, le_max_right _ _, fun t ht => le_trans (ht₀ ht) (le_max_left _ _)⟩
  obtain ⟨MF, hMF0, hMF⟩ := hbd_on _ (hCtx.sol.cont_F.comp hmap_τX hmap_in_co)
  obtain ⟨MT, hMT0, hMT⟩ := hbd_on _ (hCtx.sol.cont_T.comp hmap_τX hmap_in_co)
  obtain ⟨MF1, hMF10, hMF1⟩ := hbd_on _ (hCtx.sol.contDeriv_F.2.1.comp hmap_τX hmap_in)
  obtain ⟨MT1, hMT10, hMT1⟩ := hbd_on _ (hCtx.sol.contDeriv_T.2.1.comp hmap_τX hmap_in)
  obtain ⟨MF2, hMF20, hMF2⟩ := hbd_on _ (hCtx.sol.contDeriv_F.2.2.comp hmap_τX hmap_in)
  obtain ⟨MT2, hMT20, hMT2⟩ := hbd_on _ (hCtx.sol.contDeriv_T.2.2.comp hmap_τX hmap_in)
  have hlam_prod_cont : ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).lam ρ * p.2)
      (Icc (s - δ) (s + δ) ×ˢ Icc 0 XM) :=
    (hcont_lam.comp (continuousOn_fst (s := Icc (s - δ) (s + δ) ×ˢ Icc 0 XM)) (fun p hp => hp.1)).mul
      continuousOn_snd
  have hχ_c2 : ContDiff ℝ 2 χ := hχ.1.of_le (by simp)
  have hχ1_cont : Continuous (deriv χ) := hχ_c2.continuous_deriv (by norm_num)
  have hχ2_cont : Continuous (deriv (deriv χ)) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hχ_c2).2.2.continuous_deriv (by norm_num)
  obtain ⟨Mχ1, hMχ10, hMχ1⟩ := hbd_on (fun p => deriv χ ((y.state p.1).lam ρ * p.2))
    (hχ1_cont.comp_continuousOn hlam_prod_cont)
  obtain ⟨Mχ2, hMχ20, hMχ2⟩ := hbd_on (fun p => deriv (deriv χ) ((y.state p.1).lam ρ * p.2))
    (hχ2_cont.comp_continuousOn hlam_prod_cont)
  -- Bound scalar trajectory functions on `Icc (s - δ) (s + δ)`
  have hcont_a : ContinuousOn (fun t => refA ν (y.β t)) (Icc (s - δ) (s + δ)) := by
    intro t ht
    obtain ⟨a', ha', _⟩ := (hsc t (hsub_cc ht)).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact ha'.continuousAt.comp_continuousWithinAt (hcont_β t ht)
  -- Bound `μ, e, ε` directly via `hsc` + `hCtx.denom_pos`!
  obtain ⟨Mh, hMh0, hMh⟩ := hbd_t y.h hcont_h
  obtain ⟨Mh', hMh'0, hMh'⟩ := hbd_t (derivWithin y.h (Icc s₀ S)) hcont_h'
  obtain ⟨Mβ, hMβ0, hMβ⟩ := hbd_t y.β hcont_β
  obtain ⟨MK, hMK0, hMK⟩ := hbd_t y.K hcont_K
  obtain ⟨t_Kmin, ht_Kmin, hK_min⟩ := isCompact_Icc.exists_isMinOn hne_δ hcont_K
  set Kmin := y.K t_Kmin
  have hKmin0 : 0 < Kmin := hCtx.K_pos t_Kmin (hsub_cc ht_Kmin)
  have hcont_B : ContinuousOn (fun t => (y.state t).B ρ) (Icc (s - δ) (s + δ)) := by
    unfold ChartState.B chartB
    have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (by omega : 0 < ρ)
    exact (hcont_β.div (continuousOn_const.mul hcont_K) fun t ht =>
      (mul_pos hρ0 (hCtx.K_pos t (hsub_cc ht))).ne').rpow_const fun t ht =>
      Or.inl (div_pos (lt_trans zero_lt_one (hCtx.β_gt_one t (hsub_cc ht)))
        (mul_pos hρ0 (hCtx.K_pos t (hsub_cc ht)))).ne'
  have hcont_denom : ContinuousOn (fun t => pExp ρ * (y.state t).B ρ - calWdot (y.β t)) (Icc (s - δ) (s + δ)) := by
    refine (continuousOn_const.mul hcont_B).sub ?_
    unfold calWdot
    exact continuousOn_const.add (continuousOn_const.div
      (hcont_β.log fun t ht => (lt_trans zero_lt_one (hCtx.β_gt_one t (hsub_cc ht))).ne')
      fun t ht => (Real.log_pos (hCtx.β_gt_one t (hsub_cc ht))).ne')
  obtain ⟨t_dmin, ht_dmin, hden_min⟩ := isCompact_Icc.exists_isMinOn hne_δ hcont_denom
  set denMin := pExp ρ * (y.state t_dmin).B ρ - calWdot (y.β t_dmin)
  have hdenMin0 : 0 < denMin := sub_pos.mpr (hCtx.denom_pos t_dmin (hsub_cc ht_dmin))
  obtain ⟨MB, hMB0, hMB⟩ := hbd_t (fun t => (y.state t).B ρ) hcont_B
  obtain ⟨Ma, hMa0, hMa⟩ := hbd_t (fun t => refA ν (y.β t)) hcont_a
  -- Uniform bound `Msc` on all chart scalars on `Icc (s - δ) (s + δ)`
  set Mμ : ℝ := 16 * Real.exp 7 * Ma ^ 3 + 1
  have hμ_bd : ∀ t ∈ Icc (s - δ) (s + δ), 0 < refMu ν (y.β t) ∧ refMu ν (y.β t) ≤ Mμ := by
    intro t ht
    have hsct := hsc t (hsub_cc ht)
    refine ⟨hsct.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
    have hβ1 : 1 ≤ y.β t := (hCtx.β_gt_one t (hsub_cc ht)).le
    have hP1 : 1 ≤ refP ν (y.β t) := by linarith [hsct.2.2.2.2.1]
    have hrp : (y.β t) ^ (1 - 1 / ν) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hβ1 (by rw [sub_nonpos, one_le_div hν0]; exact hν1.le)
    have ha_le : refA ν (y.β t) ≤ Ma := le_trans (le_abs_self _) (hMa t ht)
    have ha3 : refA ν (y.β t) ^ 3 ≤ Ma ^ 3 := pow_le_pow_left₀ (by linarith [hsct.1]) ha_le 3
    have h1 : refMu ν (y.β t) ≤ refMu ν (y.β t) * refP ν (y.β t) :=
      le_mul_of_one_le_right hsct.2.2.2.2.2.2.2.2.2.2.1.le hP1
    calc refMu ν (y.β t) ≤ 16 * Real.exp 7 * refA ν (y.β t) ^ 3 * (y.β t) ^ (1 - 1 / ν) :=
          h1.trans hsct.2.2.2.2.2.2.2.2.2.2.2.1
      _ ≤ 16 * Real.exp 7 * Ma ^ 3 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left ha3 (by positivity)) hrp (Real.rpow_nonneg (by linarith) _) (by positivity)
      _ ≤ Mμ := by simp only [Mμ]; linarith
  obtain ⟨MA, hMA_eq⟩ : ∃ c : ℝ, c = Real.exp (2 * Mh) := ⟨_, rfl⟩
  obtain ⟨Mb_sc, hMb_sc_eq⟩ : ∃ c : ℝ, c = (MA + 1) / 2 := ⟨_, rfl⟩
  obtain ⟨Mq, hMq_eq⟩ : ∃ c : ℝ, c = Mβ / Kmin := ⟨_, rfl⟩
  obtain ⟨MΘ, hMΘ_eq⟩ : ∃ c : ℝ, c = (Mβ / ((ρ : ℝ) * Kmin)) ^ (1 / ((ρ : ℝ) - 1)) + 1 := ⟨_, rfl⟩
  obtain ⟨Me, hMe_eq⟩ : ∃ c : ℝ, c = MA * (2 * Ma + pExp ρ * MB * Mμ) / denMin := ⟨_, rfl⟩
  obtain ⟨Mε, hMε_eq⟩ : ∃ c : ℝ, c = Me + MA * Mμ := ⟨_, rfl⟩
  obtain ⟨Mc, hMc_eq⟩ : ∃ c : ℝ, c = 2 * Ma * Mb_sc + Mh' := ⟨_, rfl⟩
  obtain ⟨MWh, hMWh_eq⟩ : ∃ c : ℝ, c = 2 * Real.log (Mβ + 2) + 2 * Real.log (Real.log (Mβ + 2) + 2) + 2 * Mh + 10 := ⟨_, rfl⟩
  have hMμ0 : 0 ≤ Mμ := by positivity
  have hMA0 : 0 ≤ MA := by rw [hMA_eq]; positivity
  have hMb_sc0 : 0 ≤ Mb_sc := by rw [hMb_sc_eq]; positivity
  have hMc0 : 0 ≤ Mc := by rw [hMc_eq]; positivity
  have hMe0 : 0 ≤ Me := by rw [hMe_eq]; have := pExp_gt_one hρ; positivity
  -- Uniform bound on `|u| + |v| + |du| + |dv|` splitting at `x ≤ XM` vs `x > XM`!
  obtain ⟨Mout, hMout_eq⟩ : ∃ c : ℝ, c = (Mb_sc + (2 * Ma * Mb_sc + Mc + 2 * Mb_sc * Mh') + Mb_sc * Me + 1) * (Mprof + 1) := ⟨_, rfl⟩
  have hMout0 : 0 ≤ Mout := by rw [hMout_eq]; positivity
  -- Compute explicit constant `Min` for `x ∈ [0, XM]`
  have hBmin_pos : 0 < (1 / ((ρ : ℝ) * MK)) ^ pExp ρ := by
    have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (by omega : 0 < ρ)
    have hMK_pos : 0 < MK := lt_of_lt_of_le hKmin0 (le_trans (le_abs_self _) (hMK t_Kmin ht_Kmin))
    positivity
  obtain ⟨Bmin', hBmin'_eq⟩ : ∃ c : ℝ, c = (1 / ((ρ : ℝ) * MK)) ^ pExp ρ := ⟨_, rfl⟩
  have hBmin'_pos : 0 < Bmin' := by rw [hBmin'_eq]; exact hBmin_pos
  have hB_ge' : ∀ t ∈ Icc (s - δ) (s + δ), Bmin' ≤ (y.state t).B ρ := fun t ht => by
    rw [hBmin'_eq]; unfold ChartState.B chartB
    have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (by omega : 0 < ρ)
    have hK_le : y.K t ≤ MK := le_trans (le_abs_self _) (hMK t ht)
    have hK_pos : 0 < y.K t := hCtx.K_pos t (hsub_cc ht)
    have hβ1 : 1 ≤ y.β t := (hCtx.β_gt_one t (hsub_cc ht)).le
    refine Real.rpow_le_rpow (by positivity) ?_ (by linarith [pExp_gt_one hρ])
    exact div_le_div₀ (show 0 ≤ (y.state t).β by change 0 ≤ y.β t; linarith) hβ1
      (mul_pos hρ0 hK_pos) (mul_le_mul_of_nonneg_left hK_le hρ0.le)
  have hlamMax0 : 0 ≤ lamMax := (Real.exp_pos _).le
  have hMq0 : 0 ≤ Mq := by rw [hMq_eq]; positivity
  have hMΘ0 : 0 ≤ MΘ := by rw [hMΘ_eq]; positivity
  have hMWh0 : 0 ≤ MWh := by
    rw [hMWh_eq]
    have h1 : 0 ≤ Real.log (Mβ + 2) := Real.log_nonneg (by linarith)
    have h2 : 0 ≤ Real.log (Real.log (Mβ + 2) + 2) := Real.log_nonneg (by linarith)
    linarith
  -- Bound all quantities at `(t, x) ∈ Icc (s - δ) (s + δ) × Icc 0 XM`
  obtain ⟨MprofX, hMprofX_eq⟩ : ∃ c : ℝ, c = Mprof * (1 + XM) ^ 4 + 1 := ⟨_, rfl⟩
  have hMprofX0 : 0 ≤ MprofX := by rw [hMprofX_eq]; positivity
  obtain ⟨ME, hME_eq⟩ : ∃ c : ℝ, c = Real.exp MprofX := ⟨_, rfl⟩
  have hME0 : 0 ≤ ME := by rw [hME_eq]; exact (Real.exp_pos _).le
  obtain ⟨MZu, hMZu_eq⟩ : ∃ c : ℝ, c = Mq * ν * MF + MprofX := ⟨_, rfl⟩
  have hMZu0 : 0 ≤ MZu := by rw [hMZu_eq]; positivity
  obtain ⟨MZv, hMZv_eq⟩ : ∃ c : ℝ, c = Mq * (MT + MΘ) + MprofX + MWh := ⟨_, rfl⟩
  have hMZv0 : 0 ≤ MZv := by rw [hMZv_eq]; positivity
  obtain ⟨MZu1, hMZu1_eq⟩ : ∃ c : ℝ, c = Mq * ν * lamMax * MF1 + MprofX := ⟨_, rfl⟩
  have hMZu10 : 0 ≤ MZu1 := by rw [hMZu1_eq]; positivity
  obtain ⟨MZv1, hMZv1_eq⟩ : ∃ c : ℝ, c = Mq * lamMax * MT1 + MprofX := ⟨_, rfl⟩
  have hMZv10 : 0 ≤ MZv1 := by rw [hMZv1_eq]; positivity
  obtain ⟨MZu2, hMZu2_eq⟩ : ∃ c : ℝ, c = Mq * ν * lamMax ^ 2 * MF2 + (Ma * XM * MprofX + (Mμ + ME) * MprofX) / ν := ⟨_, rfl⟩
  have hMZu20 : 0 ≤ MZu2 := by rw [hMZu2_eq]; positivity
  obtain ⟨MZv2, hMZv2_eq⟩ : ∃ c : ℝ, c = Mq * lamMax ^ 2 * MT2 + (Ma * XM * MprofX + ν⁻¹ * ME * MprofX + 2 * Ma) := ⟨_, rfl⟩
  have hMZv20 : 0 ≤ MZv2 := by rw [hMZv2_eq]; positivity
  obtain ⟨MQB_arg, hMQB_arg_eq⟩ : ∃ c : ℝ, c = MprofX + MWh + MZv := ⟨_, rfl⟩
  have hMQB_arg0 : 0 ≤ MQB_arg := by rw [hMQB_arg_eq]; positivity
  obtain ⟨MQB, hMQB_eq⟩ : ∃ c : ℝ, c = MB * ((1 + MQB_arg / ((ρ : ℝ) * Bmin')) ^ ρ + 1) + MQB_arg := ⟨_, rfl⟩
  have hMQB0 : 0 ≤ MQB := by rw [hMQB_eq]; positivity
  obtain ⟨MNexp, hMNexp_eq⟩ : ∃ c : ℝ, c = 2 * ME * (MprofX + MZu) * (Real.exp (MZv + MQB) + 2 + MZv) := ⟨_, rfl⟩
  have hMNexp0 : 0 ≤ MNexp := by rw [hMNexp_eq]; positivity
  obtain ⟨MlinV, hMlinV_eq⟩ : ∃ c : ℝ, c = 2 * (lamMax ^ 2 * Mχ2 * (MZu + MZv) + 2 * lamMax * Mχ1 * (MZu1 + MZv1) +
    (MZu2 + MZv2)) + Ma * XM * (lamMax * Mχ1 * (MZu + MZv) + (MZu1 + MZv1)) +
    Mμ * MZu + 3 * ME * (MZu + MprofX * MZv) := ⟨_, rfl⟩
  have hMlinV0 : 0 ≤ MlinV := by rw [hMlinV_eq]; positivity
  have hMε0 : 0 ≤ Mε := by rw [hMε_eq]; positivity
  obtain ⟨Msrc, hMsrc_eq⟩ : ∃ c : ℝ, c = Mc * XM * (lamMax * Mχ1 * (MZu + MZv) + (MZu1 + MZv1)) + 4 * MNexp +
    Me * (2 * MprofX) + Mε * (MprofX + MWh) + Mμ * MZu +
    Mb_sc * Me * MprofX + Mb_sc * (2 * Mh' + Mε) * MprofX +
    2 * (lamMax ^ 2 * Mχ2 * (MZu + MZv) + 2 * lamMax * Mχ1 * (MZu1 + MZv1)) +
    2 * (Mc * MprofX + 2 * Mμ * Mb_sc * MprofX + Me * 2 * MprofX + Mε * (MprofX + MWh)) := ⟨_, rfl⟩
  have hMsrc0 : 0 ≤ Msrc := by rw [hMsrc_eq]; positivity
  obtain ⟨Min, hMin_eq⟩ : ∃ c : ℝ, c = (MZu + MZv + 2 * Mb_sc * MprofX) +
    (MlinV + Mb_sc * (4 * Ma * MprofX + 2 * Mμ * MprofX) + Mε * (MZu + MZv + 2 * Mb_sc * MprofX) + 2 * Msrc) + 1 := ⟨_, rfl⟩
  have hMin0 : 0 ≤ Min := by rw [hMin_eq]; positivity
  refine ⟨2 * (Mout + Min + 1), 4, fun t ht x hx => ?_⟩
  have ht_oo : t ∈ Ioo s₀ S := hsub_oo ht
  have ht_cc : t ∈ Icc s₀ S := Ioo_subset_Icc_self ht_oo
  have hSP := hst t ht_cc
  have h1x : 1 ≤ (1 + x) ^ 4 := one_le_pow₀ (by linarith)
  -- Common scalar bounds at `t`
  have hht : |y.h t| ≤ Mh := hMh t ht
  have hh't : |derivWithin y.h (Icc s₀ S) t| ≤ Mh' := hMh' t ht
  have hAt : 0 < (y.state t).A ∧ (y.state t).A ≤ MA :=
    ⟨Real.exp_pos _, by rw [hMA_eq]; exact Real.exp_le_exp.mpr (by change 2 * y.h t ≤ 2 * Mh; linarith [(abs_le.mp hht).2])⟩
  have hbt : |(y.state t).b| ≤ Mb_sc := by
    rw [hMb_sc_eq]; unfold ChartState.b
    have hsub := abs_sub (Real.exp (2 * y.h t)) 1
    rw [abs_of_pos (Real.exp_pos _), abs_one] at hsub
    have hA2 : Real.exp (2 * y.h t) ≤ MA := hAt.2
    have h1 : |Real.exp (2 * y.h t) - 1| ≤ MA + 1 := by linarith
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right h1 (by norm_num)
  have hat : 0 < refA ν (y.β t) ∧ refA ν (y.β t) ≤ Ma :=
    ⟨by linarith [(hsc t ht_cc).1], le_trans (le_abs_self _) (hMa t ht)⟩
  have hμt := hμ_bd t ht
  have hBt : Bmin' ≤ (y.state t).B ρ ∧ (y.state t).B ρ ≤ MB :=
    ⟨hB_ge' t ht, le_trans (le_abs_self _) (hMB t ht)⟩
  have het : |(y.state t).speedE ν ρ| ≤ Me := by
    rw [hMe_eq]; unfold ChartState.speedE chartSpeed
    have hp0 : 0 < pExp ρ := by linarith [pExp_gt_one hρ]
    have hden : denMin ≤ pExp ρ * (y.state t).B ρ - calWdot (y.β t) := hden_min ht
    have hden_pos : 0 < pExp ρ * (y.state t).B ρ - calWdot (y.state t).β := lt_of_lt_of_le hdenMin0 hden
    have hA_eq : 0 < (y.state t).A := hAt.1
    rw [abs_div, abs_of_pos hden_pos, abs_mul, abs_of_pos hA_eq]
    have hnum : |2 * (y.state t).a ν - pExp ρ * (y.state t).B ρ * (y.state t).mu ν| ≤
        2 * Ma + pExp ρ * MB * Mμ := by
      change |2 * refA ν (y.β t) - pExp ρ * (y.state t).B ρ * refMu ν (y.β t)| ≤ _
      have := abs_sub (2 * refA ν (y.β t)) (pExp ρ * (y.state t).B ρ * refMu ν (y.β t))
      rw [abs_of_pos (by linarith : 0 < 2 * refA ν (y.β t)),
        abs_of_pos (mul_pos (mul_pos hp0 (lt_of_lt_of_le hBmin'_pos hBt.1)) hμt.1)] at this
      have hmul : pExp ρ * (y.state t).B ρ * refMu ν (y.β t) ≤ pExp ρ * MB * Mμ :=
        mul_le_mul (mul_le_mul_of_nonneg_left hBt.2 hp0.le) hμt.2 hμt.1.le (by positivity)
      linarith
    exact div_le_div₀ (by positivity) (mul_le_mul hAt.2 hnum (abs_nonneg _) (by positivity)) hdenMin0 hden
  have hεt : |(y.state t).eps ν ρ| ≤ Mε := by
    rw [hMε_eq]; unfold ChartState.eps
    calc |(y.state t).speedE ν ρ + (y.state t).A * (y.state t).mu ν|
        ≤ |(y.state t).speedE ν ρ| + |(y.state t).A * (y.state t).mu ν| := abs_add_le _ _
      _ ≤ Me + MA * Mμ := by
          have hμ_pos : 0 < (y.state t).mu ν := hμt.1
          rw [abs_mul, abs_of_pos hAt.1, abs_of_pos hμ_pos]
          exact add_le_add het (mul_le_mul hAt.2 hμt.2 hμ_pos.le (by positivity))
  have hct : |y.cVelOn ν (Icc s₀ S) t| ≤ Mc := by
    rw [hMc_eq]; unfold ChartTraj.cVelOn
    calc |2 * refA ν (y.β t) * (y.state t).b - derivWithin y.h (Icc s₀ S) t|
        ≤ |2 * refA ν (y.β t) * (y.state t).b| + |derivWithin y.h (Icc s₀ S) t| := abs_sub _ _
      _ ≤ 2 * Ma * Mb_sc + Mh' := by
          rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hat.1]
          exact add_le_add (mul_le_mul (by linarith) hbt (abs_nonneg _) (by positivity)) hh't
  have hFa_lin := linOpPt_refFa hν0 hSP x
  have hprof_t := hMprof_bd t ht_cc x hx
  have hFaU_le : |refFaU ν (y.β t) x| ≤ Mprof * (1 + x) ^ 4 := by
    linarith [abs_nonneg (profF ν (y.β t) x), abs_nonneg (profW ν (y.β t) x),
      abs_nonneg (profF' ν (y.β t) x), abs_nonneg (profW' ν (y.β t) x),
      abs_nonneg (refFaV ν (y.β t) x), abs_nonneg (refSdotU ν (y.β t) x),
      abs_nonneg (refSdotV ν (y.β t) x), abs_nonneg (refFaDotU ν (y.β t) x),
      abs_nonneg (refFaDotV ν (y.β t) x)]
  have hFaV_le : |refFaV ν (y.β t) x| ≤ Mprof * (1 + x) ^ 4 := by
    linarith [abs_nonneg (profF ν (y.β t) x), abs_nonneg (profW ν (y.β t) x),
      abs_nonneg (profF' ν (y.β t) x), abs_nonneg (profW' ν (y.β t) x),
      abs_nonneg (refFaU ν (y.β t) x), abs_nonneg (refSdotU ν (y.β t) x),
      abs_nonneg (refSdotV ν (y.β t) x), abs_nonneg (refFaDotU ν (y.β t) x),
      abs_nonneg (refFaDotV ν (y.β t) x)]
  have hFaDotU_le : |refFaDotU ν (y.β t) x| ≤ Mprof * (1 + x) ^ 4 := by
    linarith [abs_nonneg (profF ν (y.β t) x), abs_nonneg (profW ν (y.β t) x),
      abs_nonneg (profF' ν (y.β t) x), abs_nonneg (profW' ν (y.β t) x),
      abs_nonneg (refFaU ν (y.β t) x), abs_nonneg (refFaV ν (y.β t) x),
      abs_nonneg (refSdotU ν (y.β t) x), abs_nonneg (refSdotV ν (y.β t) x),
      abs_nonneg (refFaDotV ν (y.β t) x)]
  have hFaDotV_le : |refFaDotV ν (y.β t) x| ≤ Mprof * (1 + x) ^ 4 := by
    linarith [abs_nonneg (profF ν (y.β t) x), abs_nonneg (profW ν (y.β t) x),
      abs_nonneg (profF' ν (y.β t) x), abs_nonneg (profW' ν (y.β t) x),
      abs_nonneg (refFaU ν (y.β t) x), abs_nonneg (refFaV ν (y.β t) x),
      abs_nonneg (refSdotU ν (y.β t) x), abs_nonneg (refSdotV ν (y.β t) x),
      abs_nonneg (refFaDotU ν (y.β t) x)]
  rcases le_or_gt x XM with hxXM | hxXM
  · -- Inside `[0, XM]`: bound by `Min`
    have hlamt_hi : (y.state t).lam ρ ≤ lamMax := hlam_max ht
    have hlamt0 : 0 < (y.state t).lam ρ := Real.exp_pos _
    have h1x_le : (1 + x) ^ 4 ≤ (1 + XM) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
    have hprofX : |profF ν (y.β t) x| + |profW ν (y.β t) x| + |profF' ν (y.β t) x| + |profW' ν (y.β t) x| +
        |refFaU ν (y.β t) x| + |refFaV ν (y.β t) x| + |refSdotU ν (y.β t) x| + |refSdotV ν (y.β t) x| +
        |refFaDotU ν (y.β t) x| + |refFaDotV ν (y.β t) x| ≤ MprofX := by
      have := mul_le_mul_of_nonneg_left h1x_le hMprof0
      rw [hMprofX_eq]; linarith
    have hqt : 0 < (y.state t).q ∧ (y.state t).q ≤ Mq := by
      refine ⟨hCtx.q_pos ht_cc, ?_⟩
      rw [hMq_eq]; unfold ChartState.q
      exact div_le_div₀ hMβ0 (le_trans (le_abs_self _) (hMβ t ht)) hKmin0 (hK_min ht)
    have hΘt : 0 < (y.state t).Theta ρ ∧ (y.state t).Theta ρ ≤ MΘ := by
      refine ⟨hCtx.Theta_pos hρ ht_cc, ?_⟩
      rw [hMΘ_eq]; unfold ChartState.Theta
      have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (by omega : 0 < ρ)
      have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
      have hρ1 : 0 < (ρ : ℝ) - 1 := by linarith
      have h1 : y.β t / ((ρ : ℝ) * y.K t) ≤ Mβ / ((ρ : ℝ) * Kmin) :=
        div_le_div₀ hMβ0 (le_trans (le_abs_self _) (hMβ t ht)) (mul_pos hρ0 hKmin0)
          (mul_le_mul_of_nonneg_left (hK_min ht) hρ0.le)
      have h2 : (y.β t / ((ρ : ℝ) * y.K t)) ^ (1 / ((ρ : ℝ) - 1)) ≤ (Mβ / ((ρ : ℝ) * Kmin)) ^ (1 / ((ρ : ℝ) - 1)) :=
        Real.rpow_le_rpow (div_nonneg (lt_trans zero_lt_one (hCtx.β_gt_one t ht_cc)).le
          (mul_pos hρ0 (hCtx.K_pos t ht_cc)).le) h1 (by positivity)
      change (y.β t / ((ρ : ℝ) * y.K t)) ^ (1 / ((ρ : ℝ) - 1)) ≤ _
      linarith
    have hWht : |(y.state t).Wh| ≤ MWh := by
      rw [hMWh_eq]; unfold ChartState.Wh calW
      have hβ1 := hCtx.β_gt_one t ht_cc
      have hβle : y.β t ≤ Mβ := le_trans (le_abs_self _) (hMβ t ht)
      have hl1 : 0 ≤ Real.log (y.β t) := Real.log_nonneg hβ1.le
      have hl2 : Real.log (y.β t) ≤ Real.log (Mβ + 2) := Real.log_le_log (by linarith) (by linarith)
      have hl3 : 0 ≤ Real.log (Real.log (y.β t)) := by
        have := (hsc t ht_cc).2.2.2.1; exact Real.log_nonneg (by linarith)
      have hl4 : Real.log (Real.log (y.β t)) ≤ Real.log (Real.log (Mβ + 2) + 2) :=
        Real.log_le_log (by linarith [(hsc t ht_cc).2.2.2.1]) (by linarith)
      have hht' := abs_le.mp hht
      change |2 * Real.log (y.β t) + 2 * Real.log (Real.log (y.β t)) + 2 * y.h t| ≤ _
      rw [abs_le]; constructor <;> linarith
    have hEt : profEvalE ν (y.β t) x ≤ ME := by
      rw [hME_eq]; unfold profEvalE; apply Real.exp_le_exp.mpr
      have : |profW ν (y.β t) x| ≤ MprofX := by
        linarith [abs_nonneg (profF ν (y.β t) x), abs_nonneg (profF' ν (y.β t) x),
          abs_nonneg (profW' ν (y.β t) x), abs_nonneg (refFaU ν (y.β t) x),
          abs_nonneg (refFaV ν (y.β t) x), abs_nonneg (refSdotU ν (y.β t) x),
          abs_nonneg (refSdotV ν (y.β t) x), abs_nonneg (refFaDotU ν (y.β t) x),
          abs_nonneg (refFaDotV ν (y.β t) x)]
      exact (le_abs_self _).trans this
    have hZu_le : |(y.state t).rawZu ν ρ F x| ≤ MZu := by
      rw [hMZu_eq]; unfold ChartState.rawZu
      have hF : |F (y.τ t) ((y.state t).lam ρ * x)| ≤ MF := hMF t ht x ⟨hx, hxXM⟩
      have hf : |profF ν (y.β t) x| ≤ MprofX := by
        linarith [abs_nonneg (profW ν (y.β t) x), abs_nonneg (profF' ν (y.β t) x),
          abs_nonneg (profW' ν (y.β t) x), abs_nonneg (refFaU ν (y.β t) x),
          abs_nonneg (refFaV ν (y.β t) x), abs_nonneg (refSdotU ν (y.β t) x),
          abs_nonneg (refSdotV ν (y.β t) x), abs_nonneg (refFaDotU ν (y.β t) x),
          abs_nonneg (refFaDotV ν (y.β t) x)]
      have h1 := abs_sub ((y.state t).q * ν * F (y.τ t) ((y.state t).lam ρ * x)) (profF ν (y.β t) x)
      rw [abs_mul, abs_mul, abs_of_pos hqt.1, abs_of_pos hν0] at h1
      have hmul : (y.state t).q * ν * |F (y.τ t) ((y.state t).lam ρ * x)| ≤ Mq * ν * MF :=
        mul_le_mul (mul_le_mul_of_nonneg_right hqt.2 hν0.le) hF (abs_nonneg _) (by positivity)
      change |(y.state t).q * ν * F (y.τ t) ((y.state t).lam ρ * x) - profF ν (y.β t) x| ≤ _
      linarith
    have hZv_le : |(y.state t).rawZv ν ρ T x| ≤ MZv := by
      rw [hMZv_eq]; unfold ChartState.rawZv
      have hT : |T (y.τ t) ((y.state t).lam ρ * x)| ≤ MT := hMT t ht x ⟨hx, hxXM⟩
      have hw : |profW ν (y.β t) x| ≤ MprofX := by
        linarith [abs_nonneg (profF ν (y.β t) x), abs_nonneg (profF' ν (y.β t) x),
          abs_nonneg (profW' ν (y.β t) x), abs_nonneg (refFaU ν (y.β t) x),
          abs_nonneg (refFaV ν (y.β t) x), abs_nonneg (refSdotU ν (y.β t) x),
          abs_nonneg (refSdotV ν (y.β t) x), abs_nonneg (refFaDotU ν (y.β t) x),
          abs_nonneg (refFaDotV ν (y.β t) x)]
      have t1 := abs_add_le ((y.state t).q * (T (y.τ t) ((y.state t).lam ρ * x) - (y.state t).Theta ρ) - profW ν (y.β t) x) (y.state t).Wh
      have t2 := abs_sub ((y.state t).q * (T (y.τ t) ((y.state t).lam ρ * x) - (y.state t).Theta ρ)) (profW ν (y.β t) x)
      rw [abs_mul, abs_of_pos hqt.1] at t2
      have t3 : |T (y.τ t) ((y.state t).lam ρ * x) - (y.state t).Theta ρ| ≤ MT + MΘ := by
        have := abs_sub (T (y.τ t) ((y.state t).lam ρ * x)) ((y.state t).Theta ρ)
        rw [abs_of_pos hΘt.1] at this; linarith
      have hmul : (y.state t).q * |T (y.τ t) ((y.state t).lam ρ * x) - (y.state t).Theta ρ| ≤ Mq * (MT + MΘ) :=
        mul_le_mul hqt.2 t3 (abs_nonneg _) (by positivity)
      change |(y.state t).q * (T (y.τ t) ((y.state t).lam ρ * x) - (y.state t).Theta ρ) - profW ν (y.β t) x + (y.state t).Wh| ≤ _
      linarith
    obtain ⟨hdZu_le, hdZv_le, hdVu_le, hdVv_le, hlin_split, hlinV_bd⟩ :=
      centralODE_inner_linV hν12 hν1 hχ hCtx ht_oo hSP hx hxXM hXM0 hlamt0 hlamt_hi hlamMax0
        hMa0 hMμ0 hMq0 hMχ10 hMχ20 hMprofX0 hME0 hMZu0 hMZv0
        hMZu10 hMZv10 hMZu20 hMZv20 hMZu1_eq hMZv1_eq hMZu2_eq hMZv2_eq hMlinV_eq
        hqt hat hμt hEt hprofX hZu_le hZv_le
        (hMF1 t ht x ⟨hx, hxXM⟩) (hMT1 t ht x ⟨hx, hxXM⟩)
        (hMF2 t ht x ⟨hx, hxXM⟩) (hMT2 t ht x ⟨hx, hxXM⟩)
        (hMχ1 t ht x ⟨hx, hxXM⟩) (hMχ2 t ht x ⟨hx, hxXM⟩)
    have hMin_le : |u t x| + |v t x| + |du t x| + |dv t x| ≤ 2 * Min :=
      centralODE_inner_src hν12 hν1 hρ hχ hx hxXM hXM0 h1x_le hlamt0 hlamt_hi hlamMax0
        hMa0 hMμ0 hMB0 hBmin'_pos hMb_sc0 hMe0 hMε0 hMc0 hMh'0 hMWh0 hMprof0 hMprofX0 hME0
        hMχ10 hMχ20 hMZu0 hMZv0 hMZu10 hMZv10 hMQB_arg0 hMNexp0 hMlinV0 hMsrc0
        hMprofX_eq hMQB_arg_eq hMQB_eq hMNexp_eq hMsrc_eq hMin_eq
        hh't hbt hat hμt hBt het hεt hct hWht hEt hprofX
        hFaU_le hFaV_le hFaDotU_le hFaDotV_le hFa_lin hZu_le hZv_le
        hdZu_le hdZv_le hdVu_le hdVv_le (hMχ1 t ht x ⟨hx, hxXM⟩) (hMχ2 t ht x ⟨hx, hxXM⟩)
        hlin_split hlinV_bd
    have hstep : 2 * Min ≤ 2 * (Mout + Min + 1) := by linarith
    exact hMin_le.trans (hstep.trans (le_mul_of_one_le_right (by positivity) h1x))
  · have htot : |u t x| + |v t x| + |du t x| + |dv t x| ≤ 2 * Mout * (1 + x) ^ 4 :=
      centralODE_outer_env hR hχ hx hxXM rfl hlamMin0 (hlam_min ht)
        hMa0 hMb_sc0 hMe0 hMc0 hMh'0 hMprof0 hMout_eq
        hh't hbt hat het hct hFa_lin hFaU_le hFaV_le hFaDotU_le hFaDotV_le
    exact htot.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

set_option maxHeartbeats 600000 in
private lemma centralODE_cut_even_c2 {ν : ℝ} {ρ : ℕ} {R : ℝ} {χ : ℝ → ℝ}
    {F₀ T₀ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ} {τmax : ℝ} {y : ChartTraj} {s₀ S s : ℝ}
    (hν0 : 0 < ν) (hR : 0 < R) (hχ : IsPhysCutoff R χ)
    (hCtx : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S) (hs : s ∈ Ioo s₀ S)
    (hSP : SteadyProfile (refA ν (y.β s)) (refMu ν (y.β s)) ν
      (asmF canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν))
      (asmF' canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν))
      (asmW canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν))
      (asmW' canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν))) :
    (∀ x, (y.state s).cutVu ν ρ χ F (-x) = (y.state s).cutVu ν ρ χ F x) ∧
    (∀ x, (y.state s).cutVv ν ρ χ T (-x) = (y.state s).cutVv ν ρ χ T x) ∧
    ContDiff ℝ 2 ((y.state s).cutVu ν ρ χ F) ∧ ContDiff ℝ 2 ((y.state s).cutVv ν ρ χ T) ∧
    HasCompactSupport ((y.state s).cutVu ν ρ χ F) ∧ HasCompactSupport ((y.state s).cutVv ν ρ χ T) := by
  have hs_cc : s ∈ Icc s₀ S := Ioo_subset_Icc_self hs
  have hτ := hCtx.τ_mem s hs_cc
  have hτoo := hCtx.τ_mem_Ioo hs
  have hFc2 := hCtx.sol.contDiffSpace_F (y.τ s) hτoo
  have hTc2 := hCtx.sol.contDiffSpace_T (y.τ s) hτoo
  have hχc2 : ContDiff ℝ 2 (fun x => χ ((y.state s).lam ρ * x)) :=
    (hχ.1.of_le (by simp)).comp (contDiff_const.mul contDiff_id)
  have hfc2 : ContDiff ℝ 2 (profF ν (y.β s)) := by
    refine contDiff_two_of_derivs (fun x => (steady_even hSP hν0 x).1)
      (fun x => (steady_even hSP hν0 x).2.1) ?_
    have heq : (fun x => steadyF2 (refA ν (y.β s)) (refMu ν (y.β s)) ν
        (asmF canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν))
        (asmF' canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν))
        (asmW canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν)) |x|) =
        fun x => (refA ν (y.β s) * x * profF' ν (y.β s) x -
          (refMu ν (y.β s) - Real.exp (profW ν (y.β s) x)) * profF ν (y.β s) x) / ν := by
      funext x
      have h5 : ν * steadyF2 (refA ν (y.β s)) (refMu ν (y.β s)) ν
          (asmF canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν))
          (asmF' canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν))
          (asmW canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν)) |x| -
          refA ν (y.β s) * x * profF' ν (y.β s) x =
          (Real.exp (profW ν (y.β s) x) - refMu ν (y.β s)) * profF ν (y.β s) x :=
        (steady_even hSP hν0 x).2.2.2.2.1
      field_simp [hν0.ne']; linarith
    rw [heq]
    have c1 : Continuous (profF ν (y.β s)) := continuous_iff_continuousAt.mpr fun x => (steady_even hSP hν0 x).1.continuousAt
    have c2 : Continuous (profF' ν (y.β s)) := continuous_iff_continuousAt.mpr fun x => (steady_even hSP hν0 x).2.1.continuousAt
    have c3 : Continuous (profW ν (y.β s)) := continuous_iff_continuousAt.mpr fun x => (steady_even hSP hν0 x).2.2.1.continuousAt
    fun_prop
  have hwc2 : ContDiff ℝ 2 (profW ν (y.β s)) := by
    refine contDiff_two_of_derivs (fun x => (steady_even hSP hν0 x).2.2.1)
      (fun x => (steady_even hSP hν0 x).2.2.2.1) ?_
    have heq : (fun x => steadyW2 (refA ν (y.β s)) ν
        (asmF canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν))
        (asmW canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν))
        (asmW' canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν)) |x|) =
        fun x => refA ν (y.β s) * x * profW' ν (y.β s) x -
          1 / ν * Real.exp (profW ν (y.β s) x) * profF ν (y.β s) x + 2 * refA ν (y.β s) := by
      funext x
      have h6 : steadyW2 (refA ν (y.β s)) ν
          (asmF canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν))
          (asmW canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν))
          (asmW' canonK canonK' (y.β s) ν (mZero canonK canonK' (y.β s) ν)) |x| -
          refA ν (y.β s) * x * profW' ν (y.β s) x =
          2 * refA ν (y.β s) - 1 / ν * Real.exp (profW ν (y.β s) x) * profF ν (y.β s) x :=
        (steady_even hSP hν0 x).2.2.2.2.2
      linarith
    rw [heq]
    have c1 : Continuous (profF ν (y.β s)) := continuous_iff_continuousAt.mpr fun x => (steady_even hSP hν0 x).1.continuousAt
    have c2 : Continuous (profW ν (y.β s)) := continuous_iff_continuousAt.mpr fun x => (steady_even hSP hν0 x).2.2.1.continuousAt
    have c3 : Continuous (profW' ν (y.β s)) := continuous_iff_continuousAt.mpr fun x => (steady_even hSP hν0 x).2.2.2.1.continuousAt
    fun_prop
  have hcs : ∀ g : ℝ → ℝ, HasCompactSupport (fun x => χ ((y.state s).lam ρ * x) * g x) := fun g => by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -(2 * R / (y.state s).lam ρ)) (b := 2 * R / (y.state s).lam ρ)) ?_
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hnot
    rw [mem_Icc, not_and_or, not_le, not_le] at hnot
    have hge : 2 * R ≤ |(y.state s).lam ρ * x| := by
      have hlam0 : 0 < (y.state s).lam ρ := Real.exp_pos _
      rw [abs_mul, abs_of_pos hlam0, ← div_le_iff₀' hlam0]
      rcases hnot with h1 | h2
      · rw [abs_of_neg (by linarith [div_pos (mul_pos two_pos hR) hlam0])]; linarith
      · rw [abs_of_pos (by linarith [div_pos (mul_pos two_pos hR) hlam0])]; linarith
    exact hx (by rw [hχ.2.2.2.2 _ hge, zero_mul])
  refine ⟨fun x => ?_, fun x => ?_, ?_, ?_, hcs _, hcs _⟩
  · unfold ChartState.cutVu ChartState.rawZu profF
    have hτs : (y.state s).τ = y.τ s := rfl
    rw [mul_neg, hχ.2.1, hτs, hCtx.even_F (y.τ s) hτ, abs_neg]
  · unfold ChartState.cutVv ChartState.rawZv profW
    have hτs : (y.state s).τ = y.τ s := rfl
    rw [mul_neg, hχ.2.1, hτs, hCtx.even_T (y.τ s) hτ, abs_neg]
  · unfold ChartState.cutVu ChartState.rawZu
    exact hχc2.mul ((contDiff_const.mul (hFc2.comp (contDiff_const.mul contDiff_id))).sub hfc2)
  · unfold ChartState.cutVv ChartState.rawZv
    exact hχc2.mul (((contDiff_const.mul ((hTc2.comp (contDiff_const.mul contDiff_id)).sub contDiff_const)).sub hwc2).add contDiff_const)

set_option maxHeartbeats 1000000 in
/-- **#51 Lemma `uc8:centralODE` (repaired statement `uc8_centralODE_statement''`).**
Chains Track EVI (`cutresv6_identity_statement'`) and Track R (`Need.centralgraphv4_rows`),
using `ProjectedEvolution.centralODE_bounds`. -/
theorem uc8_centralODE_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (R : ℝ) (χ : ℝ → ℝ)
    (hCutId : cutresv6_identity_statement' ν ρ R χ)
    (hRows : Need.centralgraphv4_rows PF) :
    uc8_centralODE_statement'' PF ρ R χ := by
  intro hν23 hν1 hρ hpν hR hχ
  have hν12 : 1 / 2 ≤ ν := by linarith
  have hν0 : 0 < ν := by linarith
  obtain ⟨Nrow, βrow, hβrow_min, hstat, heig, hmov, hprof⟩ := hRows hν23 hν1
  obtain ⟨βcut, hβcut1, hcut_all⟩ := hCutId hν12 hν1 hρ hR hχ
  obtain ⟨βst, hst⟩ := steady_profile_family canonColdFamily
  obtain ⟨βsc, hβsc1, hsc⟩ := ref_profile_scales hν12 hν1
  let Nout : PosPoly := (Nrow.mul Nrow).smulPos 4 (by norm_num) |>.add Nrow
  let βstar : ℝ := max (max βrow βcut) (max βst βsc)
  refine ⟨Nout, βstar, le_trans hβrow_min (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro F₀ T₀ F T τmax y s₀ S hCtx hβall hH3 s hs hβ
  have hβ_row_all : ∀ t ∈ Icc s₀ S, βrow ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (hβall t ht)
  have hβ_cut_all : ∀ t ∈ Icc s₀ S, βcut ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (hβall t ht)
  have hβ_st_all : ∀ t ∈ Icc s₀ S, βst ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (hβall t ht)
  have hβ_sc_all : ∀ t ∈ Icc s₀ S, βsc ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (hβall t ht)
  have hs_cc : s ∈ Icc s₀ S := Ioo_subset_Icc_self hs
  obtain ⟨hpsi_phi, hgam_bd, hgam_id, hpsidot⟩ := hstat (y.β s) hβ (hβ_row_all s hs_cc)
  have ha0 : 0 < refA ν (y.β s) := by linarith [(hsc (y.β s) (hβ_sc_all s hs_cc)).1]
  have hNrow_nn : 0 ≤ Nrow.eval (refA ν (y.β s)) := Nrow.eval_nonneg ha0.le
  have hNrow_le : Nrow.eval (refA ν (y.β s)) ≤ Nout.eval (refA ν (y.β s)) := by
    simp only [Nout, PosPoly.eval_add, PosPoly.eval_smulPos, PosPoly.eval_mul]
    have h0 : 0 ≤ 3 * (Nrow.eval (refA ν (y.β s)) * Nrow.eval (refA ν (y.β s))) := by positivity
    linarith
  have h3Nrow2_le : 3 * (Nrow.eval (refA ν (y.β s)) * Nrow.eval (refA ν (y.β s))) ≤
      Nout.eval (refA ν (y.β s)) := by
    simp only [Nout, PosPoly.eval_add, PosPoly.eval_smulPos, PosPoly.eval_mul]
    have hsq0 : 0 ≤ Nrow.eval (refA ν (y.β s)) * Nrow.eval (refA ν (y.β s)) := mul_self_nonneg _
    linarith
  -- Compact `[β₁, β₂]` range of `y.β` on `[s₀, S]`
  obtain ⟨t_min, ht_min, hβ_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hCtx.s₀_lt_s₁.le) hCtx.cont_β
  obtain ⟨t_max, ht_max, hβ_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hCtx.s₀_lt_s₁.le) hCtx.cont_β
  have hβ_sub : ∀ t ∈ Icc s₀ S, y.β t ∈ Icc (y.β t_min) (y.β t_max) := fun t ht => ⟨hβ_min ht, hβ_max ht⟩
  obtain ⟨_, Mprof, hMprof0, hMprof_bd⟩ := hprof (y.β t_min) (y.β t_max) (hβ_row_all t_min ht_min) (hβ_max ht_min)
  obtain ⟨haug_mem, hphi_mem, hRu_mem, hRv_mem⟩ :=
    centralODE_aug_memLp PF hν0 hχ hCtx hs_cc hβ ha0
      (hst (y.β s) (hβ_st_all s hs_cc) ν ⟨hν12, hν1.le⟩)
      hMprof0 (fun x hx => hMprof_bd (y.β s) (hβ_sub s hs_cc) x hx)
  -- Parts 1–4
  refine ⟨hgam_id, hgam_bd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNrow_le
    (hsc (y.β s) (hβ_sc_all s hs_cc)).2.2.2.2.2.2.2.2.2.2.1.le)
    (by linarith [(hsc (y.β s) (hβ_sc_all s hs_cc)).2.2.2.2.1])), ?_, ?_, ?_⟩
  · obtain ⟨ψdA, hψdA_n, hψdA_eq⟩ := hpsidot .amp (by simp [centralModes])
    obtain ⟨ψdW, hψdW_n, hψdW_eq⟩ := hpsidot .weak (by simp [centralModes])
    obtain ⟨_, hφW_n, hφW_eq⟩ := hpsi_phi .weak (by simp [centralModes])
    obtain ⟨_, hφA_n, hφA_eq⟩ := hpsi_phi .amp (by simp [centralModes])
    have b1 : |psiDotFn PF (y.β s) .amp ((PF.five (y.β s) hβ).phiU .weak) ((PF.five (y.β s) hβ).phiV .weak)| ≤
        Nrow.eval (refA ν (y.β s)) * Nrow.eval (refA ν (y.β s)) := by
      rw [hψdA_eq, hφW_eq]
      exact (centralODE_bounds ψdA _ (0 : H2Space (refA ν (y.β s))) hψdA_n hφW_n).1
    have b2 : |psiDotFn PF (y.β s) .weak ((PF.five (y.β s) hβ).phiU .weak) ((PF.five (y.β s) hβ).phiV .weak)| ≤
        Nrow.eval (refA ν (y.β s)) * Nrow.eval (refA ν (y.β s)) := by
      rw [hψdW_eq, hφW_eq]
      exact (centralODE_bounds ψdW _ (0 : H2Space (refA ν (y.β s))) hψdW_n hφW_n).1
    have b3 : |psiDotFn PF (y.β s) .weak ((PF.five (y.β s) hβ).phiU .amp) ((PF.five (y.β s) hβ).phiV .amp)| ≤
        Nrow.eval (refA ν (y.β s)) * Nrow.eval (refA ν (y.β s)) := by
      rw [hψdW_eq, hφA_eq]
      exact (centralODE_bounds ψdW _ (0 : H2Space (refA ν (y.β s))) hψdW_n hφA_n).1
    linarith
  · intro i hi
    obtain ⟨ψdi, hψdi_n, hψdi_eq⟩ := hpsidot i hi
    rw [hψdi_eq]
    have h1 := (centralODE_bounds ψdi (0 : H2Space (refA ν (y.β s)))
      (R10.toLpOU (refA ν (y.β s)) (fun x => ((y.state s).remRu PF ρ χ F T hβ x : ℂ)),
       R10.toLpOU (refA ν (y.β s)) (fun x => ((y.state s).remRv PF ρ χ F T hβ x : ℂ)))
      hψdi_n (by simpa [norm_zero] using hNrow_nn)).2
    exact h1.trans ((mul_le_mul_of_nonneg_left (norm_pair_toLpOU_le_x2Norm hRu_mem hRv_mem) hNrow_nn).trans
      (mul_le_mul_of_nonneg_right hNrow_le (x2Norm_nonneg _ _ _)))
  · -- Part 5: Exact ODE `(uc8:qODE)`
    intro i hi
    have hcut_eq := hcut_all F₀ T₀ F T τmax y s₀ S hCtx hβ_cut_all
    obtain ⟨_, _, hderiv_rule, _⟩ := hmov s₀ S y.β hCtx.s₀_lt_s₁ hCtx.cont_β hβ_row_all
    let δ : ℝ := min (s - s₀) (S - s) / 2
    have hδ0 : 0 < δ := by simp only [δ]; positivity [sub_pos.mpr hs.1, sub_pos.mpr hs.2]
    have hsub_oo : Icc (s - δ) (s + δ) ⊆ Ioo s₀ S := fun t ht => by
      have h1 : δ ≤ (s - s₀) / 2 := by simp only [δ]; linarith [min_le_left (s - s₀) (S - s)]
      have h2 : δ ≤ (S - s) / 2 := by simp only [δ]; linarith [min_le_right (s - s₀) (S - s)]
      exact ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
    let u : ℝ → ℝ → ℝ := fun t x => (y.state t).augUu ν ρ χ F x
    let v : ℝ → ℝ → ℝ := fun t x => (y.state t).augUv ν ρ χ T x
    let du : ℝ → ℝ → ℝ := fun t x =>
      linOpPtU ν (y.β t) (u t) (v t) x + (y.state t).eps ν ρ * u t x +
        y.sourceGU_u' ν ρ χ F T (Icc s₀ S) t x
    let dv : ℝ → ℝ → ℝ := fun t x =>
      linOpPtV ν (y.β t) (u t) (v t) x + (y.state t).eps ν ρ * v t x +
        y.sourceGU_v' ν ρ χ F T (Icc s₀ S) t x
    have hmeas_uv : ∀ t ∈ Icc (s - δ) (s + δ), Measurable (u t) ∧ Measurable (v t) := by
      intro t ht
      have ht_cc : t ∈ Icc s₀ S := Ioo_subset_Icc_self (hsub_oo ht)
      have hτ := hCtx.τ_mem t ht_cc
      have hF_m : Measurable (F (y.τ t)) :=
        (hCtx.sol.cont_F.comp_continuous (continuous_const.prodMk continuous_id)
          (fun x => ⟨hτ, mem_univ _⟩)).measurable
      have hT_m : Measurable (T (y.τ t)) :=
        (hCtx.sol.cont_T.comp_continuous (continuous_const.prodMk continuous_id)
          (fun x => ⟨hτ, mem_univ _⟩)).measurable
      have hSP := hst (y.β t) (hβ_st_all t ht_cc) ν ⟨hν12, hν1.le⟩
      have hf_m : Measurable (profF ν (y.β t)) :=
        (continuous_iff_continuousAt.mpr fun x => (steady_even hSP hν0 x).1.continuousAt).measurable
      have hw_m : Measurable (profW ν (y.β t)) :=
        (continuous_iff_continuousAt.mpr fun x => (steady_even hSP hν0 x).2.2.1.continuousAt).measurable
      have hFaU_m : Measurable (refFaU ν (y.β t)) := by
        unfold refFaU
        exact (measurable_id.mul (continuous_iff_continuousAt.mpr fun x =>
          (steady_even hSP hν0 x).2.1.continuousAt).measurable).neg
      have hFaV_m : Measurable (refFaV ν (y.β t)) := by
        unfold refFaV
        exact ((measurable_id.mul (continuous_iff_continuousAt.mpr fun x =>
          (steady_even hSP hν0 x).2.2.2.1.continuousAt).measurable).neg).sub_const 2
      have hχ_m : Measurable (fun x => χ ((y.state t).lam ρ * x)) :=
        (hχ.1.continuous.comp (continuous_const.mul continuous_id)).measurable
      constructor
      · unfold u ChartState.augUu ChartState.cutVu ChartState.rawZu
        exact (hχ_m.mul (((hF_m.comp (measurable_const.mul measurable_id)).const_mul _).sub hf_m)).add
          (hFaU_m.const_mul _)
      · unfold v ChartState.augUv ChartState.cutVv ChartState.rawZv
        exact (hχ_m.mul (((((hT_m.comp (measurable_const.mul measurable_id)).sub_const _).const_mul _).sub hw_m).add_const _)).add
          (hFaV_m.const_mul _)
    -- Measurability of `du s, dv s` as pointwise limits of difference quotients!
    have hmeas_duv : Measurable (du s) ∧ Measurable (dv s) := by
      have hseq : Tendsto (fun n : ℕ => δ / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ).congr'
            (Eventually.of_forall fun n => by ring) |>.trans (by rw [mul_zero]),
          Eventually.of_forall fun n => by simp only [mem_compl_iff, mem_singleton_iff]; positivity⟩
      have hs_mem : s ∈ Icc (s - δ) (s + δ) := ⟨by linarith, by linarith⟩
      have hmem_n : ∀ n : ℕ, s + δ / ((n : ℝ) + 1) ∈ Icc (s - δ) (s + δ) := fun n => by
        have hpos : 0 < δ / ((n : ℝ) + 1) := by positivity
        have hle : δ / ((n : ℝ) + 1) ≤ δ := div_le_self hδ0.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
        exact ⟨by linarith, by linarith⟩
      constructor
      · refine measurable_of_tendsto_metrizable
          (f := fun (n : ℕ) x => (δ / ((n : ℝ) + 1))⁻¹ * (u (s + δ / ((n : ℝ) + 1)) x - u s x))
          (fun n => ((hmeas_uv _ (hmem_n n)).1.sub (hmeas_uv s hs_mem).1).const_mul _)
          (tendsto_pi_nhds.mpr fun x => ?_)
        have h1 : Tendsto (fun n : ℕ => (δ / ((n : ℝ) + 1))⁻¹ * (u (s + δ / ((n : ℝ) + 1)) x - u s x))
            atTop (𝓝 (du s x)) :=
          (((hcut_eq s hs x).1.tendsto_slope_zero).comp hseq).congr
            (fun n => by simp only [Function.comp_apply, smul_eq_mul]; rfl)
        exact h1
      · refine measurable_of_tendsto_metrizable
          (f := fun (n : ℕ) x => (δ / ((n : ℝ) + 1))⁻¹ * (v (s + δ / ((n : ℝ) + 1)) x - v s x))
          (fun n => ((hmeas_uv _ (hmem_n n)).2.sub (hmeas_uv s hs_mem).2).const_mul _)
          (tendsto_pi_nhds.mpr fun x => ?_)
        have h1 : Tendsto (fun n : ℕ => (δ / ((n : ℝ) + 1))⁻¹ * (v (s + δ / ((n : ℝ) + 1)) x - v s x))
            atTop (𝓝 (dv s x)) :=
          (((hcut_eq s hs x).2.tendsto_slope_zero).comp hseq).congr
            (fun n => by simp only [Function.comp_apply, smul_eq_mul]; rfl)
        exact h1
    have henv : ∃ (M : ℝ) (k : ℕ), ∀ t ∈ Icc (s - δ) (s + δ), ∀ x ≥ 0,
        |u t x| + |v t x| + |du t x| + |dv t x| ≤ M * (1 + x) ^ k :=
      centralODE_uniform_env hν12 hν1 hρ hR hχ hCtx hδ0 hsub_oo
        (fun t ht => hst (y.β t) (hβ_st_all t ht) ν ⟨hν12, hν1.le⟩)
        (fun t ht => hsc (y.β t) (hβ_sc_all t ht))
        hMprof0 (fun t ht x hx => (hMprof_bd (y.β t) (hβ_sub t ht) x hx).1)
    -- Apply the moving-row product rule from `Need.centralgraphv4_rows`!
    have hβ_deriv : HasDerivAt y.β (y.β s * (y.state s).speedE ν ρ) s := by
      simpa [mul_comm] using hCtx.hasDerivAt_β hs
    have hraw_deriv := hderiv_rule s ((y.state s).speedE ν ρ) δ u v du dv hs hδ0 hsub_oo hβ_deriv
      hmeas_uv hmeas_duv.1 hmeas_duv.2 (fun t ht x _ => hcut_eq t (hsub_oo ht) x) henv hβ i hi
    -- Now split `ψ_i(du s, dv s) = λ_i ψ_i(u s, v s) + ε ψ_i(u s, v s) + ψ_i(𝒢_U')`
    -- and expand `ψ̇_i(u s, v s) = ∑_{i' ∈ central} q_{i'} ψ̇_i(φ_{i'}) + ψ̇_i(R)`!
    have hcut_even_c2 := centralODE_cut_even_c2 hν0 hR hχ hCtx hs
      (hst (y.β s) (hβ_st_all s hs_cc) ν ⟨hν12, hν1.le⟩)
    obtain ⟨hL_memU, hL_memV, hL_eig⟩ := heig (y.β s) hβ (hβ_row_all s hs_cc)
      ((y.state s).cutVu ν ρ χ F) ((y.state s).cutVv ν ρ χ T) (y.state s).b
      hcut_even_c2.1 hcut_even_c2.2.1 hcut_even_c2.2.2.1 hcut_even_c2.2.2.2.1
      hcut_even_c2.2.2.2.2.1 hcut_even_c2.2.2.2.2.2
    change MemLp (fun x => (linOpPtU ν (y.β s) (u s) (v s) x : ℂ)) 2 (ouMeasure (refA ν (y.β s))) at hL_memU
    change MemLp (fun x => (linOpPtV ν (y.β s) (u s) (v s) x : ℂ)) 2 (ouMeasure (refA ν (y.β s))) at hL_memV
    change ∀ i ∈ centralModes, (PF.five (y.β s) hβ).psiFn i (linOpPtU ν (y.β s) (u s) (v s))
      (linOpPtV ν (y.β s) (u s) (v s)) = (PF.five (y.β s) hβ).eig i * (PF.five (y.β s) hβ).psiFn i (u s) (v s) at hL_eig
    obtain ⟨Menv, kenv, hMenv⟩ := henv
    have hs_mem_δ : s ∈ Icc (s - δ) (s + δ) := ⟨by linarith, by linarith⟩
    have hMenv0 : 0 ≤ Menv := by
      have h0 := hMenv s hs_mem_δ 0 le_rfl
      simp only [add_zero, one_pow, mul_one] at h0
      linarith [abs_nonneg (u s 0), abs_nonneg (v s 0), abs_nonneg (du s 0), abs_nonneg (dv s 0)]
    have hdu_mem : MemLp (fun x => (du s x : ℂ)) 2 (ouMeasure (refA ν (y.β s))) :=
      memLp_of_poly_bound (M := Menv) (k := kenv) ha0 hMenv0 hmeas_duv.1 fun x hx => by
        have hx' := hMenv s hs_mem_δ x hx
        linarith [abs_nonneg (u s x), abs_nonneg (v s x), abs_nonneg (dv s x)]
    have hdv_mem : MemLp (fun x => (dv s x : ℂ)) 2 (ouMeasure (refA ν (y.β s))) :=
      memLp_of_poly_bound (M := Menv) (k := kenv) ha0 hMenv0 hmeas_duv.2 fun x hx => by
        have hx' := hMenv s hs_mem_δ x hx
        linarith [abs_nonneg (u s x), abs_nonneg (v s x), abs_nonneg (du s x)]
    have hGu_mem : MemLp (fun x => (y.sourceGU_u' ν ρ χ F T (Icc s₀ S) s x : ℂ)) 2 (ouMeasure (refA ν (y.β s))) := by
      have heq : (fun x => (y.sourceGU_u' ν ρ χ F T (Icc s₀ S) s x : ℂ)) =
          fun x => (du s x : ℂ) - (linOpPtU ν (y.β s) (u s) (v s) x : ℂ) -
            (((y.state s).eps ν ρ : ℝ) : ℂ) * (u s x : ℂ) := by
        funext x; simp only [du]; push_cast; ring
      rw [heq]
      exact (hdu_mem.sub hL_memU).sub (haug_mem.1.const_mul _)
    have hGv_mem : MemLp (fun x => (y.sourceGU_v' ν ρ χ F T (Icc s₀ S) s x : ℂ)) 2 (ouMeasure (refA ν (y.β s))) := by
      have heq : (fun x => (y.sourceGU_v' ν ρ χ F T (Icc s₀ S) s x : ℂ)) =
          fun x => (dv s x : ℂ) - (linOpPtV ν (y.β s) (u s) (v s) x : ℂ) -
            (((y.state s).eps ν ρ : ℝ) : ℂ) * (v s x : ℂ) := by
        funext x; simp only [dv]; push_cast; ring
      rw [heq]
      exact (hdv_mem.sub hL_memV).sub (haug_mem.2.const_mul _)
    have hpsi_du : (PF.five (y.β s) hβ).psiFn i (du s) (dv s) =
        ((PF.five (y.β s) hβ).eig i + (y.state s).eps ν ρ) * (y.state s).modeQ PF ρ χ F T hβ i +
          (PF.five (y.β s) hβ).psiFn i (y.sourceGU_u' ν ρ χ F T (Icc s₀ S) s)
            (y.sourceGU_v' ν ρ χ F T (Icc s₀ S) s) := by
      have hεu : MemLp (fun x => (((y.state s).eps ν ρ * u s x : ℝ) : ℂ)) 2 (ouMeasure (refA ν (y.β s))) := by
        simpa only [Complex.ofReal_mul] using haug_mem.1.const_mul (((y.state s).eps ν ρ : ℝ) : ℂ)
      have hεv : MemLp (fun x => (((y.state s).eps ν ρ * v s x : ℝ) : ℂ)) 2 (ouMeasure (refA ν (y.β s))) := by
        simpa only [Complex.ofReal_mul] using haug_mem.2.const_mul (((y.state s).eps ν ρ : ℝ) : ℂ)
      have hLεu : MemLp (fun x => ((linOpPtU ν (y.β s) (u s) (v s) x + (y.state s).eps ν ρ * u s x : ℝ) : ℂ))
          2 (ouMeasure (refA ν (y.β s))) := by
        convert hL_memU.add hεu using 1; ext x; simp [Pi.add_apply]
      have hLεv : MemLp (fun x => ((linOpPtV ν (y.β s) (u s) (v s) x + (y.state s).eps ν ρ * v s x : ℝ) : ℂ))
          2 (ouMeasure (refA ν (y.β s))) := by
        convert hL_memV.add hεv using 1; ext x; simp [Pi.add_apply]
      show (PF.five (y.β s) hβ).psiFn i
          (fun x => (linOpPtU ν (y.β s) (u s) (v s) x + (y.state s).eps ν ρ * u s x) +
            y.sourceGU_u' ν ρ χ F T (Icc s₀ S) s x)
          (fun x => (linOpPtV ν (y.β s) (u s) (v s) x + (y.state s).eps ν ρ * v s x) +
            y.sourceGU_v' ν ρ χ F T (Icc s₀ S) s x) = _
      rw [psiFn_add _ i hLεu hLεv hGu_mem hGv_mem, psiFn_add _ i hL_memU hL_memV hεu hεv,
        psiFn_smul _ i _ haug_mem.1 haug_mem.2, hL_eig i hi]
      unfold ChartState.modeQ u v; dsimp only [ChartTraj.state]; ring
    have hpsidot_u : psiDotFn PF (y.β s) i (u s) (v s) =
        (∑ i' ∈ centralModes, (y.state s).modeQ PF ρ χ F T hβ i' *
          psiDotFn PF (y.β s) i ((PF.five (y.β s) hβ).phiU i') ((PF.five (y.β s) hβ).phiV i')) +
          psiDotFn PF (y.β s) i ((y.state s).remRu PF ρ χ F T hβ) ((y.state s).remRv PF ρ χ F T hβ) := by
      obtain ⟨ψdi, _, hψdi_eq⟩ := hpsidot i hi
      have hdecU : u s = fun x =>
          ((y.state s).modeQ PF ρ χ F T hβ .weak * (PF.five (y.β s) hβ).phiU .weak x +
           (y.state s).modeQ PF ρ χ F T hβ .amp * (PF.five (y.β s) hβ).phiU .amp x) +
          (y.state s).remRu PF ρ χ F T hβ x := by
        funext x; unfold u ChartState.remRu; dsimp only [ChartTraj.state]; ring
      have hdecV : v s = fun x =>
          ((y.state s).modeQ PF ρ χ F T hβ .weak * (PF.five (y.β s) hβ).phiV .weak x +
           (y.state s).modeQ PF ρ χ F T hβ .amp * (PF.five (y.β s) hβ).phiV .amp x) +
          (y.state s).remRv PF ρ χ F T hβ x := by
        funext x; unfold v ChartState.remRv; dsimp only [ChartTraj.state]; ring
      have hmwU := (hphi_mem .weak (by simp [centralModes])).1
      have hmwV := (hphi_mem .weak (by simp [centralModes])).2
      have hmaU := (hphi_mem .amp (by simp [centralModes])).1
      have hmaV := (hphi_mem .amp (by simp [centralModes])).2
      have hqwU : MemLp (fun x => (((y.state s).modeQ PF ρ χ F T hβ .weak * (PF.five (y.β s) hβ).phiU .weak x : ℝ) : ℂ))
          2 (ouMeasure (refA ν (y.β s))) := by simpa only [Complex.ofReal_mul] using hmwU.const_mul _
      have hqwV : MemLp (fun x => (((y.state s).modeQ PF ρ χ F T hβ .weak * (PF.five (y.β s) hβ).phiV .weak x : ℝ) : ℂ))
          2 (ouMeasure (refA ν (y.β s))) := by simpa only [Complex.ofReal_mul] using hmwV.const_mul _
      have hqaU : MemLp (fun x => (((y.state s).modeQ PF ρ χ F T hβ .amp * (PF.five (y.β s) hβ).phiU .amp x : ℝ) : ℂ))
          2 (ouMeasure (refA ν (y.β s))) := by simpa only [Complex.ofReal_mul] using hmaU.const_mul _
      have hqaV : MemLp (fun x => (((y.state s).modeQ PF ρ χ F T hβ .amp * (PF.five (y.β s) hβ).phiV .amp x : ℝ) : ℂ))
          2 (ouMeasure (refA ν (y.β s))) := by simpa only [Complex.ofReal_mul] using hmaV.const_mul _
      have hsumU : MemLp (fun x => (((y.state s).modeQ PF ρ χ F T hβ .weak * (PF.five (y.β s) hβ).phiU .weak x +
          (y.state s).modeQ PF ρ χ F T hβ .amp * (PF.five (y.β s) hβ).phiU .amp x : ℝ) : ℂ)) 2 (ouMeasure (refA ν (y.β s))) := by
        convert hqwU.add hqaU using 1; ext x; simp [Pi.add_apply]
      have hsumV : MemLp (fun x => (((y.state s).modeQ PF ρ χ F T hβ .weak * (PF.five (y.β s) hβ).phiV .weak x +
          (y.state s).modeQ PF ρ χ F T hβ .amp * (PF.five (y.β s) hβ).phiV .amp x : ℝ) : ℂ)) 2 (ouMeasure (refA ν (y.β s))) := by
        convert hqwV.add hqaV using 1; ext x; simp [Pi.add_apply]
      rw [hψdi_eq, hdecU, hdecV, toLpOU_add hsumU hRu_mem, toLpOU_add hsumV hRv_mem,
        toLpOU_add hqwU hqaU, toLpOU_add hqwV hqaV,
        toLpOU_smul _ hmwU, toLpOU_smul _ hmwV, toLpOU_smul _ hmaU, toLpOU_smul _ hmaV,
        ← Prod.mk_add_mk, ← Prod.mk_add_mk, ← Prod.smul_mk, ← Prod.smul_mk]
      have hrsmul : ∀ (r : ℝ) (z : H2Space (refA ν (y.β s))), (r : ℂ) • z = r • z := fun _ _ => rfl
      rw [hrsmul, hrsmul, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      rw [← hψdi_eq, ← hψdi_eq, ← hψdi_eq]
      have hpair : ∑ i' ∈ centralModes, (y.state s).modeQ PF ρ χ F T hβ i' *
            psiDotFn PF (y.β s) i ((PF.five (y.β s) hβ).phiU i') ((PF.five (y.β s) hβ).phiV i') =
          (y.state s).modeQ PF ρ χ F T hβ .weak *
            psiDotFn PF (y.β s) i ((PF.five (y.β s) hβ).phiU .weak) ((PF.five (y.β s) hβ).phiV .weak) +
          (y.state s).modeQ PF ρ χ F T hβ .amp *
            psiDotFn PF (y.β s) i ((PF.five (y.β s) hβ).phiU .amp) ((PF.five (y.β s) hβ).phiV .amp) := by
        unfold centralModes; rw [Finset.sum_pair (by decide)]
      rw [hpair]
    refine hraw_deriv.congr_deriv ?_
    rw [hpsi_du, hpsidot_u]
    unfold uc8ForcingCentral
    simp only [hβ, ↓reduceDIte]
    ring

end CentralODE

end ThermoBlowup.Dyn.VIIB
