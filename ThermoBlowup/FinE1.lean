/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# Round 12 Track E — File 1: Static profile asymptotics and joint `C¹` regularity

Provides the static Part III / Part V profile ingredients needed for Corollary `evo:terminal`
(`Need.TerminalInputs`):

1. `hasFDerivAt_of_partial_cont` and `profW_comp_hasFDerivAt`: joint Fréchet differentiability
   of `(s, z) ↦ profW ν (y.β s) z` for `z > 0`, matching `FlatHyp.href` in `HotFlatComparison.lean`.
2. `profW_sharp_hot_asymp`: uniform sharp hot thermal profile expansion
   `profW ν β x = 2 log P + log (ν / 2) - 2 log x + o(1)` as `β → ∞`, uniformly on `x ≥ 2`
   (from `RelFinal.ext_relative`, `Moments.asm_scale`, and integrating `HotFuelFamily.hot_fuel_profile_family`).
3. `static_profile_scales`, `tendsto_refP_div_beta_a`, `tendsto_refA_div_two_log`,
   `refA_monotoneOn`: packaged profile scale bounds, `|2 log P - calW β| ≤ 5`, `w₀(x) - calW β ≤ 5`,
   global fuel envelope, monotonicity of `refA ν`, and asymptotic ratios `P / (β a) → 1`,
   `a / (2 log β) → 1`.
-/
import ThermoBlowup.DynV3
import ThermoBlowup.RelFinal
import ThermoBlowup.GlobalProfileBounds

open Real Set Filter Topology MeasureTheory
open ThermoBlowup ThermoBlowup.Dyn

namespace ThermoBlowup.Dyn.Final.E

/-! ### 1. Joint Fréchet differentiability of `(β, x) ↦ profW ν β x` -/

/-- Two-variable differentiability from partial derivatives: if `f(·, b)` has derivative `fx` at `a`,
`f(t, ·)` has derivative `fy(t, y)` near `(a, b)`, and `fy` is continuous at `(a, b)`, then `f` has
Fréchet derivative `fx • fst + fy(a, b) • snd` at `(a, b)`. -/
lemma hasFDerivAt_of_partial_cont {f fy : ℝ × ℝ → ℝ} {a b fx : ℝ}
    (h1 : HasDerivAt (fun t => f (t, b)) fx a)
    (h2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (a, b), HasDerivAt (fun y => f (p.1, y)) (fy p) p.2)
    (hfy : ContinuousAt fy (a, b)) :
    HasFDerivAt f
      (fx • ContinuousLinearMap.fst ℝ ℝ ℝ + fy (a, b) • ContinuousLinearMap.snd ℝ ℝ ℝ) (a, b) := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hc2 : 0 < c / 2 := half_pos hc
  -- Extract a box radius `δ₁ > 0` where `h2` holds and `|fy p - fy (a, b)| ≤ c / 2`
  have h2' : ∀ᶠ p : ℝ × ℝ in 𝓝 (a, b),
      HasDerivAt (fun y => f (p.1, y)) (fy p) p.2 ∧ |fy p - fy (a, b)| ≤ c / 2 := by
    have hcont_ev : ∀ᶠ p : ℝ × ℝ in 𝓝 (a, b), dist (fy p) (fy (a, b)) < c / 2 :=
      hfy.eventually (Metric.ball_mem_nhds (fy (a, b)) hc2)
    filter_upwards [h2, hcont_ev] with p hp1 hp2
    exact ⟨hp1, by rw [Real.dist_eq] at hp2; exact hp2.le⟩
  obtain ⟨δ₁, hδ₁, hbox⟩ := Metric.eventually_nhds_iff.mp h2'
  -- Extract `δ₂ > 0` from `h1`
  have h1' := Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO_nhds_zero.mp h1) hc2
  obtain ⟨δ₂, hδ₂, h1box⟩ := Metric.eventually_nhds_iff.mp h1'
  rw [Metric.eventually_nhds_iff]
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun v hv => ?_⟩
  simp only [dist_zero_right] at hv
  have hv1 : ‖v.1‖ < δ₁ := (norm_fst_le v).trans_lt (hv.trans_le (min_le_left _ _))
  have hv2 : ‖v.2‖ < δ₁ := (norm_snd_le v).trans_lt (hv.trans_le (min_le_left _ _))
  have hv1' : dist v.1 0 < δ₂ := by
    rw [dist_zero_right]; exact (norm_fst_le v).trans_lt (hv.trans_le (min_le_right _ _))
  have hterm1 : |f (a + v.1, b) - f (a, b) - fx * v.1| ≤ (c / 2) * |v.1| := by
    have h := h1box hv1'
    simpa [Real.norm_eq_abs, smul_eq_mul, mul_comm] using h
  -- Mean value theorem in the second variable at fixed `a + v.1`
  have hterm2 : |f (a + v.1, b + v.2) - f (a + v.1, b) - fy (a, b) * v.2| ≤ (c / 2) * |v.2| := by
    let g : ℝ → ℝ := fun y => f (a + v.1, y) - fy (a, b) * y
    have hgd : ∀ y ∈ uIcc b (b + v.2), HasDerivAt g (fy (a + v.1, y) - fy (a, b)) y ∧
        |fy (a + v.1, y) - fy (a, b)| ≤ c / 2 := by
      intro y hy
      have hy_dist : |y - b| < δ₁ := by
        rcases le_total 0 v.2 with hv2nn | hv2np
        · rw [uIcc_of_le (by linarith)] at hy
          rw [abs_of_nonneg (by linarith [hy.1])]
          have : v.2 < δ₁ := by simpa [Real.norm_eq_abs, abs_of_nonneg hv2nn] using hv2
          linarith [hy.2]
        · rw [uIcc_of_ge (by linarith)] at hy
          rw [abs_of_nonpos (by linarith [hy.2])]
          have : -v.2 < δ₁ := by simpa [Real.norm_eq_abs, abs_of_nonpos hv2np] using hv2
          linarith [hy.1]
      have hdist : dist (a + v.1, y) (a, b) < δ₁ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, add_sub_cancel_left]
        exact max_lt (by simpa [Real.norm_eq_abs] using hv1) hy_dist
      obtain ⟨hd, hbd⟩ := hbox hdist
      exact ⟨hd.sub ((hasDerivAt_id y).const_mul (fy (a, b)) |>.congr_deriv (mul_one _)), hbd⟩
    have hmv : ‖g (b + v.2) - g b‖ ≤ (c / 2) * ‖(b + v.2) - b‖ := by
      refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := uIcc b (b + v.2))
        (f' := fun y => fy (a + v.1, y) - fy (a, b))
        (fun y hy => (hgd y hy).1.hasDerivWithinAt)
        (fun y hy => by rw [Real.norm_eq_abs]; exact (hgd y hy).2)
        (convex_uIcc b (b + v.2)) left_mem_uIcc right_mem_uIcc
    have heq : g (b + v.2) - g b = f (a + v.1, b + v.2) - f (a + v.1, b) - fy (a, b) * v.2 := by
      dsimp only [g]; ring
    rw [heq, add_sub_cancel_left, Real.norm_eq_abs, Real.norm_eq_abs] at hmv
    exact hmv
  have hlin : (fx • ContinuousLinearMap.fst ℝ ℝ ℝ + fy (a, b) • ContinuousLinearMap.snd ℝ ℝ ℝ) v =
      fx * v.1 + fy (a, b) * v.2 := by
    simp [smul_eq_mul]
  rw [hlin, Real.norm_eq_abs]
  have hsplit : f ((a, b) + v) - f (a, b) - (fx * v.1 + fy (a, b) * v.2) =
      (f (a + v.1, b) - f (a, b) - fx * v.1) +
      (f (a + v.1, b + v.2) - f (a + v.1, b) - fy (a, b) * v.2) := by
    change f (a + v.1, b + v.2) - f (a, b) - (fx * v.1 + fy (a, b) * v.2) = _
    ring
  rw [hsplit]
  have h1n : |v.1| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_fst_le v
  have h2n : |v.2| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_snd_le v
  calc |(f (a + v.1, b) - f (a, b) - fx * v.1) +
        (f (a + v.1, b + v.2) - f (a + v.1, b) - fy (a, b) * v.2)|
      ≤ |f (a + v.1, b) - f (a, b) - fx * v.1| +
        |f (a + v.1, b + v.2) - f (a + v.1, b) - fy (a, b) * v.2| := abs_add_le _ _
    _ ≤ (c / 2) * |v.1| + (c / 2) * |v.2| := add_le_add hterm1 hterm2
    _ ≤ (c / 2) * ‖v‖ + (c / 2) * ‖v‖ :=
        add_le_add (mul_le_mul_of_nonneg_left h1n hc2.le) (mul_le_mul_of_nonneg_left h2n hc2.le)
    _ = c * ‖v‖ := by ring

/-- Joint Fréchet differentiability of `(β, x) ↦ profW ν β x` on `(β₁, ∞) × (0, ∞)`. -/
theorem profW_hasFDerivAt_open :
    ∃ β₁ : ℝ, 1 < β₁ ∧ ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ β > β₁, ∀ x > (0 : ℝ),
      HasFDerivAt (fun p : ℝ × ℝ => profW ν p.1 p.2)
        ((deriv (fun β' => profW ν β' x) β) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (profW' ν β x) • ContinuousLinearMap.snd ℝ ℝ ℝ) (β, x) := by
  obtain ⟨βJ, hβJ, hJ⟩ := Dyn.V.refProfile_joint_continuous
  obtain ⟨βS, hβS, hS⟩ := Dyn.V.prof_physODE_and_smooth
  obtain ⟨βH, hH⟩ := profile_H6 canonColdFamily
  refine ⟨max (max βJ βS) βH, lt_of_lt_of_le hβJ ((le_max_left _ _).trans (le_max_left _ _)),
    fun ν hν β hβ x hx => ?_⟩
  have hβJ' : βJ < β := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hβ
  have hβS' : βS < β := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hβ
  have hβH' : βH < β := lt_of_le_of_lt (le_max_right _ _) hβ
  -- (1) Derivative in `β` at fixed `x > 0`
  have h1 : HasDerivAt (fun β' => profW ν β' x) (deriv (fun β' => profW ν β' x) β) β := by
    obtain ⟨wd, _, _, hwd, _⟩ := hH β hβH'.le ν hν x hx.le
    have heq : (fun β' => profW ν β' x) = fun β' => asmW canonK canonK' β' ν (mZero canonK canonK' β' ν) x := by
      funext β'; show asmW canonK canonK' β' ν (mZero canonK canonK' β' ν) |x| = _; rw [abs_of_pos hx]
    rw [heq]
    exact hwd.deriv ▸ hwd
  -- (2) Derivative in `x` near `(β, x)`
  have h2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (β, x),
      HasDerivAt (fun y => profW ν p.1 y) (profW' ν p.1 p.2) p.2 := by
    have hopen : IsOpen (Ioi βS ×ˢ Ioi (0 : ℝ)) := isOpen_Ioi.prod isOpen_Ioi
    filter_upwards [hopen.mem_nhds ⟨hβS', hx⟩] with p hp
    exact ((hS ν hν p.1 hp.1.le).1 p.2).2.2.1
  -- (3) Joint continuity of `profW'` at `(β, x)`
  have hcont : ContinuousAt (fun p : ℝ × ℝ => profW' ν p.1 p.2) (β, x) := by
    have hJc := (hJ ν hν (x + 1) (by linarith)).2.2.2.1
    have hnhds : Ici βJ ×ˢ Icc (0 : ℝ) (x + 1) ∈ 𝓝 (β, x) := by
      have hopen : IsOpen (Ioi βJ ×ˢ Ioo (0 : ℝ) (x + 1)) := isOpen_Ioi.prod isOpen_Ioo
      refine Filter.mem_of_superset (hopen.mem_nhds ⟨hβJ', ⟨hx, by linarith⟩⟩) ?_
      rintro ⟨b, y⟩ ⟨hb, hy1, hy2⟩
      exact ⟨le_of_lt (mem_Ioi.mp hb), ⟨le_of_lt hy1, le_of_lt hy2⟩⟩
    exact hJc.continuousAt hnhds
  exact hasFDerivAt_of_partial_cont h1 h2 hcont

/-- Along a trajectory `y.β` solving `β_s = β * e`, `(s, z) ↦ profW ν (y.β s) z` has Fréchet
derivative `(e * refSdotV ν (y.β s) z) • fst + (profW' ν (y.β s) z) • snd` for `y.β s > β₁`, `z > 0`. -/
theorem profW_comp_hasFDerivAt :
    ∃ β₁ : ℝ, 1 < β₁ ∧ ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ (βf : ℝ → ℝ) (s e z : ℝ),
      β₁ < βf s → 0 < z → HasDerivAt βf (βf s * e) s →
      HasFDerivAt (fun p : ℝ × ℝ => profW ν (βf p.1) p.2)
        ((e * refSdotV ν (βf s) z) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (profW' ν (βf s) z) • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, z) := by
  obtain ⟨β₁, hβ₁, hfd⟩ := profW_hasFDerivAt_open
  refine ⟨β₁, hβ₁, fun ν hν βf s e z hβ hz hdβ => ?_⟩
  have houter := hfd ν hν (βf s) hβ z hz
  have hinner : HasFDerivAt (fun p : ℝ × ℝ => (βf p.1, p.2))
      ((ContinuousLinearMap.inl ℝ ℝ ℝ).comp ((βf s * e) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
        (ContinuousLinearMap.inr ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) (s, z) := by
    have hf1 : HasFDerivAt (fun p : ℝ × ℝ => βf p.1)
        ((βf s * e) • ContinuousLinearMap.fst ℝ ℝ ℝ) (s, z) := by
      have h := hdβ.hasFDerivAt.comp (s, z) (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (s, z)))
      have heq : ContinuousLinearMap.toSpanSingleton ℝ (βf s * e) ∘L ContinuousLinearMap.fst ℝ ℝ ℝ =
          (βf s * e) • ContinuousLinearMap.fst ℝ ℝ ℝ := by
        apply ContinuousLinearMap.ext; intro p; simp [smul_eq_mul, mul_comm]
      rw [heq] at h
      exact h
    have hf2 : HasFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (s, z) :=
      hasFDerivAt_snd
    have hprod := hf1.prodMk hf2
    have heq : ((βf s * e) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ) =
        (ContinuousLinearMap.inl ℝ ℝ ℝ).comp ((βf s * e) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
        (ContinuousLinearMap.inr ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ℝ) := by
      apply ContinuousLinearMap.ext; intro p; ext <;> simp [smul_eq_mul]
    rw [heq] at hprod
    exact hprod
  have hcomp := houter.comp (s, z) hinner
  have heq : (deriv (fun β' => profW ν β' z) (βf s) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        profW' ν (βf s) z • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      ((ContinuousLinearMap.inl ℝ ℝ ℝ).comp ((βf s * e) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
        (ContinuousLinearMap.inr ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) =
      (e * refSdotV ν (βf s) z) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (profW' ν (βf s) z) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    apply ContinuousLinearMap.ext; intro p
    simp only [FunLike.coe_add, FunLike.coe_smul,
      ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, Pi.add_apply, Pi.smul_apply,
      Function.comp_apply, Prod.mk_add_mk, add_zero, zero_add, smul_eq_mul, refSdotV, refDot]
    ring
  rw [heq] at hcomp
  exact hcomp

/-! ### 2. Static profile scales and asymptotic ratios -/

/-- Packaged static profile scale bounds for `ν ∈ [1/2, 1]` and `β ≥ β_st`. -/
theorem static_profile_scales :
    ∃ (CG β_st : ℝ), 0 ≤ CG ∧ 2 ≤ β_st ∧
      ∀ β ≥ β_st, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
        50000 ≤ refA ν β ∧
        Real.log β ≤ refA ν β ∧
        refA ν β ≤ 3 * Real.log β ∧
        |refA ν β - 2 * Real.log β| ≤ Real.log (Real.log β) + 7 ∧
        |refP ν β - β * refA ν β| ≤ 4 * β ∧
        β ≤ refP ν β ∧
        refP ν β ≤ 2 * β * refA ν β ∧
        (10 : ℝ) ^ 8 ≤ refP ν β ∧
        |2 * Real.log (refP ν β) - calW β| ≤ 5 ∧
        (∀ x ≥ 0, profW ν β x - calW β ≤ 5) ∧
        (∀ x ≥ 0, 0 < profF ν β x ∧ profF ν β x ≤ 2 * β + CG * refA ν β + (1 + x)) ∧
        (0 < refMu ν β ∧
          refMu ν β ≤ 2 * refA ν β * √(2 * refA ν β / (π * ν)) * Real.exp (-(refA ν β / (2 * ν)))) ∧
        (∃ a', HasDerivAt (refA ν) a' β ∧ 9 / 5 ≤ β * a' ∧ β * a' ≤ 11 / 5) ∧
        (∃ P', HasDerivAt (refP ν) P' β ∧ |β * P'| ≤ 3 * refP ν β) := by
  obtain ⟨βC, hC⟩ := cold_facts canonColdFamily (Kc := 10) (by norm_num)
  obtain ⟨βS, hS⟩ := assembled_scales canonColdFamily
  obtain ⟨βM, hM⟩ := assembled_mu canonColdFamily
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨CG, hCG, βG, hG⟩ := global_profile_bounds canonColdFamily
  refine ⟨CG, max (max (max βC βS) (max βZ βG)) (max βM 100), hCG,
    (by norm_num : (2 : ℝ) ≤ 100).trans ((le_max_right _ _).trans (le_max_right _ _)),
    fun β hβ ν hν => ?_⟩
  have hβC : βC ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ((le_max_left _ _).trans hβ)
  have hβS : βS ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ((le_max_left _ _).trans hβ)
  have hβZ : βZ ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ((le_max_left _ _).trans hβ)
  have hβG : βG ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ((le_max_left _ _).trans hβ)
  have hβM : βM ≤ β := (le_max_left _ _).trans ((le_max_right _ _).trans hβ)
  have hβ100 : (100 : ℝ) ≤ β := (le_max_right _ _).trans ((le_max_right _ _).trans hβ)
  have hCF := hC β hβC ν hν
  obtain ⟨hy, hy0⟩ := hZ β hβZ ν hν
  obtain ⟨ha_2log, hP_ba, _⟩ := hS β hβS ν hν _ hy hy0
  have hmu_as := hM β hβM ν hν _ hy
  change |refA ν β - 2 * Real.log β| ≤ Real.log (Real.log β) + 7 at ha_2log
  change |refP ν β - β * refA ν β| ≤ 4 * β at hP_ba
  change |refMu ν β - refA ν β * √(2 * refA ν β / (π * ν)) * Real.exp (-(refA ν β / (2 * ν)))| ≤
      5 / refA ν β * (refA ν β * √(2 * refA ν β / (π * ν)) * Real.exp (-(refA ν β / (2 * ν)))) at hmu_as
  have hβpos : 0 < β := by linarith
  have ha50 : (50000 : ℝ) ≤ refA ν β := hCF.ha
  have hloga : Real.log β ≤ refA ν β := hCF.hloga
  have halog : refA ν β ≤ 3 * Real.log β := hCF.halog
  have hlogβ_pos : 0 < Real.log β := Real.log_pos (by linarith)
  have hPb8 : (10 : ℝ) ^ 8 ≤ refP ν β := hCF.hPb
  have hPpos : 0 < refP ν β := by linarith only [hPb8]
  -- `|2 log P - calW β| ≤ 5`: since `(1/2) β log β ≤ P ≤ 6 β log β`
  have h2logP_calW : |2 * Real.log (refP ν β) - calW β| ≤ 5 := by
    have hP_lo : (1 / 2 : ℝ) * (β * Real.log β) ≤ refP ν β := by
      have h1 : β * refA ν β - 4 * β ≤ refP ν β := by linarith only [(abs_le.mp hP_ba).1]
      have h2 : β * (refA ν β / 2) ≤ β * refA ν β - 4 * β := by nlinarith only [hβpos, ha50]
      have h3 : β * (Real.log β / 2) ≤ β * (refA ν β / 2) := by nlinarith only [hβpos, hloga]
      linarith only [h1, h2, h3]
    have hP_hi : refP ν β ≤ 6 * (β * Real.log β) := by
      have h1 : refP ν β ≤ 2 * β * refA ν β := hCF.hPβa
      nlinarith only [h1, hβpos, halog]
    have hβl_pos : 0 < β * Real.log β := mul_pos hβpos hlogβ_pos
    have hcalW_eq : calW β = 2 * Real.log (β * Real.log β) := by
      unfold calW
      rw [Real.log_mul hβpos.ne' hlogβ_pos.ne']
      ring
    have hdiff : 2 * Real.log (refP ν β) - calW β = 2 * Real.log (refP ν β / (β * Real.log β)) := by
      rw [hcalW_eq, Real.log_div hPpos.ne' hβl_pos.ne']; ring
    rw [hdiff, abs_mul, abs_two]
    have hrat_lo : (1 / 2 : ℝ) ≤ refP ν β / (β * Real.log β) :=
      (le_div_iff₀ hβl_pos).mpr hP_lo
    have hrat_hi : refP ν β / (β * Real.log β) ≤ 6 :=
      (div_le_iff₀ hβl_pos).mpr hP_hi
    have hlog_lo : -Real.log 2 ≤ Real.log (refP ν β / (β * Real.log β)) := by
      rw [← Real.log_inv, inv_eq_one_div]
      exact Real.log_le_log (by norm_num) hrat_lo
    have hlog_hi : Real.log (refP ν β / (β * Real.log β)) ≤ Real.log 6 :=
      Real.log_le_log (by linarith) hrat_hi
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9; linarith
    have hlog6 : Real.log 6 ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have h1 : Real.exp (2 : ℝ) = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [h1]; nlinarith [Real.exp_one_gt_d9]
    have habs : |Real.log (refP ν β / (β * Real.log β))| ≤ 2 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have hw_le : ∀ x ≥ 0, profW ν β x - calW β ≤ 5 := fun x _ => by
    have h1 : profW ν β x ≤ refWmax canonK canonK' ν β := by
      have := hCF.hd0 x; change 0 ≤ refWmax canonK canonK' ν β - profW ν β x at this; linarith
    have h2 : refWmax canonK canonK' ν β - calW β ≤ 5 := (abs_le.mp hCF.hW).2
    linarith
  have hmu_le : refMu ν β ≤ 2 * refA ν β * √(2 * refA ν β / (π * ν)) *
      Real.exp (-(refA ν β / (2 * ν))) := by
    have hM0 : 0 ≤ refA ν β * √(2 * refA ν β / (π * ν)) * Real.exp (-(refA ν β / (2 * ν))) := by
      have ha0 : 0 < refA ν β := by linarith only [ha50]
      have hν0 : 0 < ν := by linarith [hν.1]
      positivity
    have h5a : 5 / refA ν β ≤ 1 := by
      rw [div_le_one (by linarith only [ha50])]; linarith only [ha50]
    have h1 := (abs_le.mp hmu_as).2
    nlinarith only [h1, h5a, hM0]
  refine ⟨ha50, hloga, halog, ha_2log, hP_ba, hCF.hPβ, hCF.hPβa, hCF.hPb, h2logP_calW, hw_le,
    fun x hx => ?_, ⟨hCF.hmu, hmu_le⟩, hCF.hda, hCF.hdP⟩
  obtain ⟨hf0, hf1, _, _⟩ := hG β hβG ν hν x hx
  exact ⟨hf0, hf1⟩

/-- `refA ν` is monotone on `[β_st, ∞)` for `ν ∈ [1/2, 1]`. -/
lemma refA_monotoneOn :
    ∃ β_st : ℝ, 2 ≤ β_st ∧ ∀ ν ∈ Icc (1 / 2 : ℝ) 1, MonotoneOn (refA ν) (Ici β_st) := by
  obtain ⟨_, β_st, _, hβ2, hst⟩ := static_profile_scales
  refine ⟨β_st, hβ2, fun ν hν => ?_⟩
  refine monotoneOn_of_deriv_nonneg (convex_Ici β_st) ?_ ?_ ?_
  · intro β hβ
    obtain ⟨a', ha', _, _⟩ := (hst β hβ ν hν).2.2.2.2.2.2.2.2.2.2.2.2.1
    exact ha'.continuousAt.continuousWithinAt
  · intro β hβ
    rw [interior_Ici] at hβ
    obtain ⟨a', ha', _, _⟩ := (hst β (le_of_lt (mem_Ioi.mp hβ)) ν hν).2.2.2.2.2.2.2.2.2.2.2.2.1
    exact ha'.differentiableAt.differentiableWithinAt
  · intro β hβ
    rw [interior_Ici] at hβ
    obtain ⟨a', ha', hlo, _⟩ := (hst β (le_of_lt (mem_Ioi.mp hβ)) ν hν).2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [ha'.deriv]
    have hβ0 : 0 < β := by linarith [le_of_lt (mem_Ioi.mp hβ)]
    nlinarith

/-- `refP ν β / (β * refA ν β) → 1` as `β → ∞`. -/
theorem tendsto_refP_div_beta_a {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) :
    Tendsto (fun β => refP ν β / (β * refA ν β)) atTop (𝓝 1) := by
  obtain ⟨_, β_st, _, hβ2, hst⟩ := static_profile_scales
  rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_abs_tendsto_zero]
  have hdom : Tendsto (fun β => 4 / Real.log β) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hdom
  filter_upwards [eventually_ge_atTop β_st] with β hβ
  have h := hst β hβ ν hν
  have hβ0 : 0 < β := by linarith
  have ha0 : 0 < refA ν β := by linarith [h.1]
  have hlog0 : 0 < Real.log β := Real.log_pos (by linarith)
  have heq : refP ν β / (β * refA ν β) - 1 = (refP ν β - β * refA ν β) / (β * refA ν β) := by
    field_simp [hβ0.ne', ha0.ne']
  dsimp only [Function.comp_apply]
  rw [heq, abs_div, abs_of_pos (mul_pos hβ0 ha0)]
  calc |refP ν β - β * refA ν β| / (β * refA ν β)
      ≤ (4 * β) / (β * refA ν β) := div_le_div_of_nonneg_right h.2.2.2.2.1 (mul_pos hβ0 ha0).le
    _ = 4 / refA ν β := by field_simp [hβ0.ne']
    _ ≤ 4 / Real.log β := div_le_div_of_nonneg_left (by norm_num) hlog0 h.2.1

/-- `refA ν β / (2 * log β) → 1` as `β → ∞`. -/
theorem tendsto_refA_div_two_log {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) :
    Tendsto (fun β => refA ν β / (2 * Real.log β)) atTop (𝓝 1) := by
  obtain ⟨_, β_st, _, hβ2, hst⟩ := static_profile_scales
  rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_abs_tendsto_zero]
  have hdom : Tendsto (fun β => (Real.log (Real.log β) + 7) / (2 * Real.log β)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) := by
      have h := (isLittleO_log_rpow_atTop (r := (1 : ℝ)) one_pos).tendsto_div_nhds_zero
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
      simp [Real.rpow_one]
    have h2 : Tendsto (fun β : ℝ => Real.log (Real.log β) / (2 * Real.log β)) atTop (𝓝 0) := by
      have := (h1.comp Real.tendsto_log_atTop).const_mul (1 / 2 : ℝ)
      rw [mul_zero] at this
      exact this.congr fun β => by simp [Function.comp_apply]; ring
    have h3 : Tendsto (fun β : ℝ => 7 / (2 * Real.log β)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.const_mul_atTop two_pos)
    simpa only [add_zero] using (h2.add h3).congr fun β => by ring
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hdom
  filter_upwards [eventually_ge_atTop β_st] with β hβ
  have h := hst β hβ ν hν
  have hlog0 : 0 < Real.log β := Real.log_pos (by linarith)
  have heq : refA ν β / (2 * Real.log β) - 1 = (refA ν β - 2 * Real.log β) / (2 * Real.log β) := by
    field_simp [hlog0.ne']
  dsimp only [Function.comp_apply]
  rw [heq, abs_div, abs_of_pos (mul_pos two_pos hlog0)]
  exact div_le_div_of_nonneg_right h.2.2.2.1 (by positivity)

/-! ### 3. Uniform sharp hot thermal profile asymptotic `w₀(x) = 2 log P + log(ν/2) - 2 log x + o(1)` -/

set_option maxHeartbeats 2400000 in
/-- **Sharp hot thermal profile expansion** (Corollary `evo:terminal`, paper line 30745):
for `ν ∈ [1/2, 1]`, as `β → ∞`,
`profW ν β x - (2 * log (refP ν β) + log (ν / 2) - 2 * log x) → 0`
UNIFORMLY for all `x ≥ 2`. -/
theorem profW_sharp_hot_asymp {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) :
    ∀ ε > 0, ∃ β_ε : ℝ, 2 ≤ β_ε ∧ ∀ β ≥ β_ε, ∀ x ≥ (2 : ℝ),
      |profW ν β x - (2 * Real.log (refP ν β) + Real.log (ν / 2) - 2 * Real.log x)| ≤ ε := by
  have hν0 : 0 < ν := by linarith [hν.1]
  obtain ⟨Cr, hCr_pos, β_rel, hRel⟩ := ext_relative canonColdFamily (Kc := 201) (by norm_num)
  obtain ⟨β_sc, hSc⟩ := asm_scale canonColdFamily
  obtain ⟨β_Z, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨β_hf, hHF⟩ := hot_fuel_profile_family canonColdFamily (Astar := 1) le_rfl
  obtain ⟨_, β_st, _, hβst2, hSt⟩ := static_profile_scales
  obtain ⟨β_sm, _, hSm⟩ := Dyn.V.prof_physODE_and_smooth
  -- Show that all five error pieces tend to `0` as `β → ∞`
  have hErr_tend : ∀ᶠ β in atTop,
      β_rel ≤ β ∧ β_sc ≤ β ∧ β_Z ≤ β ∧ β_hf ≤ β ∧ β_st ≤ β ∧ β_sm ≤ β ∧ (1000 : ℝ) ≤ β := by
    filter_upwards [eventually_ge_atTop (max (max (max β_rel β_sc) (max β_Z β_hf))
      (max (max β_st β_sm) 1000))] with β hβ
    have h1 := (le_max_left _ _).trans hβ
    have h2 := (le_max_right _ _).trans hβ
    exact ⟨(le_max_left _ _).trans ((le_max_left _ _).trans h1),
      (le_max_right _ _).trans ((le_max_left _ _).trans h1),
      (le_max_left _ _).trans ((le_max_right _ _).trans h1),
      (le_max_right _ _).trans ((le_max_right _ _).trans h1),
      (le_max_left _ _).trans ((le_max_left _ _).trans h2),
      (le_max_right _ _).trans ((le_max_left _ _).trans h2),
      (le_max_right _ _).trans h2⟩
  -- Key vanishing quantities in `β`:
  -- `e1 β = Cr * (3 log β)^6 / (β / 2)` (for `|momQ / innerQ - 1|`),
  -- `e2 β = 10^28 * asmEps` (`≤ 10^30 * (log β)^3 / β`, for `|P / Pb - 1|`),
  -- `e3 β = 2 * exp(-200 * log (β / 2) / √2)` (for `innerTheta η₁`),
  -- `e4 β = 400 * log (6 β log β) / (β / 2)` (for `2 log x₁`),
  -- `e5 β = 2 / log β` (for the integral `∫_{x₁}^x |w₀' + 2/t| dt`)
  have hlog_pow_div : ∀ k : ℕ, Tendsto (fun β : ℝ => Real.log β ^ k / β) atTop (𝓝 0) := fun k => by
    have h := (isLittleO_pow_log_id_atTop (n := k)).tendsto_div_nhds_zero
    exact h
  have he1_lim : Tendsto (fun β : ℝ => Cr * (3 * Real.log β) ^ 6 / (β / 2)) atTop (𝓝 0) := by
    have h := (hlog_pow_div 6).const_mul (2 * Cr * 3 ^ 6)
    rw [mul_zero] at h
    exact h.congr fun β => by ring
  have he2_lim : Tendsto (fun β : ℝ => (10 : ℝ) ^ 31 * Real.log β ^ 3 / β) atTop (𝓝 0) := by
    have h := (hlog_pow_div 3).const_mul ((10 : ℝ) ^ 31)
    rw [mul_zero] at h
    exact h.congr fun β => by ring
  have he3_lim : Tendsto (fun β : ℝ => 2 * Real.exp (-(100 * Real.log β))) atTop (𝓝 0) := by
    have h : Tendsto (fun β : ℝ => -(100 * Real.log β)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (Real.tendsto_log_atTop.const_mul_atTop (by norm_num))
    simpa only [mul_zero, Function.comp_apply] using (Real.tendsto_exp_atBot.comp h).const_mul 2
  have he4_lim : Tendsto (fun β : ℝ => 1000 * Real.log (6 * β * Real.log β) / β) atTop (𝓝 0) := by
    have h1 : Tendsto (fun β : ℝ => 1000 * (Real.log 6 + 2 * Real.log β) / β) atTop (𝓝 0) := by
      have ha : Tendsto (fun β : ℝ => 1000 * Real.log 6 / β) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hb : Tendsto (fun β : ℝ => 2000 * (Real.log β ^ 1 / β)) atTop (𝓝 0) := by
        simpa only [mul_zero] using (hlog_pow_div 1).const_mul (2000 : ℝ)
      simpa only [add_zero] using (ha.add hb).congr fun β => by ring
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [eventually_gt_atTop (10 : ℝ)] with β hβ
      have hβ0 : 0 < β := by linarith
      have hlog1 : 1 ≤ Real.log β := by
        have := Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by linarith : (2.7182818286 : ℝ) ≤ β))
        rwa [Real.log_exp] at this
      have hlog6 : 0 ≤ Real.log (6 * β * Real.log β) := Real.log_nonneg (by nlinarith)
      positivity
    · filter_upwards [eventually_gt_atTop (10 : ℝ)] with β hβ
      have hβ0 : 0 < β := by linarith
      have hlog0 : 0 < Real.log β := Real.log_pos (by linarith)
      have hle : Real.log (6 * β * Real.log β) ≤ Real.log 6 + 2 * Real.log β := by
        rw [Real.log_mul (by positivity) hlog0.ne', Real.log_mul (by norm_num) hβ0.ne']
        have hll : Real.log (Real.log β) ≤ Real.log β :=
          (Real.log_le_sub_one_of_pos hlog0).trans (by linarith)
        linarith
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by norm_num)) hβ0.le
  have he5_lim : Tendsto (fun β : ℝ => 2 / Real.log β) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  intro ε hε
  let η0 : ℝ := min (ε / 20) (1 / 10)
  have hη0 : 0 < η0 := lt_min (by positivity) (by norm_num)
  have hη0_le1 : η0 ≤ 1 / 10 := min_le_right _ _
  have hη0_eps : η0 ≤ ε / 20 := min_le_left _ _
  have hev : ∀ᶠ β in atTop,
      (β_rel ≤ β ∧ β_sc ≤ β ∧ β_Z ≤ β ∧ β_hf ≤ β ∧ β_st ≤ β ∧ β_sm ≤ β ∧ (1000 : ℝ) ≤ β) ∧
      Cr * (3 * Real.log β) ^ 6 / (β / 2) ≤ η0 ∧
      (10 : ℝ) ^ 31 * Real.log β ^ 3 / β ≤ η0 ∧
      2 * Real.exp (-(100 * Real.log β)) ≤ η0 ∧
      1000 * Real.log (6 * β * Real.log β) / β ≤ η0 ∧
      2 / Real.log β ≤ η0 := by
    filter_upwards [hErr_tend,
      he1_lim.eventually (Iic_mem_nhds hη0),
      he2_lim.eventually (Iic_mem_nhds hη0),
      he3_lim.eventually (Iic_mem_nhds hη0),
      he4_lim.eventually (Iic_mem_nhds hη0),
      he5_lim.eventually (Iic_mem_nhds hη0)] with β h0 h1 h2 h3 h4 h5
    exact ⟨h0, h1, h2, h3, h4, h5⟩
  obtain ⟨β_ε, hβ_ε⟩ := eventually_atTop.mp hev
  refine ⟨max β_ε 2, le_max_right _ _, fun β hβ x hx2 => ?_⟩
  obtain ⟨⟨hb_rel, hb_sc, hb_Z, hb_hf, hb_st, hb_sm, hβ1000⟩, he1, he2, he3, he4, he5⟩ :=
    hβ_ε β ((le_max_left _ _).trans hβ)
  have hβ0 : 0 < β := by linarith
  have hlogβ0 : 0 < Real.log β := Real.log_pos (by linarith)
  have hst := hSt β hb_st ν hν
  obtain ⟨hy, hy0⟩ := hZ β hb_Z ν hν
  obtain ⟨F, ξm', hξm', hmax', hP'_pos, hP_Pb⟩ := hSc β hb_sc ν hν _ hy hy0
  obtain ⟨ξm, hξm, hmax, hrel_bd⟩ := hRel β hb_rel ν hν _ hy hy0
  -- The two maximizers give the same `asmP`
  have hWeq : asmW canonK canonK' β ν (mZero canonK canonK' β ν) ξm =
      asmW canonK canonK' β ν (mZero canonK canonK' β ν) ξm' :=
    le_antisymm (hmax' ξm hξm) (hmax ξm' hξm')
  have hPeq : asmP canonK canonK' β ν (mZero canonK canonK' β ν) ξm =
      asmP canonK canonK' β ν (mZero canonK canonK' β ν) ξm' := by
    unfold asmP; rw [hWeq]
  set P : ℝ := asmP canonK canonK' β ν (mZero canonK canonK' β ν) ξm'
  set Pb : ℝ := refP ν β
  set a : ℝ := refA ν β
  have ha_eq : (mZero canonK canonK' β ν).2.2.2.1 = a := rfl
  have hPb_eq : Pstar (mZero canonK canonK' β ν).2.2.2.1 = Pb := rfl
  have hPb_pos : 0 < Pb := by linarith [hst.2.2.2.2.2.2.2.1]
  have hPb_geβ : β ≤ Pb := hst.2.2.2.2.2.1
  have ha_pos : 0 < a := by linarith [hst.1]
  -- Bound `10^28 * asmEps ≤ 10^31 * (log β)^3 / β ≤ η0`
  have heps_bd : (10 : ℝ) ^ 28 * asmEps canonK canonK' β ν ≤ η0 := by
    have hεβ : asmEps canonK canonK' β ν ≤ 2 * cutZ β ^ 2 / β := F.hεβ
    have hZ_eq : cutZ β = 6 * Real.log β := rfl
    have hlog1 : 1 ≤ Real.log β := by
      have := Real.log_le_log (Real.exp_pos 1)
        (Real.exp_one_lt_d9.le.trans (by linarith : (2.7182818286 : ℝ) ≤ β))
      rwa [Real.log_exp] at this
    have h2Z : 2 * cutZ β ^ 2 ≤ 72 * Real.log β ^ 3 := by
      rw [hZ_eq]
      have h1 : (6 * Real.log β) ^ 2 = 36 * Real.log β ^ 2 := by ring
      rw [h1]
      nlinarith [sq_nonneg (Real.log β)]
    have heps_le : asmEps canonK canonK' β ν ≤ 72 * Real.log β ^ 3 / β :=
      hεβ.trans (div_le_div_of_nonneg_right h2Z hβ0.le)
    have h10 : (10 : ℝ) ^ 28 * (72 * Real.log β ^ 3 / β) ≤ (10 : ℝ) ^ 31 * Real.log β ^ 3 / β := by
      have hnn : (0 : ℝ) ≤ Real.log β ^ 3 / β := by positivity
      have e1 : (10 : ℝ) ^ 28 * (72 * Real.log β ^ 3 / β) = (10 : ℝ) ^ 28 * 72 * (Real.log β ^ 3 / β) := by ring
      have e2 : (10 : ℝ) ^ 31 * Real.log β ^ 3 / β = (10 : ℝ) ^ 31 * (Real.log β ^ 3 / β) := by ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_right (by norm_num) hnn
    exact ((mul_le_mul_of_nonneg_left heps_le (by positivity)).trans h10).trans he2
  rw [hPb_eq] at hP_Pb
  have hP_Pb_η : |P / Pb - 1| ≤ η0 := hP_Pb.trans heps_bd
  have hP_lo : (9 / 10 : ℝ) * Pb ≤ P := by
    have := (abs_le.mp hP_Pb_η).1
    have : 9 / 10 ≤ P / Pb := by linarith
    exact (le_div_iff₀ hPb_pos).mp this
  have hP_hi : P ≤ (11 / 10 : ℝ) * Pb := by
    have := (abs_le.mp hP_Pb_η).2
    have : P / Pb ≤ 11 / 10 := by linarith
    exact (div_le_iff₀ hPb_pos).mp this
  have hP_ge_halfβ : β / 2 ≤ P := by linarith only [hP_lo, hPb_geβ, hβ0]
  have hP_gt1 : 1 < P := by linarith
  have hlogP_pos : 0 < Real.log P := Real.log_pos hP_gt1
  have hlogPb_pos : 0 < Real.log Pb := Real.log_pos (by linarith)
  -- Pick `η₁ = 200 * log P` and `x₁ = 1 + (η₁ - innerC0) / P`
  set η₁ : ℝ := 200 * Real.log P
  set x₁ : ℝ := 1 + (η₁ - innerC0) / P
  have hη₁_le : |η₁| ≤ 201 * Real.log P := by
    rw [abs_of_pos (by positivity)]; linarith
  have hrel1 := (hrel_bd η₁ (by rw [hPeq]; exact hη₁_le)).1
  rw [hPeq, ha_eq] at hrel1
  have hmomQ_bd : |momQ canonK canonK' β ν (mZero canonK canonK' β ν) P η₁ / innerQ η₁ - 1| ≤ η0 := by
    have h1 : |momQ canonK canonK' β ν (mZero canonK canonK' β ν) P η₁ / innerQ η₁ - 1| ≤
        Cr * a ^ 6 / P := by
      have := abs_nonneg (momF canonK canonK' β ν (mZero canonK canonK' β ν) P η₁ / innerTheta η₁ - 1)
      have := abs_nonneg (asmF' canonK canonK' β ν (mZero canonK canonK' β ν)
        (1 + (η₁ - innerC0) / P) / P / -thw η₁ - 1)
      linarith
    have h2 : Cr * a ^ 6 / P ≤ Cr * (3 * Real.log β) ^ 6 / (β / 2) := by
      have ha6 : a ^ 6 ≤ (3 * Real.log β) ^ 6 := pow_le_pow_left₀ ha_pos.le hst.2.2.1 6
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha6 hCr_pos.le) hP'_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hP_ge_halfβ)
    exact (h1.trans h2).trans he1
  -- Show `x₁ ≥ aR + 80 log Pb / Pb`, `1 ≤ x₁`, and `x₁ ≤ 2`
  have hc0 := innerC0_bounds
  have hPb_le6 : Pb ≤ 6 * β * Real.log β := by
    have := hst.2.2.2.2.2.2.1; nlinarith [hst.2.2.1]
  have hlogP_le : Real.log P ≤ Real.log (6 * β * Real.log β) + 1 := by
    have h1 : P ≤ 2 * (6 * β * Real.log β) := by linarith
    have h2 := Real.log_le_log hP'_pos h1
    rw [Real.log_mul (by norm_num) (by positivity)] at h2
    linarith [Real.log_two_lt_d9]
  have hlogP_ge : (1 / 2 : ℝ) * Real.log Pb ≤ Real.log P := by
    have h1 : Real.log ((9 / 10 : ℝ) * Pb) ≤ Real.log P := Real.log_le_log (by positivity) hP_lo
    rw [Real.log_mul (by norm_num) hPb_pos.ne'] at h1
    have hlogPb_ge10 : 10 ≤ Real.log Pb := by
      have h1000 : Real.exp 6 ≤ Pb := by
        have h : Real.exp (6 : ℝ) = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h]
        have : Real.exp 1 ^ 6 ≤ (2.8 : ℝ) ^ 6 := pow_le_pow_left₀ (Real.exp_pos 1).le
          (Real.exp_one_lt_d9.le.trans (by norm_num)) 6
        have h28 : (2.8 : ℝ) ^ 6 ≤ 1000 := by norm_num
        linarith
      have h18 : Real.exp 10 ≤ (10 : ℝ) ^ 8 := by
        have h : Real.exp (10 : ℝ) = Real.exp 1 ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h]
        have : Real.exp 1 ^ 10 ≤ (2.8 : ℝ) ^ 10 := pow_le_pow_left₀ (Real.exp_pos 1).le
          (Real.exp_one_lt_d9.le.trans (by norm_num)) 10
        have h28 : (2.8 : ℝ) ^ 10 ≤ 10 ^ 8 := by norm_num
        linarith
      have h2 := Real.log_le_log (Real.exp_pos 10) (h18.trans hst.2.2.2.2.2.2.2.1)
      rwa [Real.log_exp] at h2
    have hlog910 : -(1 : ℝ) ≤ Real.log (9 / 10 : ℝ) := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have h1 : Real.exp (-1 : ℝ) = (Real.exp 1)⁻¹ := Real.exp_neg 1
      rw [h1, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith [Real.exp_one_gt_d9]
    linarith
  have hlogP_ge_halfβ : (1 / 2 : ℝ) * Real.log β ≤ Real.log P :=
    (mul_le_mul_of_nonneg_left (Real.log_le_log hβ0 hPb_geβ) (by norm_num)).trans hlogP_ge
  have hx1_sub_le : (η₁ - innerC0) / P ≤ η0 := by
    have hlog1 : 1 ≤ Real.log β := by
      have := Real.log_le_log (Real.exp_pos 1)
        (Real.exp_one_lt_d9.le.trans (by linarith : (2.7182818286 : ℝ) ≤ β))
      rwa [Real.log_exp] at this
    have hlog6_ge : 1 ≤ Real.log (6 * β * Real.log β) := by
      have h6 : Real.exp 1 ≤ 6 * β * Real.log β := by nlinarith [Real.exp_one_lt_d9]
      have := Real.log_le_log (Real.exp_pos 1) h6
      rwa [Real.log_exp] at this
    have hnum : η₁ - innerC0 ≤ 400 * Real.log (6 * β * Real.log β) := by
      have : η₁ = 200 * Real.log P := rfl
      linarith
    have hdiv : (η₁ - innerC0) / P ≤ 400 * Real.log (6 * β * Real.log β) / (β / 2) := by
      exact (div_le_div_of_nonneg_right hnum hP'_pos.le).trans
        (div_le_div_of_nonneg_left (by linarith) (by positivity) hP_ge_halfβ)
    have h800 : 400 * Real.log (6 * β * Real.log β) / (β / 2) ≤
        1000 * Real.log (6 * β * Real.log β) / β := by
      have : 400 * Real.log (6 * β * Real.log β) / (β / 2) =
          800 * Real.log (6 * β * Real.log β) / β := by ring
      rw [this]
      exact div_le_div_of_nonneg_right (by linarith) hβ0.le
    exact (hdiv.trans h800).trans he4
  have hx1_ge1 : 1 ≤ x₁ := by
    have hlogP_ge5 : 5 ≤ Real.log P := by
      have h18 : Real.exp 10 ≤ (10 : ℝ) ^ 8 := by
        have h : Real.exp (10 : ℝ) = Real.exp 1 ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h]
        have : Real.exp 1 ^ 10 ≤ (2.8 : ℝ) ^ 10 := pow_le_pow_left₀ (Real.exp_pos 1).le
          (Real.exp_one_lt_d9.le.trans (by norm_num)) 10
        have h28 : (2.8 : ℝ) ^ 10 ≤ 10 ^ 8 := by norm_num
        linarith
      have h2 := Real.log_le_log (Real.exp_pos 10) (h18.trans hst.2.2.2.2.2.2.2.1)
      rw [Real.log_exp] at h2
      linarith
    have : 0 ≤ (η₁ - innerC0) / P := div_nonneg (by linarith) hP'_pos.le
    linarith
  have hx1_le2 : x₁ ≤ 2 := by linarith
  have hx1_ge_cut : aR β (mZero canonK canonK' β ν) +
      20 * (1 + 3) * Real.log Pb / Pb ≤ x₁ := by
    unfold aR hotR
    rw [hPb_eq]
    have hcutZ : cutZ β ≤ 6 * Real.log Pb := by
      unfold cutZ; linarith [Real.log_le_log hβ0 hPb_geβ]
    have hnum_le : (cutZ β - innerC0) / Pb + 20 * (1 + 3) * Real.log Pb / Pb ≤
        (86 * Real.log Pb - innerC0) / Pb := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hPb_pos.le
    have hη_ge : 86 * Real.log Pb - innerC0 ≤ (10 / 11 : ℝ) * (η₁ - innerC0) := by
      have h1 : 100 * Real.log Pb ≤ η₁ := by linarith
      have hlogPb_ge10 : 10 ≤ Real.log Pb := by
        have h18 : Real.exp 10 ≤ (10 : ℝ) ^ 8 := by
          have h : Real.exp (10 : ℝ) = Real.exp 1 ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
          rw [h]
          have : Real.exp 1 ^ 10 ≤ (2.8 : ℝ) ^ 10 := pow_le_pow_left₀ (Real.exp_pos 1).le
            (Real.exp_one_lt_d9.le.trans (by norm_num)) 10
          have h28 : (2.8 : ℝ) ^ 10 ≤ 10 ^ 8 := by norm_num
          linarith
        have h2 := Real.log_le_log (Real.exp_pos 10) (h18.trans hst.2.2.2.2.2.2.2.1)
        rwa [Real.log_exp] at h2
      linarith
    have hdiv_le : (86 * Real.log Pb - innerC0) / Pb ≤ (η₁ - innerC0) / P := by
      calc (86 * Real.log Pb - innerC0) / Pb
          ≤ ((10 / 11 : ℝ) * (η₁ - innerC0)) / Pb := div_le_div_of_nonneg_right hη_ge hPb_pos.le
        _ = (η₁ - innerC0) / ((11 / 10 : ℝ) * Pb) := by ring
        _ ≤ (η₁ - innerC0) / P := by
            apply div_le_div_of_nonneg_left _ hP'_pos hP_hi
            have : 100 * Real.log Pb ≤ η₁ := by linarith
            linarith [Real.log_pos (by linarith : (1 : ℝ) < Pb)]
    linarith
  -- Step 1: Bound `|profW ν β x₁ - (2 log Pb + log (ν / 2))| ≤ 7 * η0`
  have hw_x1 : |profW ν β x₁ - (2 * Real.log Pb + Real.log (ν / 2))| ≤ 7 * η0 := by
    have hProfW_x1 : profW ν β x₁ = asmW canonK canonK' β ν (mZero canonK canonK' β ν) x₁ := by
      show asmW canonK canonK' β ν (mZero canonK canonK' β ν) |x₁| = _
      rw [abs_of_pos (by linarith)]
    rw [hProfW_x1]
    have hmom_eq : momQ canonK canonK' β ν (mZero canonK canonK' β ν) P η₁ / innerQ η₁ =
        Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x₁ -
          (2 * Real.log P + Real.log (ν / 2)) + innerTheta η₁) := by
      unfold momQ innerQ
      change Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x₁) / (ν * P ^ 2) /
          (Real.exp (-innerTheta η₁) / 2) = _
      rw [Real.exp_add, Real.exp_sub, Real.exp_add,
        show 2 * Real.log P = Real.log (P ^ 2) by rw [Real.log_pow]; push_cast; ring,
        Real.exp_log (pow_pos hP'_pos 2), Real.exp_log (by positivity), Real.exp_neg]
      field_simp [hν0.ne', hP'_pos.ne']
    have hlog_mom : |asmW canonK canonK' β ν (mZero canonK canonK' β ν) x₁ -
        (2 * Real.log P + Real.log (ν / 2)) + innerTheta η₁| ≤ 2 * η0 := by
      have h := (abs_log_le_two_mul (hmomQ_bd.trans (by linarith only [hη0_le1] : η0 ≤ 1 / 2))).trans
        (mul_le_mul_of_nonneg_left hmomQ_bd zero_le_two)
      rwa [hmom_eq, Real.log_exp] at h
    have hθ_bd : |innerTheta η₁| ≤ η0 := by
      have hθ0 := innerTheta_pos η₁
      rw [abs_of_pos hθ0]
      have hle := innerTheta_le_two_exp (show 0 ≤ η₁ by positivity)
      have hexp_le : Real.exp (-(η₁ / √2)) ≤ Real.exp (-(100 * Real.log β)) := by
        apply Real.exp_le_exp.mpr
        have hsq2 : √2 ≤ 2 := by
          rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          exact Real.sqrt_le_sqrt (by norm_num)
        have hdiv : 100 * Real.log β ≤ η₁ / 2 := by
          change 100 * Real.log β ≤ 200 * Real.log P / 2
          have hP_geβ : β ≤ P := by
            have h1 : β * a - 4 * β ≤ Pb := by linarith [(abs_le.mp hst.2.2.2.2.1).1]
            have h2 : 2 * β ≤ Pb := by nlinarith [hst.1]
            linarith
          linarith [Real.log_le_log hβ0 hP_geβ]
        have hdiv2 : η₁ / 2 ≤ η₁ / √2 := div_le_div_of_nonneg_left (by positivity) (by positivity) hsq2
        linarith
      exact (hle.trans (mul_le_mul_of_nonneg_left hexp_le (by norm_num))).trans he3
    have hlogP_Pb : |2 * Real.log P - 2 * Real.log Pb| ≤ 4 * η0 := by
      have heq : 2 * Real.log P - 2 * Real.log Pb = 2 * Real.log (P / Pb) := by
        rw [Real.log_div hP'_pos.ne' hPb_pos.ne']; ring
      rw [heq, abs_mul, abs_two]
      linarith [abs_log_le_two_mul (hP_Pb_η.trans (by linarith : η0 ≤ 1 / 2))]
    have hsplit : asmW canonK canonK' β ν (mZero canonK canonK' β ν) x₁ -
        (2 * Real.log Pb + Real.log (ν / 2)) =
        (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x₁ -
          (2 * Real.log P + Real.log (ν / 2)) + innerTheta η₁) -
        innerTheta η₁ + (2 * Real.log P - 2 * Real.log Pb) := by ring
    rw [hsplit]
    have htri_sub := abs_sub
      (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x₁ -
        (2 * Real.log P + Real.log (ν / 2)) + innerTheta η₁) (innerTheta η₁)
    calc _ ≤ |asmW canonK canonK' β ν (mZero canonK canonK' β ν) x₁ -
            (2 * Real.log P + Real.log (ν / 2)) + innerTheta η₁ - innerTheta η₁| +
            |2 * Real.log P - 2 * Real.log Pb| := abs_add_le _ _
      _ ≤ |asmW canonK canonK' β ν (mZero canonK canonK' β ν) x₁ -
            (2 * Real.log P + Real.log (ν / 2)) + innerTheta η₁| + |innerTheta η₁| +
            |2 * Real.log P - 2 * Real.log Pb| := by linarith
      _ ≤ 2 * η0 + η0 + 4 * η0 := by linarith
      _ = 7 * η0 := by ring
  -- Step 2: Bound `|2 * log x₁| ≤ 2 * η0`
  have hlog_x1 : |2 * Real.log x₁| ≤ 2 * η0 := by
    have hnn : 0 ≤ Real.log x₁ := Real.log_nonneg hx1_ge1
    rw [abs_mul, abs_two, abs_of_nonneg hnn]
    have h1 : Real.log x₁ ≤ x₁ - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have h2 : x₁ - 1 = (η₁ - innerC0) / P := by dsimp only [x₁]; ring
    linarith
  -- Step 3: Integrate `w₀'(t) + 2 / t` from `x₁` to `x` using `hot_fuel_profile_family`
  have hint_bd : |(profW ν β x + 2 * Real.log x) - (profW ν β x₁ + 2 * Real.log x₁)| ≤ η0 := by
    obtain ⟨hα0, hα4, hhf⟩ := hHF β hb_hf ν hν
    have hx1_le_x : x₁ ≤ x := hx1_le2.trans hx2
    let φ : ℝ → ℝ := fun t => profW ν β t + 2 * Real.log t
    let φ' : ℝ → ℝ := fun t => profW' ν β t + 2 / t
    let ψ : ℝ → ℝ := fun t => -(1 / (a * t ^ 2)) - 1 / (a * t)
    let ψ' : ℝ → ℝ := fun t => 2 / (a * t ^ 3) + 1 / (a * t ^ 2)
    have hφ_hd : ∀ t ∈ Icc x₁ x, HasDerivAt φ (φ' t) t := fun t ht => by
      have ht0 : 0 < t := by linarith [ht.1]
      have hw_hd : HasDerivAt (profW ν β) (profW' ν β t) t := ((hSm ν hν β hb_sm).1 t).2.2.1
      have hlog_hd : HasDerivAt (fun s => 2 * Real.log s) (2 / t) t := by
        have h := (Real.hasDerivAt_log ht0.ne').const_mul 2
        refine h.congr_deriv ?_; ring
      exact hw_hd.add hlog_hd
    have hψ_hd : ∀ t ∈ Icc x₁ x, HasDerivAt ψ (ψ' t) t := fun t ht => by
      have ht0 : 0 < t := by linarith [ht.1]
      have h1 : HasDerivAt (fun s => -(1 / (a * s ^ 2))) (2 / (a * t ^ 3)) t := by
        have hp : HasDerivAt (fun s => a * s ^ 2) (a * (2 * t)) t := by
          simpa using (hasDerivAt_pow 2 t).const_mul a
        have hi := hp.inv (by positivity : a * t ^ 2 ≠ 0)
        have hneg := hi.neg
        refine hneg.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp [one_div])
          |>.congr_deriv ?_
        field_simp [ha_pos.ne', ht0.ne']
      have h2 : HasDerivAt (fun s => -(1 / (a * s))) (1 / (a * t ^ 2)) t := by
        have hp : HasDerivAt (fun s => a * s) a t := by simpa using (hasDerivAt_id t).const_mul a
        have hi := hp.inv (by positivity : a * t ≠ 0)
        have hneg := hi.neg
        refine hneg.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp [one_div])
          |>.congr_deriv ?_
        field_simp [ha_pos.ne', ht0.ne']
      have hadd := h1.add h2
      refine hadd.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      simp only [ψ, Pi.add_apply]; ring
    have hdom : ∀ t ∈ Icc x₁ x, |φ' t| ≤ ψ' t := fun t ht => by
      have ht1 : 1 ≤ t := hx1_ge1.trans ht.1
      have ht0 : 0 < t := by linarith only [ht1]
      have ht_cut : aR β (mZero canonK canonK' β ν) +
          20 * (1 + 3) * Real.log (Pstar (famA canonK canonK' ν β)) /
            Pstar (famA canonK canonK' ν β) ≤ t :=
        hx1_ge_cut.trans ht.1
      have hpt := hhf t ht_cut
      have hw'_eq : profW' ν β t = asmW' canonK canonK' β ν (mZero canonK canonK' β ν) t :=
        ite_eq_left ht0.le
      have h1 : |φ' t| ≤ 2 / (a * t ^ 3) + Pb ^ (-(1 : ℝ)) *
          t ^ (-3 + famMu canonK canonK' ν β / a) / a := by
        dsimp only [φ']; rw [hw'_eq]; exact hpt.2.2.2.2.2.2.2.1
      have hPb_inv : Pb ^ (-(1 : ℝ)) ≤ 1 := by
        rw [Real.rpow_neg_one]; exact inv_le_one_of_one_le₀ (by linarith only [hPb_geβ, hβ1000])
      have hα4' : famMu canonK canonK' ν β / a ≤ 1 / 4 := hα4
      have ht_pow : t ^ (-3 + famMu canonK canonK' ν β / a) ≤ 1 / t ^ 2 := by
        have hle : t ^ (-3 + famMu canonK canonK' ν β / a) ≤ t ^ (-(2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le ht1 (by linarith only [hα4'])
        have heq : t ^ (-(2 : ℝ)) = 1 / t ^ 2 := by
          rw [Real.rpow_neg ht0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
            one_div]
        linarith only [hle, heq]
      have h2 : Pb ^ (-(1 : ℝ)) * t ^ (-3 + famMu canonK canonK' ν β / a) / a ≤ 1 / (a * t ^ 2) := by
        have hprod : Pb ^ (-(1 : ℝ)) * t ^ (-3 + famMu canonK canonK' ν β / a) ≤ 1 * (1 / t ^ 2) :=
          mul_le_mul hPb_inv ht_pow (Real.rpow_nonneg ht0.le _) zero_le_one
        rw [one_mul] at hprod
        calc Pb ^ (-(1 : ℝ)) * t ^ (-3 + famMu canonK canonK' ν β / a) / a
            ≤ (1 / t ^ 2) / a := div_le_div_of_nonneg_right hprod ha_pos.le
          _ = 1 / (a * t ^ 2) := by field_simp [ha_pos.ne', ht0.ne']
      dsimp only [ψ']; linarith only [h1, h2]
    -- Apply MVT via `ψ - φ` and `ψ + φ` being monotone on `Icc x₁ x`
    have hmono1 : MonotoneOn (fun t => ψ t - φ t) (Icc x₁ x) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun t ht => ((hψ_hd t ht).sub (hφ_hd t ht)).continuousAt.continuousWithinAt)
        (fun t ht => ((hψ_hd t (interior_subset ht)).sub
          (hφ_hd t (interior_subset ht))).differentiableAt.differentiableWithinAt)
        (fun t ht => ?_)
      have ht' := interior_subset ht
      have hd : HasDerivAt (fun s => ψ s - φ s) (ψ' t - φ' t) t := (hψ_hd t ht').sub (hφ_hd t ht')
      rw [hd.deriv]
      linarith only [(abs_le.mp (hdom t ht')).2]
    have hmono2 : MonotoneOn (fun t => ψ t + φ t) (Icc x₁ x) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun t ht => ((hψ_hd t ht).add (hφ_hd t ht)).continuousAt.continuousWithinAt)
        (fun t ht => ((hψ_hd t (interior_subset ht)).add
          (hφ_hd t (interior_subset ht))).differentiableAt.differentiableWithinAt)
        (fun t ht => ?_)
      have ht' := interior_subset ht
      have hd : HasDerivAt (fun s => ψ s + φ s) (ψ' t + φ' t) t := (hψ_hd t ht').add (hφ_hd t ht')
      rw [hd.deriv]
      linarith only [(abs_le.mp (hdom t ht')).1]
    have hm1 := hmono1 ⟨le_rfl, hx1_le_x⟩ ⟨hx1_le_x, le_rfl⟩ hx1_le_x
    have hm2 := hmono2 ⟨le_rfl, hx1_le_x⟩ ⟨hx1_le_x, le_rfl⟩ hx1_le_x
    have hψ_diff : ψ x - ψ x₁ ≤ 2 / Real.log β := by
      dsimp only [ψ]
      have hx0 : 0 < x := by linarith only [hx2]
      have hx10 : 0 < x₁ := by linarith only [hx1_ge1]
      have h1 : 0 ≤ 1 / (a * x ^ 2) := by positivity
      have h2 : 0 ≤ 1 / (a * x) := by positivity
      have h3 : 1 / (a * x₁ ^ 2) ≤ 1 / a := by
        apply div_le_div_of_nonneg_left zero_le_one ha_pos
        have hsq : (1 : ℝ) ≤ x₁ ^ 2 := one_le_pow₀ hx1_ge1
        nlinarith only [ha_pos, hsq]
      have h4 : 1 / (a * x₁) ≤ 1 / a := by
        apply div_le_div_of_nonneg_left zero_le_one ha_pos
        nlinarith only [ha_pos, hx1_ge1]
      have h5 : 2 / a ≤ 2 / Real.log β := div_le_div_of_nonneg_left (by norm_num) hlogβ0 hst.2.1
      have h2a : 1 / a + 1 / a = 2 / a := by ring
      linarith only [h1, h2, h3, h4, h5, h2a]
    have hφ_abs : |φ x - φ x₁| ≤ ψ x - ψ x₁ := abs_le.mpr ⟨by linarith only [hm2], by linarith only [hm1]⟩
    exact hφ_abs.trans (hψ_diff.trans he5)
  -- Combine Steps 1, 2, 3
  have hcomb : profW ν β x - (2 * Real.log Pb + Real.log (ν / 2) - 2 * Real.log x) =
      ((profW ν β x + 2 * Real.log x) - (profW ν β x₁ + 2 * Real.log x₁)) +
      (profW ν β x₁ - (2 * Real.log Pb + Real.log (ν / 2))) + 2 * Real.log x₁ := by ring
  rw [hcomb]
  have htri : |((profW ν β x + 2 * Real.log x) - (profW ν β x₁ + 2 * Real.log x₁)) +
      (profW ν β x₁ - (2 * Real.log Pb + Real.log (ν / 2))) + 2 * Real.log x₁| ≤
      |(profW ν β x + 2 * Real.log x) - (profW ν β x₁ + 2 * Real.log x₁)| +
      |profW ν β x₁ - (2 * Real.log Pb + Real.log (ν / 2))| + |2 * Real.log x₁| := by
    calc _ ≤ |((profW ν β x + 2 * Real.log x) - (profW ν β x₁ + 2 * Real.log x₁)) +
            (profW ν β x₁ - (2 * Real.log Pb + Real.log (ν / 2)))| + |2 * Real.log x₁| :=
          abs_add_le _ _
      _ ≤ _ := add_le_add (abs_add_le _ _) le_rfl
  linarith only [htri, hint_bd, hw_x1, hlog_x1, hη0_eps, hε]

end ThermoBlowup.Dyn.Final.E
