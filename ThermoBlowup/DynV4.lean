/-
Copyright (c) 2026. All rights reserved.

# Track EV (Part 4): `#6 reactbridgev5:near` and `#7 reactbridgev5:convolution`

Delivers:
- `reactbridgev5_near_statement''` (repaired #6 adding `AEStronglyMeasurable Wu/Wv` on `(0, ∞)`)
  and its unconditional proof `reactbridgev5_near_of`.
- `IsSlowPathOnPow` (general `k ≥ 0` slow time-path predicate per paper `allpairv4:speed` L20567
  and Track EVIIA coordination note) with `IsSlowPathOn.toPow2`.
- `Need.allpairv4_burning_kernel` (literal `Prop` capturing Track A's Part IV frozen burning and
  ordinary kernel moment bounds and measurability of the kernel norm integrand).
- `reactbridgev5_convolution_gen_statement` (general `k ≥ 0`, `2 ≤ ρ`) and its proof
  `reactbridgev5_convolution_gen_of`.
- `reactbridgev5_convolution_statement''` (`2 ≤ ρ → reactbridgev5_convolution_statement'`) and its
  specialization `reactbridgev5_convolution_of` (`k = 2`).
-/
import ThermoBlowup.DynV2
import ThermoBlowup.ReactBridge
import ThermoBlowup.GaussianReserve
import ThermoBlowup.ParamGlobal
import ThermoBlowup.ThermalShape
import ThermoBlowup.FaFamily
import ThermoBlowup.AssemblyFacts

open Real Set Filter Topology MeasureTheory
open scoped ContDiff BoundedContinuousFunction

namespace ThermoBlowup.Dyn.V

/-! ### 1. Auxiliary scale, depth, profile, and Gaussian-norm helpers -/

/-- `Pstar` is monotone on `[1, ∞)` (from `ProfileC1_6.Pstar_div_strictMono`). -/
lemma Pstar_mono_Ici {a₁ a₂ : ℝ} (ha₁ : 1 ≤ a₁) (h : a₁ ≤ a₂) : Pstar a₁ ≤ Pstar a₂ := by
  have ha₁_pos : 0 < a₁ := by linarith only [ha₁]
  have ha₂_pos : 0 < a₂ := lt_of_lt_of_le ha₁_pos h
  have h1 : Pstar a₁ / a₁ ≤ Pstar a₂ / a₂ :=
    ProfileC1.Pstar_div_strictMono.monotoneOn ha₁ (ha₁.trans h) h
  have h2 : Pstar a₁ / a₁ * a₁ ≤ Pstar a₂ / a₂ * a₂ :=
    mul_le_mul h1 h ha₁_pos.le (div_nonneg (Pstar_pos ha₂_pos).le ha₂_pos.le)
  rwa [div_mul_cancel₀ _ ha₁_pos.ne', div_mul_cancel₀ _ ha₂_pos.ne'] at h2

/-- `Pstar` ratio over a unit interval: `Pstar a' ≤ 2 * Pstar a` whenever `20 ≤ a, a'` and `|a' - a| ≤ 1`,
and in particular `Pstar a / 2 ≤ Pstar a'`. -/
lemma Pstar_near_bounds {a a' : ℝ} (ha : 20 ≤ a) (ha' : 20 ≤ a') (haa : |a' - a| ≤ 1) :
    Pstar a / 2 ≤ Pstar a' ∧ Pstar a' ≤ 2 * Pstar a := by
  refine ⟨?_, Pstar_near_le ha ha' haa⟩
  have h := Pstar_near_le ha' ha (by rwa [abs_sub_comm])
  linarith only [h]

/-- Linear lower bound for the free thermal depth on `[0, 1]`:
`P_*(a) * (1 - x) ≤ 4 * a * depth a 1 x` for all `a ≥ 1`, `P_*(a) ≥ 2`, `x ∈ [0, 1]`. -/
lemma depth_linear_lower {a x : ℝ} (ha : 1 ≤ a) (hP : 2 ≤ Pstar a) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Pstar a * (1 - x) ≤ 4 * a * depth a 1 x := by
  have ha0 : 0 < a := by linarith only [ha]
  have hP0 : 0 < Pstar a := by linarith only [hP]
  have hWd1 : Wd a 1 = Pstar a := Wd_one ha0
  have hshort : ∀ y ∈ Icc (0 : ℝ) 1, 1 - y ≤ 1 / (2 * a) → Pstar a * (1 - y) / 2 ≤ depth a 1 y := by
    intro y hy hlen
    have hge := depth_one_ge ha0.le hy.1 hy.2
    rw [hWd1] at hge
    have h1my_nn : 0 ≤ 1 - y := by linarith only [hy.2]
    have hP2 : Pstar a + 2 ≤ 2 * Pstar a := by linarith only [hP]
    have ha1my : a * (1 - y) ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left hlen ha0.le
      have hrew : a * (1 / (2 * a)) = 1 / 2 := by field_simp [ha0.ne']
      linarith only [this, hrew]
    have hquad : (Pstar a + 2) * a * (1 - y) ^ 2 / 2 ≤ Pstar a * (1 - y) / 2 := by
      have h1 : (Pstar a + 2) * (a * (1 - y)) ≤ (2 * Pstar a) * (1 / 2) :=
        mul_le_mul hP2 ha1my (mul_nonneg ha0.le h1my_nn) (by positivity)
      have h2 := mul_le_mul_of_nonneg_right h1 h1my_nn
      linarith only [h2]
    linarith only [hge, hquad]
  rcases le_or_gt (1 - x) (1 / (2 * a)) with hle | hgt
  · have h := hshort x ⟨hx0, hx1⟩ hle
    have h4a : 1 ≤ 4 * a := by linarith only [ha]
    have hd_nn : 0 ≤ depth a 1 x := by
      have : 0 ≤ Pstar a * (1 - x) / 2 := by positivity
      linarith only [h, this]
    nlinarith only [h, ha, hd_nn]
  · set y := 1 - 1 / (2 * a) with hy_def
    have hy1 : y ≤ 1 := by
      have : 0 < 1 / (2 * a) := by positivity
      linarith only [this]
    have hy0 : 0 ≤ y := by
      have : 1 / (2 * a) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith only [ha]
      linarith only [this]
    have hxy : x ≤ y := by linarith only [hgt, hy_def]
    have hdy : Pstar a / (4 * a) ≤ depth a 1 y := by
      have h := hshort y ⟨hy0, hy1⟩ (by rw [hy_def]; linarith only [])
      have h1my : 1 - y = 1 / (2 * a) := by rw [hy_def]; ring
      rw [h1my] at h
      have hrew : Pstar a * (1 / (2 * a)) / 2 = Pstar a / (4 * a) := by ring
      linarith only [h, hrew]
    have hd_mono : depth a 1 y ≤ depth a 1 x := by
      rw [depth_one_eq_integral, depth_one_eq_integral]
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        ((thermalV_continuous a).intervalIntegrable (μ := volume) x y)
        ((thermalV_continuous a).intervalIntegrable (μ := volume) y 1)
      have hnn : 0 ≤ ∫ t in x..y, thermalV a t :=
        intervalIntegral.integral_nonneg hxy fun t ht => by
          rw [thermalV_eq_Wd]; exact Wd_nonneg ha0.le (hx0.trans ht.1)
      linarith only [hadd, hnn]
    have hmul : Pstar a ≤ 4 * a * depth a 1 x := by
      have h1 : Pstar a / (4 * a) ≤ depth a 1 x := hdy.trans hd_mono
      have h2 := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * a)).mp h1
      linarith only [h2]
    have h1mx_le1 : 1 - x ≤ 1 := by linarith only [hx0]
    calc Pstar a * (1 - x) ≤ Pstar a * 1 := mul_le_mul_of_nonneg_left h1mx_le1 hP0.le
      _ = Pstar a := mul_one _
      _ ≤ 4 * a * depth a 1 x := hmul

/-- Lower bound for `depth a 1 x` below the cold strip boundary `etaCoord P₀ x < -K log P₀`. -/
lemma depth_below_cut {a P₀ K x : ℝ} (ha : 1 ≤ a) (hP : 2 ≤ Pstar a) (hP₀ : 1 < P₀)
    (hP_half : P₀ / 2 ≤ Pstar a) (hK : 0 < K)
    (hsmall : a * (K * Real.log P₀ / (2 * P₀)) ≤ 1 / 2)
    (hsmall2 : 2 * |innerC0| ≤ K * Real.log P₀)
    (hx0 : 0 ≤ x) (hx_lt : etaCoord P₀ x < -(K * Real.log P₀)) :
    x ≤ 1 ∧ (K / 8) * Real.log P₀ ≤ depth a 1 x := by
  have ha0 : 0 < a := by linarith only [ha]
  have hP₀_pos : 0 < P₀ := by linarith only [hP₀]
  have hlog_pos : 0 < Real.log P₀ := Real.log_pos hP₀
  have hKlog : 0 < K * Real.log P₀ := mul_pos hK hlog_pos
  have hP1mx : K * Real.log P₀ / 2 ≤ P₀ * (1 - x) := by
    unfold etaCoord at hx_lt
    have h1 := le_abs_self innerC0
    have h2 := neg_abs_le innerC0
    linarith only [hx_lt, h1, h2, hsmall2]
  have h1mx_pos : 0 < 1 - x := by
    have : 0 < P₀ * (1 - x) := lt_of_lt_of_le (by positivity) hP1mx
    exact (mul_pos_iff_of_pos_left hP₀_pos).mp this
  have hx1 : x ≤ 1 := by linarith only [h1mx_pos]
  set δ := K * Real.log P₀ / (2 * P₀) with hδ_def
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_1mx : δ ≤ 1 - x := by
    rw [hδ_def, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * P₀)]
    linarith only [hP1mx]
  set xc := 1 - δ with hxc_def
  have hxc1 : xc ≤ 1 := by linarith only [hδ_pos]
  have hxc_ge_x : x ≤ xc := by linarith only [hδ_le_1mx]
  have hxc0 : 0 ≤ xc := hx0.trans hxc_ge_x
  have hge := depth_one_ge ha0.le hxc0 hxc1
  rw [Wd_one ha0] at hge
  have h1mxc : 1 - xc = δ := by rw [hxc_def]; ring
  rw [h1mxc] at hge
  have hP2 : Pstar a + 2 ≤ 2 * Pstar a := by linarith only [hP]
  have hquad : (Pstar a + 2) * a * δ ^ 2 / 2 ≤ Pstar a * δ / 2 := by
    have h1 : (Pstar a + 2) * (a * δ) ≤ (2 * Pstar a) * (1 / 2) :=
      mul_le_mul hP2 hsmall (mul_nonneg ha0.le hδ_pos.le) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 hδ_pos.le
    linarith only [h2]
  have hd_xc : Pstar a * δ / 2 ≤ depth a 1 xc := by linarith only [hge, hquad]
  have hd_mono : depth a 1 xc ≤ depth a 1 x := by
    rw [depth_one_eq_integral, depth_one_eq_integral]
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      ((thermalV_continuous a).intervalIntegrable (μ := volume) x xc)
      ((thermalV_continuous a).intervalIntegrable (μ := volume) xc 1)
    have hnn : 0 ≤ ∫ t in x..xc, thermalV a t :=
      intervalIntegral.integral_nonneg hxc_ge_x fun t ht => by
        rw [thermalV_eq_Wd]; exact Wd_nonneg ha0.le (hx0.trans ht.1)
    linarith only [hadd, hnn]
  have hlow : (K / 8) * Real.log P₀ ≤ Pstar a * δ / 2 := by
    have h1 : (P₀ / 2) * δ / 2 ≤ Pstar a * δ / 2 := by
      have := mul_le_mul_of_nonneg_right hP_half hδ_pos.le
      linarith only [this]
    have h2 : (P₀ / 2) * δ / 2 = (K / 8) * Real.log P₀ := by
      rw [hδ_def]; field_simp [hP₀_pos.ne']; ring
    linarith only [h1, h2]
  exact ⟨hx1, hlow.trans (hd_xc.trans hd_mono)⟩

/-- On `[1/2, 3/2]`, the reference fuel satisfies `f_β(x) ≤ 8 + 150 * P_β * |x - 1|` for all
sufficiently large `β` uniformly in `ν ∈ [1/2, 1]`. -/
lemma profF_strip_linear :
    ∃ β₁ : ℝ, 4 < β₁ ∧ ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ β ≥ β₁,
      ∀ x ∈ Icc (1 / 2 : ℝ) (3 / 2), profF ν β x ≤ 8 + 150 * refP ν β * |x - 1| := by
  obtain ⟨_, _, βFa, hFa⟩ := Fa_family canonColdFamily
  obtain ⟨βsm, hβsm, hsm⟩ := prof_physODE_and_smooth
  obtain ⟨βA, hA⟩ := asm_facts canonColdFamily
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  refine ⟨max (max (max βFa βsm) (max βA βZ)) 5, lt_of_lt_of_le (by norm_num) (le_max_right _ _), ?_⟩
  intro ν hν β hβ x hx
  have hβFa : βFa ≤ β :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hβ
  have hβsm' : βsm ≤ β :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hβ
  have hβA' : βA ≤ β :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hβ
  have hβZ' : βZ ≤ β :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hβ
  obtain ⟨hy, hy0⟩ := hZ β hβZ' ν hν
  have hAF := hA β hβA' ν hν _ hy hy0
  have hP_pos : 0 < refP ν β := hAF.Pb_pos
  have hf1 : profF ν β 1 ≤ 8 := by
    have h1 := (hAF.f_envelope (by norm_num : (0 : ℝ) ≤ 1)).2 le_rfl
    have h2 : (1 + (1 : ℝ)) ^ ((1 : ℝ) / 4) ≤ 2 := by
      rw [show (1 + 1 : ℝ) = 2 by norm_num]
      calc (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ (16 : ℝ) ^ ((1 : ℝ) / 4) :=
            Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
        _ = 2 := by
            rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
              ← Real.rpow_mul (by norm_num)]; norm_num
    have heq : profF ν β 1 = asmF canonK canonK' β ν (mZero canonK canonK' β ν) 1 := by
      unfold profF; rw [abs_of_nonneg zero_le_one]
    rw [heq]
    nlinarith only [h1, h2]
  have hderiv_bd : ∀ z ∈ Icc (1 / 2 : ℝ) (3 / 2), |profF' ν β z| ≤ 150 * refP ν β := by
    intro z hz
    have h1 := ((hFa β hβFa ν hν).1 z (by linarith only [hz.1])).1
    have hEq : profF' ν β z = asmF' canonK canonK' β ν (mZero canonK canonK' β ν) z := by
      unfold profF'; rw [ite_eq_left_iff.mpr fun h => absurd (by linarith only [hz.1] : 0 ≤ z) h]
    rw [hEq]
    have hz_pos : 0 < z := by linarith only [hz.1]
    rw [abs_mul, abs_of_pos hz_pos] at h1
    change z * |asmF' canonK canonK' β ν (mZero canonK canonK' β ν) z| ≤ 30 * refP ν β * (1 + z) at h1
    have h2 : 30 * refP ν β * (1 + z) ≤ 75 * refP ν β := by nlinarith only [hz.2, hP_pos]
    have h3 : (1 / 2 : ℝ) * |asmF' canonK canonK' β ν (mZero canonK canonK' β ν) z| ≤
        z * |asmF' canonK canonK' β ν (mZero canonK canonK' β ν) z| :=
      mul_le_mul_of_nonneg_right hz.1 (abs_nonneg _)
    linarith only [h1, h2, h3]
  have hmv := (convex_Icc (1 / 2 : ℝ) (3 / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := profF ν β) (f' := profF' ν β) (C := 150 * refP ν β)
    (fun z _ => ((hsm ν hν β hβsm').1 z).1.hasDerivWithinAt)
    (fun z hz => by rw [Real.norm_eq_abs]; exact hderiv_bd z hz)
    (show (1 : ℝ) ∈ Icc (1 / 2 : ℝ) (3 / 2) by constructor <;> norm_num) hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
  linarith only [hf1, (abs_le.mp hmv).2]

/-- Strictly increasing `refA` and bi-Lipschitz comparison with `log β` on `[βS, ∞)`. -/
lemma refA_log_lip :
    ∃ β₁ : ℝ, 4 < β₁ ∧ ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      StrictMonoOn (refA ν) (Ici β₁) ∧
      ∀ β₁' β₂' : ℝ, β₁ ≤ β₁' → β₁ ≤ β₂' →
        (19 / 10 : ℝ) * |Real.log β₂' - Real.log β₁'| ≤ |refA ν β₂' - refA ν β₁'| ∧
        |refA ν β₂' - refA ν β₁'| ≤ (21 / 10 : ℝ) * |Real.log β₂' - Real.log β₁'| := by
  obtain ⟨βS, hβS, hS⟩ := ref_scale_bounds
  refine ⟨βS, hβS, fun ν hν => ?_⟩
  have hderiv : ∀ r ≥ Real.log βS,
      HasDerivAt (fun t => refA ν (Real.exp t))
        (Real.exp r * deriv (refA ν) (Real.exp r)) r ∧
      (19 / 10 : ℝ) ≤ Real.exp r * deriv (refA ν) (Real.exp r) ∧
      Real.exp r * deriv (refA ν) (Real.exp r) ≤ 21 / 10 := by
    intro r hr
    have hβ : βS ≤ Real.exp r := by
      rw [← Real.exp_log (by linarith only [hβS] : 0 < βS)]
      exact Real.exp_le_exp.mpr hr
    have hsc := hS ν hν (Real.exp r) hβ
    have hd := hsc.2.2.2.2.2.2.2.2.1.comp r (Real.hasDerivAt_exp r)
    refine ⟨hd.congr_deriv (by ring), hsc.2.2.2.2.2.2.2.2.2.1, hsc.2.2.2.2.2.2.2.2.2.2.1⟩
  have hstr : StrictMonoOn (refA ν) (Ici βS) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici βS)
    · intro β hβ
      exact (hS ν hν β hβ).2.2.2.2.2.2.2.2.1.continuousAt.continuousWithinAt
    · intro β hβ
      rw [interior_Ici] at hβ
      have hβ_gt : βS < β := hβ
      have hsc := hS ν hν β hβ_gt.le
      have hβ0 : 0 < β := by linarith only [hβS, hβ_gt]
      have hmul : 0 < β * deriv (refA ν) β := by linarith only [hsc.2.2.2.2.2.2.2.2.2.1]
      exact (mul_pos_iff_of_pos_left hβ0).mp hmul
  refine ⟨hstr, fun β₁' β₂' h₁ h₂ => ?_⟩
  have h1_pos : 0 < β₁' := by linarith only [hβS, h₁]
  have h2_pos : 0 < β₂' := by linarith only [hβS, h₂]
  set r₁ := Real.log β₁'
  set r₂ := Real.log β₂'
  have hr₁ : Real.log βS ≤ r₁ := Real.log_le_log (by linarith only [hβS]) h₁
  have hr₂ : Real.log βS ≤ r₂ := Real.log_le_log (by linarith only [hβS]) h₂
  have hup : |refA ν β₂' - refA ν β₁'| ≤ (21 / 10 : ℝ) * |r₂ - r₁| := by
    have hmv := (convex_Ici (Real.log βS)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun r => refA ν (Real.exp r))
      (f' := fun r => Real.exp r * deriv (refA ν) (Real.exp r))
      (C := 21 / 10)
      (fun r hr => (hderiv r hr).1.hasDerivWithinAt)
      (fun r hr => by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith only [(hderiv r hr).2.1], (hderiv r hr).2.2⟩)
      hr₁ hr₂
    simpa [Real.norm_eq_abs, r₁, r₂, Real.exp_log h1_pos, Real.exp_log h2_pos] using hmv
  have hlo : (19 / 10 : ℝ) * |r₂ - r₁| ≤ |refA ν β₂' - refA ν β₁'| := by
    have hord : ∀ a b : ℝ, Real.log βS ≤ a → a ≤ b →
        (19 / 10 : ℝ) * (b - a) ≤ refA ν (Real.exp b) - refA ν (Real.exp a) := by
      intro a b ha hab
      have hmono : MonotoneOn (fun r => refA ν (Real.exp r) - (19 / 10 : ℝ) * r) (Icc a b) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
        · intro r hr
          exact ((hderiv r (ha.trans hr.1)).1.fun_sub ((hasDerivAt_id' r).const_mul _)).continuousAt.continuousWithinAt
        · intro r hr
          rw [interior_Icc] at hr
          exact ((hderiv r (ha.trans hr.1.le)).1.fun_sub ((hasDerivAt_id' r).const_mul _)).differentiableAt.differentiableWithinAt
        · intro r hr
          rw [interior_Icc] at hr
          have hd := (hderiv r (ha.trans hr.1.le)).1.fun_sub ((hasDerivAt_id' r).const_mul (19 / 10 : ℝ))
          rw [hd.deriv]
          linarith only [(hderiv r (ha.trans hr.1.le)).2.1]
      have hval := hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
      linarith only [hval]
    rcases le_total r₁ r₂ with hle | hle
    · have h := hord r₁ r₂ hr₁ hle
      rw [Real.exp_log h1_pos, Real.exp_log h2_pos] at h
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact h.trans (le_abs_self _)
    · have h := hord r₂ r₁ hr₂ hle
      rw [Real.exp_log h1_pos, Real.exp_log h2_pos] at h
      rw [abs_sub_comm r₂ r₁, abs_of_nonneg (sub_nonneg.mpr hle), abs_sub_comm]
      exact h.trans (le_abs_self _)
  exact ⟨hlo, hup⟩

/-- Elementary `xNorm` domination under pointwise `|f x| ≤ g x` on `(0, ∞)`. -/
lemma xNorm_mono_Ioi {a : ℝ} {f g : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hg : IntegrableOn (fun x => g x ^ 2 * gw a x) (Ioi 0))
    (hle : ∀ x ∈ Ioi (0 : ℝ), |f x| ≤ g x) :
    IntegrableOn (fun x => f x ^ 2 * gw a x) (Ioi 0) ∧ xNorm a f ≤ xNorm a g := by
  have hfm : AEStronglyMeasurable (fun x => f x ^ 2 * gw a x) (volume.restrict (Ioi 0)) :=
    (hf.pow 2).mul (continuous_gw a).aestronglyMeasurable
  have hpt : ∀ x ∈ Ioi (0 : ℝ), f x ^ 2 * gw a x ≤ g x ^ 2 * gw a x := fun x hx => by
    have hsq : f x ^ 2 ≤ g x ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hle x hx) 2
    exact mul_le_mul_of_nonneg_right hsq (gw_pos a x).le
  have hIf : IntegrableOn (fun x => f x ^ 2 * gw a x) (Ioi 0) := by
    refine Integrable.mono' hg hfm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a x).le)]
    exact hpt x hx
  exact ⟨hIf, Real.sqrt_le_sqrt (setIntegral_mono_on hIf hg measurableSet_Ioi hpt)⟩

/-- Elementary `xNorm` sum bound with factor `2`: `(h₁ + h₂)^2 ≤ 2 h₁^2 + 2 h₂^2`. -/
lemma xNorm_add_le_two {a : ℝ} {h₁ h₂ : ℝ → ℝ}
    (hm₁ : AEStronglyMeasurable h₁ (volume.restrict (Ioi 0)))
    (hm₂ : AEStronglyMeasurable h₂ (volume.restrict (Ioi 0)))
    (hi₁ : IntegrableOn (fun x => h₁ x ^ 2 * gw a x) (Ioi 0))
    (hi₂ : IntegrableOn (fun x => h₂ x ^ 2 * gw a x) (Ioi 0)) :
    IntegrableOn (fun x => (h₁ x + h₂ x) ^ 2 * gw a x) (Ioi 0) ∧
    xNorm a (fun x => h₁ x + h₂ x) ≤ 2 * (xNorm a h₁ + xNorm a h₂) := by
  have hdom : IntegrableOn (fun x => 2 * (h₁ x ^ 2 * gw a x) + 2 * (h₂ x ^ 2 * gw a x)) (Ioi 0) :=
    (hi₁.const_mul 2).add (hi₂.const_mul 2)
  have hfm : AEStronglyMeasurable (fun x => (h₁ x + h₂ x) ^ 2 * gw a x) (volume.restrict (Ioi 0)) :=
    ((hm₁.add hm₂).pow 2).mul (continuous_gw a).aestronglyMeasurable
  have hpt : ∀ x, (h₁ x + h₂ x) ^ 2 * gw a x ≤ 2 * (h₁ x ^ 2 * gw a x) + 2 * (h₂ x ^ 2 * gw a x) := by
    intro x
    have hsq : (h₁ x + h₂ x) ^ 2 ≤ 2 * h₁ x ^ 2 + 2 * h₂ x ^ 2 := by
      have : 0 ≤ (h₁ x - h₂ x) ^ 2 := sq_nonneg _
      linarith only [this]
    have hg := (gw_pos a x).le
    calc (h₁ x + h₂ x) ^ 2 * gw a x ≤ (2 * h₁ x ^ 2 + 2 * h₂ x ^ 2) * gw a x :=
          mul_le_mul_of_nonneg_right hsq hg
      _ = 2 * (h₁ x ^ 2 * gw a x) + 2 * (h₂ x ^ 2 * gw a x) := by ring
  have hI : IntegrableOn (fun x => (h₁ x + h₂ x) ^ 2 * gw a x) (Ioi 0) := by
    refine Integrable.mono' hdom hfm (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a x).le)]
    exact hpt x
  refine ⟨hI, ?_⟩
  have hint : ∫ x in Ioi (0 : ℝ), (h₁ x + h₂ x) ^ 2 * gw a x ≤
      2 * (∫ x in Ioi (0 : ℝ), h₁ x ^ 2 * gw a x) + 2 * (∫ x in Ioi (0 : ℝ), h₂ x ^ 2 * gw a x) := by
    have h1 := setIntegral_mono_on hI hdom measurableSet_Ioi fun x _ => hpt x
    rw [integral_add (hi₁.const_mul 2) (hi₂.const_mul 2), integral_const_mul, integral_const_mul] at h1
    exact h1
  have hI1 : 0 ≤ ∫ x in Ioi (0 : ℝ), h₁ x ^ 2 * gw a x :=
    setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (gw_pos a x).le
  have hI2 : 0 ≤ ∫ x in Ioi (0 : ℝ), h₂ x ^ 2 * gw a x :=
    setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (gw_pos a x).le
  have hsq2 : √2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  unfold xNorm
  calc √(∫ x in Ioi (0 : ℝ), (h₁ x + h₂ x) ^ 2 * gw a x)
      ≤ √(2 * (∫ x in Ioi (0 : ℝ), h₁ x ^ 2 * gw a x) + 2 * (∫ x in Ioi (0 : ℝ), h₂ x ^ 2 * gw a x)) :=
        Real.sqrt_le_sqrt hint
    _ ≤ √(2 * (∫ x in Ioi (0 : ℝ), h₁ x ^ 2 * gw a x)) +
        √(2 * (∫ x in Ioi (0 : ℝ), h₂ x ^ 2 * gw a x)) :=
        sqrt_add_le_sqrt_add (by positivity) (by positivity)
    _ = √2 * (√(∫ x in Ioi (0 : ℝ), h₁ x ^ 2 * gw a x) +
        √(∫ x in Ioi (0 : ℝ), h₂ x ^ 2 * gw a x)) := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num)]; ring
    _ ≤ 2 * (√(∫ x in Ioi (0 : ℝ), h₁ x ^ 2 * gw a x) +
        √(∫ x in Ioi (0 : ℝ), h₂ x ^ 2 * gw a x)) :=
        mul_le_mul_of_nonneg_right hsq2 (by positivity)

/-- `GaussianReserve.reserve_transfer` lifted to `AEStronglyMeasurable` functions on `(0, ∞)`. -/
lemma reserve_transfer_aemeas {H C c₁ c₂ : ℝ} (hH : 0 < H) (hC : 0 ≤ C) (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) :
    ∃ a₀ : ℝ, 4 ≤ a₀ ∧ ∀ {as at' Pt : ℝ} {E u : ℝ → ℝ}, a₀ ≤ at' → |as - at'| ≤ 1 →
      c₁ * Real.exp (at' / 2) ≤ Pt → Pt ≤ c₂ * √at' * Real.exp (at' / 2) →
      Measurable E → AEStronglyMeasurable u (volume.restrict (Ioi 0)) →
      (∀ x, 0 ≤ x → 0 ≤ E x) →
      (∀ x, 1 ≤ x → E x ≤ C * Pt ^ 2 / (1 + x) ^ 2) →
      IntegrableOn (fun x => E x * u x ^ 2 * gw at' x) (Ioi 0) →
      IntegrableOn (fun x => u x ^ 2 * gw (at' / 2) x) (Ioi 0) →
      IntegrableOn (fun x => E x * u x ^ 2 * gw as x) (Ioi 0) ∧
        √(∫ x in Ioi 0, E x * u x ^ 2 * gw as x) ≤
          Real.exp (reserveRadius H ^ 2 / 4) * √(∫ x in Ioi 0, E x * u x ^ 2 * gw at' x) +
            Pt ^ (-H) * √(∫ x in Ioi 0, u x ^ 2 * gw (at' / 2) x) := by
  obtain ⟨a₀, ha₀, htr⟩ := reserve_transfer hH hC hc₁ hc₂
  refine ⟨a₀, ha₀, fun {as at' Pt E u} hat hdiff hlow hup hE hu hE0 hEhot hIt hJt => ?_⟩
  let u' := hu.mk u
  have hu'_meas : Measurable u' := hu.stronglyMeasurable_mk.measurable
  have hae : u =ᵐ[volume.restrict (Ioi 0)] u' := hu.ae_eq_mk
  have hae_E : ∀ b, (fun x => E x * u x ^ 2 * gw b x) =ᵐ[volume.restrict (Ioi 0)]
      (fun x => E x * u' x ^ 2 * gw b x) := fun b => by
    filter_upwards [hae] with x hx; simp only [hx]
  have hae_g : ∀ b, (fun x => u x ^ 2 * gw b x) =ᵐ[volume.restrict (Ioi 0)]
      (fun x => u' x ^ 2 * gw b x) := fun b => by
    filter_upwards [hae] with x hx; simp only [hx]
  obtain ⟨hI', hbd'⟩ := htr hat hdiff hlow hup hE hu'_meas hE0 hEhot
    (hIt.congr (hae_E at')) (hJt.congr (hae_g (at' / 2)))
  refine ⟨hI'.congr (hae_E as).symm, ?_⟩
  rw [integral_congr_ae (hae_E as), integral_congr_ae (hae_E at'), integral_congr_ae (hae_g (at' / 2))]
  exact hbd'

/-- `GaussianReserve.reserve_embedding` lifted to `AEStronglyMeasurable` functions on `(0, ∞)`. -/
lemma reserve_embedding_aemeas {as at' : ℝ} {u : ℝ → ℝ} (hat : 2 ≤ at') (hdiff : |as - at'| ≤ 1)
    (hu : AEStronglyMeasurable u (volume.restrict (Ioi 0)))
    (hi : IntegrableOn (fun x => u x ^ 2 * gw (at' / 2) x) (Ioi 0)) :
    IntegrableOn (fun x => u x ^ 2 * gw as x) (Ioi 0) ∧
      √(∫ x in Ioi 0, u x ^ 2 * gw as x) ≤ √(∫ x in Ioi 0, u x ^ 2 * gw (at' / 2) x) := by
  let u' := hu.mk u
  have hu'_meas : Measurable u' := hu.stronglyMeasurable_mk.measurable
  have hae : u =ᵐ[volume.restrict (Ioi 0)] u' := hu.ae_eq_mk
  have hae_g : ∀ b, (fun x => u x ^ 2 * gw b x) =ᵐ[volume.restrict (Ioi 0)]
      (fun x => u' x ^ 2 * gw b x) := fun b => by
    filter_upwards [hae] with x hx; simp only [hx]
  obtain ⟨hI', hbd'⟩ := reserve_embedding hat hdiff hu'_meas (hi.congr (hae_g (at' / 2)))
  refine ⟨hI'.congr (hae_g as).symm, ?_⟩
  rw [integral_congr_ae (hae_g as), integral_congr_ae (hae_g (at' / 2))]
  exact hbd'

/-- Scaling property of `xNorm`: `xNorm a (c * f) = |c| * xNorm a f`. -/
lemma xNorm_const_mul (a c : ℝ) (f : ℝ → ℝ) :
    xNorm a (fun x => c * f x) = |c| * xNorm a f := by
  unfold xNorm
  have heq : (fun x => (c * f x) ^ 2 * gw a x) = fun x => c ^ 2 * (f x ^ 2 * gw a x) := by
    funext x; ring
  rw [heq, integral_const_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Integrability of `c * f` squared against `gw a`. -/
lemma integrableOn_const_mul_sq {a c : ℝ} {f : ℝ → ℝ}
    (hf : IntegrableOn (fun x => f x ^ 2 * gw a x) (Ioi 0)) :
    IntegrableOn (fun x => (c * f x) ^ 2 * gw a x) (Ioi 0) := by
  have heq : (fun x => (c * f x) ^ 2 * gw a x) = fun x => c ^ 2 * (f x ^ 2 * gw a x) := by
    funext x; ring
  rw [heq]; exact hf.const_mul (c ^ 2)

/-! ### 2. Repaired `#6 reactbridgev5:near` (`reactbridgev5_near_statement''`) and unconditional proof -/

/-- **Repaired Theorem `reactbridgev5:near` (paper line 21741).**
Adds `AEStronglyMeasurable Wu (volume.restrict (Ioi 0))` and
`AEStronglyMeasurable Wv (volume.restrict (Ioi 0))` to `DynStmtR2.reactbridgev5_near_statement'`,
ruling out Vitali-set sign counterexamples where `Wu^2 = 1` is integrable while the cross term
in `Hts^2` is non-measurable. -/
def reactbridgev5_near_statement'' (ν : ℝ) : Prop :=
  1 / 2 ≤ ν → ν < 1 →
  ∀ H : ℝ, 0 < H →
    ∃ (KH : ℝ) (NH : PosPoly) (βstar : ℝ), 0 < KH ∧ 1 < βstar ∧
      ∀ (βs βt : ℝ), βstar ≤ βs → βstar ≤ βt → |refA ν βs - refA ν βt| ≤ 1 →
        ∀ (Wu Wv : ℝ → ℝ),
          let as := refA ν βs
          let at' := refA ν βt
          let Ps := refP ν βs
          let Pt := refP ν βt
          let Es := profEvalE ν βs
          let Et := profEvalE ν βt
          let fs := profF ν βs
          let ft := profF ν βt
          AEStronglyMeasurable Wu (volume.restrict (Ioi 0)) →
          AEStronglyMeasurable Wv (volume.restrict (Ioi 0)) →
          BddAbove ((fun x => |Wv x|) '' stripSet Pt KH) →
          IntegrableOn (fun x => (√(Et x) * Wu x) ^ 2 * gw at' x) (Ioi 0) →
          IntegrableOn (fun x => Wu x ^ 2 * gwHalf at' x) (Ioi 0) →
          IntegrableOn (fun x => Wv x ^ 2 * gwHalf at' x) (Ioi 0) →
          let δ := |Real.log βt - Real.log βs|
          let Hts := fun x => (√(Es x))⁻¹ * ((Et x - Es x) * Wu x + (Et x * ft x - Es x * fs x) * Wv x)
          IntegrableOn (fun x => Hts x ^ 2 * gw as x) (Ioi 0) ∧
          xNorm as Hts ≤
            NH.eval as * δ * Real.exp (NH.eval as * Ps * δ) * reactBridgeZ ν βt H KH Wu Wv

/-- On `ℝ`, `⨆ x ∈ S, f x = sSup (f '' S)` whenever `f ≥ 0` on `S` and `f '' S` is bounded above. -/
private lemma iSup_mem_eq_sSup_image_nonneg {S : Set ℝ} {f : ℝ → ℝ}
    (hf : ∀ x ∈ S, 0 ≤ f x) (hbdd : BddAbove (f '' S)) :
    (⨆ x ∈ S, f x) = sSup (f '' S) := by
  by_cases hS : S.Nonempty
  · have hbdd_i : BddAbove (range fun x => ⨆ (_ : x ∈ S), f x) := by
      obtain ⟨M, hM⟩ := hbdd
      refine ⟨max M 0, ?_⟩
      rintro _ ⟨x, rfl⟩
      by_cases hx : x ∈ S
      · dsimp only; rw [ciSup_pos hx]; exact (hM ⟨x, hx, rfl⟩).trans (le_max_left _ _)
      · dsimp only; rw [ciSup_neg hx, Real.sSup_empty]; exact le_max_right _ _
    apply le_antisymm
    · refine ciSup_le fun x => ?_
      by_cases hx : x ∈ S
      · rw [ciSup_pos hx]; exact le_csSup hbdd ⟨x, hx, rfl⟩
      · rw [ciSup_neg hx, Real.sSup_empty]
        exact Real.sSup_nonneg fun _ ⟨y, hy, hyEq⟩ => hyEq ▸ hf y hy
    · refine csSup_le (hS.image f) ?_
      rintro _ ⟨x, hx, rfl⟩
      have h1 := le_ciSup hbdd_i x
      rwa [ciSup_pos hx] at h1
  · rw [Set.not_nonempty_iff_eq_empty] at hS
    subst hS
    simp only [Set.image_empty, Real.sSup_empty, Set.mem_empty_iff_false, Real.iSup_of_isEmpty,
      Real.iSup_const_zero]

/-- Elementary bound `(1 + x) * exp (-x^2 / 4) ≤ 10` for all `x ≥ 0`. -/
private lemma one_add_mul_exp_neg_sq_div_four {x : ℝ} (hx : 0 ≤ x) :
    (1 + x) * Real.exp (-(x ^ 2 / 4)) ≤ 10 := by
  have h1 : Real.exp (-(x ^ 2 / 4)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [sq_nonneg x])
  rcases le_or_gt x 8 with h8 | h8
  · calc (1 + x) * Real.exp (-(x ^ 2 / 4)) ≤ (1 + x) * 1 :=
          mul_le_mul_of_nonneg_left h1 (by linarith only [hx])
      _ ≤ 10 := by linarith only [h8]
  · have h2 : 1 + x ^ 2 / 4 ≤ Real.exp (x ^ 2 / 4) := by linarith only [Real.add_one_le_exp (x ^ 2 / 4)]
    have h3 : 1 + x ≤ 1 + x ^ 2 / 4 := by nlinarith only [h8]
    have h4 : (1 + x) * Real.exp (-(x ^ 2 / 4)) ≤ Real.exp (x ^ 2 / 4) * Real.exp (-(x ^ 2 / 4)) :=
      mul_le_mul_of_nonneg_right (h3.trans h2) (Real.exp_pos _).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h4
    linarith only [h4]

set_option maxHeartbeats 2400000 in
/-- Pointwise 4-region temperature MVT bound factored out of `reactbridgev5_near_of`. -/
private lemma reactbridge_near_temp_pt {ν H KH : ℝ}
    (hν : ν ∈ Icc (1 / 2 : ℝ) 1) (hH : 0 < H)
    (hKH_hot : 400 * (H + 3) ≤ KH)
    (hKH_cold : 8 * (H + 4) / (Real.exp (-(11 / 20)) - 1 / 2) ≤ KH) :
    ∃ βtmp : ℝ, 1 < βtmp ∧
      ∀ βs βt : ℝ, βtmp ≤ βs → βtmp ≤ βt → |refA ν βs - refA ν βt| ≤ 1 →
        let as := refA ν βs
        let at' := refA ν βt
        let Ps := refP ν βs
        let Pt := refP ν βt
        let Es := profEvalE ν βs
        let Et := profEvalE ν βt
        let fs := profF ν βs
        let ft := profF ν βt
        let δ := |Real.log βt - Real.log βs|
        let B_strip := 10 ^ 15 * (1 + |innerC0| + KH) ^ 2 * (1 + as) ^ 2
        ∀ x ≥ (0 : ℝ),
          (x ∈ stripSet Pt KH → |Et x * ft x - Es x * fs x| / √(Es x) ≤ B_strip * Ps * δ) ∧
          (x ∉ stripSet Pt KH → x ≤ 2 → |Et x * ft x - Es x * fs x| / √(Es x) ≤ Pt ^ (-H) * δ) ∧
          (2 ≤ x → |Et x * ft x - Es x * fs x| / √(Es x) * √(gw as x) ≤
            Pt ^ (-H) * δ * √(gw (at' / 2) x)) := by
  have hνpos : 0 < ν := by linarith only [hν.1]
  have hKH_pos : 0 < KH := lt_of_lt_of_le (by positivity) hKH_hot
  obtain ⟨βS, hβS, hS⟩ := ref_scale_bounds
  obtain ⟨βA, hβA, hLipA⟩ := refA_log_lip
  obtain ⟨βTh, hTh⟩ := thermal_shapes canonColdFamily
  obtain ⟨βHr, hκ_gt, hHr⟩ := thermal_halfratio canonColdFamily
  obtain ⟨βPm, hPm⟩ := param_functions canonColdFamily
  obtain ⟨βAs, hAs⟩ := ProfileC1.assemblev3_theorem canonColdFamily
  obtain ⟨βF, hβF, hFu⟩ := profF_global_upper
  obtain ⟨βSt, hβSt, hSt⟩ := profF_strip_linear
  set θ : ℝ := Real.exp (-(11 / 20)) - 1 / 2 with hθ_def
  have hθ_pos : 0 < θ := by rw [hθ_def]; linarith only [hκ_gt]
  obtain ⟨Qsmall, hQsmall_eval⟩ : ∃ P : PosPoly, ∀ a, P.eval a =
      (200 * (1 + |innerC0| + KH) + 1) * (1 + a) ^ 2 :=
    ⟨PosPoly.oneAddPow (200 * (1 + |innerC0| + KH) + 1) (by positivity) 2,
      fun a => by simp only [PosPoly.eval_oneAddPow]⟩
  obtain ⟨βsm1, hβsm1, hsm1⟩ := posPoly_refA_mul_rpow_neg_le Qsmall one_pos (show (0 : ℝ) < 1 / 4 by norm_num)
  have htend_exp := tendsto_exp_mul_div_rpow_atTop (H + 1) (1 / 200 : ℝ) (by norm_num)
  obtain ⟨Pexp, hPexp⟩ := (htend_exp.eventually_ge_atTop (410000 : ℝ)).exists_forall_of_atTop
  set β_lo1 := max (max (max βS βA) (max βTh βHr)) (max (max βPm βAs) (max βF βSt))
  set β_lo2 := max (max βsm1 (10 ^ 15 : ℝ)) (max (Pexp + 100) (Real.exp (2 * |innerC0| + 100)))
  set βtmp := max (max β_lo1 β_lo2) 100
  have hβtmp_gt1 : 1 < βtmp := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  refine ⟨βtmp, hβtmp_gt1, ?_⟩
  intro βs βt hβs hβt hdiff
  dsimp only
  set as := refA ν βs with has_def
  set at' := refA ν βt with hat_def
  set Ps := refP ν βs with hPs_def
  set Pt := refP ν βt with hPt_def
  set Es := profEvalE ν βs
  set Et := profEvalE ν βt
  set fs := profF ν βs
  set ft := profF ν βt
  set δ := |Real.log βt - Real.log βs|
  set B_strip : ℝ := 10 ^ 15 * (1 + |innerC0| + KH) ^ 2 * (1 + as) ^ 2
  have hβ_ge : ∀ βr, βtmp ≤ βr →
      βS ≤ βr ∧ βA ≤ βr ∧ βTh ≤ βr ∧ βHr ≤ βr ∧ βPm ≤ βr ∧ βAs ≤ βr ∧ βF ≤ βr ∧ βSt ≤ βr ∧
      βsm1 ≤ βr ∧ (10 ^ 15 : ℝ) ≤ βr ∧ Pexp + 100 ≤ βr ∧
      Real.exp (2 * |innerC0| + 100) ≤ βr ∧ 100 ≤ βr := by
    intro βr hβr
    have h1 : β_lo1 ≤ βr := le_trans ((le_max_left _ _).trans (le_max_left _ _)) hβr
    have h2 : β_lo2 ≤ βr := le_trans ((le_max_right _ _).trans (le_max_left _ _)) hβr
    have h11 : max (max βS βA) (max βTh βHr) ≤ βr := (le_max_left _ _).trans h1
    have h12 : max (max βPm βAs) (max βF βSt) ≤ βr := (le_max_right _ _).trans h1
    exact ⟨le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h11,
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h11,
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h11,
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h11,
      le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h12,
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h12,
      le_trans ((le_max_left _ _).trans (le_max_right _ _)) h12,
      le_trans ((le_max_right _ _).trans (le_max_right _ _)) h12,
      le_trans ((le_max_left _ _).trans (le_max_left _ _)) h2,
      le_trans ((le_max_right _ _).trans (le_max_left _ _)) h2,
      le_trans ((le_max_left _ _).trans (le_max_right _ _)) h2,
      le_trans ((le_max_right _ _).trans (le_max_right _ _)) h2,
      (le_max_right _ _).trans hβr⟩
  have hβs_all := hβ_ge βs hβs
  have hβt_all := hβ_ge βt hβt
  have hsc_s := hS ν hν βs hβs_all.1
  have hsc_t := hS ν hν βt hβt_all.1
  rw [← has_def, ← hPs_def] at hsc_s
  rw [← hat_def, ← hPt_def] at hsc_t
  have has50 : 50000 ≤ as := hsc_s.1
  have hat50 : 50000 ≤ at' := hsc_t.1
  have has_pos : 0 < as := by linarith only [has50]
  have hat_pos : 0 < at' := by linarith only [hat50]
  have hβs_pos : 0 < βs := by linarith only [hβs_all.2.2.2.2.2.2.2.2.2.2.2.2]
  have hβt_pos : 0 < βt := by linarith only [hβt_all.2.2.2.2.2.2.2.2.2.2.2.2]
  have hPs_ge : 10 ^ 15 ≤ Ps := le_trans hβs_all.2.2.2.2.2.2.2.2.2.1 hsc_s.2.2.2.2.2.1
  have hPt_ge : 10 ^ 15 ≤ Pt := le_trans hβt_all.2.2.2.2.2.2.2.2.2.1 hsc_t.2.2.2.2.2.1
  have hPs_pos : 0 < Ps := by linarith only [hPs_ge]
  have hPt_pos : 0 < Pt := by linarith only [hPt_ge]
  have hPt_gt1 : 1 < Pt := by linarith only [hPt_ge]
  have hPt_Pexp : Pexp ≤ Pt := by
    have h1 := hsc_t.2.2.2.2.2.1
    have h2 := hβt_all.2.2.2.2.2.2.2.2.2.2.1
    linarith only [h1, h2]
  have hlogPt_ge : 2 * |innerC0| + 100 ≤ Real.log Pt := by
    have h1 : Real.exp (2 * |innerC0| + 100) ≤ Pt :=
      hβt_all.2.2.2.2.2.2.2.2.2.2.2.1.trans hsc_t.2.2.2.2.2.1
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hlogPt_le : Real.log Pt ≤ 3 * at' := by
    have h1 := Real.log_le_log hPt_pos hsc_t.2.2.2.2.1
    rw [Real.log_mul (by positivity) hat_pos.ne', Real.log_mul (by norm_num) hβt_pos.ne'] at h1
    have h2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have h3 : Real.log at' ≤ at' := (Real.log_le_sub_one_of_pos hat_pos).trans (by linarith only [])
    linarith only [h1, h2, h3, hsc_t.1, hsc_t.2.1]
  have hPst_near : Ps / 2 ≤ Pt ∧ Pt ≤ 2 * Ps :=
    Pstar_near_bounds (by linarith only [has50]) (by linarith only [hat50]) (by rwa [abs_sub_comm])
  have hat_le_as1 : at' ≤ as + 1 := by linarith only [(abs_le.mp hdiff).1]
  have has_le_at1 : as ≤ at' + 1 := by linarith only [(abs_le.mp hdiff).2]
  have hd_strip_small : (1 + as) * ((|innerC0| + KH * Real.log Pt) / Pt) ≤ 1 / 4 ∧
      (|innerC0| + KH * Real.log Pt) / Pt ≤ 1 / 4 := by
    have h1 := hsm1 ν hν βt hβt_all.2.2.2.2.2.2.2.2.1
    rw [← hat_def, hQsmall_eval, Real.rpow_neg_one, ← div_eq_mul_inv] at h1
    have hnum : (1 + as) * (|innerC0| + KH * Real.log Pt) ≤
        (200 * (1 + |innerC0| + KH) + 1) * (1 + at') ^ 2 := by
      have h1as : 1 + as ≤ 2 * (1 + at') := by linarith only [has_le_at1, hat_pos]
      have h2 : |innerC0| + KH * Real.log Pt ≤ (1 + |innerC0| + KH) * (3 * (1 + at')) := by
        nlinarith only [hlogPt_le, hKH_pos, hat_pos, abs_nonneg innerC0]
      have hlog_nn : 0 ≤ Real.log Pt := Real.log_nonneg hPt_gt1.le
      have hmul := mul_le_mul h1as h2 (by positivity) (by positivity)
      have hrew : 2 * (1 + at') * ((1 + |innerC0| + KH) * (3 * (1 + at'))) =
          6 * (1 + |innerC0| + KH) * (1 + at') ^ 2 := by ring
      have hsq : 0 ≤ (1 + |innerC0| + KH) * (1 + at') ^ 2 := by positivity
      have hsq2 : 0 ≤ (1 + at') ^ 2 := sq_nonneg _
      linarith only [hmul, hrew, hsq, hsq2]
    have hle1 : (1 + as) * ((|innerC0| + KH * Real.log Pt) / Pt) ≤ 1 / 4 := by
      rw [← mul_div_assoc]
      calc (1 + as) * (|innerC0| + KH * Real.log Pt) / Pt
          ≤ (200 * (1 + |innerC0| + KH) + 1) * (1 + at') ^ 2 / Pt :=
            div_le_div_of_nonneg_right hnum hPt_pos.le
        _ ≤ (200 * (1 + |innerC0| + KH) + 1) * (1 + at') ^ 2 / βt :=
            div_le_div_of_nonneg_left (by positivity) hβt_pos hsc_t.2.2.2.2.2.1
        _ ≤ 1 / 4 := h1
    have hle2 : (|innerC0| + KH * Real.log Pt) / Pt ≤ 1 / 4 := by
      have hnn : 0 ≤ (|innerC0| + KH * Real.log Pt) / Pt := by
        have := Real.log_nonneg hPt_gt1.le; positivity
      have h1as : 1 ≤ 1 + as := by linarith only [has_pos]
      nlinarith only [hle1, hnn, h1as]
    exact ⟨hle1, hle2⟩
  set bs := Real.log βs
  set bt := Real.log βt
  have hinter : ∀ r ∈ uIcc bs bt,
      βtmp ≤ Real.exp r ∧
      |refA ν (Real.exp r) - as| ≤ 1 ∧
      |refA ν (Real.exp r) - at'| ≤ 1 ∧
      Ps / 2 ≤ refP ν (Real.exp r) ∧ refP ν (Real.exp r) ≤ 2 * Ps ∧
      Pt / 2 ≤ refP ν (Real.exp r) ∧ refP ν (Real.exp r) ≤ 2 * Pt := by
    intro r hr
    have hβr_ge : βtmp ≤ Real.exp r := by
      have hmin : Real.log βtmp ≤ r := by
        have h1 : Real.log βtmp ≤ bs := Real.log_le_log (by linarith only [hβtmp_gt1]) hβs
        have h2 : Real.log βtmp ≤ bt := Real.log_le_log (by linarith only [hβtmp_gt1]) hβt
        rw [mem_uIcc] at hr
        rcases hr with ⟨hl, _⟩ | ⟨hl, _⟩ <;> linarith only [hl, h1, h2]
      calc βtmp = Real.exp (Real.log βtmp) := (Real.exp_log (by linarith only [hβtmp_gt1])).symm
        _ ≤ Real.exp r := Real.exp_le_exp.mpr hmin
    have hmono := (hLipA ν hν).1.monotoneOn
    have hβr_Icc : Real.exp r ∈ uIcc βs βt := by
      rw [mem_uIcc] at hr ⊢
      rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨by rw [← Real.exp_log hβs_pos]; exact Real.exp_le_exp.mpr h1,
          by rw [← Real.exp_log hβt_pos]; exact Real.exp_le_exp.mpr h2⟩
      · right; exact ⟨by rw [← Real.exp_log hβt_pos]; exact Real.exp_le_exp.mpr h1,
          by rw [← Real.exp_log hβs_pos]; exact Real.exp_le_exp.mpr h2⟩
    have hβr_A : βA ≤ Real.exp r := (hβ_ge _ hβr_ge).2.1
    have har_uIcc : refA ν (Real.exp r) ∈ uIcc as at' := by
      rw [mem_uIcc] at hβr_Icc ⊢
      rcases hβr_Icc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨hmono hβs_all.2.1 hβr_A h1, hmono hβr_A hβt_all.2.1 h2⟩
      · right; exact ⟨hmono hβt_all.2.1 hβr_A h1, hmono hβr_A hβs_all.2.1 h2⟩
    have hdas : |refA ν (Real.exp r) - as| ≤ 1 := by
      rw [mem_uIcc] at har_uIcc
      have hd := abs_le.mp hdiff
      rcases har_uIcc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact abs_le.mpr ⟨by linarith only [h1, h2, hd.1, hd.2], by linarith only [h1, h2, hd.1, hd.2]⟩
    have hdat : |refA ν (Real.exp r) - at'| ≤ 1 := by
      rw [mem_uIcc] at har_uIcc
      have hd := abs_le.mp hdiff
      rcases har_uIcc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact abs_le.mpr ⟨by linarith only [h1, h2, hd.1, hd.2], by linarith only [h1, h2, hd.1, hd.2]⟩
    have har50 : 50000 ≤ refA ν (Real.exp r) := (hS ν hν _ (hβ_ge _ hβr_ge).1).1
    have hPsr := Pstar_near_bounds (by linarith only [has50]) (by linarith only [har50]) hdas
    have hPtr := Pstar_near_bounds (by linarith only [hat50]) (by linarith only [har50]) hdat
    exact ⟨hβr_ge, hdas, hdat, hPsr.1, hPsr.2, hPtr.1, hPtr.2⟩
  have hderiv_EF : ∀ r ∈ uIcc bs bt, ∀ x ≥ (0 : ℝ),
      ∃ rd : ℝ,
        HasDerivAt (fun r' => profEvalE ν (Real.exp r') x * profF ν (Real.exp r') x) rd r ∧
        |rd| ≤ 10200 * (1 + |etaCoord (refP ν (Real.exp r)) x|) *
          (profEvalE ν (Real.exp r) x * profF ν (Real.exp r) x) := by
    intro r hr x hx
    have hβr_all := hβ_ge (Real.exp r) (hinter r hr).1
    obtain ⟨_, _, rd0, _, _, hdr0, _, _, hbr0⟩ := hPm (Real.exp r) hβr_all.2.2.2.2.1 ν hν x hx
    have hEF_fun : (fun r' => profEvalE ν (Real.exp r') x * profF ν (Real.exp r') x) =
        fun r' => ν * (1 / ν * Real.exp (asmW canonK canonK' (Real.exp r') ν
          (mZero canonK canonK' (Real.exp r') ν) x) *
          asmF canonK canonK' (Real.exp r') ν (mZero canonK canonK' (Real.exp r') ν) x) := by
      funext r'; unfold profEvalE profW profF; rw [abs_of_nonneg hx]; field_simp [hνpos.ne']
    have hdEF : HasDerivAt (fun r' => profEvalE ν (Real.exp r') x * profF ν (Real.exp r') x)
        (ν * (Real.exp r * rd0)) r := by
      rw [hEF_fun]
      exact ((hdr0.comp r (Real.hasDerivAt_exp r)).const_mul ν).congr_deriv (by ring)
    have hbr' : |ν * (Real.exp r * rd0)| ≤
        10200 * (1 + |etaCoord (refP ν (Real.exp r)) x|) *
          (profEvalE ν (Real.exp r) x * profF ν (Real.exp r) x) := by
      rw [abs_mul, abs_of_pos hνpos]
      have h1 := mul_le_mul_of_nonneg_left hbr0 hνpos.le
      have heq : ν * (10200 * (1 + |innerC0 + Pstar (mZero canonK canonK' (Real.exp r) ν).2.2.2.1 * (x - 1)|) *
          (1 / ν * Real.exp (asmW canonK canonK' (Real.exp r) ν (mZero canonK canonK' (Real.exp r) ν) x) *
            asmF canonK canonK' (Real.exp r) ν (mZero canonK canonK' (Real.exp r) ν) x)) =
          10200 * (1 + |etaCoord (refP ν (Real.exp r)) x|) *
            (profEvalE ν (Real.exp r) x * profF ν (Real.exp r) x) := by
        unfold etaCoord profEvalE profW profF refP refA famA
        rw [abs_of_nonneg hx]; field_simp [hνpos.ne']
      linarith only [h1, heq]
    exact ⟨ν * (Real.exp r * rd0), hdEF, hbr'⟩
  intro x hx
  have hEs_pos : 0 < Es x := Real.exp_pos _
  have hEs_eq : Es x = Real.exp (asmW canonK canonK' βs ν (mZero canonK canonK' βs ν) x) := by
    unfold Es profEvalE profW; rw [abs_of_nonneg hx]
  have hmvt_EF : ∀ M : ℝ, 0 ≤ M →
      (∀ r ∈ uIcc bs bt,
        10200 * (1 + |etaCoord (refP ν (Real.exp r)) x|) *
          (profEvalE ν (Real.exp r) x * profF ν (Real.exp r) x) / √(Es x) ≤ M) →
      |Et x * ft x - Es x * fs x| / √(Es x) ≤ M * δ := by
    intro M hM hbd
    have hmv := (convex_uIcc bs bt).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun r' => profEvalE ν (Real.exp r') x * profF ν (Real.exp r') x)
      (f' := fun r' => deriv (fun t' => profEvalE ν (Real.exp t') x * profF ν (Real.exp t') x) r')
      (C := √(Es x) * M)
      (fun r hr => by
        obtain ⟨_, hdEF, _⟩ := hderiv_EF r hr x hx
        rw [hdEF.deriv]; exact hdEF.hasDerivWithinAt)
      (fun r hr => by
        obtain ⟨_, hdEF, hbr⟩ := hderiv_EF r hr x hx
        rw [Real.norm_eq_abs, hdEF.deriv]
        have h1 := (div_le_iff₀ (Real.sqrt_pos.mpr hEs_pos)).mp (hbd r hr)
        linarith only [hbr, h1])
      left_mem_uIcc right_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.exp_log hβs_pos, Real.exp_log hβt_pos] at hmv
    have h1 := div_le_div_of_nonneg_right hmv (Real.sqrt_pos.mpr hEs_pos).le
    have hrew : √(Es x) * M * |bt - bs| / √(Es x) = M * δ := by
      dsimp only [δ]; field_simp [(Real.sqrt_pos.mpr hEs_pos).ne']; ring
    linarith only [h1, hrew]
  refine ⟨?_, ?_, ?_⟩
  · -- Region 1: `x ∈ stripSet Pt KH`
    intro hx_st
    apply hmvt_EF (B_strip * Ps) (by positivity)
    intro r hr
    have hir := hinter r hr
    have hβr_all := hβ_ge (Real.exp r) hir.1
    have hPr_pos : 0 < refP ν (Real.exp r) := by linarith only [hir.2.2.2.1, hPs_pos]
    have hx_xm1 : |x - 1| ≤ (|innerC0| + KH * Real.log Pt) / Pt := by
      have h1 := hx_st.2
      unfold etaCoord at h1
      have h2 : Pt * |x - 1| ≤ |innerC0| + KH * Real.log Pt := by
        have := abs_sub_abs_le_abs_sub (Pt * (x - 1)) (-innerC0)
        rw [sub_neg_eq_add, abs_neg, add_comm, abs_mul, abs_of_pos hPt_pos] at this
        linarith only [this, h1]
      exact (le_div_iff₀' hPt_pos).mpr h2
    have hx_12_32 : x ∈ Icc (1 / 2 : ℝ) (3 / 2) := by
      have h1 := hx_xm1.trans hd_strip_small.2
      have h2 := abs_le.mp h1
      exact ⟨by linarith only [h2.1], by linarith only [h2.2]⟩
    have heta_r : 1 + |etaCoord (refP ν (Real.exp r)) x| ≤ 10 * (1 + |innerC0| + KH) * (1 + as) := by
      unfold etaCoord
      have h1 : |innerC0 + refP ν (Real.exp r) * (x - 1)| ≤ |innerC0| + refP ν (Real.exp r) * |x - 1| := by
        calc |innerC0 + refP ν (Real.exp r) * (x - 1)|
            ≤ |innerC0| + |refP ν (Real.exp r) * (x - 1)| := abs_add_le _ _
          _ = |innerC0| + refP ν (Real.exp r) * |x - 1| := by rw [abs_mul, abs_of_pos hPr_pos]
      have h2 : refP ν (Real.exp r) * |x - 1| ≤ 2 * (|innerC0| + KH * Real.log Pt) := by
        calc refP ν (Real.exp r) * |x - 1|
            ≤ (2 * Pt) * ((|innerC0| + KH * Real.log Pt) / Pt) :=
              mul_le_mul hir.2.2.2.2.2.2 hx_xm1 (abs_nonneg _) (by positivity)
          _ = 2 * (|innerC0| + KH * Real.log Pt) := by field_simp [hPt_pos.ne']
      have h3 : Real.log Pt ≤ 3 * (1 + as) := by linarith only [hlogPt_le, hat_le_as1]
      nlinarith only [h1, h2, h3, hKH_pos, has_pos, abs_nonneg innerC0]
    have hfr_bd : profF ν (Real.exp r) x ≤ 1000 * (1 + |innerC0| + KH) * (1 + as) := by
      have h1 := hSt ν hν (Real.exp r) hβr_all.2.2.2.2.2.2.2.1 x hx_12_32
      have h2 : refP ν (Real.exp r) * |x - 1| ≤ 2 * (|innerC0| + KH * Real.log Pt) := by
        calc refP ν (Real.exp r) * |x - 1|
            ≤ (2 * Pt) * ((|innerC0| + KH * Real.log Pt) / Pt) :=
              mul_le_mul hir.2.2.2.2.2.2 hx_xm1 (abs_nonneg _) (by positivity)
          _ = 2 * (|innerC0| + KH * Real.log Pt) := by field_simp [hPt_pos.ne']
      have h3 : Real.log Pt ≤ 3 * (1 + as) := by linarith only [hlogPt_le, hat_le_as1]
      nlinarith only [h1, h2, h3, hKH_pos, has_pos, abs_nonneg innerC0]
    have hEr_Es : profEvalE ν (Real.exp r) x / √(Es x) ≤ 4 * 10 ^ 6 * Ps := by
      have hhr := hHr ν hν βs (Real.exp r) hβs_all.2.2.2.1 hβr_all.2.2.2.1 hir.2.1
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hEs_pos), hEs_eq]
      rcases le_total x 1 with hx1 | hx1
      · have h1 : Real.exp (asmW canonK canonK' (Real.exp r) ν (mZero canonK canonK' (Real.exp r) ν) x) ≤
            4 * 10 ^ 6 * Ps * Real.exp (-((Real.exp (-(11 / 20)) - 1 / 2) * depth as 1 x)) *
              √(Real.exp (asmW canonK canonK' βs ν (mZero canonK canonK' βs ν) x)) :=
          (hhr.2.1 x ⟨hx, hx1⟩).2
        have hexp_le1 : Real.exp (-((Real.exp (-(11 / 20)) - 1 / 2) * depth as 1 x)) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have hd_nn : 0 ≤ depth as 1 x := by
            rw [depth_one_eq_integral]
            exact intervalIntegral.integral_nonneg hx1 fun y hy => by
              rw [thermalV_eq_Wd]; exact Wd_nonneg has_pos.le (hx.trans hy.1)
          nlinarith only [hθ_pos, hθ_def, hd_nn]
        unfold profEvalE profW; rw [abs_of_nonneg hx]
        calc Real.exp (asmW canonK canonK' (Real.exp r) ν (mZero canonK canonK' (Real.exp r) ν) x)
            ≤ 4 * 10 ^ 6 * Ps * Real.exp (-((Real.exp (-(11 / 20)) - 1 / 2) * depth as 1 x)) *
                √(Real.exp (asmW canonK canonK' βs ν (mZero canonK canonK' βs ν) x)) := h1
          _ ≤ 4 * 10 ^ 6 * Ps * 1 * √(Real.exp (asmW canonK canonK' βs ν (mZero canonK canonK' βs ν) x)) := by
              apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
              exact mul_le_mul_of_nonneg_left hexp_le1 (by positivity)
          _ = 4 * 10 ^ 6 * Ps * √(Real.exp (asmW canonK canonK' βs ν (mZero canonK canonK' βs ν) x)) := by ring
      · have h1 : Real.exp (asmW canonK canonK' (Real.exp r) ν (mZero canonK canonK' (Real.exp r) ν) x) ≤
            10 ^ 4 * Ps / (1 + x) * √(Real.exp (asmW canonK canonK' βs ν (mZero canonK canonK' βs ν) x)) :=
          hhr.2.2 x hx1
        have h1x : 1 ≤ 1 + x := by linarith only [hx]
        have hdiv1 : 10 ^ 4 * Ps / (1 + x) ≤ 4 * 10 ^ 6 * Ps := by
          calc 10 ^ 4 * Ps / (1 + x) ≤ 10 ^ 4 * Ps := div_le_self (by positivity) h1x
            _ ≤ 4 * 10 ^ 6 * Ps := by linarith only [hPs_pos]
        unfold profEvalE profW; rw [abs_of_nonneg hx]
        exact h1.trans (mul_le_mul_of_nonneg_right hdiv1 (Real.sqrt_nonneg _))
    have hfr_nn : 0 ≤ profF ν (Real.exp r) x := (hFu ν hν _ hβr_all.2.2.2.2.2.2.1 |>.1 x hx).1.le
    have hrew : 10200 * (1 + |etaCoord (refP ν (Real.exp r)) x|) *
        (profEvalE ν (Real.exp r) x * profF ν (Real.exp r) x) / √(Es x) =
        10200 * (1 + |etaCoord (refP ν (Real.exp r)) x|) *
          (profEvalE ν (Real.exp r) x / √(Es x)) * profF ν (Real.exp r) x := by ring
    rw [hrew]
    calc 10200 * (1 + |etaCoord (refP ν (Real.exp r)) x|) *
          (profEvalE ν (Real.exp r) x / √(Es x)) * profF ν (Real.exp r) x
        ≤ 10200 * (10 * (1 + |innerC0| + KH) * (1 + as)) *
          (4 * 10 ^ 6 * Ps) * (1000 * (1 + |innerC0| + KH) * (1 + as)) := by
          have h1 := mul_le_mul_of_nonneg_left heta_r (by norm_num : (0 : ℝ) ≤ 10200)
          have h2 := mul_le_mul h1 hEr_Es (div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)) (by positivity)
          exact mul_le_mul h2 hfr_bd hfr_nn (by positivity)
      _ = 4.08 * 10 ^ 14 * (1 + |innerC0| + KH) ^ 2 * (1 + as) ^ 2 * Ps := by ring
      _ ≤ B_strip * Ps := by
          dsimp only [B_strip]
          have hnn : 0 ≤ (1 + |innerC0| + KH) ^ 2 * (1 + as) ^ 2 * Ps := by positivity
          nlinarith only [hnn]
  · -- Regions 2 & 3a: `x ∉ stripSet Pt KH`, `0 ≤ x ≤ 2`
    intro hx_nst hx2
    apply hmvt_EF (Pt ^ (-H)) (Real.rpow_pos_of_pos hPt_pos _).le
    intro r hr
    have hir := hinter r hr
    have hβr_all := hβ_ge (Real.exp r) hir.1
    have hPr_pos : 0 < refP ν (Real.exp r) := by linarith only [hir.2.2.2.2.2.1, hPt_pos]
    have hnot_abs : KH * Real.log Pt < |etaCoord Pt x| := by
      by_contra hle; exact hx_nst ⟨hx, not_lt.mp hle⟩
    have heta_r_bd : 1 + |etaCoord (refP ν (Real.exp r)) x| ≤ 4 * Pt := by
      unfold etaCoord
      have h1 : |innerC0 + refP ν (Real.exp r) * (x - 1)| ≤ |innerC0| + refP ν (Real.exp r) * |x - 1| := by
        calc |innerC0 + refP ν (Real.exp r) * (x - 1)|
            ≤ |innerC0| + |refP ν (Real.exp r) * (x - 1)| := abs_add_le _ _
          _ = |innerC0| + refP ν (Real.exp r) * |x - 1| := by rw [abs_mul, abs_of_pos hPr_pos]
      have hxm1 : |x - 1| ≤ 1 := abs_le.mpr ⟨by linarith only [hx], by linarith only [hx2]⟩
      have h2 : refP ν (Real.exp r) * |x - 1| ≤ 2 * Pt := by nlinarith only [hir.2.2.2.2.2.2, hxm1, hPr_pos]
      have h3 : 1 + |innerC0| ≤ Pt := by
        have := (Real.log_le_sub_one_of_pos hPt_pos).trans (by linarith only [] : Pt - 1 ≤ Pt)
        linarith only [hlogPt_ge, this, abs_nonneg innerC0]
      linarith only [h1, h2, h3, hPt_pos]
    rcases lt_or_ge (etaCoord Pt x) 0 with hneg | hpos
    · -- Region 2: `etaCoord Pt x < -KH * log Pt` (cold tail below strip)
      have hx_lt : etaCoord Pt x < -(KH * Real.log Pt) := by
        rw [abs_of_neg hneg] at hnot_abs; linarith only [hnot_abs]
      have hsmall_cold : as * (KH * Real.log Pt / (2 * Pt)) ≤ 1 / 2 := by
        have h1 := hd_strip_small.1
        have hlog_nn : 0 ≤ Real.log Pt := Real.log_nonneg hPt_gt1.le
        have h2 : KH * Real.log Pt / (2 * Pt) ≤ (|innerC0| + KH * Real.log Pt) / Pt := by
          rw [div_le_div_iff₀ (by positivity) hPt_pos]
          have hnum : KH * Real.log Pt ≤ 2 * (|innerC0| + KH * Real.log Pt) := by
            nlinarith only [hKH_pos, hlog_nn, abs_nonneg innerC0]
          have hmul := mul_le_mul_of_nonneg_right hnum hPt_pos.le
          linarith only [hmul]
        have h3 : as * (KH * Real.log Pt / (2 * Pt)) ≤ (1 + as) * ((|innerC0| + KH * Real.log Pt) / Pt) :=
          mul_le_mul (by linarith only []) h2 (by positivity) (by linarith only [has_pos])
        linarith only [h1, h3]
      have hsmall2 : 2 * |innerC0| ≤ KH * Real.log Pt := by
        have hKH1 : 1 ≤ KH := le_trans (by linarith only [hH]) hKH_hot
        have hlog_nn : 0 ≤ Real.log Pt := Real.log_nonneg hPt_gt1.le
        nlinarith only [hlogPt_ge, hKH1, hlog_nn]
      have hPs_pstar : Ps = Pstar as := rfl
      have hPs2_ps : 2 ≤ Pstar as := by rw [← hPs_pstar]; linarith only [hPs_ge]
      have hPst1_ps : Pt / 2 ≤ Pstar as := by rw [← hPs_pstar]; linarith only [hPst_near.2]
      obtain ⟨hx1, hds_lo⟩ := depth_below_cut (by linarith only [has50]) hPs2_ps
        hPt_gt1 hPst1_ps hKH_pos hsmall_cold hsmall2 hx hx_lt
      have hhr := (hHr ν hν βs (Real.exp r) hβs_all.2.2.2.1 hβr_all.2.2.2.1 hir.2.1).2.1 x ⟨hx, hx1⟩
      have hEr_Es : profEvalE ν (Real.exp r) x / √(Es x) ≤
          4 * 10 ^ 6 * (2 * Pt) * Pt ^ (-(θ * KH / 8)) := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr hEs_pos), hEs_eq]
        have hexp_ds : Real.exp (-(θ * depth as 1 x)) ≤ Pt ^ (-(θ * KH / 8)) := by
          rw [Real.rpow_def_of_pos hPt_pos]
          apply Real.exp_le_exp.mpr
          have := mul_le_mul_of_nonneg_left hds_lo hθ_pos.le
          linarith only [this]
        have h1 : Real.exp (asmW canonK canonK' (Real.exp r) ν (mZero canonK canonK' (Real.exp r) ν) x) ≤
            4 * 10 ^ 6 * Ps * Real.exp (-(θ * depth as 1 x)) *
              √(Real.exp (asmW canonK canonK' βs ν (mZero canonK canonK' βs ν) x)) := hhr.2
        unfold profEvalE profW; rw [abs_of_nonneg hx]
        have hPs2t : Ps ≤ 2 * Pt := by linarith only [hPst_near.1]
        calc Real.exp (asmW canonK canonK' (Real.exp r) ν (mZero canonK canonK' (Real.exp r) ν) x)
            ≤ 4 * 10 ^ 6 * Ps * Real.exp (-(θ * depth as 1 x)) *
                √(Real.exp (asmW canonK canonK' βs ν (mZero canonK canonK' βs ν) x)) := h1
          _ ≤ 4 * 10 ^ 6 * (2 * Pt) * Pt ^ (-(θ * KH / 8)) *
                √(Real.exp (asmW canonK canonK' βs ν (mZero canonK canonK' βs ν) x)) := by
              apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
              exact mul_le_mul (by linarith only [hPs2t]) hexp_ds (Real.exp_pos _).le (by positivity)
      have hfr_bd : profF ν (Real.exp r) x ≤ 8 * Pt := by
        have h1 := ((hFu ν hν (Real.exp r) hβr_all.2.2.2.2.2.2.1).1 x hx).2
        have h1x : (1 + x) ^ ((1 : ℝ) / 4) ≤ 2 := by
          calc (1 + x) ^ ((1 : ℝ) / 4) ≤ (16 : ℝ) ^ ((1 : ℝ) / 4) :=
                Real.rpow_le_rpow (by linarith only [hx]) (by linarith only [hx2]) (by norm_num)
            _ = 2 := by
                rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
                  ← Real.rpow_mul (by norm_num)]; norm_num
        have hβr_le : Real.exp r ≤ refP ν (Real.exp r) := (hS ν hν _ hβr_all.1).2.2.2.2.2.1
        nlinarith only [h1, h1x, hβr_le, hir.2.2.2.2.2.2, Real.exp_pos r]
      have hfr_nn : 0 ≤ profF ν (Real.exp r) x := ((hFu ν hν _ hβr_all.2.2.2.2.2.2.1).1 x hx).1.le
      have hrew : 10200 * (1 + |etaCoord (refP ν (Real.exp r)) x|) *
          (profEvalE ν (Real.exp r) x * profF ν (Real.exp r) x) / √(Es x) =
          10200 * (1 + |etaCoord (refP ν (Real.exp r)) x|) *
            (profEvalE ν (Real.exp r) x / √(Es x)) * profF ν (Real.exp r) x := by ring
      rw [hrew]
      have hexp_le : 3 - θ * KH / 8 ≤ -(H + 1) := by
        have h1 := (div_le_iff₀ hθ_pos).mp hKH_cold
        linarith only [h1]
      have hpow_le : Pt ^ (3 - θ * KH / 8) ≤ Pt ^ (-(H + 1)) :=
        Real.rpow_le_rpow_of_exponent_le hPt_gt1.le hexp_le
      calc 10200 * (1 + |etaCoord (refP ν (Real.exp r)) x|) *
            (profEvalE ν (Real.exp r) x / √(Es x)) * profF ν (Real.exp r) x
          ≤ 10200 * (4 * Pt) * (4 * 10 ^ 6 * (2 * Pt) * Pt ^ (-(θ * KH / 8))) * (8 * Pt) := by
            have h1 := mul_le_mul_of_nonneg_left heta_r_bd (by norm_num : (0 : ℝ) ≤ 10200)
            have h2 := mul_le_mul h1 hEr_Es (div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)) (by positivity)
            exact mul_le_mul h2 hfr_bd hfr_nn (by positivity)
        _ = 26112 * 10 ^ 8 * (Pt ^ (3 : ℝ) * Pt ^ (-(θ * KH / 8))) := by
            rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]; ring
        _ = 26112 * 10 ^ 8 * Pt ^ (3 - θ * KH / 8) := by
            rw [← Real.rpow_add hPt_pos, sub_eq_add_neg]
        _ ≤ 26112 * 10 ^ 8 * Pt ^ (-(H + 1)) :=
            mul_le_mul_of_nonneg_left hpow_le (by norm_num)
        _ ≤ Pt * Pt ^ (-(H + 1)) :=
            mul_le_mul_of_nonneg_right (by linarith only [hPt_ge]) (Real.rpow_pos_of_pos hPt_pos _).le
        _ = Pt ^ (-H) := by
            rw [← Real.rpow_one_add' hPt_pos.le (by linarith only [hH] : (1 : ℝ) + -(H + 1) ≠ 0)]
            congr 1; ring
    · -- Region 3a: `KH * log Pt < etaCoord Pt x` and `x ≤ 2`
      have hx_gt : KH * Real.log Pt < etaCoord Pt x := by
        rw [abs_of_nonneg hpos] at hnot_abs; exact hnot_abs
      have hx_ge1 : 1 ≤ x := by
        unfold etaCoord at hx_gt
        have hKH1 : 1 ≤ KH := le_trans (by linarith only [hH]) hKH_hot
        have h1 : 0 < Pt * (x - 1) := by
          have hlog_nn : 0 ≤ Real.log Pt := Real.log_nonneg hPt_gt1.le
          nlinarith only [hx_gt, hlogPt_ge, hKH1, hlog_nn, le_abs_self innerC0]
        have := (mul_pos_iff_of_pos_left hPt_pos).mp h1
        linarith only [this]
      have hAs_r := (hAs ν hν).2.2.2.2.2.2.2 (Real.exp r) hβr_all.2.2.2.2.2.1
      obtain ⟨ξm, _, _, hPmax_bd⟩ := hAs_r.2.2.2.2.2.2.2.2.2.2.2.2.1
      set Pmax := √(2 * Real.exp (ProfileC1.refW canonK canonK' ν (Real.exp r) ξm) / ν)
      have hPmax_ge : Pt / 4 ≤ Pmax := by
        have h2 := (abs_le.mp hPmax_bd.2.2.2.1).1
        have hPr_mid := (abs_le.mp hAs_r.2.2.2.2.2.2.2.2.2.2.1).2
        have hscr := hS ν hν (Real.exp r) hβr_all.1
        have har50 : 50000 ≤ ProfileC1.refA canonK canonK' ν (Real.exp r) := hscr.1
        have hβr0 : 0 < Real.exp r := Real.exp_pos r
        have hPmax_ge_half : refP ν (Real.exp r) / 2 ≤ Pmax := by
          change ProfileC1.refPb canonK canonK' ν (Real.exp r) / 2 ≤ Pmax
          nlinarith only [h2, hPr_mid, har50, hβr0]
        linarith only [hPmax_ge_half, hir.2.2.2.2.2.1]
      have heta_max : (KH / 8) * Real.log Pt ≤ innerC0 + Pmax * (x - 1) - 20 := by
        have h1 : KH * Real.log Pt - innerC0 ≤ Pt * (x - 1) := by
          unfold etaCoord at hx_gt; linarith only [hx_gt]
        have h2 : (KH * Real.log Pt - innerC0) / 4 ≤ Pmax * (x - 1) := by
          have := mul_le_mul_of_nonneg_right hPmax_ge (sub_nonneg.mpr hx_ge1)
          linarith only [h1, this]
        have hKH1200 : 1200 ≤ KH := by linarith only [hKH_hot, hH]
        have hlog_ge1 : 1 ≤ Real.log Pt := by linarith only [hlogPt_ge, abs_nonneg innerC0]
        have h3 : |innerC0| + 80 ≤ (KH / 8) * Real.log Pt := by
          nlinarith only [hlogPt_ge, hKH1200, hlog_ge1, abs_nonneg innerC0]
        linarith only [h2, h3, le_abs_self innerC0, neg_abs_le innerC0]
      have h20_le : 20 ≤ innerC0 + Pmax * (x - 1) := by
        have hlog_nn : 0 ≤ Real.log Pt := Real.log_nonneg hPt_gt1.le
        nlinarith only [heta_max, hKH_pos, hlog_nn]
      have hfr_bd : profF ν (Real.exp r) x ≤ 23 * Pt ^ (-(KH / 400)) := by
        have h3c := hPmax_bd.2.2.2.2.2.2.2.1 x h20_le hx2
        rw [← profF_eq_pc1 hx] at h3c
        have hexp_le : Real.exp (-((innerC0 + Pmax * (x - 1) - 20) / 50)) ≤ Pt ^ (-(KH / 400)) := by
          rw [Real.rpow_def_of_pos hPt_pos]
          apply Real.exp_le_exp.mpr
          linarith only [heta_max]
        exact h3c.trans (mul_le_mul_of_nonneg_left hexp_le (by norm_num))
      have hhr : Real.exp (asmW canonK canonK' (Real.exp r) ν (mZero canonK canonK' (Real.exp r) ν) x) ≤
          10 ^ 4 * Ps / (1 + x) * √(Real.exp (asmW canonK canonK' βs ν (mZero canonK canonK' βs ν) x)) :=
        (hHr ν hν βs (Real.exp r) hβs_all.2.2.2.1 hβr_all.2.2.2.1 hir.2.1).2.2 x hx_ge1
      have hEr_Es : profEvalE ν (Real.exp r) x / √(Es x) ≤ 2 * 10 ^ 4 * Pt := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr hEs_pos), hEs_eq]
        unfold profEvalE profW; rw [abs_of_nonneg hx]
        have h1 : 10 ^ 4 * Ps / (1 + x) ≤ 2 * 10 ^ 4 * Pt := by
          have hPs2t : Ps ≤ 2 * Pt := by linarith only [hPst_near.1]
          calc 10 ^ 4 * Ps / (1 + x) ≤ 10 ^ 4 * Ps := div_le_self (by positivity) (by linarith only [hx])
            _ ≤ 2 * 10 ^ 4 * Pt := by linarith only [hPs2t]
        exact hhr.trans (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _))
      have hfr_nn : 0 ≤ profF ν (Real.exp r) x := ((hFu ν hν _ hβr_all.2.2.2.2.2.2.1).1 x hx).1.le
      have hrew : 10200 * (1 + |etaCoord (refP ν (Real.exp r)) x|) *
          (profEvalE ν (Real.exp r) x * profF ν (Real.exp r) x) / √(Es x) =
          10200 * (1 + |etaCoord (refP ν (Real.exp r)) x|) *
            (profEvalE ν (Real.exp r) x / √(Es x)) * profF ν (Real.exp r) x := by ring
      rw [hrew]
      have hexp_le : 2 - KH / 400 ≤ -(H + 1) := by linarith only [hKH_hot]
      have hpow_le : Pt ^ (2 - KH / 400) ≤ Pt ^ (-(H + 1)) :=
        Real.rpow_le_rpow_of_exponent_le hPt_gt1.le hexp_le
      calc 10200 * (1 + |etaCoord (refP ν (Real.exp r)) x|) *
            (profEvalE ν (Real.exp r) x / √(Es x)) * profF ν (Real.exp r) x
          ≤ 10200 * (4 * Pt) * (2 * 10 ^ 4 * Pt) * (23 * Pt ^ (-(KH / 400))) := by
            have h1 := mul_le_mul_of_nonneg_left heta_r_bd (by norm_num : (0 : ℝ) ≤ 10200)
            have h2 := mul_le_mul h1 hEr_Es (div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)) (by positivity)
            exact mul_le_mul h2 hfr_bd hfr_nn (by positivity)
        _ = 18768 * 10 ^ 6 * (Pt ^ (2 : ℝ) * Pt ^ (-(KH / 400))) := by
            rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]; ring
        _ = 18768 * 10 ^ 6 * Pt ^ (2 - KH / 400) := by
            rw [← Real.rpow_add hPt_pos, sub_eq_add_neg]
        _ ≤ 18768 * 10 ^ 6 * Pt ^ (-(H + 1)) :=
            mul_le_mul_of_nonneg_left hpow_le (by norm_num)
        _ ≤ Pt * Pt ^ (-(H + 1)) :=
            mul_le_mul_of_nonneg_right (by linarith only [hPt_ge]) (Real.rpow_pos_of_pos hPt_pos _).le
        _ = Pt ^ (-H) := by
            rw [← Real.rpow_one_add' hPt_pos.le (by linarith only [hH] : (1 : ℝ) + -(H + 1) ≠ 0)]
            congr 1; ring
  · -- Region 3b: `2 ≤ x`
    intro hx2
    have hgw_rat : √(gw as x) ≤ Real.exp (-(x ^ 2 / 4)) * √(gw (at' / 2) x) := by
      have hsq : ∀ b : ℝ, √(gw b x) = Real.exp (-(b * x ^ 2 / 4)) := fun b => by
        unfold gw
        rw [show -(b * x ^ 2) / 2 = -(b * x ^ 2 / 4) + -(b * x ^ 2 / 4) by ring, Real.exp_add,
          Real.sqrt_mul_self (Real.exp_pos _).le]
      rw [hsq as, hsq (at' / 2), ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hcoef : at' / 8 + 1 / 4 ≤ as / 4 := by linarith only [(abs_le.mp hdiff).1, hat50]
      nlinarith only [hcoef, sq_nonneg x]
    have hmvt_3b : |Et x * ft x - Es x * fs x| / √(Es x) ≤
        40800 * Pt * (1 + x) * Real.exp (-(Pt / 200)) * δ := by
      apply hmvt_EF (40800 * Pt * (1 + x) * Real.exp (-(Pt / 200))) (by positivity)
      intro r hr
      have hir := hinter r hr
      have hβr_all := hβ_ge (Real.exp r) hir.1
      have hPr_pos : 0 < refP ν (Real.exp r) := by linarith only [hir.2.2.2.2.2.1, hPt_pos]
      have hAs_r := (hAs ν hν).2.2.2.2.2.2.2 (Real.exp r) hβr_all.2.2.2.2.2.1
      obtain ⟨ξm_r, _, _, hPmax_r⟩ := hAs_r.2.2.2.2.2.2.2.2.2.2.2.2.1
      set Pmax_r := √(2 * Real.exp (ProfileC1.refW canonK canonK' ν (Real.exp r) ξm_r) / ν)
      have hPmax_r_ge : Pt / 4 ≤ Pmax_r := by
        have h2 := (abs_le.mp hPmax_r.2.2.2.1).1
        have hPr_mid := (abs_le.mp hAs_r.2.2.2.2.2.2.2.2.2.2.1).2
        have hscr := hS ν hν (Real.exp r) hβr_all.1
        have har50 : 50000 ≤ ProfileC1.refA canonK canonK' ν (Real.exp r) := hscr.1
        have hβr0 : 0 < Real.exp r := Real.exp_pos r
        have hPr_half : refP ν (Real.exp r) / 2 ≤ Pmax_r := by
          change ProfileC1.refPb canonK canonK' ν (Real.exp r) / 2 ≤ Pmax_r
          nlinarith only [h2, hPr_mid, har50, hβr0]
        linarith only [hPr_half, hir.2.2.2.2.2.1]
      have hEF_r : profEvalE ν (Real.exp r) x * profF ν (Real.exp r) x ≤ Real.exp (-(Pt / 200)) / (1 + x) := by
        have h3d := hPmax_r.2.2.2.2.2.2.2.2 x hx2
        rw [← profEvalE_eq_pc1 hx, ← profF_eq_pc1 hx] at h3d
        have hexp_le : Real.exp (-(Pmax_r / 50)) ≤ Real.exp (-(Pt / 200)) :=
          Real.exp_le_exp.mpr (by linarith only [hPmax_r_ge])
        exact h3d.trans (div_le_div_of_nonneg_right hexp_le (by linarith only [hx]))
      have hEs_lo : 1 / (1 + x) ≤ √(Es x) := by
        have hths : Ps ^ 2 / (10 ^ 4 * (1 + x) ^ 2) ≤ Es x := by
          rw [hEs_eq]; exact ((hTh βs hβs_all.2.2.1 ν hν).2.2 x (by linarith only [hx2])).1
        rw [Real.le_sqrt (by positivity) hEs_pos.le]
        have h1 : (1 / (1 + x)) ^ 2 ≤ Ps ^ 2 / (10 ^ 4 * (1 + x) ^ 2) := by
          rw [one_div, inv_pow, ← one_div]
          have hPs100 : (10 ^ 4 : ℝ) ≤ Ps ^ 2 := by nlinarith only [hPs_ge]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith only [hPs100, sq_nonneg (1 + x)]
        exact h1.trans hths
      have hEF_div : profEvalE ν (Real.exp r) x * profF ν (Real.exp r) x / √(Es x) ≤ Real.exp (-(Pt / 200)) := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr hEs_pos)]
        have h1 := mul_le_mul_of_nonneg_left hEs_lo (Real.exp_pos (-(Pt / 200))).le
        have hrew : Real.exp (-(Pt / 200)) * (1 / (1 + x)) = Real.exp (-(Pt / 200)) / (1 + x) := by ring
        linarith only [hEF_r, h1, hrew]
      have heta_r_bd : 1 + |etaCoord (refP ν (Real.exp r)) x| ≤ 4 * Pt * (1 + x) := by
        unfold etaCoord
        have h1 : |innerC0 + refP ν (Real.exp r) * (x - 1)| ≤ |innerC0| + refP ν (Real.exp r) * (x - 1) := by
          calc |innerC0 + refP ν (Real.exp r) * (x - 1)|
              ≤ |innerC0| + |refP ν (Real.exp r) * (x - 1)| := abs_add_le _ _
            _ = |innerC0| + refP ν (Real.exp r) * (x - 1) := by
                rw [abs_of_nonneg (mul_nonneg hPr_pos.le (by linarith only [hx2]))]
        have h2 : 1 + |innerC0| ≤ Pt := by
          have := (Real.log_le_sub_one_of_pos hPt_pos).trans (by linarith only [] : Pt - 1 ≤ Pt)
          linarith only [hlogPt_ge, this, abs_nonneg innerC0]
        nlinarith only [h1, h2, hir.2.2.2.2.2.2, hx2, hPt_pos]
      have hrew : 10200 * (1 + |etaCoord (refP ν (Real.exp r)) x|) *
          (profEvalE ν (Real.exp r) x * profF ν (Real.exp r) x) / √(Es x) =
          10200 * (1 + |etaCoord (refP ν (Real.exp r)) x|) *
            (profEvalE ν (Real.exp r) x * profF ν (Real.exp r) x / √(Es x)) := by ring
      rw [hrew]
      have h1 := mul_le_mul_of_nonneg_left heta_r_bd (by norm_num : (0 : ℝ) ≤ 10200)
      have hEF_nn : 0 ≤ profEvalE ν (Real.exp r) x * profF ν (Real.exp r) x / √(Es x) :=
        div_nonneg (mul_nonneg (Real.exp_pos _).le ((hFu ν hν _ hβr_all.2.2.2.2.2.2.1).1 x hx).1.le)
          (Real.sqrt_nonneg _)
      have h2 := mul_le_mul h1 hEF_div hEF_nn (by positivity)
      linarith only [h2]
    have hexp_Pt : 408000 * Pt * Real.exp (-(Pt / 200)) ≤ Pt ^ (-H) := by
      have hbig := hPexp Pt hPt_Pexp
      have h1 : 410000 * Pt ^ (H + 1) ≤ Real.exp (1 / 200 * Pt) :=
        (le_div_iff₀ (Real.rpow_pos_of_pos hPt_pos _)).mp hbig
      have h2 : 408000 * Pt * Real.exp (-(Pt / 200)) ≤ 410000 * Pt * Real.exp (-(Pt / 200)) := by
        have := mul_pos hPt_pos (Real.exp_pos (-(Pt / 200))); linarith only [this]
      have h3 : 410000 * Pt * Real.exp (-(Pt / 200)) ≤ Pt ^ (-H) := by
        rw [show -(Pt / 200) = -(1 / 200 * Pt) by ring, Real.exp_neg, ← div_eq_mul_inv,
          div_le_iff₀ (Real.exp_pos _)]
        have hrew : Pt ^ (-H) * Real.exp (1 / 200 * Pt) ≥ Pt ^ (-H) * (410000 * Pt ^ (H + 1)) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hPt_pos _).le
        have hpow : Pt ^ (-H) * Pt ^ (H + 1) = Pt := by
          rw [← Real.rpow_add hPt_pos, show -H + (H + 1) = 1 by ring, Real.rpow_one]
        linarith only [hrew, hpow]
      exact h2.trans h3
    calc |Et x * ft x - Es x * fs x| / √(Es x) * √(gw as x)
        ≤ (40800 * Pt * (1 + x) * Real.exp (-(Pt / 200)) * δ) *
            (Real.exp (-(x ^ 2 / 4)) * √(gw (at' / 2) x)) :=
          mul_le_mul hmvt_3b hgw_rat (Real.sqrt_nonneg _) (by positivity)
      _ = (40800 * Pt * Real.exp (-(Pt / 200))) * ((1 + x) * Real.exp (-(x ^ 2 / 4))) *
            (δ * √(gw (at' / 2) x)) := by ring
      _ ≤ (40800 * Pt * Real.exp (-(Pt / 200))) * 10 * (δ * √(gw (at' / 2) x)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left (one_add_mul_exp_neg_sq_div_four hx) (by positivity)
      _ = (408000 * Pt * Real.exp (-(Pt / 200))) * (δ * √(gw (at' / 2) x)) := by ring
      _ ≤ Pt ^ (-H) * (δ * √(gw (at' / 2) x)) :=
          mul_le_mul_of_nonneg_right hexp_Pt (by positivity)
      _ = Pt ^ (-H) * δ * √(gw (at' / 2) x) := by ring

set_option maxHeartbeats 2400000 in
/-- **Unconditional proof of #6 `reactbridgev5:near` (`reactbridgev5_near_statement''`).** -/
theorem reactbridgev5_near_of (ν : ℝ) : reactbridgev5_near_statement'' ν := by
  intro hν1 hν2 H hH
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hνpos : 0 < ν := by linarith only [hν1]
  -- Collect profile & reserve thresholds
  obtain ⟨βS, hβS, hS⟩ := ref_scale_bounds
  obtain ⟨βA, hβA, hLipA⟩ := refA_log_lip
  obtain ⟨βTh, hTh⟩ := thermal_shapes canonColdFamily
  obtain ⟨βHr, hκ_gt, _⟩ := thermal_halfratio canonColdFamily
  obtain ⟨βPm, hPm⟩ := param_functions canonColdFamily
  obtain ⟨P₀_dm, hP₀_dm, hdm⟩ := depth_multiplier (C := 10 ^ 4) (H := H) (c₂ := 4)
    (by positivity) hH (by norm_num)
  obtain ⟨a₀_tr, ha₀_tr, htr⟩ := reserve_transfer_aemeas (H := H) (C := 24) (c₁ := 1) (c₂ := 4)
    hH (by positivity) one_pos (by norm_num)
  -- Fixed strip width `KH` depending ONLY on `H`
  set θ : ℝ := Real.exp (-(11 / 20)) - 1 / 2 with hθ_def
  have hθ_pos : 0 < θ := by rw [hθ_def]; linarith only [hκ_gt]
  set KH : ℝ := max (400 * (H + 3)) (8 * (H + 4) / θ) with hKH_def
  have hKH_pos : 0 < KH := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hKH_hot : 400 * (H + 3) ≤ KH := le_max_left _ _
  have hKH_cold : 8 * (H + 4) / θ ≤ KH := le_max_right _ _
  obtain ⟨βtmp, hβtmp, hTemp_pt_all⟩ := reactbridge_near_temp_pt hν hH hKH_hot hKH_cold
  -- Explicit polynomial `NH` (also ≥ 1000 so `exp (1000 * Ps * δ) ≤ exp (NH.eval as * Ps * δ)`)
  set Ddm : ℝ := 1 + 4 * (H + 2) * (1 + |Real.log 4|) with hDdm_def
  have hDdm_pos : 0 < Ddm := by positivity
  set C1 : ℝ := 200 * (1 + |innerC0| + 8) with hC1_def
  have hC1_pos : 0 < C1 := by positivity
  set Etr : ℝ := Real.exp (reserveRadius H ^ 2 / 4) with hEtr_def
  have hEtr_pos : 0 < Etr := Real.exp_pos _
  -- Fuel polynomial: `C_fuel * (1 + a)^2`
  set C_fuel : ℝ := 4 * C1 * (Ddm + 4 * (H + 2)) * (Etr + 2) with hC_fuel_def
  have hC_fuel_pos : 0 < C_fuel := by positivity
  -- Strip polynomial for `Wv`: `C_strip * (1 + a)^3`
  set C_strip : ℝ := 2 * 10 ^ 16 * (1 + |innerC0| + KH) ^ 3 with hC_strip_def
  have hC_strip_pos : 0 < C_strip := by positivity
  -- Opaque `NH` and `Qsmall` so `whnf` never unfolds nested `PosPoly` sums
  obtain ⟨NH, hNH_eval⟩ : ∃ P : PosPoly, ∀ a, P.eval a =
      1000 + 2 * (2 * C_fuel * (1 + a) ^ 2 + C_strip * (1 + a) ^ 3 + 12) :=
    ⟨(PosPoly.const 1000 (by norm_num)).add
      ((((PosPoly.oneAddPow (2 * C_fuel) (by positivity) 2).add
        (PosPoly.oneAddPow C_strip hC_strip_pos 3)).add
        (PosPoly.const 12 (by norm_num))).smulPos 2 (by norm_num)),
      fun a => by simp only [PosPoly.eval_add, PosPoly.eval_const, PosPoly.eval_smulPos, PosPoly.eval_oneAddPow]⟩
  obtain ⟨Qsmall, hQsmall_eval⟩ : ∃ P : PosPoly, ∀ a, P.eval a =
      (200 * (1 + |innerC0| + KH) + 1) * (1 + a) ^ 2 :=
    ⟨PosPoly.oneAddPow (200 * (1 + |innerC0| + KH) + 1) (by positivity) 2,
      fun a => by simp only [PosPoly.eval_oneAddPow]⟩
  obtain ⟨βsm1, hβsm1, hsm1⟩ := posPoly_refA_mul_rpow_neg_le Qsmall one_pos (show (0 : ℝ) < 1 / 4 by norm_num)
  -- Smoothness threshold for continuity of `Es, Et, fs, ft`
  obtain ⟨βsm, hβsm, hsm⟩ := prof_physODE_and_smooth
  -- Choose `βstar` larger than all thresholds
  set β_lo1 := max (max (max βS βA) (max βTh βPm)) (max βsm βtmp)
  set β_lo2 := max (max βsm1 (2 * P₀_dm + 10 ^ 15)) (Real.exp (a₀_tr + 2 * |innerC0| + 100))
  set βstar := max (max β_lo1 β_lo2) 100
  have hβstar_gt1 : 1 < βstar := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  refine ⟨KH, NH, βstar, hKH_pos, hβstar_gt1, ?_⟩
  intro βs βt hβs hβt hdiff Wu Wv
  dsimp only
  intro hWu hWv hBdd hIuE hIuT hIvT
  set as := refA ν βs with has_def
  set at' := refA ν βt with hat_def
  set Ps := refP ν βs with hPs_def
  set Pt := refP ν βt with hPt_def
  set Es := profEvalE ν βs
  set Et := profEvalE ν βt
  set fs := profF ν βs
  set ft := profF ν βt
  set δ := |Real.log βt - Real.log βs|
  have hβ_ge : ∀ βr, βstar ≤ βr →
      βS ≤ βr ∧ βA ≤ βr ∧ βTh ≤ βr ∧ βPm ≤ βr ∧ βsm ≤ βr ∧ βtmp ≤ βr ∧
      βsm1 ≤ βr ∧ 2 * P₀_dm + 10 ^ 15 ≤ βr ∧
      Real.exp (a₀_tr + 2 * |innerC0| + 100) ≤ βr ∧ 100 ≤ βr := by
    intro βr hβr
    have h1 : β_lo1 ≤ βr := le_trans ((le_max_left _ _).trans (le_max_left _ _)) hβr
    have h2 : β_lo2 ≤ βr := le_trans ((le_max_right _ _).trans (le_max_left _ _)) hβr
    have h11 : max (max βS βA) (max βTh βPm) ≤ βr := (le_max_left _ _).trans h1
    have h12 : max βsm βtmp ≤ βr := (le_max_right _ _).trans h1
    exact ⟨le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h11,
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h11,
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h11,
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h11,
      (le_max_left _ _).trans h12,
      (le_max_right _ _).trans h12,
      le_trans ((le_max_left _ _).trans (le_max_left _ _)) h2,
      le_trans ((le_max_right _ _).trans (le_max_left _ _)) h2,
      (le_max_right _ _).trans h2,
      (le_max_right _ _).trans hβr⟩
  have hβs_all := hβ_ge βs hβs
  have hβt_all := hβ_ge βt hβt
  have hsc_s := hS ν hν βs hβs_all.1
  have hsc_t := hS ν hν βt hβt_all.1
  rw [← has_def, ← hPs_def] at hsc_s
  rw [← hat_def, ← hPt_def] at hsc_t
  have has50 : 50000 ≤ as := hsc_s.1
  have hat50 : 50000 ≤ at' := hsc_t.1
  have has_pos : 0 < as := by linarith only [has50]
  have hat_pos : 0 < at' := by linarith only [hat50]
  have hβs_pos : 0 < βs := by linarith only [hβs_all.2.2.2.2.2.2.2.2.2]
  have hβt_pos : 0 < βt := by linarith only [hβt_all.2.2.2.2.2.2.2.2.2]
  have hPs_ge : 10 ^ 15 ≤ Ps := by
    have h1 := hsc_s.2.2.2.2.2.1
    have h2 := hβs_all.2.2.2.2.2.2.2.1
    linarith only [h1, h2, hP₀_dm]
  have hPt_ge : 10 ^ 15 ≤ Pt := by
    have h1 := hsc_t.2.2.2.2.2.1
    have h2 := hβt_all.2.2.2.2.2.2.2.1
    linarith only [h1, h2, hP₀_dm]
  have hPs_pos : 0 < Ps := by linarith only [hPs_ge]
  have hPt_pos : 0 < Pt := by linarith only [hPt_ge]
  have hPt_gt1 : 1 < Pt := by linarith only [hPt_ge]
  have hPs_gt1 : 1 < Ps := by linarith only [hPs_ge]
  have hPt_dm : P₀_dm ≤ Pt := by
    have h1 := hsc_t.2.2.2.2.2.1
    have h2 := hβt_all.2.2.2.2.2.2.2.1
    linarith only [h1, h2, hP₀_dm]
  have hat_tr : a₀_tr ≤ at' := by
    have hlog := Real.log_le_log (Real.exp_pos _) hβt_all.2.2.2.2.2.2.2.2.1
    rw [Real.log_exp] at hlog
    linarith only [hlog, hsc_t.2.1, abs_nonneg innerC0]
  have hlogPt_ge : 2 * |innerC0| + 100 ≤ Real.log Pt := by
    have h1 : Real.exp (a₀_tr + 2 * |innerC0| + 100) ≤ Pt :=
      hβt_all.2.2.2.2.2.2.2.2.1.trans hsc_t.2.2.2.2.2.1
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp] at h2
    linarith only [h2, ha₀_tr]
  have hlogPt_le : Real.log Pt ≤ 3 * at' := by
    have h1 := Real.log_le_log hPt_pos hsc_t.2.2.2.2.1
    rw [Real.log_mul (by positivity) hat_pos.ne', Real.log_mul (by norm_num) hβt_pos.ne'] at h1
    have h2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have h3 : Real.log at' ≤ at' := (Real.log_le_sub_one_of_pos hat_pos).trans (by linarith only [])
    linarith only [h1, h2, h3, hsc_t.1, hsc_t.2.1]
  have hPst_near : Ps / 2 ≤ Pt ∧ Pt ≤ 2 * Ps :=
    Pstar_near_bounds (by linarith only [has50]) (by linarith only [hat50]) (by rwa [abs_sub_comm])
  have hat_le_as1 : at' ≤ as + 1 := by linarith only [(abs_le.mp hdiff).1]
  have has_le_at1 : as ≤ at' + 1 := by linarith only [(abs_le.mp hdiff).2]
  set bs := Real.log βs
  set bt := Real.log βt
  have hinter : ∀ r ∈ uIcc bs bt,
      βstar ≤ Real.exp r ∧
      |refA ν (Real.exp r) - as| ≤ 1 ∧
      |refA ν (Real.exp r) - at'| ≤ 1 ∧
      Ps / 2 ≤ refP ν (Real.exp r) ∧ refP ν (Real.exp r) ≤ 2 * Ps ∧
      Pt / 2 ≤ refP ν (Real.exp r) ∧ refP ν (Real.exp r) ≤ 2 * Pt := by
    intro r hr
    have hβr_ge : βstar ≤ Real.exp r := by
      have hmin : Real.log βstar ≤ r := by
        have h1 : Real.log βstar ≤ bs := Real.log_le_log (by linarith only [hβstar_gt1]) hβs
        have h2 : Real.log βstar ≤ bt := Real.log_le_log (by linarith only [hβstar_gt1]) hβt
        rw [mem_uIcc] at hr
        rcases hr with ⟨hl, _⟩ | ⟨hl, _⟩ <;> linarith only [hl, h1, h2]
      calc βstar = Real.exp (Real.log βstar) := (Real.exp_log (by linarith only [hβstar_gt1])).symm
        _ ≤ Real.exp r := Real.exp_le_exp.mpr hmin
    have hmono := (hLipA ν hν).1.monotoneOn
    have hβr_Icc : Real.exp r ∈ uIcc βs βt := by
      rw [mem_uIcc] at hr ⊢
      rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨by rw [← Real.exp_log hβs_pos]; exact Real.exp_le_exp.mpr h1,
          by rw [← Real.exp_log hβt_pos]; exact Real.exp_le_exp.mpr h2⟩
      · right; exact ⟨by rw [← Real.exp_log hβt_pos]; exact Real.exp_le_exp.mpr h1,
          by rw [← Real.exp_log hβs_pos]; exact Real.exp_le_exp.mpr h2⟩
    have hβr_A : βA ≤ Real.exp r := (hβ_ge _ hβr_ge).2.1
    have har_uIcc : refA ν (Real.exp r) ∈ uIcc as at' := by
      rw [mem_uIcc] at hβr_Icc ⊢
      rcases hβr_Icc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨hmono hβs_all.2.1 hβr_A h1, hmono hβr_A hβt_all.2.1 h2⟩
      · right; exact ⟨hmono hβt_all.2.1 hβr_A h1, hmono hβr_A hβs_all.2.1 h2⟩
    have hdas : |refA ν (Real.exp r) - as| ≤ 1 := by
      rw [mem_uIcc] at har_uIcc
      have hd := abs_le.mp hdiff
      rcases har_uIcc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact abs_le.mpr ⟨by linarith only [h1, h2, hd.1, hd.2], by linarith only [h1, h2, hd.1, hd.2]⟩
    have hdat : |refA ν (Real.exp r) - at'| ≤ 1 := by
      rw [mem_uIcc] at har_uIcc
      have hd := abs_le.mp hdiff
      rcases har_uIcc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact abs_le.mpr ⟨by linarith only [h1, h2, hd.1, hd.2], by linarith only [h1, h2, hd.1, hd.2]⟩
    have har50 : 50000 ≤ refA ν (Real.exp r) := (hS ν hν _ (hβ_ge _ hβr_ge).1).1
    have hPsr := Pstar_near_bounds (by linarith only [has50]) (by linarith only [har50]) hdas
    have hPtr := Pstar_near_bounds (by linarith only [hat50]) (by linarith only [har50]) hdat
    exact ⟨hβr_ge, hdas, hdat, hPsr.1, hPsr.2, hPtr.1, hPtr.2⟩
  have hderiv_r : ∀ r ∈ uIcc bs bt, ∀ x ≥ (0 : ℝ),
      ∃ wd : ℝ,
        HasDerivAt (fun r' => profW ν (Real.exp r') x) wd r ∧
        HasDerivAt (fun r' => profEvalE ν (Real.exp r') x) (profEvalE ν (Real.exp r) x * wd) r ∧
        |wd| ≤ 200 * (1 + max 0 (-etaCoord (refP ν (Real.exp r)) x)) := by
    intro r hr x hx
    have hβr_all := hβ_ge (Real.exp r) (hinter r hr).1
    obtain ⟨wd0, _, _, hdw0, _, _, hbw0, _, _⟩ := hPm (Real.exp r) hβr_all.2.2.2.1 ν hν x hx
    have hW_fun : (fun r' => profW ν (Real.exp r') x) =
        fun r' => asmW canonK canonK' (Real.exp r') ν (mZero canonK canonK' (Real.exp r') ν) x := by
      funext r'; unfold profW; rw [abs_of_nonneg hx]
    have hdw : HasDerivAt (fun r' => profW ν (Real.exp r') x) (Real.exp r * wd0) r := by
      rw [hW_fun]
      exact (hdw0.comp r (Real.hasDerivAt_exp r)).congr_deriv (by ring)
    have hdE : HasDerivAt (fun r' => profEvalE ν (Real.exp r') x)
        (profEvalE ν (Real.exp r) x * (Real.exp r * wd0)) r := hdw.exp
    exact ⟨Real.exp r * wd0, hdw, hdE, hbw0⟩
  have hEs_cont : Continuous Es :=
    Real.continuous_exp.comp (hsm ν hν βs hβs_all.2.2.2.2.1).2.2.continuous
  have hEt_cont : Continuous Et :=
    Real.continuous_exp.comp (hsm ν hν βt hβt_all.2.2.2.2.1).2.2.continuous
  have hfs_cont : Continuous fs := (hsm ν hν βs hβs_all.2.2.2.2.1).2.1.continuous
  have hft_cont : Continuous ft := (hsm ν hν βt hβt_all.2.2.2.2.1).2.1.continuous
  -- Step 1: Time-exponential bound `E_r(x) / √(E_s(x) * E_t(x)) ≤ exp (1000 * Ps * δ)`
  have htime_exp : ∀ r ∈ uIcc bs bt, ∀ x ≥ (0 : ℝ),
      profEvalE ν (Real.exp r) x / √(Es x * Et x) ≤ Real.exp (1000 * Ps * δ) := by
    intro r hr x hx
    have hw_bd : ∀ u ∈ uIcc bs bt, ∀ wd,
        HasDerivAt (fun r' => profW ν (Real.exp r') x) wd u → |wd| ≤ 1000 * Ps := by
      intro u hu wd hdw
      obtain ⟨wd', hdw', _, hbw⟩ := hderiv_r u hu x hx
      rw [hdw.unique hdw']
      have hPu := (hinter u hu).2.2.2.2.1
      have hPu_pos : 0 < refP ν (Real.exp u) := by linarith only [(hinter u hu).2.2.2.1, hPs_pos]
      have hneg_eta : max 0 (-etaCoord (refP ν (Real.exp u)) x) ≤ |innerC0| + 2 * Ps := by
        apply max_le (by positivity)
        unfold etaCoord
        have h1 := neg_abs_le innerC0
        have h2 : refP ν (Real.exp u) * (1 - x) ≤ 2 * Ps := by nlinarith only [hPu, hx, hPu_pos]
        linarith only [h1, h2]
      have hc0_le : 1 + |innerC0| ≤ Ps := by
        have h1 : Real.log Pt ≤ Pt := (Real.log_le_sub_one_of_pos hPt_pos).trans (by linarith only [])
        linarith only [hlogPt_ge, h1, hPst_near.2, abs_nonneg innerC0]
      linarith only [hbw, hneg_eta, hc0_le, hPs_pos]
    have hdiff_s : |profW ν (Real.exp r) x - profW ν βs x| ≤ 1000 * Ps * δ := by
      have hmv := (convex_uIcc bs bt).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun r' => profW ν (Real.exp r') x)
        (f' := fun r' => deriv (fun t' => profW ν (Real.exp t') x) r')
        (C := 1000 * Ps)
        (fun u hu => by
          obtain ⟨wd, hdw, _, _⟩ := hderiv_r u hu x hx
          rw [hdw.deriv]; exact hdw.hasDerivWithinAt)
        (fun u hu => by
          obtain ⟨wd, hdw, _, _⟩ := hderiv_r u hu x hx
          rw [Real.norm_eq_abs, hdw.deriv]; exact hw_bd u hu wd hdw)
        left_mem_uIcc hr
      rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.exp_log hβs_pos] at hmv
      have hrs : |r - bs| ≤ δ := by
        change |r - bs| ≤ |bt - bs|
        rw [mem_uIcc] at hr
        rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          exact abs_le.mpr ⟨by linarith only [h1, h2, le_abs_self (bt - bs), neg_abs_le (bt - bs)],
            by linarith only [h1, h2, le_abs_self (bt - bs), neg_abs_le (bt - bs)]⟩
      exact hmv.trans (mul_le_mul_of_nonneg_left hrs (by positivity))
    have hdiff_t : |profW ν (Real.exp r) x - profW ν βt x| ≤ 1000 * Ps * δ := by
      have hmv := (convex_uIcc bs bt).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun r' => profW ν (Real.exp r') x)
        (f' := fun r' => deriv (fun t' => profW ν (Real.exp t') x) r')
        (C := 1000 * Ps)
        (fun u hu => by
          obtain ⟨wd, hdw, _, _⟩ := hderiv_r u hu x hx
          rw [hdw.deriv]; exact hdw.hasDerivWithinAt)
        (fun u hu => by
          obtain ⟨wd, hdw, _, _⟩ := hderiv_r u hu x hx
          rw [Real.norm_eq_abs, hdw.deriv]; exact hw_bd u hu wd hdw)
        right_mem_uIcc hr
      rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.exp_log hβt_pos] at hmv
      have hrt : |r - bt| ≤ δ := by
        change |r - bt| ≤ |bt - bs|
        rw [mem_uIcc] at hr
        rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          exact abs_le.mpr ⟨by linarith only [h1, h2, le_abs_self (bt - bs), neg_abs_le (bt - bs)],
            by linarith only [h1, h2, le_abs_self (bt - bs), neg_abs_le (bt - bs)]⟩
      exact hmv.trans (mul_le_mul_of_nonneg_left hrt (by positivity))
    exact time_exponential hdiff_s hdiff_t
  -- Helper: `Pstar` bounds for `at'`
  have hPt_pstar : 1 * Real.exp (at' / 2) ≤ Pt ∧ Pt ≤ 4 * √at' * Real.exp (at' / 2) := by
    change 1 * Real.exp (at' / 2) ≤ Pstar at' ∧ Pstar at' ≤ 4 * √at' * Real.exp (at' / 2)
    have hpb := Pstar_bounds (by linarith only [hat50] : 1 ≤ at')
    have hsq1 : 1 ≤ √at' := by
      rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt (by linarith only [hat50])
    exact ⟨by nlinarith only [hpb.1, hsq1, Real.exp_pos (at' / 2)], hpb.2⟩
  -- Helper: `gwHalf at' = gw (at' / 2)`
  have hIuT' : IntegrableOn (fun x => Wu x ^ 2 * gw (at' / 2) x) (Ioi 0) :=
    hIuT.congr (ae_of_all _ fun x => by dsimp only; rw [gwHalf_eq_gw_half])
  have hIvT' : IntegrableOn (fun x => Wv x ^ 2 * gw (at' / 2) x) (Ioi 0) :=
    hIvT.congr (ae_of_all _ fun x => by dsimp only; rw [gwHalf_eq_gw_half])
  have hEs_pos_all : ∀ x, 0 < Es x := fun x => Real.exp_pos _
  have hEt_pos_all : ∀ x, 0 < Et x := fun x => Real.exp_pos _
  have hIuE' : IntegrableOn (fun x => Et x * Wu x ^ 2 * gw at' x) (Ioi 0) :=
    hIuE.congr (ae_of_all _ fun x => by dsimp only; rw [mul_pow, Real.sq_sqrt (hEt_pos_all x).le])
  -- Step 2: Fuel term `Fu x := (√(Es x))⁻¹ * ((Et x - Es x) * Wu x)`
  let Fu : ℝ → ℝ := fun x => (√(Es x))⁻¹ * ((Et x - Es x) * Wu x)
  have hFu_meas : AEStronglyMeasurable Fu (volume.restrict (Ioi 0)) :=
    ((hEs_cont.sqrt.inv₀ fun x => (Real.sqrt_pos.mpr (Real.exp_pos _)).ne').aestronglyMeasurable).mul
      ((hEt_cont.sub hEs_cont).aestronglyMeasurable.mul hWu)
  let dtExt : ℝ → ℝ := fun x => if x ≤ 1 then depth at' 1 x else 0
  have hFuel_pt : ∀ x ≥ (0 : ℝ),
      |Fu x| ≤ δ * Real.exp (1000 * Ps * δ) * (C1 * (1 + at')) *
        (((1 + 4 * (H + 2) * (at' + |Real.log 4|)) * √(Et x) + Pt ^ (-H)) * |Wu x|) := by
    intro x hx
    have hEs_pos : 0 < Es x := Real.exp_pos _
    have hEt_pos : 0 < Et x := Real.exp_pos _
    have hE_deriv : ∀ r ∈ uIcc bs bt, ∀ wd,
        HasDerivAt (fun r' => profW ν (Real.exp r') x) wd r →
        |profEvalE ν (Real.exp r) x * wd| / √(Es x) ≤
          Real.exp (1000 * Ps * δ) * (C1 * (1 + at')) * ((1 + dtExt x) * √(Et x)) := by
      intro r hr wd hdw
      obtain ⟨wd', hdw', _, hbw⟩ := hderiv_r r hr x hx
      have hwd_eq : wd = wd' := hdw.unique hdw'
      subst hwd_eq
      have hte := htime_exp r hr x hx
      have hPr_le : refP ν (Real.exp r) ≤ 2 * Pt := (hinter r hr).2.2.2.2.2.2
      have hwd_dt : |wd| ≤ C1 * (1 + at') * (1 + dtExt x) := by
        have hdt_nn : 0 ≤ dtExt x := by
          unfold dtExt
          split_ifs with hx1
          · rw [depth_one_eq_integral]
            exact intervalIntegral.integral_nonneg hx1 fun y hy => by
              rw [thermalV_eq_Wd]; exact Wd_nonneg hat_pos.le (hx.trans hy.1)
          · exact le_rfl
        have h1 : max 0 (-etaCoord (refP ν (Real.exp r)) x) ≤ |innerC0| + 8 * at' * dtExt x := by
          apply max_le (by positivity)
          unfold etaCoord dtExt
          split_ifs with hx1
          · have hPt2 : 2 ≤ Pstar at' := by change 2 ≤ Pt; linarith only [hPt_ge]
            have hdl : Pt * (1 - x) ≤ 4 * at' * depth at' 1 x :=
              depth_linear_lower (by linarith only [hat50]) hPt2 hx hx1
            have h1mx_nn : 0 ≤ 1 - x := by linarith only [hx1]
            have hPr_1mx : refP ν (Real.exp r) * (1 - x) ≤ 2 * Pt * (1 - x) :=
              mul_le_mul_of_nonneg_right hPr_le h1mx_nn
            linarith only [neg_abs_le innerC0, hPr_1mx, hdl]
          · have hx_gt1 : 1 < x := not_le.mp hx1
            have hPr_pos : 0 < refP ν (Real.exp r) := by linarith only [(hinter r hr).2.2.2.2.2.1, hPt_pos]
            have hmul_pos : 0 ≤ refP ν (Real.exp r) * (x - 1) := by nlinarith only [hPr_pos, hx_gt1]
            linarith only [neg_abs_le innerC0, hmul_pos]
        have h2 : 200 * (1 + (|innerC0| + 8 * at' * dtExt x)) ≤ C1 * (1 + at') * (1 + dtExt x) := by
          rw [hC1_def]
          have ha1 : 1 + |innerC0| ≤ (1 + |innerC0| + 8) * (1 + at') := by
            nlinarith only [hat_pos, abs_nonneg innerC0]
          have ha2 : 8 * at' * dtExt x ≤ (1 + |innerC0| + 8) * (1 + at') * dtExt x := by
            have hA : 8 * at' ≤ (1 + |innerC0| + 8) * (1 + at') := by nlinarith only [hat_pos, abs_nonneg innerC0]
            exact mul_le_mul_of_nonneg_right hA hdt_nn
          linarith only [ha1, ha2]
        linarith only [hbw, h1, h2]
      have hEr_pos : 0 < profEvalE ν (Real.exp r) x := Real.exp_pos _
      rw [abs_mul, abs_of_pos hEr_pos]
      have hrew : profEvalE ν (Real.exp r) x * |wd| / √(Es x) =
          (profEvalE ν (Real.exp r) x / √(Es x * Et x)) * |wd| * √(Et x) := by
        rw [Real.sqrt_mul hEs_pos.le]
        field_simp [(Real.sqrt_pos.mpr hEs_pos).ne', (Real.sqrt_pos.mpr hEt_pos).ne']
      rw [hrew]
      calc (profEvalE ν (Real.exp r) x / √(Es x * Et x)) * |wd| * √(Et x)
          ≤ Real.exp (1000 * Ps * δ) * (C1 * (1 + at') * (1 + dtExt x)) * √(Et x) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hte hwd_dt (abs_nonneg _) (Real.exp_pos _).le)
              (Real.sqrt_nonneg _)
        _ = Real.exp (1000 * Ps * δ) * (C1 * (1 + at')) * ((1 + dtExt x) * √(Et x)) := by ring
    set M_E := √(Es x) * (Real.exp (1000 * Ps * δ) * (C1 * (1 + at')) * ((1 + dtExt x) * √(Et x)))
    have hmv := (convex_uIcc bs bt).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun r' => profEvalE ν (Real.exp r') x)
      (f' := fun r' => deriv (fun t' => profEvalE ν (Real.exp t') x) r')
      (C := M_E)
      (fun r hr => by
        obtain ⟨_, _, hdE, _⟩ := hderiv_r r hr x hx
        rw [hdE.deriv]; exact hdE.hasDerivWithinAt)
      (fun r hr => by
        obtain ⟨wd, hdw, hdE, _⟩ := hderiv_r r hr x hx
        rw [Real.norm_eq_abs, hdE.deriv]
        have h1 := hE_deriv r hr wd hdw
        have h2 := (div_le_iff₀ (Real.sqrt_pos.mpr hEs_pos)).mp h1
        linarith only [h2])
      left_mem_uIcc right_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.exp_log hβs_pos, Real.exp_log hβt_pos] at hmv
    have hdiv : |Et x - Es x| / √(Es x) ≤
        δ * Real.exp (1000 * Ps * δ) * (C1 * (1 + at')) * ((1 + dtExt x) * √(Et x)) := by
      have h1 := div_le_div_of_nonneg_right hmv (Real.sqrt_pos.mpr hEs_pos).le
      have hrew : M_E * |bt - bs| / √(Es x) =
          δ * Real.exp (1000 * Ps * δ) * (C1 * (1 + at')) * ((1 + dtExt x) * √(Et x)) := by
        dsimp only [M_E, δ]; field_simp [(Real.sqrt_pos.mpr hEs_pos).ne']; ring
      linarith only [h1, hrew]
    have hdm_x : (1 + dtExt x) * √(Et x) ≤
        (1 + 4 * (H + 2) * (at' + |Real.log 4|)) * √(Et x) + Pt ^ (-H) := by
      refine hdm hat_pos hPt_dm hPt_pstar.2 ?_ ?_ x hx
      · intro z hz0 hz1
        have hth := ((hTh βt hβt_all.2.2.1 ν hν).2.1 z ⟨hz0, hz1⟩).2
        unfold Et profEvalE profW dtExt
        rw [abs_of_nonneg hz0, ite_eq_left_iff.mpr fun h => absurd hz1 h]
        exact hth
      · intro z hz1
        unfold dtExt
        exact ite_eq_right_iff.mpr fun h => absurd (not_le.mpr hz1) (not_not.mpr h)
    have hFu_abs : |Fu x| = |Et x - Es x| / √(Es x) * |Wu x| := by
      unfold Fu
      rw [abs_mul, abs_mul, abs_inv, abs_of_pos (Real.sqrt_pos.mpr hEs_pos), div_eq_inv_mul]
      ring
    rw [hFu_abs]
    have hfac_nn : 0 ≤ δ * Real.exp (1000 * Ps * δ) * (C1 * (1 + at')) := by positivity
    calc |Et x - Es x| / √(Es x) * |Wu x|
        ≤ (δ * Real.exp (1000 * Ps * δ) * (C1 * (1 + at')) * ((1 + dtExt x) * √(Et x))) * |Wu x| :=
          mul_le_mul_of_nonneg_right hdiv (abs_nonneg _)
      _ ≤ (δ * Real.exp (1000 * Ps * δ) * (C1 * (1 + at')) *
            ((1 + 4 * (H + 2) * (at' + |Real.log 4|)) * √(Et x) + Pt ^ (-H))) * |Wu x| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdm_x hfac_nn) (abs_nonneg _)
      _ = _ := by ring
  have htr_u := htr hat_tr hdiff hPt_pstar.1 hPt_pstar.2 hEt_cont.measurable hWu
    (fun x _ => (Real.exp_pos _).le)
    (fun x hx1 => by
      have hth := ((hTh βt hβt_all.2.2.1 ν hν).2.2 x hx1).2
      unfold Et profEvalE profW; rw [abs_of_nonneg (by linarith only [hx1])]; exact hth)
    hIuE' hIuT'
  have hemb_u := reserve_embedding_aemeas (by linarith only [hat50]) hdiff hWu hIuT'
  set k_dm : ℝ := 1 + 4 * (H + 2) * (at' + |Real.log 4|)
  have hk_dm_pos : 0 < k_dm := by positivity
  have hFu_int_bd : IntegrableOn (fun x => Fu x ^ 2 * gw as x) (Ioi 0) ∧
      xNorm as Fu ≤ C_fuel * (1 + as) ^ 2 * δ * Real.exp (1000 * Ps * δ) *
        (xNorm at' (fun x => √(Et x) * Wu x) + Pt ^ (-H) * xTildeNorm at' Wu) := by
    let g1 : ℝ → ℝ := fun x => k_dm * (√(Et x) * |Wu x|)
    let g2 : ℝ → ℝ := fun x => Pt ^ (-H) * |Wu x|
    have hg1_m : AEStronglyMeasurable g1 (volume.restrict (Ioi 0)) :=
      aestronglyMeasurable_const.mul (hEt_cont.sqrt.aestronglyMeasurable.mul (continuous_abs.comp_aestronglyMeasurable hWu))
    have hg2_m : AEStronglyMeasurable g2 (volume.restrict (Ioi 0)) :=
      aestronglyMeasurable_const.mul (continuous_abs.comp_aestronglyMeasurable hWu)
    have hsq_g1 : IntegrableOn (fun x => (√(Et x) * |Wu x|) ^ 2 * gw as x) (Ioi 0) :=
      htr_u.1.congr (ae_of_all _ fun x => by dsimp only; rw [mul_pow, Real.sq_sqrt (hEt_pos_all x).le, sq_abs])
    have hsq_g2 : IntegrableOn (fun x => |Wu x| ^ 2 * gw as x) (Ioi 0) :=
      hemb_u.1.congr (ae_of_all _ fun x => by dsimp only; rw [sq_abs])
    have hsum := xNorm_add_le_two hg1_m hg2_m (integrableOn_const_mul_sq hsq_g1) (integrableOn_const_mul_sq hsq_g2)
    set cF := δ * Real.exp (1000 * Ps * δ) * (C1 * (1 + at'))
    have hcF_nn : 0 ≤ cF := by positivity
    have hdom := xNorm_mono_Ioi hFu_meas (integrableOn_const_mul_sq (c := cF) hsum.1) fun x hx => by
      have hpt := hFuel_pt x (le_of_lt hx)
      have heq : cF * (g1 x + g2 x) =
          δ * Real.exp (1000 * Ps * δ) * (C1 * (1 + at')) *
            (((1 + 4 * (H + 2) * (at' + |Real.log 4|)) * √(Et x) + Pt ^ (-H)) * |Wu x|) := by
        dsimp only [cF, g1, g2, k_dm]; ring
      linarith only [hpt, heq]
    refine ⟨hdom.1, ?_⟩
    rw [xNorm_const_mul, abs_of_nonneg hcF_nn] at hdom
    have hx_g1 : xNorm as g1 = k_dm * √(∫ x in Ioi 0, Et x * Wu x ^ 2 * gw as x) := by
      rw [xNorm_const_mul, abs_of_pos hk_dm_pos]
      unfold xNorm
      exact congrArg (k_dm * Real.sqrt ·) (setIntegral_congr_fun measurableSet_Ioi fun x _ => by
        rw [mul_pow, Real.sq_sqrt (hEt_pos_all x).le, sq_abs])
    have hx_g2 : xNorm as g2 = Pt ^ (-H) * √(∫ x in Ioi 0, Wu x ^ 2 * gw as x) := by
      rw [xNorm_const_mul, abs_of_pos (Real.rpow_pos_of_pos hPt_pos _)]
      unfold xNorm
      exact congrArg (Pt ^ (-H) * Real.sqrt ·) (setIntegral_congr_fun measurableSet_Ioi fun x _ => by rw [sq_abs])
    have hEt_norm_eq : √(∫ x in Ioi 0, Et x * Wu x ^ 2 * gw at' x) = xNorm at' (fun x => √(Et x) * Wu x) := by
      unfold xNorm
      exact congrArg Real.sqrt (setIntegral_congr_fun measurableSet_Ioi fun x _ => by
        rw [mul_pow, Real.sq_sqrt (hEt_pos_all x).le])
    have hTilde_eq : √(∫ x in Ioi 0, Wu x ^ 2 * gw (at' / 2) x) = xTildeNorm at' Wu := by
      unfold xTildeNorm
      exact congrArg Real.sqrt (setIntegral_congr_fun measurableSet_Ioi fun x _ => by rw [gwHalf_eq_gw_half])
    have htr_le : xNorm as g1 + xNorm as g2 ≤
        k_dm * Etr * xNorm at' (fun x => √(Et x) * Wu x) + (k_dm + 1) * (Pt ^ (-H) * xTildeNorm at' Wu) := by
      rw [hx_g1, hx_g2]
      have h1 := htr_u.2
      rw [hEt_norm_eq, hTilde_eq] at h1
      have h2 := hemb_u.2
      rw [hTilde_eq] at h2
      have h1' := mul_le_mul_of_nonneg_left h1 hk_dm_pos.le
      have h2' := mul_le_mul_of_nonneg_left h2 (Real.rpow_pos_of_pos hPt_pos (-H)).le
      linarith only [h1', h2']
    have hk_dm_le : k_dm ≤ (Ddm + 4 * (H + 2)) * (1 + as) := by
      have h1 : 1 + 4 * (H + 2) * |Real.log 4| ≤ Ddm := by
        rw [hDdm_def]; nlinarith only [hH, abs_nonneg (Real.log 4)]
      have h2 : Ddm ≤ Ddm * (1 + as) :=
        le_mul_of_one_le_right hDdm_pos.le (by linarith only [has_pos])
      dsimp only [k_dm]
      nlinarith only [h1, h2, hat_le_as1, hH]
    have h1at_le : 1 + at' ≤ 2 * (1 + as) := by linarith only [hat_le_as1, has_pos]
    have hcoef : 2 * cF * (max (k_dm * Etr) (k_dm + 1)) ≤
        C_fuel * (1 + as) ^ 2 * δ * Real.exp (1000 * Ps * δ) := by
      have hmax_le : max (k_dm * Etr) (k_dm + 1) ≤ (Ddm + 4 * (H + 2)) * (Etr + 2) * (1 + as) := by
        apply max_le
        · have := mul_le_mul_of_nonneg_right hk_dm_le hEtr_pos.le
          have hnn : 0 ≤ (Ddm + 4 * (H + 2)) * (1 + as) := by positivity
          nlinarith only [this, hnn]
        · have h1 : 1 ≤ (Ddm + 4 * (H + 2)) * (1 + as) := by
            have hD1 : 1 ≤ Ddm := by
              rw [hDdm_def]
              have hnn : 0 ≤ 4 * (H + 2) * (1 + |Real.log 4|) := by positivity
              linarith only [hnn]
            nlinarith only [hD1, has_pos, hH]
          nlinarith only [hk_dm_le, h1, hEtr_pos]
      have hmul : 2 * (C1 * (1 + at')) * max (k_dm * Etr) (k_dm + 1) ≤
          C_fuel * (1 + as) ^ 2 := by
        rw [hC_fuel_def]
        have h1 : 2 * (C1 * (1 + at')) ≤ 4 * C1 * (1 + as) := by nlinarith only [h1at_le, hC1_pos]
        have h2 := mul_le_mul h1 hmax_le (le_trans (by positivity) (le_max_left _ _)) (by positivity)
        linarith only [h2]
      calc 2 * cF * max (k_dm * Etr) (k_dm + 1)
          = (2 * (C1 * (1 + at')) * max (k_dm * Etr) (k_dm + 1)) * δ * Real.exp (1000 * Ps * δ) := by
            dsimp only [cF]; ring
        _ ≤ C_fuel * (1 + as) ^ 2 * δ * Real.exp (1000 * Ps * δ) := by
            have hde : 0 ≤ δ * Real.exp (1000 * Ps * δ) := by positivity
            have := mul_le_mul_of_nonneg_right hmul hde
            linarith only [this]
    have hnorm_nn : 0 ≤ xNorm at' (fun x => √(Et x) * Wu x) + Pt ^ (-H) * xTildeNorm at' Wu := by
      have := xNorm_nonneg at' (fun x => √(Et x) * Wu x)
      have htn : 0 ≤ xTildeNorm at' Wu := Real.sqrt_nonneg _
      positivity
    have hsum_le : xNorm as g1 + xNorm as g2 ≤
        max (k_dm * Etr) (k_dm + 1) * (xNorm at' (fun x => √(Et x) * Wu x) + Pt ^ (-H) * xTildeNorm at' Wu) := by
      have h1 := le_max_left (k_dm * Etr) (k_dm + 1)
      have h2 := le_max_right (k_dm * Etr) (k_dm + 1)
      have hn1 := xNorm_nonneg at' (fun x => √(Et x) * Wu x)
      have hn2 : 0 ≤ Pt ^ (-H) * xTildeNorm at' Wu :=
        mul_nonneg (Real.rpow_pos_of_pos hPt_pos _).le (Real.sqrt_nonneg _)
      nlinarith only [htr_le, h1, h2, hn1, hn2]
    calc xNorm as Fu ≤ cF * xNorm as (fun x => g1 x + g2 x) := hdom.2
      _ ≤ cF * (2 * (xNorm as g1 + xNorm as g2)) := mul_le_mul_of_nonneg_left hsum.2 hcF_nn
      _ ≤ 2 * cF * (max (k_dm * Etr) (k_dm + 1) *
            (xNorm at' (fun x => √(Et x) * Wu x) + Pt ^ (-H) * xTildeNorm at' Wu)) := by
          have := mul_le_mul_of_nonneg_left hsum_le (show 0 ≤ 2 * cF by positivity)
          linarith only [this]
      _ = (2 * cF * max (k_dm * Etr) (k_dm + 1)) *
            (xNorm at' (fun x => √(Et x) * Wu x) + Pt ^ (-H) * xTildeNorm at' Wu) := by ring
      _ ≤ C_fuel * (1 + as) ^ 2 * δ * Real.exp (1000 * Ps * δ) *
            (xNorm at' (fun x => √(Et x) * Wu x) + Pt ^ (-H) * xTildeNorm at' Wu) :=
          mul_le_mul_of_nonneg_right hcoef hnorm_nn
  -- Step 3: Temperature term `Fv x := (√(Es x))⁻¹ * ((Et x * ft x - Es x * fs x) * Wv x)`
  let Fv : ℝ → ℝ := fun x => (√(Es x))⁻¹ * ((Et x * ft x - Es x * fs x) * Wv x)
  have hFv_meas : AEStronglyMeasurable Fv (volume.restrict (Ioi 0)) :=
    ((hEs_cont.sqrt.inv₀ fun x => (Real.sqrt_pos.mpr (Real.exp_pos _)).ne').aestronglyMeasurable).mul
      (((hEt_cont.mul hft_cont).sub (hEs_cont.mul hfs_cont)).aestronglyMeasurable.mul hWv)
  have hd_strip_small : (1 + as) * ((|innerC0| + KH * Real.log Pt) / Pt) ≤ 1 / 4 ∧
      (|innerC0| + KH * Real.log Pt) / Pt ≤ 1 / 4 := by
    have h1 := hsm1 ν hν βt hβt_all.2.2.2.2.2.2.1
    rw [← hat_def, hQsmall_eval, Real.rpow_neg_one, ← div_eq_mul_inv] at h1
    have hnum : (1 + as) * (|innerC0| + KH * Real.log Pt) ≤
        (200 * (1 + |innerC0| + KH) + 1) * (1 + at') ^ 2 := by
      have h1as : 1 + as ≤ 2 * (1 + at') := by linarith only [has_le_at1, hat_pos]
      have h2 : |innerC0| + KH * Real.log Pt ≤ (1 + |innerC0| + KH) * (3 * (1 + at')) := by
        nlinarith only [hlogPt_le, hKH_pos, hat_pos, abs_nonneg innerC0]
      have hlog_nn : 0 ≤ Real.log Pt := Real.log_nonneg hPt_gt1.le
      have hmul := mul_le_mul h1as h2 (by positivity) (by positivity)
      have hrew : 2 * (1 + at') * ((1 + |innerC0| + KH) * (3 * (1 + at'))) =
          6 * (1 + |innerC0| + KH) * (1 + at') ^ 2 := by ring
      have hsq : 0 ≤ (1 + |innerC0| + KH) * (1 + at') ^ 2 := by positivity
      have hsq2 : 0 ≤ (1 + at') ^ 2 := sq_nonneg _
      linarith only [hmul, hrew, hsq, hsq2]
    have hle1 : (1 + as) * ((|innerC0| + KH * Real.log Pt) / Pt) ≤ 1 / 4 := by
      rw [← mul_div_assoc]
      calc (1 + as) * (|innerC0| + KH * Real.log Pt) / Pt
          ≤ (200 * (1 + |innerC0| + KH) + 1) * (1 + at') ^ 2 / Pt :=
            div_le_div_of_nonneg_right hnum hPt_pos.le
        _ ≤ (200 * (1 + |innerC0| + KH) + 1) * (1 + at') ^ 2 / βt :=
            div_le_div_of_nonneg_left (by positivity) hβt_pos hsc_t.2.2.2.2.2.1
        _ ≤ 1 / 4 := h1
    have hle2 : (|innerC0| + KH * Real.log Pt) / Pt ≤ 1 / 4 := by
      have hnn : 0 ≤ (|innerC0| + KH * Real.log Pt) / Pt := by
        have := Real.log_nonneg hPt_gt1.le; positivity
      have h1as : 1 ≤ 1 + as := by linarith only [has_pos]
      nlinarith only [hle1, hnn, h1as]
    exact ⟨hle1, hle2⟩
  set B_strip : ℝ := 10 ^ 15 * (1 + |innerC0| + KH) ^ 2 * (1 + as) ^ 2
  have hB_strip_pos : 0 < B_strip := by positivity
  have hTemp_pt := hTemp_pt_all βs βt hβs_all.2.2.2.2.2.1 hβt_all.2.2.2.2.2.1 hdiff
  -- Integrate `Fv^2 * gw as` on `(0, ∞)` by bounding `Fv x ^ 2 * gw as x` directly!
  set Ssup := sSup ((fun x => |Wv x|) '' stripSet Pt KH)
  have hSsup_nn : 0 ≤ Ssup := Real.sSup_nonneg fun _ ⟨_, _, hx⟩ => hx ▸ abs_nonneg _
  have hFv_int_bd : IntegrableOn (fun x => Fv x ^ 2 * gw as x) (Ioi 0) ∧
      xNorm as Fv ≤ C_strip * (1 + as) ^ 3 * δ * Ssup + 2 * δ * Pt ^ (-H) * xTildeNorm at' Wv := by
    let indSt : ℝ → ℝ := (stripSet Pt KH).indicator (fun _ => 1)
    have hstrip_meas : MeasurableSet (stripSet Pt KH) := by
      unfold stripSet etaCoord
      exact (measurableSet_Ici).inter
        (measurableSet_Iic.preimage (continuous_abs.comp (continuous_const.add
          (continuous_const.mul (continuous_id.sub continuous_const)))).measurable)
    -- Bound `∫_{stripSet Pt KH} gw as x`
    have hstrip_sub : stripSet Pt KH ⊆ Icc (cutPoint (-KH) Pt) (cutPoint KH Pt) := by
      intro x hx
      obtain ⟨hl, hr⟩ := abs_le.mp hx.2
      unfold etaCoord at hl hr
      unfold cutPoint
      constructor
      · have : (-KH * Real.log Pt - innerC0) / Pt ≤ x - 1 := (div_le_iff₀ hPt_pos).mpr (by linarith only [hl])
        linarith only [this]
      · have : x - 1 ≤ (KH * Real.log Pt - innerC0) / Pt := (le_div_iff₀ hPt_pos).mpr (by linarith only [hr])
        linarith only [this]
    have hgw_strip_le : ∀ x ∈ stripSet Pt KH, gw as x ≤ 12 * (1 + as) / Ps := by
      intro x hx
      have hxm1 : |x - 1| ≤ (|innerC0| + KH * Real.log Pt) / Pt := by
        have h1 := hx.2
        unfold etaCoord at h1
        have h2 : Pt * |x - 1| ≤ |innerC0| + KH * Real.log Pt := by
          have := abs_sub_abs_le_abs_sub (Pt * (x - 1)) (-innerC0)
          rw [sub_neg_eq_add, abs_neg, add_comm, abs_mul, abs_of_pos hPt_pos] at this
          linarith only [this, h1]
        exact (le_div_iff₀' hPt_pos).mpr h2
      have hx_lo : 1 - (|innerC0| + KH * Real.log Pt) / Pt ≤ x := by linarith only [(abs_le.mp hxm1).1]
      have hx2_lo : 1 - 2 * ((|innerC0| + KH * Real.log Pt) / Pt) ≤ x ^ 2 := by
        set d0 := (|innerC0| + KH * Real.log Pt) / Pt
        have h1 : 0 ≤ 1 - d0 := by linarith only [hd_strip_small.2]
        have h2 : (1 - d0) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ h1 hx_lo 2
        nlinarith only [h2, sq_nonneg d0]
      have has_x2 : as / 2 - 1 ≤ as * x ^ 2 / 2 := by
        have h1 : as * ((|innerC0| + KH * Real.log Pt) / Pt) ≤ 1 / 4 := by
          have hnn : 0 ≤ (|innerC0| + KH * Real.log Pt) / Pt := by
            have := Real.log_nonneg hPt_gt1.le; positivity
          nlinarith only [hd_strip_small.1, hnn]
        nlinarith only [hx2_lo, h1, has_pos]
      have hgw_e : gw as x ≤ Real.exp 1 * Real.exp (-(as / 2)) := by
        unfold gw
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        linarith only [has_x2]
      have hexp_s : Real.exp (-(as / 2)) ≤ 4 * √as / Ps := by
        have hpb : Ps ≤ 4 * √as * Real.exp (as / 2) := (Pstar_bounds (by linarith only [has50] : 1 ≤ as)).2
        rw [le_div_iff₀ hPs_pos, Real.exp_neg]
        have hmul := mul_le_mul_of_nonneg_left hpb (Real.exp_pos (-(as / 2))).le
        rw [Real.exp_neg] at hmul
        have hinv : (Real.exp (as / 2))⁻¹ * (4 * √as * Real.exp (as / 2)) = 4 * √as := by
          field_simp [(Real.exp_pos (as / 2)).ne']
        linarith only [hmul, hinv]
      have hsq_as : √as ≤ 1 + as := by
        have : √as ≤ as := by
          rw [Real.sqrt_le_left has_pos.le]; nlinarith only [has50]
        linarith only [this]
      have he1 : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
      calc gw as x ≤ Real.exp 1 * (4 * √as / Ps) :=
            hgw_e.trans (mul_le_mul_of_nonneg_left hexp_s (Real.exp_pos 1).le)
        _ ≤ 3 * (4 * (1 + as) / Ps) :=
            mul_le_mul he1 (div_le_div_of_nonneg_right (by linarith only [hsq_as]) hPs_pos.le) (by positivity) (by norm_num)
        _ = 12 * (1 + as) / Ps := by ring
    -- Dominate `Fv x ^ 2 * gw as x` on `Ioi 0` by `stripDom x + tailDom x`
    let stripDom : ℝ → ℝ :=
      (stripSet Pt KH).indicator fun x => (B_strip * Ps * δ * Ssup) ^ 2 * gw as x
    let tailDom : ℝ → ℝ :=
      fun x => (Pt ^ (-H) * δ) ^ 2 * (Wv x ^ 2 * gw as x) + (Pt ^ (-H) * δ) ^ 2 * (Wv x ^ 2 * gw (at' / 2) x)
    have hstrip_int : IntegrableOn stripDom (Ioi 0) := by
      have hgw_int : IntegrableOn (gw as) (Ioi 0) := by
        have h1 : Integrable (fun x : ℝ => Real.exp (-(as / 2) * x ^ 2)) :=
          integrable_exp_neg_mul_sq (by positivity)
        have heq : gw as = fun x => Real.exp (-(as / 2) * x ^ 2) := by
          funext x; unfold gw; congr 1; ring
        rw [heq]; exact h1.integrableOn
      exact (hgw_int.const_mul _).indicator hstrip_meas
    have hemb_v := reserve_embedding_aemeas (by linarith only [hat50]) hdiff hWv hIvT'
    have htail_int : IntegrableOn tailDom (Ioi 0) :=
      (hemb_v.1.const_mul _).add (hIvT'.const_mul _)
    have hFv_pt_sq : ∀ x ∈ Ioi (0 : ℝ), Fv x ^ 2 * gw as x ≤ stripDom x + tailDom x := by
      intro x hx
      have hFv_abs : |Fv x| = |Et x * ft x - Es x * fs x| / √(Es x) * |Wv x| := by
        unfold Fv
        rw [abs_mul, abs_mul, abs_inv, abs_of_pos (Real.sqrt_pos.mpr (hEs_pos_all x)), div_eq_inv_mul]
        ring
      have htail_nn : 0 ≤ tailDom x := by
        dsimp only [tailDom]
        exact add_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (gw_pos _ _).le))
          (mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (gw_pos _ _).le))
      have hstrip_nn : 0 ≤ stripDom x :=
        Set.indicator_nonneg (fun _ _ => mul_nonneg (sq_nonneg _) (gw_pos _ _).le) _
      by_cases hst : x ∈ stripSet Pt KH
      · have h1 := (hTemp_pt x hx.le).1 hst
        have hWv_le : |Wv x| ≤ Ssup := le_csSup hBdd ⟨x, hst, rfl⟩
        have h2 : |Fv x| ≤ B_strip * Ps * δ * Ssup := by
          rw [hFv_abs]
          exact mul_le_mul h1 hWv_le (abs_nonneg _) (by positivity)
        have h3 : Fv x ^ 2 ≤ (B_strip * Ps * δ * Ssup) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
        have h4 : Fv x ^ 2 * gw as x ≤ stripDom x := by
          dsimp only [stripDom]; rw [Set.indicator_of_mem hst]
          exact mul_le_mul_of_nonneg_right h3 (gw_pos _ _).le
        linarith only [h4, htail_nn]
      · rcases le_or_gt x 2 with hx2 | hx2
        · have h1 := (hTemp_pt x hx.le).2.1 hst hx2
          have h2 : |Fv x| ≤ Pt ^ (-H) * δ * |Wv x| := by
            rw [hFv_abs]; exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
          have h3 : Fv x ^ 2 ≤ (Pt ^ (-H) * δ) ^ 2 * Wv x ^ 2 := by
            rw [← sq_abs, ← sq_abs (Wv x), ← mul_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) h2 2
          have h4 : Fv x ^ 2 * gw as x ≤ (Pt ^ (-H) * δ) ^ 2 * (Wv x ^ 2 * gw as x) := by
            have := mul_le_mul_of_nonneg_right h3 (gw_pos as x).le; linarith only [this]
          have h5 : 0 ≤ (Pt ^ (-H) * δ) ^ 2 * (Wv x ^ 2 * gw (at' / 2) x) :=
            mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (gw_pos _ _).le)
          dsimp only [tailDom]; linarith only [h4, h5, hstrip_nn]
        · have h1 := (hTemp_pt x hx.le).2.2 hx2.le
          have h2 : |Fv x| * √(gw as x) ≤ Pt ^ (-H) * δ * |Wv x| * √(gw (at' / 2) x) := by
            rw [hFv_abs]
            have := mul_le_mul_of_nonneg_right h1 (abs_nonneg (Wv x))
            linarith only [this]
          have h3 : Fv x ^ 2 * gw as x ≤ (Pt ^ (-H) * δ) ^ 2 * (Wv x ^ 2 * gw (at' / 2) x) := by
            have hsq := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) h2 2
            have hL : (|Fv x| * √(gw as x)) ^ 2 = Fv x ^ 2 * gw as x := by
              rw [mul_pow, sq_abs, Real.sq_sqrt (gw_pos _ _).le]
            have hR : (Pt ^ (-H) * δ * |Wv x| * √(gw (at' / 2) x)) ^ 2 =
                (Pt ^ (-H) * δ) ^ 2 * (Wv x ^ 2 * gw (at' / 2) x) := by
              rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt (gw_pos _ _).le]; ring
            linarith only [hsq, hL, hR]
          have h4 : 0 ≤ (Pt ^ (-H) * δ) ^ 2 * (Wv x ^ 2 * gw as x) :=
            mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (gw_pos _ _).le)
          dsimp only [tailDom]; linarith only [h3, h4, hstrip_nn]
    have hFv_int : IntegrableOn (fun x => Fv x ^ 2 * gw as x) (Ioi 0) := by
      refine Integrable.mono' (hstrip_int.add htail_int)
        ((hFv_meas.pow 2).mul (continuous_gw as).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos _ _).le)]
      exact hFv_pt_sq x hx
    refine ⟨hFv_int, ?_⟩
    -- Evaluate upper bound on `∫ stripDom` and `∫ tailDom`
    have hstrip_int_le : ∫ x in Ioi (0 : ℝ), stripDom x ≤
        (C_strip * (1 + as) ^ 3 * δ * Ssup) ^ 2 := by
      have hgw_int_st : ∫ x in Ioi (0 : ℝ), (stripSet Pt KH).indicator (gw as) x ≤
          144 * KH * (1 + as) ^ 2 / Ps ^ 2 := by
        have hle_ind : ∀ x, (stripSet Pt KH).indicator (gw as) x ≤
            (Icc (cutPoint (-KH) Pt) (cutPoint KH Pt)).indicator (fun _ => 12 * (1 + as) / Ps) x := by
          intro x
          by_cases hx : x ∈ stripSet Pt KH
          · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hstrip_sub hx)]
            exact hgw_strip_le x hx
          · rw [Set.indicator_of_notMem hx]
            exact Set.indicator_nonneg (fun _ _ => by positivity) _
        have hI1 : IntegrableOn ((stripSet Pt KH).indicator (gw as)) (Ioi 0) := by
          have hgw_int : Integrable (gw as) := by
            have h1 : Integrable (fun x : ℝ => Real.exp (-(as / 2) * x ^ 2)) :=
              integrable_exp_neg_mul_sq (by positivity)
            have heq : gw as = fun x => Real.exp (-(as / 2) * x ^ 2) := by
              funext x; unfold gw; congr 1; ring
            rw [heq]; exact h1
          exact (hgw_int.integrableOn).indicator hstrip_meas
        have hI2' : Integrable ((Icc (cutPoint (-KH) Pt) (cutPoint KH Pt)).indicator
            (fun _ => 12 * (1 + as) / Ps)) :=
          (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
        have h1 : ∫ x in Ioi (0 : ℝ), (stripSet Pt KH).indicator (gw as) x ≤
            ∫ x, (Icc (cutPoint (-KH) Pt) (cutPoint KH Pt)).indicator (fun _ => 12 * (1 + as) / Ps) x := by
          calc ∫ x in Ioi (0 : ℝ), (stripSet Pt KH).indicator (gw as) x
              ≤ ∫ x in Ioi (0 : ℝ), (Icc (cutPoint (-KH) Pt) (cutPoint KH Pt)).indicator
                  (fun _ => 12 * (1 + as) / Ps) x :=
                setIntegral_mono_on hI1 hI2'.integrableOn measurableSet_Ioi fun x _ => hle_ind x
            _ ≤ ∫ x, (Icc (cutPoint (-KH) Pt) (cutPoint KH Pt)).indicator
                  (fun _ => 12 * (1 + as) / Ps) x :=
                setIntegral_le_integral hI2' (ae_of_all _ fun _ => Set.indicator_nonneg (fun _ _ => by positivity) _)
        rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
          Real.volume_real_Icc_of_le (by
            unfold cutPoint
            have hlog_nn : 0 ≤ Real.log Pt := Real.log_nonneg hPt_gt1.le
            have hdiff_nn : 0 ≤ (KH * Real.log Pt - innerC0) / Pt - (-KH * Real.log Pt - innerC0) / Pt := by
              rw [← sub_div]; apply div_nonneg _ hPt_pos.le; nlinarith only [hKH_pos, hlog_nn]
            linarith only [hdiff_nn])] at h1
        have hlen : cutPoint KH Pt - cutPoint (-KH) Pt = 2 * KH * Real.log Pt / Pt := by
          unfold cutPoint; ring
        rw [hlen] at h1
        have hlen_bd : 2 * KH * Real.log Pt / Pt ≤ 12 * KH * (1 + as) / Ps := by
          have hlog_le : Real.log Pt ≤ 3 * (1 + as) := by linarith only [hlogPt_le, hat_le_as1]
          have hnum : 2 * KH * Real.log Pt ≤ 6 * KH * (1 + as) := by nlinarith only [hlog_le, hKH_pos]
          calc 2 * KH * Real.log Pt / Pt
              ≤ 6 * KH * (1 + as) / Pt := div_le_div_of_nonneg_right hnum hPt_pos.le
            _ ≤ 6 * KH * (1 + as) / (Ps / 2) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hPst_near.1
            _ = 12 * KH * (1 + as) / Ps := by ring
        calc ∫ x in Ioi (0 : ℝ), (stripSet Pt KH).indicator (gw as) x
            ≤ (2 * KH * Real.log Pt / Pt) * (12 * (1 + as) / Ps) := h1
          _ ≤ (12 * KH * (1 + as) / Ps) * (12 * (1 + as) / Ps) :=
              mul_le_mul_of_nonneg_right hlen_bd (by positivity)
          _ = 144 * KH * (1 + as) ^ 2 / Ps ^ 2 := by ring
      have heq_st : stripDom = fun x => (B_strip * Ps * δ * Ssup) ^ 2 * (stripSet Pt KH).indicator (gw as) x := by
        funext x; dsimp only [stripDom]
        by_cases hx : x ∈ stripSet Pt KH
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
      rw [heq_st, integral_const_mul]
      calc (B_strip * Ps * δ * Ssup) ^ 2 * ∫ x in Ioi (0 : ℝ), (stripSet Pt KH).indicator (gw as) x
          ≤ (B_strip * Ps * δ * Ssup) ^ 2 * (144 * KH * (1 + as) ^ 2 / Ps ^ 2) :=
            mul_le_mul_of_nonneg_left hgw_int_st (sq_nonneg _)
        _ = (144 * KH) * (B_strip * (1 + as) * δ * Ssup) ^ 2 := by
            field_simp [hPs_pos.ne']
        _ ≤ (C_strip * (1 + as) ^ 3 * δ * Ssup) ^ 2 := by
            have hK2 : 144 * KH ≤ (20 * (1 + |innerC0| + KH)) ^ 2 := by
              nlinarith only [hKH_pos, abs_nonneg innerC0]
            have h1 : 144 * KH * (B_strip * (1 + as) * δ * Ssup) ^ 2 ≤
                (20 * (1 + |innerC0| + KH)) ^ 2 * (B_strip * (1 + as) * δ * Ssup) ^ 2 :=
              mul_le_mul_of_nonneg_right hK2 (sq_nonneg _)
            have h2 : 20 * (1 + |innerC0| + KH) * (B_strip * (1 + as) * δ * Ssup) =
                C_strip * (1 + as) ^ 3 * δ * Ssup := by
              dsimp only [B_strip, C_strip]; ring
            rw [← mul_pow, h2] at h1
            exact h1
    have htail_int_le : ∫ x in Ioi (0 : ℝ), tailDom x ≤
        (2 * δ * Pt ^ (-H) * xTildeNorm at' Wv) ^ 2 := by
      dsimp only [tailDom]
      rw [integral_add (hemb_v.1.const_mul _) (hIvT'.const_mul _),
        integral_const_mul, integral_const_mul]
      have hIv_le : ∫ x in Ioi (0 : ℝ), Wv x ^ 2 * gw as x ≤
          ∫ x in Ioi (0 : ℝ), Wv x ^ 2 * gw (at' / 2) x := by
        have h1 := hemb_v.2
        have hnn1 : 0 ≤ ∫ x in Ioi (0 : ℝ), Wv x ^ 2 * gw as x :=
          setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (gw_pos _ _).le
        have hnn2 : 0 ≤ ∫ x in Ioi (0 : ℝ), Wv x ^ 2 * gw (at' / 2) x :=
          setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (gw_pos _ _).le
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
        rwa [Real.sq_sqrt hnn1, Real.sq_sqrt hnn2] at hsq
      have hTilde_sq : ∫ x in Ioi (0 : ℝ), Wv x ^ 2 * gw (at' / 2) x = xTildeNorm at' Wv ^ 2 := by
        have hnn : 0 ≤ ∫ x in Ioi (0 : ℝ), Wv x ^ 2 * gwHalf at' x :=
          setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
        unfold xTildeNorm
        rw [Real.sq_sqrt hnn]
        exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by rw [gwHalf_eq_gw_half]
      rw [hTilde_sq] at hIv_le ⊢
      have hnn : 0 ≤ (Pt ^ (-H) * δ) ^ 2 * xTildeNorm at' Wv ^ 2 := by positivity
      have h1 : (Pt ^ (-H) * δ) ^ 2 * ∫ x in Ioi (0 : ℝ), Wv x ^ 2 * gw as x ≤
          (Pt ^ (-H) * δ) ^ 2 * xTildeNorm at' Wv ^ 2 :=
        mul_le_mul_of_nonneg_left hIv_le (sq_nonneg _)
      have hrew : (2 * δ * Pt ^ (-H) * xTildeNorm at' Wv) ^ 2 =
          4 * ((Pt ^ (-H) * δ) ^ 2 * xTildeNorm at' Wv ^ 2) := by ring
      linarith only [h1, hnn, hrew]
    have htot_int : ∫ x in Ioi (0 : ℝ), Fv x ^ 2 * gw as x ≤
        (C_strip * (1 + as) ^ 3 * δ * Ssup) ^ 2 + (2 * δ * Pt ^ (-H) * xTildeNorm at' Wv) ^ 2 := by
      have hadd : IntegrableOn (fun x => stripDom x + tailDom x) (Ioi 0) := hstrip_int.add htail_int
      have h1 := setIntegral_mono_on hFv_int hadd measurableSet_Ioi hFv_pt_sq
      rw [integral_add hstrip_int htail_int] at h1
      linarith only [h1, hstrip_int_le, htail_int_le]
    unfold xNorm
    calc √(∫ x in Ioi (0 : ℝ), Fv x ^ 2 * gw as x)
        ≤ √((C_strip * (1 + as) ^ 3 * δ * Ssup) ^ 2 + (2 * δ * Pt ^ (-H) * xTildeNorm at' Wv) ^ 2) :=
          Real.sqrt_le_sqrt htot_int
      _ ≤ √((C_strip * (1 + as) ^ 3 * δ * Ssup) ^ 2) + √((2 * δ * Pt ^ (-H) * xTildeNorm at' Wv) ^ 2) :=
          sqrt_add_le_sqrt_add (sq_nonneg _) (sq_nonneg _)
      _ = C_strip * (1 + as) ^ 3 * δ * Ssup + 2 * δ * Pt ^ (-H) * xTildeNorm at' Wv := by
          have htn_nn : 0 ≤ xTildeNorm at' Wv := Real.sqrt_nonneg _
          rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
  -- Step 4: Combine `Fu` and `Fv` into `Hts = Fu + Fv`
  have hHts_pt : ∀ x, (√(Es x))⁻¹ * ((Et x - Es x) * Wu x + (Et x * ft x - Es x * fs x) * Wv x) =
      Fu x + Fv x := fun x => by dsimp only [Fu, Fv]; ring
  simp_rw [hHts_pt]
  have hcomb := xNorm_add_le_two hFu_meas hFv_meas hFu_int_bd.1 hFv_int_bd.1
  refine ⟨hcomb.1, ?_⟩
  -- Compare `xTildeNorm at' Wu, xTildeNorm at' Wv ≤ √(xTildeNorm at' Wu ^ 2 + xTildeNorm at' Wv ^ 2)`
  have huT_le : xTildeNorm at' Wu ≤ √(xTildeNorm at' Wu ^ 2 + xTildeNorm at' Wv ^ 2) := by
    have hnn : 0 ≤ xTildeNorm at' Wu := Real.sqrt_nonneg _
    calc xTildeNorm at' Wu = √(xTildeNorm at' Wu ^ 2) := (Real.sqrt_sq hnn).symm
      _ ≤ √(xTildeNorm at' Wu ^ 2 + xTildeNorm at' Wv ^ 2) :=
          Real.sqrt_le_sqrt (by linarith only [sq_nonneg (xTildeNorm at' Wv)])
  have hvT_le : xTildeNorm at' Wv ≤ √(xTildeNorm at' Wu ^ 2 + xTildeNorm at' Wv ^ 2) := by
    have hnn : 0 ≤ xTildeNorm at' Wv := Real.sqrt_nonneg _
    calc xTildeNorm at' Wv = √(xTildeNorm at' Wv ^ 2) := (Real.sqrt_sq hnn).symm
      _ ≤ √(xTildeNorm at' Wu ^ 2 + xTildeNorm at' Wv ^ 2) :=
          Real.sqrt_le_sqrt (by linarith only [sq_nonneg (xTildeNorm at' Wu)])
  have hexp_ge1 : 1 ≤ Real.exp (1000 * Ps * δ) := Real.one_le_exp (by positivity)
  have hexp_mono : Real.exp (1000 * Ps * δ) ≤ Real.exp (NH.eval as * Ps * δ) := by
    apply Real.exp_le_exp.mpr
    have hNH_ge : 1000 ≤ NH.eval as := by
      rw [hNH_eval]
      have h1 : 0 ≤ 2 * (2 * C_fuel * (1 + as) ^ 2 + C_strip * (1 + as) ^ 3 + 12) := by positivity
      linarith only [h1]
    have hnn : 0 ≤ Ps * δ := by positivity
    nlinarith only [hNH_ge, hnn]
  have hZ_terms :
      Ssup ≤ reactBridgeZ ν βt H KH Wu Wv ∧
      xNorm at' (fun x => √(Et x) * Wu x) ≤ reactBridgeZ ν βt H KH Wu Wv ∧
      Pt ^ (-H) * xTildeNorm at' Wu ≤ reactBridgeZ ν βt H KH Wu Wv ∧
      Pt ^ (-H) * xTildeNorm at' Wv ≤ reactBridgeZ ν βt H KH Wu Wv := by
    unfold reactBridgeZ
    have h1 := xNorm_nonneg at' (fun x => √(Et x) * Wu x)
    have h2 : 0 ≤ Pt ^ (-H) * √(xTildeNorm at' Wu ^ 2 + xTildeNorm at' Wv ^ 2) :=
      mul_nonneg (Real.rpow_pos_of_pos hPt_pos _).le (Real.sqrt_nonneg _)
    have h3 : Pt ^ (-H) * xTildeNorm at' Wu ≤ Pt ^ (-H) * √(xTildeNorm at' Wu ^ 2 + xTildeNorm at' Wv ^ 2) :=
      mul_le_mul_of_nonneg_left huT_le (Real.rpow_pos_of_pos hPt_pos _).le
    have h4 : Pt ^ (-H) * xTildeNorm at' Wv ≤ Pt ^ (-H) * √(xTildeNorm at' Wu ^ 2 + xTildeNorm at' Wv ^ 2) :=
      mul_le_mul_of_nonneg_left hvT_le (Real.rpow_pos_of_pos hPt_pos _).le
    exact ⟨by linarith only [h1, h2], by linarith only [hSsup_nn, h2],
      by linarith only [hSsup_nn, h1, h3], by linarith only [hSsup_nn, h1, h4]⟩
  have hZ_nn : 0 ≤ reactBridgeZ ν βt H KH Wu Wv := hSsup_nn.trans hZ_terms.1
  have hFu_Z : xNorm as Fu ≤ 2 * C_fuel * (1 + as) ^ 2 * δ * Real.exp (1000 * Ps * δ) *
      reactBridgeZ ν βt H KH Wu Wv := by
    have hsumZ : xNorm at' (fun x => √(Et x) * Wu x) + Pt ^ (-H) * xTildeNorm at' Wu ≤
        2 * reactBridgeZ ν βt H KH Wu Wv := by linarith only [hZ_terms.2.1, hZ_terms.2.2.1]
    have hmul := mul_le_mul_of_nonneg_left hsumZ
      (show 0 ≤ C_fuel * (1 + as) ^ 2 * δ * Real.exp (1000 * Ps * δ) by positivity)
    linarith only [hFu_int_bd.2, hmul]
  have hFv_Z : xNorm as Fv ≤ (C_strip * (1 + as) ^ 3 + 2) * δ * Real.exp (1000 * Ps * δ) *
      reactBridgeZ ν βt H KH Wu Wv := by
    have h1 : C_strip * (1 + as) ^ 3 * δ * Ssup + 2 * δ * Pt ^ (-H) * xTildeNorm at' Wv ≤
        (C_strip * (1 + as) ^ 3 + 2) * δ * reactBridgeZ ν βt H KH Wu Wv := by
      have ha := mul_le_mul_of_nonneg_left hZ_terms.1 (show 0 ≤ C_strip * (1 + as) ^ 3 * δ by positivity)
      have hb := mul_le_mul_of_nonneg_left hZ_terms.2.2.2 (show 0 ≤ 2 * δ by positivity)
      linarith only [ha, hb]
    have h2 : (C_strip * (1 + as) ^ 3 + 2) * δ * reactBridgeZ ν βt H KH Wu Wv ≤
        (C_strip * (1 + as) ^ 3 + 2) * δ * Real.exp (1000 * Ps * δ) * reactBridgeZ ν βt H KH Wu Wv := by
      have hnn : 0 ≤ (C_strip * (1 + as) ^ 3 + 2) * δ * reactBridgeZ ν βt H KH Wu Wv := by positivity
      have := mul_le_mul_of_nonneg_left hexp_ge1 hnn
      linarith only [this]
    exact hFv_int_bd.2.trans (h1.trans h2)
  have hcoef_tot : 2 * (2 * C_fuel * (1 + as) ^ 2 + (C_strip * (1 + as) ^ 3 + 2)) ≤ NH.eval as := by
    rw [hNH_eval]; linarith only []
  calc xNorm as (fun x => Fu x + Fv x)
      ≤ 2 * (xNorm as Fu + xNorm as Fv) := hcomb.2
    _ ≤ 2 * (2 * C_fuel * (1 + as) ^ 2 + (C_strip * (1 + as) ^ 3 + 2)) * δ * Real.exp (1000 * Ps * δ) *
          reactBridgeZ ν βt H KH Wu Wv := by linarith only [hFu_Z, hFv_Z]
    _ ≤ NH.eval as * δ * Real.exp (NH.eval as * Ps * δ) * reactBridgeZ ν βt H KH Wu Wv := by
        have h1 : 2 * (2 * C_fuel * (1 + as) ^ 2 + (C_strip * (1 + as) ^ 3 + 2)) *
            (δ * Real.exp (1000 * Ps * δ) * reactBridgeZ ν βt H KH Wu Wv) ≤
            NH.eval as * (δ * Real.exp (1000 * Ps * δ) * reactBridgeZ ν βt H KH Wu Wv) :=
          mul_le_mul_of_nonneg_right hcoef_tot (by positivity)
        have h2 : NH.eval as * δ * Real.exp (1000 * Ps * δ) * reactBridgeZ ν βt H KH Wu Wv ≤
            NH.eval as * δ * Real.exp (NH.eval as * Ps * δ) * reactBridgeZ ν βt H KH Wu Wv := by
          have hNH_nn : 0 ≤ NH.eval as := NH.eval_nonneg has_pos.le
          have h3 := mul_le_mul_of_nonneg_left hexp_mono (show 0 ≤ NH.eval as * δ by positivity)
          exact mul_le_mul_of_nonneg_right h3 hZ_nn
        linarith only [h1, h2]

/-! ### 3. General `k ≥ 0` slow time-path predicate & self-contained time separation -/

/-- General `k ≥ 0` interval-aware slow time-path hypothesis (`allpairv4:speed`, paper line 20567)
on `[s₀, s₁]` (`s₀ < s₁`). Specializes to `DynStmtR2.IsSlowPathOn` at `k = 2`, while allowing
`k = 1 + pExp ρ` on actual chart trajectories (per Track EVIIA coordination note). -/
def IsSlowPathOnPow (ν : ℝ) (ρ : ℕ) (k Cv CA : ℝ) (β : ℝ → ℝ) (Afn : ℝ → ℝ) (s₀ s₁ : ℝ) : Prop :=
  s₀ < s₁ ∧
  ContinuousOn β (Icc s₀ s₁) ∧
  (∀ t ∈ Icc s₀ s₁, 1 < β t ∧ 0 < refA ν (β t) ∧ 0 < Afn (refA ν (β t))) ∧
  (∀ t ∈ Icc s₀ s₁, DifferentiableWithinAt ℝ (fun r => refA ν (β r)) (Icc s₀ s₁) t ∧
    |derivWithin (fun r => refA ν (β r)) (Icc s₀ s₁) t| ≤
      Cv * (refA ν (β t)) ^ k * (refP ν (β t)) ^ (-pExp ρ)) ∧
  ContDiffOn ℝ 1 Afn (Ici 1) ∧
  (∀ a ≥ 1, 0 < Afn a ∧ |derivWithin Afn (Ici 1) a / Afn a| ≤ CA)

/-- `IsSlowPathOn` is the `k = 2` special case of `IsSlowPathOnPow`. -/
lemma IsSlowPathOn.toPow2 {ν : ℝ} {ρ : ℕ} {Cv CA : ℝ} {β Afn : ℝ → ℝ} {s₀ s₁ : ℝ}
    (h : IsSlowPathOn ν ρ Cv CA β Afn s₀ s₁) :
    IsSlowPathOnPow ν ρ 2 Cv CA β Afn s₀ s₁ := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun t ht => ?_, h.2.2.2.2.1, h.2.2.2.2.2⟩
  refine ⟨(h.2.2.2.1 t ht).1, ?_⟩
  simpa only [Real.rpow_two] using (h.2.2.2.1 t ht).2

/-- Primitive density `φ(v) = P_*(v)^p * v^{-k}` for time separation. -/
private noncomputable def sepDens (p k v : ℝ) : ℝ := Pstar v ^ p * v ^ (-k)

/-- Increasing primitive `H(x) = ∫_{a₀}^x P_*(v)^p * v^{-k} dv`. -/
private noncomputable def sepPrim (p k a₀ x : ℝ) : ℝ := ∫ v in a₀..x, sepDens p k v

private lemma continuousOn_Pstar_Ioi : ContinuousOn Pstar (Ioi 0) := by
  intro a ha
  have hgF : Continuous gaussF :=
    continuous_iff_continuousAt.mpr fun y => (hasDerivAt_gaussF y).continuousAt
  have h1 : ContinuousAt (fun x : ℝ => 2 * √x * Real.exp (x / 2) * gaussF √x) a :=
    (((continuousAt_const.mul (Real.continuous_sqrt.continuousAt)).mul
      (Real.continuous_exp.comp (continuous_id.div_const 2)).continuousAt).mul
      (hgF.comp Real.continuous_sqrt).continuousAt)
  refine h1.continuousWithinAt.congr_of_eventuallyEq ?_ (Pstar_eq ha)
  filter_upwards [eventually_nhdsWithin_of_forall fun x (hx : 0 < x) => Pstar_eq hx] with x hx
  exact hx

private lemma continuousAt_sepDens {p k v : ℝ} (hv : 0 < v) : ContinuousAt (sepDens p k) v := by
  unfold sepDens
  have hP : ContinuousAt Pstar v := continuousOn_Pstar_Ioi.continuousAt (Ioi_mem_nhds hv)
  exact (hP.rpow_const (Or.inl (Pstar_pos hv).ne')).mul
    (Real.continuousAt_rpow_const v (-k) (Or.inl hv.ne'))

private lemma intervalIntegrable_sepDens {p k c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    IntervalIntegrable (sepDens p k) volume c d := by
  apply ContinuousOn.intervalIntegrable
  intro v hv
  have hv0 : 0 < v := by
    rcases le_total c d with h | h
    · rw [uIcc_of_le h] at hv; linarith only [hc, hv.1]
    · rw [uIcc_of_ge h] at hv; linarith only [hd, hv.1]
  exact (continuousAt_sepDens hv0).continuousWithinAt

private lemma hasDerivAt_sepPrim {p k a₀ x : ℝ} (ha₀ : 0 < a₀) (hx : 0 < x) :
    HasDerivAt (sepPrim p k a₀) (sepDens p k x) x := by
  have hc : ContinuousOn (sepDens p k) (Ioi 0) := fun _ hv => (continuousAt_sepDens hv).continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_sepDens ha₀ hx)
    (hc.stronglyMeasurableAtFilter isOpen_Ioi x hx)
    (continuousAt_sepDens hx)

/-- Exact primitive Lipschitz bound along any `IsSlowPathOnPow` path:
`|H(a(t)) - H(a(s))| ≤ Cv * |t - s|` (valid without assuming monotonicity!). -/
lemma sepPrim_lip_along_path {ν : ℝ} {ρ : ℕ} {k Cv CA : ℝ} {β Afn : ℝ → ℝ} {s₀ s₁ : ℝ}
    (hpath : IsSlowPathOnPow ν ρ k Cv CA β Afn s₀ s₁)
    {s t : ℝ} (hs : s ∈ Icc s₀ s₁) (ht : t ∈ Icc s₀ s₁) :
    |sepPrim (pExp ρ) k 1 (refA ν (β t)) - sepPrim (pExp ρ) k 1 (refA ν (β s))| ≤
      Cv * |t - s| := by
  set p := pExp ρ
  have hmv := (convex_Icc s₀ s₁).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r => sepPrim p k 1 (refA ν (β r)))
    (f' := fun r => sepDens p k (refA ν (β r)) * derivWithin (fun u => refA ν (β u)) (Icc s₀ s₁) r)
    (C := Cv)
    (fun r hr => by
      have ha_pos : 0 < refA ν (β r) := (hpath.2.2.1 r hr).2.1
      have hH := hasDerivAt_sepPrim (p := p) (k := k) one_pos ha_pos
      exact hH.comp_hasDerivWithinAt r (hpath.2.2.2.1 r hr).1.hasDerivWithinAt)
    (fun r hr => by
      have ha_pos : 0 < refA ν (β r) := (hpath.2.2.1 r hr).2.1
      have hP_pos : 0 < Pstar (refA ν (β r)) := Pstar_pos ha_pos
      have hd_nn : 0 ≤ sepDens p k (refA ν (β r)) :=
        mul_nonneg (Real.rpow_nonneg hP_pos.le _) (Real.rpow_nonneg ha_pos.le _)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hd_nn]
      have hsp := (hpath.2.2.2.1 r hr).2
      have hcancel : sepDens p k (refA ν (β r)) * ((refA ν (β r)) ^ k * (refP ν (β r)) ^ (-p)) = 1 := by
        unfold sepDens refP
        have h1 : 0 < Pstar (refA ν (β r)) ^ p := Real.rpow_pos_of_pos hP_pos _
        have h2 : 0 < (refA ν (β r)) ^ k := Real.rpow_pos_of_pos ha_pos _
        rw [Real.rpow_neg ha_pos.le, Real.rpow_neg hP_pos.le]
        field_simp [h1.ne', h2.ne']
      calc sepDens p k (refA ν (β r)) * |derivWithin (fun u => refA ν (β u)) (Icc s₀ s₁) r|
          ≤ sepDens p k (refA ν (β r)) * (Cv * (refA ν (β r)) ^ k * (refP ν (β r)) ^ (-p)) :=
            mul_le_mul_of_nonneg_left hsp hd_nn
        _ = Cv * (sepDens p k (refA ν (β r)) * ((refA ν (β r)) ^ k * (refP ν (β r)) ^ (-p))) := by ring
        _ = Cv := by rw [hcancel, mul_one])
    hs ht
  simpa [Real.norm_eq_abs] using hmv

/-- Nearby velocity bound from the exact primitive (`paper.txt` L21950): for `|a(t) - a(s)| ≤ 1`
and `a(s), a(t) ≥ 20`, `|a(t) - a(s)| ≤ Cv * 2^{p + k} * a(s)^k * P_s^{-p} * |s - t|`
(no monotonicity of `a` required!). -/
lemma slowPath_near_a_diff {ν : ℝ} {ρ : ℕ} {k Cv CA : ℝ} {β Afn : ℝ → ℝ} {s₀ s₁ : ℝ}
    (hρ : 2 ≤ ρ) (hk : 0 ≤ k) (hpath : IsSlowPathOnPow ν ρ k Cv CA β Afn s₀ s₁)
    {s t : ℝ} (hs : s ∈ Icc s₀ s₁) (ht : t ∈ Icc s₀ s₁)
    (has : 20 ≤ refA ν (β s)) (hat : 20 ≤ refA ν (β t)) (hnear : |refA ν (β t) - refA ν (β s)| ≤ 1) :
    |refA ν (β t) - refA ν (β s)| ≤
      Cv * (2 : ℝ) ^ (pExp ρ + k) * (refA ν (β s)) ^ k * (refP ν (β s)) ^ (-pExp ρ) * |s - t| := by
  set p := pExp ρ
  have hp_nn : 0 ≤ p := by have := one_lt_pExp_of_ge_two hρ; linarith only [this]
  set as := refA ν (β s)
  set at' := refA ν (β t)
  have has0 : 0 < as := by linarith only [has]
  have hat0 : 0 < at' := by linarith only [hat]
  have hPs0 : 0 < Pstar as := Pstar_pos has0
  have hlip := sepPrim_lip_along_path hpath hs ht
  -- Lower bound `|sepPrim p k 1 at' - sepPrim p k 1 as| ≥ (Pstar as / 2)^p * (2 * as)^(-k) * |at' - as|`
  have hdens_lo : ∀ v ∈ uIcc as at', (Pstar as / 2) ^ p * (2 * as) ^ (-k) ≤ sepDens p k v := by
    intro v hv
    have hv_diff : |v - as| ≤ 1 := by
      rw [mem_uIcc] at hv
      have hd := abs_le.mp hnear
      rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact abs_le.mpr ⟨by linarith only [h1, h2, hd.1, hd.2], by linarith only [h1, h2, hd.1, hd.2]⟩
    have hv20 : 20 ≤ v := by
      rw [mem_uIcc] at hv
      rcases hv with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith only [h1, has, hat]
    have hv_le : v ≤ 2 * as := by linarith only [(abs_le.mp hv_diff).2, has]
    have hPv_lo : Pstar as / 2 ≤ Pstar v := (Pstar_near_bounds has hv20 hv_diff).1
    unfold sepDens
    exact mul_le_mul (Real.rpow_le_rpow (by positivity) hPv_lo hp_nn)
      (Real.rpow_le_rpow_of_nonpos (by linarith only [hv20]) hv_le (by linarith only [hk]))
      (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (Pstar_pos (by linarith only [hv20])).le _)
  have hprim_lo : (Pstar as / 2) ^ p * (2 * as) ^ (-k) * |at' - as| ≤
      |sepPrim p k 1 at' - sepPrim p k 1 as| := by
    have hord : ∀ x y : ℝ, 0 < x → x ≤ y → (∀ v ∈ Icc x y, (Pstar as / 2) ^ p * (2 * as) ^ (-k) ≤ sepDens p k v) →
        (Pstar as / 2) ^ p * (2 * as) ^ (-k) * (y - x) ≤ sepPrim p k 1 y - sepPrim p k 1 x := by
      intro x y hx hxy hbd
      unfold sepPrim
      rw [intervalIntegral.integral_interval_sub_left (intervalIntegrable_sepDens one_pos (lt_of_lt_of_le hx hxy))
        (intervalIntegrable_sepDens one_pos hx)]
      have h1 := intervalIntegral.integral_mono_on hxy (intervalIntegrable_const (μ := volume))
        (intervalIntegrable_sepDens hx (lt_of_lt_of_le hx hxy)) hbd
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      linarith only [h1]
    rcases le_total as at' with hle | hle
    · have h := hord as at' has0 hle fun v hv => hdens_lo v (by rw [uIcc_of_le hle]; exact hv)
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact h.trans (le_abs_self _)
    · have h := hord at' as hat0 hle fun v hv => hdens_lo v (by rw [uIcc_of_ge hle]; exact hv)
      rw [abs_sub_comm at' as, abs_of_nonneg (sub_nonneg.mpr hle), abs_sub_comm]
      exact h.trans (le_abs_self _)
  have hcomb : (Pstar as / 2) ^ p * (2 * as) ^ (-k) * |at' - as| ≤ Cv * |s - t| := by
    rw [abs_sub_comm t s] at hlip
    exact hprim_lo.trans hlip
  have hinv_pos : 0 < (Pstar as / 2) ^ p * (2 * as) ^ (-k) := by positivity
  have hrew : ((Pstar as / 2) ^ p * (2 * as) ^ (-k))⁻¹ =
      (2 : ℝ) ^ (p + k) * as ^ k * Pstar as ^ (-p) := by
    rw [Real.div_rpow hPs0.le (by norm_num), Real.mul_rpow (by norm_num) has0.le,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg has0.le, Real.rpow_neg hPs0.le,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    have h2p : (2 : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have h2k : (2 : ℝ) ^ k ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have hPp : Pstar as ^ p ≠ 0 := (Real.rpow_pos_of_pos hPs0 _).ne'
    have hak : as ^ k ≠ 0 := (Real.rpow_pos_of_pos has0 _).ne'
    field_simp [h2p, h2k, hPp, hak]
  have hmul := mul_le_mul_of_nonneg_left hcomb (inv_pos.mpr hinv_pos).le
  rw [← mul_assoc, inv_mul_cancel₀ hinv_pos.ne', one_mul, hrew] at hmul
  calc |at' - as| ≤ (2 : ℝ) ^ (p + k) * as ^ k * Pstar as ^ (-p) * (Cv * |s - t|) := hmul
    _ = Cv * (2 : ℝ) ^ (p + k) * as ^ k * (refP ν (β s)) ^ (-p) * |s - t| := by
        unfold refP; ring

/-- Separated-pair time gap (`allpairv4:timegap`, general `k ≥ 0`):
for `1 < |a(t) - a(s)|` and `a(s), a(t) ≥ 20`,
`|s - t| ≥ (2^{-p} / Cv) * P_*(A)^p * A^{-k}` where `A = max(a(s), a(t))`. -/
lemma slowPath_far_time_gap {ν : ℝ} {ρ : ℕ} {k Cv CA : ℝ} {β Afn : ℝ → ℝ} {s₀ s₁ : ℝ}
    (hρ : 2 ≤ ρ) (hk : 0 ≤ k) (hCv : 0 < Cv) (hpath : IsSlowPathOnPow ν ρ k Cv CA β Afn s₀ s₁)
    {s t : ℝ} (hs : s ∈ Icc s₀ s₁) (ht : t ∈ Icc s₀ s₁)
    (has : 20 ≤ refA ν (β s)) (hat : 20 ≤ refA ν (β t)) (hsep : 1 < |refA ν (β t) - refA ν (β s)|) :
    (2 : ℝ) ^ (-pExp ρ) / Cv * (Pstar (max (refA ν (β s)) (refA ν (β t))) ^ pExp ρ *
      max (refA ν (β s)) (refA ν (β t)) ^ (-k)) ≤ |s - t| := by
  set p := pExp ρ
  have hp_nn : 0 ≤ p := by have := one_lt_pExp_of_ge_two hρ; linarith only [this]
  set as := refA ν (β s)
  set at' := refA ν (β t)
  set A := max as at'
  set m := min as at'
  have hm20 : 20 ≤ m := le_min has hat
  have hmA : m + 1 ≤ A := by
    rcases le_total as at' with h | h
    · rw [show A = at' from max_eq_right h, show m = as from min_eq_left h]
      rw [abs_of_nonneg (sub_nonneg.mpr h)] at hsep; linarith only [hsep]
    · rw [show A = as from max_eq_left h, show m = at' from min_eq_right h]
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)] at hsep; linarith only [hsep]
  have hA21 : 21 ≤ A := by linarith only [hm20, hmA]
  have hA0 : 0 < A := by linarith only [hA21]
  have hm0 : 0 < m := by linarith only [hm20]
  have hAm1_20 : 20 ≤ A - 1 := by linarith only [hm20, hmA]
  have hAm1_0 : 0 < A - 1 := by linarith only [hAm1_20]
  have hlip := sepPrim_lip_along_path hpath hs ht
  rw [abs_sub_comm t s] at hlip
  have hprim_eq : |sepPrim p k 1 at' - sepPrim p k 1 as| = |sepPrim p k 1 A - sepPrim p k 1 m| := by
    rcases le_total as at' with h | h
    · rw [show A = at' from max_eq_right h, show m = as from min_eq_left h]
    · rw [show A = as from max_eq_left h, show m = at' from min_eq_right h, abs_sub_comm]
  have hprim_lo : (2 : ℝ) ^ (-p) * (Pstar A ^ p * A ^ (-k)) ≤ sepPrim p k 1 A - sepPrim p k 1 m := by
    unfold sepPrim
    rw [intervalIntegral.integral_interval_sub_left (intervalIntegrable_sepDens one_pos hA0)
      (intervalIntegrable_sepDens one_pos hm0)]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_sepDens hm0 hAm1_0) (intervalIntegrable_sepDens hAm1_0 hA0)]
    have hnn1 : 0 ≤ ∫ v in m..(A - 1), sepDens p k v :=
      intervalIntegral.integral_nonneg (by linarith only [hmA]) fun v hv => by
        have hv0 : 0 < v := by linarith only [hm0, hv.1]
        unfold sepDens; exact mul_nonneg (Real.rpow_nonneg (Pstar_pos hv0).le _) (Real.rpow_nonneg hv0.le _)
    have h2 : ∫ v in (A - 1)..A, (2 : ℝ) ^ (-p) * (Pstar A ^ p * A ^ (-k)) ≤
        ∫ v in (A - 1)..A, sepDens p k v := by
      apply intervalIntegral.integral_mono_on (by linarith only []) (intervalIntegrable_const (μ := volume))
        (intervalIntegrable_sepDens hAm1_0 hA0)
      intro v hv
      have hv20 : 20 ≤ v := by linarith only [hAm1_20, hv.1]
      have hvA_diff : |v - A| ≤ 1 := abs_le.mpr ⟨by linarith only [hv.1], by linarith only [hv.2]⟩
      have hPv : Pstar A / 2 ≤ Pstar v := (Pstar_near_bounds (by linarith only [hA21]) hv20 hvA_diff).1
      have hPpow : (2 : ℝ) ^ (-p) * Pstar A ^ p ≤ Pstar v ^ p := by
        have h1 : (Pstar A / 2) ^ p ≤ Pstar v ^ p :=
          Real.rpow_le_rpow (div_nonneg (Pstar_pos hA0).le (by norm_num)) hPv hp_nn
        have hPA0 : 0 ≤ Pstar A := (Pstar_pos hA0).le
        rw [Real.div_rpow hPA0 (by norm_num), div_eq_inv_mul, ← Real.rpow_neg (by norm_num)] at h1
        exact h1
      have hApow : A ^ (-k) ≤ v ^ (-k) :=
        Real.rpow_le_rpow_of_nonpos (by linarith only [hv20]) hv.2 (by linarith only [hk])
      unfold sepDens
      calc (2 : ℝ) ^ (-p) * (Pstar A ^ p * A ^ (-k))
          = ((2 : ℝ) ^ (-p) * Pstar A ^ p) * A ^ (-k) := by ring
        _ ≤ Pstar v ^ p * v ^ (-k) :=
            mul_le_mul hPpow hApow (Real.rpow_nonneg hA0.le _) (Real.rpow_nonneg (Pstar_pos (by linarith only [hv20])).le _)
    rw [intervalIntegral.integral_const, smul_eq_mul, show A - (A - 1) = 1 by ring, one_mul] at h2
    linarith only [hnn1, h2]
  have htot : (2 : ℝ) ^ (-p) * (Pstar A ^ p * A ^ (-k)) ≤ Cv * |s - t| := by
    rw [hprim_eq] at hlip
    exact hprim_lo.trans ((le_abs_self _).trans hlip)
  rw [div_mul_eq_mul_div, div_le_iff₀ hCv]
  linarith only [htot]

/-- Absorption with a `J'`-dependent multiplicative constant `C_J` and NO `J'`-dependent threshold
on `a` (only `a(s), a(t) ≥ 20`)! This is the exact tool needed when `βstar` is quantified BEFORE `J`. -/
lemma slowPath_far_absorption_const {p k Cv η D d J' : ℝ}
    (hp : 0 < p) (hk : 0 ≤ k) (hCv : 0 < Cv) (hη : 0 < η) (hD : 0 ≤ D) (hd : 0 ≤ d) (hJ' : 0 ≤ J') :
    ∃ C_J : ℝ, 0 < C_J ∧
      ∀ {ν : ℝ} {ρ : ℕ} {CA : ℝ} {β Afn : ℝ → ℝ} {s₀ s₁ s t : ℝ},
        2 ≤ ρ → pExp ρ = p →
        IsSlowPathOnPow ν ρ k Cv CA β Afn s₀ s₁ →
        s ∈ Icc s₀ s₁ → t ∈ Icc s₀ s₁ →
        20 ≤ refA ν (β s) → 20 ≤ refA ν (β t) → 1 < |refA ν (β t) - refA ν (β s)| →
        Real.exp (-(η * refA ν (β s) * |s - t|)) * (1 + max (refA ν (β s)) (refA ν (β t))) ^ d *
          Real.exp (D * max (refA ν (β s)) (refA ν (β t))) ≤
          C_J * (refP ν (β s)) ^ (-J') := by
  set c : ℝ := (2 : ℝ) ^ (-p) / Cv
  have hc0 : 0 < c := div_pos (Real.rpow_pos_of_pos (by norm_num) _) hCv
  set K₁ : ℝ := d + D + 2 * J' + 1
  have hK₁0 : 0 < K₁ := by positivity
  -- `exp (p / 2 * A) / A ^ (k + 1) → ∞` as `A → ∞`
  have htend := tendsto_exp_mul_div_rpow_atTop (k + 1) (p / 2) (by positivity)
  obtain ⟨A₁, hA₁⟩ := (htend.eventually_ge_atTop (K₁ / (η * c))).exists_forall_of_atTop
  set A_cap : ℝ := max A₁ 20
  have hA_cap20 : 20 ≤ A_cap := le_max_right _ _
  -- Constant `C_J` absorbing `A ≤ A_cap` (where `Pstar as ≤ Pstar A ≤ 4 * A_cap * exp (A_cap / 2)`)
  set C_J : ℝ := max 1 ((1 + A_cap) ^ d * Real.exp (D * A_cap) *
      (4 * A_cap * Real.exp (A_cap / 2)) ^ J')
  have hCJ_pos : 0 < C_J := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨C_J, hCJ_pos, ?_⟩
  intro ν ρ CA β Afn s₀ s₁ s t hρ hp_eq hpath hs ht has hat hsep
  set as := refA ν (β s)
  set at' := refA ν (β t)
  set A := max as at'
  have has0 : 0 < as := by linarith only [has]
  have hA20 : 20 ≤ A := le_trans has (le_max_left _ _)
  have hA0 : 0 < A := by linarith only [hA20]
  have hPs_pos : 0 < Pstar as := Pstar_pos has0
  have hPs_le : Pstar as ≤ 4 * A * Real.exp (A / 2) := by
    have hpb := (Pstar_bounds (by linarith only [has] : 1 ≤ as)).2
    have hsq : √as ≤ as := by rw [Real.sqrt_le_left has0.le]; nlinarith only [has]
    have hasA : as ≤ A := le_max_left _ _
    have hexp : Real.exp (as / 2) ≤ Real.exp (A / 2) := Real.exp_le_exp.mpr (by linarith only [hasA])
    calc Pstar as ≤ 4 * √as * Real.exp (as / 2) := hpb
      _ ≤ 4 * A * Real.exp (A / 2) :=
          mul_le_mul (by linarith only [hsq, hasA]) hexp (Real.exp_pos _).le (by positivity)
  rcases le_or_gt A A_cap with hAle | hAgt
  · -- Compact range `20 ≤ A ≤ A_cap`: bound trivially using `exp (-(η as |s-t|)) ≤ 1`
    have hexp_le1 : Real.exp (-(η * as * |s - t|)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (mul_nonneg hη.le has0.le) (abs_nonneg (s - t))))
    have hP_cap : Pstar as ≤ 4 * A_cap * Real.exp (A_cap / 2) :=
      hPs_le.trans (mul_le_mul (by linarith only [hAle]) (Real.exp_le_exp.mpr (by linarith only [hAle]))
        (Real.exp_pos _).le (by positivity))
    have h1 : (1 + A) ^ d * Real.exp (D * A) * Pstar as ^ J' ≤ C_J := by
      have ha : (1 + A) ^ d ≤ (1 + A_cap) ^ d := Real.rpow_le_rpow (by positivity) (by linarith only [hAle]) hd
      have hb : Real.exp (D * A) ≤ Real.exp (D * A_cap) := Real.exp_le_exp.mpr (by nlinarith only [hD, hAle])
      have hc : Pstar as ^ J' ≤ (4 * A_cap * Real.exp (A_cap / 2)) ^ J' :=
        Real.rpow_le_rpow hPs_pos.le hP_cap hJ'
      have hmul := mul_le_mul (mul_le_mul ha hb (Real.exp_pos _).le (by positivity)) hc
        (Real.rpow_nonneg hPs_pos.le _) (by positivity)
      exact hmul.trans (le_max_right _ _)
    have h2 : (1 + A) ^ d * Real.exp (D * A) ≤ C_J * Pstar as ^ (-J') := by
      rw [Real.rpow_neg hPs_pos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hPs_pos _)]
      exact h1
    calc Real.exp (-(η * as * |s - t|)) * (1 + A) ^ d * Real.exp (D * A)
        ≤ 1 * ((1 + A) ^ d * Real.exp (D * A)) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hexp_le1 (by positivity)
      _ = (1 + A) ^ d * Real.exp (D * A) := one_mul _
      _ ≤ C_J * (refP ν (β s)) ^ (-J') := h2
  · -- Large range `A > A_cap ≥ A₁`: full exponential absorption with constant `1 ≤ C_J`
    have hgap := slowPath_far_time_gap hρ hk hCv hpath hs ht has hat hsep
    rw [hp_eq] at hgap
    have hPA : Real.exp (A / 2) ≤ Pstar A := by
      have hpb := (Pstar_bounds (by linarith only [hA20] : 1 ≤ A)).1
      have hsq1 : 1 ≤ √A := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith only [hA20])
      nlinarith only [hpb, hsq1, Real.exp_pos (A / 2)]
    have hpst : Real.exp (p / 2 * A) ≤ Pstar A ^ p := by
      calc Real.exp (p / 2 * A) = Real.exp (A / 2) ^ p := by rw [← Real.exp_mul]; congr 1; ring
        _ ≤ Pstar A ^ p := Real.rpow_le_rpow (Real.exp_pos _).le hPA hp.le
    have hgap2 : c * (Real.exp (p / 2 * A) * A ^ (-k)) ≤ |s - t| :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpst (Real.rpow_pos_of_pos hA0 _).le) hc0.le).trans hgap
    have hbig : K₁ / (η * c) ≤ Real.exp (p / 2 * A) / A ^ (k + 1) :=
      hA₁ A (le_trans (le_max_left _ _) hAgt.le)
    have hsplit : Real.exp (p / 2 * A) * A ^ (-k) = A * (Real.exp (p / 2 * A) / A ^ (k + 1)) := by
      rw [Real.rpow_add hA0, Real.rpow_one, Real.rpow_neg hA0.le]
      field_simp [(Real.rpow_pos_of_pos hA0 k).ne', hA0.ne']
    have hη_lo : K₁ * A ≤ η * as * |s - t| := by
      have h1 : K₁ * A ≤ η * c * (Real.exp (p / 2 * A) * A ^ (-k)) := by
        rw [hsplit]
        have := (div_le_iff₀ (mul_pos hη hc0)).mp hbig
        nlinarith only [this, hA0]
      have h2 : η * c * (Real.exp (p / 2 * A) * A ^ (-k)) ≤ η * |s - t| := by
        have := mul_le_mul_of_nonneg_left hgap2 hη.le; linarith only [this]
      have h3 : η * |s - t| ≤ η * as * |s - t| := by
        have := mul_le_mul_of_nonneg_left (by linarith only [has] : (1 : ℝ) ≤ as) (mul_nonneg hη.le (abs_nonneg (s - t)))
        linarith only [this]
      linarith only [h1, h2, h3]
    have hlogP : Real.log (Pstar as) ≤ 2 * A := by
      have h1 := Real.log_le_log hPs_pos hPs_le
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by norm_num) hA0.ne',
        Real.log_exp] at h1
      have hlog4 : Real.log 4 ≤ 4 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
      have hlogA : Real.log A ≤ A := (Real.log_le_sub_one_of_pos hA0).trans (by linarith only [])
      linarith only [h1, hlog4, hlogA, hA20]
    have hlog1A : Real.log (1 + A) ≤ A := (Real.log_le_sub_one_of_pos (by linarith only [hA0])).trans (by linarith only [])
    have hexp_main : Real.exp (-(η * as * |s - t|)) * (1 + A) ^ d * Real.exp (D * A) ≤ Pstar as ^ (-J') := by
      rw [Real.rpow_def_of_pos (by linarith only [hA0] : 0 < 1 + A), Real.rpow_def_of_pos hPs_pos,
        ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 : d * Real.log (1 + A) ≤ d * A := mul_le_mul_of_nonneg_left hlog1A hd
      have h2 : J' * Real.log (Pstar as) ≤ 2 * J' * A := by nlinarith only [hlogP, hJ']
      dsimp only [K₁] at hη_lo
      nlinarith only [hη_lo, h1, h2, hA0]
    calc Real.exp (-(η * as * |s - t|)) * (1 + A) ^ d * Real.exp (D * A)
        ≤ 1 * Pstar as ^ (-J') := by rw [one_mul]; exact hexp_main
      _ ≤ C_J * (refP ν (β s)) ^ (-J') :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_pos_of_pos hPs_pos _).le

/-- Amplitude ratio bound from `|Afn'(a) / Afn(a)| ≤ CA` on `[1, ∞)`:
`Afn a₂ ≤ Afn a₁ * exp (CA * |a₂ - a₁|)`. -/
lemma slowPath_Afn_ratio {CA : ℝ} {Afn : ℝ → ℝ}
    (hC1 : ContDiffOn ℝ 1 Afn (Ici 1))
    (hbd : ∀ a ≥ 1, 0 < Afn a ∧ |derivWithin Afn (Ici 1) a / Afn a| ≤ CA)
    {a₁ a₂ : ℝ} (h1 : 1 ≤ a₁) (h2 : 1 ≤ a₂) :
    Afn a₂ ≤ Afn a₁ * Real.exp (CA * |a₂ - a₁|) := by
  have hmv := (convex_Ici (1 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun a => Real.log (Afn a))
    (f' := fun a => derivWithin Afn (Ici 1) a / Afn a)
    (C := CA)
    (fun a ha => by
      have hd : HasDerivWithinAt Afn (derivWithin Afn (Ici 1) a) (Ici 1) a :=
        (hC1.differentiableOn one_ne_zero a ha).hasDerivWithinAt
      exact hd.log (hbd a ha).1.ne')
    (fun a ha => by rw [Real.norm_eq_abs]; exact (hbd a ha).2)
    h1 h2
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
  have hlog : Real.log (Afn a₂) ≤ Real.log (Afn a₁) + CA * |a₂ - a₁| := by
    linarith only [(abs_le.mp hmv).2]
  have hexp := Real.exp_le_exp.mpr hlog
  rwa [Real.exp_log (hbd a₂ h2).1, Real.exp_add, Real.exp_log (hbd a₁ h1).1] at hexp

/-! ### 4. Track A frozen-kernel interface (`Need.allpairv4_burning_kernel`) and `#7 reactbridgev5:convolution` -/

namespace Need

/-- Literal Part IV frozen-kernel moment and integrand-measurability interface (Track A:
`filteredkernelv4` burning moments + `ordinarykernelv4:theorem` ordinary `X²` moments +
Bochner measurability of `t ↦ augYNorm (splitKernel (s - t) (src t, 0))`).
Zero dynamic conclusions are assumed; all kernel properties are for the frozen profile `PF.five βs`. -/
def allpairv4_burning_kernel {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData) : Prop :=
  ∃ (cKer : ℝ) (βKer : ℝ) (Nburn Nord : ℕ → PosPoly),
    0 < cKer ∧ βmin ≤ βKer ∧
    ∀ (βs : ℝ) (hβKer : βKer ≤ βs) (hβs : βmin ≤ βs),
      let as := refA ν βs
      let Ps := refP ν βs
      let Es := profEvalE ν βs
      let Ss := PF.five βs hβs
      ∃ (Kburn Kord : ℝ → ℝ),
        (∀ T, 0 ≤ Kburn T ∧ 0 ≤ Kord T) ∧
        -- Burning operator bound (`C_{r,s} = (-1, L) √E_s`)
        (∀ (T : ℝ) (r : ℝ → ℝ),
          AEStronglyMeasurable r (volume.restrict (Ioi 0)) →
          IntegrableOn (fun x => ((√(Es x))⁻¹ * r x) ^ 2 * gw as x) (Ioi 0) →
          let src : H2Space as :=
            (R10.toLpOU as (fun x => (-(r x) : ℂ)), R10.toLpOU as (fun x => (ν⁻¹ * r x : ℂ)))
          Ss.augYNorm C.M (Ss.splitKernel T (src, 0)) ≤
            Kburn T * xNorm as (fun x => (√(Es x))⁻¹ * r x)) ∧
        -- Ordinary `X²` operator bound
        (∀ (T : ℝ) (r : ℝ → ℝ),
          AEStronglyMeasurable r (volume.restrict (Ioi 0)) →
          IntegrableOn (fun x => r x ^ 2 * gw as x) (Ioi 0) →
          let src : H2Space as :=
            (R10.toLpOU as (fun x => (-(r x) : ℂ)), R10.toLpOU as (fun x => (ν⁻¹ * r x : ℂ)))
          Ss.augYNorm C.M (Ss.splitKernel T (src, 0)) ≤
            Kord T * x2Norm as (fun x => -(r x)) (fun x => ν⁻¹ * r x)) ∧
        -- Burning `q`-th time moment `∫ |T|^q e^{cKer as |T|} Kburn(T) dT ≤ Nburn(q)(as) / as^q`
        (∀ q : ℕ,
          Integrable (fun T => |T| ^ q * Real.exp (cKer * as * |T|) * Kburn T) ∧
          (∫ T, |T| ^ q * Real.exp (cKer * as * |T|) * Kburn T) ≤ (Nburn q).eval as / as ^ q) ∧
        -- Ordinary `q`-th time moment `∫ |T|^q e^{cKer as |T|} Kord(T) dT ≤ Nord(q)(as) * Ps / as^q`
        (∀ q : ℕ,
          Integrable (fun T => |T| ^ q * Real.exp (cKer * as * |T|) * Kord T) ∧
          (∫ T, |T| ^ q * Real.exp (cKer * as * |T|) * Kord T) ≤ (Nord q).eval as * Ps / as ^ q) ∧
        -- Measurability of the frozen-kernel norm integrand for `r(t, x)` jointly measurable on `[s₀, s₁] × (0, ∞)`
        (∀ (s₀ s₁ s : ℝ) (r : ℝ → ℝ → ℝ),
          s₀ < s₁ → s ∈ Icc s₀ s₁ →
          Measurable ((Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry r)) →
          (∀ t ∈ Icc s₀ s₁, IntegrableOn (fun x => r t x ^ 2 * gw as x) (Ioi 0)) →
          AEStronglyMeasurable (fun t =>
            let src : H2Space as :=
              (R10.toLpOU as (fun x => (-(r t x) : ℂ)), R10.toLpOU as (fun x => (ν⁻¹ * r t x : ℂ)))
            Ss.augYNorm C.M (Ss.splitKernel (s - t) (src, 0))) (volume.restrict (Icc s₀ s₁)))

end Need

/-- **General `k ≥ 0` Corollary `reactbridgev5:convolution` (paper line 21904 + Track EVIIA note).**
Valid for any `2 ≤ ρ` and any fixed slow-path exponent `k ≥ 0` (`IsSlowPathOnPow`), so Track EVI
and Track EVIIA can instantiate `k = 1 + pExp ρ` on actual chart trajectories as well as `k = 2`. -/
def reactbridgev5_convolution_gen_statement {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) : Prop :=
  2 ≤ ρ →
  ∀ (k Cv CA B0 : ℝ) (m : ℕ) (N : PosPoly), 0 ≤ k → 0 < Cv → 0 ≤ CA → 0 ≤ B0 →
    ∃ (K : ℝ) (σ : ℝ) (βstar : ℝ), 0 < K ∧ 0 < σ ∧ βmin ≤ βstar ∧
      ∀ (q : ℕ) (J : ℝ), 0 < J → ∃ (Nq NqJ : PosPoly),
        ∀ (s₀ s₁ : ℝ) (β : ℝ → ℝ) (Afn : ℝ → ℝ) (Wu Wv : ℝ → ℝ → ℝ),
          (∀ t ∈ Icc s₀ s₁, βstar ≤ β t) →
          IsSlowPathOnPow ν ρ k Cv CA β Afn s₀ s₁ →
          Measurable (Function.uncurry Wu) →
          Measurable (Function.uncurry Wv) →
          (∀ t ∈ Icc s₀ s₁,
            let at' := refA ν (β t)
            let Pt := refP ν (β t)
            let Et := profEvalE ν (β t)
            sSup ((fun x => |Wv t x|) '' stripSet Pt K) +
              xNorm at' (fun x => √(Et x) * Wu t x) ≤ N.eval at' * Afn at' ∧
            ∀ x ≥ 0, |Wu t x| + |Wv t x| ≤
              N.eval at' * Afn at' * Pt ^ B0 * (1 + x) ^ m) →
          ∀ s ∈ Icc s₀ s₁, ∀ hβs : βmin ≤ β s,
            let as := refA ν (β s)
            let Ps := refP ν (β s)
            let Es := profEvalE ν (β s)
            let fs := profF ν (β s)
            let Ss := PF.five (β s) hβs
            let outOf := fun t =>
              let Et := profEvalE ν (β t)
              let ft := profF ν (β t)
              let r := fun x => (Et x - Es x) * Wu t x + (Et x * ft x - Es x * fs x) * Wv t x
              let src : H2Space as :=
                (R10.toLpOU as (fun x => (-(r x) : ℂ)),
                 R10.toLpOU as (fun x => (ν⁻¹ * r x : ℂ)))
              Ss.splitKernel (s - t) (src, 0)
            let integrand := fun t =>
              |s - t| ^ q * Real.exp (σ * as * |s - t|) * Ss.augYNorm C.M (outOf t)
            IntegrableOn integrand (Icc s₀ s₁) ∧
            (∫ t in Icc s₀ s₁, integrand t) ≤
              Nq.eval as * Afn as / (Ps ^ pExp ρ * as ^ (q + 1)) ∧
            (∫ t in Icc s₀ s₁ ∩ {t | 1 < |refA ν (β t) - as|}, integrand t) ≤
              NqJ.eval as * Afn as / (Ps ^ J * as ^ q)

/-- **Repaired Corollary `reactbridgev5:convolution` (`k = 2`, adding missing `2 ≤ ρ`).** -/
def reactbridgev5_convolution_statement'' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) : Prop :=
  2 ≤ ρ → reactbridgev5_convolution_statement' PF ρ C

/-- Elementary `PosPoly` bound: for any `P : PosPoly`, `P.eval a ≤ C * (1 + a)^P.deg` for `a ≥ 0`. -/
private lemma posPoly_le_const_mul_oneAddPow (P : PosPoly) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ≥ (0 : ℝ), P.eval a ≤ C * (1 + a) ^ P.deg := by
  set C : ℝ := (∑ j ∈ Finset.range (P.deg + 1), P.coeff j) + 1
  have hC : 0 < C := by
    have hnn : 0 ≤ ∑ j ∈ Finset.range (P.deg + 1), P.coeff j :=
      Finset.sum_nonneg fun j _ => P.nonneg j
    linarith only [hnn]
  refine ⟨C, hC, fun a ha => ?_⟩
  unfold PosPoly.eval
  have h1 : ∑ j ∈ Finset.range (P.deg + 1), P.coeff j * a ^ j ≤
      ∑ j ∈ Finset.range (P.deg + 1), P.coeff j * (1 + a) ^ P.deg := by
    refine Finset.sum_le_sum fun j hj => ?_
    apply mul_le_mul_of_nonneg_left _ (P.nonneg j)
    have hj_le : j ≤ P.deg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    calc a ^ j ≤ (1 + a) ^ j := pow_le_pow_left₀ ha (by linarith only []) j
      _ ≤ (1 + a) ^ P.deg := pow_le_pow_right₀ (by linarith only [ha]) hj_le
  rw [← Finset.sum_mul] at h1
  have hpow : 0 ≤ (1 + a) ^ P.deg := pow_nonneg (by linarith only [ha]) _
  nlinarith only [h1, hpow]

set_option maxHeartbeats 3200000 in
/-- **Proof of general `k ≥ 0` `#7 reactbridgev5:convolution` from `#6` + `Need.allpairv4_burning_kernel`.** -/
theorem reactbridgev5_convolution_gen_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData)
    (hKer : Need.allpairv4_burning_kernel PF C) :
    reactbridgev5_convolution_gen_statement PF ρ C := by
  intro hρ k Cv CA B0 m N hk hCv hCA hB0
  have hν1 : 1 / 2 ≤ ν := PF.hν1
  have hν2 : ν < 1 := PF.hν2
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hνpos : 0 < ν := by linarith only [hν1]
  have hp1 : 1 < pExp ρ := one_lt_pExp_of_ge_two hρ
  have hp0 : 0 < pExp ρ := by linarith only [hp1]
  have hpm1 : 0 < pExp ρ - 1 := by linarith only [hp1]
  -- Unpack Track A frozen-kernel moment interface
  obtain ⟨cKer, βKer, Nburn, Nord, hcKer, hβKer_min, hKer_spec⟩ := hKer
  -- Apply `#6 reactbridgev5:near` with `H = B0 + 1`
  set H : ℝ := B0 + 1
  have hH : 0 < H := by linarith only [hB0]
  obtain ⟨KH, NH, βNear, hKH_pos, hβNear_gt1, hNear⟩ := reactbridgev5_near_of ν hν1 hν2 H hH
  -- Apply `GaussianReserve.physical_reserve` for exponent `m`
  obtain ⟨Cm, hCm_nn, hPhys⟩ := physical_reserve (m := (m : ℝ)) (Nat.cast_nonneg m)
  obtain ⟨Cm1, hCm1_nn, hPhys1⟩ := physical_reserve_norm (m := (m : ℝ) + 1) (by positivity)
  -- Collect profile thresholds
  obtain ⟨βS, hβS, hS⟩ := ref_scale_bounds
  obtain ⟨βA, hβA, hLipA⟩ := refA_log_lip
  obtain ⟨βTh, hTh⟩ := thermal_shapes canonColdFamily
  obtain ⟨βF, hβF, hFu⟩ := profF_global_upper
  obtain ⟨βsm, hβsm, hsm⟩ := prof_physODE_and_smooth
  obtain ⟨βAs, hAs⟩ := ProfileC1.assemblev3_theorem canonColdFamily
  -- Ceiling integer for `a^k ≤ (1 + a)^kN`
  set kN : ℕ := ⌈k⌉₊
  have hk_le_kN : k ≤ (kN : ℝ) := Nat.le_ceil k
  -- Rate `σ = cKer / 4` (leaving `cKer / 4` for the near exponential and `cKer / 2` for separated pairs)
  set σ : ℝ := cKer / 4
  have hσ_pos : 0 < σ := by positivity
  -- Polynomial factor in near exponential:
  -- `NH(as) * Ps * δ ≤ NH(as) * (10 / 19) * Cv * 2^{p+k} * (1 + as)^kN * Ps^{1 - p} * |s - t|`
  -- Absorb into `(cKer / 4) * as` for `β ≥ βexp`!
  set Cvel : ℝ := (10 / 19 : ℝ) * Cv * (2 : ℝ) ^ (pExp ρ + k)
  have hCvel_pos : 0 < Cvel := by positivity
  obtain ⟨Qexp, hQexp_eval⟩ : ∃ P : PosPoly, ∀ a, P.eval a = NH.eval a * (Cvel * (1 + a) ^ kN) :=
    ⟨NH.mul (PosPoly.oneAddPow Cvel hCvel_pos kN),
      fun a => by rw [PosPoly.eval_mul, PosPoly.eval_oneAddPow]⟩
  obtain ⟨βexp, hβexp, hexp_small⟩ := posPoly_refA_mul_rpow_neg_le Qexp hpm1 (show 0 < cKer / 4 by positivity)
  -- Ensure `stripSet Pt KH ⊆ Icc 0 2` via `(|innerC0| + KH * 3 * at') / βt ≤ 1 / 2`
  obtain ⟨Qst, hQst_eval⟩ : ∃ P : PosPoly, ∀ a, P.eval a = |innerC0| + 1 + 3 * KH * a :=
    ⟨PosPoly.linear (|innerC0| + 1) (3 * KH) (by positivity) (by positivity),
      fun a => by simp only [PosPoly.eval_linear]⟩
  obtain ⟨βst, hβst, hst_small⟩ := posPoly_refA_mul_rpow_neg_le Qst one_pos (show (0 : ℝ) < 1 / 2 by norm_num)
  -- Choose `βstar` (INDEPENDENT of `q` and `J`!)
  set β_lo1 := max (max βKer βNear) (max βS βA)
  set β_lo2 := max (max βTh (max βF (max βsm βAs))) (max βexp βst)
  set βstar := max (max β_lo1 β_lo2) 100
  have hβstar_min : βmin ≤ βstar :=
    hβKer_min.trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
      (le_trans (le_max_left _ _) (le_max_left _ _)))
  refine ⟨KH, σ, βstar, hKH_pos, hσ_pos, hβstar_min, ?_⟩
  intro q J hJ
  -- Extract polynomial degree bound on `N` for separated-pair absorption
  obtain ⟨CN, hCN_pos, hN_le⟩ := posPoly_le_const_mul_oneAddPow N
  -- Separated-pair absorption constants for target `J' = max (J + 1) (pExp ρ + 2)` (depends on `J`!)
  set J' : ℝ := max (J + 1) (pExp ρ + 2)
  have hJ'_nn : 0 ≤ J' := by positivity
  -- Physical growth of `x2Norm as (-r) (ν⁻¹ * r)` for separated pairs:
  -- `≤ Csep * (1 + A)^(N.deg + (B0 + 3)) * exp ((2 * CA + (B0 + 3) / 2) * A) * Afn as`
  set Dsep : ℝ := 2 * CA + (B0 + 3) / 2 + 1
  set dsep : ℝ := (N.deg : ℝ) + (B0 + 3)
  have hDsep_nn : 0 ≤ Dsep := by positivity
  have hdsep_nn : 0 ≤ dsep := by positivity
  obtain ⟨C_J, hCJ_pos, hAbs_J⟩ := slowPath_far_absorption_const (p := pExp ρ) (k := k) (Cv := Cv)
    (η := cKer / 2) (D := Dsep) (d := dsep) (J' := J')
    hp0 hk hCv (by positivity) hDsep_nn hdsep_nn hJ'_nn
  -- Explicit scalar constant `Csep` for separated-pair `x2Norm` bound
  set Csep : ℝ := 3 * (Cm1 + 1) * 10 ^ 5 * CN * (4 : ℝ) ^ (B0 + 3)
  have hCsep_pos : 0 < Csep := by positivity
  -- Constant `Cnear` for nearby-pair bound
  set Cnear : ℝ := Cvel * (1 + Cm) * Real.exp CA * (CN * (2 : ℝ) ^ N.deg)
  have hCnear_pos : 0 < Cnear := by positivity
  -- Build opaque `NqJ` and `Nq` (`NqJ` multiplies `Nord q` by `Csep * C_J`)
  obtain ⟨NqJ, hNqJ_eval⟩ : ∃ P : PosPoly, ∀ a, P.eval a = Csep * C_J * (Nord q).eval a :=
    ⟨(Nord q).smulPos (Csep * C_J) (by positivity), fun a => PosPoly.eval_smulPos _ _ _ _⟩
  obtain ⟨Nq, hNq_eval⟩ : ∃ P : PosPoly, ∀ a, P.eval a =
      Cnear * NH.eval a * (1 + a) ^ (kN + N.deg) * (Nburn (q + 1)).eval a + NqJ.eval a :=
    ⟨(((NH.mul (PosPoly.oneAddPow Cnear hCnear_pos (kN + N.deg))).mul (Nburn (q + 1))).add NqJ),
      fun a => by
        simp only [PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_oneAddPow]; ring⟩
  refine ⟨Nq, NqJ, ?_⟩
  intro s₀ s₁ β Afn Wu Wv hβ_ge hpath hWu_m hWv_m hBounds s hs hβs
  -- Unpack threshold inequalities from `βstar ≤ β t`
  have hβ_all : ∀ t ∈ Icc s₀ s₁,
      βKer ≤ β t ∧ βNear ≤ β t ∧ βS ≤ β t ∧ βA ≤ β t ∧ βTh ≤ β t ∧ βF ≤ β t ∧
      βsm ≤ β t ∧ βAs ≤ β t ∧ βexp ≤ β t ∧ βst ≤ β t ∧ 100 ≤ β t := by
    intro t ht
    have hb := hβ_ge t ht
    have h1 : β_lo1 ≤ β t := le_trans ((le_max_left _ _).trans (le_max_left _ _)) hb
    have h2 : β_lo2 ≤ β t := le_trans ((le_max_right _ _).trans (le_max_left _ _)) hb
    have h21 : max βTh (max βF (max βsm βAs)) ≤ β t := (le_max_left _ _).trans h2
    have h212 : max βF (max βsm βAs) ≤ β t := (le_max_right _ _).trans h21
    have h2122 : max βsm βAs ≤ β t := (le_max_right _ _).trans h212
    exact ⟨le_trans (le_max_left _ _) ((le_max_left _ _).trans h1),
      le_trans (le_max_right _ _) ((le_max_left _ _).trans h1),
      le_trans (le_max_left _ _) ((le_max_right _ _).trans h1),
      le_trans (le_max_right _ _) ((le_max_right _ _).trans h1),
      (le_max_left _ _).trans h21,
      (le_max_left _ _).trans h212,
      (le_max_left _ _).trans h2122,
      (le_max_right _ _).trans h2122,
      le_trans (le_max_left _ _) ((le_max_right _ _).trans h2),
      le_trans (le_max_right _ _) ((le_max_right _ _).trans h2),
      (le_max_right _ _).trans hb⟩
  set as := refA ν (β s)
  set Ps := refP ν (β s)
  set Es := profEvalE ν (β s)
  set fs := profF ν (β s)
  set Ss := PF.five (β s) hβs
  have hβs_all := hβ_all s hs
  have hsc_s := hS ν hν (β s) hβs_all.2.2.1
  have has50 : 50000 ≤ as := hsc_s.1
  have has_pos : 0 < as := by linarith only [has50]
  have hPs_ge100 : 100 ≤ Ps := by linarith only [hsc_s.2.2.2.2.2.1, hβs_all.2.2.2.2.2.2.2.2.2.2]
  have hPs_pos : 0 < Ps := by linarith only [hPs_ge100]
  have hAs_pos : 0 < Afn as := (hpath.2.2.1 s hs).2.2
  -- Extract frozen kernel envelopes at `β s`
  obtain ⟨Kburn, Kord, hK_nn, hK_burn, hK_ord, hM_burn, hM_ord, hK_meas⟩ :=
    hKer_spec (β s) hβs_all.1 hβs
  -- Define `rFn t x`, `outOf t`, `integrand t` matching the theorem statement
  let rFn : ℝ → ℝ → ℝ := fun t x =>
    (profEvalE ν (β t) x - Es x) * Wu t x + (profEvalE ν (β t) x * profF ν (β t) x - Es x * fs x) * Wv t x
  let outOf : ℝ → AugSpace as := fun t =>
    let src : H2Space as :=
      (R10.toLpOU as (fun x => (-(rFn t x) : ℂ)),
       R10.toLpOU as (fun x => (ν⁻¹ * rFn t x : ℂ)))
    Ss.splitKernel (s - t) (src, 0)
  let integrand : ℝ → ℝ := fun t =>
    |s - t| ^ q * Real.exp (σ * as * |s - t|) * Ss.augYNorm C.M (outOf t)
  -- Helper: global pointwise & `x2Norm` bound on `rFn t` at EVERY `t ∈ Icc s₀ s₁`
  have hr_global : ∀ t ∈ Icc s₀ s₁,
      Measurable (rFn t) ∧
      IntegrableOn (fun x => rFn t x ^ 2 * gw as x) (Ioi 0) ∧
      x2Norm as (fun x => -(rFn t x)) (fun x => ν⁻¹ * rFn t x) ≤
        Csep * (1 + max as (refA ν (β t))) ^ dsep * Real.exp (Dsep * max as (refA ν (β t))) * Afn as := by
    intro t ht
    set at' := refA ν (β t)
    set Pt := refP ν (β t)
    set A := max as at'
    have ht_all := hβ_all t ht
    have hsc_t := hS ν hν (β t) ht_all.2.2.1
    have hat50 : 50000 ≤ at' := hsc_t.1
    have hat_pos : 0 < at' := by linarith only [hat50]
    have hPt_ge100 : 100 ≤ Pt := by linarith only [hsc_t.2.2.2.2.2.1, ht_all.2.2.2.2.2.2.2.2.2.2]
    have hPt_pos : 0 < Pt := by linarith only [hPt_ge100]
    have hA50 : 50000 ≤ A := le_trans has50 (le_max_left _ _)
    have hA_pos : 0 < A := by linarith only [hA50]
    have hPs_leA : Ps ≤ Pstar A := Pstar_mono_Ici (by linarith only [has50]) (le_max_left _ _)
    have hPt_leA : Pt ≤ Pstar A := Pstar_mono_Ici (by linarith only [hat50]) (le_max_right _ _)
    have hPA_pos : 0 < Pstar A := Pstar_pos hA_pos
    have hPA_ge100 : 100 ≤ Pstar A := hPs_ge100.trans hPs_leA
    have hE_le : ∀ βr, βTh ≤ βr → βS ≤ βr → ∀ x ≥ (0 : ℝ), profEvalE ν βr x ≤ 10 ^ 4 * refP ν βr ^ 2 := by
      intro βr hTh_r hS_r x hx
      have hth := hTh βr hTh_r ν hν
      have ha50 : 50000 ≤ refA ν βr := hth.1
      unfold profEvalE profW; rw [abs_of_nonneg hx]
      rcases le_total x 1 with hx1 | hx1
      · have h1 : Real.exp (asmW canonK canonK' βr ν (mZero canonK canonK' βr ν) x) ≤
            10 ^ 4 * refP ν βr ^ 2 * Real.exp (-depth (refA ν βr) 1 x) := (hth.2.1 x ⟨hx, hx1⟩).2
        have hd_nn : 0 ≤ depth (refA ν βr) 1 x := by
          rw [depth_one_eq_integral]
          exact intervalIntegral.integral_nonneg hx1 fun y hy => by
            rw [thermalV_eq_Wd]; exact Wd_nonneg (by linarith only [ha50]) (hx.trans hy.1)
        have he1 : Real.exp (-depth (refA ν βr) 1 x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hd_nn])
        exact h1.trans (by nlinarith only [he1, sq_nonneg (refP ν βr)])
      · have h1 : Real.exp (asmW canonK canonK' βr ν (mZero canonK canonK' βr ν) x) ≤
            24 * refP ν βr ^ 2 / (1 + x) ^ 2 := (hth.2.2 x hx1).2
        have h2 : 24 * refP ν βr ^ 2 / (1 + x) ^ 2 ≤ 24 * refP ν βr ^ 2 :=
          div_le_self (by positivity) (one_le_pow₀ (by linarith only [hx]))
        linarith only [h1, h2, sq_nonneg (refP ν βr)]
    have hf_le : ∀ βr, βF ≤ βr → βS ≤ βr → ∀ x ≥ (0 : ℝ), profF ν βr x ≤ 2 * refP ν βr * (1 + x) := by
      intro βr hF_r hS_r x hx
      have h1 := ((hFu ν hν βr hF_r).1 x hx).2
      have hβP := (hS ν hν βr hS_r).2.2.2.2.2.1
      have h1x : (1 + x) ^ ((1 : ℝ) / 4) ≤ 1 + x := by
        calc (1 + x) ^ ((1 : ℝ) / 4) ≤ (1 + x) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith only [hx]) (by norm_num)
          _ = 1 + x := Real.rpow_one _
      have hP_pos : 0 < refP ν βr := Pstar_pos (by linarith only [(hS ν hν βr hS_r).1])
      have hmul : 2 * βr * (1 + x) ^ ((1 : ℝ) / 4) ≤ 2 * refP ν βr * (1 + x) :=
        mul_le_mul (by linarith only [hβP]) h1x (Real.rpow_nonneg (by linarith only [hx]) _) (by positivity)
      exact h1.trans hmul
    -- Pointwise bound on `|rFn t x|`
    have hcoeff_bd : ∀ x ≥ (0 : ℝ),
        |rFn t x| ≤ (10 ^ 5 * N.eval at' * Afn at' * Pstar A ^ (B0 + 3)) * (1 + x) ^ ((m : ℝ) + 1) := by
      intro x hx
      have hEs_x := hE_le (β s) hβs_all.2.2.2.2.1 hβs_all.2.2.1 x hx
      have hEt_x := hE_le (β t) ht_all.2.2.2.2.1 ht_all.2.2.1 x hx
      have hfs_x := hf_le (β s) hβs_all.2.2.2.2.2.1 hβs_all.2.2.1 x hx
      have hft_x := hf_le (β t) ht_all.2.2.2.2.2.1 ht_all.2.2.1 x hx
      have hEs_nn : 0 ≤ Es x := (Real.exp_pos _).le
      have hEt_nn : 0 ≤ profEvalE ν (β t) x := (Real.exp_pos _).le
      have hfs_nn : 0 ≤ fs x := ((hFu ν hν (β s) hβs_all.2.2.2.2.2.1).1 x hx).1.le
      have hft_nn : 0 ≤ profF ν (β t) x := ((hFu ν hν (β t) ht_all.2.2.2.2.2.1).1 x hx).1.le
      have hc1 : |profEvalE ν (β t) x - Es x| ≤ 2 * 10 ^ 4 * Pstar A ^ 2 := by
        have h1 : |profEvalE ν (β t) x - Es x| ≤ profEvalE ν (β t) x + Es x := by
          have := abs_sub (profEvalE ν (β t) x) (Es x)
          rwa [abs_of_nonneg hEt_nn, abs_of_nonneg hEs_nn] at this
        have h2 : Pt ^ 2 ≤ Pstar A ^ 2 := pow_le_pow_left₀ hPt_pos.le hPt_leA 2
        have h3 : Ps ^ 2 ≤ Pstar A ^ 2 := pow_le_pow_left₀ hPs_pos.le hPs_leA 2
        linarith only [h1, hEs_x, hEt_x, h2, h3]
      have hc2 : |profEvalE ν (β t) x * profF ν (β t) x - Es x * fs x| ≤ 4 * 10 ^ 4 * Pstar A ^ 3 * (1 + x) := by
        have h1 : |profEvalE ν (β t) x * profF ν (β t) x - Es x * fs x| ≤
            profEvalE ν (β t) x * profF ν (β t) x + Es x * fs x := by
          have := abs_sub (profEvalE ν (β t) x * profF ν (β t) x) (Es x * fs x)
          rwa [abs_of_nonneg (mul_nonneg hEt_nn hft_nn), abs_of_nonneg (mul_nonneg hEs_nn hfs_nn)] at this
        have ht_p : profEvalE ν (β t) x * profF ν (β t) x ≤ 2 * 10 ^ 4 * Pstar A ^ 3 * (1 + x) := by
          have h1' := mul_le_mul hEt_x hft_x hft_nn (by positivity)
          have h2' : Pt ^ 3 ≤ Pstar A ^ 3 := pow_le_pow_left₀ hPt_pos.le hPt_leA 3
          have hrew : 10 ^ 4 * Pt ^ 2 * (2 * Pt * (1 + x)) = 2 * 10 ^ 4 * Pt ^ 3 * (1 + x) := by ring
          nlinarith only [h1', h2', hrew, hx]
        have hs_p : Es x * fs x ≤ 2 * 10 ^ 4 * Pstar A ^ 3 * (1 + x) := by
          have h1' := mul_le_mul hEs_x hfs_x hfs_nn (by positivity)
          have h2' : Ps ^ 3 ≤ Pstar A ^ 3 := pow_le_pow_left₀ hPs_pos.le hPs_leA 3
          have hrew : 10 ^ 4 * Ps ^ 2 * (2 * Ps * (1 + x)) = 2 * 10 ^ 4 * Ps ^ 3 * (1 + x) := by ring
          nlinarith only [h1', h2', hrew, hx]
        linarith only [h1, ht_p, hs_p]
      have hc1' : |profEvalE ν (β t) x - Es x| ≤ 10 ^ 5 * Pstar A ^ 3 * (1 + x) := by
        have h1 : Pstar A ^ 2 ≤ Pstar A ^ 3 := by nlinarith only [hPA_ge100, sq_nonneg (Pstar A)]
        nlinarith only [hc1, h1, hx, sq_nonneg (Pstar A)]
      have hc2' : |profEvalE ν (β t) x * profF ν (β t) x - Es x * fs x| ≤ 10 ^ 5 * Pstar A ^ 3 * (1 + x) := by
        have hnn : 0 ≤ Pstar A ^ 3 * (1 + x) := by positivity
        linarith only [hc2, hnn]
      have hW := (hBounds t ht).2 x hx
      have hPt_B0 : Pt ^ B0 ≤ Pstar A ^ B0 := Real.rpow_le_rpow hPt_pos.le hPt_leA hB0
      have hPow_add : Pstar A ^ (3 : ℝ) * Pstar A ^ B0 = Pstar A ^ (B0 + 3) := by
        rw [← Real.rpow_add hPA_pos]; congr 1; ring
      have hPow_x : (1 + x) * (1 + x) ^ m = (1 + x) ^ ((m : ℝ) + 1) := by
        rw [Real.rpow_add (by linarith only [hx]), Real.rpow_natCast, Real.rpow_one, mul_comm]
      have hAt_pos : 0 < Afn at' := (hpath.2.2.1 t ht).2.2
      have hN_nn : 0 ≤ N.eval at' := N.eval_nonneg hat_pos.le
      calc |rFn t x|
          ≤ |profEvalE ν (β t) x - Es x| * |Wu t x| +
              |profEvalE ν (β t) x * profF ν (β t) x - Es x * fs x| * |Wv t x| := by
            dsimp only [rFn]; exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
        _ ≤ (10 ^ 5 * Pstar A ^ 3 * (1 + x)) * (|Wu t x| + |Wv t x|) := by
            have h1 := mul_le_mul_of_nonneg_right hc1' (abs_nonneg (Wu t x))
            have h2 := mul_le_mul_of_nonneg_right hc2' (abs_nonneg (Wv t x))
            linarith only [h1, h2]
        _ ≤ (10 ^ 5 * Pstar A ^ 3 * (1 + x)) * (N.eval at' * Afn at' * Pstar A ^ B0 * (1 + x) ^ m) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact hW.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hPt_B0 (by positivity)) (pow_nonneg (by linarith only [hx]) m))
        _ = 10 ^ 5 * N.eval at' * Afn at' * (Pstar A ^ (3 : ℝ) * Pstar A ^ B0) * ((1 + x) * (1 + x) ^ m) := by
            rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]; ring
        _ = (10 ^ 5 * N.eval at' * Afn at' * Pstar A ^ (B0 + 3)) * (1 + x) ^ ((m : ℝ) + 1) := by
            rw [hPow_add, hPow_x]
    -- Measurability of `rFn t`
    have hWu_t_m : Measurable (Wu t) := hWu_m.comp (measurable_const.prodMk measurable_id)
    have hWv_t_m : Measurable (Wv t) := hWv_m.comp (measurable_const.prodMk measurable_id)
    have hEs_m : Measurable Es :=
      (Real.continuous_exp.comp (hsm ν hν (β s) hβs_all.2.2.2.2.2.2.1).2.2.continuous).measurable
    have hEt_m : Measurable (profEvalE ν (β t)) :=
      (Real.continuous_exp.comp (hsm ν hν (β t) ht_all.2.2.2.2.2.2.1).2.2.continuous).measurable
    have hfs_m : Measurable fs := (hsm ν hν (β s) hβs_all.2.2.2.2.2.2.1).2.1.continuous.measurable
    have hft_m : Measurable (profF ν (β t)) := (hsm ν hν (β t) ht_all.2.2.2.2.2.2.1).2.1.continuous.measurable
    have hr_t_m : Measurable (rFn t) :=
      ((hEt_m.sub hEs_m).mul hWu_t_m).add (((hEt_m.mul hft_m).sub (hEs_m.mul hfs_m)).mul hWv_t_m)
    -- Apply `hPhys1` to `(rFn t, 0)` with `P = 1`, `B0 = 0`, `A0 = 10^5 * N(at') * Afn(at') * Pstar A^(B0+3)`
    set A0r := 10 ^ 5 * N.eval at' * Afn at' * Pstar A ^ (B0 + 3)
    have hA0r_nn : 0 ≤ A0r := by
      have := N.eval_nonneg hat_pos.le; have := (hpath.2.2.1 t ht).2.2.le; positivity
    have hphys_r := hPhys1 (a := as) (P := 1) (A₀ := A0r) (B₀ := 0) (Wu := rFn t) (Wv := fun _ => 0)
      (by linarith only [has50]) one_pos hr_t_m measurable_const fun x hx => by
        rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs, Real.one_rpow, mul_one]
        exact hcoeff_bd x hx
    have hgw_le : ∀ x, gw as x ≤ gw (as / 2) x := fun x => by
      unfold gw; apply Real.exp_le_exp.mpr; nlinarith only [has_pos, sq_nonneg x]
    have hI_half : IntegrableOn (fun x => rFn t x ^ 2 * gw (as / 2) x) (Ioi 0) := by
      simpa only [zero_pow two_ne_zero, add_zero] using hphys_r.1
    have hI_as : IntegrableOn (fun x => rFn t x ^ 2 * gw as x) (Ioi 0) := by
      refine Integrable.mono' hI_half ((hr_t_m.pow_const 2).mul (continuous_gw as).measurable).aestronglyMeasurable ?_
      filter_upwards with x
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos _ _).le)]
      exact mul_le_mul_of_nonneg_left (hgw_le x) (sq_nonneg _)
    -- Bound `x2Norm as (-rFn t) (ν⁻¹ * rFn t) ≤ 3 * √(∫ rFn^2 gw (as/2)) ≤ 3 * Cm1 * A0r`
    have hx2_le : x2Norm as (fun x => -(rFn t x)) (fun x => ν⁻¹ * rFn t x) ≤ 3 * (Cm1 + 1) * A0r := by
      have hνinv : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hνpos (by norm_num)]; linarith only [hν1]
      have hpt2 : ∀ x, ((-(rFn t x)) ^ 2 + (ν⁻¹ * rFn t x) ^ 2) * gw as x ≤
          9 * (rFn t x ^ 2 * gw (as / 2) x) := fun x => by
        have h1 : (-(rFn t x)) ^ 2 + (ν⁻¹ * rFn t x) ^ 2 = (1 + ν⁻¹ ^ 2) * rFn t x ^ 2 := by ring
        have h2 : 1 + ν⁻¹ ^ 2 ≤ 9 := by nlinarith only [hνinv, inv_pos.mpr hνpos]
        rw [h1]
        have h3 : (1 + ν⁻¹ ^ 2) * rFn t x ^ 2 ≤ 9 * rFn t x ^ 2 :=
          mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
        calc (1 + ν⁻¹ ^ 2) * rFn t x ^ 2 * gw as x
            ≤ 9 * rFn t x ^ 2 * gw (as / 2) x :=
              mul_le_mul h3 (hgw_le x) (gw_pos _ _).le (by positivity)
          _ = 9 * (rFn t x ^ 2 * gw (as / 2) x) := by ring
      have hI_lhs : IntegrableOn (fun x => ((-(rFn t x)) ^ 2 + (ν⁻¹ * rFn t x) ^ 2) * gw as x) (Ioi 0) := by
        have heq : (fun x => ((-(rFn t x)) ^ 2 + (ν⁻¹ * rFn t x) ^ 2) * gw as x) =
            fun x => (1 + ν⁻¹ ^ 2) * (rFn t x ^ 2 * gw as x) := by funext x; ring
        rw [heq]; exact hI_as.const_mul _
      have hint := setIntegral_mono_on hI_lhs (hI_half.const_mul 9) measurableSet_Ioi fun x _ => hpt2 x
      rw [integral_const_mul] at hint
      have hsq_half : √(∫ x in Ioi 0, rFn t x ^ 2 * gw (as / 2) x) ≤ Cm1 * A0r := by
        have h := hphys_r.2
        simp only [zero_pow two_ne_zero, add_zero, Real.one_rpow, mul_one] at h
        exact h
      unfold x2Norm
      calc √(∫ x in Ioi 0, ((-(rFn t x)) ^ 2 + (ν⁻¹ * rFn t x) ^ 2) * gw as x)
          ≤ √(9 * ∫ x in Ioi 0, rFn t x ^ 2 * gw (as / 2) x) := Real.sqrt_le_sqrt hint
        _ = 3 * √(∫ x in Ioi 0, rFn t x ^ 2 * gw (as / 2) x) := by
            rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        _ ≤ 3 * (Cm1 * A0r) := mul_le_mul_of_nonneg_left hsq_half (by norm_num)
        _ ≤ 3 * (Cm1 + 1) * A0r := by nlinarith only [hA0r_nn]
    -- Bound `3 * (Cm1 + 1) * A0r ≤ Csep * (1 + A)^dsep * exp (Dsep * A) * Afn as`
    have hAfn_rat : Afn at' ≤ Afn as * Real.exp (2 * CA * A) := by
      have h1 := slowPath_Afn_ratio hpath.2.2.2.2.1 hpath.2.2.2.2.2 (by linarith only [has50]) (by linarith only [hat50])
      have hdiff_le : |at' - as| ≤ 2 * A := by
        have hle1 : at' ≤ A := le_max_right _ _
        have hle2 : as ≤ A := le_max_left _ _
        exact abs_le.mpr ⟨by linarith only [has_pos, hat_pos, hle1, hle2], by linarith only [has_pos, hat_pos, hle1, hle2]⟩
      exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [hCA, hdiff_le])) hAs_pos.le)
    have hN_A : N.eval at' ≤ CN * (1 + A) ^ N.deg :=
      (N.eval_mono hat_pos.le (le_max_right _ _)).trans (hN_le A hA_pos.le)
    have hPA_exp : Pstar A ^ (B0 + 3) ≤ (4 : ℝ) ^ (B0 + 3) * (1 + A) ^ (B0 + 3) * Real.exp ((B0 + 3) / 2 * A) := by
      have hpb := (Pstar_bounds (by linarith only [hA50] : 1 ≤ A)).2
      have hsq : √A ≤ 1 + A := by
        have : √A ≤ A := by rw [Real.sqrt_le_left hA_pos.le]; nlinarith only [hA50]
        linarith only [this]
      have h1 : Pstar A ≤ 4 * (1 + A) * Real.exp (A / 2) :=
        hpb.trans (mul_le_mul_of_nonneg_right (by linarith only [hsq]) (Real.exp_pos _).le)
      have h2 := Real.rpow_le_rpow hPA_pos.le h1 (by positivity : 0 ≤ B0 + 3)
      rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le,
        Real.mul_rpow (by norm_num) (by positivity), ← Real.exp_mul] at h2
      have hrew : A / 2 * (B0 + 3) = (B0 + 3) / 2 * A := by ring
      rwa [hrew] at h2
    have hA0r_final : 3 * (Cm1 + 1) * A0r ≤ Csep * (1 + A) ^ dsep * Real.exp (Dsep * A) * Afn as := by
      have hprod1 : N.eval at' * Afn at' * Pstar A ^ (B0 + 3) ≤
          (CN * (4 : ℝ) ^ (B0 + 3)) * (1 + A) ^ dsep * Real.exp (Dsep * A) * Afn as := by
        have hN_nn := N.eval_nonneg hat_pos.le
        have hAt_nn := (hpath.2.2.1 t ht).2.2.le
        have h1 := mul_le_mul hN_A hAfn_rat hAt_nn (by positivity)
        have h2 := mul_le_mul h1 hPA_exp (Real.rpow_nonneg hPA_pos.le _) (by positivity)
        have hpow_A : (1 + A) ^ N.deg * (1 + A) ^ (B0 + 3) = (1 + A) ^ dsep := by
          dsimp only [dsep]; rw [← Real.rpow_natCast, ← Real.rpow_add (by linarith only [hA_pos])]
        have hexp_A : Real.exp (2 * CA * A) * Real.exp ((B0 + 3) / 2 * A) ≤ Real.exp (Dsep * A) := by
          rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; dsimp only [Dsep]; nlinarith only [hA_pos]
        calc N.eval at' * Afn at' * Pstar A ^ (B0 + 3)
            ≤ CN * (1 + A) ^ N.deg * (Afn as * Real.exp (2 * CA * A)) *
                ((4 : ℝ) ^ (B0 + 3) * (1 + A) ^ (B0 + 3) * Real.exp ((B0 + 3) / 2 * A)) := h2
          _ = CN * (4 : ℝ) ^ (B0 + 3) * ((1 + A) ^ N.deg * (1 + A) ^ (B0 + 3)) *
                (Real.exp (2 * CA * A) * Real.exp ((B0 + 3) / 2 * A)) * Afn as := by ring
          _ ≤ CN * (4 : ℝ) ^ (B0 + 3) * (1 + A) ^ dsep * Real.exp (Dsep * A) * Afn as := by
              rw [hpow_A]
              apply mul_le_mul_of_nonneg_right _ hAs_pos.le
              exact mul_le_mul_of_nonneg_left hexp_A (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hprod1 (show 0 ≤ 3 * (Cm1 + 1) * 10 ^ 5 by positivity)
      have hlhs : 3 * (Cm1 + 1) * A0r = 3 * (Cm1 + 1) * 10 ^ 5 * (N.eval at' * Afn at' * Pstar A ^ (B0 + 3)) := by
        dsimp only [A0r]; ring
      have hrhs : 3 * (Cm1 + 1) * 10 ^ 5 * (CN * (4 : ℝ) ^ (B0 + 3) * (1 + A) ^ dsep * Real.exp (Dsep * A) * Afn as) =
          Csep * (1 + A) ^ dsep * Real.exp (Dsep * A) * Afn as := by dsimp only [Csep]; ring
      linarith only [hmul, hlhs, hrhs]
    exact ⟨hr_t_m, hI_as, hx2_le.trans hA0r_final⟩
  -- Measurability of `(Icc s₀ s₁ ×ˢ Ioi 0).indicator (Function.uncurry rFn)` for Track A's `hK_meas`
  have hr_joint_m : Measurable ((Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry rFn)) := by
    have hprof_ind_m : ∀ (g : ℝ → ℝ → ℝ),
        (∀ X ≥ (0 : ℝ), ContinuousOn (Function.uncurry g) (Ici βAs ×ˢ Icc 0 X)) →
        Measurable ((Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (fun p : ℝ × ℝ => g (β p.1) p.2)) := by
      intro g hg_cont
      let fn : ℕ → ℝ × ℝ → ℝ := fun n =>
        (Icc s₀ s₁ ×ˢ Ioc (0 : ℝ) (n + 1 : ℝ)).indicator (fun p => g (β p.1) p.2)
      have hfn_m : ∀ n : ℕ, Measurable (fn n) := by
        intro n
        have hcont_n : ContinuousOn (fun p : ℝ × ℝ => g (β p.1) p.2) (Icc s₀ s₁ ×ˢ Icc 0 (n + 1 : ℝ)) := by
          have hfst : MapsTo Prod.fst (Icc s₀ s₁ ×ˢ Icc (0 : ℝ) (n + 1 : ℝ)) (Icc s₀ s₁) := fun _ hp => hp.1
          have hmap : ContinuousOn (fun p : ℝ × ℝ => (β p.1, p.2)) (Icc s₀ s₁ ×ˢ Icc 0 (n + 1 : ℝ)) :=
            (hpath.2.1.comp continuousOn_fst hfst).prodMk continuousOn_snd
          exact (hg_cont (n + 1 : ℝ) (by positivity)).comp hmap fun p hp => ⟨(hβ_all p.1 hp.1).2.2.2.2.2.2.2.1, hp.2⟩
        have hsub : Icc s₀ s₁ ×ˢ Ioc (0 : ℝ) (n + 1 : ℝ) ⊆ Icc s₀ s₁ ×ˢ Icc 0 (n + 1 : ℝ) :=
          prod_mono Subset.rfl Ioc_subset_Icc_self
        have hms : MeasurableSet (Icc s₀ s₁ ×ˢ Ioc (0 : ℝ) (n + 1 : ℝ)) :=
          measurableSet_Icc.prod measurableSet_Ioc
        have heq_pw : fn n = (Icc s₀ s₁ ×ˢ Ioc (0 : ℝ) (n + 1 : ℝ)).piecewise
            (fun p : ℝ × ℝ => g (β p.1) p.2) (fun _ => 0) := by
          funext p; by_cases hp : p ∈ Icc s₀ s₁ ×ˢ Ioc (0 : ℝ) (n + 1 : ℝ) <;>
            simp only [fn, Set.piecewise, Set.indicator, hp, ↓reduceIte]
        rw [heq_pw]
        exact (hcont_n.mono hsub).measurable_piecewise continuousOn_const hms
      refine measurable_of_tendsto_metrizable hfn_m (tendsto_pi_nhds.mpr fun p => ?_)
      by_cases hp : p ∈ Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)
      · obtain ⟨N, hN⟩ := exists_nat_gt p.2
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
        have hmem : p ∈ Icc s₀ s₁ ×ˢ Ioc (0 : ℝ) (n + 1 : ℝ) := by
          refine ⟨hp.1, hp.2, ?_⟩
          have hN' : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
          linarith only [hN, hN']
        simp only [fn, Set.indicator_of_mem hmem, Set.indicator_of_mem hp]
      · refine tendsto_const_nhds.congr fun n => ?_
        have hnot : p ∉ Icc s₀ s₁ ×ˢ Ioc (0 : ℝ) (n + 1 : ℝ) := fun h => hp ⟨h.1, h.2.1⟩
        simp only [fn, Set.indicator_of_notMem hnot, Set.indicator_of_notMem hp]
    -- Joint continuity of `profF` and `profW` on `Ici βAs ×ˢ Icc 0 X` from `assemblev3_theorem`
    have hAs_all := hAs ν hν
    have hbcf_joint : ∀ (X : ℝ) (hX : 0 ≤ X) (G : ℝ → (Icc (0 : ℝ) X →ᵇ ℝ)),
        ContinuousOn G (Ici βAs) →
        ContinuousOn (fun p : ℝ × ℝ => if hx : p.2 ∈ Icc 0 X then G p.1 ⟨p.2, hx⟩ else 0) (Ici βAs ×ˢ Icc 0 X) := by
      intro X hX G hG p hp
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      have hG_at := Metric.continuousWithinAt_iff.mp (hG p.1 hp.1) (ε / 2) (by linarith only [hε])
      obtain ⟨δ₁, hδ₁, hG₁⟩ := hG_at
      have hGp_at := Metric.continuousWithinAt_iff.mp
        ((G p.1).continuous.continuousWithinAt (s := univ) (x := ⟨p.2, hp.2⟩)) (ε / 2) (by linarith only [hε])
      obtain ⟨δ₂, hδ₂, hGp₂⟩ := hGp_at
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun q hq hd => ?_⟩
      simp only [hp.2, hq.2, ↓reduceDIte]
      have hd1 : dist q.1 p.1 < δ₁ := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hd (min_le_left _ _))
      have hd2 : dist (⟨q.2, hq.2⟩ : Icc (0 : ℝ) X) ⟨p.2, hp.2⟩ < δ₂ :=
        lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hd (min_le_right _ _))
      have h1 : dist (G q.1 ⟨q.2, hq.2⟩) (G p.1 ⟨q.2, hq.2⟩) < ε / 2 :=
        lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist _) (hG₁ hq.1 hd1)
      have h2 : dist (G p.1 ⟨q.2, hq.2⟩) (G p.1 ⟨p.2, hp.2⟩) < ε / 2 := hGp₂ (mem_univ _) hd2
      calc dist (G q.1 ⟨q.2, hq.2⟩) (G p.1 ⟨p.2, hp.2⟩)
          ≤ dist (G q.1 ⟨q.2, hq.2⟩) (G p.1 ⟨q.2, hq.2⟩) + dist (G p.1 ⟨q.2, hq.2⟩) (G p.1 ⟨p.2, hp.2⟩) :=
            dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add h1 h2
        _ = ε := add_halves ε
    have hF_jcont : ∀ X ≥ (0 : ℝ), ContinuousOn (Function.uncurry (profF ν)) (Ici βAs ×ˢ Icc 0 X) := fun X hX => by
      have hC := hbcf_joint X hX (ProfileC1.refFBcfIcc canonK canonK' ν X) (hAs_all.2.2.2.2.2.1 X hX).1.continuousOn
      refine hC.congr fun p hp => ?_
      simp only [Function.uncurry, hp.2, ↓reduceDIte, ProfileC1.refFBcfIcc]
      have hsm_p := (hAs_all.2.2.2.2.2.2.2 p.1 hp.1).2.2.2.2.2.2.1.1.continuousOn.mono
        (Icc_subset_Ici_self : Icc (0 : ℝ) X ⊆ Ici 0)
      simp only [hsm_p, ↓reduceDIte]; exact profF_eq_pc1 hp.2.1
    have hW_jcont : ∀ X ≥ (0 : ℝ), ContinuousOn (Function.uncurry (profW ν)) (Ici βAs ×ˢ Icc 0 X) := fun X hX => by
      have hC := hbcf_joint X hX (ProfileC1.refWBcfIcc canonK canonK' ν X) (hAs_all.2.2.2.2.2.1 X hX).2.continuousOn
      refine hC.congr fun p hp => ?_
      simp only [Function.uncurry, hp.2, ↓reduceDIte, ProfileC1.refWBcfIcc]
      have hsm_p := (hAs_all.2.2.2.2.2.2.2 p.1 hp.1).2.2.2.2.2.2.1.2.continuousOn.mono
        (Icc_subset_Ici_self : Icc (0 : ℝ) X ⊆ Ici 0)
      simp only [hsm_p, ↓reduceDIte]; exact profW_eq_pc1 hp.2.1
    have hE_jcont : ∀ X ≥ (0 : ℝ), ContinuousOn (Function.uncurry (profEvalE ν)) (Ici βAs ×ˢ Icc 0 X) := fun X hX =>
      Real.continuous_exp.comp_continuousOn (hW_jcont X hX)
    have hEm := hprof_ind_m (profEvalE ν) hE_jcont
    have hFm := hprof_ind_m (profF ν) hF_jcont
    have hSset : MeasurableSet (Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)) := measurableSet_Icc.prod measurableSet_Ioi
    have hEs_ind : Measurable ((Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (fun p : ℝ × ℝ => Es p.2)) :=
      ((Real.continuous_exp.comp (hsm ν hν (β s) hβs_all.2.2.2.2.2.2.1).2.2.continuous).comp continuous_snd).measurable.indicator hSset
    have hfs_ind : Measurable ((Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (fun p : ℝ × ℝ => fs p.2)) :=
      ((hsm ν hν (β s) hβs_all.2.2.2.2.2.2.1).2.1.continuous.comp continuous_snd).measurable.indicator hSset
    have hWu_ind : Measurable ((Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry Wu)) :=
      hWu_m.indicator hSset
    have hWv_ind : Measurable ((Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry Wv)) :=
      hWv_m.indicator hSset
    have heq : (Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry rFn) =
        fun p => ((Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (fun q : ℝ × ℝ => profEvalE ν (β q.1) q.2) p -
          (Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (fun q : ℝ × ℝ => Es q.2) p) *
          (Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry Wu) p +
        ((Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (fun q : ℝ × ℝ => profEvalE ν (β q.1) q.2) p *
          (Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (fun q : ℝ × ℝ => profF ν (β q.1) q.2) p -
          (Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (fun q : ℝ × ℝ => Es q.2) p *
          (Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (fun q : ℝ × ℝ => fs q.2) p) *
          (Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry Wv) p := by
      funext p
      by_cases hp : p ∈ Icc s₀ s₁ ×ˢ Ioi (0 : ℝ)
      · simp only [Set.indicator_of_mem hp, Function.uncurry, rFn]
      · simp only [Set.indicator_of_notMem hp, sub_self, mul_zero, add_zero]
    rw [heq]
    exact ((hEm.sub hEs_ind).mul hWu_ind).add (((hEm.mul hFm).sub (hEs_ind.mul hfs_ind)).mul hWv_ind)
  -- Measurability of `integrand` on `Icc s₀ s₁`
  have hint_aemeas : AEStronglyMeasurable integrand (volume.restrict (Icc s₀ s₁)) := by
    have h1 := hK_meas s₀ s₁ s rFn hpath.1 hs hr_joint_m fun t ht => (hr_global t ht).2.1
    have h2 : Continuous fun t : ℝ => |s - t| ^ q * Real.exp (σ * as * |s - t|) := by fun_prop
    exact h2.aestronglyMeasurable.mul h1
  -- Pointwise domination on the SEPARATED set `Sfar := Icc s₀ s₁ ∩ {t | 1 < |refA ν (β t) - as|}`
  have hfar_pt : ∀ t ∈ Icc s₀ s₁, 1 < |refA ν (β t) - as| →
      integrand t ≤ Csep * C_J * Afn as * Ps ^ (-J') *
        (|s - t| ^ q * Real.exp (cKer * as * |s - t|) * Kord (s - t)) := by
    intro t ht hsep
    have hgl := hr_global t ht
    have hord := hK_ord (s - t) (rFn t) hgl.1.aestronglyMeasurable hgl.2.1
    have hat50 : 50000 ≤ refA ν (β t) := (hS ν hν (β t) (hβ_all t ht).2.2.1).1
    have habs := hAbs_J hρ rfl hpath hs ht (by linarith only [has50]) (by linarith only [hat50]) hsep
    have haug_le : Ss.augYNorm C.M (outOf t) ≤
        Kord (s - t) * (Csep * (1 + max as (refA ν (β t))) ^ dsep *
          Real.exp (Dsep * max as (refA ν (β t))) * Afn as) :=
      hord.trans (mul_le_mul_of_nonneg_left hgl.2.2 (hK_nn (s - t)).2)
    have hsig_split : Real.exp (σ * as * |s - t|) =
        Real.exp (cKer * as * |s - t|) * Real.exp (-(cKer / 2 * as * |s - t|)) *
          Real.exp (-(cKer / 4 * as * |s - t|)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [σ]; ring
    have hexp_le1 : Real.exp (-(cKer / 4 * as * |s - t|)) ≤ 1 := by
      have hnn : 0 ≤ cKer * as * |s - t| := mul_nonneg (mul_nonneg hcKer.le has_pos.le) (abs_nonneg (s - t))
      exact Real.exp_le_one_iff.mpr (by linarith only [hnn])
    dsimp only [integrand]
    have h1 : Real.exp (σ * as * |s - t|) ≤
        Real.exp (cKer * as * |s - t|) * Real.exp (-(cKer / 2 * as * |s - t|)) := by
      rw [hsig_split]
      exact mul_le_of_le_one_right (by positivity) hexp_le1
    have hK_fac_nn : 0 ≤ Kord (s - t) * (Csep * (1 + max as (refA ν (β t))) ^ dsep *
        Real.exp (Dsep * max as (refA ν (β t))) * Afn as) :=
      mul_nonneg (hK_nn (s - t)).2 (by positivity)
    calc |s - t| ^ q * Real.exp (σ * as * |s - t|) * Ss.augYNorm C.M (outOf t)
        ≤ |s - t| ^ q * Real.exp (σ * as * |s - t|) *
            (Kord (s - t) * (Csep * (1 + max as (refA ν (β t))) ^ dsep *
              Real.exp (Dsep * max as (refA ν (β t))) * Afn as)) :=
          mul_le_mul_of_nonneg_left haug_le (by positivity)
      _ ≤ |s - t| ^ q * (Real.exp (cKer * as * |s - t|) * Real.exp (-(cKer / 2 * as * |s - t|))) *
            (Kord (s - t) * (Csep * (1 + max as (refA ν (β t))) ^ dsep *
              Real.exp (Dsep * max as (refA ν (β t))) * Afn as)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (pow_nonneg (abs_nonneg _) q)) hK_fac_nn
      _ = Csep * Afn as * (Real.exp (-(cKer / 2 * as * |s - t|)) * (1 + max as (refA ν (β t))) ^ dsep *
            Real.exp (Dsep * max as (refA ν (β t)))) *
            (|s - t| ^ q * Real.exp (cKer * as * |s - t|) * Kord (s - t)) := by ring
      _ ≤ Csep * Afn as * (C_J * Ps ^ (-J')) *
            (|s - t| ^ q * Real.exp (cKer * as * |s - t|) * Kord (s - t)) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) q)
            (Real.exp_pos _).le) (hK_nn (s - t)).2)
          exact mul_le_mul_of_nonneg_left habs (by positivity)
      _ = Csep * C_J * Afn as * Ps ^ (-J') *
            (|s - t| ^ q * Real.exp (cKer * as * |s - t|) * Kord (s - t)) := by ring
  -- Pointwise domination on the NEARBY set `Snear := Icc s₀ s₁ ∩ {t | |refA ν (β t) - as| ≤ 1}`
  have hnear_pt : ∀ t ∈ Icc s₀ s₁, |refA ν (β t) - as| ≤ 1 →
      integrand t ≤ Cnear * NH.eval as * (1 + as) ^ (kN + N.deg) * Afn as * Ps ^ (-pExp ρ) *
        (|s - t| ^ (q + 1) * Real.exp (cKer * as * |s - t|) * Kburn (s - t)) := by
    intro t ht hnear
    set at' := refA ν (β t)
    set Pt := refP ν (β t)
    set Et := profEvalE ν (β t)
    have ht_all := hβ_all t ht
    have hsc_t := hS ν hν (β t) ht_all.2.2.1
    have hat50 : 50000 ≤ at' := hsc_t.1
    have hat_pos : 0 < at' := by linarith only [hat50]
    have hPt_ge100 : 100 ≤ Pt := by linarith only [hsc_t.2.2.2.2.2.1, ht_all.2.2.2.2.2.2.2.2.2.2]
    have hPt_pos : 0 < Pt := by linarith only [hPt_ge100]
    have hAt_pos : 0 < Afn at' := (hpath.2.2.1 t ht).2.2
    have hWu_t_m : Measurable (Wu t) := hWu_m.comp (measurable_const.prodMk measurable_id)
    have hWv_t_m : Measurable (Wv t) := hWv_m.comp (measurable_const.prodMk measurable_id)
    -- Verify hypotheses of `#6 reactbridgev5:near` at `(β s, β t, Wu t, Wv t)`
    have hW_env : ∀ x ≥ (0 : ℝ), √(Wu t x ^ 2 + Wv t x ^ 2) ≤ (N.eval at' * Afn at') * Pt ^ B0 * (1 + x) ^ (m : ℝ) := by
      intro x hx
      have h1 := (hBounds t ht).2 x hx
      have hsq : √(Wu t x ^ 2 + Wv t x ^ 2) ≤ |Wu t x| + |Wv t x| := by
        rw [Real.sqrt_le_left (by positivity)]
        rw [← sq_abs (Wu t x), ← sq_abs (Wv t x)]
        nlinarith only [abs_nonneg (Wu t x), abs_nonneg (Wv t x)]
      rw [Real.rpow_natCast]
      exact hsq.trans h1
    have hBdd_t : BddAbove ((fun x => |Wv t x|) '' stripSet Pt KH) := by
      -- On `stripSet Pt KH`, `x ≤ 2`, so `|Wv t x| ≤ N(at') * Afn(at') * Pt^B0 * 3^m`
      have hst_bd := hst_small ν hν (β t) ht_all.2.2.2.2.2.2.2.2.2.1
      rw [hQst_eval, Real.rpow_neg_one, ← div_eq_mul_inv] at hst_bd
      have hlogPt_le : Real.log Pt ≤ 3 * at' := by
        have h1 := Real.log_le_log hPt_pos hsc_t.2.2.2.2.1
        have hβt_pos : 0 < β t := by linarith only [ht_all.2.2.2.2.2.2.2.2.2.2]
        rw [Real.log_mul (by positivity) hat_pos.ne', Real.log_mul (by norm_num) hβt_pos.ne'] at h1
        have h2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
        have h3 : Real.log at' ≤ at' := (Real.log_le_sub_one_of_pos hat_pos).trans (by linarith only [])
        linarith only [h1, h2, h3, hsc_t.1, hsc_t.2.1]
      refine ⟨N.eval at' * Afn at' * Pt ^ B0 * (3 : ℝ) ^ m, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      have hx2 : x ≤ 2 := by
        have h1 := (abs_le.mp hx.2).2
        unfold etaCoord at h1
        have hnum : KH * Real.log Pt - innerC0 ≤ |innerC0| + 1 + 3 * KH * at' := by
          nlinarith only [hlogPt_le, hKH_pos, neg_abs_le innerC0]
        have hdiv : (KH * Real.log Pt - innerC0) / Pt ≤ 1 / 2 := by
          have hβt_pos : 0 < β t := by linarith only [ht_all.2.2.2.2.2.2.2.2.2.2]
          calc (KH * Real.log Pt - innerC0) / Pt
              ≤ (|innerC0| + 1 + 3 * KH * at') / Pt := div_le_div_of_nonneg_right hnum hPt_pos.le
            _ ≤ (|innerC0| + 1 + 3 * KH * at') / β t :=
                div_le_div_of_nonneg_left (by positivity) hβt_pos hsc_t.2.2.2.2.2.1
            _ ≤ 1 / 2 := hst_bd
        have hxm1 : x - 1 ≤ (KH * Real.log Pt - innerC0) / Pt := (le_div_iff₀' hPt_pos).mpr (by linarith only [h1])
        linarith only [hxm1, hdiv]
      have hW := (hBounds t ht).2 x hx.1
      have hpow3 : (1 + x) ^ m ≤ (3 : ℝ) ^ m := pow_le_pow_left₀ (by linarith only [hx.1]) (by linarith only [hx2]) m
      have hle1 : |Wv t x| ≤ N.eval at' * Afn at' * Pt ^ B0 * (1 + x) ^ m := by
        linarith only [hW, abs_nonneg (Wu t x)]
      exact hle1.trans (mul_le_mul_of_nonneg_left hpow3 (by have := N.eval_nonneg hat_pos.le; positivity))
    -- Integrability of `Wu t^2 * gwHalf at'`, `Wv t^2 * gwHalf at'`, and `(√Et Wu t)^2 * gw at'`
    obtain ⟨Cm_norm, _, hPhys_m⟩ := physical_reserve_norm (m := (m : ℝ)) (Nat.cast_nonneg m)
    have hI_W_half := (hPhys_m (by linarith only [hat50]) hPt_pos hWu_t_m hWv_t_m hW_env).1
    have hIuT_t : IntegrableOn (fun x => Wu t x ^ 2 * gwHalf at' x) (Ioi 0) := by
      have h1 : IntegrableOn (fun x => Wu t x ^ 2 * gw (at' / 2) x) (Ioi 0) := by
        refine Integrable.mono' hI_W_half ((hWu_t_m.pow_const 2).mul (continuous_gw (at' / 2)).measurable).aestronglyMeasurable ?_
        filter_upwards with x
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos _ _).le)]
        exact mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg (Wv t x)]) (gw_pos _ _).le
      exact h1.congr (ae_of_all _ fun x => by dsimp only; rw [gwHalf_eq_gw_half])
    have hIvT_t : IntegrableOn (fun x => Wv t x ^ 2 * gwHalf at' x) (Ioi 0) := by
      have h1 : IntegrableOn (fun x => Wv t x ^ 2 * gw (at' / 2) x) (Ioi 0) := by
        refine Integrable.mono' hI_W_half ((hWv_t_m.pow_const 2).mul (continuous_gw (at' / 2)).measurable).aestronglyMeasurable ?_
        filter_upwards with x
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos _ _).le)]
        exact mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg (Wu t x)]) (gw_pos _ _).le
      exact h1.congr (ae_of_all _ fun x => by dsimp only; rw [gwHalf_eq_gw_half])
    have hIuE_t : IntegrableOn (fun x => (√(Et x) * Wu t x) ^ 2 * gw at' x) (Ioi 0) := by
      have hEt_cont : Continuous Et :=
        Real.continuous_exp.comp (hsm ν hν (β t) ht_all.2.2.2.2.2.2.1).2.2.continuous
      have hEt_bd : ∀ x ≥ (0 : ℝ), Et x ≤ 10 ^ 4 * Pt ^ 2 := by
        intro x hx
        have hth := hTh (β t) ht_all.2.2.2.2.1 ν hν
        unfold Et profEvalE profW; rw [abs_of_nonneg hx]
        rcases le_total x 1 with hx1 | hx1
        · have h1 : Real.exp (asmW canonK canonK' (β t) ν (mZero canonK canonK' (β t) ν) x) ≤
              10 ^ 4 * Pt ^ 2 * Real.exp (-depth at' 1 x) := (hth.2.1 x ⟨hx, hx1⟩).2
          have hd_nn : 0 ≤ depth at' 1 x := by
            rw [depth_one_eq_integral]
            exact intervalIntegral.integral_nonneg hx1 fun y hy => by
              rw [thermalV_eq_Wd]; exact Wd_nonneg hat_pos.le (hx.trans hy.1)
          have he1 : Real.exp (-depth at' 1 x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hd_nn])
          exact h1.trans (by nlinarith only [he1, sq_nonneg Pt])
        · have h1 : Real.exp (asmW canonK canonK' (β t) ν (mZero canonK canonK' (β t) ν) x) ≤
              24 * Pt ^ 2 / (1 + x) ^ 2 := (hth.2.2 x hx1).2
          have h2 : 24 * Pt ^ 2 / (1 + x) ^ 2 ≤ 24 * Pt ^ 2 :=
            div_le_self (by positivity) (one_le_pow₀ (by linarith only [hx]))
          linarith only [h1, h2, sq_nonneg Pt]
      refine Integrable.mono' (hIuT_t.const_mul (10 ^ 4 * Pt ^ 2))
        (((hEt_cont.sqrt.measurable.mul hWu_t_m).pow_const 2).mul (continuous_gw at').measurable).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hEt_pos : 0 < Et x := Real.exp_pos _
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos _ _).le), mul_pow, Real.sq_sqrt hEt_pos.le]
      have hgw_le : gw at' x ≤ gwHalf at' x := by
        rw [gwHalf_eq_gw_half]; unfold gw; apply Real.exp_le_exp.mpr; nlinarith only [hat_pos, sq_nonneg x]
      calc Et x * Wu t x ^ 2 * gw at' x
          ≤ (10 ^ 4 * Pt ^ 2) * Wu t x ^ 2 * gwHalf at' x :=
            mul_le_mul (mul_le_mul_of_nonneg_right (hEt_bd x hx.le) (sq_nonneg _)) hgw_le (gw_pos _ _).le (by positivity)
        _ = 10 ^ 4 * Pt ^ 2 * (Wu t x ^ 2 * gwHalf at' x) := by ring
    -- Apply `#6 reactbridgev5:near`!
    obtain ⟨hHts_int, hHts_bd⟩ := hNear (β s) (β t) hβs_all.2.1 ht_all.2.1 (by rwa [abs_sub_comm])
      (Wu t) (Wv t) hWu_t_m.aestronglyMeasurable hWv_t_m.aestronglyMeasurable hBdd_t hIuE_t hIuT_t hIvT_t
    -- Bound `reactBridgeZ ν (β t) H KH (Wu t) (Wv t) ≤ (1 + Cm) * N.eval at' * Afn at'` via `physical_reserve`
    have hZ_bd : reactBridgeZ ν (β t) H KH (Wu t) (Wv t) ≤ (1 + Cm) * N.eval at' * Afn at' := by
      have hsup_eq : (⨆ x ∈ {x : ℝ | 0 ≤ x ∧ |innerC0 + Pt * (x - 1)| ≤ KH * Real.log Pt}, |Wv t x|) =
          sSup ((fun x => |Wv t x|) '' stripSet Pt KH) :=
        iSup_mem_eq_sSup_image_nonneg (fun _ _ => abs_nonneg _) hBdd_t
      have hxE_eq : √(∫ x in Ioi 0, Et x * Wu t x ^ 2 * gw at' x) = xNorm at' (fun x => √(Et x) * Wu t x) := by
        unfold xNorm; congr 1
        exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by
          have hEt_pos : 0 < Et x := Real.exp_pos _
          rw [mul_pow, Real.sq_sqrt hEt_pos.le]
      have hres := hPhys (H := H) (K := KH) (c₀ := innerC0) (a := at') (P := Pt)
        (A₀ := N.eval at' * Afn at') (A₁ := N.eval at' * Afn at') (B₀ := B0) (E := Et)
        (by linarith only [hat50]) hPt_pos hWu_t_m hWv_t_m hW_env (by
          rw [hsup_eq, hxE_eq]; exact (hBounds t ht).1)
      have hZ_eq : reactBridgeZ ν (β t) H KH (Wu t) (Wv t) =
          reserveZ H KH innerC0 at' Pt Et (Wu t) (Wv t) := by
        unfold reactBridgeZ reserveZ
        dsimp only
        have hTilde_sum : xTildeNorm at' (Wu t) ^ 2 + xTildeNorm at' (Wv t) ^ 2 =
            ∫ x in Ioi 0, (Wu t x ^ 2 + Wv t x ^ 2) * gw (at' / 2) x := by
          have hnn1 : 0 ≤ ∫ x in Ioi 0, Wu t x ^ 2 * gwHalf at' x :=
            setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
          have hnn2 : 0 ≤ ∫ x in Ioi 0, Wv t x ^ 2 * gwHalf at' x :=
            setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
          unfold xTildeNorm
          rw [Real.sq_sqrt hnn1, Real.sq_sqrt hnn2]
          have h1 : (∫ x in Ioi 0, Wu t x ^ 2 * gwHalf at' x) = ∫ x in Ioi 0, Wu t x ^ 2 * gw (at' / 2) x :=
            setIntegral_congr_fun measurableSet_Ioi fun x _ => by rw [gwHalf_eq_gw_half]
          have h2 : (∫ x in Ioi 0, Wv t x ^ 2 * gwHalf at' x) = ∫ x in Ioi 0, Wv t x ^ 2 * gw (at' / 2) x :=
            setIntegral_congr_fun measurableSet_Ioi fun x _ => by rw [gwHalf_eq_gw_half]
          rw [h1, h2, ← integral_add (hIuT_t.congr (ae_of_all _ fun x => by dsimp only; rw [gwHalf_eq_gw_half]))
            (hIvT_t.congr (ae_of_all _ fun x => by dsimp only; rw [gwHalf_eq_gw_half]))]
          exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
        change (sSup ((fun x => |Wv t x|) '' stripSet Pt KH) + xNorm at' (fun x => √(Et x) * Wu t x)) +
            Pt ^ (-H) * √(xTildeNorm at' (Wu t) ^ 2 + xTildeNorm at' (Wv t) ^ 2) = _
        rw [← hsup_eq, ← hxE_eq, hTilde_sum]
      rw [hZ_eq]
      have hPBH : Pt ^ (B0 - H) ≤ 1 := by
        rw [show B0 - H = -1 by dsimp only [H]; ring, Real.rpow_neg_one]
        exact inv_le_one_of_one_le₀ (by linarith only [hPt_ge100])
      have hN_nn := N.eval_nonneg hat_pos.le
      have hmul : Cm * (N.eval at' * Afn at') * Pt ^ (B0 - H) ≤ Cm * (N.eval at' * Afn at') := by
        have := mul_le_mul_of_nonneg_left hPBH (show 0 ≤ Cm * (N.eval at' * Afn at') by positivity)
        linarith only [this]
      linarith only [hres, hmul]
    -- Bound `δ = |log (β t) - log (β s)| ≤ Cvel * (1 + as)^kN * Ps^{-p} * |s - t|`
    set δ := |Real.log (β t) - Real.log (β s)|
    have hδ_bd : δ ≤ Cvel * (1 + as) ^ kN * Ps ^ (-pExp ρ) * |s - t| := by
      have hlip := ((hLipA ν hν).2 (β s) (β t) hβs_all.2.2.2.1 ht_all.2.2.2.1).1
      have hna := slowPath_near_a_diff hρ hk hpath hs ht (by linarith only [has50]) (by linarith only [hat50]) hnear
      have hak : as ^ k ≤ (1 + as) ^ kN := by
        calc as ^ k ≤ (1 + as) ^ k := Real.rpow_le_rpow has_pos.le (by linarith only []) hk
          _ ≤ (1 + as) ^ (kN : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [has_pos]) hk_le_kN
          _ = (1 + as) ^ kN := Real.rpow_natCast _ _
      have h1 : δ ≤ (10 / 19 : ℝ) * |at' - as| := by linarith only [hlip]
      have h2 : (10 / 19 : ℝ) * |at' - as| ≤ Cvel * as ^ k * Ps ^ (-pExp ρ) * |s - t| := by
        have := mul_le_mul_of_nonneg_left hna (by norm_num : (0 : ℝ) ≤ 10 / 19)
        dsimp only [Cvel]; linarith only [this]
      calc δ ≤ Cvel * as ^ k * Ps ^ (-pExp ρ) * |s - t| := h1.trans h2
        _ ≤ Cvel * (1 + as) ^ kN * Ps ^ (-pExp ρ) * |s - t| := by
            apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
            apply mul_le_mul_of_nonneg_right _ (Real.rpow_pos_of_pos hPs_pos _).le
            exact mul_le_mul_of_nonneg_left hak hCvel_pos.le
    -- Absorb `exp (NH.eval as * Ps * δ) ≤ exp ((cKer / 4) * as * |s - t|)` via `hexp_small`!
    have hexp_abs : NH.eval as * Ps * δ ≤ (cKer / 4) * as * |s - t| := by
      have h1 := hexp_small ν hν (β s) hβs_all.2.2.2.2.2.2.2.2.1
      rw [hQexp_eval] at h1
      have hPs_1mp : Ps ^ (1 - pExp ρ) ≤ (β s) ^ (-(pExp ρ - 1)) := by
        rw [show -(pExp ρ - 1) = 1 - pExp ρ by ring]
        exact Real.rpow_le_rpow_of_nonpos (by linarith only [hβs_all.2.2.2.2.2.2.2.2.2.2])
          hsc_s.2.2.2.2.2.1 (by linarith only [hp1])
      have hPmul : Ps * Ps ^ (-pExp ρ) = Ps ^ (1 - pExp ρ) := by
        rw [← Real.rpow_one_add' hPs_pos.le (by linarith only [hp1] : (1 : ℝ) + -pExp ρ ≠ 0),
          show (1 : ℝ) + -pExp ρ = 1 - pExp ρ by ring]
      have hNH_nn := NH.eval_nonneg has_pos.le
      calc NH.eval as * Ps * δ
          ≤ NH.eval as * Ps * (Cvel * (1 + as) ^ kN * Ps ^ (-pExp ρ) * |s - t|) :=
            mul_le_mul_of_nonneg_left hδ_bd (by positivity)
        _ = (NH.eval as * (Cvel * (1 + as) ^ kN) * (Ps * Ps ^ (-pExp ρ))) * |s - t| := by ring
        _ = (NH.eval as * (Cvel * (1 + as) ^ kN) * Ps ^ (1 - pExp ρ)) * |s - t| := by rw [hPmul]
        _ ≤ (NH.eval as * (Cvel * (1 + as) ^ kN) * (β s) ^ (-(pExp ρ - 1))) * |s - t| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPs_1mp (by positivity)) (abs_nonneg _)
        _ ≤ (cKer / 4) * |s - t| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        _ ≤ (cKer / 4) * as * |s - t| := by
            have := mul_le_mul_of_nonneg_left (by linarith only [has50] : (1 : ℝ) ≤ as)
              (mul_nonneg (show 0 ≤ cKer / 4 by positivity) (abs_nonneg (s - t)))
            linarith only [this]
    -- Nearby `N(at') * Afn(at') ≤ CN * 2^{N.deg} * (1 + as)^{N.deg} * exp CA * Afn as`
    have hNA_near : N.eval at' * Afn at' ≤ CN * (2 : ℝ) ^ N.deg * (1 + as) ^ N.deg * Real.exp CA * Afn as := by
      have hAfn1 : Afn at' ≤ Afn as * Real.exp CA := by
        have h1 := slowPath_Afn_ratio hpath.2.2.2.2.1 hpath.2.2.2.2.2 (by linarith only [has50]) (by linarith only [hat50])
        exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [hCA, hnear])) hAs_pos.le)
      have hN1 : N.eval at' ≤ CN * (2 : ℝ) ^ N.deg * (1 + as) ^ N.deg := by
        have h1 : N.eval at' ≤ CN * (1 + at') ^ N.deg := hN_le at' hat_pos.le
        have h1at : 1 + at' ≤ 2 * (1 + as) := by linarith only [(abs_le.mp hnear).2, has_pos]
        have h2 : (1 + at') ^ N.deg ≤ (2 * (1 + as)) ^ N.deg := pow_le_pow_left₀ (by linarith only [hat_pos]) h1at _
        rw [mul_pow] at h2
        calc N.eval at' ≤ CN * (1 + at') ^ N.deg := h1
          _ ≤ CN * ((2 : ℝ) ^ N.deg * (1 + as) ^ N.deg) := mul_le_mul_of_nonneg_left h2 hCN_pos.le
          _ = CN * (2 : ℝ) ^ N.deg * (1 + as) ^ N.deg := by ring
      have hmul := mul_le_mul hN1 hAfn1 hAt_pos.le (by positivity)
      linarith only [hmul]
    -- Apply burning kernel bound `hK_burn` and assemble
    have hgl := hr_global t ht
    have hburn := hK_burn (s - t) (rFn t) hgl.1.aestronglyMeasurable hHts_int
    have hNH_nn := NH.eval_nonneg has_pos.le
    have hZ_nn : 0 ≤ reactBridgeZ ν (β t) H KH (Wu t) (Wv t) := by
      unfold reactBridgeZ
      have h1 : 0 ≤ sSup ((fun x => |Wv t x|) '' stripSet Pt KH) :=
        Real.sSup_nonneg fun _ ⟨_, _, hx⟩ => hx ▸ abs_nonneg _
      have h2 := xNorm_nonneg at' (fun x => √(Et x) * Wu t x)
      have h3 : 0 ≤ Pt ^ (-H) * √(xTildeNorm at' (Wu t) ^ 2 + xTildeNorm at' (Wv t) ^ 2) :=
        mul_nonneg (Real.rpow_pos_of_pos hPt_pos _).le (Real.sqrt_nonneg _)
      linarith only [h1, h2, h3]
    have hx_Hts_le : xNorm as (fun x => (√(Es x))⁻¹ * rFn t x) ≤
        Cnear * NH.eval as * (1 + as) ^ (kN + N.deg) * Afn as * Ps ^ (-pExp ρ) *
          |s - t| * Real.exp ((cKer / 4) * as * |s - t|) := by
      have hexp_le : Real.exp (NH.eval as * Ps * δ) ≤ Real.exp ((cKer / 4) * as * |s - t|) :=
        Real.exp_le_exp.mpr hexp_abs
      have hZ_tot : reactBridgeZ ν (β t) H KH (Wu t) (Wv t) ≤
          (1 + Cm) * (CN * (2 : ℝ) ^ N.deg * (1 + as) ^ N.deg * Real.exp CA * Afn as) := by
        have h1 := mul_le_mul_of_nonneg_left hNA_near (by linarith only [hCm_nn] : 0 ≤ 1 + Cm)
        linarith only [hZ_bd, h1]
      calc xNorm as (fun x => (√(Es x))⁻¹ * rFn t x)
          ≤ NH.eval as * δ * Real.exp (NH.eval as * Ps * δ) * reactBridgeZ ν (β t) H KH (Wu t) (Wv t) := hHts_bd
        _ ≤ NH.eval as * (Cvel * (1 + as) ^ kN * Ps ^ (-pExp ρ) * |s - t|) *
              Real.exp ((cKer / 4) * as * |s - t|) *
              ((1 + Cm) * (CN * (2 : ℝ) ^ N.deg * (1 + as) ^ N.deg * Real.exp CA * Afn as)) := by
            have h1 := mul_le_mul_of_nonneg_left hδ_bd hNH_nn
            have h2 := mul_le_mul h1 hexp_le (Real.exp_pos _).le (by positivity)
            exact mul_le_mul h2 hZ_tot hZ_nn (by positivity)
        _ = Cnear * NH.eval as * ((1 + as) ^ kN * (1 + as) ^ N.deg) * Afn as * Ps ^ (-pExp ρ) *
              |s - t| * Real.exp ((cKer / 4) * as * |s - t|) := by dsimp only [Cnear]; ring
        _ = Cnear * NH.eval as * (1 + as) ^ (kN + N.deg) * Afn as * Ps ^ (-pExp ρ) *
              |s - t| * Real.exp ((cKer / 4) * as * |s - t|) := by rw [← pow_add]
    have haug_le : Ss.augYNorm C.M (outOf t) ≤
        Kburn (s - t) * (Cnear * NH.eval as * (1 + as) ^ (kN + N.deg) * Afn as * Ps ^ (-pExp ρ) *
          |s - t| * Real.exp ((cKer / 4) * as * |s - t|)) :=
      hburn.trans (mul_le_mul_of_nonneg_left hx_Hts_le (hK_nn (s - t)).1)
    have hexp_comb : Real.exp (σ * as * |s - t|) * Real.exp ((cKer / 4) * as * |s - t|) ≤
        Real.exp (cKer * as * |s - t|) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have hnn : 0 ≤ cKer * as * |s - t| := mul_nonneg (mul_nonneg hcKer.le has_pos.le) (abs_nonneg (s - t))
      dsimp only [σ]; linarith only [hnn]
    dsimp only [integrand]
    calc |s - t| ^ q * Real.exp (σ * as * |s - t|) * Ss.augYNorm C.M (outOf t)
        ≤ |s - t| ^ q * Real.exp (σ * as * |s - t|) *
            (Kburn (s - t) * (Cnear * NH.eval as * (1 + as) ^ (kN + N.deg) * Afn as * Ps ^ (-pExp ρ) *
              |s - t| * Real.exp ((cKer / 4) * as * |s - t|))) :=
          mul_le_mul_of_nonneg_left haug_le (by positivity)
      _ = Cnear * NH.eval as * (1 + as) ^ (kN + N.deg) * Afn as * Ps ^ (-pExp ρ) *
            ((|s - t| ^ q * |s - t|) * (Real.exp (σ * as * |s - t|) * Real.exp ((cKer / 4) * as * |s - t|)) *
              Kburn (s - t)) := by ring
      _ ≤ Cnear * NH.eval as * (1 + as) ^ (kN + N.deg) * Afn as * Ps ^ (-pExp ρ) *
            (|s - t| ^ (q + 1) * Real.exp (cKer * as * |s - t|) * Kburn (s - t)) := by
          rw [pow_succ]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ (hK_nn (s - t)).1
          exact mul_le_mul_of_nonneg_left hexp_comb (by positivity)
  -- Wait: fix `hfar_pt`'s `haug_nn` (we don't need `0 ≤ augYNorm` — apply `haug_le` FIRST!)
  -- Change-of-variable integration of the burning & ordinary envelopes
  set C_near_tot : ℝ := Cnear * NH.eval as * (1 + as) ^ (kN + N.deg) * Afn as * Ps ^ (-pExp ρ)
  set C_far_tot : ℝ := Csep * C_J * Afn as * Ps ^ (-J')
  have hC_near_nn : 0 ≤ C_near_tot := by have := NH.eval_nonneg has_pos.le; positivity
  have hC_far_nn : 0 ≤ C_far_tot := by positivity
  let domNear : ℝ → ℝ := fun t => C_near_tot * (|s - t| ^ (q + 1) * Real.exp (cKer * as * |s - t|) * Kburn (s - t))
  let domFar : ℝ → ℝ := fun t => C_far_tot * (|s - t| ^ q * Real.exp (cKer * as * |s - t|) * Kord (s - t))
  have hdomNear_int : Integrable domNear := by
    have h1 := ((hM_burn (q + 1)).1.comp_sub_left s).const_mul C_near_tot
    exact h1
  have hdomFar_int : Integrable domFar := by
    have h1 := ((hM_ord q).1.comp_sub_left s).const_mul C_far_tot
    exact h1
  have hdomNear_nn : ∀ t, 0 ≤ domNear t := fun t =>
    mul_nonneg hC_near_nn (mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le) (hK_nn _).1)
  have hdomFar_nn : ∀ t, 0 ≤ domFar t := fun t =>
    mul_nonneg hC_far_nn (mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le) (hK_nn _).2)
  have hint_nn : ∀ t, 0 ≤ integrand t := fun t => by
    dsimp only [integrand]
    apply mul_nonneg (by positivity)
    unfold FiveModeData.augYNorm R10.y0C2Norm R10.y0Norm
    refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) (norm_nonneg _)) (norm_nonneg _)
    · exact Real.sSup_nonneg fun _ ⟨_, _, hx⟩ => hx ▸ le_max_of_le_left (norm_nonneg _)
    · exact mul_nonneg (Real.rpow_nonneg has_pos.le _) (norm_nonneg _)
  have hint_dom_all : ∀ t ∈ Icc s₀ s₁, integrand t ≤ domNear t + domFar t := fun t ht => by
    rcases le_or_gt |refA ν (β t) - as| 1 with hle | hgt
    · linarith only [hnear_pt t ht hle, hdomFar_nn t]
    · linarith only [hfar_pt t ht hgt, hdomNear_nn t]
  have hint_int : IntegrableOn integrand (Icc s₀ s₁) := by
    refine Integrable.mono' (hdomNear_int.add hdomFar_int).integrableOn hint_aemeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_of_nonneg (hint_nn t)]
    exact hint_dom_all t ht
  -- Evaluate upper bounds on `∫ domNear` and `∫ domFar` via `integral_sub_left_eq_self`
  have hI_near_bd : ∫ t, domNear t ≤ Cnear * NH.eval as * (1 + as) ^ (kN + N.deg) *
      (Nburn (q + 1)).eval as * Afn as / (Ps ^ pExp ρ * as ^ (q + 1)) := by
    dsimp only [domNear]
    rw [integral_const_mul, MeasureTheory.integral_sub_left_eq_self
      (fun T => |T| ^ (q + 1) * Real.exp (cKer * as * |T|) * Kburn T) volume s]
    have h1 := mul_le_mul_of_nonneg_left (hM_burn (q + 1)).2 hC_near_nn
    have hrew : C_near_tot * ((Nburn (q + 1)).eval as / as ^ (q + 1)) =
        Cnear * NH.eval as * (1 + as) ^ (kN + N.deg) *
          (Nburn (q + 1)).eval as * Afn as / (Ps ^ pExp ρ * as ^ (q + 1)) := by
      dsimp only [C_near_tot]
      rw [Real.rpow_neg hPs_pos.le]; ring
    linarith only [h1, hrew]
  have hI_far_bd : ∫ t, domFar t ≤ NqJ.eval as * Afn as / (Ps ^ (J' - 1) * as ^ q) := by
    dsimp only [domFar]
    rw [integral_const_mul, MeasureTheory.integral_sub_left_eq_self
      (fun T => |T| ^ q * Real.exp (cKer * as * |T|) * Kord T) volume s]
    have h1 := mul_le_mul_of_nonneg_left (hM_ord q).2 hC_far_nn
    have hPsub : Ps ^ (-J') * Ps = (Ps ^ (J' - 1))⁻¹ := by
      rw [← Real.rpow_neg hPs_pos.le, show -(J' - 1) = -J' + 1 by ring, Real.rpow_add_one hPs_pos.ne']
    have hrew : C_far_tot * ((Nord q).eval as * Ps / as ^ q) =
        NqJ.eval as * Afn as / (Ps ^ (J' - 1) * as ^ q) := by
      rw [hNqJ_eval]; dsimp only [C_far_tot]
      calc Csep * C_J * Afn as * Ps ^ (-J') * ((Nord q).eval as * Ps / as ^ q)
          = Csep * C_J * (Nord q).eval as * Afn as * (Ps ^ (-J') * Ps) / as ^ q := by ring
        _ = Csep * C_J * (Nord q).eval as * Afn as * (Ps ^ (J' - 1))⁻¹ / as ^ q := by rw [hPsub]
        _ = Csep * C_J * (Nord q).eval as * Afn as / (Ps ^ (J' - 1) * as ^ q) := by
            rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc]
    linarith only [h1, hrew]
  -- Separated-pair integral bound
  have hfar_set_meas : MeasurableSet (Icc s₀ s₁ ∩ {t | 1 < |refA ν (β t) - as|}) := by
    have hcont_a : ContinuousOn (fun t => |refA ν (β t) - as|) (Icc s₀ s₁) := by
      have h1 : ContinuousOn (fun t => refA ν (β t)) (Icc s₀ s₁) :=
        fun t ht => (hS ν hν (β t) (hβ_all t ht).2.2.1).2.2.2.2.2.2.2.2.1.continuousAt.continuousWithinAt.comp
          (hpath.2.1 t ht) (fun _ _ => mem_univ _)
      exact (h1.sub continuousOn_const).abs
    let g : ℝ → ℝ := (Icc s₀ s₁).piecewise (fun t => |refA ν (β t) - as|) (fun _ => 0)
    have hg_m : Measurable g := hcont_a.measurable_piecewise continuousOn_const measurableSet_Icc
    have heq : Icc s₀ s₁ ∩ {t | 1 < |refA ν (β t) - as|} = Icc s₀ s₁ ∩ g ⁻¹' Ioi 1 := by
      ext t; simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Ioi, g]
      exact ⟨fun ⟨ht, h1⟩ => ⟨ht, by simpa [Set.piecewise, ht] using h1⟩,
        fun ⟨ht, h1⟩ => ⟨ht, by simpa [Set.piecewise, ht] using h1⟩⟩
    rw [heq]; exact measurableSet_Icc.inter (hg_m measurableSet_Ioi)
  have hfar_bd : (∫ t in Icc s₀ s₁ ∩ {t | 1 < |refA ν (β t) - as|}, integrand t) ≤
      NqJ.eval as * Afn as / (Ps ^ J * as ^ q) := by
    have h1 : (∫ t in Icc s₀ s₁ ∩ {t | 1 < |refA ν (β t) - as|}, integrand t) ≤
        ∫ t in Icc s₀ s₁ ∩ {t | 1 < |refA ν (β t) - as|}, domFar t :=
      setIntegral_mono_on (hint_int.mono_set inter_subset_left) hdomFar_int.integrableOn
        hfar_set_meas fun t ht => hfar_pt t ht.1 ht.2
    have h2 : (∫ t in Icc s₀ s₁ ∩ {t | 1 < |refA ν (β t) - as|}, domFar t) ≤ ∫ t, domFar t :=
      setIntegral_le_integral hdomFar_int (ae_of_all _ hdomFar_nn)
    have hPJ : Ps ^ J ≤ Ps ^ (J' - 1) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hPs_ge100]) (by dsimp only [J']; linarith only [le_max_left (J + 1) (pExp ρ + 2)])
    have hdiv : NqJ.eval as * Afn as / (Ps ^ (J' - 1) * as ^ q) ≤
        NqJ.eval as * Afn as / (Ps ^ J * as ^ q) :=
      div_le_div_of_nonneg_left (mul_nonneg (NqJ.eval_nonneg has_pos.le) hAs_pos.le) (by positivity)
        (mul_le_mul_of_nonneg_right hPJ (pow_nonneg has_pos.le q))
    exact (h1.trans h2).trans (hI_far_bd.trans hdiv)
  -- Total integral bound
  have htot_bd : (∫ t in Icc s₀ s₁, integrand t) ≤ Nq.eval as * Afn as / (Ps ^ pExp ρ * as ^ (q + 1)) := by
    have h1 : (∫ t in Icc s₀ s₁, integrand t) ≤ ∫ t in Icc s₀ s₁, (domNear t + domFar t) :=
      setIntegral_mono_on hint_int (hdomNear_int.add hdomFar_int).integrableOn measurableSet_Icc hint_dom_all
    have h2 : (∫ t in Icc s₀ s₁, (domNear t + domFar t)) ≤ ∫ t, (domNear t + domFar t) :=
      setIntegral_le_integral (hdomNear_int.add hdomFar_int) (ae_of_all _ fun t => add_nonneg (hdomNear_nn t) (hdomFar_nn t))
    rw [integral_add hdomNear_int hdomFar_int] at h2
    have hP_far : Ps ^ pExp ρ * as ^ (q + 1) ≤ Ps ^ (J' - 1) * as ^ q := by
      have has_le_Ps : as ≤ Ps := hsc_s.2.2.2.2.2.2.1
      have hJ'_p1 : pExp ρ + 1 ≤ J' - 1 := by
        dsimp only [J']; linarith only [le_max_right (J + 1) (pExp ρ + 2)]
      have hP1 : Ps ^ pExp ρ * Ps ≤ Ps ^ (J' - 1) := by
        rw [← Real.rpow_add_one hPs_pos.ne']
        exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hPs_ge100]) hJ'_p1
      rw [pow_succ]
      have hmul : Ps ^ pExp ρ * (as ^ q * as) ≤ (Ps ^ pExp ρ * Ps) * as ^ q := by
        have h := mul_le_mul_of_nonneg_left has_le_Ps
          (mul_nonneg (Real.rpow_pos_of_pos hPs_pos (pExp ρ)).le (pow_nonneg has_pos.le q))
        linarith only [h]
      exact hmul.trans (mul_le_mul_of_nonneg_right hP1 (pow_nonneg has_pos.le q))
    have hfar_div : NqJ.eval as * Afn as / (Ps ^ (J' - 1) * as ^ q) ≤
        NqJ.eval as * Afn as / (Ps ^ pExp ρ * as ^ (q + 1)) :=
      div_le_div_of_nonneg_left (mul_nonneg (NqJ.eval_nonneg has_pos.le) hAs_pos.le) (by positivity) hP_far
    have hsum_eq : Cnear * NH.eval as * (1 + as) ^ (kN + N.deg) * (Nburn (q + 1)).eval as * Afn as /
          (Ps ^ pExp ρ * as ^ (q + 1)) +
        NqJ.eval as * Afn as / (Ps ^ pExp ρ * as ^ (q + 1)) =
        Nq.eval as * Afn as / (Ps ^ pExp ρ * as ^ (q + 1)) := by
      rw [hNq_eval]; ring
    linarith only [h1, h2, hI_near_bd, hI_far_bd, hfar_div, hsum_eq]
  exact ⟨hint_int, htot_bd, hfar_bd⟩

/-- **Proof of `#7 reactbridgev5:convolution` (`reactbridgev5_convolution_statement''`, `k = 2`).** -/
theorem reactbridgev5_convolution_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData)
    (hKer : Need.allpairv4_burning_kernel PF C) :
    reactbridgev5_convolution_statement'' PF ρ C := by
  intro hρ Cv CA B0 m N hCv hCA hB0
  obtain ⟨K, σ, βstar, hK, hσ, hβ, hgen⟩ :=
    reactbridgev5_convolution_gen_of PF ρ C hKer hρ 2 Cv CA B0 m N (by norm_num) hCv hCA hB0
  refine ⟨K, σ, βstar, hK, hσ, hβ, fun q J hJ => ?_⟩
  obtain ⟨Nq, NqJ, hspec⟩ := hgen q J hJ
  exact ⟨Nq, NqJ, fun s₀ s₁ β Afn Wu Wv hβ_ge hpath => hspec s₀ s₁ β Afn Wu Wv hβ_ge (IsSlowPathOn.toPow2 hpath)⟩

end ThermoBlowup.Dyn.V

