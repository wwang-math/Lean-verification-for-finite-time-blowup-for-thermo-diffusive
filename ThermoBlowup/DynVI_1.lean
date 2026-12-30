/-
Copyright (c) 2026. All rights reserved.

# Track EVI (Part 1): Lemma `cutresv6:identity` (#19) and Corollary `filteredprepv6:nearby` (#17)

This file proves the two zero-dependency Part VI results in namespace `ThermoBlowup.Dyn.VI`:
1. `cutresv6_identity_proved : cutresv6_identity_statement' ν ρ R χ`
   (Lemma `cutresv6:identity`, paper line 24913), directly from `ChartCtx`,
   `coldtraj_raw_of_chartCtx`, `steady_profile_family`, `steady_even`,
   `flux_f_param_deriv`, and `flux_w_param_deriv`.
2. `filteredprepv6_nearby_proved : filteredprepv6_nearby_statement' ν C`
   (Corollary `filteredprepv6:nearby`, paper line 24782), directly from
   `PreparedTransfer.prepared_transfer_of_prepared` and the exact derivative
   `hasDerivAt_Pstar` (which shows `|a_s - a_t| ≤ 1 → P_s / P_t ≤ 2`, matching
   `C.Kout = 8 (C.Kin + |c₀| + 1) = 4 · 2 · (C.Kin + |c₀| + 1)`).
-/
import ThermoBlowup.DynStmtR3
import ThermoBlowup.PreparedTransfer
import ThermoBlowup.CutResidual
import ThermoBlowup.ReserveFamily

open Real Set Filter Topology MeasureTheory
open scoped ContDiff

namespace ThermoBlowup.Dyn.VI

/-! ### Part 0: Elementary `PosPoly` envelope helpers -/

lemma PosPoly.eval_le_sum_mul_oneAddPow (p : PosPoly) {a : ℝ} (ha : 0 ≤ a) :
    p.eval a ≤ (∑ k ∈ Finset.range (p.deg + 1), p.coeff k) * (1 + a) ^ (p.deg : ℝ) := by
  unfold PosPoly.eval
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk_le : k ≤ p.deg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have ha1 : 1 ≤ 1 + a := by linarith
  have h1 : a ^ k ≤ (1 + a) ^ k := pow_le_pow_left₀ ha (by linarith) k
  have h2 : (1 + a) ^ k ≤ (1 + a) ^ p.deg := pow_le_pow_right₀ ha1 hk_le
  rw [Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_left (h1.trans h2) (p.nonneg k)

lemma oneAddPow_rpow_le_posPoly (C m : ℝ) (hC : 0 ≤ C) (_hm : 0 ≤ m) :
    ∃ P : PosPoly, ∀ a : ℝ, 0 ≤ a → C * (1 + a) ^ m ≤ P.eval a := by
  let k : ℕ := Nat.ceil m
  refine ⟨PosPoly.oneAddPow (C + 1) (by linarith) k, fun a ha => ?_⟩
  rw [PosPoly.eval_oneAddPow]
  have ha1 : 1 ≤ 1 + a := by linarith
  have hm_le : m ≤ (k : ℝ) := Nat.le_ceil m
  have hpow : (1 + a) ^ m ≤ (1 + a) ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le ha1 hm_le
  rw [Real.rpow_natCast] at hpow
  exact mul_le_mul (by linarith) hpow (Real.rpow_nonneg (by linarith) m) (by linarith)

/-! ### Part 1: Lemma `cutresv6:identity` (#19) -/

/-- The even/odd extensions of a `SteadyProfile` satisfy the pointwise family identity
`𝓛_β F_a = 2 a F_a + 2 μ F_0` and `C²` regularity at every `x : ℝ`. -/
lemma refFa_linOpPt_eq {ν β : ℝ} (hν : 0 < ν)
    (hS : SteadyProfile (refA ν β) (refMu ν β) ν
      (asmF canonK canonK' β ν (mZero canonK canonK' β ν))
      (asmF' canonK canonK' β ν (mZero canonK canonK' β ν))
      (asmW canonK canonK' β ν (mZero canonK canonK' β ν))
      (asmW' canonK canonK' β ν (mZero canonK canonK' β ν)))
    (x : ℝ) :
    HasDerivAt (refFaU ν β) (deriv (refFaU ν β) x) x ∧
    HasDerivAt (deriv (refFaU ν β)) (deriv (deriv (refFaU ν β)) x) x ∧
    HasDerivAt (refFaV ν β) (deriv (refFaV ν β) x) x ∧
    HasDerivAt (deriv (refFaV ν β)) (deriv (deriv (refFaV ν β)) x) x ∧
    linOpPtU ν β (refFaU ν β) (refFaV ν β) x =
      2 * refA ν β * refFaU ν β x + 2 * refMu ν β * refF0U ν β x ∧
    linOpPtV ν β (refFaU ν β) (refFaV ν β) x =
      2 * refA ν β * refFaV ν β x := by
  set a := refA ν β
  set μ := refMu ν β
  set f0 := asmF canonK canonK' β ν (mZero canonK canonK' β ν)
  set f1 := asmF' canonK canonK' β ν (mZero canonK canonK' β ν)
  set w0 := asmW canonK canonK' β ν (mZero canonK canonK' β ν)
  set w1 := asmW' canonK canonK' β ν (mZero canonK canonK' β ν)
  -- Pointwise derivatives of `profF, profF', profW, profW'` on all of `ℝ`
  have hst : ∀ y : ℝ,
      HasDerivAt (profF ν β) (profF' ν β y) y ∧
      HasDerivAt (profF' ν β)
        ((a * y * profF' ν β y - (μ - Real.exp (profW ν β y)) * profF ν β y) / ν) y ∧
      HasDerivAt (profW ν β) (profW' ν β y) y ∧
      HasDerivAt (profW' ν β)
        (a * y * profW' ν β y - 1 / ν * Real.exp (profW ν β y) * profF ν β y + 2 * a) y := by
    intro y
    obtain ⟨h1, h2, h3, h4, _, _⟩ := steady_even hS hν y
    refine ⟨h1, ?_, h3, ?_⟩
    · refine h2.congr_deriv ?_
      simp only [steadyF2, profF, profF', profW]
      rw [show a * |y| * f1 |y| = a * y * oddExt f1 y by
        rw [mul_assoc, mul_assoc, mul_oddExt]]
      rfl
    · refine h4.congr_deriv ?_
      simp only [steadyW2, profF, profW, profW']
      rw [show a * |y| * w1 |y| = a * y * oddExt w1 y by
        rw [mul_assoc, mul_assoc, mul_oddExt]]
      rfl
  let f2 : ℝ → ℝ := fun y =>
    (a * y * profF' ν β y - (μ - Real.exp (profW ν β y)) * profF ν β y) / ν
  let w2 : ℝ → ℝ := fun y =>
    a * y * profW' ν β y - 1 / ν * Real.exp (profW ν β y) * profF ν β y + 2 * a
  -- First derivatives of `refFaU, refFaV` everywhere on `ℝ`
  have hFaU1 : ∀ y : ℝ, HasDerivAt (refFaU ν β) (-(profF' ν β y + y * f2 y)) y := by
    intro y
    have hmul := (hasDerivAt_id' y).mul (hst y).2.1
    have hneg := hmul.neg
    refine hneg.congr_deriv ?_
    dsimp only [f2]
    ring
  have hFaV1 : ∀ y : ℝ, HasDerivAt (refFaV ν β) (-(profW' ν β y + y * w2 y)) y := by
    intro y
    have hmul := (hasDerivAt_id' y).mul (hst y).2.2.2
    have hsub := hmul.neg.sub_const 2
    refine hsub.congr_deriv ?_
    dsimp only [w2]
    ring
  have hderiv_FaU : deriv (refFaU ν β) = fun y => -(profF' ν β y + y * f2 y) :=
    funext fun y => (hFaU1 y).deriv
  have hderiv_FaV : deriv (refFaV ν β) = fun y => -(profW' ν β y + y * w2 y) :=
    funext fun y => (hFaV1 y).deriv
  -- Derivatives of `f2` and `w2` at `x`
  have hE_deriv : HasDerivAt (fun y => Real.exp (profW ν β y))
      (Real.exp (profW ν β x) * profW' ν β x) x :=
    (hst x).2.2.1.exp
  have hf2_deriv : HasDerivAt f2
      (((a * 1 * profF' ν β x + a * x * f2 x) -
        ((0 - Real.exp (profW ν β x) * profW' ν β x) * profF ν β x +
          (μ - Real.exp (profW ν β x)) * profF' ν β x)) / ν) x := by
    have h1 := ((hasDerivAt_id' x).const_mul a).mul (hst x).2.1
    have h2 := ((hasDerivAt_const x μ).sub hE_deriv).mul (hst x).1
    have h3 := (h1.sub h2).div_const ν
    refine h3.congr_deriv ?_
    dsimp only [f2]
    simp only [Pi.sub_apply]
  have hw2_deriv : HasDerivAt w2
      ((a * 1 * profW' ν β x + a * x * w2 x) -
        (1 / ν * (Real.exp (profW ν β x) * profW' ν β x) * profF ν β x +
          1 / ν * Real.exp (profW ν β x) * profF' ν β x) + 0) x := by
    have h1 := ((hasDerivAt_id' x).const_mul a).mul (hst x).2.2.2
    have h2 := (hE_deriv.const_mul (1 / ν)).mul (hst x).1
    have h3 := (h1.sub h2).add_const (2 * a)
    refine h3.congr_deriv ?_
    dsimp only [w2]
    ring
  -- Second derivatives of `refFaU, refFaV` at `x`
  have hFaU2 : HasDerivAt (deriv (refFaU ν β))
      (-(f2 x + (1 * f2 x + x *
        (((a * 1 * profF' ν β x + a * x * f2 x) -
          ((0 - Real.exp (profW ν β x) * profW' ν β x) * profF ν β x +
            (μ - Real.exp (profW ν β x)) * profF' ν β x)) / ν)))) x := by
    rw [hderiv_FaU]
    exact ((hst x).2.1.add ((hasDerivAt_id' x).mul hf2_deriv)).neg
  have hFaV2 : HasDerivAt (deriv (refFaV ν β))
      (-(w2 x + (1 * w2 x + x *
        ((a * 1 * profW' ν β x + a * x * w2 x) -
          (1 / ν * (Real.exp (profW ν β x) * profW' ν β x) * profF ν β x +
            1 / ν * Real.exp (profW ν β x) * profF' ν β x) + 0)))) x := by
    rw [hderiv_FaV]
    exact ((hst x).2.2.2.add ((hasDerivAt_id' x).mul hw2_deriv)).neg
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(hFaU1 x).deriv]; exact hFaU1 x
  · rw [hFaU2.deriv]; exact hFaU2
  · rw [(hFaV1 x).deriv]; exact hFaV1 x
  · rw [hFaV2.deriv]; exact hFaV2
  · unfold linOpPtU
    rw [(hFaU1 x).deriv, hFaU2.deriv]
    unfold refFaU refFaV refF0U profEvalE
    dsimp only [f2]
    have hν' : ν ≠ 0 := hν.ne'
    change ν * _ - a * x * _ + μ * _ - _ = 2 * a * _ + 2 * μ * _
    field_simp [hν']
    ring
  · unfold linOpPtV
    rw [(hFaV1 x).deriv, hFaV2.deriv]
    unfold refFaU refFaV profEvalE
    dsimp only [w2]
    have hν' : ν ≠ 0 := hν.ne'
    have ha_eq : refA ν β = a := rfl
    rw [ha_eq]
    field_simp [hν']
    ring

/-- Parameter differentiability of `refFaU` and `refFaV` in `β` for every `x : ℝ`. -/
lemma refFa_param_hasDerivAt :
    ∃ β₁ > 1, ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ x : ℝ,
      HasDerivAt (fun β' => refFaU ν β' x) (deriv (fun β' => refFaU ν β' x) β) β ∧
      HasDerivAt (fun β' => refFaV ν β' x) (deriv (fun β' => refFaV ν β' x) β) β := by
  obtain ⟨βf, _, hf⟩ := flux_f_param_deriv canonColdFamily
  obtain ⟨βw, _, hw⟩ := flux_w_param_deriv canonColdFamily
  refine ⟨max (max βf βw) 2, lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_right _ _),
    fun β hβ ν hν x => ?_⟩
  have hβf : βf ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hβ)
  have hβw : βw ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hβ)
  have hFaU_eq : (fun β' => refFaU ν β' x) =
      fun β' => -(|x| * asmF' canonK canonK' β' ν (mZero canonK canonK' β' ν) |x|) := by
    funext β'
    unfold refFaU profF'
    have h := mul_oddExt (asmF' canonK canonK' β' ν (mZero canonK canonK' β' ν)) x
    simpa only [oddExt] using congrArg Neg.neg h
  have hFaV_eq : (fun β' => refFaV ν β' x) =
      fun β' => -(|x| * asmW' canonK canonK' β' ν (mZero canonK canonK' β' ν) |x|) - 2 := by
    funext β'
    unfold refFaV profW'
    have h := mul_oddExt (asmW' canonK canonK' β' ν (mZero canonK canonK' β' ν)) x
    simpa only [oddExt] using congrArg (fun z => -z - 2) h
  constructor
  · have hd := ((hf β hβf ν hν |x| (abs_nonneg x)).const_mul |x|).neg
    rw [hFaU_eq]
    exact hd.differentiableAt.hasDerivAt
  · have hd := (((hw β hβw ν hν |x| (abs_nonneg x)).const_mul |x|).neg).sub_const 2
    rw [hFaV_eq]
    exact hd.differentiableAt.hasDerivAt

/-- First and second spatial derivatives of `y ↦ χ (lam * y) * Z y` when `χ ∈ C^∞` and `Z` is
globally differentiable with `deriv Z` differentiable at `x`. -/
private lemma hasDerivAt_cut_spatial {χ Z : ℝ → ℝ} {lam x : ℝ}
    (hχ : ContDiff ℝ ∞ χ)
    (hZ1 : ∀ y, HasDerivAt Z (deriv Z y) y)
    (hZ2 : HasDerivAt (deriv Z) (deriv (deriv Z) x) x) :
    let V := fun y => χ (lam * y) * Z y
    HasDerivAt V (lam * deriv χ (lam * x) * Z x + χ (lam * x) * deriv Z x) x ∧
    HasDerivAt (deriv V)
      (lam ^ 2 * deriv (deriv χ) (lam * x) * Z x +
        2 * lam * deriv χ (lam * x) * deriv Z x +
        χ (lam * x) * deriv (deriv Z) x) x := by
  intro V
  have hχ1 : ∀ y, HasDerivAt (fun w => χ (lam * w)) (deriv χ (lam * y) * lam) y := fun y => by
    have hd := (hχ.differentiable (by norm_num) (lam * y)).hasDerivAt
    exact hd.comp y ((hasDerivAt_id' y).const_mul lam |>.congr_deriv (by ring))
  have hχ2 : HasDerivAt (fun y => deriv χ (lam * y) * lam)
      (deriv (deriv χ) (lam * x) * lam * lam) x := by
    have hχ' : ContDiff ℝ 1 (deriv χ) :=
      (contDiff_succ_iff_deriv.mp (hχ.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞))).2.2
    have hd := (hχ'.differentiable one_ne_zero (lam * x)).hasDerivAt
    exact (hd.comp x ((hasDerivAt_id' x).const_mul lam |>.congr_deriv (by ring))).mul_const lam
  have hV1_all : ∀ y, HasDerivAt V (deriv χ (lam * y) * lam * Z y + χ (lam * y) * deriv Z y) y :=
    fun y => (hχ1 y).mul (hZ1 y)
  have hderivV : deriv V = fun y => deriv χ (lam * y) * lam * Z y + χ (lam * y) * deriv Z y :=
    funext fun y => (hV1_all y).deriv
  have hV1 : HasDerivAt V (lam * deriv χ (lam * x) * Z x + χ (lam * x) * deriv Z x) x :=
    (hV1_all x).congr_deriv (by ring)
  have hV2 : HasDerivAt (deriv V)
      (lam ^ 2 * deriv (deriv χ) (lam * x) * Z x +
        2 * lam * deriv χ (lam * x) * deriv Z x +
        χ (lam * x) * deriv (deriv Z) x) x := by
    rw [hderivV]
    have h := (hχ2.mul (hZ1 x)).add ((hχ1 x).mul hZ2)
    refine h.congr_deriv ?_
    ring
  exact ⟨hV1, hV2⟩

/-- Pointwise linearity of `linOpPtU` and `linOpPtV` for `C²` pairs. -/
private lemma linOpPt_add_smul {ν β b x : ℝ} {Vu Vv FaU FaV : ℝ → ℝ}
    (hVu1 : ∀ y, HasDerivAt Vu (deriv Vu y) y)
    (hVu2 : HasDerivAt (deriv Vu) (deriv (deriv Vu) x) x)
    (hVv1 : ∀ y, HasDerivAt Vv (deriv Vv y) y)
    (hVv2 : HasDerivAt (deriv Vv) (deriv (deriv Vv) x) x)
    (hFaU1 : ∀ y, HasDerivAt FaU (deriv FaU y) y)
    (hFaU2 : HasDerivAt (deriv FaU) (deriv (deriv FaU) x) x)
    (hFaV1 : ∀ y, HasDerivAt FaV (deriv FaV y) y)
    (hFaV2 : HasDerivAt (deriv FaV) (deriv (deriv FaV) x) x) :
    let Uu := fun y => Vu y + b * FaU y
    let Uv := fun y => Vv y + b * FaV y
    linOpPtU ν β Uu Uv x = linOpPtU ν β Vu Vv x + b * linOpPtU ν β FaU FaV x ∧
    linOpPtV ν β Uu Uv x = linOpPtV ν β Vu Vv x + b * linOpPtV ν β FaU FaV x := by
  intro Uu Uv
  have hUu1 : ∀ y, HasDerivAt Uu (deriv Vu y + b * deriv FaU y) y :=
    fun y => (hVu1 y).add ((hFaU1 y).const_mul b)
  have hUv1 : ∀ y, HasDerivAt Uv (deriv Vv y + b * deriv FaV y) y :=
    fun y => (hVv1 y).add ((hFaV1 y).const_mul b)
  have hdUu : deriv Uu = fun y => deriv Vu y + b * deriv FaU y := funext fun y => (hUu1 y).deriv
  have hdUv : deriv Uv = fun y => deriv Vv y + b * deriv FaV y := funext fun y => (hUv1 y).deriv
  have hUu2 : HasDerivAt (deriv Uu) (deriv (deriv Vu) x + b * deriv (deriv FaU) x) x := by
    rw [hdUu]; exact hVu2.add (hFaU2.const_mul b)
  have hUv2 : HasDerivAt (deriv Uv) (deriv (deriv Vv) x + b * deriv (deriv FaV) x) x := by
    rw [hdUv]; exact hVv2.add (hFaV2.const_mul b)
  constructor
  · unfold linOpPtU
    rw [(hUu1 x).deriv, hUu2.deriv]
    dsimp only [Uu, Uv]
    ring
  · unfold linOpPtV
    rw [(hUv1 x).deriv, hUv2.deriv]
    dsimp only [Uu, Uv]
    ring

/-- **#19: Lemma `cutresv6:identity` (paper line 24913), completely proved.**
Exact localized PDE identity for `U = χ(λ x) Z + b F_a` on any `ChartCtx`, with the exact
paper-faithful source `sourceGU_u'/v'` and cutoff residual `cutResU'/V'`. -/
theorem cutresv6_identity_proved (ν : ℝ) (ρ : ℕ) (R : ℝ) (χ : ℝ → ℝ) :
    cutresv6_identity_statement' ν ρ R χ := by
  intro hν1 hν2 hρ _hR hχ
  have hν_pos : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨β₁, hβ₁, hraw⟩ := coldtraj_raw_of_chartCtx
  obtain ⟨β₂, hst_fam⟩ := steady_profile_family canonColdFamily
  obtain ⟨β₃, hβ₃, hparam⟩ := refFa_param_hasDerivAt
  refine ⟨max β₁ (max β₂ β₃), lt_of_lt_of_le hβ₁ (le_max_left _ _), ?_⟩
  intro F₀ T₀ F T τmax y s₀ S hctx hβ_ge s hs x
  have hs_cc : s ∈ Icc s₀ S := Ioo_subset_Icc_self hs
  have hβs : max β₁ (max β₂ β₃) ≤ y.β s := hβ_ge s hs_cc
  have hβ₁_le : β₁ ≤ y.β s := le_trans (le_max_left _ _) hβs
  have hβ₂_le : β₂ ≤ y.β s := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hβs)
  have hβ₃_le : β₃ ≤ y.β s := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hβs)
  -- Raw equations at `(s, y')` for all `y' : ℝ`
  have hraw_all := fun y' : ℝ => hraw hνI hρ hctx s hs hβ₁_le y'
  have hS_st := hst_fam (y.β s) hβ₂_le ν hνI
  have hFa_all := fun y' : ℝ => refFa_linOpPt_eq hν_pos hS_st y'
  obtain ⟨hFaU_β, hFaV_β⟩ := hparam (y.β s) hβ₃_le ν hνI x
  -- Chart time derivatives at `s ∈ (s₀, S)`
  have hdβ := hctx.hasDerivAt_β hs
  have hdh := hctx.hasDerivAt_h hs
  have hdlam := hctx.hasDerivAt_lam hρ hs
  set ys := y.state s
  set lam := ys.lam ρ
  set c := y.cVelWithin ν s₀ S s
  set aeff := y.aEffWithin ν s₀ S s
  set hs' := derivWithin y.h (Icc s₀ S) s
  set Zu := ys.rawZu ν ρ F
  set Zv := ys.rawZv ν ρ T
  set Vu := ys.cutVu ν ρ χ F
  set Vv := ys.cutVv ν ρ χ T
  have hχ_deriv : ∀ z, HasDerivAt χ (deriv χ z) z :=
    fun z => (hχ.1.differentiable (by norm_num) z).hasDerivAt
  -- Cutoff transport `∂_s [χ(λ(t) x)] = -a_eff * x * λ * χ'(λ x)`
  obtain ⟨hdχs, htrans⟩ :=
    cutoff_transport hχ_deriv hdlam rfl (aeff := aeff) (x := x)
  -- Phase coefficient `b_s = (1 + 2 b) h_s`
  have hdb : HasDerivAt (fun t => (y.state t).b) ((1 + 2 * ys.b) * hs') s := by
    have h2h : HasDerivAt (fun t => 2 * y.h t) (2 * hs') s := hdh.const_mul 2
    have hexp := h2h.exp
    have hsub := (hexp.sub_const 1).div_const 2
    refine hsub.congr_deriv ?_
    change Real.exp (2 * y.h s) * (2 * hs') / 2 = (1 + 2 * ((Real.exp (2 * y.h s) - 1) / 2)) * hs'
    ring
  -- `b(t) * F_a(β(t), x)` time derivatives
  have hdFaU_t : HasDerivAt (fun t => refFaU ν (y.β t) x)
      (ys.speedE ν ρ * refFaDotU ν (y.β s) x) s := by
    have hcomp := hFaU_β.comp s hdβ
    refine hcomp.congr_deriv ?_
    unfold refFaDotU refDot
    ring
  have hdFaV_t : HasDerivAt (fun t => refFaV ν (y.β t) x)
      (ys.speedE ν ρ * refFaDotV ν (y.β s) x) s := by
    have hcomp := hFaV_β.comp s hdβ
    refine hcomp.congr_deriv ?_
    unfold refFaDotV refDot
    ring
  have hdbFaU : HasDerivAt (fun t => (y.state t).b * refFaU ν (y.β t) x)
      ((1 + 2 * ys.b) * hs' * refFaU ν (y.β s) x +
        ys.b * (ys.speedE ν ρ * refFaDotU ν (y.β s) x)) s :=
    hdb.mul hdFaU_t
  have hdbFaV : HasDerivAt (fun t => (y.state t).b * refFaV ν (y.β t) x)
      ((1 + 2 * ys.b) * hs' * refFaV ν (y.β s) x +
        ys.b * (ys.speedE ν ρ * refFaDotV ν (y.β s) x)) s :=
    hdb.mul hdFaV_t
  -- Spatial derivatives of `Vu` and `Vv` at every `y'` (and second deriv at `x`)
  have hVu_eq : Vu = fun z => χ (lam * z) * Zu z := rfl
  have hVv_eq : Vv = fun z => χ (lam * z) * Zv z := rfl
  have hVu_sp : ∀ y', HasDerivAt Vu (deriv Vu y') y' := fun y' => by
    rw [hVu_eq]
    exact ((hasDerivAt_cut_spatial (lam := lam) hχ.1 (fun z => (hraw_all z).2.1.1)
      (hraw_all y').2.1.2.1).1).differentiableAt.hasDerivAt
  have hVv_sp : ∀ y', HasDerivAt Vv (deriv Vv y') y' := fun y' => by
    rw [hVv_eq]
    exact ((hasDerivAt_cut_spatial (lam := lam) hχ.1 (fun z => (hraw_all z).2.2.1.1)
      (hraw_all y').2.2.1.2.1).1).differentiableAt.hasDerivAt
  obtain ⟨hVu1, hVu2⟩ :
      HasDerivAt Vu (lam * deriv χ (lam * x) * Zu x + χ (lam * x) * deriv Zu x) x ∧
      HasDerivAt (deriv Vu)
        (lam ^ 2 * deriv (deriv χ) (lam * x) * Zu x +
          2 * lam * deriv χ (lam * x) * deriv Zu x +
          χ (lam * x) * deriv (deriv Zu) x) x := by
    rw [hVu_eq]
    exact hasDerivAt_cut_spatial (lam := lam) hχ.1 (fun z => (hraw_all z).2.1.1)
      (hraw_all x).2.1.2.1
  obtain ⟨hVv1, hVv2⟩ :
      HasDerivAt Vv (lam * deriv χ (lam * x) * Zv x + χ (lam * x) * deriv Zv x) x ∧
      HasDerivAt (deriv Vv)
        (lam ^ 2 * deriv (deriv χ) (lam * x) * Zv x +
          2 * lam * deriv χ (lam * x) * deriv Zv x +
          χ (lam * x) * deriv (deriv Zv) x) x := by
    rw [hVv_eq]
    exact hasDerivAt_cut_spatial (lam := lam) hχ.1 (fun z => (hraw_all z).2.2.1.1)
      (hraw_all x).2.2.1.2.1
  -- Pointwise linearity of `linOpPtU` / `linOpPtV` on `U = V + b F_a`
  obtain ⟨hlinU, hlinV⟩ := linOpPt_add_smul (ν := ν) (β := y.β s) (b := ys.b) (x := x)
    hVu_sp (by rw [hVu2.deriv]; exact hVu2)
    hVv_sp (by rw [hVv2.deriv]; exact hVv2)
    (fun z => (hFa_all z).1) (hFa_all x).2.1
    (fun z => (hFa_all z).2.2.1) (hFa_all x).2.2.2.1
  -- Relation between `rawReactRem` and `nonlinExpU / V`
  have hremU : χ (lam * x) * rawReactRem ν ρ F T ys x =
      profEvalE ν (y.β s) x * (Vu x + profF ν (y.β s) x * Vv x) -
        nonlinExpU ν ρ χ F T ys x := by
    rw [← chi_mul_nonlin_eq_nonlinExpU, nonlinExpOnlyU_add_lawRemLhU]
    unfold rawReactRem
    have hVux : Vu x = χ (lam * x) * Zu x := rfl
    have hVvx : Vv x = χ (lam * x) * Zv x := rfl
    rw [hVux, hVvx]
    change χ (lam * x) * (profEvalE ν (y.β s) x *
        ((profF ν (y.β s) x + Zu x) *
          Real.exp (Zv x + lawQB ρ (ys.B ρ) (ys.yh ν x + Zv x)) - profF ν (y.β s) x)) =
      profEvalE ν (y.β s) x * (χ (lam * x) * Zu x + profF ν (y.β s) x * (χ (lam * x) * Zv x)) -
        χ (lam * x) * -(profEvalE ν (y.β s) x *
          ((profF ν (y.β s) x + Zu x) *
            Real.exp (Zv x + lawQB ρ (ys.B ρ) (ys.yh ν x + Zv x)) -
            profF ν (y.β s) x - Zu x - profF ν (y.β s) x * Zv x))
    ring
  have hremV : χ (lam * x) * (ν⁻¹ * rawReactRem ν ρ F T ys x) =
      ν⁻¹ * profEvalE ν (y.β s) x * (Vu x + profF ν (y.β s) x * Vv x) +
        nonlinExpV ν ρ χ F T ys x := by
    rw [← chi_mul_nonlin_eq_nonlinExpV, nonlinExpOnlyV_add_lawRemLhV]
    unfold rawReactRem
    have hVux : Vu x = χ (lam * x) * Zu x := rfl
    have hVvx : Vv x = χ (lam * x) * Zv x := rfl
    rw [hVux, hVvx]
    change χ (lam * x) * (ν⁻¹ * (profEvalE ν (y.β s) x *
        ((profF ν (y.β s) x + Zu x) *
          Real.exp (Zv x + lawQB ρ (ys.B ρ) (ys.yh ν x + Zv x)) - profF ν (y.β s) x))) =
      ν⁻¹ * profEvalE ν (y.β s) x * (χ (lam * x) * Zu x + profF ν (y.β s) x * (χ (lam * x) * Zv x)) +
        χ (lam * x) * (ν⁻¹ * profEvalE ν (y.β s) x *
          ((profF ν (y.β s) x + Zu x) *
            Real.exp (Zv x + lawQB ρ (ys.B ρ) (ys.yh ν x + Zv x)) -
            profF ν (y.β s) x - Zu x - profF ν (y.β s) x * Zv x))
    ring
  have haeff_eq : aeff = refA ν (y.β s) + c := rfl
  have hc_eq : c = 2 * refA ν (y.β s) * ys.b - hs' := rfl
  have hFa_c := Fa_coefficient hc_eq rfl (ε := ys.eps ν ρ)
  constructor
  · -- Fuel component `U_u`
    have hdVu_t := hdχs.mul (hraw_all x).2.1.2.2
    have hdUu_t := hdVu_t.add hdbFaU
    refine hdUu_t.congr_deriv ?_
    change deriv χ (lam * x) * (-(aeff * lam) * x) * Zu x +
      χ (lam * x) * (ν * deriv (deriv Zu) x - aeff * x * deriv Zu x + ys.eps ν ρ * Zu x +
        ys.speedE ν ρ * (profF ν (y.β s) x - refSdotU ν (y.β s) x) +
        2 * ys.mu ν * ys.b * profF ν (y.β s) x + c * refFaU ν (y.β s) x -
        rawReactRem ν ρ F T ys x) +
      ((1 + 2 * ys.b) * hs' * refFaU ν (y.β s) x +
        ys.b * (ys.speedE ν ρ * refFaDotU ν (y.β s) x)) =
      linOpPtU ν (y.β s) (fun yx => Vu yx + ys.b * refFaU ν (y.β s) yx)
        (fun yx => Vv yx + ys.b * refFaV ν (y.β s) yx) x +
      ys.eps ν ρ * (Vu x + ys.b * refFaU ν (y.β s) x) +
      y.sourceGU_u' ν ρ χ F T (Icc s₀ S) s x
    rw [hlinU, (hFa_all x).2.2.2.2.1, y.sourceGU_u'_eq_nonlinExpU]
    change _ = (ν * deriv (deriv Vu) x - refA ν (y.β s) * x * deriv Vu x + refMu ν (y.β s) * Vu x -
        profEvalE ν (y.β s) x * (Vu x + profF ν (y.β s) x * Vv x)) +
      ys.b * (2 * refA ν (y.β s) * refFaU ν (y.β s) x + 2 * refMu ν (y.β s) * refF0U ν (y.β s) x) +
      ys.eps ν ρ * (Vu x + ys.b * refFaU ν (y.β s) x) +
      (c * -(x * deriv Vu x) + nonlinExpU ν ρ χ F T ys x +
        ys.speedE ν ρ * (refF0U ν (y.β s) x - refSdotU ν (y.β s) x) -
        ys.mu ν * Vu x + ys.b * ys.speedE ν ρ * refFaDotU ν (y.β s) x +
        ys.b * (2 * hs' - ys.eps ν ρ) * refFaU ν (y.β s) x -
        ν * (lam ^ 2 * deriv (deriv χ) (lam * x) * Zu x +
          2 * lam * deriv χ (lam * x) * deriv Zu x) -
        (1 - χ (lam * x)) * (c * refFaU ν (y.β s) x +
          2 * ys.mu ν * ys.b * refF0U ν (y.β s) x +
          ys.speedE ν ρ * (refF0U ν (y.β s) x - refSdotU ν (y.β s) x)))
    rw [hVu1.deriv, hVu2.deriv]
    have hVu_def : Vu x = χ (lam * x) * Zu x := rfl
    have hF0U_def : refF0U ν (y.β s) x = profF ν (y.β s) x := rfl
    have hmu_def : ys.mu ν = refMu ν (y.β s) := rfl
    rw [hF0U_def, hmu_def]
    linear_combination -hremU -
      (χ (lam * x) * x * deriv Zu x + lam * x * deriv χ (lam * x) * Zu x) * haeff_eq +
      refFaU ν (y.β s) x * hFa_c - ys.eps ν ρ * hVu_def
  · -- Temperature component `U_v`
    have hdVv_t := hdχs.mul (hraw_all x).2.2.1.2.2
    have hdUv_t := hdVv_t.add hdbFaV
    refine hdUv_t.congr_deriv ?_
    change deriv χ (lam * x) * (-(aeff * lam) * x) * Zv x +
      χ (lam * x) * (deriv (deriv Zv) x - aeff * x * deriv Zv x + ys.eps ν ρ * Zv x +
        c * refFaV ν (y.β s) x + ys.eps ν ρ * ys.yh ν x -
        ys.speedE ν ρ * refSdotV ν (y.β s) x +
        ν⁻¹ * rawReactRem ν ρ F T ys x) +
      ((1 + 2 * ys.b) * hs' * refFaV ν (y.β s) x +
        ys.b * (ys.speedE ν ρ * refFaDotV ν (y.β s) x)) =
      linOpPtV ν (y.β s) (fun yx => Vu yx + ys.b * refFaU ν (y.β s) yx)
        (fun yx => Vv yx + ys.b * refFaV ν (y.β s) yx) x +
      ys.eps ν ρ * (Vv x + ys.b * refFaV ν (y.β s) x) +
      y.sourceGU_v' ν ρ χ F T (Icc s₀ S) s x
    rw [hlinV, (hFa_all x).2.2.2.2.2, y.sourceGU_v'_eq_nonlinExpV]
    change _ = (deriv (deriv Vv) x - refA ν (y.β s) * x * deriv Vv x +
        ν⁻¹ * profEvalE ν (y.β s) x * (Vu x + profF ν (y.β s) x * Vv x)) +
      ys.b * (2 * refA ν (y.β s) * refFaV ν (y.β s) x) +
      ys.eps ν ρ * (Vv x + ys.b * refFaV ν (y.β s) x) +
      (c * -(x * deriv Vv x) + nonlinExpV ν ρ χ F T ys x +
        ys.eps ν ρ * ys.yh ν x - ys.speedE ν ρ * refSdotV ν (y.β s) x +
        ys.b * ys.speedE ν ρ * refFaDotV ν (y.β s) x +
        ys.b * (2 * hs' - ys.eps ν ρ) * refFaV ν (y.β s) x -
        (lam ^ 2 * deriv (deriv χ) (lam * x) * Zv x +
          2 * lam * deriv χ (lam * x) * deriv Zv x) -
        (1 - χ (lam * x)) * (c * refFaV ν (y.β s) x +
          ys.eps ν ρ * ys.yh ν x - ys.speedE ν ρ * refSdotV ν (y.β s) x))
    rw [hVv1.deriv, hVv2.deriv]
    have hVv_def : Vv x = χ (lam * x) * Zv x := rfl
    linear_combination hremV -
      (χ (lam * x) * x * deriv Zv x + lam * x * deriv χ (lam * x) * Zv x) * haeff_eq +
      refFaV ν (y.β s) x * hFa_c - ys.eps ν ρ * hVv_def

/-! ### Part 2: Corollary `filteredprepv6:nearby` (#17) -/

/-- Exact ratio bound for `P_*`: for `a₁, a₂ ≥ 100` with `|a₁ - a₂| ≤ 1`,
`P_*(a₁) / P_*(a₂) ≤ 2` (from `P_*' / P_* = 1/2 + 1/(2a) + 1/P_* ≤ 3/5 < log 2`). -/
lemma Pstar_div_le_two {a₁ a₂ : ℝ} (ha₁ : 100 ≤ a₁) (ha₂ : 100 ≤ a₂)
    (hdiff : |a₁ - a₂| ≤ 1) :
    Pstar a₁ / Pstar a₂ ≤ 2 := by
  have hlogP : ∀ a ∈ Ici (100 : ℝ),
      HasDerivWithinAt (fun x => Real.log (Pstar x))
        ((Pstar a * (1 / 2 + 1 / (2 * a)) + 1) / Pstar a) (Ici 100) a ∧
      ‖(Pstar a * (1 / 2 + 1 / (2 * a)) + 1) / Pstar a‖ ≤ 3 / 5 := by
    intro a ha
    have ha100 : 100 ≤ a := ha
    have ha0 : 0 < a := by linarith
    have hP_pos : 0 < Pstar a := Pstar_pos ha0
    have hP_ge : 100 ≤ Pstar a := by
      have h1 := (Pstar_scale (by linarith : (1 : ℝ) ≤ a)).1
      have h2 : 1 + a / 2 ≤ Real.exp (a / 2) := by
        linarith [Real.add_one_le_exp (a / 2)]
      have h3 : 100 ≤ Real.exp (a / 2) := by
        have h4 : (50 : ℝ) ≤ a / 2 := by linarith
        have h5 : (1 + 50 : ℝ) ^ 2 / 2 ≤ Real.exp (a / 2) := by
          have := Real.sum_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ a / 2) 3
          simp [Finset.sum_range_succ, Nat.factorial] at this
          nlinarith
        nlinarith
      linarith
    have hd : HasDerivAt (fun x => Real.log (Pstar x))
        ((Pstar a * (1 / 2 + 1 / (2 * a)) + 1) / Pstar a) a :=
      (hasDerivAt_Pstar ha0).log hP_pos.ne'
    refine ⟨hd.hasDerivWithinAt, ?_⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have heq : (Pstar a * (1 / 2 + 1 / (2 * a)) + 1) / Pstar a =
        1 / 2 + 1 / (2 * a) + 1 / Pstar a := by
      field_simp [hP_pos.ne']
    rw [heq]
    have h_a : 1 / (2 * a) ≤ 1 / 200 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h_P : 1 / Pstar a ≤ 1 / 100 := by
      rw [div_le_div_iff₀ hP_pos (by norm_num)]; linarith
    linarith
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun a ha => (hlogP a ha).1) (fun a ha => (hlogP a ha).2)
    (convex_Ici 100) ha₂ ha₁
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
  have hP₁ : 0 < Pstar a₁ := Pstar_pos (by linarith)
  have hP₂ : 0 < Pstar a₂ := Pstar_pos (by linarith)
  have hsub : Real.log (Pstar a₁) - Real.log (Pstar a₂) ≤ 3 / 5 := by
    have := (abs_le.mp hmv).2
    nlinarith
  have hlog2 : (3 / 5 : ℝ) ≤ Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hdiv : Real.log (Pstar a₁ / Pstar a₂) ≤ Real.log 2 := by
    rw [Real.log_div hP₁.ne' hP₂.ne']; linarith
  exact (Real.log_le_log_iff (div_pos hP₁ hP₂) two_pos).mp hdiv

/-- Bridge from `prepFnNorm` + polynomial envelope to `PreparedTransfer.PreparedBound`. -/
private lemma preparedBound_of_prepFnNorm {a P H J K M : ℝ} {gu gv : ℝ → ℝ}
    (ha : 0 < a) (hP : 1 ≤ P) (_hH : 0 ≤ H) (hJ : 4 ≤ J) (hM : 0 ≤ M)
    (hK : 0 ≤ cutPoint K P)
    (hgu : Measurable gu) (hgv : Measurable gv)
    (hprep : prepFnNorm a P H J K gu gv ≤ M)
    (henv : ∀ x ≥ 0, |gu x| + |gv x| ≤ M * (1 + x) ^ 4) :
    PreparedBound a P innerC0 H J K M gu gv := by
  have hP0 : 0 < P := lt_of_lt_of_le one_pos hP
  -- Integrability of `(gu^2 + gv^2) * gw a` on `Ioi 0` from the polynomial envelope
  have hInt : IntegrableOn (fun x => (gu x ^ 2 + gv x ^ 2) * gw a x) (Ioi 0) := by
    have hdom : IntegrableOn (fun x : ℝ => M ^ 2 * ((1 + x) ^ (8 : ℝ) * gw a x)) (Ioi 0) :=
      (integrableOn_poly_gw' (r := 8) (b := a) (by norm_num) ha).const_mul (M ^ 2)
    refine Integrable.mono' hdom
      (((hgu.pow_const 2).add (hgv.pow_const 2)).mul (continuous_gw a).measurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 ≤ x := le_of_lt hx
    have hsum := henv x hx0
    have hsq : gu x ^ 2 + gv x ^ 2 ≤ (|gu x| + |gv x|) ^ 2 := by
      have : gu x ^ 2 + gv x ^ 2 = |gu x| ^ 2 + |gv x| ^ 2 := by simp [sq_abs]
      rw [this]; nlinarith [abs_nonneg (gu x), abs_nonneg (gv x)]
    have hsq2 : (|gu x| + |gv x|) ^ 2 ≤ (M * (1 + x) ^ 4) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsum 2
    have h8 : (1 + x) ^ (8 : ℝ) = ((1 + x) ^ 4) ^ 2 := by
      rw [show (8 : ℝ) = (8 : ℕ) by norm_num, Real.rpow_natCast]; ring
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (gw_pos a x).le), h8]
    calc (gu x ^ 2 + gv x ^ 2) * gw a x
        ≤ (M * (1 + x) ^ 4) ^ 2 * gw a x :=
          mul_le_mul_of_nonneg_right (hsq.trans hsq2) (gw_pos a x).le
      _ = M ^ 2 * (((1 + x) ^ 4) ^ 2 * gw a x) := by ring
  -- Nonnegativity of the three summands in `prepNorm`
  have h1_nn : 0 ≤ √P * √(∫ x in Ioi 0, (gu x ^ 2 + gv x ^ 2) * gw a x) := by positivity
  have h2_nn : 0 ≤ sSup ((fun x => |gu x| + |gv x|) '' Icc 0 3) :=
    Real.sSup_nonneg fun _ ⟨_, _, hx⟩ => hx ▸ by positivity
  have h3_nn : 0 ≤ P ^ H * sSup ((fun x => (1 + x) ^ (-J) * |gu x|) ''
      Ici (1 + (K * Real.log P - innerC0) / P)) := by
    refine mul_nonneg (Real.rpow_nonneg hP0.le H) (Real.sSup_nonneg fun _ ⟨x, hx, hEq⟩ => ?_)
    rw [← hEq]
    have hx0 : 0 ≤ x := hK.trans hx
    exact mul_nonneg (Real.rpow_nonneg (by linarith) (-J)) (abs_nonneg _)
  -- Boundedness above for the two `sSup`s
  have hbdd_cpt : BddAbove ((fun x => |gu x| + |gv x|) '' Icc 0 3) := by
    refine ⟨M * 4 ^ 4, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (henv x hx.1).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [hx.1]) (by linarith [hx.2]) 4) hM)
  have hbdd_tail : BddAbove ((fun x => (1 + x) ^ (-J) * |gu x|) ''
      Ici (1 + (K * Real.log P - innerC0) / P)) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hx0 : 0 ≤ x := hK.trans hx
    have h1x : 1 ≤ 1 + x := by linarith
    have hgu_le : |gu x| ≤ M * (1 + x) ^ (4 : ℝ) := by
      have := henv x hx0
      rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
      linarith [abs_nonneg (gv x)]
    have hJ4 : (1 + x) ^ (-J) * (1 + x) ^ (4 : ℝ) ≤ 1 := by
      rw [← Real.rpow_add (by linarith)]
      exact Real.rpow_le_one_of_one_le_of_nonpos h1x (by linarith)
    calc (1 + x) ^ (-J) * |gu x|
        ≤ (1 + x) ^ (-J) * (M * (1 + x) ^ (4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hgu_le (Real.rpow_nonneg (by linarith) _)
      _ = M * ((1 + x) ^ (-J) * (1 + x) ^ (4 : ℝ)) := by ring
      _ ≤ M * 1 := mul_le_mul_of_nonneg_left hJ4 hM
      _ = M := mul_one M
  unfold prepFnNorm prepNorm at hprep
  refine ⟨hInt, by linarith, fun x hx => ?_, fun x hx0 hxc => ?_⟩
  · have hle : √(gu x ^ 2 + gv x ^ 2) ≤ |gu x| + |gv x| := by
      rw [Real.sqrt_le_left (by positivity)]
      have : gu x ^ 2 + gv x ^ 2 = |gu x| ^ 2 + |gv x| ^ 2 := by simp [sq_abs]
      rw [this]; nlinarith [abs_nonneg (gu x), abs_nonneg (gv x)]
    exact hle.trans ((le_csSup hbdd_cpt ⟨x, hx, rfl⟩).trans (by linarith))
  · have hxc' : x ∈ Ici (1 + (K * Real.log P - innerC0) / P) := hxc
    have hsup : (1 + x) ^ (-J) * |gu x| ≤
        sSup ((fun x => (1 + x) ^ (-J) * |gu x|) '' Ici (1 + (K * Real.log P - innerC0) / P)) :=
      le_csSup hbdd_tail ⟨x, hxc', rfl⟩
    exact (mul_le_mul_of_nonneg_left hsup (Real.rpow_nonneg hP0.le H)).trans (by linarith)

/-- Bridge back from `PreparedTransfer.PreparedBound` to `prepFnNorm`. -/
private lemma prepFnNorm_of_preparedBound {a P H J K N : ℝ} {gu gv : ℝ → ℝ}
    (hP : 0 < P) (_hN : 0 ≤ N) (hK : 0 ≤ cutPoint K P)
    (hp : PreparedBound a P innerC0 H J K N gu gv) :
    prepFnNorm a P H J K gu gv ≤ 4 * N := by
  obtain ⟨_, hX, hcpt, htail⟩ := hp
  have h1 : sSup ((fun x => |gu x| + |gv x|) '' Icc 0 3) ≤ 2 * N := by
    refine csSup_le ((nonempty_Icc.mpr (by norm_num)).image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hsq := hcpt x hx
    have hu : |gu x| ≤ √(gu x ^ 2 + gv x ^ 2) := abs_le_vec (gu x) (gv x)
    have hv : |gv x| ≤ √(gu x ^ 2 + gv x ^ 2) := by
      rw [add_comm]; exact abs_le_vec (gv x) (gu x)
    linarith
  have h2 : P ^ H * sSup ((fun x => (1 + x) ^ (-J) * |gu x|) ''
      Ici (1 + (K * Real.log P - innerC0) / P)) ≤ N := by
    have hPH : 0 < P ^ H := Real.rpow_pos_of_pos hP H
    rw [← le_div_iff₀' hPH]
    refine csSup_le (nonempty_Ici.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [le_div_iff₀' hPH]
    exact htail x (hK.trans hx) hx
  unfold prepFnNorm prepNorm
  linarith

/-- **#17: Corollary `filteredprepv6:nearby` (paper line 24782), completely proved.**
Nearby transfer of the unchanged prepared filtered source from `β_t` to `β_s` whenever
`|a_s - a_t| ≤ 1`, with `R = 2` derived unconditionally from `Pstar_div_le_two`. -/
theorem filteredprepv6_nearby_proved (ν : ℝ) (C : CutsData) :
    filteredprepv6_nearby_statement' ν C := by
  intro hν1 hν2 R₀ Nin _hR₀
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hH0 : 0 ≤ C.H := by linarith [C.hH]
  have hKin0 : 0 < C.Kin := lt_trans (lt_trans (by linarith [C.hKf]) C.hK0)
    (lt_trans C.hK01 C.hKin_gt_K1)
  have hKout : 4 * (2 : ℝ) * (C.Kin + |innerC0| + 1) ≤ C.Kout := by
    rw [C.hKout_eq]; linarith
  -- Polynomial domination of `Nin.eval a` by `K₀ (1 + a)^m₀`
  let K₀ : ℝ := ∑ k ∈ Finset.range (Nin.deg + 1), Nin.coeff k
  have hK₀_pos : 0 < K₀ := by
    have h0 : 0 ∈ Finset.range (Nin.deg + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
    exact lt_of_lt_of_le Nin.pos_zero
      (Finset.single_le_sum (fun k _ => Nin.nonneg k) h0)
  have hK₀_nn : 0 ≤ K₀ := hK₀_pos.le
  let m₀ : ℝ := (Nin.deg : ℝ)
  have hm₀_nn : 0 ≤ m₀ := Nat.cast_nonneg _
  -- Common profile threshold `βstar` (independent of `q` and `A`!)
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨βA, hA⟩ := asm_facts canonColdFamily
  let βstar : ℝ := max (max βZ βA) 2
  have hβstar_gt1 : 1 < βstar := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_right _ _)
  -- Profile facts for any `β ≥ βstar`
  have hprof : ∀ β, βstar ≤ β →
      50000 ≤ refA ν β ∧ 10 ^ 8 ≤ refP ν β ∧
      max 1 (Real.log 2) ≤ Real.log (refP ν β) ∧
      refP ν β ≤ 4 * √(refA ν β) * Real.exp (refA ν β / 2) ∧
      0 ≤ cutPoint C.Kin (refP ν β) ∧ 0 ≤ cutPoint C.Kout (refP ν β) := by
    intro β hβ
    have hβZ : βZ ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hβ)
    have hβA : βA ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hβ)
    obtain ⟨hy, hy0⟩ := hZ β hβZ ν hνI
    have F := hA β hβA ν hνI _ hy hy0
    have ha50 : 50000 ≤ refA ν β := F.ha
    have hP8 : 10 ^ 8 ≤ refP ν β := F.hPb
    have hP1 : 1 ≤ refP ν β := by linarith
    have hP0 : 0 < refP ν β := by linarith
    have hlogP : 1 ≤ Real.log (refP ν β) := by
      have he3 : Real.exp 1 ≤ refP ν β := by linarith [Real.exp_one_lt_d9]
      exact (Real.le_log_iff_exp_le hP0).mpr he3
    have hlog2 : Real.log 2 ≤ 1 := by
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      exact (Real.log_le_iff_le_exp two_pos).mpr this
    have hcut_nn : ∀ K : ℝ, 0 ≤ K → 0 ≤ cutPoint K (refP ν β) := fun K hK => by
      unfold cutPoint
      have hc0 : innerC0 ≤ 1 := innerC0_bounds.2
      have h1 : -1 / refP ν β ≤ (K * Real.log (refP ν β) - innerC0) / refP ν β :=
        div_le_div_of_nonneg_right (by nlinarith) hP0.le
      have h2 : (1 : ℝ) / refP ν β ≤ 1 := by rw [div_le_one hP0]; exact hP1
      linarith [show (-1 : ℝ) / refP ν β = -(1 / refP ν β) by ring]
    exact ⟨ha50, hP8, max_le hlogP (hlog2.trans hlogP),
      (Pstar_scale (by linarith : (1 : ℝ) ≤ refA ν β)).2,
      hcut_nn C.Kin hKin0.le, hcut_nn C.Kout (hKin0.le.trans C.Kin_le_Kout)⟩
  -- Helper packaging the hypotheses of `prepared_transfer_of_prepared`
  have htransfer : ∀ {q A : ℝ}, 0 ≤ q → 0 ≤ A →
      ∃ C_t m_t : ℝ, 0 ≤ C_t ∧ 0 ≤ m_t ∧
        ∀ (βs βt : ℝ), βstar ≤ βs → βstar ≤ βt → |refA ν βs - refA ν βt| ≤ 1 →
          ∀ (gu gv : ℝ → ℝ), Measurable gu → Measurable gv →
            prepFnNorm (refA ν βt) (refP ν βt) C.H C.Jsp C.Kin gu gv ≤ Nin.eval (refA ν βt) →
            (∀ x ≥ 0, |gu x| + |gv x| ≤ Nin.eval (refA ν βt) * (1 + x) ^ 4) →
            PreparedBound (refA ν βs) (refP ν βs) innerC0 C.H C.Jsp C.Kout
                (C_t * (1 + refA ν βs) ^ m_t) gu gv ∧
              ∫ x in Ioi 0, (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw (refA ν βs) x ≤
                C_t * (1 + refA ν βs) ^ m_t * (refP ν βs) ^ (-1 : ℝ) ∧
              ∫ x in Ioi (transferRadius 0 A),
                  (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw (refA ν βs) x ≤
                C_t * (1 + refA ν βs) ^ m_t * (refP ν βs) ^ (-(2 * A)) := by
    intro q A hq hA
    obtain ⟨Ct, mt, hCt, hmt, hT⟩ := prepared_transfer_of_prepared
      (R := 2) (c₀ := innerC0) (H := C.H) (J := C.Jsp) (Kin := C.Kin) (Kout := C.Kout)
      (q₀ := 4) (q := q) (A := A) (K₀ := K₀) (m₀ := m₀) (cP := 4)
      (by norm_num) hH0 hKin0 hKout (by norm_num) hq hA hK₀_nn hm₀_nn (by norm_num)
    refine ⟨Ct, mt, hCt, hmt, fun βs βt hβs hβt hdiff gu gv hgu hgv hprep henv => ?_⟩
    obtain ⟨has, hPs8, hls, hscale_s, _, _⟩ := hprof βs hβs
    obtain ⟨hat, hPt8, hlt, _, hcut_t, _⟩ := hprof βt hβt
    have hNin_le : Nin.eval (refA ν βt) ≤ K₀ * (1 + refA ν βt) ^ m₀ :=
      PosPoly.eval_le_sum_mul_oneAddPow Nin (by linarith)
    have hMt_nn : 0 ≤ K₀ * (1 + refA ν βt) ^ m₀ :=
      mul_nonneg hK₀_nn (Real.rpow_nonneg (by linarith) m₀)
    have hpb := preparedBound_of_prepFnNorm (a := refA ν βt) (P := refP ν βt)
      (by linarith) (by linarith) hH0 C.hJsp hMt_nn hcut_t hgu hgv
      (hprep.trans hNin_le)
      (fun x hx => (henv x hx).trans (mul_le_mul_of_nonneg_right hNin_le (by positivity)))
    have henv_vec : ∀ x, 0 ≤ x →
        √(gu x ^ 2 + gv x ^ 2) ≤ K₀ * (1 + refA ν βt) ^ m₀ * (1 + x) ^ (4 : ℝ) := by
      intro x hx
      have hsq : √(gu x ^ 2 + gv x ^ 2) ≤ |gu x| + |gv x| := by
        rw [Real.sqrt_le_left (by positivity)]
        have : gu x ^ 2 + gv x ^ 2 = |gu x| ^ 2 + |gv x| ^ 2 := by simp [sq_abs]
        rw [this]; nlinarith [abs_nonneg (gu x), abs_nonneg (gv x)]
      have h4 : (1 + x) ^ (4 : ℝ) = (1 + x) ^ (4 : ℕ) := by
        rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
      rw [h4]
      exact hsq.trans ((henv x hx).trans (mul_le_mul_of_nonneg_right hNin_le (by positivity)))
    have hratio1 : refP ν βs / refP ν βt ≤ 2 :=
      Pstar_div_le_two (by linarith) (by linarith) hdiff
    have hratio2 : refP ν βt / refP ν βs ≤ 2 :=
      Pstar_div_le_two (by linarith) (by linarith) (by rwa [abs_sub_comm])
    obtain ⟨h1, _, h3, h4⟩ := hT (by linarith) hdiff (by linarith) (by linarith)
      hratio1 hratio2 hls hlt hscale_s hgu hgv hpb henv_vec
    exact ⟨h1, h3, h4⟩
  -- Base prepared norm polynomial `N` (from `q = 0, A = 0`)
  obtain ⟨C0, m0, hC0, hm0, hT0⟩ := htransfer (q := 0) (A := 0) le_rfl le_rfl
  obtain ⟨N, hN⟩ := oneAddPow_rpow_le_posPoly (4 * C0) m0 (by positivity) hm0
  refine ⟨N, βstar, hβstar_gt1, ?_, ?_⟩
  · -- First conjunct: `prepFnNorm` and weighted `x2Norm` for each `q : ℕ`
    intro q
    obtain ⟨Cq, mq, hCq, hmq, hTq⟩ := htransfer (q := (q : ℝ)) (A := 0) (Nat.cast_nonneg q) le_rfl
    obtain ⟨Nq, hNq⟩ := oneAddPow_rpow_le_posPoly (√Cq) (mq / 2) (Real.sqrt_nonneg _) (by positivity)
    refine ⟨Nq, fun βs βt hβs hβt hdiff _ _ gu gv hgu hgv hprep henv => ?_⟩
    obtain ⟨has, hPs8, _, _, _, hcut_s⟩ := hprof βs hβs
    have hPs0 : 0 < refP ν βs := by linarith
    have has0 : 0 ≤ refA ν βs := by linarith
    constructor
    · -- `prepFnNorm` bound using `hT0`
      have hpb0 := (hT0 βs βt hβs hβt hdiff gu gv hgu hgv hprep henv).1
      have hle := prepFnNorm_of_preparedBound hPs0
        (mul_nonneg hC0 (Real.rpow_nonneg (by linarith) m0)) hcut_s hpb0
      exact hle.trans (by
        have := hN (refA ν βs) has0
        linarith)
    · -- Weighted `x2Norm` bound using `hTq`
      have hint_q := (hTq βs βt hβs hβt hdiff gu gv hgu hgv hprep henv).2.1
      unfold x2Norm
      have heq_int :
          (∫ x in Ioi (0 : ℝ), (((1 + x) ^ q * gu x) ^ 2 + ((1 + x) ^ q * gv x) ^ 2) *
            gw (refA ν βs) x) =
          ∫ x in Ioi (0 : ℝ), (1 + x) ^ (2 * (q : ℝ)) * (gu x ^ 2 + gv x ^ 2) *
            gw (refA ν βs) x := by
        refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
        have hx0 : 0 ≤ x := le_of_lt hx
        have h2q : (1 + x) ^ (2 * (q : ℝ)) = ((1 + x) ^ q) ^ 2 := by
          rw [show (2 * (q : ℝ)) = ((2 * q : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_natCast, pow_mul']
        rw [h2q]; ring
      rw [heq_int]
      have hsqrt : √(Cq * (1 + refA ν βs) ^ mq * (refP ν βs) ^ (-1 : ℝ)) =
          √Cq * (1 + refA ν βs) ^ (mq / 2) / √(refP ν βs) := by
        rw [Real.sqrt_mul (mul_nonneg hCq (Real.rpow_nonneg (by linarith) mq)),
          Real.sqrt_mul hCq, Real.rpow_neg_one, Real.sqrt_inv, ← div_eq_mul_inv]
        congr 2
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]
        ring_nf
      calc √(∫ x in Ioi (0 : ℝ), (1 + x) ^ (2 * (q : ℝ)) * (gu x ^ 2 + gv x ^ 2) *
              gw (refA ν βs) x)
          ≤ √(Cq * (1 + refA ν βs) ^ mq * (refP ν βs) ^ (-1 : ℝ)) := Real.sqrt_le_sqrt hint_q
        _ = √Cq * (1 + refA ν βs) ^ (mq / 2) / √(refP ν βs) := hsqrt
        _ ≤ Nq.eval (refA ν βs) / √(refP ν βs) :=
            div_le_div_of_nonneg_right (hNq (refA ν βs) has0) (Real.sqrt_nonneg _)
  · -- Second conjunct: remote tail bound for each `A > 0`
    intro A hA
    obtain ⟨CA, mA, hCA, hmA, hTA⟩ := htransfer (q := 0) (A := A) le_rfl hA.le
    obtain ⟨NA, hNA⟩ := oneAddPow_rpow_le_posPoly (√CA) (mA / 2) (Real.sqrt_nonneg _) (by positivity)
    have hRA_pos : 0 < transferRadius 0 A := by
      unfold transferRadius
      have := Real.sqrt_nonneg (2 * 0 + 2 * A)
      linarith
    refine ⟨transferRadius 0 A, NA, hRA_pos, fun βs βt hβs hβt hdiff _ _ gu gv hgu hgv hprep henv => ?_⟩
    obtain ⟨has, hPs8, _, _, _, _⟩ := hprof βs hβs
    have hPs0 : 0 < refP ν βs := by linarith
    have has0 : 0 ≤ refA ν βs := by linarith
    have hint_A := (hTA βs βt hβs hβt hdiff gu gv hgu hgv hprep henv).2.2
    simp only [mul_zero, Real.rpow_zero, one_mul] at hint_A
    have hsqrt : √(CA * (1 + refA ν βs) ^ mA * (refP ν βs) ^ (-(2 * A))) =
        √CA * (1 + refA ν βs) ^ (mA / 2) * (refP ν βs) ^ (-A) := by
      rw [Real.sqrt_mul (mul_nonneg hCA (Real.rpow_nonneg (by linarith) mA)),
        Real.sqrt_mul hCA]
      congr 1
      · congr 1
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]; ring_nf
      · rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hPs0.le]; ring_nf
    calc √(∫ x in Ioi (transferRadius 0 A), (gu x ^ 2 + gv x ^ 2) * gw (refA ν βs) x)
        ≤ √(CA * (1 + refA ν βs) ^ mA * (refP ν βs) ^ (-(2 * A))) := Real.sqrt_le_sqrt hint_A
      _ = √CA * (1 + refA ν βs) ^ (mA / 2) * (refP ν βs) ^ (-A) := hsqrt
      _ ≤ NA.eval (refA ν βs) * (refP ν βs) ^ (-A) :=
          mul_le_mul_of_nonneg_right (hNA (refA ν βs) has0) (Real.rpow_nonneg hPs0.le (-A))

end ThermoBlowup.Dyn.VI
