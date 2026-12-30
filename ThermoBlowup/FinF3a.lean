/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track F (File 3a): Elementary norm/pin/residual helpers and `central_mode_transfer_final`

Split out from `FinF3.lean` to keep per-file compilation fast and peak RSS well below 5.5 GiB.
-/
import ThermoBlowup.FinF2
import ThermoBlowup.CentralCompat
import ThermoBlowup.ExactProjected

open Real Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff

namespace ThermoBlowup.Dyn.Final.F

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.PF ThermoBlowup.Dyn.V
open ThermoBlowup.Dyn.Final.S
open ThermoBlowup.Modes
open ThermoBlowup.CentralCol
open ThermoBlowup.FrameCol
open ThermoBlowup.FastCol

/-! ### 1. Elementary norm, Gaussian, pin, and `artResPt` linearity helpers -/

/-- Passing a pointwise bound `|f x| ≤ g x` from `x > 0` to `x ≥ 0` by continuity. -/
private lemma abs_le_of_pos_bound {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x > 0, |f x| ≤ g x) : ∀ x ≥ 0, |f x| ≤ g x := fun x hx => by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · exact le_of_tendsto_of_tendsto (hf.abs.tendsto 0 |>.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
      (hg.tendsto 0 |>.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
      (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => h t ht)
  · exact h x hpos

/-- `|S.psiFn i u v| ≤ ‖S.psi i‖ * x2Norm a u v` whenever `u, v ∈ L²(ouMeasure a)`. -/
lemma psiFn_abs_le_opNorm_x2Norm {ν β : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β (refA ν β)} (S : FiveModeData ν β (refA ν β) wPin D)
    (i : ModeIdx) {u v : ℝ → ℝ}
    (hmu : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure (refA ν β)))
    (hmv : MemLp (fun x => (v x : ℂ)) 2 (ouMeasure (refA ν β))) :
    |S.psiFn i u v| ≤ ‖S.psi i‖ * x2Norm (refA ν β) u v := by
  unfold FiveModeData.psiFn
  calc |(S.psi i (R10.toLpOU (refA ν β) (fun x => (u x : ℂ)),
          R10.toLpOU (refA ν β) (fun x => (v x : ℂ)))).re|
      ≤ ‖S.psi i (R10.toLpOU (refA ν β) (fun x => (u x : ℂ)),
          R10.toLpOU (refA ν β) (fun x => (v x : ℂ)))‖ := Complex.abs_re_le_norm _
    _ ≤ ‖S.psi i‖ * ‖(R10.toLpOU (refA ν β) (fun x => (u x : ℂ)),
          R10.toLpOU (refA ν β) (fun x => (v x : ℂ)))‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖S.psi i‖ * x2Norm (refA ν β) u v :=
        mul_le_mul_of_nonneg_left (norm_toX2_le_x2Norm D.ha hmu hmv) (norm_nonneg _)

/-- Gaussian tail bound `√(gw a X₀) ≤ (N + 1)^(⌈r⌉) * P₀^(-r)` from `(H1)` `P₀ * gw a₀ 1 ≤ N`. -/
lemma sqrt_gw_le_rpow_of_H1 {a₀ a P₀ N X₀ r : ℝ}
    (ha₀ : 0 < a₀) (ha_le : a₀ ≤ a) (hP₀ : 0 < P₀) (hN : 0 ≤ N)
    (hH1 : P₀ * gw a₀ 1 ≤ N) (hr : 0 ≤ r) (hsq : 2 * r ≤ X₀ ^ 2) :
    √(gw a X₀) ≤ (N + 1) ^ (Nat.ceil r) * P₀ ^ (-r) := by
  have hgw_le : gw a X₀ ≤ gw a₀ X₀ := by
    unfold gw; apply Real.exp_le_exp.mpr
    have h1 := mul_le_mul_of_nonneg_right ha_le (sq_nonneg X₀)
    linarith only [h1]
  have hsqrt_eq : √(gw a₀ X₀) = (gw a₀ 1) ^ (X₀ ^ 2 / 2) := by
    unfold gw
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul, ← Real.exp_mul]
    congr 1; ring
  have hgw1_pos : 0 < gw a₀ 1 := gw_pos a₀ 1
  have hgw1_le1 : gw a₀ 1 ≤ 1 := by
    unfold gw; rw [Real.exp_le_one_iff]; nlinarith only [ha₀]
  have hstep1 : (gw a₀ 1) ^ (X₀ ^ 2 / 2) ≤ (gw a₀ 1) ^ r :=
    Real.rpow_le_rpow_of_exponent_ge hgw1_pos hgw1_le1 (by linarith only [hsq])
  have hgw1_div : gw a₀ 1 ≤ (N + 1) / P₀ := by
    rw [le_div_iff₀ hP₀]; linarith only [hH1]
  have hstep2 : (gw a₀ 1) ^ r ≤ ((N + 1) / P₀) ^ r :=
    Real.rpow_le_rpow hgw1_pos.le hgw1_div hr
  have hstep3 : ((N + 1) / P₀) ^ r = (N + 1) ^ r * P₀ ^ (-r) := by
    rw [Real.div_rpow (by linarith only [hN]) hP₀.le, div_eq_mul_inv, ← Real.rpow_neg hP₀.le]
  have hstep4 : (N + 1) ^ r ≤ (N + 1) ^ (Nat.ceil r) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hN]) (Nat.le_ceil r)
  calc √(gw a X₀) ≤ √(gw a₀ X₀) := Real.sqrt_le_sqrt hgw_le
    _ = (gw a₀ 1) ^ (X₀ ^ 2 / 2) := hsqrt_eq
    _ ≤ (gw a₀ 1) ^ r := hstep1
    _ ≤ (N + 1) ^ r * P₀ ^ (-r) := hstep3 ▸ hstep2
    _ ≤ (N + 1) ^ (Nat.ceil r) * P₀ ^ (-r) :=
        mul_le_mul_of_nonneg_right hstep4 (Real.rpow_nonneg hP₀.le _)

/-- Exact linearity of `CentralCol.toX2` on `L²(ouMeasure a)` pairs. -/
lemma toX2_sub_const_mul {a : ℝ} (c : ℝ) {u₁ v₁ u₂ v₂ : ℝ → ℝ}
    (hmu₁ : MemLp (fun x => (u₁ x : ℂ)) 2 (ouMeasure a))
    (hmv₁ : MemLp (fun x => (v₁ x : ℂ)) 2 (ouMeasure a))
    (hmu₂ : MemLp (fun x => (u₂ x : ℂ)) 2 (ouMeasure a))
    (hmv₂ : MemLp (fun x => (v₂ x : ℂ)) 2 (ouMeasure a)) :
    CentralCol.toX2 a (fun x => u₁ x - c * u₂ x) (fun x => v₁ x - c * v₂ x) =
      CentralCol.toX2 a u₁ v₁ - (c : ℂ) • CentralCol.toX2 a u₂ v₂ := by
  have hmu : MemLp (fun x => ((u₁ x - c * u₂ x : ℝ) : ℂ)) 2 (ouMeasure a) :=
    (hmu₁.sub (hmu₂.const_mul (c : ℂ))).ae_eq
      (Eventually.of_forall fun x => by simp [Complex.ofReal_sub, Complex.ofReal_mul])
  have hmv : MemLp (fun x => ((v₁ x - c * v₂ x : ℝ) : ℂ)) 2 (ouMeasure a) :=
    (hmv₁.sub (hmv₂.const_mul (c : ℂ))).ae_eq
      (Eventually.of_forall fun x => by simp [Complex.ofReal_sub, Complex.ofReal_mul])
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sub, Prod.smul_fst, CentralCol.toX2]
    apply Lp.ext
    set f1 : HSpace a := R10.toLpOU a (fun x => (u₁ x : ℂ))
    set f2 : HSpace a := R10.toLpOU a (fun x => (u₂ x : ℂ))
    filter_upwards [Lp.coeFn_sub f1 ((c : ℂ) • f2), Lp.coeFn_smul (c : ℂ) f2,
      R10.toLpOU_coeFn_of_memLp hmu, R10.toLpOU_coeFn_of_memLp hmu₁,
      R10.toLpOU_coeFn_of_memLp hmu₂] with x hs hsm h0 h1 h2
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hs hsm ⊢
    rw [hs, hsm, h0, h1, h2]; push_cast; ring
  · simp only [Prod.snd_sub, Prod.smul_snd, CentralCol.toX2]
    apply Lp.ext
    set f1 : HSpace a := R10.toLpOU a (fun x => (v₁ x : ℂ))
    set f2 : HSpace a := R10.toLpOU a (fun x => (v₂ x : ℂ))
    filter_upwards [Lp.coeFn_sub f1 ((c : ℂ) • f2), Lp.coeFn_smul (c : ℂ) f2,
      R10.toLpOU_coeFn_of_memLp hmv, R10.toLpOU_coeFn_of_memLp hmv₁,
      R10.toLpOU_coeFn_of_memLp hmv₂] with x hs hsm h0 h1 h2
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hs hsm ⊢
    rw [hs, hsm, h0, h1, h2]; push_cast; ring

/-- Exact linearity of `S.psiFn`, `artResPtU`, and `artResPtV` on `PolyC3Neumann` pairs. -/
lemma artResPt_sub_const_mul {ν β : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β (refA ν β)} (S : FiveModeData ν β (refA ν β) wPin D)
    (lamStar c : ℝ) {u₁ v₁ u₂ v₂ : ℝ → ℝ}
    (hu₁ : PolyC3Neumann u₁) (hv₁ : PolyC3Neumann v₁)
    (hu₂ : PolyC3Neumann u₂) (hv₂ : PolyC3Neumann v₂) :
    (∀ k : ModeIdx, S.psiFn k (fun x => u₁ x - c * u₂ x) (fun x => v₁ x - c * v₂ x) =
      S.psiFn k u₁ v₁ - c * S.psiFn k u₂ v₂) ∧
    (∀ x : ℝ, artResPtU S lamStar (fun t => u₁ t - c * u₂ t) (fun t => v₁ t - c * v₂ t) x =
      artResPtU S lamStar u₁ v₁ x - c * artResPtU S lamStar u₂ v₂ x) ∧
    (∀ x : ℝ, artResPtV S lamStar (fun t => u₁ t - c * u₂ t) (fun t => v₁ t - c * v₂ t) x =
      artResPtV S lamStar u₁ v₁ x - c * artResPtV S lamStar u₂ v₂ x) := by
  have hmu₁ := memLp_poly_of_contOn D.ha hu₁.contDiff.continuous.continuousOn hu₁.poly0
  have hmv₁ := memLp_poly_of_contOn D.ha hv₁.contDiff.continuous.continuousOn hv₁.poly0
  have hmu₂ := memLp_poly_of_contOn D.ha hu₂.contDiff.continuous.continuousOn hu₂.poly0
  have hmv₂ := memLp_poly_of_contOn D.ha hv₂.contDiff.continuous.continuousOn hv₂.poly0
  have hpsi : ∀ k : ModeIdx, S.psiFn k (fun x => u₁ x - c * u₂ x) (fun x => v₁ x - c * v₂ x) =
      S.psiFn k u₁ v₁ - c * S.psiFn k u₂ v₂ := fun k => by
    unfold FiveModeData.psiFn
    change (S.psi k (CentralCol.toX2 (refA ν β) (fun x => u₁ x - c * u₂ x)
      (fun x => v₁ x - c * v₂ x))).re = _
    rw [toX2_sub_const_mul c hmu₁ hmv₁ hmu₂ hmv₂, map_sub, map_smul, Complex.sub_re,
      smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    dsimp only [CentralCol.toX2]
    ring
  have hdu1 : deriv (fun t => u₁ t - c * u₂ t) = fun t => deriv u₁ t - c * deriv u₂ t := by
    funext t
    exact ((hu₁.contDiff.differentiable (by norm_num) t).hasDerivAt.fun_sub
      ((hu₂.contDiff.differentiable (by norm_num) t).hasDerivAt.const_mul c)).deriv
  have hdv1 : deriv (fun t => v₁ t - c * v₂ t) = fun t => deriv v₁ t - c * deriv v₂ t := by
    funext t
    exact ((hv₁.contDiff.differentiable (by norm_num) t).hasDerivAt.fun_sub
      ((hv₂.contDiff.differentiable (by norm_num) t).hasDerivAt.const_mul c)).deriv
  have hdu2 : ∀ x, deriv (deriv (fun t => u₁ t - c * u₂ t)) x =
      deriv (deriv u₁) x - c * deriv (deriv u₂) x := fun x => by
    rw [hdu1]
    exact ((hu₁.contDiff1.differentiable one_ne_zero x).hasDerivAt.fun_sub
      ((hu₂.contDiff1.differentiable one_ne_zero x).hasDerivAt.const_mul c)).deriv
  have hdv2 : ∀ x, deriv (deriv (fun t => v₁ t - c * v₂ t)) x =
      deriv (deriv v₁) x - c * deriv (deriv v₂) x := fun x => by
    rw [hdv1]
    exact ((hv₁.contDiff1.differentiable one_ne_zero x).hasDerivAt.fun_sub
      ((hv₂.contDiff1.differentiable one_ne_zero x).hasDerivAt.const_mul c)).deriv
  refine ⟨hpsi, fun x => ?_, fun x => ?_⟩
  · unfold artResPtU linOpPtU
    rw [hdu2 x, hdu1, hpsi .weak, hpsi .amp]; ring
  · unfold artResPtV linOpPtV
    rw [hdv2 x, hdv1, hpsi .weak, hpsi .amp]; ring

/-- If `v = 0` on `[0, 2]` and `|innerC0| + 1 ≤ refP ν β`, then `pinFnAt wPin ν β u v = 0`. -/
lemma pinFnAt_eq_zero_of_support {ν β : ℝ} {wPin : ℝ → ℝ} (hω : IsPinWeight wPin)
    (hP : 0 < refP ν β) (hPc : |innerC0| + 1 ≤ refP ν β) {u v : ℝ → ℝ}
    (hv : ∀ x ∈ Icc (0 : ℝ) 2, v x = 0) :
    pinFnAt wPin ν β u v = 0 := by
  unfold pinFnAt pinRaw
  have hint : ∫ x in Ioi (0 : ℝ), wPin (innerC0 + refP ν β * (x - 1)) * v x = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
    by_cases hη : 1 ≤ |innerC0 + refP ν β * (x - 1)|
    · rw [hω.2.1 _ hη, zero_mul]
    · push Not at hη
      have h1 : innerC0 + refP ν β * (x - 1) ≤ 1 := (abs_lt.mp hη).2.le
      have hx2 : x ≤ 2 := by
        have hc0 : -innerC0 ≤ |innerC0| := neg_le_abs innerC0
        have hmul : refP ν β * (x - 1) ≤ refP ν β * 1 := by linarith only [h1, hc0, hPc]
        have hle := le_of_mul_le_mul_left hmul hP
        linarith only [hle]
      rw [hv x ⟨hx0, hx2⟩, mul_zero]
  rw [hint, mul_zero, zero_div]

/-- Local pin bound for `pinFnAt wPin ν β u v` via `CentralCol.pin_local_family`. -/
theorem pinFnAt_abs_le_of_pinCLM {wPin : ℝ → ℝ} (hω : IsPinWeight wPin) :
    ∃ (Cpin β_pin : ℝ), 1 ≤ Cpin ∧
      ∀ β ≥ β_pin, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
        ∀ (u v : ℝ → ℝ) (S : ℝ),
          MemLp (fun x => (v x : ℂ)) 2 (ouMeasure (refA ν β)) →
          (∀ x, |innerC0 + refP ν β * (x - 1)| ≤ 1 → |v x| ≤ S) →
          |pinFnAt wPin ν β u v| ≤ Cpin * S / refP ν β := by
  obtain ⟨Cpin, hCpin1, β_pl, hpl⟩ := CentralCol.pin_local_family hω
  obtain ⟨β_cf, hcf⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  refine ⟨Cpin, max β_pl β_cf, hCpin1, fun β hβ ν hν u v S hmv hS => ?_⟩
  have hP0 : 0 < refP ν β := by
    have hP8 : (10 : ℝ) ^ 8 ≤ refP ν β := (hcf β ((le_max_right _ _).trans hβ) ν hν).hPb
    linarith only [hP8]
  have hU_ae : ((CentralCol.toX2 (refA ν β) u v).2 : ℝ → ℂ) =ᵐ[ouMeasure (refA ν β)]
      fun x => (v x : ℂ) := R10.toLpOU_coeFn_of_memLp hmv
  have hclm := (hpl β ((le_max_left _ _).trans hβ) ν hν hP0).2
    (CentralCol.toX2 (refA ν β) u v) (fun x => (v x : ℂ)) S hU_ae
    (fun x hx => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hS x hx)
  have heq : R10.pinCLM (refA ν β) wPin (refP ν β) (profW' ν β) hP0 hω.1.continuous hω.2.1
      (CentralCol.toX2 (refA ν β) u v) = ((pinFnAt wPin ν β u v : ℝ) : ℂ) := by
    rw [CentralCol.pinCLM_eq_of_ae hP0 hω.1.continuous hω.2.1 hU_ae, R10.pinRawC_ofReal]
    unfold pinFnAt; push_cast; rfl
  rw [heq, Complex.norm_real, Real.norm_eq_abs] at hclm
  exact hclm

/-! ### 2. Central-mode transfer from `β₀` to `β ≥ β₀` -/

set_option maxHeartbeats 1600000 in
/-- Uniform `pinFnAt`, `x2Norm`, and pointwise `(λ_* - 𝒜_β)` bounds on the initial central modes
`(S₀.phiU i, S₀.phiV i)` (`i ∈ centralModes`) at every later profile `β ≥ β₀`. -/
theorem central_mode_transfer_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (C : CutsData) :
    ∃ (Nc : PosPoly) (βstar : ℝ), Φ.β₁ ≤ βstar ∧
      ∀ β₀ β (hβ₀ : Φ.β₁ ≤ β₀) (hβ : Φ.β₁ ≤ β), βstar ≤ β₀ → β₀ ≤ β →
        let a₀ := refA ν β₀
        let P₀ := refP ν β₀
        let S₀ := Φ.PF.five β₀ hβ₀
        let a := refA ν β
        let P := refP ν β
        let S := Φ.PF.five β hβ
        ∀ i ∈ centralModes,
          (P * |pinFnAt wPin ν β (S₀.phiU i) (S₀.phiV i)| +
            √P * x2Norm a (S₀.phiU i) (S₀.phiV i) ≤
            P₀ ^ 3 * (P / P₀) ^ (C.H + 4)) ∧
          ∀ lamStar ∈ Icc (a / 2) (3 * a),
            ∀ x ≥ 0,
              |artResPtU S lamStar (S₀.phiU i) (S₀.phiV i) x| +
                |artResPtV S lamStar (S₀.phiU i) (S₀.phiV i) x| ≤
                Nc.eval a₀ * P ^ 4 * (1 + x) ^ 2 := by
  have hν1 : 1 / 2 ≤ ν := Φ.hν1
  have hν2 : ν < 1 := Φ.hν2
  have hν0 : 0 < ν := by linarith only [hν1]
  have hL2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith only [hν1]
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨β_mono, hβ_mono_min, hmono⟩ := refA_refP_mono_final Φ
  obtain ⟨β_pm, _, hpm⟩ := profile_and_modes_polyC3_final Φ
  obtain ⟨Cmb, nmb, β_mb, hCmb1, hmb⟩ := Φ.isNamed.mode_bounds
  obtain ⟨β_cl, hcl⟩ := Φ.isNamed.columns_classical
  obtain ⟨_, _, β_eb, _, heb⟩ := Φ.isNamed.named.central.eig
  let Ml : ℝ := 1
  have hMl : 0 < Ml := one_pos
  obtain ⟨Npsi, β_psi, _, hpsi⟩ := psi_opNorm_bounds_final Φ
  obtain ⟨β_E, hE73⟩ := profE_profEF_le_73_Psq
  obtain ⟨β_hp, hhp⟩ := hot_profile_family canonColdFamily (B := 1) one_pos
  obtain ⟨β_cf, hcf⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨Cpin, β_pin, hCpin1, hpin⟩ := pinFnAt_abs_le_of_pinCLM Φ.hwPin
  -- Constant `I₁ = ∫₀^∞ (1 + t)^2 gw 1 t dt`
  set I1 : ℝ := ∫ t in Ioi (0 : ℝ), (1 + t) ^ (2 * 1) * gw 1 t
  have hI1_nn : 0 ≤ I1 := setIntegral_nonneg measurableSet_Ioi fun t ht =>
    mul_nonneg (pow_nonneg (by linarith only [mem_Ioi.mp ht]) _) (gw_pos 1 t).le
  -- Polynomials to absorb `a`-factors into `P` via `exists_poly_le_exp_half`
  let P_a1 : PosPoly := PosPoly.oneAddPow 1 one_pos nmb
  let P_cent : PosPoly :=
    ((PosPoly.oneAddPow 1 one_pos (nmb + 1)).mul Npsi)
  obtain ⟨A1, _, hA1⟩ := Dyn.VIIC.exists_poly_le_exp_half P_a1 ((3 * Cpin + √I1 + 1) * Cmb * 2)
  obtain ⟨A2, _, hA2⟩ := Dyn.VIIC.exists_poly_le_exp_half P_cent ((Ml + 1) * Cmb * (√I1 + 1) + 1)
  set A_req : ℝ := max (max A1 A2) 100
  obtain ⟨β_A, hβ_A⟩ := eventually_atTop.mp
    ((tendsto_log_atTop.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 2)).eventually_ge_atTop A_req)
  let C_nc : ℝ := (1000 * (1 + Ml) + 300) * Cmb
  let Nc : PosPoly := PosPoly.oneAddPow C_nc (by positivity) (nmb + 1)
  set βstar : ℝ :=
    max (max (max β_mono β_pm) (max β_mb β_cl))
      (max (max (max β_eb β_psi) (max β_E β_hp))
        (max (max β_cf β_pin) (max β_A (Real.exp (2 * |innerC0| + 4)))))
  refine ⟨Nc, βstar,
    hβ_mono_min.trans (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)),
    fun β₀ β hβ₀ hβ hβ₀s hβ_ge => ?_⟩
  have hβs : βstar ≤ β := hβ₀s.trans hβ_ge
  have ext : ∀ b : ℝ, b ≤ βstar → b ≤ β₀ ∧ b ≤ β := fun b hb => ⟨hb.trans hβ₀s, hb.trans hβs⟩
  have hβ_mono' := (ext β_mono (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))).1
  have hβ_pm' := ext β_pm (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
  have hβ_mb' := ext β_mb (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
  have hβ_cl' := ext β_cl (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
  have hβ_eb' := ext β_eb ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_right _ _))
  have hβ_psi' := ext β_psi ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_right _ _))
  have hβ_E' := ext β_E ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (le_max_right _ _))
  have hβ_hp' := ext β_hp ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (le_max_right _ _))
  have hβ_cf' := ext β_cf (((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hβ_pin' := ext β_pin (((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hβ_A' := ext β_A (((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hβ_c0 := ext (Real.exp (2 * |innerC0| + 4))
    (((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans (le_max_right _ _)))
  let a₀ := refA ν β₀
  let P₀ := refP ν β₀
  let S₀ := Φ.PF.five β₀ hβ₀
  let D₀ := Φ.PF.coupled β₀ hβ₀
  let a := refA ν β
  let P := refP ν β
  let S := Φ.PF.five β hβ
  have ⟨ha_mono, hP_mono⟩ := hmono β₀ β hβ_mono' hβ_ge
  have hCF₀ := hcf β₀ hβ_cf'.1 ν hνI
  have hCF := hcf β hβ_cf'.2 ν hνI
  have ha₀50 : (50000 : ℝ) ≤ a₀ := hCF₀.ha
  have ha₀0 : 0 < a₀ := by linarith only [ha₀50]
  have ha₀1 : 1 ≤ a₀ := by linarith only [ha₀50]
  have ha50 : (50000 : ℝ) ≤ a := hCF.ha
  have ha0 : 0 < a := by linarith only [ha50]
  have ha1 : 1 ≤ a := by linarith only [ha50]
  have hP₀8 : (10 : ℝ) ^ 8 ≤ P₀ := hCF₀.hPb
  have hP₀0 : 0 < P₀ := by linarith only [hP₀8]
  have hP₀1 : 1 ≤ P₀ := by linarith only [hP₀8]
  have hP8 : (10 : ℝ) ^ 8 ≤ P := hCF.hPb
  have hP0 : 0 < P := by linarith only [hP8]
  have hP1 : 1 ≤ P := by linarith only [hP8]
  have ha_le_P : a ≤ P := by
    have h1 : Real.exp (a / 2) ≤ P := hCF.hexpP
    have h3 : 1 + a / 2 + (a / 2) ^ 2 / 2 ≤ Real.exp (a / 2) := by
      have := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ a / 2) 3
      simp [Finset.sum_range_succ, Nat.factorial] at this; linarith only [this]
    nlinarith only [h1, h3, ha50]
  have ha₀_le_P₀ : a₀ ≤ P₀ := by
    have h1 : Real.exp (a₀ / 2) ≤ P₀ := hCF₀.hexpP
    have h3 : 1 + a₀ / 2 + (a₀ / 2) ^ 2 / 2 ≤ Real.exp (a₀ / 2) := by
      have := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ a₀ / 2) 3
      simp [Finset.sum_range_succ, Nat.factorial] at this; linarith only [this]
    nlinarith only [h1, h3, ha₀50]
  have ha₀_ge_A : A_req ≤ a₀ := by
    have hlogβ_nn : 0 ≤ Real.log β₀ := by have := hCF₀.hlogβ; linarith only [this]
    have h1a : Real.log β₀ ≤ a₀ := hCF₀.hloga
    have h1 : (1 / 2 : ℝ) * Real.log β₀ ≤ a₀ := by linarith only [h1a, hlogβ_nn]
    have h2 : A_req ≤ Real.log β₀ * (1 / 2) := hβ_A β₀ hβ_A'.1
    linarith only [h1, h2]
  have ha_ge_A : A_req ≤ a := ha₀_ge_A.trans ha_mono
  have hA1_bd : (3 * Cpin + √I1 + 1) * Cmb * 2 * (1 + a₀) ^ nmb ≤ P₀ := by
    have h1 := hA1 a₀ (((le_max_left _ _).trans (le_max_left _ _)).trans ha₀_ge_A)
    have h2 : Real.exp (a₀ / 2) ≤ P₀ := hCF₀.hexpP
    simp only [P_a1, PosPoly.eval_oneAddPow, one_mul] at h1
    linarith only [h1, h2]
  have hA2_bd : ((Ml + 1) * Cmb * (√I1 + 1) + 1) * ((1 + a) ^ (nmb + 1) * Npsi.eval a) ≤ P := by
    have h1 := hA2 a (((le_max_right _ _).trans (le_max_left _ _)).trans ha_ge_A)
    have h2 : Real.exp (a / 2) ≤ P := hCF.hexpP
    simp only [P_cent, PosPoly.eval_mul, PosPoly.eval_oneAddPow, one_mul] at h1
    linarith only [h1, h2]
  have hP_c0 : |innerC0| + 1 ≤ P := by
    have h1 : Real.exp (2 * |innerC0| + 4) ≤ β := hβ_c0.2
    have h2 : 2 * |innerC0| + 4 + 1 ≤ Real.exp (2 * |innerC0| + 4) := by
      linarith only [Real.add_one_le_exp (2 * |innerC0| + 4)]
    have h3 : β ≤ P := hCF.hPβ
    linarith only [h1, h2, h3, abs_nonneg innerC0]
  have hμ_le_P : refMu ν β ≤ P := by
    have hμa : refMu ν β / a ≤ 1 / 4 := (hhp β hβ_hp'.2 ν hνI).1
    have h1 : refMu ν β ≤ a / 4 := by have := (div_le_iff₀ ha0).mp hμa; linarith only [this]
    linarith only [h1, ha_le_P, ha0]
  have hμ₀_le_P₀ : refMu ν β₀ ≤ P₀ := by
    have hμa : refMu ν β₀ / a₀ ≤ 1 / 4 := (hhp β₀ hβ_hp'.1 ν hνI).1
    have h1 : refMu ν β₀ ≤ a₀ / 4 := by have := (div_le_iff₀ ha₀0).mp hμa; linarith only [this]
    linarith only [h1, ha₀_le_P₀, ha₀0]
  obtain ⟨_, _, _, hphi₀_p⟩ := hpm β₀ hβ₀ hβ_pm'.1
  dsimp only
  intro i hi
  have hphi_contU : Continuous (S₀.phiU i) := (hphi₀_p i).1.contDiff.continuous
  have hphi_contV : Continuous (S₀.phiV i) := (hphi₀_p i).2.contDiff.continuous
  have hphi_memU : MemLp (fun x => (S₀.phiU i x : ℂ)) 2 (ouMeasure a) :=
    memLp_poly_of_contOn ha0 hphi_contU.continuousOn (hphi₀_p i).1.poly0
  have hphi_memV : MemLp (fun x => (S₀.phiV i x : ℂ)) 2 (ouMeasure a) :=
    memLp_poly_of_contOn ha0 hphi_contV.continuousOn (hphi₀_p i).2.poly0
  -- Part 1: `P * |pinFnAt| + √P * x2Norm ≤ P₀^3 * (P / P₀)^(C.H + 4)`
  have hx2_phi : x2Norm a (S₀.phiU i) (S₀.phiV i) ≤ Cmb * a₀ ^ nmb * P₀ * √I1 := by
    have h := x2Norm_tail_poly_le (a := a) (X₀ := 0) (M := Cmb * a₀ ^ nmb * P₀) 1 ha1 le_rfl
      (by positivity) hphi_contU.continuousOn hphi_contV.continuousOn
      (fun x hx => by exfalso; linarith only [hx.1, hx.2])
      (fun x hx => by simpa only [pow_one] using (hmb β₀ hβ₀ hβ_mb'.1 i x hx).1)
    have hgw0 : gw a 0 = 1 := by unfold gw; simp
    rw [hgw0, Real.sqrt_one, mul_one, add_zero, one_pow, mul_one] at h
    exact h
  have hpin_phi : P * |pinFnAt wPin ν β (S₀.phiU i) (S₀.phiV i)| ≤ 3 * Cpin * Cmb * a₀ ^ nmb * P₀ := by
    have h1 := hpin β hβ_pin'.2 ν hνI (S₀.phiU i) (S₀.phiV i) (3 * Cmb * a₀ ^ nmb * P₀) hphi_memV
      (fun x hx => by
        have hpos : 0 ≤ x := by
          have hlo : -1 ≤ innerC0 + P * (x - 1) := (abs_le.mp hx).1
          have hc0 : innerC0 ≤ |innerC0| := le_abs_self innerC0
          have hmul : -P ≤ P * (x - 1) := by linarith only [hlo, hc0, hP_c0]
          have hle := le_of_mul_le_mul_left (show P * (-1) ≤ P * (x - 1) by linarith only [hmul]) hP0
          linarith only [hle]
        have hx2 : x ≤ 2 := by
          have hhi : innerC0 + P * (x - 1) ≤ 1 := (abs_le.mp hx).2
          have hc0 : -innerC0 ≤ |innerC0| := neg_le_abs innerC0
          have hmul : P * (x - 1) ≤ P * 1 := by linarith only [hhi, hc0, hP_c0]
          have hle := le_of_mul_le_mul_left hmul hP0
          linarith only [hle]
        have hmb1 := (hmb β₀ hβ₀ hβ_mb'.1 i x hpos).1
        have hv : |S₀.phiV i x| ≤ Cmb * a₀ ^ nmb * P₀ * (1 + x) := by linarith only [hmb1, abs_nonneg (S₀.phiU i x)]
        have h1x : 1 + x ≤ 3 := by linarith only [hx2]
        have hnn : 0 ≤ Cmb * a₀ ^ nmb * P₀ := by positivity
        nlinarith only [hv, h1x, hnn])
    have h2 := mul_le_mul_of_nonneg_left h1 hP0.le
    rw [mul_div_cancel₀ _ hP0.ne'] at h2
    linarith only [h2]
  have hpart1 : P * |pinFnAt wPin ν β (S₀.phiU i) (S₀.phiV i)| +
      √P * x2Norm a (S₀.phiU i) (S₀.phiV i) ≤ P₀ ^ 3 * (P / P₀) ^ (C.H + 4) := by
    have hPP₀ : 1 ≤ P / P₀ := (one_le_div hP₀0).mpr hP_mono
    have hrat_ge1 : 1 ≤ (P / P₀) ^ (C.H + 4) := Real.one_le_rpow hPP₀ (by linarith only [C.hH])
    have hsqrt_le : √P ≤ P₀ * (P / P₀) ^ (C.H + 4) := by
      have h1 : √P = √P₀ * √(P / P₀) := by rw [← Real.sqrt_mul hP₀0.le, mul_div_cancel₀ _ hP₀0.ne']
      have h2 : √P₀ ≤ P₀ := by
        have := Real.sqrt_le_sqrt (show P₀ ≤ P₀ ^ 2 by nlinarith only [hP₀1])
        rwa [Real.sqrt_sq hP₀0.le] at this
      have h3 : √(P / P₀) ≤ (P / P₀) ^ (C.H + 4) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hPP₀ (by linarith only [C.hH])
      rw [h1]; exact mul_le_mul h2 h3 (Real.sqrt_nonneg _) hP₀0.le
    have ha_le_1a : a₀ ^ nmb ≤ (1 + a₀) ^ nmb := pow_le_pow_left₀ ha₀0.le (by linarith only) nmb
    have hcoef_le : (3 * Cpin + √I1) * Cmb * a₀ ^ nmb ≤ P₀ / 2 := by
      have h1 : (3 * Cpin + √I1) * Cmb * a₀ ^ nmb ≤ (3 * Cpin + √I1 + 1) * Cmb * (1 + a₀) ^ nmb := by
        have hnn : 0 ≤ Cmb * (1 + a₀) ^ nmb := by positivity
        have h2 := mul_le_mul_of_nonneg_left ha_le_1a (show 0 ≤ (3 * Cpin + √I1) * Cmb by positivity)
        nlinarith only [h2, hnn]
      linarith only [h1, hA1_bd]
    have hterm1 : P * |pinFnAt wPin ν β (S₀.phiU i) (S₀.phiV i)| ≤ P₀ ^ 2 / 2 := by
      have h1 : 3 * Cpin * Cmb * a₀ ^ nmb ≤ (3 * Cpin + √I1) * Cmb * a₀ ^ nmb := by
        have : 0 ≤ √I1 * Cmb * a₀ ^ nmb := by positivity
        linarith only [this]
      nlinarith only [hpin_phi, h1, hcoef_le, hP₀0]
    have hterm2 : √P * x2Norm a (S₀.phiU i) (S₀.phiV i) ≤ P₀ ^ 3 * (P / P₀) ^ (C.H + 4) / 2 := by
      have h1 : √I1 * Cmb * a₀ ^ nmb ≤ (3 * Cpin + √I1) * Cmb * a₀ ^ nmb := by
        have : 0 ≤ 3 * Cpin * Cmb * a₀ ^ nmb := by positivity
        linarith only [this]
      have h2 : x2Norm a (S₀.phiU i) (S₀.phiV i) ≤ P₀ ^ 2 / 2 := by
        nlinarith only [hx2_phi, h1, hcoef_le, hP₀0]
      have h3 := mul_le_mul hsqrt_le h2 (x2Norm_nonneg _ _ _) (by positivity)
      linarith only [h3]
    have hP23 : P₀ ^ 2 ≤ P₀ ^ 3 * (P / P₀) ^ (C.H + 4) := by
      have h1 : P₀ ^ 2 ≤ P₀ ^ 3 := by nlinarith only [hP₀1, sq_nonneg P₀]
      exact h1.trans (le_mul_of_one_le_right (by positivity) hrat_ge1)
    linarith only [hterm1, hterm2, hP23]
  -- Part 2: Pointwise bound on `|artResPtU| + |artResPtV|`
  refine ⟨hpart1, fun lamStar hlam x hx => ?_⟩
  have h1x : 1 ≤ 1 + x := by linarith only [hx]
  have h1x2 : 1 + x ≤ (1 + x) ^ 2 := by nlinarith only [hx]
  have ha₀_pow : a₀ ^ nmb ≤ a₀ ^ (nmb + 1) := by
    rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg ha₀0.le nmb) ha₀1
  have ha₀_1a : a₀ ^ (nmb + 1) ≤ (1 + a₀) ^ (nmb + 1) := pow_le_pow_left₀ ha₀0.le (by linarith only) _
  set K0 : ℝ := Cmb * a₀ ^ (nmb + 1)
  have hK0_nn : 0 ≤ K0 := by positivity
  -- Bounds on `u, v, u', v', u'', v''` of `S₀.phi i`
  have hu0v0 : |S₀.phiU i x| + |S₀.phiV i x| ≤ K0 * P₀ * (1 + x) := by
    have h1 := (hmb β₀ hβ₀ hβ_mb'.1 i x hx).1
    have h2 : Cmb * a₀ ^ nmb * P₀ * (1 + x) ≤ K0 * P₀ * (1 + x) := by
      dsimp only [K0]; gcongr
    exact h1.trans h2
  have hu1v1 : |deriv (S₀.phiU i) x| + |deriv (S₀.phiV i) x| ≤ K0 * P₀ ^ 3 * (1 + x) := by
    have h1 := (hmb β₀ hβ₀ hβ_mb'.1 i x hx).2
    obtain ⟨hcnU, hcnV⟩ := hcl β₀ hβ₀ hβ_cl'.1 i
    have hdu : |deriv (S₀.phiU i) x| ≤ |phiU1 S₀ i x| := by
      rcases eq_or_lt_of_le hx with rfl | hpos
      · rw [(hphi₀_p i).1.neumann, abs_zero]; exact abs_nonneg _
      · rw [(hcnU.deriv1 x hpos).deriv]
    have hdv : |deriv (S₀.phiV i) x| ≤ |phiV1 S₀ i x| := by
      rcases eq_or_lt_of_le hx with rfl | hpos
      · rw [(hphi₀_p i).2.neumann, abs_zero]; exact abs_nonneg _
      · rw [(hcnV.deriv1 x hpos).deriv]
    have h2 : Cmb * a₀ ^ nmb * P₀ ^ 3 * (1 + x) ≤ K0 * P₀ ^ 3 * (1 + x) := by
      dsimp only [K0]; gcongr
    linarith only [hdu, hdv, h1, h2]
  have heig₀_le : |S₀.eig i| ≤ Ml * a₀ := by
    have h1 := heb β₀ hβ_eb'.1
    rw [Φ.isNamed.eig_eq β₀ hβ₀ i]
    simp only [centralModes, Finset.mem_insert, Finset.mem_singleton] at hi
    dsimp only [Ml]; rw [one_mul]
    rcases hi with rfl | rfl
    · linarith only [h1.2.2.2.1, ha₀0]
    · rw [abs_of_pos h1.2.2.1]; linarith only [h1.2.2.2.2.1, ha₀0]
  have hu2v2 : |deriv (deriv (S₀.phiU i)) x| + |deriv (deriv (S₀.phiV i)) x| ≤
      600 * (1 + Ml) * K0 * P₀ ^ 3 * (1 + x) ^ 2 := by
    have hU2_all : ∀ t ≥ 0, |deriv (deriv (S₀.phiU i)) t| ≤
        300 * (1 + Ml) * K0 * P₀ ^ 3 * (1 + t) ^ 2 := by
      refine abs_le_of_pos_bound (hphi₀_p i).1.contDiff_deriv2.continuous
        (by fun_prop) fun t ht => ?_
      have ht0 : 0 ≤ t := ht.le
      obtain ⟨hcnU, _⟩ := hcl β₀ hβ₀ hβ_cl'.1 i
      have hde := Exact.ClassicalNeumann.deriv_eq hcnU ht
      have hpe := Exact.prof_eval D₀ ht
      have heq : deriv (deriv (S₀.phiU i)) t =
          ν⁻¹ * (a₀ * t * deriv (S₀.phiU i) t + (S₀.eig i - refMu ν β₀ + profEvalE ν β₀ t) * S₀.phiU i t +
            (profEvalE ν β₀ t * profF ν β₀ t) * S₀.phiV i t) := by
        rw [hde.2, hde.1]; unfold phiU2; rw [hpe.1, hpe.2.1, hpe.2.2]
      rw [heq, abs_mul, abs_of_pos (inv_pos.mpr hν0)]
      have hE₀ := hE73 β₀ hβ_E'.1 ν hνI t ht0
      have hmb_t := hmb β₀ hβ₀ hβ_mb'.1 i t ht0
      have hu_t : |S₀.phiU i t| ≤ Cmb * a₀ ^ nmb * P₀ * (1 + t) := by linarith only [hmb_t.1, abs_nonneg (S₀.phiV i t)]
      have hv_t : |S₀.phiV i t| ≤ Cmb * a₀ ^ nmb * P₀ * (1 + t) := by linarith only [hmb_t.1, abs_nonneg (S₀.phiU i t)]
      have hu'_t : |deriv (S₀.phiU i) t| ≤ Cmb * a₀ ^ nmb * P₀ ^ 3 * (1 + t) := by
        rw [hde.1]; linarith only [hmb_t.2, abs_nonneg (phiV1 S₀ i t)]
      have h1t : 1 + t ≤ (1 + t) ^ 2 := by nlinarith only [ht0]
      have hP12 : P₀ ≤ P₀ ^ 2 := le_self_pow₀ hP₀1 (by norm_num)
      have ha12 : a₀ ≤ P₀ ^ 2 := ha₀_le_P₀.trans hP12
      have hb1 : |a₀ * t * deriv (S₀.phiU i) t| ≤ K0 * P₀ ^ 3 * (1 + t) ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos ha₀0, abs_of_nonneg ht0]
        have h1 := mul_le_mul_of_nonneg_left hu'_t (mul_nonneg ha₀0.le ht0)
        calc a₀ * t * |deriv (S₀.phiU i) t| ≤ a₀ * t * (Cmb * a₀ ^ nmb * P₀ ^ 3 * (1 + t)) := h1
          _ ≤ a₀ * (1 + t) * (Cmb * a₀ ^ nmb * P₀ ^ 3 * (1 + t)) := by
              gcongr; linarith only [ht0]
          _ = K0 * P₀ ^ 3 * (1 + t) ^ 2 := by dsimp only [K0]; rw [pow_succ]; ring
      have hb2 : |(S₀.eig i - refMu ν β₀ + profEvalE ν β₀ t) * S₀.phiU i t| ≤
          (Ml + 74) * K0 * P₀ ^ 3 * (1 + t) ^ 2 := by
        rw [abs_mul]
        have hcoef : |S₀.eig i - refMu ν β₀ + profEvalE ν β₀ t| ≤ (Ml + 74) * P₀ ^ 2 := by
          have htri := (abs_add_le (S₀.eig i - refMu ν β₀) (profEvalE ν β₀ t)).trans
            (add_le_add (abs_sub _ _) le_rfl)
          have hμpos : 0 < refMu ν β₀ := hCF₀.hmu
          rw [abs_of_pos hμpos, abs_of_pos hE₀.1] at htri
          nlinarith only [htri, heig₀_le, hμ₀_le_P₀, hE₀.2.1, ha12, hP12, hMl]
        calc |S₀.eig i - refMu ν β₀ + profEvalE ν β₀ t| * |S₀.phiU i t|
            ≤ ((Ml + 74) * P₀ ^ 2) * (Cmb * a₀ ^ nmb * P₀ * (1 + t)) :=
              mul_le_mul hcoef hu_t (abs_nonneg _) (by positivity)
          _ = (Ml + 74) * (Cmb * a₀ ^ nmb) * P₀ ^ 3 * (1 + t) := by ring
          _ ≤ (Ml + 74) * K0 * P₀ ^ 3 * (1 + t) ^ 2 := by dsimp only [K0]; gcongr
      have hb3 : |(profEvalE ν β₀ t * profF ν β₀ t) * S₀.phiV i t| ≤ 73 * K0 * P₀ ^ 3 * (1 + t) ^ 2 := by
        rw [abs_mul, abs_of_nonneg hE₀.2.2.1]
        calc (profEvalE ν β₀ t * profF ν β₀ t) * |S₀.phiV i t|
            ≤ (73 * P₀ ^ 2) * (Cmb * a₀ ^ nmb * P₀ * (1 + t)) :=
              mul_le_mul hE₀.2.2.2 hv_t (abs_nonneg _) (by positivity)
          _ = 73 * (Cmb * a₀ ^ nmb) * P₀ ^ 3 * (1 + t) := by ring
          _ ≤ 73 * K0 * P₀ ^ 3 * (1 + t) ^ 2 := by dsimp only [K0]; gcongr
      have htri := (abs_add_le (a₀ * t * deriv (S₀.phiU i) t +
          (S₀.eig i - refMu ν β₀ + profEvalE ν β₀ t) * S₀.phiU i t)
          ((profEvalE ν β₀ t * profF ν β₀ t) * S₀.phiV i t)).trans
        (add_le_add (abs_add_le _ _) le_rfl)
      have hsum : |a₀ * t * deriv (S₀.phiU i) t + (S₀.eig i - refMu ν β₀ + profEvalE ν β₀ t) * S₀.phiU i t +
          (profEvalE ν β₀ t * profF ν β₀ t) * S₀.phiV i t| ≤ (148 + Ml) * K0 * P₀ ^ 3 * (1 + t) ^ 2 := by
        linarith only [htri, hb1, hb2, hb3]
      calc ν⁻¹ * _ ≤ 2 * ((148 + Ml) * K0 * P₀ ^ 3 * (1 + t) ^ 2) :=
            mul_le_mul hL2 hsum (abs_nonneg _) zero_le_two
        _ ≤ 300 * (1 + Ml) * K0 * P₀ ^ 3 * (1 + t) ^ 2 := by
            have : 0 ≤ K0 * P₀ ^ 3 * (1 + t) ^ 2 := by positivity
            have hc : 2 * (148 + Ml) ≤ 300 * (1 + Ml) := by linarith only [hMl]
            nlinarith only [hc, this]
    have hV2_all : ∀ t ≥ 0, |deriv (deriv (S₀.phiV i)) t| ≤
        300 * (1 + Ml) * K0 * P₀ ^ 3 * (1 + t) ^ 2 := by
      refine abs_le_of_pos_bound (hphi₀_p i).2.contDiff_deriv2.continuous
        (by fun_prop) fun t ht => ?_
      have ht0 : 0 ≤ t := ht.le
      obtain ⟨_, hcnV⟩ := hcl β₀ hβ₀ hβ_cl'.1 i
      have hde := Exact.ClassicalNeumann.deriv_eq hcnV ht
      have hpe := Exact.prof_eval D₀ ht
      have heq : deriv (deriv (S₀.phiV i)) t =
          a₀ * t * deriv (S₀.phiV i) t + S₀.eig i * S₀.phiV i t -
            ν⁻¹ * profEvalE ν β₀ t * S₀.phiU i t -
            ν⁻¹ * (profEvalE ν β₀ t * profF ν β₀ t) * S₀.phiV i t := by
        rw [hde.2, hde.1]; unfold phiV2; rw [hpe.1, hpe.2.1]
      rw [heq]
      have hE₀ := hE73 β₀ hβ_E'.1 ν hνI t ht0
      have hmb_t := hmb β₀ hβ₀ hβ_mb'.1 i t ht0
      have hu_t : |S₀.phiU i t| ≤ Cmb * a₀ ^ nmb * P₀ * (1 + t) := by linarith only [hmb_t.1, abs_nonneg (S₀.phiV i t)]
      have hv_t : |S₀.phiV i t| ≤ Cmb * a₀ ^ nmb * P₀ * (1 + t) := by linarith only [hmb_t.1, abs_nonneg (S₀.phiU i t)]
      have hv'_t : |deriv (S₀.phiV i) t| ≤ Cmb * a₀ ^ nmb * P₀ ^ 3 * (1 + t) := by
        rw [hde.1]; linarith only [hmb_t.2, abs_nonneg (phiU1 S₀ i t)]
      have h1t : 1 + t ≤ (1 + t) ^ 2 := by nlinarith only [ht0]
      have hP12 : P₀ ≤ P₀ ^ 2 := le_self_pow₀ hP₀1 (by norm_num)
      have ha12 : a₀ ≤ P₀ ^ 2 := ha₀_le_P₀.trans hP12
      have hb1 : |a₀ * t * deriv (S₀.phiV i) t| ≤ K0 * P₀ ^ 3 * (1 + t) ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos ha₀0, abs_of_nonneg ht0]
        have h1 := mul_le_mul_of_nonneg_left hv'_t (mul_nonneg ha₀0.le ht0)
        calc a₀ * t * |deriv (S₀.phiV i) t| ≤ a₀ * t * (Cmb * a₀ ^ nmb * P₀ ^ 3 * (1 + t)) := h1
          _ ≤ a₀ * (1 + t) * (Cmb * a₀ ^ nmb * P₀ ^ 3 * (1 + t)) := by gcongr; linarith only [ht0]
          _ = K0 * P₀ ^ 3 * (1 + t) ^ 2 := by dsimp only [K0]; rw [pow_succ]; ring
      have hb2 : |S₀.eig i * S₀.phiV i t| ≤ Ml * K0 * P₀ ^ 3 * (1 + t) ^ 2 := by
        rw [abs_mul]
        have he2 : |S₀.eig i| ≤ Ml * P₀ ^ 2 := heig₀_le.trans (mul_le_mul_of_nonneg_left ha12 (by linarith only [hMl]))
        calc |S₀.eig i| * |S₀.phiV i t| ≤ (Ml * P₀ ^ 2) * (Cmb * a₀ ^ nmb * P₀ * (1 + t)) :=
              mul_le_mul he2 hv_t (abs_nonneg _) (by positivity)
          _ = Ml * (Cmb * a₀ ^ nmb) * P₀ ^ 3 * (1 + t) := by ring
          _ ≤ Ml * K0 * P₀ ^ 3 * (1 + t) ^ 2 := by dsimp only [K0]; gcongr
      have hb3 : |ν⁻¹ * profEvalE ν β₀ t * S₀.phiU i t| ≤ 146 * K0 * P₀ ^ 3 * (1 + t) ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hν0), abs_of_pos hE₀.1]
        have h1 : ν⁻¹ * profEvalE ν β₀ t ≤ 146 * P₀ ^ 2 := by nlinarith only [hL2, hE₀.2.1, hE₀.1]
        calc ν⁻¹ * profEvalE ν β₀ t * |S₀.phiU i t| ≤ (146 * P₀ ^ 2) * (Cmb * a₀ ^ nmb * P₀ * (1 + t)) :=
              mul_le_mul h1 hu_t (abs_nonneg _) (by positivity)
          _ = 146 * (Cmb * a₀ ^ nmb) * P₀ ^ 3 * (1 + t) := by ring
          _ ≤ 146 * K0 * P₀ ^ 3 * (1 + t) ^ 2 := by dsimp only [K0]; gcongr
      have hb4 : |ν⁻¹ * (profEvalE ν β₀ t * profF ν β₀ t) * S₀.phiV i t| ≤ 146 * K0 * P₀ ^ 3 * (1 + t) ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hν0), abs_of_nonneg hE₀.2.2.1]
        have h1 : ν⁻¹ * (profEvalE ν β₀ t * profF ν β₀ t) ≤ 146 * P₀ ^ 2 := by nlinarith only [hL2, hE₀.2.2.2, hE₀.2.2.1]
        calc ν⁻¹ * (profEvalE ν β₀ t * profF ν β₀ t) * |S₀.phiV i t| ≤ (146 * P₀ ^ 2) * (Cmb * a₀ ^ nmb * P₀ * (1 + t)) :=
              mul_le_mul h1 hv_t (abs_nonneg _) (by positivity)
          _ = 146 * (Cmb * a₀ ^ nmb) * P₀ ^ 3 * (1 + t) := by ring
          _ ≤ 146 * K0 * P₀ ^ 3 * (1 + t) ^ 2 := by dsimp only [K0]; gcongr
      have htri := (abs_sub (a₀ * t * deriv (S₀.phiV i) t + S₀.eig i * S₀.phiV i t -
          ν⁻¹ * profEvalE ν β₀ t * S₀.phiU i t)
          (ν⁻¹ * (profEvalE ν β₀ t * profF ν β₀ t) * S₀.phiV i t)).trans
        (add_le_add ((abs_sub (a₀ * t * deriv (S₀.phiV i) t + S₀.eig i * S₀.phiV i t)
          (ν⁻¹ * profEvalE ν β₀ t * S₀.phiU i t)).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
      have hnn : 0 ≤ K0 * P₀ ^ 3 * (1 + t) ^ 2 := by positivity
      have hc : 1 + Ml + 146 + 146 ≤ 300 * (1 + Ml) := by linarith only [hMl]
      have hmul := mul_le_mul_of_nonneg_right hc hnn
      linarith only [htri, hb1, hb2, hb3, hb4, hmul]
    linarith only [hU2_all x hx, hV2_all x hx]
  -- Now bound `|artResPtU| + |artResPtV|` at `(β, lamStar, x)`
  have hE := hE73 β hβ_E'.2 ν hνI x hx
  have hlam_abs : |lamStar| ≤ 3 * a := by
    rw [abs_le]; constructor <;> linarith only [hlam.1, hlam.2, ha0]
  have hP_p2 : P ^ 2 ≤ P ^ 4 := pow_le_pow_right₀ hP1 (by norm_num)
  have hP_p3 : P ^ 3 ≤ P ^ 4 := pow_le_pow_right₀ hP1 (by norm_num)
  have hP0_le_P3 : P₀ ^ 3 ≤ P ^ 3 := pow_le_pow_left₀ hP₀0.le hP_mono 3
  -- Differential terms
  have ht_lam : |lamStar * S₀.phiU i x| + |lamStar * S₀.phiV i x| ≤ 3 * K0 * P ^ 4 * (1 + x) ^ 2 := by
    rw [abs_mul, abs_mul, ← mul_add]
    calc |lamStar| * (|S₀.phiU i x| + |S₀.phiV i x|)
        ≤ (3 * P) * (K0 * P * (1 + x)) :=
          mul_le_mul (hlam_abs.trans (by linarith only [ha_le_P]))
            (hu0v0.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP_mono hK0_nn) (by positivity)))
            (by positivity) (by positivity)
      _ = 3 * K0 * P ^ 2 * (1 + x) := by ring
      _ ≤ 3 * K0 * P ^ 4 * (1 + x) ^ 2 := by gcongr
  have ht_d2 : |ν * deriv (deriv (S₀.phiU i)) x| + |deriv (deriv (S₀.phiV i)) x| ≤
      600 * (1 + Ml) * K0 * P ^ 4 * (1 + x) ^ 2 := by
    rw [abs_mul, abs_of_pos hν0]
    have h1 : ν * |deriv (deriv (S₀.phiU i)) x| ≤ |deriv (deriv (S₀.phiU i)) x| :=
      mul_le_of_le_one_left (abs_nonneg _) hν2.le
    calc ν * |deriv (deriv (S₀.phiU i)) x| + |deriv (deriv (S₀.phiV i)) x|
        ≤ 600 * (1 + Ml) * K0 * P₀ ^ 3 * (1 + x) ^ 2 := by linarith only [h1, hu2v2]
      _ ≤ 600 * (1 + Ml) * K0 * P ^ 4 * (1 + x) ^ 2 := by
          have : P₀ ^ 3 ≤ P ^ 4 := hP0_le_P3.trans hP_p3; gcongr
  have ht_xd1 : |a * x * deriv (S₀.phiU i) x| + |a * x * deriv (S₀.phiV i) x| ≤
      K0 * P ^ 4 * (1 + x) ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos ha0, abs_of_nonneg hx, ← mul_add]
    calc a * x * (|deriv (S₀.phiU i) x| + |deriv (S₀.phiV i) x|)
        ≤ (P * (1 + x)) * (K0 * P ^ 3 * (1 + x)) :=
          mul_le_mul (mul_le_mul ha_le_P (by linarith only [hx]) hx hP0.le)
            (hu1v1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP0_le_P3 hK0_nn) (by positivity)))
            (by positivity) (by positivity)
      _ = K0 * P ^ 4 * (1 + x) ^ 2 := by ring
  have ht_mu : |refMu ν β * S₀.phiU i x| ≤ K0 * P ^ 4 * (1 + x) ^ 2 := by
    have hμpos : 0 < refMu ν β := hCF.hmu
    rw [abs_mul, abs_of_pos hμpos]
    have hu0 : |S₀.phiU i x| ≤ K0 * P * (1 + x) := by
      have : |S₀.phiU i x| ≤ K0 * P₀ * (1 + x) := by linarith only [hu0v0, abs_nonneg (S₀.phiV i x)]
      exact this.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP_mono hK0_nn) (by positivity))
    calc refMu ν β * |S₀.phiU i x| ≤ P * (K0 * P * (1 + x)) := mul_le_mul hμ_le_P hu0 (abs_nonneg _) hP0.le
      _ = K0 * P ^ 2 * (1 + x) := by ring
      _ ≤ K0 * P ^ 4 * (1 + x) ^ 2 := by gcongr
  have ht_Ef : |profEvalE ν β x * (S₀.phiU i x + profF ν β x * S₀.phiV i x)| +
      |ν⁻¹ * profEvalE ν β x * (S₀.phiU i x + profF ν β x * S₀.phiV i x)| ≤
      219 * K0 * P ^ 4 * (1 + x) ^ 2 := by
    have hinner : |profEvalE ν β x * (S₀.phiU i x + profF ν β x * S₀.phiV i x)| ≤
        73 * K0 * P ^ 3 * (1 + x) := by
      rw [mul_add]
      have h1 : |profEvalE ν β x * S₀.phiU i x| ≤ 73 * P ^ 2 * |S₀.phiU i x| := by
        rw [abs_mul, abs_of_pos hE.1]; exact mul_le_mul_of_nonneg_right hE.2.1 (abs_nonneg _)
      have h2 : |profEvalE ν β x * (profF ν β x * S₀.phiV i x)| ≤ 73 * P ^ 2 * |S₀.phiV i x| := by
        rw [← mul_assoc, abs_mul, abs_of_nonneg hE.2.2.1]; exact mul_le_mul_of_nonneg_right hE.2.2.2 (abs_nonneg _)
      have htri := abs_add_le (profEvalE ν β x * S₀.phiU i x) (profEvalE ν β x * (profF ν β x * S₀.phiV i x))
      have h3 : 73 * P ^ 2 * (|S₀.phiU i x| + |S₀.phiV i x|) ≤ 73 * K0 * P ^ 3 * (1 + x) := by
        calc 73 * P ^ 2 * (|S₀.phiU i x| + |S₀.phiV i x|)
            ≤ 73 * P ^ 2 * (K0 * P * (1 + x)) := mul_le_mul_of_nonneg_left
              (hu0v0.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP_mono hK0_nn) (by positivity)))
              (by positivity)
          _ = 73 * K0 * P ^ 3 * (1 + x) := by ring
      linarith only [htri, h1, h2, h3]
    have hsecond : |ν⁻¹ * profEvalE ν β x * (S₀.phiU i x + profF ν β x * S₀.phiV i x)| ≤
        146 * K0 * P ^ 3 * (1 + x) := by
      rw [mul_assoc, abs_mul, abs_of_pos (inv_pos.mpr hν0)]
      calc ν⁻¹ * |profEvalE ν β x * (S₀.phiU i x + profF ν β x * S₀.phiV i x)|
          ≤ 2 * (73 * K0 * P ^ 3 * (1 + x)) := mul_le_mul hL2 hinner (abs_nonneg _) zero_le_two
        _ = 146 * K0 * P ^ 3 * (1 + x) := by ring
    calc _ ≤ 219 * K0 * P ^ 3 * (1 + x) := by linarith only [hinner, hsecond]
      _ ≤ 219 * K0 * P ^ 4 * (1 + x) ^ 2 := by gcongr
  -- Central perturbation terms at `β`
  have ht_cen : ∀ k ∈ centralModes,
      |(S.eig k + a) * S.psiFn k (S₀.phiU i) (S₀.phiV i) * S.phiU k x| +
        |(S.eig k + a) * S.psiFn k (S₀.phiU i) (S₀.phiV i) * S.phiV k x| ≤
        K0 * P ^ 4 * (1 + x) ^ 2 := by
    intro k hk
    simp only [abs_mul]; rw [← mul_add]
    have hek : |S.eig k + a| ≤ (Ml + 1) * a := by
      have h1 := heb β hβ_eb'.2
      have h2 : |S.eig k| ≤ Ml * a := by
        rw [Φ.isNamed.eig_eq β hβ k]
        simp only [centralModes, Finset.mem_insert, Finset.mem_singleton] at hk
        dsimp only [Ml]; rw [one_mul]
        rcases hk with rfl | rfl
        · linarith only [h1.2.2.2.1, ha0]
        · rw [abs_of_pos h1.2.2.1]; linarith only [h1.2.2.2.2.1, ha0]
      have htri := abs_add_le (S.eig k) a
      rw [abs_of_pos ha0] at htri; linarith only [htri, h2]
    have hpsik : |S.psiFn k (S₀.phiU i) (S₀.phiV i)| ≤ Npsi.eval a * (Cmb * a₀ ^ nmb * P₀ * √I1) :=
      (psiFn_abs_le_opNorm_x2Norm S k hphi_memU hphi_memV).trans
        (mul_le_mul ((hpsi β hβ hβ_psi'.2).1 k) hx2_phi (x2Norm_nonneg _ _ _) (Npsi.eval_nonneg ha0.le))
    have hphik := (hmb β hβ hβ_mb'.2 k x hx).1
    have hNpsi_nn : 0 ≤ Npsi.eval a := Npsi.eval_nonneg ha0.le
    have ha_fac : (Ml + 1) * a * Npsi.eval a * Cmb * a ^ nmb * √I1 ≤ P := by
      have h1 : a * a ^ nmb ≤ (1 + a) ^ (nmb + 1) := by
        rw [pow_succ, mul_comm]; exact pow_le_pow_left₀ ha0.le (by linarith only) (nmb + 1)
      have h2 : √I1 ≤ √I1 + 1 := by linarith
      have h3 : (Ml + 1) * Cmb * √I1 ≤ (Ml + 1) * Cmb * (√I1 + 1) + 1 := by
        nlinarith only [hMl, hCmb1, h2]
      have h4 : (Ml + 1) * a * Npsi.eval a * Cmb * a ^ nmb * √I1 =
          ((Ml + 1) * Cmb * √I1) * ((a * a ^ nmb) * Npsi.eval a) := by ring
      rw [h4]
      exact (mul_le_mul h3 (mul_le_mul_of_nonneg_right h1 (Npsi.eval_nonneg ha0.le))
        (by positivity) (by positivity)).trans hA2_bd
    calc |S.eig k + a| * |S.psiFn k (S₀.phiU i) (S₀.phiV i)| * (|S.phiU k x| + |S.phiV k x|)
        ≤ ((Ml + 1) * a) * (Npsi.eval a * (Cmb * a₀ ^ nmb * P₀ * √I1)) * (Cmb * a ^ nmb * P * (1 + x)) :=
          mul_le_mul (mul_le_mul hek hpsik (abs_nonneg _) (by positivity)) hphik (by positivity) (by positivity)
      _ = ((Ml + 1) * a * Npsi.eval a * Cmb * a ^ nmb * √I1) * (Cmb * a₀ ^ nmb) * P₀ * P * (1 + x) := by ring
      _ ≤ P * K0 * P * P * (1 + x) := by
          have h1 : Cmb * a₀ ^ nmb ≤ K0 := by dsimp only [K0]; gcongr
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul ha_fac h1 (by positivity) hP0.le) hP_mono hP₀0.le (by positivity)) hP0.le)
            (by positivity)
      _ = K0 * P ^ 3 * (1 + x) := by ring
      _ ≤ K0 * P ^ 4 * (1 + x) ^ 2 := by gcongr
  -- Triangle inequality on `artResPtU` and `artResPtV`
  have hU_tri : |artResPtU S lamStar (S₀.phiU i) (S₀.phiV i) x| ≤
      |lamStar * S₀.phiU i x| + |ν * deriv (deriv (S₀.phiU i)) x| + |a * x * deriv (S₀.phiU i) x| +
      |refMu ν β * S₀.phiU i x| + |profEvalE ν β x * (S₀.phiU i x + profF ν β x * S₀.phiV i x)| +
      |(S.eig .weak + a) * S.psiFn .weak (S₀.phiU i) (S₀.phiV i) * S.phiU .weak x| +
      |(S.eig .amp + a) * S.psiFn .amp (S₀.phiU i) (S₀.phiV i) * S.phiU .amp x| := by
    unfold artResPtU linOpPtU
    have h1 := abs_add_le (lamStar * S₀.phiU i x -
      (ν * deriv (deriv (S₀.phiU i)) x - a * x * deriv (S₀.phiU i) x + refMu ν β * S₀.phiU i x -
        profEvalE ν β x * (S₀.phiU i x + profF ν β x * S₀.phiV i x)) +
      (S.eig .weak + a) * S.psiFn .weak (S₀.phiU i) (S₀.phiV i) * S.phiU .weak x)
      ((S.eig .amp + a) * S.psiFn .amp (S₀.phiU i) (S₀.phiV i) * S.phiU .amp x)
    have h2 := abs_add_le (lamStar * S₀.phiU i x -
      (ν * deriv (deriv (S₀.phiU i)) x - a * x * deriv (S₀.phiU i) x + refMu ν β * S₀.phiU i x -
        profEvalE ν β x * (S₀.phiU i x + profF ν β x * S₀.phiV i x)))
      ((S.eig .weak + a) * S.psiFn .weak (S₀.phiU i) (S₀.phiV i) * S.phiU .weak x)
    have h3 := abs_sub (lamStar * S₀.phiU i x)
      (ν * deriv (deriv (S₀.phiU i)) x - a * x * deriv (S₀.phiU i) x + refMu ν β * S₀.phiU i x -
        profEvalE ν β x * (S₀.phiU i x + profF ν β x * S₀.phiV i x))
    have h4 := abs_sub (ν * deriv (deriv (S₀.phiU i)) x - a * x * deriv (S₀.phiU i) x + refMu ν β * S₀.phiU i x)
      (profEvalE ν β x * (S₀.phiU i x + profF ν β x * S₀.phiV i x))
    have h5 := abs_add_le (ν * deriv (deriv (S₀.phiU i)) x - a * x * deriv (S₀.phiU i) x) (refMu ν β * S₀.phiU i x)
    have h6 := abs_sub (ν * deriv (deriv (S₀.phiU i)) x) (a * x * deriv (S₀.phiU i) x)
    linarith only [h1, h2, h3, h4, h5, h6]
  have hV_tri : |artResPtV S lamStar (S₀.phiU i) (S₀.phiV i) x| ≤
      |lamStar * S₀.phiV i x| + |deriv (deriv (S₀.phiV i)) x| + |a * x * deriv (S₀.phiV i) x| +
      |ν⁻¹ * profEvalE ν β x * (S₀.phiU i x + profF ν β x * S₀.phiV i x)| +
      |(S.eig .weak + a) * S.psiFn .weak (S₀.phiU i) (S₀.phiV i) * S.phiV .weak x| +
      |(S.eig .amp + a) * S.psiFn .amp (S₀.phiU i) (S₀.phiV i) * S.phiV .amp x| := by
    unfold artResPtV linOpPtV
    have h1 := abs_add_le (lamStar * S₀.phiV i x -
      (deriv (deriv (S₀.phiV i)) x - a * x * deriv (S₀.phiV i) x +
        ν⁻¹ * profEvalE ν β x * (S₀.phiU i x + profF ν β x * S₀.phiV i x)) +
      (S.eig .weak + a) * S.psiFn .weak (S₀.phiU i) (S₀.phiV i) * S.phiV .weak x)
      ((S.eig .amp + a) * S.psiFn .amp (S₀.phiU i) (S₀.phiV i) * S.phiV .amp x)
    have h2 := abs_add_le (lamStar * S₀.phiV i x -
      (deriv (deriv (S₀.phiV i)) x - a * x * deriv (S₀.phiV i) x +
        ν⁻¹ * profEvalE ν β x * (S₀.phiU i x + profF ν β x * S₀.phiV i x)))
      ((S.eig .weak + a) * S.psiFn .weak (S₀.phiU i) (S₀.phiV i) * S.phiV .weak x)
    have h3 := abs_sub (lamStar * S₀.phiV i x)
      (deriv (deriv (S₀.phiV i)) x - a * x * deriv (S₀.phiV i) x +
        ν⁻¹ * profEvalE ν β x * (S₀.phiU i x + profF ν β x * S₀.phiV i x))
    have h4 := abs_add_le (deriv (deriv (S₀.phiV i)) x - a * x * deriv (S₀.phiV i) x)
      (ν⁻¹ * profEvalE ν β x * (S₀.phiU i x + profF ν β x * S₀.phiV i x))
    have h5 := abs_sub (deriv (deriv (S₀.phiV i)) x) (a * x * deriv (S₀.phiV i) x)
    linarith only [h1, h2, h3, h4, h5]
  have hcw := ht_cen .weak (by simp [centralModes])
  have hca := ht_cen .amp (by simp [centralModes])
  have hNc_ge : (3 + 600 * (1 + Ml) + 1 + 1 + 219 + 1 + 1) * K0 ≤ Nc.eval a₀ := by
    simp only [Nc, PosPoly.eval_oneAddPow, C_nc, K0]
    have h1 : (3 + 600 * (1 + Ml) + 1 + 1 + 219 + 1 + 1) * Cmb ≤ (1000 * (1 + Ml) + 300) * Cmb := by
      nlinarith only [hMl, hCmb1]
    have h2 := mul_le_mul h1 ha₀_1a (pow_nonneg ha₀0.le _) (by positivity)
    linarith only [h2]
  have hnn : 0 ≤ P ^ 4 * (1 + x) ^ 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_right hNc_ge hnn
  linarith only [hU_tri, hV_tri, ht_lam, ht_d2, ht_xd1, ht_mu, ht_Ef, hcw, hca, hmul]


end ThermoBlowup.Dyn.Final.F
