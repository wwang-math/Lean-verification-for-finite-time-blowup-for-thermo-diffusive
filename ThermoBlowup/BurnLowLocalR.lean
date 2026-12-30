/-
Copyright (c) 2026. All rights reserved.

# The split local row of a coupled profile at a point

The multiplier form of `burnlow_local_SE_at` (`BurnLowLocal.lean`): for any multiplier `S` split on
`(0, ∞)` as `s₁ + s₂`, with `s₁` vanishing below the source cut `x(-Z)` and `s₁² ≤ ΛE` above it,
`|e^{-ax²/4}(Φ_zSh)(x(η))| ≤ 2e√(3024(Z + 1))√(Λ‖h‖²/(νP)) + C_row|s₂|_∞‖h‖` on
`[-(Z + 1), Z + 1]` (`burnlow_local_split_at`). Used for `S = √r` in equation `burnlowv4:local`.
-/
import ThermoBlowup.BurnLowLocal

open Complex Metric Set MeasureTheory Filter Topology InnerProductSpace
open scoped Real ComplexConjugate ENNReal Interval

namespace ThermoBlowup.GreenIdent

open SectorGreen SectorGreen.Robin SectorGreen.LowNative CutIdent

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

set_option maxHeartbeats 4000000 in
/-- **The split local row of a coupled profile at a point** (`burnlowv4:local`, any multiplier
`S = s₁ + s₂` on `(0, ∞)` with `s₁ = 0` below `x(-Z)`, `s₁² ≤ ΛE` above it): for
`η ∈ [-(Z + 1), Z + 1]`,
`|e^{-ax²/4}(Φ_zSh)(x(η))| ≤ 2e√(3024(Z + 1))√(Λ‖h‖²/(νP)) + C_row|s₂|_∞‖h‖`. -/
theorem burnlow_local_split_at (Pr : CoupledProfile) {ν Ps Z ε M₀ Crow : ℝ} (ha : 0 < a)
    (ha400 : 400 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hμ0 : 0 ≤ Pr.μ) (hμ1 : Pr.μ ≤ 1)
    (hPEc : Continuous Pr.E) {Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΦ : IsResolventOn (commonLin ha hν1 hν2 Pr.Vm) (nonEig (commonLin ha hν1 hν2 Pr.Vm)) Φ)
    {z : ℂ} (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2 Pr.Vm)) (hzs : ‖z‖ ≤ a / 32)
    (hPs : 0 < Ps) (hZ : 23 ≤ Z) (hZP : Z + 3 + |innerC0| ≤ Ps / 2)
    (haZ : 2 * a * (Z + 1) ≤ Ps)
    (hhot : ∀ η ∈ Icc 0 Ps, 1 / 9 ≤ Pr.E (xof Ps innerC0 η) / (ν * Ps ^ 2))
    (hε0 : 0 ≤ ε) (hcold : ∀ x ∈ Icc 0 (xof Ps innerC0 (-Z)), Pr.E x ≤ ε)
    (hM₀ : 0 ≤ M₀)
    (hser : serSol ν a 0 (z - Pr.μ - a) (xof Ps innerC0 (-(Z + 1))) ≠ 0)
    (hev : ‖serSol1 ν a 0 (z - Pr.μ - a) (xof Ps innerC0 (-(Z + 1))) /
      serSol ν a 0 (z - Pr.μ - a) (xof Ps innerC0 (-(Z + 1)))‖ ≤ M₀)
    (hεA : ε * Real.exp (8 + 6 * a) * (1 + M₀ + 2 * a) ≤ 1 / 4)
    (hPbig : 3000 * (Z + 1) * (2 * M₀ + 7 * a + 2) ≤ Ps)
    (hCrow : 0 ≤ Crow)
    (hrow : ∀ g : 𝓗, ∀ η ∈ Icc (-(Z + 1)) (Z + 1),
      ‖conjRep ha (Φ z g) (xof Ps innerC0 η)‖ ≤ Crow * ‖g‖)
    (S s₁ s₂ : Mult) (hS : ∀ x, 0 < x → S.f x = s₁.f x + s₂.f x) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hs₁0 : ∀ x, x < xof Ps innerC0 (-Z) → s₁.f x = 0)
    (hs₁E : ∀ x, xof Ps innerC0 (-Z) ≤ x → s₁.f x ^ 2 ≤ Λ * Pr.E x)
    (h : 𝓗) {η : ℝ} (hη : η ∈ Icc (-(Z + 1)) (Z + 1)) :
    ‖conjRep ha (Φ z ((S.op : 𝓗 →L[ℂ] 𝓗) h)) (xof Ps innerC0 η)‖ ≤
      2 * (Real.exp 1 * √(3024 * (Z + 1)) * √(Λ * ‖h‖ ^ 2 / (ν * Ps))) + Crow * (s₂.K * ‖h‖) := by
  have hν0 : 0 < ν := by linarith
  obtain ⟨hc₀1, hc₀2⟩ := innerC0_bounds
  set N := burnlowNative (a := a) Pr (Z := Z) z ha400 hν1 hν2 hμ0 hμ1 hzs hPs hZP hhot with hNd
  have hxx : N.xx = xof Ps innerC0 := rfl
  have hCtr : N.Ctr = 42 := by
    show 6 + 4 / (1 / 9 : ℝ) = 42; norm_num
  have hc : N.Cut (Z + 1) := by
    refine ⟨?_, ?_⟩
    · show |(20 : ℝ)| + 2 < Z + 1
      rw [abs_of_pos (by norm_num)]; linarith
    · show Z + 1 + |innerC0| ≤ Ps / 2
      linarith
  have hq : ∀ η, -(Z + 1) ≤ η → N.q η = Pr.E (N.xx η) / (ν * N.P ^ 2) := by
    intro η hη
    show Pr.E (xof Ps innerC0 η) / (ν * Ps ^ 2) + a ^ 2 / Ps ^ 2 * lowRamp (Z + 2) η = _
    rw [lowRamp_zero (by linarith), mul_zero, add_zero]; rfl
  -- the cut points
  set xc := xof Ps innerC0 (-(Z + 1)) with hxcd
  set x₁ := xof Ps innerC0 (-Z) with hx₁d
  have hxc_lt : xc < x₁ := by
    simp only [hxcd, hx₁d, xof]
    have := div_lt_div_of_pos_right (show -(Z + 1) - innerC0 < -Z - innerC0 by linarith) hPs
    linarith
  have hxc0 : 0 ≤ xc := by
    simp only [hxcd, xof]
    have : -(1 : ℝ) ≤ (-(Z + 1) - innerC0) / Ps := by
      rw [le_div_iff₀ hPs]; have := le_abs_self innerC0; linarith
    linarith
  have hxc1 : xc ≤ 1 := by
    simp only [hxcd, xof]
    have : (-(Z + 1) - innerC0) / Ps ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hPs.le
    linarith
  -- the cold log-derivative
  set Hν := freeH1 ν a (z - Pr.μ - a) xc / freeH ν a (z - Pr.μ - a) xc with hHνd
  have hHν : ‖Hν‖ ≤ M₀ + 2 * a := by
    rw [hHνd, freeH1_div_freeH hν0 hser]
    refine (norm_add_le _ _).trans (add_le_add hev ?_)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [div_le_iff₀ hν0]; nlinarith
  have hH : freeH ν a (z - Pr.μ - a) xc ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') hser
  have hR1 : 1 ≤ Real.exp (8 + 6 * a) * (1 + M₀ + 2 * a) := by
    have := Real.one_le_exp (show (0 : ℝ) ≤ 8 + 6 * a by linarith)
    nlinarith
  have hε4 : ε ≤ 1 / 4 := by nlinarith
  set L := a / 32 + 1 with hLd
  have hL : ‖z - (Pr.μ : ℂ)‖ ≤ L := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ0]; linarith
  set X := ν⁻¹ * ε * xc * Real.exp (2 * (1 + 2 * (a + L + ε))) * (1 + ‖Hν‖) *
    Real.exp (a * xc ^ 2 / (2 * ν)) with hXd
  have hX : X ≤ 1 / 2 := by
    have e1 : Real.exp (2 * (1 + 2 * (a + L + ε))) ≤ Real.exp (7 + 5 * a) :=
      Real.exp_le_exp.mpr (by rw [hLd]; nlinarith)
    have e2 : Real.exp (a * xc ^ 2 / (2 * ν)) ≤ Real.exp a := by
      refine Real.exp_le_exp.mpr ?_
      rw [div_le_iff₀ (by positivity)]
      have : xc ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have hνi : ν⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hν0 (by norm_num)]; linarith
    have hR : 1 + ‖Hν‖ ≤ 1 + M₀ + 2 * a := by linarith
    calc X ≤ 2 * ε * 1 * Real.exp (7 + 5 * a) * (1 + M₀ + 2 * a) * Real.exp a := by
          rw [hXd]; gcongr
      _ = 2 * Real.exp (-1) * (ε * Real.exp (8 + 6 * a) * (1 + M₀ + 2 * a)) := by
          have e : Real.exp (8 + 6 * a) = Real.exp (7 + 5 * a) * Real.exp a * Real.exp 1 := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          rw [e, Real.exp_neg]
          have := Real.exp_pos 1
          field_simp
      _ ≤ 2 * Real.exp (-1) * (1 / 4) := by gcongr
      _ ≤ 1 / 2 := by
          have : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
          linarith
  have hX0 : 0 ≤ X := by rw [hXd]; positivity
  set δ := 1 + M₀ + 2 * a with hδd
  have hδ0 : 0 ≤ δ := by positivity
  have hδ : 2 * X * (1 + ‖Hν‖) ≤ δ := by
    have : 2 * X ≤ 1 := by linarith
    have hR0 : 0 ≤ 1 + ‖Hν‖ := by positivity
    nlinarith
  have hB : 12 * Real.exp 1 * N.Ctr * (Z + 1) * (‖N.θc‖ + (‖Hν‖ + δ + a / ν) / N.P) ≤ 1 / 2 := by
    rw [hCtr]
    have hθ : ‖N.θc‖ = a / (4 * Ps) := by
      show ‖((a / (4 * Ps) : ℝ) : ℂ)‖ = _
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hNP : N.P = Ps := rfl
    rw [hθ, hNP]
    have haν : a / ν ≤ 2 * a := by rw [div_le_iff₀ hν0]; nlinarith
    have hin : a / (4 * Ps) + (‖Hν‖ + δ + a / ν) / Ps ≤ (2 * M₀ + 7 * a + 2) / Ps := by
      have hnum : a / 4 + (‖Hν‖ + δ + a / ν) ≤ 2 * M₀ + 7 * a + 2 := by rw [hδd]; linarith
      have e : a / (4 * Ps) = a / 4 / Ps := by rw [div_div]
      rw [e, ← add_div]
      exact div_le_div_of_nonneg_right hnum hPs.le
    have he : Real.exp 1 ≤ 2.72 := le_of_lt (Real.exp_one_lt_d9.trans (by norm_num))
    have hZ1 : 0 ≤ Z + 1 := by linarith
    calc 12 * Real.exp 1 * 42 * (Z + 1) * (a / (4 * Ps) + (‖Hν‖ + δ + a / ν) / Ps)
        ≤ 12 * 2.72 * 42 * (Z + 1) * ((2 * M₀ + 7 * a + 2) / Ps) := by gcongr
      _ = 12 * 2.72 * 42 / 3000 * (3000 * (Z + 1) * (2 * M₀ + 7 * a + 2) / Ps) := by
          field_simp
      _ ≤ 12 * 2.72 * 42 / 3000 * 1 := by
          gcongr; rw [div_le_one hPs]; exact hPbig
      _ ≤ 1 / 2 := by norm_num
  -- the split of the multiplier
  have hsplit : (S.op : 𝓗 →L[ℂ] 𝓗) h = (s₁.op : 𝓗 →L[ℂ] 𝓗) h + (s₂.op : 𝓗 →L[ℂ] 𝓗) h := by
    have hpos : ∀ᵐ x ∂(ouMeasure a), 0 < x :=
      (ouMeasure_ac' a).ae_le (ae_restrict_mem measurableSet_Ioi)
    refine Lp.ext ?_
    filter_upwards [mulOp_ae S.f S.meas S.K0 S.bound h,
      mulOp_ae s₁.f s₁.meas s₁.K0 s₁.bound h, mulOp_ae s₂.f s₂.meas s₂.K0 s₂.bound h,
      Lp.coeFn_add ((s₁.op : 𝓗 →L[ℂ] 𝓗) h) ((s₂.op : 𝓗 →L[ℂ] 𝓗) h), hpos]
      with x h0 h1 h2 h3 hx
    rw [h3, Pi.add_apply]
    change (mulOp S.f S.meas S.K0 S.bound h : 𝓗) x =
      (mulOp s₁.f s₁.meas s₁.K0 s₁.bound h : 𝓗) x + (mulOp s₂.f s₂.meas s₂.K0 s₂.bound h : 𝓗) x
    rw [h0, h1, h2, ← add_mul, hS x hx]
    push_cast; ring
  -- the split row
  have hrow' : ∀ g : 𝓗, ∀ η ∈ Icc (-(Z + 1)) (Z + 1),
      ‖conjRep ha (Φ N.z g) (N.xx η)‖ ≤ Crow * ‖g‖ := hrow
  have hres := low_split_row N ha hν1 hν2 rfl rfl (Vm := Pr.Vm) (E := Pr.E) (fun x => rfl)
    (continuous_const.sub hPEc) hPEc Pr.hE0 HΦ hzΦ hc haZ hq hxc_lt hxc1
    (fun x hx => hcold x ⟨hx.1, hx.2.trans hxc_lt.le⟩) hL hH hX hδ0 hδ hB s₁ s₂ hΛ
    hs₁0 hs₁E hCrow hrow' h hη
  have e1 : √(72 * N.Ctr * (Z + 1)) = √(3024 * (Z + 1)) := by
    rw [hCtr]; congr 1; ring
  rw [e1] at hres
  rw [hsplit]
  exact hres

end ThermoBlowup.GreenIdent
