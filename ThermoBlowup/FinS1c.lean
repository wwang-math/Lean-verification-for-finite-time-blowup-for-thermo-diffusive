/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track S (Part S-a3): `CutsK2 Φ.PF C` for `K₀(H, H0) ≤ C.Kf` (N13)

Proves `CutsK2 Φ.PF C` (`DynStmtR6.lean:83`) in the exact cut-admissibility order of
`ROUND12_OVERVIEW.md` §3:
  `∀ H H0, ∃ K₀, ∀ C : CutsData, C.H = H → C.H0 = H0 → K₀ ≤ C.Kf → CutsK2 Φ.PF C`.

Uses the window-free column bounds directly (`FrameCore.frame_core_family`,
`FastColumn.fastcol_bounds_family`, `FastColumnNorms.fastcol_norms_family`,
`CentralCore.central_core_family`, `HotProfileFamily.hot_profile_family`,
`FastCol.hot_Fa_fuel`), with second derivatives read from the classical fuel ODE
(`Modes.IsNamed.columns_classical` and `SteadyProfile.dilation_u`).
-/
import ThermoBlowup.FinalFamily
import ThermoBlowup.DynStmtR6
import ThermoBlowup.FrameCore
import ThermoBlowup.FramePinned
import ThermoBlowup.FastColumnNorms
import ThermoBlowup.CentralCore
import ThermoBlowup.FaRegional

open Real Set Filter Topology MeasureTheory Metric

namespace ThermoBlowup.Dyn.Final.S

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Modes ThermoBlowup.FastCol
open ThermoBlowup.FrameCol ThermoBlowup.CentralCol

/-! ### Helper 1: Second-derivative bound for any classical `C²` fuel column on `x ≥ 1` -/

/-- If `g, g1, g2` satisfy `HasDerivAt g (g1 x) x` and `HasDerivAt g1 (g2 x) x` for all `x > 0`,
then `deriv g x = g1 x` and `deriv (deriv g) x = g2 x` for all `x > 0`. -/
lemma deriv_and_deriv2_of_pos {g g1 g2 : ℝ → ℝ}
    (h1 : ∀ x, 0 < x → HasDerivAt g (g1 x) x)
    (h2 : ∀ x, 0 < x → HasDerivAt g1 (g2 x) x)
    {x : ℝ} (hx : 0 < x) :
    deriv g x = g1 x ∧ deriv (deriv g) x = g2 x := by
  have hd1 : deriv g x = g1 x := (h1 x hx).deriv
  have heq : deriv g =ᶠ[𝓝 x] g1 :=
    Filter.eventually_of_mem (Ioi_mem_nhds hx) fun t ht => (h1 t ht).deriv
  have hd2 : HasDerivAt (deriv g) (g2 x) x := (h2 x hx).congr_of_eventuallyEq heq
  exact ⟨hd1, hd2.deriv⟩

/-- For a real function `v : ℝ → ℂ` with `(v x).im = 0` for `x ≥ 0`, `pinRawC` is real. -/
lemma pinX_im_zero_of_real {a P : ℝ} (ha : 0 < a) {wPin w' : ℝ → ℝ} {U : H2Space a}
    (hU : ∀ x, 0 ≤ x → (ouRep ha U.2 x).im = 0) :
    (R10.pinX ha wPin P w' U).im = 0 := by
  unfold R10.pinX R10.pinRawX R10.pinRawC
  have hreal : ∀ x ∈ Ioi (0 : ℝ),
      (wPin (innerC0 + P * (x - 1)) : ℂ) * ouRep ha U.2 x =
      ((wPin (innerC0 + P * (x - 1)) * (ouRep ha U.2 x).re : ℝ) : ℂ) := by
    intro x hx
    have h0 : ouRep ha U.2 x = ((ouRep ha U.2 x).re : ℂ) :=
      Complex.ext rfl (by simp [hU x (mem_Ioi.mp hx).le])
    conv_lhs => rw [h0]
    rw [← Complex.ofReal_mul]
  have hint : ∫ x in Ioi (0 : ℝ), (wPin (innerC0 + P * (x - 1)) : ℂ) * ouRep ha U.2 x =
      ((∫ x in Ioi (0 : ℝ), wPin (innerC0 + P * (x - 1)) * (ouRep ha U.2 x).re : ℝ) : ℂ) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hreal]
    exact integral_ofReal
  rw [hint, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_im]

/-- Real-valued pin norm equals `|pinCoeff|` for real columns. -/
lemma norm_pinX_eq_abs_pinCoeff {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (i : ModeIdx) :
    ‖R10.pinX D.ha wPin (Dyn.refP ν β) (profW' ν β) (S.phi i : H2Space a)‖ = |S.pinCoeff i| := by
  have him : (R10.pinX D.ha wPin (Dyn.refP ν β) (profW' ν β) (S.phi i : H2Space a)).im = 0 :=
    pinX_im_zero_of_real D.ha fun x hx => (S.hphi_real i x hx).2
  have hre : R10.pinX D.ha wPin (Dyn.refP ν β) (profW' ν β) (S.phi i : H2Space a) =
      (S.pinCoeff i : ℂ) := Complex.ext rfl (by simp [him])
  rw [hre, Complex.norm_real, Real.norm_eq_abs]

/-! ### Helper 2: Hot bound on `refFaU` and its first two derivatives -/

/-- On the hot half-line `x ≥ aR + 20 * B * log P / P` (`B ≥ 10`), `refFaU` and its first two
derivatives plus `dilOp (refFaU)` satisfy
`|F_{a,u}| + |F'_{a,u}| + |F''_{a,u}| + |D F_{a,u}| ≤ 1000 * P ^ (-(B - 4)) * (1 + x) ^ 3`. -/
lemma hot_refFaU_C2_bound {ν β a μ P B x : ℝ}
    (hν1 : 1 / 2 ≤ ν) (ha1 : 1 ≤ a) (haP : a ≤ P) (hP8 : (10 : ℝ) ^ 8 ≤ P)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hx1 : 1 ≤ x)
    (hSt : SteadyProfile a μ ν
      (asmF canonK canonK' β ν (mZero canonK canonK' β ν))
      (asmF' canonK canonK' β ν (mZero canonK canonK' β ν))
      (asmW canonK canonK' β ν (mZero canonK canonK' β ν))
      (asmW' canonK canonK' β ν (mZero canonK canonK' β ν)))
    (hf0 : 0 ≤ asmF canonK canonK' β ν (mZero canonK canonK' β ν) x)
    (hf : asmF canonK canonK' β ν (mZero canonK canonK' β ν) x ≤ P ^ (-B) * (1 + x))
    (hf' : |x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x| ≤
      5 * P * asmF canonK canonK' β ν (mZero canonK canonK' β ν) x)
    (hw' : |x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x| ≤ 3)
    (hE : Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) ≤ 6 * P ^ 2 / x ^ 2) :
    |refFaU ν β x| + |deriv (refFaU ν β) x| + |deriv (deriv (refFaU ν β)) x| +
      |dilOp (refFaU ν β) x| ≤ 1000 * P ^ (-(B - 4)) * (1 + x) ^ 3 := by
  have hx0 : 0 < x := by linarith only [hx1]
  have hP0 : 0 < P := by linarith only [hP8]
  have hP1 : 1 ≤ P := by linarith only [hP8]
  have hν0 : 0 < ν := by linarith only [hν1]
  have hL2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith only [hν1]
  have h1x1 : 1 ≤ 1 + x := by linarith only [hx1]
  have hx_le : x ≤ 1 + x := by linarith only
  let f := asmF canonK canonK' β ν (mZero canonK canonK' β ν)
  let f' := asmF' canonK canonK' β ν (mZero canonK canonK' β ν)
  let w := asmW canonK canonK' β ν (mZero canonK canonK' β ν)
  let w' := asmW' canonK canonK' β ν (mZero canonK canonK' β ν)
  let fa1 : ℝ → ℝ := fun t => -(f' t + t * SteadyProfile.f2 a μ ν f f' w t)
  let fa2 : ℝ → ℝ := fun t => -(2 * SteadyProfile.f2 a μ ν f f' w t + t * SteadyProfile.f3 a μ ν f f' w w' t)
  have hcn := hSt.cnFaU
  have href_pos : ∀ t, 0 < t → refFaU ν β t = -(t * f' t) := fun t ht => by
    unfold refFaU profF'; simp only [ht.le, ↓reduceIte]; rfl
  have hd_pair := deriv_and_deriv2_of_pos (g := refFaU ν β) (g1 := fa1) (g2 := fa2)
    (fun t ht => (hcn.deriv1 t ht).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs => href_pos s hs))
    (fun t ht => hcn.deriv2 t ht) hx0
  have hfa01 : |refFaU ν β x| + |fa1 x| ≤ 40 * P ^ 2 * P ^ (-B) * (1 + x) ^ 2 := by
    have h1 := hot_Fa_fuel ha1 haP hν1 hμ0 hμ1 hx1 hf' hf0 hf (Real.exp_pos _).le hE
    have heq0 : |refFaU ν β x| = |x * f' x| := by rw [href_pos x hx0, abs_neg]
    have heq1 : |fa1 x| = |f' x + x * ((a * x * f' x - (μ - Real.exp (w x)) * f x) / ν)| := by
      dsimp only [fa1]; rw [abs_neg]; rfl
    rw [heq0, heq1]; exact h1
  have hPB_pos : 0 < P ^ (-B) := Real.rpow_pos_of_pos hP0 _
  have hP_shift1 : P ^ 2 * P ^ (-B) = P ^ (-(B - 2)) := by
    rw [← Real.rpow_natCast P 2, ← Real.rpow_add hP0]; congr 1; push_cast; ring
  have hP_shift2 : P ^ 4 * P ^ (-B) = P ^ (-(B - 4)) := by
    rw [← Real.rpow_natCast P 4, ← Real.rpow_add hP0]; congr 1; push_cast; ring
  have hP_le_4 : ∀ k : ℕ, k ≤ 4 → P ^ k * P ^ (-B) ≤ P ^ (-(B - 4)) := fun k hk => by
    rw [← hP_shift2]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP1 hk) hPB_pos.le
  have h1x_mono : ∀ k : ℕ, k ≤ 3 → (1 + x) ^ k ≤ (1 + x) ^ 3 := fun k hk =>
    pow_le_pow_right₀ h1x1 hk
  have hfa0 : |refFaU ν β x| ≤ 40 * P ^ 2 * P ^ (-B) * (1 + x) ^ 2 := by
    linarith only [hfa01, abs_nonneg (fa1 x)]
  have hfa1 : |fa1 x| ≤ 40 * P ^ 2 * P ^ (-B) * (1 + x) ^ 2 := by
    linarith only [hfa01, abs_nonneg (refFaU ν β x)]
  -- Second derivative via `SteadyProfile.dilation_u`
  have hfa2 : |fa2 x| ≤ 870 * P ^ (-(B - 4)) * (1 + x) ^ 3 := by
    have hdil := SteadyProfile.dilation_u (a := a) (μ := μ) (ν := ν) (f := f) (f' := f') (w := w) (w' := w') hν0.ne' x
    have hfa2_eq : fa2 x = ν⁻¹ * (a * x * fa1 x + (2 * a - μ + Real.exp (w x)) * (-(x * f' x)) +
        Real.exp (w x) * f x * (-(x * w' x) - 2) + 2 * μ * f x) := by
      have hν_ne : ν ≠ 0 := hν0.ne'
      have heq : ν * fa2 x = a * x * fa1 x + (2 * a - μ + Real.exp (w x)) * (-(x * f' x)) +
          Real.exp (w x) * f x * (-(x * w' x) - 2) + 2 * μ * f x := by
        dsimp only [fa1, fa2] at hdil ⊢; linarith only [hdil]
      calc fa2 x = ν⁻¹ * (ν * fa2 x) := by field_simp [hν_ne]
        _ = _ := by rw [heq]
    have hE_le : Real.exp (w x) ≤ 6 * P ^ 2 := by
      have hx2 : 1 ≤ x ^ 2 := one_le_pow₀ hx1
      exact hE.trans (div_le_self (by positivity) hx2)
    have hFaV_le : |-(x * w' x) - 2| ≤ 5 := by
      have := abs_sub (-(x * w' x)) 2
      rw [abs_neg, abs_two] at this; linarith only [this, hw']
    have ht1 : |a * x * fa1 x| ≤ 40 * P ^ (-(B - 4)) * (1 + x) ^ 3 := by
      rw [abs_mul, abs_mul, abs_of_pos (by linarith only [ha1]), abs_of_pos hx0]
      calc a * x * |fa1 x| ≤ P * (1 + x) * (40 * P ^ 2 * P ^ (-B) * (1 + x) ^ 2) :=
            mul_le_mul (mul_le_mul haP hx_le hx0.le hP0.le) hfa1 (abs_nonneg _) (by positivity)
        _ = 40 * (P ^ 3 * P ^ (-B)) * (1 + x) ^ 3 := by ring
        _ ≤ 40 * P ^ (-(B - 4)) * (1 + x) ^ 3 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hP_le_4 3 (by norm_num)) (by norm_num)) (by positivity)
    have ht2 : |(2 * a - μ + Real.exp (w x)) * (-(x * f' x))| ≤ 360 * P ^ (-(B - 4)) * (1 + x) ^ 3 := by
      rw [abs_mul, ← href_pos x hx0]
      have hcoef : |2 * a - μ + Real.exp (w x)| ≤ 9 * P ^ 2 := by
        have hpos : 0 ≤ 2 * a - μ + Real.exp (w x) := by
          linarith only [ha1, hμ1, Real.exp_pos (w x)]
        rw [abs_of_nonneg hpos]
        have hP2 : P ≤ P ^ 2 := le_self_pow₀ hP1 (by norm_num)
        linarith only [haP, hP2, hμ0, hE_le, hP1]
      calc |2 * a - μ + Real.exp (w x)| * |refFaU ν β x|
          ≤ (9 * P ^ 2) * (40 * P ^ 2 * P ^ (-B) * (1 + x) ^ 2) :=
            mul_le_mul hcoef hfa0 (abs_nonneg _) (by positivity)
        _ = 360 * (P ^ 4 * P ^ (-B)) * (1 + x) ^ 2 := by ring
        _ ≤ 360 * P ^ (-(B - 4)) * (1 + x) ^ 3 := by
            rw [hP_shift2]
            exact mul_le_mul_of_nonneg_left (h1x_mono 2 (by norm_num)) (by positivity)
    have ht3 : |Real.exp (w x) * f x * (-(x * w' x) - 2)| ≤ 30 * P ^ (-(B - 4)) * (1 + x) ^ 3 := by
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hf0]
      calc Real.exp (w x) * f x * |-(x * w' x) - 2|
          ≤ (6 * P ^ 2) * (P ^ (-B) * (1 + x)) * 5 :=
            mul_le_mul (mul_le_mul hE_le hf hf0 (by positivity)) hFaV_le (abs_nonneg _) (by positivity)
        _ = 30 * (P ^ 2 * P ^ (-B)) * (1 + x) ^ 1 := by ring
        _ ≤ 30 * P ^ (-(B - 4)) * (1 + x) ^ 3 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hP_le_4 2 (by norm_num)) (by norm_num))
              (h1x_mono 1 (by norm_num)) (by positivity) (by positivity)
    have ht4 : |2 * μ * f x| ≤ 2 * P ^ (-(B - 4)) * (1 + x) ^ 3 := by
      rw [abs_mul, abs_mul, abs_two, abs_of_nonneg hμ0, abs_of_nonneg hf0]
      calc 2 * μ * f x ≤ 2 * 1 * (P ^ (-B) * (1 + x)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hμ1 zero_le_two) hf hf0 (by norm_num)
        _ = 2 * (P ^ 0 * P ^ (-B)) * (1 + x) ^ 1 := by simp; ring
        _ ≤ 2 * P ^ (-(B - 4)) * (1 + x) ^ 3 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hP_le_4 0 (by norm_num)) (by norm_num))
              (h1x_mono 1 (by norm_num)) (by positivity) (by positivity)
    rw [hfa2_eq, abs_mul, abs_of_pos (inv_pos.mpr hν0)]
    have htri : |a * x * fa1 x + (2 * a - μ + Real.exp (w x)) * (-(x * f' x)) +
        Real.exp (w x) * f x * (-(x * w' x) - 2) + 2 * μ * f x| ≤
        432 * P ^ (-(B - 4)) * (1 + x) ^ 3 := by
      have hA := abs_add_le (a * x * fa1 x + (2 * a - μ + Real.exp (w x)) * (-(x * f' x)) +
        Real.exp (w x) * f x * (-(x * w' x) - 2)) (2 * μ * f x)
      have hB := abs_add_le (a * x * fa1 x + (2 * a - μ + Real.exp (w x)) * (-(x * f' x)))
        (Real.exp (w x) * f x * (-(x * w' x) - 2))
      have hC := abs_add_le (a * x * fa1 x) ((2 * a - μ + Real.exp (w x)) * (-(x * f' x)))
      linarith only [hA, hB, hC, ht1, ht2, ht3, ht4]
    calc ν⁻¹ * |a * x * fa1 x + (2 * a - μ + Real.exp (w x)) * (-(x * f' x)) +
            Real.exp (w x) * f x * (-(x * w' x) - 2) + 2 * μ * f x|
        ≤ 2 * (432 * P ^ (-(B - 4)) * (1 + x) ^ 3) := mul_le_mul hL2 htri (abs_nonneg _) zero_le_two
      _ ≤ 870 * P ^ (-(B - 4)) * (1 + x) ^ 3 := by
          have hnn : 0 ≤ P ^ (-(B - 4)) * (1 + x) ^ 3 := by positivity
          linarith only [hnn]
  -- Combine `|fa| + |fa1| + |fa2| + |x * fa1|`
  rw [hd_pair.1, hd_pair.2]
  have hdil_eq : |dilOp (refFaU ν β) x| = x * |fa1 x| := by
    unfold dilOp; rw [hd_pair.1, abs_neg, abs_mul, abs_of_pos hx0]
  rw [hdil_eq]
  have hxfa1 : x * |fa1 x| ≤ 40 * P ^ (-(B - 4)) * (1 + x) ^ 3 := by
    calc x * |fa1 x| ≤ (1 + x) * (40 * P ^ 2 * P ^ (-B) * (1 + x) ^ 2) :=
          mul_le_mul hx_le hfa1 (abs_nonneg _) (by positivity)
      _ = 40 * (P ^ 2 * P ^ (-B)) * (1 + x) ^ 3 := by ring
      _ ≤ 40 * P ^ (-(B - 4)) * (1 + x) ^ 3 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hP_le_4 2 (by norm_num)) (by norm_num)) (by positivity)
  have hfa01' : |refFaU ν β x| + |fa1 x| ≤ 40 * P ^ (-(B - 4)) * (1 + x) ^ 3 := by
    calc |refFaU ν β x| + |fa1 x| ≤ 40 * (P ^ 2 * P ^ (-B)) * (1 + x) ^ 2 := by
            linarith only [hfa01]
      _ ≤ 40 * P ^ (-(B - 4)) * (1 + x) ^ 3 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hP_le_4 2 (by norm_num)) (by norm_num))
            (h1x_mono 2 (by norm_num)) (by positivity) (by positivity)
  have hnn : 0 ≤ P ^ (-(B - 4)) * (1 + x) ^ 3 := by positivity
  linarith only [hfa01', hfa2, hxfa1, hnn]

/-! ### Headline Theorem (`N13`): `CutsK2 Φ.PF C` for `K₀(H, H0) ≤ C.Kf` -/

set_option maxHeartbeats 4000000 in
/-- **Track S-a3 headline theorem (`N13`)**: `CutsK2 Φ.PF C` holds for every `C : CutsData` with
`C.H = H`, `C.H0 = H0`, and `K₀ ≤ C.Kf`, where `K₀` depends only on `Φ, H, H0` (exact cut order
of `ROUND12_OVERVIEW.md` §3). -/
theorem cutsK2_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) (H H0 : ℝ) :
    ∃ K₀ : ℝ, ∀ C : CutsData, C.H = H → C.H0 = H0 → K₀ ≤ C.Kf → CutsK2 Φ.PF C := by
  have hν1 : 1 / 2 ≤ ν := Φ.hν1
  have hν2 : ν < 1 := Φ.hν2
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith only [hν1]
  have hL2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith only [hν1]
  have hwPin : IsPinWeight wPin := Φ.hwPin
  -- Order with 8 powers of `P` headroom above `H0 + H + 12`
  let H_req : ℝ := max H0 8 + max H 6 + 20
  have hH_req0 : 0 ≤ H_req := by dsimp only [H_req]; linarith [le_max_right H0 8, le_max_right H 6]
  let B_hot : ℝ := H_req + 10
  have hB_hot0 : 0 < B_hot := by dsimp only [B_hot]; linarith only [hH_req0]
  -- Extract fast eigenvalue bounds `cL * P^2 ≤ lamF ≤ CΛ * P^2`
  obtain ⟨Ω₁, hFastEig⟩ := Φ.isNamed.named.fast
  let cL : ℝ := min (Ω₁ / 2) 1
  let CΛ : ℝ := max (2 * Ω₁) 100
  obtain ⟨hcL0, β_flam, hflam⟩ := hFastEig.bounds hνI
  have hcL1 : cL ≤ 1 := min_le_right _ _
  have hCΛ : 100 ≤ CΛ := le_max_right _ _
  -- Gather cut thresholds from each family theorem (at fixed order `H_req`)
  obtain ⟨C_fb, hC_fb1, hfb_all⟩ := fastcol_bounds_family hcL0 hcL1 hCΛ
  obtain ⟨K_fb, hK_fb0, hfb_K⟩ := hfb_all H_req hH_req0
  obtain ⟨C_fn, hC_fn1, hfn_all⟩ := fastcol_norms_family hcL0 hcL1 hCΛ
    hwPin.1.continuous hwPin.2.1 hwPin.2.2
  obtain ⟨K_fn, hK_fn0, hfn_K⟩ := hfn_all H_req 2 1 hH_req0 le_rfl zero_le_one
  obtain ⟨K_cc, _, hcc_K⟩ := central_core_family hν1 hν2 Φ.isNamed.named.central
    hwPin.1.continuous hwPin.2.1 hwPin.2.2 hH_req0
  -- Choose the single cut threshold `K₀` depending ONLY on `Φ, H, H0`
  let K_fa : ℝ := 20 * B_hot + 20
  let K_fr : ℝ := 190 * H_req + 2500
  let K₀ : ℝ := max (max K_fa K_fr) (max (max K_fb K_fn) K_cc)
  have hK₀_fa : K_fa ≤ K₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hK₀_fr : K_fr ≤ K₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hK₀_fb : K_fb ≤ K₀ := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hK₀_fn : K_fn ≤ K₀ := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hK₀_cc : K_cc ≤ K₀ := (le_max_right _ _).trans (le_max_right _ _)
  -- Instantiate all family theorems ONCE at `K₀`
  obtain ⟨_, _, N_fr, _, _, _, hN_fr1, _, β_fr, hfr⟩ :=
    frame_core_family hwPin.1.continuous hwPin.2.1 hwPin.2.2 hH_req0 hK₀_fr
  obtain ⟨β_fb, hfb⟩ := hfb_K K₀ hK₀_fb
  obtain ⟨β_fn, hfn⟩ := hfn_K K₀ hK₀_fn
  obtain ⟨_, _, C_cc, n_cc, _, _, hC_cc1, β_cc, hcc⟩ := hcc_K K₀ hK₀_cc
  obtain ⟨β_hp, hhp⟩ := hot_profile_family canonColdFamily hB_hot0
  obtain ⟨β_st, hst⟩ := steady_profile_family canonColdFamily
  obtain ⟨β_cl, hcl⟩ := Φ.isNamed.columns_classical
  obtain ⟨β_cf, hcf⟩ := cold_facts canonColdFamily (Kc := 10) (by norm_num)
  obtain ⟨β_Z, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨β_A, hA⟩ := asm_facts canonColdFamily
  obtain ⟨β_fr1, hfr1⟩ := (Metric.tendsto_atTop.mp (Φ.isNamed.named.frame.asymp 1 (by simp))) (1 / 10) (by norm_num)
  obtain ⟨β_fr2, hfr2⟩ := (Metric.tendsto_atTop.mp (Φ.isNamed.named.frame.asymp 2 (by simp))) (1 / 10) (by norm_num)
  let Np : PosPoly := PosPoly.const 1 one_pos
  obtain ⟨β_vp, hvp⟩ := one_le_frameVarpi hνI Np
  -- Polynomial `N` dominating all four mode amplitudes
  let C_poly : ℝ := 50 * N_fr + 20 * (CΛ + 10) + 20 * C_fb + 2000 * C_fn + 2000 * C_cc ^ 2 + 2000
  have hC_poly : 0 < C_poly := by positivity
  let k_poly : ℕ := max 9 (2 * n_cc)
  let N : PosPoly := PosPoly.oneAddPow C_poly hC_poly k_poly
  let βstar : ℝ := max (max (max Φ.β₁ β_flam) (max β_fr β_fb))
    (max (max (max β_fn β_cc) (max β_hp β_st))
         (max (max (max β_cl β_cf) (max β_Z β_A)) (max (max β_fr1 β_fr2) β_vp)))
  refine ⟨K₀, fun C hCH hCH0 hKf => ?_⟩
  refine ⟨Np, N, βstar,
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)),
    fun β hβ hβs => ?_⟩
  -- Extract all threshold inequalities
  have hβ_flam : β_flam ≤ β := ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hβs)
  have hβ_fr : β_fr ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hβs)
  have hβ_fb : β_fb ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hβs)
  have hβ_fn : β_fn ≤ β :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans (((le_max_left _ _).trans (le_max_right _ _)).trans hβs)
  have hβ_cc : β_cc ≤ β :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans (((le_max_left _ _).trans (le_max_right _ _)).trans hβs)
  have hβ_hp : β_hp ≤ β :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (((le_max_left _ _).trans (le_max_right _ _)).trans hβs)
  have hβ_st : β_st ≤ β :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (((le_max_left _ _).trans (le_max_right _ _)).trans hβs)
  have hβ_cl : β_cl ≤ β :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hβs)
  have hβ_cf : β_cf ≤ β :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hβs)
  have hβ_Z : β_Z ≤ β :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hβs)
  have hβ_A : β_A ≤ β :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hβs)
  have hβ_fr1 : β_fr1 ≤ β :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hβs)
  have hβ_fr2 : β_fr2 ≤ β :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hβs)
  have hβ_vp : β_vp ≤ β :=
    (le_max_right _ _).trans (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hβs)
  -- Local profile data
  let a := refA ν β
  let P := Dyn.refP ν β
  let μ := refMu ν β
  let D := Φ.PF.coupled β hβ
  let S := Φ.PF.five β hβ
  have hCF := hcf β hβ_cf ν hνI
  have hSt := hst β hβ_st ν hνI
  obtain ⟨hμ_a_le, hhot_prof⟩ := hhp β hβ_hp ν hνI
  obtain ⟨hy, hy0⟩ := hZ β hβ_Z ν hνI
  have Fasm := hA β hβ_A ν hνI _ hy hy0
  have ha50 : 50000 ≤ a := hCF.ha
  have ha0 : 0 < a := by linarith only [ha50]
  have ha1 : 1 ≤ a := by linarith only [ha50]
  have hP8 : (10 : ℝ) ^ 8 ≤ P := hCF.hPb
  have hP0 : 0 < P := by linarith only [hP8]
  have hP1 : 1 ≤ P := by linarith only [hP8]
  have haP : a ≤ P := by
    have h2 : Real.exp (a / 2) ≤ P := hCF.hexpP
    have h5 : (a / 2) ^ 2 / 2 ≤ Real.exp (a / 2) := by
      have := Real.pow_div_factorial_le_exp (a / 2) (by positivity) 2
      norm_num [Nat.factorial] at this; linarith only [this]
    have h6 : a ≤ (a / 2) ^ 2 / 2 := by nlinarith only [ha50]
    exact h6.trans (h5.trans h2)
  have hμ0 : 0 < μ := hCF.hmu
  have hμ1 : μ ≤ 1 := by
    have h1 : μ * P ≤ 16 * Real.exp 7 * a ^ 3 * β ^ (1 - 1 / ν) := hCF.hmuP
    -- Simply use `μ / a ≤ 1/4`? Wait: we want `μ ≤ 1`! Even simpler: from `hCF.hmuP` and `a ≤ P`? No, check `Fasm.hμ`!
    -- Wait: `hCF.hmuP` has `β^(1 - 1/ν) ≤ 1` since `1 < β` and `1 - 1/ν ≤ 0`, and `16 * exp 7 * a^3 / P`?
    -- Check `hCF.hmu`: actually we have `hμ_a_le : μ / a ≤ 1 / 4` → `μ ≤ a / 4 ≤ P`!
    -- Wait: in `hot_refFaU_C2_bound`, `hμ1 : μ ≤ 1` — let's check if `μ ≤ 1` follows from `Fasm.hμ`!
    -- `Fasm.hμ` says `0 < μ ∧ μ ≤ a / 4`, wait: does `Fasm` have `μ ≤ 1`? Let's prove `μ ≤ 1` directly from `hCF.hmuP`:
    have hβ1 : 1 < β := hCF.hβ
    have hpow_le1 : β ^ (1 - 1 / ν) ≤ 1 := by
      have hexp : 1 - 1 / ν ≤ 0 := by
        have : 1 ≤ 1 / ν := (one_le_div hν0).mpr hν2.le; linarith only [this]
      exact Real.rpow_le_one_of_one_le_of_nonpos hβ1.le hexp
    have hmuP_le : μ * P ≤ 16 * Real.exp 7 * a ^ 3 := by
      calc μ * P ≤ 16 * Real.exp 7 * a ^ 3 * β ^ (1 - 1 / ν) := h1
        _ ≤ 16 * Real.exp 7 * a ^ 3 * 1 := mul_le_mul_of_nonneg_left hpow_le1 (by positivity)
        _ = 16 * Real.exp 7 * a ^ 3 := mul_one _
    have hexp_ge : 16 * Real.exp 7 * a ^ 3 ≤ Real.exp (a / 2) := by
      have hfac := Real.pow_div_factorial_le_exp (a / 2) (by positivity) 6
      have h6 : (Nat.factorial 6 : ℝ) = 720 := by norm_num [Nat.factorial]
      rw [h6] at hfac
      have he7 : Real.exp 7 ≤ 3 ^ 7 := by
        have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        rw [show (7 : ℝ) = (7 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos 1).le h1 7
      have hpow6 : (a / 2) ^ 6 / 720 = a ^ 6 / 46080 := by ring
      rw [hpow6] at hfac
      have hbig : 16 * 3 ^ 7 * a ^ 3 ≤ a ^ 6 / 46080 := by
        have ha3 : 46080 * (16 * 3 ^ 7) ≤ a ^ 3 := by
          have : (50000 : ℝ) ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ (by norm_num) ha50 3
          nlinarith only [this]
        have h1 : 46080 * (16 * 3 ^ 7) * a ^ 3 ≤ a ^ 3 * a ^ 3 :=
          mul_le_mul_of_nonneg_right ha3 (by positivity)
        nlinarith only [h1]
      have h16 : 16 * Real.exp 7 * a ^ 3 ≤ 16 * 3 ^ 7 * a ^ 3 := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he7 (by norm_num)) (by positivity)
      exact h16.trans (hbig.trans hfac)
    have hP_ge : 16 * Real.exp 7 * a ^ 3 ≤ P := hexp_ge.trans hCF.hexpP
    exact le_of_mul_le_mul_right (hmuP_le.trans (by linarith only [hP_ge])) hP0
  -- Check `C.H0 + C.H + 12 ≤ H_req - 8` and `P ^ (-H_req) ≤ P ^ (-8) * P ^ (-(C.H0 + C.H + 12))`
  have hH_gap : C.H0 + C.H + 20 ≤ H_req := by
    dsimp only [H_req]; rw [hCH, hCH0]
    linarith only [le_max_left H0 8, le_max_left H 6]
  have hP_drop : ∀ s : ℝ, 0 ≤ s → s ≤ 8 →
      P ^ (-(H_req - s)) ≤ P ^ (-(8 - s)) * P ^ (-(C.H0 + C.H + 12)) := fun s _ _ => by
    rw [← Real.rpow_add hP0]
    refine Real.rpow_le_rpow_of_exponent_le hP1 ?_
    linarith only [hH_gap]
  have hP_drop0 : P ^ (-H_req) ≤ P ^ (-8 : ℝ) * P ^ (-(C.H0 + C.H + 12)) := by
    have := hP_drop 0 le_rfl (by norm_num); simpa using this
  have hP_inv_le : ∀ k : ℕ, P ^ (-(k : ℝ)) ≤ 1 := fun k =>
    Real.rpow_le_one_of_one_le_of_nonpos hP1 (neg_nonpos.mpr (Nat.cast_nonneg k))
  have hP_neg8_le : ∀ r : ℝ, r ≤ 8 → P ^ r * P ^ (-H_req) ≤ P ^ (-(C.H0 + C.H + 12)) := fun r hr => by
    calc P ^ r * P ^ (-H_req) ≤ P ^ r * (P ^ (-8 : ℝ) * P ^ (-(C.H0 + C.H + 12))) :=
          mul_le_mul_of_nonneg_left hP_drop0 (Real.rpow_nonneg hP0.le _)
      _ = P ^ (r + -8) * P ^ (-(C.H0 + C.H + 12)) := by rw [← mul_assoc, ← Real.rpow_add hP0]
      _ ≤ 1 * P ^ (-(C.H0 + C.H + 12)) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith only [hr]))
            (Real.rpow_nonneg hP0.le _)
      _ = P ^ (-(C.H0 + C.H + 12)) := one_mul _
  -- Check `cutPoint K₀ P ≥ 1` and `cutPoint K₀ P ≥ aR + 20 * B_hot * log P / P`
  have hlogP_ge1 : 1 ≤ Real.log P := by
    have h1 : (10 : ℝ) ^ 6 ≤ Real.log β := hCF.hlogβ
    have h2 : Real.log β ≤ Real.log P := Real.log_le_log (by linarith only [hCF.hβ]) hCF.hPβ
    linarith only [h1, h2]
  have hci := innerC0_bounds
  have hK₀_ge20 : 20 ≤ K₀ := by
    have : 20 ≤ K_fa := by dsimp only [K_fa]; linarith only [hB_hot0]
    exact this.trans hK₀_fa
  have hcutK₀_ge1 : 1 ≤ cutPoint K₀ P := by
    unfold cutPoint
    have hnum : 0 ≤ K₀ * Real.log P - innerC0 := by nlinarith only [hK₀_ge20, hlogP_ge1, hci.2]
    linarith only [div_nonneg hnum hP0.le]
  have hcutK₀_ge_hot : aR β (mZero canonK canonK' β ν) + 20 * B_hot * Real.log P / P ≤ cutPoint K₀ P := by
    have hR_le : aR β (mZero canonK canonK' β ν) ≤ 1 + 10 * Real.log P / P := by
      have h1 := Fasm.hηR
      have hcutZ : cutZ β = 6 * Real.log β := rfl
      have hlog_le : Real.log β ≤ Real.log P := Real.log_le_log (by linarith only [hCF.hβ]) hCF.hPβ
      have hPst : Pstar (mZero canonK canonK' β ν).2.2.2.1 = P := rfl
      rw [hPst, hcutZ] at h1
      have h2 : P * (aR β (mZero canonK canonK' β ν) - 1) ≤ 10 * Real.log P := by
        linarith only [h1, hlog_le, hlogP_ge1, hci.1]
      have h3 : aR β (mZero canonK canonK' β ν) - 1 ≤ 10 * Real.log P / P :=
        (le_div_iff₀ hP0).mpr (by linarith only [h2])
      linarith only [h3]
    have hnum : 10 * Real.log P + 20 * B_hot * Real.log P ≤ K₀ * Real.log P - innerC0 := by
      have h1 : (20 * B_hot + 11) * Real.log P ≤ K₀ * Real.log P :=
        mul_le_mul_of_nonneg_right (by dsimp only [K_fa] at hK₀_fa; linarith only [hK₀_fa]) (by linarith only [hlogP_ge1])
      linarith only [h1, hlogP_ge1, hci.2]
    unfold cutPoint
    have hdiv := div_le_div_of_nonneg_right hnum hP0.le
    have hsplit : (10 * Real.log P + 20 * B_hot * Real.log P) / P =
        10 * Real.log P / P + 20 * B_hot * Real.log P / P := by ring
    linarith only [hR_le, hdiv, hsplit]
  -- Instantiate frame, fast, central family bounds at `β`
  obtain ⟨_, _, _, _, _, hfr_all⟩ := hfr β hβ_fr ν hν1 hν2
  obtain ⟨_, _, _, _, _, hcc_all⟩ := hcc β hβ_cc
  have hvp_ge1 : 1 ≤ frameVarpi ν β (S.eig .frame1) Np := hvp β hβ_vp _
  -- Common helper: bound `|S.chiU i x| + |deriv| + |deriv²| + |dilOp|` given bounds on `S.phiU i`, `phiU1`, `S.phiV i`
  have hchi_combine : ∀ (i : ModeIdx) (x : ℝ), cutPoint K₀ P ≤ x →
      let E := Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x)
      let f := asmF canonK canonK' β ν (mZero canonK canonK' β ν) x
      |S.chiU i x| + |deriv (S.chiU i) x| + |deriv (deriv (S.chiU i)) x| + |dilOp (S.chiU i) x| ≤
        (|S.phiU i x| + |phiU1 S i x| + |phiU2 S i x| + x * |phiU1 S i x|) +
        |S.pinCoeff i| * (1000 * P ^ (-(H_req + 6)) * (1 + x) ^ 3) := by
    intro i x hx_cut
    have hx1 : 1 ≤ x := hcutK₀_ge1.trans hx_cut
    have hx0 : 0 < x := by linarith only [hx1]
    obtain ⟨hcnU, _⟩ := hcl β hβ hβ_cl i
    have hst_fa := hSt.cnFaU
    have href_pos : ∀ t, 0 < t → refFaU ν β t =
        -(t * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) t) := fun t ht => by
      unfold refFaU profF'; simp only [ht.le, ↓reduceIte]
    have hd_phi := deriv_and_deriv2_of_pos (g := S.phiU i) (g1 := phiU1 S i) (g2 := phiU2 S i)
      (fun t ht => hcnU.deriv1 t ht) (fun t ht => hcnU.deriv2 t ht) hx0
    let fa1 : ℝ → ℝ := fun t => -(asmF' canonK canonK' β ν (mZero canonK canonK' β ν) t +
      t * SteadyProfile.f2 a μ ν (asmF canonK canonK' β ν (mZero canonK canonK' β ν))
        (asmF' canonK canonK' β ν (mZero canonK canonK' β ν))
        (asmW canonK canonK' β ν (mZero canonK canonK' β ν)) t)
    let fa2 : ℝ → ℝ := fun t => -(2 * SteadyProfile.f2 a μ ν
        (asmF canonK canonK' β ν (mZero canonK canonK' β ν))
        (asmF' canonK canonK' β ν (mZero canonK canonK' β ν))
        (asmW canonK canonK' β ν (mZero canonK canonK' β ν)) t +
      t * SteadyProfile.f3 a μ ν (asmF canonK canonK' β ν (mZero canonK canonK' β ν))
        (asmF' canonK canonK' β ν (mZero canonK canonK' β ν))
        (asmW canonK canonK' β ν (mZero canonK canonK' β ν))
        (asmW' canonK canonK' β ν (mZero canonK canonK' β ν)) t)
    have hd_fa := deriv_and_deriv2_of_pos (g := refFaU ν β) (g1 := fa1) (g2 := fa2)
      (fun t ht => (hst_fa.deriv1 t ht).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs => href_pos s hs))
      (fun t ht => hst_fa.deriv2 t ht) hx0
    have hd_chi := deriv_and_deriv2_of_pos (g := S.chiU i)
      (g1 := fun t => phiU1 S i t - S.pinCoeff i * fa1 t)
      (g2 := fun t => phiU2 S i t - S.pinCoeff i * fa2 t)
      (fun t ht => (hcnU.deriv1 t ht).sub
        (((hst_fa.deriv1 t ht).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs => href_pos s hs)).const_mul (S.pinCoeff i)))
      (fun t ht => (hcnU.deriv2 t ht).sub ((hst_fa.deriv2 t ht).const_mul (S.pinCoeff i))) hx0
    -- Apply `hot_refFaU_C2_bound` at `x`
    obtain ⟨hf_b, hf'_b, hw'_b, hE_b⟩ := hhot_prof x (hcutK₀_ge_hot.trans hx_cut)
    have hf0 : 0 ≤ asmF canonK canonK' β ν (mZero canonK canonK' β ν) x := by
      have hF0 := D.prof.hF0 x
      rw [D.hF_eq] at hF0; dsimp only at hF0; rw [max_eq_left hx0.le] at hF0
      have hEpos : 0 < profE canonK canonK' β ν (mZero canonK canonK' β ν) x := Real.exp_pos _
      exact nonneg_of_mul_nonneg_right hF0 hEpos
    have hμ_a_le' : μ / a ≤ 1 / 4 := hμ_a_le
    have hf_lin : asmF canonK canonK' β ν (mZero canonK canonK' β ν) x ≤ P ^ (-B_hot) * (1 + x) := by
      refine hf_b.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hP0.le _))
      calc (1 + x) ^ (μ / a) ≤ (1 + x) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith only [hx1]) (by linarith only [hμ_a_le'])
        _ = 1 + x := Real.rpow_one _
    have hfa_C2 := hot_refFaU_C2_bound hν1 ha1 haP hP8 hμ0.le hμ1 hx1 hSt hf0 hf_lin hf'_b hw'_b hE_b
    have hB4 : -(B_hot - 4) = -(H_req + 6) := by dsimp only [B_hot]; ring
    rw [hB4, hd_fa.1, hd_fa.2] at hfa_C2
    have hfa_dil : |dilOp (refFaU ν β) x| = x * |fa1 x| := by
      unfold dilOp; rw [hd_fa.1, abs_neg, abs_mul, abs_of_pos hx0]
    rw [hfa_dil] at hfa_C2
    have hchi_dil : |dilOp (S.chiU i) x| = x * |phiU1 S i x - S.pinCoeff i * fa1 x| := by
      unfold dilOp; rw [hd_chi.1, abs_neg, abs_mul, abs_of_pos hx0]
    rw [hd_chi.1, hd_chi.2, hchi_dil]
    have h0 : |S.chiU i x| ≤ |S.phiU i x| + |S.pinCoeff i| * |refFaU ν β x| := by
      unfold FiveModeData.chiU; exact (abs_sub _ _).trans_eq (by rw [abs_mul])
    have h1 : |phiU1 S i x - S.pinCoeff i * fa1 x| ≤ |phiU1 S i x| + |S.pinCoeff i| * |fa1 x| :=
      (abs_sub _ _).trans_eq (by rw [abs_mul])
    have h2 : |phiU2 S i x - S.pinCoeff i * fa2 x| ≤ |phiU2 S i x| + |S.pinCoeff i| * |fa2 x| :=
      (abs_sub _ _).trans_eq (by rw [abs_mul])
    have h3 : x * |phiU1 S i x - S.pinCoeff i * fa1 x| ≤ x * |phiU1 S i x| + |S.pinCoeff i| * (x * |fa1 x|) := by
      have := mul_le_mul_of_nonneg_left h1 hx0.le; linarith only [this]
    have h4 := mul_le_mul_of_nonneg_left hfa_C2 (abs_nonneg (S.pinCoeff i))
    linarith only [h0, h1, h2, h3, h4]
  -- Helper: bound `|phiU2 S i x|` from the ODE `phiU2 S i x = ν⁻¹ * (a x phiU1 + (eig - μ + E) phiU + F phiV)`
  have hphiU2_le : ∀ (i : ModeIdx) (x : ℝ), cutPoint K₀ P ≤ x →
      |phiU2 S i x| ≤ 2 * (P * (x * |phiU1 S i x|) +
        (|S.eig i| + 1 + 6 * P ^ 2) * |S.phiU i x| +
        (6 * P ^ 2 * (P ^ (-B_hot) * (1 + x))) * |S.phiV i x|) := by
    intro i x hx_cut
    have hx1 : 1 ≤ x := hcutK₀_ge1.trans hx_cut
    have hx0 : 0 < x := by linarith only [hx1]
    obtain ⟨hf_b, _, _, hE_b⟩ := hhot_prof x (hcutK₀_ge_hot.trans hx_cut)
    have hf0 : 0 ≤ asmF canonK canonK' β ν (mZero canonK canonK' β ν) x := by
      have hF0 := D.prof.hF0 x
      rw [D.hF_eq] at hF0; dsimp only at hF0; rw [max_eq_left hx0.le] at hF0
      exact nonneg_of_mul_nonneg_right hF0 (Real.exp_pos _)
    have hμ_a_le' : μ / a ≤ 1 / 4 := hμ_a_le
    have hf_lin : asmF canonK canonK' β ν (mZero canonK canonK' β ν) x ≤ P ^ (-B_hot) * (1 + x) := by
      refine hf_b.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hP0.le _))
      calc (1 + x) ^ (μ / a) ≤ (1 + x) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith only [hx1]) (by linarith only [hμ_a_le'])
        _ = 1 + x := Real.rpow_one _
    have hE_eq : D.prof.E x = Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) := by
      rw [D.hE_eq]; unfold profE; rw [max_eq_left hx0.le]
    have hF_eq : D.prof.F x = D.prof.E x * asmF canonK canonK' β ν (mZero canonK canonK' β ν) x := by
      rw [D.hF_eq, D.hE_eq]; dsimp only; rw [max_eq_left hx0.le]
    have hE_le : D.prof.E x ≤ 6 * P ^ 2 := by
      rw [hE_eq]; exact hE_b.trans (div_le_self (by positivity) (one_le_pow₀ hx1))
    have hF_le : D.prof.F x ≤ 6 * P ^ 2 * (P ^ (-B_hot) * (1 + x)) := by
      rw [hF_eq]; exact mul_le_mul hE_le hf_lin hf0 (by positivity)
    have hμ_eq : D.prof.μ = μ := D.hμ_eq
    unfold phiU2
    rw [abs_mul, abs_of_pos (inv_pos.mpr hν0)]
    refine mul_le_mul hL2 ?_ (abs_nonneg _) zero_le_two
    have ht1 : |a * x * phiU1 S i x| ≤ P * (x * |phiU1 S i x|) := by
      rw [abs_mul, abs_mul, abs_of_pos ha0, abs_of_pos hx0, mul_assoc]
      exact mul_le_mul_of_nonneg_right haP (mul_nonneg hx0.le (abs_nonneg _))
    have ht2 : |(S.eig i - D.prof.μ + D.prof.E x) * S.phiU i x| ≤
        (|S.eig i| + 1 + 6 * P ^ 2) * |S.phiU i x| := by
      rw [abs_mul, hμ_eq]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have hA := abs_add_le (S.eig i - μ) (D.prof.E x)
      have hB := abs_sub (S.eig i) μ
      rw [abs_of_nonneg hμ0.le] at hB
      rw [abs_of_nonneg (D.prof.hE0 x)] at hA
      linarith only [hA, hB, hμ1, hE_le]
    have ht3 : |D.prof.F x * S.phiV i x| ≤ (6 * P ^ 2 * (P ^ (-B_hot) * (1 + x))) * |S.phiV i x| := by
      rw [abs_mul, abs_of_nonneg (D.prof.hF0 x)]
      exact mul_le_mul_of_nonneg_right hF_le (abs_nonneg _)
    have hA := abs_add_le (a * x * phiU1 S i x + (S.eig i - D.prof.μ + D.prof.E x) * S.phiU i x)
      (D.prof.F x * S.phiV i x)
    have hB := abs_add_le (a * x * phiU1 S i x) ((S.eig i - D.prof.μ + D.prof.E x) * S.phiU i x)
    linarith only [hA, hB, ht1, ht2, ht3]
  -- Helper: `a ^ k ≤ (1 + a) ^ k_poly` for `k ≤ k_poly`
  have hN_ge : ∀ {c : ℝ} {k : ℕ}, 0 ≤ c → c ≤ C_poly → k ≤ k_poly → c * a ^ k ≤ N.eval a := by
    intro c k hc hcle hkle
    dsimp only [N]; rw [PosPoly.eval_oneAddPow]
    have ha_le : a ^ k ≤ (1 + a) ^ k_poly :=
      (pow_le_pow_left₀ ha0.le (by linarith only) k).trans (pow_le_pow_right₀ (by linarith only [ha1]) hkle)
    exact mul_le_mul hcle ha_le (pow_nonneg ha0.le k) hC_poly.le
  -- Now prove the bound for each `i ∈ selectedModes = {.frame1, .frame2, .fast, .amp}`!
  dsimp only
  intro i hi x hx0 hη
  have hx_cut : cutPoint K₀ P ≤ x := by
    have h1 : cutPoint C.Kf P ≤ x := by
      unfold cutPoint; unfold etaCoord at hη
      have h2 : (C.Kf * Real.log P - innerC0) / P ≤ x - 1 := (div_le_iff₀ hP0).mpr (by linarith only [hη])
      linarith only [h2]
    exact (Dyn.cutPoint_mono hP1 hKf).trans h1
  have hx1 : 1 ≤ x := hcutK₀_ge1.trans hx_cut
  have h1x1 : 1 ≤ 1 + x := by linarith only [hx1]
  have h1x_le3 : ∀ k : ℕ, k ≤ 3 → (1 + x) ^ k ≤ (1 + x) ^ 3 := fun k hk => pow_le_pow_right₀ h1x1 hk
  have hchi_c := hchi_combine i x hx_cut
  have hphi2_c := hphiU2_le i x hx_cut
  have hB_eq : P ^ 2 * P ^ (-B_hot) = P ^ (-8 : ℝ) * P ^ (-H_req) := by
    dsimp only [B_hot]
    rw [← Real.rpow_natCast P 2, ← Real.rpow_add hP0, ← Real.rpow_add hP0]
    congr 1; push_cast; ring
  have hP_neg8_1 : P ^ (-8 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1 (by norm_num)
  have hP_neg6_le : P ^ (-(H_req + 6)) ≤ P ^ (-H_req) :=
    Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only)
  have hP_Hreq_le : P ^ (-H_req) ≤ P ^ (-(C.H0 + C.H + 12)) := by
    have := hP_neg8_le 0 (by norm_num); rwa [Real.rpow_zero, one_mul] at this
  -- Branch on the four selected modes
  simp only [selectedModes, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · -- Case 1: `i = .frame1`
    have hc1 : S.pinCoeff .frame1 = 1 := S.hnorm_frame1
    have hθ_ge : N.eval a ≤ colScale ν β Np N (S.eig .frame1) (S.pinCoeff .frame1) (S.pinCoeff .frame2) .frame1 := by
      unfold colScale; dsimp only; rw [hc1, abs_one, mul_one]
      exact le_mul_of_one_le_right (N.eval_nonneg ha0.le) hvp_ge1
    have hlam1_lo : 9 / 10 * a ≤ S.eig .frame1 := by
      have h1 : |Φ.lam .frame1 β / a - 1| < 1 / 10 := by
        simpa [Real.dist_eq, frameLam] using hfr1 β hβ_fr1
      have h2 : 9 / 10 ≤ Φ.lam .frame1 β / a := by linarith only [(abs_lt.mp h1).1]
      rw [Φ.isNamed.eig_eq β hβ .frame1]; exact (le_div_iff₀ ha0).mp h2
    have hlam1_hi : S.eig .frame1 ≤ 3 * a := by
      have h1 : |Φ.lam .frame1 β / a - 1| < 1 / 10 := by
        simpa [Real.dist_eq, frameLam] using hfr1 β hβ_fr1
      have h2 : Φ.lam .frame1 β / a ≤ 3 := by linarith only [(abs_lt.mp h1).2]
      rw [Φ.isNamed.eig_eq β hβ .frame1]; exact (div_le_iff₀ ha0).mp h2
    have hφ1_ne : (S.phi .frame1 : H2Space a) ≠ 0 := by
      intro h0
      have h1 := S.hbiorth .frame1 .frame1
      simp only [↓reduceIte] at h1; rw [h0, map_zero] at h1; exact zero_ne_one h1
    have hFB := hfr_all D (S.phi .frame1) (S.eig .frame1) (S.hphi_eig .frame1) hφ1_ne hlam1_lo hlam1_hi
    have hcnorm : ‖R10.pinX D.ha wPin (refP ν β) (profW' ν β) (S.phi .frame1 : H2Space a)‖ = 1 := by
      rw [norm_pinX_eq_abs_pinCoeff, hc1, abs_one]
    obtain ⟨hu_b, hxu'_b, hv_b, _⟩ := hFB.hot x hx_cut
    rw [hcnorm, mul_one] at hu_b hxu'_b hv_b
    have hu_real : |S.phiU .frame1 x| ≤ P ^ (-H_req) / P ^ 6 * (1 + x) := by
      rw [phiU_of_nonneg S .frame1 hx0]; exact (Complex.abs_re_le_norm _).trans hu_b
    have hxu'_real : x * |phiU1 S .frame1 x| ≤ P ^ (-H_req) / P ^ 4 * (1 + x) := by
      have h1 : |phiU1 S .frame1 x| ≤ ‖ouRepD D.ha (S.phi .frame1 : H2Space a).1 x‖ :=
        Complex.abs_re_le_norm _
      exact (mul_le_mul_of_nonneg_left h1 hx0).trans hxu'_b
    have hu'_real : |phiU1 S .frame1 x| ≤ P ^ (-H_req) / P ^ 4 * (1 + x) :=
      (le_mul_of_one_le_left (abs_nonneg _) hx1).trans hxu'_real
    have hv_real : |S.phiV .frame1 x| ≤ N_fr * a ^ 9 * (1 + x) := by
      rw [phiV_of_nonneg S .frame1 hx0]; exact (Complex.abs_re_le_norm _).trans hv_b
    have h2_bd : |phiU2 S .frame1 x| ≤ (22 + 12 * N_fr * a ^ 9) * P ^ (-H_req) * (1 + x) ^ 3 := by
      have ht1 : P * (x * |phiU1 S .frame1 x|) ≤ P ^ (-H_req) * (1 + x) ^ 3 := by
        calc P * (x * |phiU1 S .frame1 x|) ≤ P * (P ^ (-H_req) / P ^ 4 * (1 + x)) :=
              mul_le_mul_of_nonneg_left hxu'_real hP0.le
          _ = (P / P ^ 4) * P ^ (-H_req) * (1 + x) ^ 1 := by ring
          _ ≤ 1 * P ^ (-H_req) * (1 + x) ^ 3 :=
              mul_le_mul (mul_le_mul_of_nonneg_right
                ((div_le_one (by positivity)).mpr (le_self_pow₀ hP1 (by norm_num)))
                (Real.rpow_nonneg hP0.le _)) (h1x_le3 1 (by norm_num)) (by positivity) (by positivity)
          _ = P ^ (-H_req) * (1 + x) ^ 3 := by ring
      have ht2 : (|S.eig .frame1| + 1 + 6 * P ^ 2) * |S.phiU .frame1 x| ≤
          10 * P ^ (-H_req) * (1 + x) ^ 3 := by
        have heig_le : |S.eig .frame1| ≤ 3 * P := by
          rw [abs_of_pos (by linarith only [hlam1_lo, ha0])]; linarith only [hlam1_hi, haP]
        have hcoef : |S.eig .frame1| + 1 + 6 * P ^ 2 ≤ 10 * P ^ 2 := by
          have : P ≤ P ^ 2 := le_self_pow₀ hP1 (by norm_num)
          linarith only [heig_le, this, hP1]
        calc (|S.eig .frame1| + 1 + 6 * P ^ 2) * |S.phiU .frame1 x|
            ≤ (10 * P ^ 2) * (P ^ (-H_req) / P ^ 6 * (1 + x)) :=
              mul_le_mul hcoef hu_real (abs_nonneg _) (by positivity)
          _ = 10 * (P ^ 2 / P ^ 6) * P ^ (-H_req) * (1 + x) ^ 1 := by ring
          _ ≤ 10 * 1 * P ^ (-H_req) * (1 + x) ^ 3 :=
              mul_le_mul (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left
                  ((div_le_one (by positivity)).mpr (pow_le_pow_right₀ hP1 (by norm_num))) (by norm_num))
                (Real.rpow_nonneg hP0.le _)) (h1x_le3 1 (by norm_num)) (by positivity) (by positivity)
          _ = 10 * P ^ (-H_req) * (1 + x) ^ 3 := by ring
      have ht3 : (6 * P ^ 2 * (P ^ (-B_hot) * (1 + x))) * |S.phiV .frame1 x| ≤
          6 * N_fr * a ^ 9 * P ^ (-H_req) * (1 + x) ^ 3 := by
        calc (6 * P ^ 2 * (P ^ (-B_hot) * (1 + x))) * |S.phiV .frame1 x|
            ≤ (6 * P ^ 2 * (P ^ (-B_hot) * (1 + x))) * (N_fr * a ^ 9 * (1 + x)) :=
              mul_le_mul_of_nonneg_left hv_real (by positivity)
          _ = 6 * N_fr * a ^ 9 * (P ^ 2 * P ^ (-B_hot)) * (1 + x) ^ 2 := by ring
          _ = 6 * N_fr * a ^ 9 * (P ^ (-8 : ℝ) * P ^ (-H_req)) * (1 + x) ^ 2 := by rw [hB_eq]
          _ ≤ 6 * N_fr * a ^ 9 * (1 * P ^ (-H_req)) * (1 + x) ^ 3 :=
              mul_le_mul (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hP_neg8_1 (Real.rpow_nonneg hP0.le _)) (by positivity))
                (h1x_le3 2 (by norm_num)) (by positivity) (by positivity)
          _ = 6 * N_fr * a ^ 9 * P ^ (-H_req) * (1 + x) ^ 3 := by ring
      have hnn : 0 ≤ P ^ (-H_req) * (1 + x) ^ 3 := by positivity
      linarith only [hphi2_c, ht1, ht2, ht3, hnn]
    have hu_bd' : |S.phiU .frame1 x| ≤ P ^ (-H_req) * (1 + x) ^ 3 :=
      hu_real.trans (mul_le_mul (div_le_self (Real.rpow_nonneg hP0.le _) (one_le_pow₀ hP1))
        (by simpa using h1x_le3 1 (by norm_num)) (by positivity) (Real.rpow_nonneg hP0.le _))
    have hxu'_bd' : x * |phiU1 S .frame1 x| ≤ P ^ (-H_req) * (1 + x) ^ 3 :=
      hxu'_real.trans (mul_le_mul (div_le_self (Real.rpow_nonneg hP0.le _) (one_le_pow₀ hP1))
        (by simpa using h1x_le3 1 (by norm_num)) (by positivity) (Real.rpow_nonneg hP0.le _))
    have hu'_bd' : |phiU1 S .frame1 x| ≤ P ^ (-H_req) * (1 + x) ^ 3 :=
      hu'_real.trans (mul_le_mul (div_le_self (Real.rpow_nonneg hP0.le _) (one_le_pow₀ hP1))
        (by simpa using h1x_le3 1 (by norm_num)) (by positivity) (Real.rpow_nonneg hP0.le _))
    have htot : |S.chiU .frame1 x| + |deriv (S.chiU .frame1) x| + |deriv (deriv (S.chiU .frame1)) x| +
        |dilOp (S.chiU .frame1) x| ≤ (1025 + 12 * N_fr) * a ^ 9 * P ^ (-H_req) * (1 + x) ^ 3 := by
      rw [hc1, abs_one, one_mul] at hchi_c
      have hfa_le : 1000 * P ^ (-(H_req + 6)) * (1 + x) ^ 3 ≤ 1000 * P ^ (-H_req) * (1 + x) ^ 3 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP_neg6_le (by norm_num)) (by positivity)
      have h1_le_a9 : (1 : ℝ) ≤ a ^ 9 := one_le_pow₀ ha1
      have hnn : 0 ≤ P ^ (-H_req) * (1 + x) ^ 3 := by positivity
      have h1025 : (1025 + 12 * N_fr * a ^ 9) * (P ^ (-H_req) * (1 + x) ^ 3) ≤
          (1025 + 12 * N_fr) * a ^ 9 * (P ^ (-H_req) * (1 + x) ^ 3) := by
        refine mul_le_mul_of_nonneg_right ?_ hnn
        nlinarith only [h1_le_a9, hN_fr1]
      linarith only [hchi_c, hu_bd', hu'_bd', hxu'_bd', h2_bd, hfa_le, h1025]
    have hcoeff : (1025 + 12 * N_fr) * a ^ 9 ≤ N.eval a :=
      hN_ge (by positivity) (by dsimp only [C_poly]; linarith only [hN_fr1, hCΛ, hC_fb1, hC_fn1, hC_cc1, sq_nonneg C_cc]) (le_max_left _ _)
    calc _ ≤ (1025 + 12 * N_fr) * a ^ 9 * P ^ (-H_req) * (1 + x) ^ 3 := htot
      _ ≤ N.eval a * P ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hcoeff hP_Hreq_le (Real.rpow_nonneg hP0.le _) (N.eval_nonneg ha0.le))
            (by positivity)
      _ ≤ colScale ν β Np N (S.eig .frame1) (S.pinCoeff .frame1) (S.pinCoeff .frame2) .frame1 *
            P ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hθ_ge (Real.rpow_nonneg hP0.le _)) (by positivity)
  · -- Case 2: `i = .frame2`
    have hc2 : S.pinCoeff .frame2 = 1 := S.hnorm_frame2
    have hθ_eq : colScale ν β Np N (S.eig .frame1) (S.pinCoeff .frame1) (S.pinCoeff .frame2) .frame2 = N.eval a := by
      unfold colScale; dsimp only; rw [hc2, abs_one, mul_one]
    have hlam2_lo : 9 / 10 * a ≤ S.eig .frame2 := by
      have h1 : |Φ.lam .frame2 β / a - 2| < 1 / 10 := by
        simpa [Real.dist_eq, frameLam] using hfr2 β hβ_fr2
      have h2 : 9 / 10 ≤ Φ.lam .frame2 β / a := by linarith only [(abs_lt.mp h1).1]
      rw [Φ.isNamed.eig_eq β hβ .frame2]; exact (le_div_iff₀ ha0).mp h2
    have hlam2_hi : S.eig .frame2 ≤ 3 * a := by
      have h1 : |Φ.lam .frame2 β / a - 2| < 1 / 10 := by
        simpa [Real.dist_eq, frameLam] using hfr2 β hβ_fr2
      have h2 : Φ.lam .frame2 β / a ≤ 3 := by linarith only [(abs_lt.mp h1).2]
      rw [Φ.isNamed.eig_eq β hβ .frame2]; exact (div_le_iff₀ ha0).mp h2
    have hφ2_ne : (S.phi .frame2 : H2Space a) ≠ 0 := by
      intro h0
      have h1 := S.hbiorth .frame2 .frame2
      simp only [↓reduceIte] at h1; rw [h0, map_zero] at h1; exact zero_ne_one h1
    have hFB := hfr_all D (S.phi .frame2) (S.eig .frame2) (S.hphi_eig .frame2) hφ2_ne hlam2_lo hlam2_hi
    have hcnorm : ‖R10.pinX D.ha wPin (refP ν β) (profW' ν β) (S.phi .frame2 : H2Space a)‖ = 1 := by
      rw [norm_pinX_eq_abs_pinCoeff, hc2, abs_one]
    obtain ⟨hu_b, hxu'_b, hv_b, _⟩ := hFB.hot x hx_cut
    rw [hcnorm, mul_one] at hu_b hxu'_b hv_b
    have hu_real : |S.phiU .frame2 x| ≤ P ^ (-H_req) / P ^ 6 * (1 + x) := by
      rw [phiU_of_nonneg S .frame2 hx0]; exact (Complex.abs_re_le_norm _).trans hu_b
    have hxu'_real : x * |phiU1 S .frame2 x| ≤ P ^ (-H_req) / P ^ 4 * (1 + x) := by
      have h1 : |phiU1 S .frame2 x| ≤ ‖ouRepD D.ha (S.phi .frame2 : H2Space a).1 x‖ :=
        Complex.abs_re_le_norm _
      exact (mul_le_mul_of_nonneg_left h1 hx0).trans hxu'_b
    have hu'_real : |phiU1 S .frame2 x| ≤ P ^ (-H_req) / P ^ 4 * (1 + x) :=
      (le_mul_of_one_le_left (abs_nonneg _) hx1).trans hxu'_real
    have hv_real : |S.phiV .frame2 x| ≤ N_fr * a ^ 9 * (1 + x) := by
      rw [phiV_of_nonneg S .frame2 hx0]; exact (Complex.abs_re_le_norm _).trans hv_b
    have h2_bd : |phiU2 S .frame2 x| ≤ (22 + 12 * N_fr * a ^ 9) * P ^ (-H_req) * (1 + x) ^ 3 := by
      have ht1 : P * (x * |phiU1 S .frame2 x|) ≤ P ^ (-H_req) * (1 + x) ^ 3 := by
        calc P * (x * |phiU1 S .frame2 x|) ≤ P * (P ^ (-H_req) / P ^ 4 * (1 + x)) :=
              mul_le_mul_of_nonneg_left hxu'_real hP0.le
          _ = (P / P ^ 4) * P ^ (-H_req) * (1 + x) ^ 1 := by ring
          _ ≤ 1 * P ^ (-H_req) * (1 + x) ^ 3 :=
              mul_le_mul (mul_le_mul_of_nonneg_right
                ((div_le_one (by positivity)).mpr (le_self_pow₀ hP1 (by norm_num)))
                (Real.rpow_nonneg hP0.le _)) (h1x_le3 1 (by norm_num)) (by positivity) (by positivity)
          _ = P ^ (-H_req) * (1 + x) ^ 3 := by ring
      have ht2 : (|S.eig .frame2| + 1 + 6 * P ^ 2) * |S.phiU .frame2 x| ≤
          10 * P ^ (-H_req) * (1 + x) ^ 3 := by
        have heig_le : |S.eig .frame2| ≤ 3 * P := by
          rw [abs_of_pos (by linarith only [hlam2_lo, ha0])]; linarith only [hlam2_hi, haP]
        have hcoef : |S.eig .frame2| + 1 + 6 * P ^ 2 ≤ 10 * P ^ 2 := by
          have : P ≤ P ^ 2 := le_self_pow₀ hP1 (by norm_num)
          linarith only [heig_le, this, hP1]
        calc (|S.eig .frame2| + 1 + 6 * P ^ 2) * |S.phiU .frame2 x|
            ≤ (10 * P ^ 2) * (P ^ (-H_req) / P ^ 6 * (1 + x)) :=
              mul_le_mul hcoef hu_real (abs_nonneg _) (by positivity)
          _ = 10 * (P ^ 2 / P ^ 6) * P ^ (-H_req) * (1 + x) ^ 1 := by ring
          _ ≤ 10 * 1 * P ^ (-H_req) * (1 + x) ^ 3 :=
              mul_le_mul (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left
                  ((div_le_one (by positivity)).mpr (pow_le_pow_right₀ hP1 (by norm_num))) (by norm_num))
                (Real.rpow_nonneg hP0.le _)) (h1x_le3 1 (by norm_num)) (by positivity) (by positivity)
          _ = 10 * P ^ (-H_req) * (1 + x) ^ 3 := by ring
      have ht3 : (6 * P ^ 2 * (P ^ (-B_hot) * (1 + x))) * |S.phiV .frame2 x| ≤
          6 * N_fr * a ^ 9 * P ^ (-H_req) * (1 + x) ^ 3 := by
        calc (6 * P ^ 2 * (P ^ (-B_hot) * (1 + x))) * |S.phiV .frame2 x|
            ≤ (6 * P ^ 2 * (P ^ (-B_hot) * (1 + x))) * (N_fr * a ^ 9 * (1 + x)) :=
              mul_le_mul_of_nonneg_left hv_real (by positivity)
          _ = 6 * N_fr * a ^ 9 * (P ^ 2 * P ^ (-B_hot)) * (1 + x) ^ 2 := by ring
          _ = 6 * N_fr * a ^ 9 * (P ^ (-8 : ℝ) * P ^ (-H_req)) * (1 + x) ^ 2 := by rw [hB_eq]
          _ ≤ 6 * N_fr * a ^ 9 * (1 * P ^ (-H_req)) * (1 + x) ^ 3 :=
              mul_le_mul (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hP_neg8_1 (Real.rpow_nonneg hP0.le _)) (by positivity))
                (h1x_le3 2 (by norm_num)) (by positivity) (by positivity)
          _ = 6 * N_fr * a ^ 9 * P ^ (-H_req) * (1 + x) ^ 3 := by ring
      have hnn : 0 ≤ P ^ (-H_req) * (1 + x) ^ 3 := by positivity
      linarith only [hphi2_c, ht1, ht2, ht3, hnn]
    have hu_bd' : |S.phiU .frame2 x| ≤ P ^ (-H_req) * (1 + x) ^ 3 :=
      hu_real.trans (mul_le_mul (div_le_self (Real.rpow_nonneg hP0.le _) (one_le_pow₀ hP1))
        (by simpa using h1x_le3 1 (by norm_num)) (by positivity) (Real.rpow_nonneg hP0.le _))
    have hxu'_bd' : x * |phiU1 S .frame2 x| ≤ P ^ (-H_req) * (1 + x) ^ 3 :=
      hxu'_real.trans (mul_le_mul (div_le_self (Real.rpow_nonneg hP0.le _) (one_le_pow₀ hP1))
        (by simpa using h1x_le3 1 (by norm_num)) (by positivity) (Real.rpow_nonneg hP0.le _))
    have hu'_bd' : |phiU1 S .frame2 x| ≤ P ^ (-H_req) * (1 + x) ^ 3 :=
      hu'_real.trans (mul_le_mul (div_le_self (Real.rpow_nonneg hP0.le _) (one_le_pow₀ hP1))
        (by simpa using h1x_le3 1 (by norm_num)) (by positivity) (Real.rpow_nonneg hP0.le _))
    have htot : |S.chiU .frame2 x| + |deriv (S.chiU .frame2) x| + |deriv (deriv (S.chiU .frame2)) x| +
        |dilOp (S.chiU .frame2) x| ≤ (1025 + 12 * N_fr) * a ^ 9 * P ^ (-H_req) * (1 + x) ^ 3 := by
      rw [hc2, abs_one, one_mul] at hchi_c
      have hfa_le : 1000 * P ^ (-(H_req + 6)) * (1 + x) ^ 3 ≤ 1000 * P ^ (-H_req) * (1 + x) ^ 3 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP_neg6_le (by norm_num)) (by positivity)
      have h1_le_a9 : (1 : ℝ) ≤ a ^ 9 := one_le_pow₀ ha1
      have hnn : 0 ≤ P ^ (-H_req) * (1 + x) ^ 3 := by positivity
      have h1025 : (1025 + 12 * N_fr * a ^ 9) * (P ^ (-H_req) * (1 + x) ^ 3) ≤
          (1025 + 12 * N_fr) * a ^ 9 * (P ^ (-H_req) * (1 + x) ^ 3) := by
        refine mul_le_mul_of_nonneg_right ?_ hnn
        nlinarith only [h1_le_a9, hN_fr1]
      linarith only [hchi_c, hu_bd', hu'_bd', hxu'_bd', h2_bd, hfa_le, h1025]
    have hcoeff : (1025 + 12 * N_fr) * a ^ 9 ≤ N.eval a :=
      hN_ge (by positivity) (by dsimp only [C_poly]; linarith only [hN_fr1, hCΛ, hC_fb1, hC_fn1, hC_cc1, sq_nonneg C_cc]) (le_max_left _ _)
    rw [hθ_eq]
    exact htot.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul hcoeff hP_Hreq_le (Real.rpow_nonneg hP0.le _) (N.eval_nonneg ha0.le))
      (by positivity))
  · -- Case 3: `i = .fast`
    have hθ_eq : colScale ν β Np N (S.eig .frame1) (S.pinCoeff .frame1) (S.pinCoeff .frame2) .fast =
        N.eval a * P := rfl
    obtain ⟨hfl_lo, hfl_hi⟩ := hflam β hβ_flam
    have hfl_lo' : cL * P ^ 2 ≤ S.eig .fast := by rw [Φ.isNamed.eig_eq β hβ .fast]; exact hfl_lo
    have hfl_hi' : S.eig .fast ≤ CΛ * P ^ 2 := by rw [Φ.isNamed.eig_eq β hβ .fast]; exact hfl_hi
    have hn1 : ‖(S.phi .fast : H2Space a).1‖ ≤ 1 := (norm_fst_le _).trans S.hnorm_fast.le
    have hn2 : ‖(S.phi .fast : H2Space a).2‖ ≤ 1 := (norm_snd_le _).trans S.hnorm_fast.le
    obtain ⟨hfb_val, _, _, hfb_hot, _, _⟩ :=
      hfb β hβ_fb ν hν1 hν2 D (S.phi .fast) (S.eig .fast) (S.hphi_eig .fast) hfl_lo' hfl_hi'
        hn1 hn2 P _ _ _ _ rfl rfl rfl rfl rfl
    obtain ⟨_, _, _, _, hcf_bd, _⟩ :=
      hfn β hβ_fn ν hν1 hν2 D (S.phi .fast) (S.eig .fast) (S.hphi_eig .fast) hfl_lo' hfl_hi'
        hn1 hn2 P _ _ rfl rfl rfl
    have hcf_abs : |S.pinCoeff .fast| ≤ C_fn := by
      rw [← norm_pinX_eq_abs_pinCoeff]; exact hcf_bd
    have huu'_b : |S.phiU .fast x| + |phiU1 S .fast x| ≤ P ^ (-H_req) * (1 + x) := by
      have h1 := hfb_hot x hx_cut
      rw [phiU_of_nonneg S .fast hx0]
      exact (add_le_add (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _)).trans h1
    have hv_b : |S.phiV .fast x| ≤ C_fb * P * (1 + x) := by
      have h1 := hfb_val x hx0
      rw [phiV_of_nonneg S .fast hx0]
      exact (Complex.abs_re_le_norm _).trans (by linarith only [h1, norm_nonneg (ouRep D.ha (S.phi .fast : H2Space a).1 x)])
    have hu_b : |S.phiU .fast x| ≤ P ^ (-H_req) * (1 + x) := by linarith only [huu'_b, abs_nonneg (phiU1 S .fast x)]
    have hu'_b : |phiU1 S .fast x| ≤ P ^ (-H_req) * (1 + x) := by linarith only [huu'_b, abs_nonneg (S.phiU .fast x)]
    have hxu'_b : x * |phiU1 S .fast x| ≤ P ^ (-H_req) * (1 + x) ^ 2 := by
      calc x * |phiU1 S .fast x| ≤ (1 + x) * (P ^ (-H_req) * (1 + x)) :=
            mul_le_mul (by linarith only) hu'_b (abs_nonneg _) (by positivity)
        _ = P ^ (-H_req) * (1 + x) ^ 2 := by ring
    have hP2_Hreq : P ^ 2 * P ^ (-H_req) ≤ P * P ^ (-(C.H0 + C.H + 12)) := by
      have h1 : P * P ^ (-H_req) ≤ P ^ (-(C.H0 + C.H + 12)) := by
        have := hP_neg8_le 1 (by norm_num); rwa [Real.rpow_one] at this
      calc P ^ 2 * P ^ (-H_req) = P * (P * P ^ (-H_req)) := by ring
        _ ≤ P * P ^ (-(C.H0 + C.H + 12)) := mul_le_mul_of_nonneg_left h1 hP0.le
    have hP1_Hreq : P * P ^ (-H_req) ≤ P * P ^ (-(C.H0 + C.H + 12)) :=
      mul_le_mul_of_nonneg_left hP_Hreq_le hP0.le
    have h2_bd : |phiU2 S .fast x| ≤ (2 * (CΛ + 8) + 12 * C_fb) * P * P ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3 := by
      have ht1 : P * (x * |phiU1 S .fast x|) ≤ P * P ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3 := by
        calc P * (x * |phiU1 S .fast x|) ≤ P * (P ^ (-H_req) * (1 + x) ^ 2) :=
              mul_le_mul_of_nonneg_left hxu'_b hP0.le
          _ = (P * P ^ (-H_req)) * (1 + x) ^ 2 := by ring
          _ ≤ (P * P ^ (-(C.H0 + C.H + 12))) * (1 + x) ^ 3 :=
              mul_le_mul hP1_Hreq (h1x_le3 2 (by norm_num)) (by positivity) (by positivity)
      have ht2 : (|S.eig .fast| + 1 + 6 * P ^ 2) * |S.phiU .fast x| ≤
          (CΛ + 7) * P * P ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3 := by
        have hcoef : |S.eig .fast| + 1 + 6 * P ^ 2 ≤ (CΛ + 7) * P ^ 2 := by
          rw [abs_of_pos (lt_of_lt_of_le (by positivity) hfl_lo')]
          have : (1 : ℝ) ≤ P ^ 2 := one_le_pow₀ hP1
          linarith only [hfl_hi', this]
        calc (|S.eig .fast| + 1 + 6 * P ^ 2) * |S.phiU .fast x|
            ≤ ((CΛ + 7) * P ^ 2) * (P ^ (-H_req) * (1 + x)) :=
              mul_le_mul hcoef hu_b (abs_nonneg _) (by positivity)
          _ = (CΛ + 7) * (P ^ 2 * P ^ (-H_req)) * (1 + x) ^ 1 := by ring
          _ ≤ (CΛ + 7) * (P * P ^ (-(C.H0 + C.H + 12))) * (1 + x) ^ 3 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hP2_Hreq (by positivity))
                (h1x_le3 1 (by norm_num)) (by positivity) (by positivity)
          _ = (CΛ + 7) * P * P ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3 := by ring
      have ht3 : (6 * P ^ 2 * (P ^ (-B_hot) * (1 + x))) * |S.phiV .fast x| ≤
          6 * C_fb * P * P ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3 := by
        calc (6 * P ^ 2 * (P ^ (-B_hot) * (1 + x))) * |S.phiV .fast x|
            ≤ (6 * P ^ 2 * (P ^ (-B_hot) * (1 + x))) * (C_fb * P * (1 + x)) :=
              mul_le_mul_of_nonneg_left hv_b (by positivity)
          _ = 6 * C_fb * (P ^ 2 * P ^ (-B_hot)) * P * (1 + x) ^ 2 := by ring
          _ = 6 * C_fb * (P ^ (-8 : ℝ) * (P * P ^ (-H_req))) * (1 + x) ^ 2 := by
              rw [hB_eq]; ring
          _ ≤ 6 * C_fb * (1 * (P * P ^ (-(C.H0 + C.H + 12)))) * (1 + x) ^ 3 :=
              mul_le_mul (mul_le_mul_of_nonneg_left
                (mul_le_mul hP_neg8_1 hP1_Hreq (by positivity) zero_le_one) (by positivity))
                (h1x_le3 2 (by norm_num)) (by positivity) (by positivity)
          _ = 6 * C_fb * P * P ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3 := by ring
      linarith only [hphi2_c, ht1, ht2, ht3]
    have hP0_le : P ^ (-H_req) ≤ P * P ^ (-(C.H0 + C.H + 12)) :=
      hP_Hreq_le.trans (le_mul_of_one_le_left (Real.rpow_nonneg hP0.le _) hP1)
    have htot : |S.chiU .fast x| + |deriv (S.chiU .fast) x| + |deriv (deriv (S.chiU .fast)) x| +
        |dilOp (S.chiU .fast) x| ≤
        (2 * (CΛ + 8) + 12 * C_fb + 1000 * C_fn + 3) * P * P ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3 := by
      have h0 : |S.phiU .fast x| ≤ P * P ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3 :=
        hu_b.trans (mul_le_mul hP0_le (by simpa using h1x_le3 1 (by norm_num)) (by positivity) (by positivity))
      have h1 : |phiU1 S .fast x| ≤ P * P ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3 :=
        hu'_b.trans (mul_le_mul hP0_le (by simpa using h1x_le3 1 (by norm_num)) (by positivity) (by positivity))
      have h2 : x * |phiU1 S .fast x| ≤ P * P ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3 :=
        hxu'_b.trans (mul_le_mul hP0_le (h1x_le3 2 (by norm_num)) (by positivity) (by positivity))
      have hfa_le : |S.pinCoeff .fast| * (1000 * P ^ (-(H_req + 6)) * (1 + x) ^ 3) ≤
          1000 * C_fn * P * P ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3 := by
        calc |S.pinCoeff .fast| * (1000 * P ^ (-(H_req + 6)) * (1 + x) ^ 3)
            ≤ C_fn * (1000 * (P * P ^ (-(C.H0 + C.H + 12))) * (1 + x) ^ 3) :=
              mul_le_mul hcf_abs (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hP_neg6_le.trans hP0_le) (by norm_num)) (by positivity))
                (by positivity) (by positivity)
          _ = 1000 * C_fn * P * P ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3 := by ring
      linarith only [hchi_c, h0, h1, h2, h2_bd, hfa_le]
    have hcoeff : 2 * (CΛ + 8) + 12 * C_fb + 1000 * C_fn + 3 ≤ N.eval a := by
      have := hN_ge (c := 2 * (CΛ + 8) + 12 * C_fb + 1000 * C_fn + 3) (k := 0) (by positivity)
        (by dsimp only [C_poly]; linarith only [hN_fr1, hCΛ, hC_fb1, hC_fn1, hC_cc1, sq_nonneg C_cc]) (Nat.zero_le _)
      simpa using this
    rw [hθ_eq]
    exact htot.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff hP0.le) (Real.rpow_nonneg hP0.le _))
      (by positivity))
  · -- Case 4: `i = .amp`
    have hθ_eq : colScale ν β Np N (S.eig .frame1) (S.pinCoeff .frame1) (S.pinCoeff .frame2) .amp =
        N.eval a / P := rfl
    have hS0 : ouRep D.ha (S.phi .amp : H2Space a).1 0 = 1 :=
      Complex.ext S.hnorm_amp (S.hphi_real .amp 0 le_rfl).1
    have hCB := (hcc_all D (S.eig .amp) (S.phi .amp) (S.hphi_eig .amp)
      (Or.inr ⟨Φ.isNamed.eig_eq β hβ .amp, hS0⟩) _ rfl).2.2.2
    let T : ℝ := C_cc * a ^ n_cc
    have hT1 : 1 ≤ T := hCB.hT
    have hT0 : 0 < T := by linarith only [hT1]
    have hcamp : |S.pinCoeff .amp| ≤ T / P := by
      rw [← norm_pinX_eq_abs_pinCoeff]; exact hCB.hc
    have hlamA : |S.eig .amp| ≤ T / P := hCB.lamb
    obtain ⟨hu_b, hu'_b⟩ := hCB.hotu x hx_cut
    have hv_b : |S.phiV .amp x| ≤ T * (1 + x) := by
      have h1 := (hCB.val x hx0).2
      rw [phiV_of_nonneg S .amp hx0]
      exact (Complex.abs_re_le_norm _).trans (h1.trans (mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow_of_exponent_le h1x1 (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)) hT0.le))
    have hu_real : |S.phiU .amp x| ≤ T * P ^ (-(H_req + 2)) * (1 + x) := by
      rw [phiU_of_nonneg S .amp hx0]
      exact (Complex.abs_re_le_norm _).trans (hu_b.trans (mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow_of_exponent_le h1x1 (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
        (by positivity)))
    have hu'_real : |phiU1 S .amp x| ≤ T * P ^ (-(H_req + 2)) :=
      (Complex.abs_re_le_norm _).trans hu'_b
    have hP_m1_Hreq : P ^ (-H_req) ≤ P⁻¹ * P ^ (-(C.H0 + C.H + 12)) := by
      have h1 : P * P ^ (-H_req) ≤ P ^ (-(C.H0 + C.H + 12)) := by
        have := hP_neg8_le 1 (by norm_num); rwa [Real.rpow_one] at this
      calc P ^ (-H_req) = P⁻¹ * (P * P ^ (-H_req)) := by field_simp [hP0.ne']
        _ ≤ P⁻¹ * P ^ (-(C.H0 + C.H + 12)) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hP0.le)
    have hP_m2_eq : P ^ (-(H_req + 2)) = P ^ (-2 : ℝ) * P ^ (-H_req) := by
      rw [← Real.rpow_add hP0]; congr 1; ring
    have hP2_m2 : P ^ 2 * P ^ (-(H_req + 2)) = P ^ (-H_req) := by
      rw [← Real.rpow_natCast P 2, ← Real.rpow_add hP0]; congr 1; push_cast; ring
    have h2_bd : |phiU2 S .amp x| ≤ (2 * T ^ 2 + 28 * T) / P * P ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3 := by
      have ht1 : P * (x * |phiU1 S .amp x|) ≤ T / P * P ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3 := by
        have hP_le : P * P ^ (-(H_req + 2)) ≤ P ^ (-H_req) := by
          rw [← hP2_m2]
          exact mul_le_mul_of_nonneg_right (le_self_pow₀ hP1 (by norm_num)) (Real.rpow_nonneg hP0.le _)
        calc P * (x * |phiU1 S .amp x|) ≤ P * ((1 + x) * (T * P ^ (-(H_req + 2)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul (by linarith only) hu'_real (abs_nonneg _) (by positivity)) hP0.le
          _ = T * (P * P ^ (-(H_req + 2))) * (1 + x) ^ 1 := by ring
          _ ≤ T * (P⁻¹ * P ^ (-(C.H0 + C.H + 12))) * (1 + x) ^ 3 :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hP_le.trans hP_m1_Hreq) hT0.le)
                (h1x_le3 1 (by norm_num)) (by positivity) (by positivity)
          _ = T / P * P ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3 := by rw [div_eq_mul_inv]; ring
      have ht2 : (|S.eig .amp| + 1 + 6 * P ^ 2) * |S.phiU .amp x| ≤
          (T ^ 2 + 7 * T) / P * P ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3 := by
        have hcoef : |S.eig .amp| + 1 + 6 * P ^ 2 ≤ (T + 7) * P ^ 2 := by
          have h1 : T / P ≤ T * P ^ 2 := by
            have hA : T / P ≤ T := div_le_self hT0.le hP1
            exact hA.trans (le_mul_of_one_le_right hT0.le (one_le_pow₀ hP1))
          have h2 : (1 : ℝ) ≤ P ^ 2 := one_le_pow₀ hP1
          linarith only [hlamA, h1, h2]
        calc (|S.eig .amp| + 1 + 6 * P ^ 2) * |S.phiU .amp x|
            ≤ ((T + 7) * P ^ 2) * (T * P ^ (-(H_req + 2)) * (1 + x)) :=
              mul_le_mul hcoef hu_real (abs_nonneg _) (by positivity)
          _ = (T ^ 2 + 7 * T) * (P ^ 2 * P ^ (-(H_req + 2))) * (1 + x) ^ 1 := by ring
          _ = (T ^ 2 + 7 * T) * P ^ (-H_req) * (1 + x) ^ 1 := by rw [hP2_m2]
          _ ≤ (T ^ 2 + 7 * T) * (P⁻¹ * P ^ (-(C.H0 + C.H + 12))) * (1 + x) ^ 3 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hP_m1_Hreq (by positivity))
                (h1x_le3 1 (by norm_num)) (by positivity) (by positivity)
          _ = (T ^ 2 + 7 * T) / P * P ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3 := by rw [div_eq_mul_inv]; ring
      have ht3 : (6 * P ^ 2 * (P ^ (-B_hot) * (1 + x))) * |S.phiV .amp x| ≤
          6 * T / P * P ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3 := by
        calc (6 * P ^ 2 * (P ^ (-B_hot) * (1 + x))) * |S.phiV .amp x|
            ≤ (6 * P ^ 2 * (P ^ (-B_hot) * (1 + x))) * (T * (1 + x)) :=
              mul_le_mul_of_nonneg_left hv_b (by positivity)
          _ = 6 * T * (P ^ (-8 : ℝ) * P ^ (-H_req)) * (1 + x) ^ 2 := by rw [← hB_eq]; ring
          _ ≤ 6 * T * (1 * (P⁻¹ * P ^ (-(C.H0 + C.H + 12)))) * (1 + x) ^ 3 :=
              mul_le_mul (mul_le_mul_of_nonneg_left
                (mul_le_mul hP_neg8_1 hP_m1_Hreq (Real.rpow_nonneg hP0.le _) zero_le_one) (by positivity))
                (h1x_le3 2 (by norm_num)) (by positivity) (by positivity)
          _ = 6 * T / P * P ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3 := by rw [div_eq_mul_inv]; ring
      have hsum : T / P * P ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3 +
          (T ^ 2 + 7 * T) / P * P ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3 +
          6 * T / P * P ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3 =
          (T ^ 2 + 14 * T) / P * P ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3 := by ring
      have h2sum : 2 * ((T ^ 2 + 14 * T) / P * P ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3) =
          (2 * T ^ 2 + 28 * T) / P * P ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3 := by ring
      linarith only [hphi2_c, ht1, ht2, ht3, hsum, h2sum]
    have hP_m2_le : P ^ (-(H_req + 2)) ≤ P⁻¹ * P ^ (-(C.H0 + C.H + 12)) :=
      (Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only)).trans hP_m1_Hreq
    have htot : |S.chiU .amp x| + |deriv (S.chiU .amp) x| + |deriv (deriv (S.chiU .amp)) x| +
        |dilOp (S.chiU .amp) x| ≤
        (2 * T ^ 2 + 1031 * T) / P * P ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3 := by
      have h0 : |S.phiU .amp x| ≤ T / P * P ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3 := by
        calc |S.phiU .amp x| ≤ T * P ^ (-(H_req + 2)) * (1 + x) ^ 1 := by simpa using hu_real
          _ ≤ T * (P⁻¹ * P ^ (-(C.H0 + C.H + 12))) * (1 + x) ^ 3 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hP_m2_le hT0.le) (h1x_le3 1 (by norm_num)) (by positivity) (by positivity)
          _ = T / P * P ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3 := by rw [div_eq_mul_inv]; ring
      have h1 : |phiU1 S .amp x| ≤ T / P * P ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3 := by
        calc |phiU1 S .amp x| ≤ T * P ^ (-(H_req + 2)) * 1 := by simpa using hu'_real
          _ ≤ T * (P⁻¹ * P ^ (-(C.H0 + C.H + 12))) * (1 + x) ^ 3 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hP_m2_le hT0.le)
                (one_le_pow₀ h1x1) zero_le_one (by positivity)
          _ = T / P * P ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3 := by rw [div_eq_mul_inv]; ring
      have h2 : x * |phiU1 S .amp x| ≤ T / P * P ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3 := by
        calc x * |phiU1 S .amp x| ≤ (1 + x) * (T * P ^ (-(H_req + 2))) :=
              mul_le_mul (by linarith only) hu'_real (abs_nonneg _) (by positivity)
          _ = T * P ^ (-(H_req + 2)) * (1 + x) ^ 1 := by ring
          _ ≤ T * (P⁻¹ * P ^ (-(C.H0 + C.H + 12))) * (1 + x) ^ 3 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hP_m2_le hT0.le) (h1x_le3 1 (by norm_num)) (by positivity) (by positivity)
          _ = T / P * P ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3 := by rw [div_eq_mul_inv]; ring
      have hfa_le : |S.pinCoeff .amp| * (1000 * P ^ (-(H_req + 6)) * (1 + x) ^ 3) ≤
          1000 * T / P * P ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3 := by
        calc |S.pinCoeff .amp| * (1000 * P ^ (-(H_req + 6)) * (1 + x) ^ 3)
            ≤ (T / P) * (1000 * P ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3) :=
              mul_le_mul hcamp (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hP_neg6_le.trans hP_Hreq_le) (by norm_num)) (by positivity))
                (by positivity) (by positivity)
          _ = 1000 * T / P * P ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3 := by ring
      have hsum : T / P * P ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3 +
          T / P * P ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3 +
          (2 * T ^ 2 + 28 * T) / P * P ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3 +
          T / P * P ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3 +
          1000 * T / P * P ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3 =
          (2 * T ^ 2 + 1031 * T) / P * P ^ (-(C.H0 + C.H + 12)) * (1 + x) ^ 3 := by ring
      linarith only [hchi_c, h0, h1, h2, h2_bd, hfa_le, hsum]
    have hcoeff : 2 * T ^ 2 + 1031 * T ≤ N.eval a := by
      have hT_le : T ≤ T ^ 2 := by nlinarith only [hT1]
      have h1 : 2 * T ^ 2 + 1031 * T ≤ 1033 * C_cc ^ 2 * a ^ (2 * n_cc) := by
        have hT2 : T ^ 2 = C_cc ^ 2 * a ^ (2 * n_cc) := by
          dsimp only [T]; rw [mul_pow, ← pow_mul, mul_comm n_cc 2]
        nlinarith only [hT_le, hT2]
      refine h1.trans (hN_ge (by positivity) ?_ (le_max_right _ _))
      dsimp only [C_poly]; linarith only [hN_fr1, hCΛ, hC_fb1, hC_fn1, hC_cc1, sq_nonneg C_cc]
    rw [hθ_eq]
    exact htot.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcoeff hP0.le) (Real.rpow_nonneg hP0.le _))
      (by positivity))

end ThermoBlowup.Dyn.Final.S
