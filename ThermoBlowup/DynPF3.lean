/-
# Round 11 Track E0 — Part (b1): `ProfileHypH1_H9`, `CutsData`, and `IsPhysCutoff`

This file discharges Part (b1) of Track E0 (`TRACK_E0_profile_family.md`):

1. **Admissible `CutsData` & `IsPhysCutoff` construction**:
   - `mkCutsData`: constructs an admissible `CutsData` satisfying every inequality `(K1)–(K4)`
     for arbitrary parameters `H ≥ 6`, `Jsp ≥ 4`, `H0 ≥ 8`, `Kf > 0`, `Kc > 0`, `R > 0`,
     `0 < Kminus ≤ Kplus`.
   - `canonCutsData : CutsData`: concrete default admissible `CutsData`.
   - `exists_cutsData_and_physCutoff`: pairs `canonCutsData` with `physCutoff canonCutsData.R`
     and `isPhysCutoff_physCutoff`.

2. **Individual profile hypothesis theorems `(H1)`–`(H9)`** for the canonical constructed profile
   family `(canonK, canonK')` at `a = refA ν β`, `P = refP ν β = Pstar a`, `μ = refMu ν β`,
   uniformly in `ν ∈ [1/2, 1]` and for ANY `C : CutsData`:
   - `canon_profile_H1`, `canon_profile_H2`, `canon_profile_H3`, `canon_profile_H4`,
     `canon_profile_H5`, `canon_profile_H6`, `canon_profile_H7`, `canon_profile_H8`,
     `canon_profile_H9`.

3. **Combined `ProfileHypH1_H9` theorem**:
   - `canon_profileHypH1_H9`: for every `C : CutsData`, produces ONE `PosPoly` `Np` and fixed
     positive constants `(ch, Cf, cf, ηh) = (1/800, 40000, 1/100, 21)` such that
     `ProfileHypH1_H9 ν β C Np ch Cf cf ηh` holds for all `β ≥ βstar` and all `ν ∈ [1/2, 1]`.
   - `canonPF'_profileHypH1_H9`: specialization aligned with `canonBetaMin ν` for
     `canonPF' hL1 hL2 hwPin`.
-/
import ThermoBlowup.DynPF1
import ThermoBlowup.ProfileHyp
import ThermoBlowup.RelFinal
import ThermoBlowup.ProfileH6
import ThermoBlowup.ProfileH8
import ThermoBlowup.FuelValueDeriv
import ThermoBlowup.H8Dot
import ThermoBlowup.FuelDotX
import ThermoBlowup.FaDot
import ThermoBlowup.F0Family
import ThermoBlowup.SdotFamily
import ThermoBlowup.FaFamily
import ThermoBlowup.DFaFamily
import ThermoBlowup.CoreFamily
import ThermoBlowup.ColdFav
import ThermoBlowup.RedFamily
import ThermoBlowup.ExtExplicit
import ThermoBlowup.ZoneC1

open Real Set Filter Topology MeasureTheory
open scoped BigOperators

namespace ThermoBlowup.Dyn.PF

/-! ### Section 1: Explicit Admissible `CutsData` and `IsPhysCutoff` -/

section CutsConstruction

/-- Parameterized constructor for an admissible `CutsData` satisfying all inequalities `(K1)–(K4)`
of `DynStmt1.CutsData`. -/
noncomputable def mkCutsData
    (H Jsp H0 Kf Kc R Kminus Kplus : ℝ)
    (hH : 6 ≤ H) (hJsp : 4 ≤ Jsp) (hH0 : 8 ≤ H0)
    (hKf : 0 < Kf) (hKc : 0 < Kc) (hR : 0 < R)
    (hKminus : 0 < Kminus) (hKmp : Kminus ≤ Kplus) : CutsData where
  H := H
  Jsp := Jsp
  H0 := H0
  Xc := max 10 (2 * H0 + 2 * H + 14)
  Jf := H
  Kf := Kf
  kL := 2 * Kf + 3
  kR := 2 * Kf + 4
  K0 := 2 * Kf + 3
  K1 := 2 * Kf + 4
  Kh := 2 * Kf + 3
  Kg := 2 * Kf + 4
  Kc := Kc
  Kin := max (2 * Kf + 5) (20 * (H + 1) + 6)
  M := max (max (2 * Kf + 5) (20 * (H + 1) + 6) + 3) (Kc + 3)
  Kout := 8 * (max (2 * Kf + 5) (20 * (H + 1) + 6) + |innerC0| + 1)
  K := max (8 * (max (2 * Kf + 5) (20 * (H + 1) + 6) + |innerC0| + 1) + 2)
    (max (4 * (max (max (2 * Kf + 5) (20 * (H + 1) + 6) + 3) (Kc + 3) + 1) + 3 * |innerC0| + 1)
      (8 * Kf + 8))
  R := R
  Kminus := Kminus
  Kplus := Kplus
  hH := hH
  hJsp := hJsp
  hH0 := hH0
  hXc_pos := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  hXc_sq := by
    have h1 : (10 : ℝ) ≤ max 10 (2 * H0 + 2 * H + 14) := le_max_left _ _
    have h2 : 2 * H0 + 2 * H + 14 ≤ max 10 (2 * H0 + 2 * H + 14) := le_max_right _ _
    nlinarith only [h1, h2, hH, hH0]
  hJf := le_rfl
  hKf := hKf
  hkL := by linarith only [hKf]
  hkLR := by linarith only [hKf]
  hK0 := by linarith only [hKf]
  hK01 := by linarith only [hKf]
  hKh := by linarith only [hKf]
  hKhg := by linarith only [hKf]
  hKc := hKc
  hKin_gt_K1 := lt_of_lt_of_le (by linarith only [hKf]) (le_max_left _ _)
  hKin_gt_Kg := lt_of_lt_of_le (by linarith only [hKf]) (le_max_left _ _)
  hKin_gt_kR := lt_of_lt_of_le (by linarith only [hKf]) (le_max_left _ _)
  hKin_gt_prof := le_max_right _ _
  hM_pos := lt_of_lt_of_le (by linarith only [hKc]) (le_max_right _ _)
  hM_gt_Kin := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  hM_gt_Kc := lt_of_lt_of_le (by linarith only [hKc]) (le_max_right _ _)
  hKout_eq := rfl
  hK_ge_out := le_max_left _ _
  hK_ge_M := le_trans (le_max_left _ _) (le_max_right _ _)
  hK_ge_Kf := le_trans (le_max_right _ _) (le_max_right _ _)
  hR_pos := hR
  hKminus_pos := hKminus
  hKmp := hKmp

/-- Default concrete admissible `CutsData` instance. -/
noncomputable def canonCutsData : CutsData :=
  mkCutsData 6 4 8 1 1 1 1 2 (by norm_num) (by norm_num) (by norm_num)
    one_pos one_pos one_pos one_pos (by norm_num)

/-- Existence of an admissible `CutsData` together with a matching physical cutoff `χ`. -/
theorem exists_cutsData_and_physCutoff :
    ∃ (C : CutsData) (χ : ℝ → ℝ), IsPhysCutoff C.R χ :=
  ⟨canonCutsData, physCutoff canonCutsData.R, isPhysCutoff_physCutoff canonCutsData.hR_pos⟩

/-- Every admissible `CutsData` satisfies `1000 ≤ C.K`. -/
lemma cutsData_K_ge_thousand (C : CutsData) : 1000 ≤ C.K := by
  have h1 := C.hH
  have h2 := C.hKin_gt_prof
  have h3 := C.hKout_eq
  have h4 := C.hK_ge_out
  have h5 : 0 ≤ |innerC0| := abs_nonneg _
  linarith only [h1, h2, h3, h4, h5]

end CutsConstruction

/-! ### Section 2: Lipschitz Lemmas & `Ps ↔ refP` Scale Bridge -/

section ScaleBridge

/-- `innerTheta` is 1-Lipschitz on `ℝ`. -/
lemma innerTheta_lip (x y : ℝ) : |innerTheta x - innerTheta y| ≤ |x - y| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ)
    (f := innerTheta) (f' := fun t => -thw t) (C := 1)
    (fun t _ => (hasDerivAt_innerTheta' t).hasDerivWithinAt)
    (fun t _ => by
      rw [Real.norm_eq_abs, abs_neg, abs_of_pos (thw_pos t)]
      exact thw_le_one t)
    convex_univ (mem_univ y) (mem_univ x)
  simpa [Real.norm_eq_abs, one_mul] using h

/-- `innerQ η = exp (-innerTheta η) / 2` is 1-Lipschitz on `ℝ`. -/
lemma innerQ_lip (x y : ℝ) : |innerQ x - innerQ y| ≤ |x - y| := by
  have hd : ∀ t : ℝ, HasDerivAt innerQ (thw t * exp (-innerTheta t) / 2) t := fun t => by
    have h1 : HasDerivAt (fun s => -innerTheta s) (thw t) t := by
      have := (hasDerivAt_innerTheta' t).fun_neg
      simpa using this
    have h2 : HasDerivAt (fun s => exp (-innerTheta s)) (exp (-innerTheta t) * thw t) t :=
      h1.exp
    have h3 : HasDerivAt innerQ (exp (-innerTheta t) * thw t / 2) t := by
      unfold innerQ; exact h2.div_const 2
    convert h3 using 1; ring
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ)
    (f := innerQ) (f' := fun t => thw t * exp (-innerTheta t) / 2) (C := 1)
    (fun t _ => (hd t).hasDerivWithinAt)
    (fun t _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity [thw_pos t])]
      have h1 : thw t ≤ 1 := thw_le_one t
      have h2 : exp (-innerTheta t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [innerTheta_pos t])
      have h3 : thw t * exp (-innerTheta t) ≤ 1 :=
        (mul_le_mul h1 h2 (exp_pos _).le zero_le_one).trans (by norm_num)
      linarith only [h3])
    convex_univ (mem_univ y) (mem_univ x)
  simpa [Real.norm_eq_abs, one_mul] using h

/-- `thw = -deriv innerTheta` is 1-Lipschitz on `ℝ`. -/
lemma thw_lip (x y : ℝ) : |thw x - thw y| ≤ |x - y| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ)
    (f := thw) (f' := fun t => -th2 t) (C := 1)
    (fun t _ => (hasDerivAt_thw t).hasDerivWithinAt)
    (fun t _ => by
      rw [Real.norm_eq_abs, abs_neg, abs_of_pos (th2_pos t)]
      exact (th2_le_thw t).trans (thw_le_one t))
    convex_univ (mem_univ y) (mem_univ x)
  simpa [Real.norm_eq_abs, one_mul] using h

/-- Exact identification `deriv innerTheta η = -thw η`. -/
lemma deriv_innerTheta_eq_neg_thw (η : ℝ) : deriv innerTheta η = -thw η :=
  (hasDerivAt_innerTheta' η).deriv

/-- `|innerC0| ≤ 2`. -/
lemma abs_innerC0_le_two : |innerC0| ≤ 2 := by
  have h := innerC0_bounds
  rw [abs_le]; constructor <;> linarith only [h.1, h.2]

/-- Uniform scale bridge between `Ps = asmP ... ξm` and `P = refP ν β = Pstar (refA ν β)`,
valid for all `β ≥ β₀` and all `ν ∈ [1/2, 1]` simultaneously for any cut `Kc ≥ 10`. -/
lemma canon_scale_bridge {Kc : ℝ} (hKc : 10 ≤ Kc) :
    ∃ β₀ : ℝ, 2 ≤ β₀ ∧ ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      let y := mZero canonK canonK' β ν
      let a := refA ν β
      let P := refP ν β
      y ∈ (matchData canonK canonK' β ν).box ∧
      (matchData canonK canonK' β ν).Gt y = 0 ∧
      AsmFacts canonK canonK' β ν y ∧
      ∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW canonK canonK' β ν y ξ ≤ asmW canonK canonK' β ν y ξm) ∧
        let Ps := asmP canonK canonK' β ν y ξm
        0 < Ps ∧ P / 2 ≤ Ps ∧ Ps ≤ 2 * P ∧
        |Ps / P - 1| ≤ 2 * 10 ^ 30 * a ^ 3 / P ∧
        |Ps / P - 1| ≤ 1 / (8 * Kc) ∧
        50000 ≤ a ∧ 10 ^ 8 ≤ P ∧ 1000 ≤ Ps ∧
        Real.log β ≤ a ∧ a ≤ 3 * Real.log P ∧ Real.log P ≤ a + 2 ∧
        Real.log Ps ≤ Real.log P + 1 ∧ Real.log P ≤ Real.log Ps + 1 ∧
        (∀ x ≥ 0, |etaCoord P x| ≤ Kc * Real.log P →
          |etaCoord Ps x - etaCoord P x| ≤ 6 * 10 ^ 30 * a ^ 3 * (1 + |etaCoord P x|) / P ∧
          |etaCoord Ps x - etaCoord P x| ≤ 1 ∧
          |etaCoord Ps x| ≤ (Kc + 1) * Real.log Ps) ∧
        cutPoint (-Kc) P ≤ cutPoint (-(Kc - 1)) Ps ∧
        cutPoint (-(Kc + 1)) Ps ≤ cutPoint (-Kc) P ∧
        cutPoint (-Kc) P ≤ 1 ∧
        (1000 ≤ Kc → cutPoint (-Kc) P ≤ aEll β y) := by
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨βS, hS⟩ := asm_scale canonColdFamily
  obtain ⟨βH, hH⟩ := profile_H1_scales canonColdFamily
  obtain ⟨A₁, hA₁⟩ := eventually_pow_le_exp_half 4 (c := 10 ^ 33 * (Kc + 2)) (by positivity)
  set A_min : ℝ := max (max A₁ (10 * Kc + 100)) 50000
  set β₀ : ℝ := max (max (max βZ βS) βH) (max (Real.exp A_min) 2)
  refine ⟨β₀, le_trans (le_max_right _ _) (le_max_right _ _), fun β hβ ν hν => ?_⟩
  have hβZ : βZ ≤ β := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hβ
  have hβS : βS ≤ β := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hβ
  have hβH : βH ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hβe : Real.exp A_min ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
  obtain ⟨hy, hy0⟩ := hZ β hβZ ν hν
  obtain ⟨F, ξm, hξm, hmax, hPs0, hPrat⟩ := hS β hβS ν hν _ hy hy0
  obtain ⟨ξ₁, hξ₁, hmax₁, hP_lo, hP_hi, _, _, _, _, _, hPs1000, _, _⟩ := hH β hβH ν hν _ hy hy0
  have hPeq := asmP_congr hξm hξ₁ hmax hmax₁
  rw [← hPeq] at hP_lo hP_hi hPs1000
  set y := mZero canonK canonK' β ν
  set a := refA ν β
  set P := refP ν β
  set Ps := asmP canonK canonK' β ν y ξm
  have ha50 : 50000 ≤ a := F.ha
  have ha1 : 1 ≤ a := by linarith only [ha50]
  have hP8 : 10 ^ 8 ≤ P := F.hPb
  have hP0 : 0 < P := by linarith only [hP8]
  have hlogβ : 10 ^ 6 ≤ Real.log β := F.hlog
  have hlogβ_le_a : Real.log β ≤ a := by
    have h1 : -(Real.log (Real.log β) + 7) ≤ a - 2 * Real.log β := (abs_le.mp F.haβ).1
    have h2 : Real.log (Real.log β) ≤ Real.log β / 2 := by
      have hsub := Real.log_le_sub_one_of_pos (by linarith only [hlogβ] : (0 : ℝ) < Real.log β / 2)
      rw [Real.log_div (by linarith only [hlogβ]) (by norm_num)] at hsub
      have hlog2 := Real.log_two_lt_d9
      linarith only [hsub, hlog2]
    linarith only [h1, h2, hlogβ]
  have ha_ge_Amin : A_min ≤ a := by
    have h1 : A_min ≤ Real.log β :=
      (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) hβe)).mpr hβe
    exact h1.trans hlogβ_le_a
  have ha_ge_A1 : A₁ ≤ a := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ha_ge_Amin
  have ha_ge_Kc : 10 * Kc + 100 ≤ a := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ha_ge_Amin
  -- Bound `|Ps / P - 1| ≤ 2 * 10^30 * a^3 / P`
  have hP_le_2aβ : P ≤ 2 * a * β := by
    have h1 : P - β * a ≤ 4 * β := (abs_le.mp F.hPβ).2
    nlinarith only [h1, ha50, F.hβ]
  have hPs_err : |Ps / P - 1| ≤ 2 * 10 ^ 30 * a ^ 3 / P := by
    have h1 : asmEps canonK canonK' β ν ≤ 2 * (6 * Real.log β) ^ 2 / β := F.hεβ
    have h2 : 2 * (6 * Real.log β) ^ 2 / β ≤ 72 * a ^ 2 / β := by
      rw [div_le_div_iff_of_pos_right F.hβ]
      have hsq : (Real.log β) ^ 2 ≤ a ^ 2 := by nlinarith only [hlogβ, hlogβ_le_a]
      nlinarith only [hsq]
    have h3 : 72 * a ^ 2 / β ≤ 144 * a ^ 3 / P := by
      rw [div_le_div_iff₀ F.hβ hP0]
      nlinarith only [hP_le_2aβ, ha50]
    have h4 : 10 ^ 28 * asmEps canonK canonK' β ν ≤ 2 * 10 ^ 30 * a ^ 3 / P := by
      have hm : asmEps canonK canonK' β ν ≤ 144 * a ^ 3 / P := h1.trans (h2.trans h3)
      have := mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 10 ^ 28)
      have hr : (10 ^ 28 : ℝ) * (144 * a ^ 3 / P) ≤ 2 * 10 ^ 30 * a ^ 3 / P := by
        rw [mul_div_assoc', div_le_div_iff_of_pos_right hP0]
        have ha3 : 0 ≤ a ^ 3 := by positivity
        nlinarith only [ha3]
      exact this.trans hr
    exact hPrat.trans h4
  have hexp_le_P : Real.exp (a / 2) ≤ P := by
    have h1 : Real.sqrt a * Real.exp (a / 2) ≤ P := (Pstar_bounds ha1).1
    have hsq : 1 ≤ Real.sqrt a := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ha1
    have he : 0 < Real.exp (a / 2) := Real.exp_pos _
    exact (le_mul_of_one_le_left he.le hsq).trans h1
  have ha4_le_P : 10 ^ 33 * (Kc + 2) * a ^ 4 ≤ P := (hA₁ a ha_ge_A1).trans hexp_le_P
  have hPs_tiny : |Ps / P - 1| ≤ 1 / (8 * Kc) := by
    refine hPs_err.trans ?_
    rw [div_le_div_iff₀ hP0 (by positivity : 0 < 8 * Kc)]
    have ha3_le : a ^ 3 ≤ a ^ 4 := by
      calc a ^ 3 = a ^ 3 * 1 := (mul_one _).symm
        _ ≤ a ^ 3 * a := mul_le_mul_of_nonneg_left ha1 (by positivity)
        _ = a ^ 4 := by ring
    have h1 : 2 * 10 ^ 30 * a ^ 3 * (8 * Kc) ≤ 10 ^ 33 * (Kc + 2) * a ^ 4 := by
      have ha30 : 0 ≤ a ^ 3 := by positivity
      have hm1 : 16 * 10 ^ 30 * Kc * a ^ 3 ≤ 10 ^ 33 * (Kc + 2) * a ^ 3 :=
        mul_le_mul_of_nonneg_right (by linarith only [hKc]) ha30
      have hm2 : 10 ^ 33 * (Kc + 2) * a ^ 3 ≤ 10 ^ 33 * (Kc + 2) * a ^ 4 :=
        mul_le_mul_of_nonneg_left ha3_le (by positivity)
      linarith only [hm1, hm2]
    linarith only [h1, ha4_le_P]
  have hPs_half : P / 2 ≤ Ps := by
    have h1 := (abs_le.mp hPs_tiny).1
    have h2 : 1 / 2 ≤ Ps / P := by
      have : 1 / (8 * Kc) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hKc]
      linarith only [h1, this]
    have h3 := (le_div_iff₀ hP0).mp h2
    linarith only [h3]
  have hPs_two : Ps ≤ 2 * P := by
    have h1 := (abs_le.mp hPs_tiny).2
    have h2 : Ps / P ≤ 2 := by
      have : 1 / (8 * Kc) ≤ 1 := by rw [div_le_one (by positivity)]; linarith only [hKc]
      linarith only [h1, this]
    exact (div_le_iff₀ hP0).mp h2
  have ha_le_3logP : a ≤ 3 * Real.log P := by
    have h1 : a / 2 ≤ Real.log P :=
      (Real.le_log_iff_exp_le hP0).mpr hexp_le_P
    linarith only [h1, ha50]
  have hlog2_lt1 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have := Real.exp_one_gt_d9; linarith only [this]
  have hlogP_le : Real.log P ≤ a + 2 := by
    have h1 : Real.log P - (a / 2 + Real.log a / 2) ≤ Real.log 4 := (log_Pstar ha1).2
    have hlog4 : Real.log 4 < 2 := by
      have e : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [e, Real.log_pow]; push_cast; linarith only [hlog2_lt1]
    have h2 : Real.log a ≤ a - 1 := Real.log_le_sub_one_of_pos (by linarith only [ha50])
    linarith only [h1, h2, hlog4]
  have hlogPs_hi : Real.log Ps ≤ Real.log P + 1 := by
    have h1 : Real.log Ps ≤ Real.log (2 * P) := Real.log_le_log hPs0 hPs_two
    rw [Real.log_mul (by norm_num) hP0.ne'] at h1
    linarith only [h1, hlog2_lt1]
  have hlogPs_lo : Real.log P ≤ Real.log Ps + 1 := by
    have h1 : Real.log (P / 2) ≤ Real.log Ps := Real.log_le_log (by positivity) hPs_half
    rw [Real.log_div hP0.ne' (by norm_num)] at h1
    linarith only [h1, hlog2_lt1]
  have hlogP_ge : 10 * Kc / 3 + 30 ≤ Real.log P := by linarith only [ha_le_3logP, ha_ge_Kc]
  have hlogP_pos : 0 < Real.log P := by linarith only [hlogP_ge, hKc]
  have hlogPs_pos : 0 < Real.log Ps := by linarith only [hlogP_ge, hlogPs_lo, hKc]
  refine ⟨hy, hy0, F, ξm, hξm, hmax, hPs0, hPs_half, hPs_two, hPs_err, hPs_tiny,
    ha50, hP8, hPs1000, hlogβ_le_a, ha_le_3logP, hlogP_le, hlogPs_hi, hlogPs_lo, ?_, ?_, ?_, ?_, ?_⟩
  · intro x _ hη
    have hdiff_eq : etaCoord Ps x - etaCoord P x = (Ps / P - 1) * (etaCoord P x - innerC0) := by
      unfold etaCoord; field_simp [hP0.ne']; ring
    have hdiff_bd : |etaCoord Ps x - etaCoord P x| ≤ 6 * 10 ^ 30 * a ^ 3 * (1 + |etaCoord P x|) / P := by
      rw [hdiff_eq, abs_mul]
      have h1 : |etaCoord P x - innerC0| ≤ 2 * (1 + |etaCoord P x|) := by
        have ht := abs_sub (etaCoord P x) innerC0
        have hc := abs_innerC0_le_two
        linarith only [ht, hc, abs_nonneg (etaCoord P x)]
      have hm := mul_le_mul hPs_err h1 (abs_nonneg _) (by positivity)
      refine hm.trans ?_
      have hnn : 0 ≤ a ^ 3 * (1 + |etaCoord P x|) / P := by positivity
      calc 2 * 10 ^ 30 * a ^ 3 / P * (2 * (1 + |etaCoord P x|))
          = 4 * 10 ^ 30 * (a ^ 3 * (1 + |etaCoord P x|) / P) := by ring
        _ ≤ 6 * 10 ^ 30 * (a ^ 3 * (1 + |etaCoord P x|) / P) := by nlinarith only [hnn]
        _ = 6 * 10 ^ 30 * a ^ 3 * (1 + |etaCoord P x|) / P := by ring
    have hdiff_le1 : |etaCoord Ps x - etaCoord P x| ≤ 1 := by
      refine hdiff_bd.trans ?_
      rw [div_le_one hP0]
      have h1 : 1 + |etaCoord P x| ≤ 2 * Kc * a := by
        have h2 : Kc * Real.log P ≤ Kc * (a + 2) := mul_le_mul_of_nonneg_left hlogP_le (by positivity)
        nlinarith only [hη, h2, ha50, hKc]
      have h2 : 6 * 10 ^ 30 * a ^ 3 * (1 + |etaCoord P x|) ≤ 12 * 10 ^ 30 * Kc * a ^ 4 := by
        have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 6 * 10 ^ 30 * a ^ 3)
        linarith only [hm]
      have ha4_nn : 0 ≤ a ^ 4 := by positivity
      nlinarith only [h2, ha4_le_P, ha4_nn, hKc]
    have hηs_bd : |etaCoord Ps x| ≤ (Kc + 1) * Real.log Ps := by
      have h1 : |etaCoord Ps x| ≤ |etaCoord P x| + |etaCoord Ps x - etaCoord P x| := by
        have := abs_add_le (etaCoord P x) (etaCoord Ps x - etaCoord P x)
        simpa [add_sub_cancel] using this
      nlinarith only [h1, hη, hdiff_le1, hlogPs_lo, hlogP_ge, hKc]
    exact ⟨hdiff_bd, hdiff_le1, hηs_bd⟩
  · -- `cutPoint (-Kc) P ≤ cutPoint (-(Kc - 1)) Ps`
    unfold cutPoint
    have h1 : (-(Kc * Real.log P) - innerC0) / P ≤ (-((Kc - 1) * Real.log Ps) - innerC0) / Ps := by
      rw [div_le_div_iff₀ hP0 hPs0]
      have hrat_lo : 1 - 1 / (8 * Kc) ≤ Ps / P := by linarith only [(abs_le.mp hPs_tiny).1]
      have hPs_lo' : (1 - 1 / (8 * Kc)) * P ≤ Ps := (le_div_iff₀ hP0).mp hrat_lo
      have hnum_pos : 0 < Kc * Real.log P + innerC0 := by
        have hc := innerC0_bounds.1; nlinarith only [hlogP_ge, hKc, hc]
      have hprod : (1 - 1 / (8 * Kc)) * P * (Kc * Real.log P + innerC0) ≤ Ps * (Kc * Real.log P + innerC0) :=
        mul_le_mul_of_nonneg_right hPs_lo' hnum_pos.le
      have hlhs : (Kc - 1) * Real.log Ps + innerC0 ≤ (1 - 1 / (8 * Kc)) * (Kc * Real.log P + innerC0) := by
        have hstep : (1 - 1 / (8 * Kc)) * (Kc * Real.log P + innerC0) =
            (Kc - 1 / 8) * Real.log P + innerC0 - innerC0 / (8 * Kc) := by
          field_simp [(by linarith only [hKc] : Kc ≠ 0)]; ring
        rw [hstep]
        have hsub : |innerC0 / (8 * Kc)| ≤ 1 := by
          rw [abs_div, abs_of_pos (by positivity : 0 < 8 * Kc), div_le_one (by positivity)]
          linarith only [abs_innerC0_le_two, hKc]
        have hsub' := (abs_le.mp hsub).2
        nlinarith only [hlogPs_hi, hlogP_ge, hKc, hsub']
      have hmul := mul_le_mul_of_nonneg_left hlhs hP0.le
      nlinarith only [hprod, hmul]
    rw [neg_mul, neg_mul]; linarith only [h1]
  · -- `cutPoint (-(Kc + 1)) Ps ≤ cutPoint (-Kc) P`
    unfold cutPoint
    have h1 : (-((Kc + 1) * Real.log Ps) - innerC0) / Ps ≤ (-(Kc * Real.log P) - innerC0) / P := by
      rw [div_le_div_iff₀ hPs0 hP0]
      have hrat_hi : Ps / P ≤ 1 + 1 / (8 * Kc) := by linarith only [(abs_le.mp hPs_tiny).2]
      have hPs_hi' : Ps ≤ (1 + 1 / (8 * Kc)) * P := (div_le_iff₀ hP0).mp hrat_hi
      have hnum_pos : 0 < Kc * Real.log P + innerC0 := by
        have hc := innerC0_bounds.1; nlinarith only [hlogP_ge, hKc, hc]
      have hprod : Ps * (Kc * Real.log P + innerC0) ≤ (1 + 1 / (8 * Kc)) * P * (Kc * Real.log P + innerC0) :=
        mul_le_mul_of_nonneg_right hPs_hi' hnum_pos.le
      have hrhs : (1 + 1 / (8 * Kc)) * (Kc * Real.log P + innerC0) ≤ (Kc + 1) * Real.log Ps + innerC0 := by
        have hstep : (1 + 1 / (8 * Kc)) * (Kc * Real.log P + innerC0) =
            (Kc + 1 / 8) * Real.log P + innerC0 + innerC0 / (8 * Kc) := by
          field_simp [(by linarith only [hKc] : Kc ≠ 0)]; ring
        rw [hstep]
        have hsub : |innerC0 / (8 * Kc)| ≤ 1 := by
          rw [abs_div, abs_of_pos (by positivity : 0 < 8 * Kc), div_le_one (by positivity)]
          linarith only [abs_innerC0_le_two, hKc]
        have hsub' := (abs_le.mp hsub).2
        nlinarith only [hlogPs_lo, hlogP_ge, hKc, hsub']
      have hmul := mul_le_mul_of_nonneg_left hrhs hP0.le
      nlinarith only [hprod, hmul]
    rw [neg_mul, neg_mul]; linarith only [h1]
  · -- `cutPoint (-Kc) P ≤ 1`
    unfold cutPoint
    have hc := innerC0_bounds.1
    have hnum : -Kc * Real.log P - innerC0 ≤ 0 := by nlinarith only [hlogP_ge, hKc, hc]
    have hdiv : (-Kc * Real.log P - innerC0) / P ≤ 0 := div_nonpos_of_nonpos_of_nonneg hnum hP0.le
    linarith only [hdiv]
  · -- `1000 ≤ Kc → cutPoint (-Kc) P ≤ aEll β y`
    intro hKc1000
    unfold cutPoint aEll ellZ cutZ
    change 1 + (-Kc * Real.log P - innerC0) / P ≤ 1 - (6 * Real.log β + innerC0) / P
    have hnum : 6 * Real.log β ≤ Kc * Real.log P := by
      have h1 : Real.log β ≤ 3 * Real.log P := hlogβ_le_a.trans ha_le_3logP
      nlinarith only [h1, hKc1000, hlogP_pos]
    have hdiv : (-Kc * Real.log P - innerC0) / P ≤ -(6 * Real.log β + innerC0) / P := by
      rw [div_le_div_iff_of_pos_right hP0]
      linarith only [hnum]
    linarith only [hdiv, neg_div P (6 * Real.log β + innerC0)]

end ScaleBridge

/-! ### Section 3: Individual Profile Hypotheses `(H1)`–`(H9)` -/

section IndividualHypotheses

/-- **(H1) for the canonical constructed profile family** (for any `C : CutsData`,
uniformly in `ν ∈ [1/2, 1]`). -/
theorem canon_profile_H1 (C : CutsData) :
    ∃ (N1 : PosPoly) (β₁ : ℝ), ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      let a := refA ν β
      let P := refP ν β
      let μ := refMu ν β
      let L := ν⁻¹
      let xc := cutPoint (-C.K) P
      let f := profF ν β
      (N1.eval a)⁻¹ ≤ P * gw a 1 ∧ P * gw a 1 ≤ N1.eval a ∧
      (N1.eval a)⁻¹ * P ^ (-L) ≤ μ ∧ μ ≤ N1.eval a * P ^ (-L) ∧
      ∀ x ∈ Icc 0 xc, 0 < f x ∧ f x ≤ f 0 ∧ f 0 ≤ P := by
  have hK1 : 10 ≤ C.K - 1 := by linarith only [cutsData_K_ge_thousand C]
  obtain ⟨_, _, βH, hH⟩ := profile_hyp_H canonColdFamily hK1
  obtain ⟨βB, _, hB⟩ := canon_scale_bridge (Kc := C.K) (by linarith only [cutsData_K_ge_thousand C])
  set N1 : PosPoly := PosPoly.oneAddPow (10 ^ 6) (by positivity) 6
  refine ⟨N1, max βH βB, fun β hβ ν hν => ?_⟩
  have hβH : βH ≤ β := le_trans (le_max_left _ _) hβ
  have hβB : βB ≤ β := le_trans (le_max_right _ _) hβ
  obtain ⟨hy, hy0, F, ξm, hξm, hmax, hPs0, hPs_half, hPs_two, _, _,
    ha50, hP8, _, _, _, _, _, _, _, hxc_le, _, _, _⟩ := hB β hβB ν hν
  obtain ⟨ξ₁, hξ₁, hmax₁, ⟨_, _, hμ_lo, hμ_hi, hgw_lo, hgw_hi, hf0_eq, _, hfuel⟩, _, _, _⟩ :=
    hH β hβH ν hν _ hy hy0
  have hPeq := asmP_congr hξm hξ₁ hmax hmax₁
  rw [← hPeq] at hμ_lo hμ_hi hgw_lo hgw_hi hfuel
  set a := refA ν β
  set P := refP ν β
  set Ps := asmP canonK canonK' β ν (mZero canonK canonK' β ν) ξm
  have hP0 : 0 < P := by linarith only [hP8]
  have hN1_eval : N1.eval a = 10 ^ 6 * (1 + a) ^ 6 := PosPoly.eval_oneAddPow _ _ 6 a
  have hN1_pos : 0 < N1.eval a := by rw [hN1_eval]; positivity
  have hgw_eq : gw a 1 = Real.exp (-(a / 2)) := by unfold gw; ring_nf
  have hgw_pos : 0 < gw a 1 := gw_pos a 1
  have hL_ge : (1 : ℝ) ≤ ν⁻¹ := one_le_inv₀ (by linarith only [hν.1]) |>.mpr hν.2
  have hL_le : ν⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith only [hν.1]) (by norm_num)]; linarith only [hν.1]
  have hinv_eq : -(1 / ν) = -ν⁻¹ := by rw [one_div]
  rw [hinv_eq] at hμ_lo hμ_hi
  have hP_rpow_lo : P ^ (-ν⁻¹) / 4 ≤ Ps ^ (-ν⁻¹) := by
    have h1 : Ps ^ (-ν⁻¹) ≥ (2 * P) ^ (-ν⁻¹) :=
      Real.rpow_le_rpow_of_nonpos hPs0 hPs_two (by linarith only [hL_ge])
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hP0.le] at h1
    have h2 : (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (-ν⁻¹) := by
      have : (2 : ℝ) ^ (-(2 : ℝ)) ≤ (2 : ℝ) ^ (-ν⁻¹) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hL_le])
      have h22 : (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_two]; norm_num
      linarith only [this, h22]
    have hm := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hP0.le (-ν⁻¹))
    linarith only [h1, hm]
  have hP_rpow_hi : Ps ^ (-ν⁻¹) ≤ 4 * P ^ (-ν⁻¹) := by
    have h1 : Ps ^ (-ν⁻¹) ≤ (P / 2) ^ (-ν⁻¹) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hPs_half (by linarith only [hL_ge])
    rw [Real.div_rpow hP0.le (by norm_num : (0 : ℝ) ≤ 2)] at h1
    have h2 : (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (-ν⁻¹) := by
      have : (2 : ℝ) ^ (-(2 : ℝ)) ≤ (2 : ℝ) ^ (-ν⁻¹) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hL_le])
      have h22 : (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_two]; norm_num
      linarith only [this, h22]
    have hdiv : P ^ (-ν⁻¹) / (2 : ℝ) ^ (-ν⁻¹) ≤ 4 * P ^ (-ν⁻¹) := by
      rw [div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)]
      nlinarith only [h2, Real.rpow_nonneg hP0.le (-ν⁻¹)]
    exact h1.trans hdiv
  refine ⟨?_, ?_, ?_, ?_, fun x hx => ?_⟩
  · -- `(N1.eval a)⁻¹ ≤ P * gw a 1`
    have h1 : 1 / 240 ≤ P * gw a 1 := by
      rw [hgw_eq]
      have hlo : 1 / 120 ≤ Ps * Real.exp (-(a / 2)) := hgw_lo
      have hm : Ps * Real.exp (-(a / 2)) ≤ (2 * P) * Real.exp (-(a / 2)) :=
        mul_le_mul_of_nonneg_right hPs_two (Real.exp_pos _).le
      linarith only [hlo, hm]
    have h2 : (N1.eval a)⁻¹ ≤ 1 / 240 := by
      rw [inv_le_comm₀ hN1_pos (by norm_num), hN1_eval]
      have : (1 : ℝ) ≤ (1 + a) ^ 6 := one_le_pow₀ (by linarith only [ha50])
      nlinarith only [this]
    exact h2.trans h1
  · -- `P * gw a 1 ≤ N1.eval a`
    have h1 : P * gw a 1 ≤ 240 * a ^ 2 := by
      rw [hgw_eq]
      have hhi : Ps * Real.exp (-(a / 2)) ≤ 120 * a ^ 2 := hgw_hi
      have hm : (P / 2) * Real.exp (-(a / 2)) ≤ Ps * Real.exp (-(a / 2)) :=
        mul_le_mul_of_nonneg_right hPs_half (Real.exp_pos _).le
      linarith only [hhi, hm]
    refine h1.trans ?_
    rw [hN1_eval]
    have h2 : a ^ 2 ≤ (1 + a) ^ 6 := by
      have ha_le : a ≤ 1 + a := by linarith
      have hs : a ^ 2 ≤ (1 + a) ^ 2 := pow_le_pow_left₀ (by linarith only [ha50]) ha_le 2
      have hp : (1 + a) ^ 2 ≤ (1 + a) ^ 6 := pow_le_pow_right₀ (by linarith only [ha50]) (by norm_num)
      exact hs.trans hp
    nlinarith only [h2]
  · -- `(N1.eval a)⁻¹ * P ^ (-ν⁻¹) ≤ refMu ν β`
    have h1 : P ^ (-ν⁻¹) / (4 * 10 ^ 5) ≤ refMu ν β := by
      change Ps ^ (-ν⁻¹) / 10 ^ 5 ≤ refMu ν β at hμ_lo
      linarith only [hμ_lo, hP_rpow_lo]
    have h2 : (N1.eval a)⁻¹ ≤ 1 / (4 * 10 ^ 5) := by
      rw [inv_le_comm₀ hN1_pos (by positivity), hN1_eval]
      have : (1 : ℝ) ≤ (1 + a) ^ 6 := one_le_pow₀ (by linarith only [ha50])
      nlinarith only [this]
    have hm := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hP0.le (-ν⁻¹))
    linarith only [h1, hm]
  · -- `refMu ν β ≤ N1.eval a * P ^ (-ν⁻¹)`
    change refMu ν β ≤ 10 ^ 5 * a ^ 6 * Ps ^ (-ν⁻¹) at hμ_hi
    have h1 : refMu ν β ≤ 4 * 10 ^ 5 * a ^ 6 * P ^ (-ν⁻¹) := by
      have hm := mul_le_mul_of_nonneg_left hP_rpow_hi (by positivity : 0 ≤ 10 ^ 5 * a ^ 6)
      linarith only [hμ_hi, hm]
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hP0.le (-ν⁻¹)))
    rw [hN1_eval]
    have ha6 : a ^ 6 ≤ (1 + a) ^ 6 := pow_le_pow_left₀ (by linarith only [ha50]) (by linarith) 6
    have ha60 : 0 ≤ a ^ 6 := by positivity
    nlinarith only [ha6, ha60]
  · -- `0 < f x ∧ f x ≤ f 0 ∧ f 0 ≤ P`
    have hx_s : x ∈ Icc 0 (1 + (-((C.K - 1) * Real.log Ps) - innerC0) / Ps) := by
      refine ⟨hx.1, hx.2.trans ?_⟩
      have he : cutPoint (-(C.K - 1)) Ps = 1 + (-((C.K - 1) * Real.log Ps) - innerC0) / Ps := by
        unfold cutPoint; ring
      rw [← he]; exact hxc_le
    obtain ⟨hfp, hfle⟩ := hfuel x hx_s
    have hfx_eq : profF ν β x = asmF canonK canonK' β ν (mZero canonK canonK' β ν) x := by
      unfold profF; rw [abs_of_nonneg hx.1]
    have hf0_eq' : profF ν β 0 = asmF canonK canonK' β ν (mZero canonK canonK' β ν) 0 := by
      unfold profF; simp
    have hf0_le_P : profF ν β 0 ≤ P := by
      rw [hf0_eq', hf0_eq]
      have h1 : -(4 * β) ≤ P - β * a := (abs_le.mp F.hPβ).1
      have h2 : β * ν ≤ β := mul_le_of_le_one_right F.hβ.le hν.2
      nlinarith only [h1, h2, ha50, F.hβ]
    rw [hfx_eq, hf0_eq'] at *
    exact ⟨hfp, hfle, hf0_le_P⟩

lemma deg_oneAddPow (C : ℝ) (hC : 0 < C) (k : ℕ) :
    (PosPoly.oneAddPow C hC k).deg = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [PosPoly.oneAddPow, PosPoly.mul, PosPoly.linear, ih]

lemma x2Norm_le_add_xNorm {a : ℝ} {u v : ℝ → ℝ}
    (hu : IntegrableOn (fun x => u x ^ 2 * gw a x) (Ioi 0))
    (hv : IntegrableOn (fun x => v x ^ 2 * gw a x) (Ioi 0)) :
    x2Norm a u v ≤ xNorm a u + xNorm a v := by
  unfold x2Norm xNorm
  have heq : (fun x => (u x ^ 2 + v x ^ 2) * gw a x) =
      (fun x => u x ^ 2 * gw a x + v x ^ 2 * gw a x) := by funext x; ring
  rw [heq, integral_add hu hv]
  set A := ∫ x in Ioi (0 : ℝ), u x ^ 2 * gw a x
  set B := ∫ x in Ioi (0 : ℝ), v x ^ 2 * gw a x
  have hA : 0 ≤ A := setIntegral_nonneg measurableSet_Ioi fun x _ =>
    mul_nonneg (sq_nonneg _) (gw_pos a x).le
  have hB : 0 ≤ B := setIntegral_nonneg measurableSet_Ioi fun x _ =>
    mul_nonneg (sq_nonneg _) (gw_pos a x).le
  rw [Real.sqrt_le_iff]
  refine ⟨add_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg B), ?_⟩
  have hsq : (√A + √B) ^ 2 = A + B + 2 * (√A * √B) := by
    nlinarith [Real.mul_self_sqrt hA, Real.mul_self_sqrt hB]
  nlinarith [hsq, mul_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg B)]

/-- **(H2) for the canonical constructed profile family** (for any `C : CutsData`,
uniformly in `ν ∈ [1/2, 1]`). -/
theorem canon_profile_H2 (C : CutsData) :
    ∃ (N2 : PosPoly) (β₂ : ℝ), ∀ β ≥ β₂, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      let a := refA ν β
      let P := refP ν β
      let Z := C.K * Real.log P
      let f := profF ν β
      let E := profEvalE ν β
      let qβ := fun x => E x / (ν * P ^ 2)
      ∀ x ≥ 0, |etaCoord P x| ≤ Z →
        |qβ x - Real.exp (-(innerTheta (etaCoord P x))) / 2| +
          |f x - innerTheta (etaCoord P x)| ≤
          N2.eval a * P⁻¹ * (1 + |etaCoord P x|) ^ N2.deg := by
  have hK1 : 10 ≤ C.K + 1 := by linarith only [cutsData_K_ge_thousand C]
  obtain ⟨C₂, hC₂, βH, hH⟩ := profile_hyp_H canonColdFamily hK1
  obtain ⟨βB, _, hB⟩ := canon_scale_bridge (Kc := C.K) (by linarith only [cutsData_K_ge_thousand C])
  set N2 : PosPoly := PosPoly.oneAddPow (8 * C₂ + 3 * 10 ^ 31) (by positivity) 6
  refine ⟨N2, max βH βB, fun β hβ ν hν => ?_⟩
  have hβH : βH ≤ β := le_trans (le_max_left _ _) hβ
  have hβB : βB ≤ β := le_trans (le_max_right _ _) hβ
  obtain ⟨hy, hy0, F, ξm, hξm, hmax, hPs0, hPs_half, hPs_two, hPs_err, hPs_tiny,
    ha50, hP8, _, _, _, _, _, _, hstrip, _, _, _, _⟩ := hB β hβB ν hν
  obtain ⟨ξ₁, hξ₁, hmax₁, _, hH2, _, _⟩ := hH β hβH ν hν _ hy hy0
  have hPeq := asmP_congr hξm hξ₁ hmax hmax₁
  rw [← hPeq] at hH2
  set a := refA ν β
  set P := refP ν β
  set Ps := asmP canonK canonK' β ν (mZero canonK canonK' β ν) ξm
  have hP0 : 0 < P := by linarith only [hP8]
  have hν0 : 0 < ν := by linarith only [hν.1]
  have hN2_eval : N2.eval a = (8 * C₂ + 3 * 10 ^ 31) * (1 + a) ^ 6 :=
    PosPoly.eval_oneAddPow _ _ 6 a
  have hN2_deg : N2.deg = 6 := deg_oneAddPow _ _ 6
  dsimp only
  intro x hx0 hη
  obtain ⟨hdiff_bd, hdiff_le1, hηs_bd⟩ := hstrip x hx0 hη
  set η := etaCoord P x
  set ηs := etaCoord Ps x
  have hxs : 1 + (ηs - innerC0) / Ps = x := by
    unfold ηs etaCoord; field_simp [hPs0.ne']; ring
  have hH2_x : |momQ canonK canonK' β ν (mZero canonK canonK' β ν) Ps ηs - innerQ ηs| +
      |momF canonK canonK' β ν (mZero canonK canonK' β ν) Ps ηs - innerTheta ηs| ≤
      C₂ * a ^ 6 / Ps * (1 + |ηs|) := hH2 ηs hηs_bd
  have hmomQ_eq : momQ canonK canonK' β ν (mZero canonK canonK' β ν) Ps ηs =
      profEvalE ν β x / (ν * Ps ^ 2) := by
    unfold momQ profEvalE profW
    rw [hxs, abs_of_nonneg hx0]
  have hmomF_eq : momF canonK canonK' β ν (mZero canonK canonK' β ν) Ps ηs = profF ν β x := by
    unfold momF profF
    rw [hxs, abs_of_nonneg hx0]
  rw [hmomQ_eq, hmomF_eq] at hH2_x
  have h1ηs : 1 + |ηs| ≤ 2 * (1 + |η|) := by
    have ht : |ηs| ≤ |η| + |ηs - η| := by
      have := abs_add_le η (ηs - η); simpa [add_sub_cancel] using this
    linarith only [ht, hdiff_le1, abs_nonneg η]
  have hH2_P : |profEvalE ν β x / (ν * Ps ^ 2) - innerQ ηs| + |profF ν β x - innerTheta ηs| ≤
      4 * C₂ * a ^ 6 / P * (1 + |η|) := by
    refine hH2_x.trans ?_
    have hinv : C₂ * a ^ 6 / Ps ≤ 2 * C₂ * a ^ 6 / P := by
      rw [div_le_div_iff₀ hPs0 hP0]
      have ha6 : 0 ≤ C₂ * a ^ 6 := by positivity
      nlinarith only [hPs_half, ha6]
    have hm := mul_le_mul hinv h1ηs (by positivity) (by positivity)
    have he : 2 * C₂ * a ^ 6 / P * (2 * (1 + |η|)) = 4 * C₂ * a ^ 6 / P * (1 + |η|) := by ring
    linarith only [hm, he]
  have hsum_le3 : |Ps / P + 1| ≤ 3 := by
    have hle2 : Ps / P ≤ 2 := (div_le_iff₀ hP0).mpr hPs_two
    have hge0 : 0 ≤ Ps / P := div_nonneg hPs0.le hP0.le
    rw [abs_of_nonneg (by linarith only [hge0])]; linarith only [hle2]
  have hPs_sq_diff : |(Ps / P) ^ 2 - 1| ≤ 6 * 10 ^ 30 * a ^ 3 / P := by
    have hfac : (Ps / P) ^ 2 - 1 = (Ps / P - 1) * (Ps / P + 1) := by ring
    rw [hfac, abs_mul]
    have hm := mul_le_mul hPs_err hsum_le3 (abs_nonneg _) (by positivity)
    have he : 2 * 10 ^ 30 * a ^ 3 / P * 3 = 6 * 10 ^ 30 * a ^ 3 / P := by ring
    linarith only [hm, he]
  have hPs_sq_le1 : |(Ps / P) ^ 2 - 1| ≤ 1 := by
    have hfac : (Ps / P) ^ 2 - 1 = (Ps / P - 1) * (Ps / P + 1) := by ring
    rw [hfac, abs_mul]
    have htiny : |Ps / P - 1| ≤ 1 / 3 := by
      refine hPs_tiny.trans ?_
      rw [div_le_div_iff₀ (by linarith only [cutsData_K_ge_thousand C]) (by norm_num)]
      linarith only [cutsData_K_ge_thousand C]
    have hm := mul_le_mul htiny hsum_le3 (abs_nonneg _) (by norm_num)
    linarith only [hm]
  have hiQ_le1 : |innerQ ηs| ≤ 1 := by
    unfold innerQ
    rw [abs_of_pos (by positivity)]
    have : Real.exp (-innerTheta ηs) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith only [innerTheta_pos ηs])
    linarith only [this]
  have hq_diff : |profEvalE ν β x / (ν * P ^ 2) - profEvalE ν β x / (ν * Ps ^ 2)| ≤
      6 * 10 ^ 30 * a ^ 3 / P + |profEvalE ν β x / (ν * Ps ^ 2) - innerQ ηs| := by
    have heq : profEvalE ν β x / (ν * P ^ 2) - profEvalE ν β x / (ν * Ps ^ 2) =
        ((Ps / P) ^ 2 - 1) * innerQ ηs +
          ((Ps / P) ^ 2 - 1) * (profEvalE ν β x / (ν * Ps ^ 2) - innerQ ηs) := by
      field_simp [hP0.ne', hPs0.ne', hν0.ne']; ring
    rw [heq]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      have hm := mul_le_mul hPs_sq_diff hiQ_le1 (abs_nonneg _) (by positivity)
      linarith only [hm]
    · rw [abs_mul]
      have hm := mul_le_mul_of_nonneg_right hPs_sq_le1
        (abs_nonneg (profEvalE ν β x / (ν * Ps ^ 2) - innerQ ηs))
      linarith only [hm]
  have hQ_lip : |innerQ ηs - innerQ η| ≤ 6 * 10 ^ 30 * a ^ 3 * (1 + |η|) / P :=
    (innerQ_lip ηs η).trans hdiff_bd
  have hT_lip : |innerTheta ηs - innerTheta η| ≤ 6 * 10 ^ 30 * a ^ 3 * (1 + |η|) / P :=
    (innerTheta_lip ηs η).trans hdiff_bd
  have htri_q : |profEvalE ν β x / (ν * P ^ 2) - innerQ η| ≤
      |profEvalE ν β x / (ν * P ^ 2) - profEvalE ν β x / (ν * Ps ^ 2)| +
        |profEvalE ν β x / (ν * Ps ^ 2) - innerQ ηs| + |innerQ ηs - innerQ η| := by
    have h1 := abs_add_le (profEvalE ν β x / (ν * P ^ 2) - profEvalE ν β x / (ν * Ps ^ 2))
      (profEvalE ν β x / (ν * Ps ^ 2) - innerQ ηs)
    have h2 := abs_add_le (profEvalE ν β x / (ν * P ^ 2) - innerQ ηs) (innerQ ηs - innerQ η)
    have e1 : profEvalE ν β x / (ν * P ^ 2) - profEvalE ν β x / (ν * Ps ^ 2) +
        (profEvalE ν β x / (ν * Ps ^ 2) - innerQ ηs) = profEvalE ν β x / (ν * P ^ 2) - innerQ ηs := by ring
    have e2 : profEvalE ν β x / (ν * P ^ 2) - innerQ ηs + (innerQ ηs - innerQ η) =
        profEvalE ν β x / (ν * P ^ 2) - innerQ η := by ring
    rw [e1] at h1; rw [e2] at h2; linarith only [h1, h2]
  have htri_f : |profF ν β x - innerTheta η| ≤
      |profF ν β x - innerTheta ηs| + |innerTheta ηs - innerTheta η| := by
    have h := abs_add_le (profF ν β x - innerTheta ηs) (innerTheta ηs - innerTheta η)
    simpa [sub_add_sub_cancel] using h
  have htot : |profEvalE ν β x / (ν * P ^ 2) - innerQ η| + |profF ν β x - innerTheta η| ≤
      (8 * C₂ * a ^ 6 + 18 * 10 ^ 30 * a ^ 3) / P * (1 + |η|) := by
    have h1 : 6 * 10 ^ 30 * a ^ 3 / P ≤ 6 * 10 ^ 30 * a ^ 3 * (1 + |η|) / P := by
      rw [div_le_div_iff_of_pos_right hP0]
      have ha3 : 0 ≤ 6 * 10 ^ 30 * a ^ 3 := by positivity
      nlinarith only [ha3, abs_nonneg η]
    have hsum : 2 * (|profEvalE ν β x / (ν * Ps ^ 2) - innerQ ηs| + |profF ν β x - innerTheta ηs|) ≤
        8 * C₂ * a ^ 6 / P * (1 + |η|) := by
      have he : 2 * (4 * C₂ * a ^ 6 / P * (1 + |η|)) = 8 * C₂ * a ^ 6 / P * (1 + |η|) := by ring
      linarith only [hH2_P, he]
    have hf_nn : 0 ≤ |profF ν β x - innerTheta ηs| := abs_nonneg _
    have hlin : 8 * C₂ * a ^ 6 / P * (1 + |η|) + 18 * 10 ^ 30 * a ^ 3 * (1 + |η|) / P =
        (8 * C₂ * a ^ 6 + 18 * 10 ^ 30 * a ^ 3) / P * (1 + |η|) := by ring
    have h18 : 6 * 10 ^ 30 * a ^ 3 * (1 + |η|) / P + 6 * 10 ^ 30 * a ^ 3 * (1 + |η|) / P +
        6 * 10 ^ 30 * a ^ 3 * (1 + |η|) / P = 18 * 10 ^ 30 * a ^ 3 * (1 + |η|) / P := by ring
    linarith only [htri_q, htri_f, hq_diff, hQ_lip, hT_lip, h1, hsum, hf_nn, hlin, h18]
  change |profEvalE ν β x / (ν * P ^ 2) - innerQ η| + |profF ν β x - innerTheta η| ≤
    N2.eval a * P⁻¹ * (1 + |η|) ^ N2.deg
  refine htot.trans ?_
  rw [hN2_eval, hN2_deg, div_eq_mul_inv]
  have ha36 : a ^ 3 ≤ (1 + a) ^ 6 := by
    have h1 : a ^ 3 ≤ (1 + a) ^ 3 := pow_le_pow_left₀ (by linarith only [ha50]) (by linarith) 3
    have h2 : (1 + a) ^ 3 ≤ (1 + a) ^ 6 := pow_le_pow_right₀ (by linarith only [ha50]) (by norm_num)
    exact h1.trans h2
  have ha66 : a ^ 6 ≤ (1 + a) ^ 6 := pow_le_pow_left₀ (by linarith only [ha50]) (by linarith) 6
  have hcoef : 8 * C₂ * a ^ 6 + 18 * 10 ^ 30 * a ^ 3 ≤ (8 * C₂ + 3 * 10 ^ 31) * (1 + a) ^ 6 := by
    have h1 : 8 * C₂ * a ^ 6 ≤ 8 * C₂ * (1 + a) ^ 6 :=
      mul_le_mul_of_nonneg_left ha66 (by positivity)
    have h2 : 18 * 10 ^ 30 * a ^ 3 ≤ 3 * 10 ^ 31 * (1 + a) ^ 6 := by
      have hm := mul_le_mul_of_nonneg_left ha36 (by norm_num : (0 : ℝ) ≤ 18 * 10 ^ 30)
      have ha60 : 0 ≤ (1 + a) ^ 6 := by positivity
      linarith only [hm, ha60]
    linarith only [h1, h2]
  have hη16 : 1 + |η| ≤ (1 + |η|) ^ 6 := by
    have h1 : 1 ≤ 1 + |η| := by linarith only [abs_nonneg η]
    calc 1 + |η| = (1 + |η|) ^ 1 := (pow_one _).symm
      _ ≤ (1 + |η|) ^ 6 := pow_le_pow_right₀ h1 (by norm_num)
  exact mul_le_mul (mul_le_mul_of_nonneg_right hcoef (inv_nonneg.mpr hP0.le)) hη16
    (by positivity) (by positivity)

/-- **(H3) for the canonical constructed profile family** (fixed constants `ch = 1/800`,
`Cf = 24`, `cf = 1/100`, `ηh = 21`, uniformly in `ν ∈ [1/2, 1]`). -/
theorem canon_profile_H3 :
    ∃ β₃ : ℝ, ∀ β ≥ β₃, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      let P := refP ν β
      let f := profF ν β
      let E := profEvalE ν β
      let qβ := fun x => E x / (ν * P ^ 2)
      (∀ x ≥ 0, (21 : ℝ) ≤ etaCoord P x → x ≤ 2 →
          (1 / 800 : ℝ) ≤ qβ x * (1 - f x) ∧
          f x ≤ 24 * Real.exp (-((1 / 100 : ℝ) * (etaCoord P x - 21)))) ∧
      (∀ x ≥ 2,
          (1 / 800 : ℝ) * P ^ 2 * (1 + x) ^ (-2 : ℝ) ≤ E x ∧
          E x ≤ 24 * P ^ 2 * (1 + x) ^ (-2 : ℝ) ∧
          E x * f x ≤ Real.exp (-((1 / 100 : ℝ) * P)) * (1 + x)⁻¹) := by
  obtain ⟨_, _, βH, hH⟩ := profile_hyp_H canonColdFamily (M := 10) (by norm_num)
  obtain ⟨βB, _, hB⟩ := canon_scale_bridge (Kc := 1000) (by norm_num)
  refine ⟨max βH βB, fun β hβ ν hν => ?_⟩
  have hβH : βH ≤ β := le_trans (le_max_left _ _) hβ
  have hβB : βB ≤ β := le_trans (le_max_right _ _) hβ
  obtain ⟨hy, hy0, F, ξm, hξm, hmax, hPs0, hPs_half, _, _, hPs_tiny,
    ha50, hP8, _, hlogβ_le_a, ha_le_3logP, _, _, _, hstrip, _, _, _, _⟩ := hB β hβB ν hν
  obtain ⟨ξ₁, hξ₁, hmax₁, _, _, ⟨hH3a, _, hH3c, hH3d⟩, _⟩ := hH β hβH ν hν _ hy hy0
  have hPeq := asmP_congr hξm hξ₁ hmax hmax₁
  rw [← hPeq] at hH3a hH3c hH3d
  set a := refA ν β
  set P := refP ν β
  set Ps := asmP canonK canonK' β ν (mZero canonK canonK' β ν) ξm
  have hP0 : 0 < P := by linarith only [hP8]
  have hν0 : 0 < ν := by linarith only [hν.1]
  have hPs_sq_ge : (1 / 2 : ℝ) ≤ (Ps / P) ^ 2 := by
    have h1 : 1 - 1 / (8 * (1000 : ℝ)) ≤ Ps / P := by linarith only [(abs_le.mp hPs_tiny).1]
    nlinarith only [h1]
  constructor
  · intro x hx0 hη21 hx2
    dsimp only
    have hfx_eq : profF ν β x = asmF canonK canonK' β ν (mZero canonK canonK' β ν) x := by
      unfold profF; rw [abs_of_nonneg hx0]
    have hEx_eq : profEvalE ν β x = Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) := by
      unfold profEvalE profW; rw [abs_of_nonneg hx0]
    rcases le_or_gt x (aR β (mZero canonK canonK' β ν)) with hxR | hxR
    · -- Subcase A: `x ≤ aR β y`, so `21 ≤ etaCoord P x ≤ cutZ β ≤ 1000 log P`
      have hη_le_Z : etaCoord P x ≤ cutZ β := by
        have h1 : P * (x - 1) ≤ P * (aR β (mZero canonK canonK' β ν) - 1) :=
          mul_le_mul_of_nonneg_left (by linarith only [hxR]) hP0.le
        have h2 : innerC0 + P * (aR β (mZero canonK canonK' β ν) - 1) = cutZ β := F.hηR
        unfold etaCoord; linarith only [h1, h2]
      have hη_strip : |etaCoord P x| ≤ 1000 * Real.log P := by
        rw [abs_of_nonneg (by linarith only [hη21])]
        have h1 : cutZ β = 6 * Real.log β := rfl
        have h2 : Real.log β ≤ 3 * Real.log P := hlogβ_le_a.trans ha_le_3logP
        linarith only [hη_le_Z, h1, h2, F.hlog]
      obtain ⟨_, hdiff_le1, _⟩ := hstrip x hx0 hη_strip
      have hηs20 : 20 ≤ etaCoord Ps x := by
        have h1 := (abs_le.mp hdiff_le1).1
        linarith only [h1, hη21]
      have hq_s := hH3a x hηs20 hx2
      have hf_s := hH3c x hηs20 hx2
      rw [hfx_eq, hEx_eq]
      constructor
      · have heq : Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) / (ν * P ^ 2) *
            (1 - asmF canonK canonK' β ν (mZero canonK canonK' β ν) x) =
            (Ps / P) ^ 2 * (Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) /
              (ν * Ps ^ 2) * (1 - asmF canonK canonK' β ν (mZero canonK canonK' β ν) x)) := by
          field_simp [hP0.ne', hPs0.ne', hν0.ne']
        rw [heq]
        have hm := mul_le_mul hPs_sq_ge hq_s (by norm_num) (by positivity)
        linarith only [hm]
      · refine hf_s.trans ?_
        have hexp_le : Real.exp (-((innerC0 + Ps * (x - 1) - 20) / 50)) ≤
            Real.exp (-((1 / 100 : ℝ) * (etaCoord P x - 21))) := by
          apply Real.exp_le_exp.mpr
          have h1 := (abs_le.mp hdiff_le1).1
          unfold etaCoord at h1 hη21 ⊢
          linarith only [h1, hη21]
        have hm := mul_le_mul_of_nonneg_left hexp_le (by norm_num : (0 : ℝ) ≤ 23)
        have hpos := Real.exp_pos (-((1 / 100 : ℝ) * (etaCoord P x - 21)))
        linarith only [hm, hpos]
    · -- Subcase B: `aR β y < x ≤ 2`
      rw [hfx_eq, hEx_eq]
      have hE_lo : P ^ 2 / (50 * x ^ 2) ≤
          Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) := (F.hotE x hxR.le).1
      have hf_hi : asmF canonK canonK' β ν (mZero canonK canonK' β ν) x ≤
          hotA β (mZero canonK canonK' β ν).1 (mZero canonK canonK' β ν).2.1 *
            Real.exp (-(P * (x - aR β (mZero canonK canonK' β ν)) / 20)) :=
        F.hotf12 x ⟨hxR, hx2⟩
      have hxpos : 0 < x := lt_of_le_of_lt (by linarith only [F.hR1]) hxR
      have hβ_ge : (10 : ℝ) ^ 7 ≤ β := by
        have hZ1 : (1 : ℝ) ≤ cutZ β := by linarith only [F.Z_ge]
        have hZ7 : (1 : ℝ) ≤ cutZ β ^ 7 := one_le_pow₀ hZ1
        linarith only [F.hbig, hZ7]
      have hA_le_half : hotA β (mZero canonK canonK' β ν).1 (mZero canonK canonK' β ν).2.1 ≤ 1 / 2 := by
        refine F.hA.2.trans ?_
        rw [div_le_iff₀ (by positivity)]
        have h3 : (10 : ℝ) ^ 21 ≤ β ^ 3 := by
          calc (10 : ℝ) ^ 21 = ((10 : ℝ) ^ 7) ^ 3 := by norm_num
            _ ≤ β ^ 3 := pow_le_pow_left₀ (by norm_num) hβ_ge 3
        linarith only [h3]
      have hexp_le1 : Real.exp (-(P * (x - aR β (mZero canonK canonK' β ν)) / 20)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : 0 ≤ P * (x - aR β (mZero canonK canonK' β ν)) := by nlinarith only [hP0, hxR]
        linarith only [this]
      have hf_le_half : asmF canonK canonK' β ν (mZero canonK canonK' β ν) x ≤ 1 / 2 := by
        refine hf_hi.trans ?_
        have hm := mul_le_mul hA_le_half hexp_le1 (Real.exp_pos _).le (by norm_num)
        linarith only [hm]
      constructor
      · have hq_lo : 1 / 200 ≤ Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) /
            (ν * P ^ 2) := by
          rw [le_div_iff₀ (by positivity)]
          have h1 : 1 / 200 * (ν * P ^ 2) ≤ P ^ 2 / (50 * x ^ 2) := by
            rw [le_div_iff₀ (by positivity : 0 < 50 * x ^ 2)]
            have hxsq : x ^ 2 ≤ 4 := by nlinarith only [hx0, hx2]
            have hνx : ν * x ^ 2 ≤ 4 := by nlinarith only [hν.2, hxsq, sq_nonneg x]
            nlinarith only [hνx, sq_nonneg P]
          exact h1.trans hE_lo
        have h1f : 1 / 2 ≤ 1 - asmF canonK canonK' β ν (mZero canonK canonK' β ν) x := by
          linarith only [hf_le_half]
        have hm := mul_le_mul hq_lo h1f (by norm_num) (by positivity)
        linarith only [hm]
      · refine hf_hi.trans ?_
        have hA_exp : hotA β (mZero canonK canonK' β ν).1 (mZero canonK canonK' β ν).2.1 ≤
            6 * Real.exp (-(cutZ β / 2)) := by
          refine F.hA.2.trans (le_of_eq ?_)
          have h1 : Real.exp (-(cutZ β / 2)) = (β ^ 3)⁻¹ := by
            have e : cutZ β / 2 = Real.log (β ^ 3) := by
              unfold cutZ; rw [Real.log_pow]; ring
            rw [e, Real.exp_neg, Real.exp_log (pow_pos F.hβ 3)]
          rw [h1, div_eq_mul_inv]
        have hprod := mul_le_mul_of_nonneg_right hA_exp
          (Real.exp_pos (-(P * (x - aR β (mZero canonK canonK' β ν)) / 20))).le
        refine hprod.trans ?_
        rw [mul_assoc, ← Real.exp_add]
        have hPx_eq : P * (x - aR β (mZero canonK canonK' β ν)) = etaCoord P x - cutZ β := by
          have hR : innerC0 + P * (aR β (mZero canonK canonK' β ν) - 1) = cutZ β := F.hηR
          unfold etaCoord; linarith only [hR]
        rw [hPx_eq]
        have hexp_le : Real.exp (-(cutZ β / 2) + -((etaCoord P x - cutZ β) / 20)) ≤
            Real.exp (-((1 / 100 : ℝ) * (etaCoord P x - 21))) := by
          apply Real.exp_le_exp.mpr
          have hpos : 0 ≤ etaCoord P x - cutZ β := by nlinarith only [hPx_eq, hP0, hxR]
          have hZ0 : 0 ≤ cutZ β := by linarith only [F.Z_ge]
          linarith only [hpos, hZ0]
        have hm := mul_le_mul_of_nonneg_left hexp_le (by norm_num : (0 : ℝ) ≤ 6)
        have hpos := Real.exp_pos (-((1 / 100 : ℝ) * (etaCoord P x - 21)))
        linarith only [hm, hpos]
  · intro x hx2
    have hx0 : 0 ≤ x := by linarith only [hx2]
    have hfx_eq : profF ν β x = asmF canonK canonK' β ν (mZero canonK canonK' β ν) x := by
      unfold profF; rw [abs_of_nonneg hx0]
    have hEx_eq : profEvalE ν β x = Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) := by
      unfold profEvalE profW; rw [abs_of_nonneg hx0]
    rw [hfx_eq, hEx_eq]
    have hE_lo : P ^ 2 / (50 * x ^ 2) ≤
        Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) :=
      (F.hotE x (by linarith only [F.hR2, hx2])).1
    have hE_hi : Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) ≤
        6 * P ^ 2 / x ^ 2 :=
      (F.hotE x (by linarith only [F.hR2, hx2])).2
    have hrpow : (1 + x) ^ (-2 : ℝ) = ((1 + x) ^ 2)⁻¹ := by
      rw [Real.rpow_neg (by linarith only [hx2]), Real.rpow_two]
    rw [hrpow]
    refine ⟨?_, ?_, ?_⟩
    · have h1 : (1 / 800 : ℝ) * P ^ 2 * ((1 + x) ^ 2)⁻¹ ≤ P ^ 2 / (50 * x ^ 2) := by
        rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
        have hsq : x ^ 2 ≤ (1 + x) ^ 2 := by nlinarith only [hx2]
        nlinarith only [hsq, sq_nonneg P]
      exact h1.trans hE_lo
    · refine hE_hi.trans ?_
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq : (1 + x) ^ 2 ≤ 4 * x ^ 2 := by nlinarith only [hx2]
      nlinarith only [hsq, sq_nonneg P]
    · refine (hH3d x hx2).trans ?_
      rw [div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (inv_nonneg.mpr (by linarith only [hx2]))
      linarith only [hPs_half]

/-- **(H4) for the canonical constructed profile family** (fixed constant `Cf = 40000`,
for any `C : CutsData`, uniformly in `ν ∈ [1/2, 1]`). -/
theorem canon_profile_H4 (C : CutsData) :
    ∃ β₄ : ℝ, ∀ β ≥ β₄, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      let P := refP ν β
      let Z := C.K * Real.log P
      let xc := cutPoint (-C.K) P
      let E := profEvalE ν β
      ∀ x ∈ Icc 0 xc, E x ≤ 40000 * P ^ 2 * Real.exp (-Z) := by
  have hK1 : 10 ≤ C.K + 1 := by linarith only [cutsData_K_ge_thousand C]
  obtain ⟨Ct, hCt, βT, hT⟩ := ext_explicit_tails canonColdFamily (Kx := C.K + 1) hK1
  obtain ⟨KN, _, hFS⟩ := family_scale_data canonColdFamily (N := 1) one_pos
  obtain ⟨Cr, hCr, βR, hR⟩ := hFS (max KN (C.K + 1)) (le_max_left _ _)
  obtain ⟨βB, _, hB⟩ := canon_scale_bridge (Kc := C.K) (by linarith only [cutsData_K_ge_thousand C])
  -- Choose `A₂` large enough that `2 * Ct ≤ exp (a / 2)` and
  -- `(2 * Cr + 10^33 * (C.K + 2)) * a^6 ≤ exp (a / 2)` for `a ≥ A₂`
  set D4 : ℝ := 2 * Cr + 10 ^ 33 * (C.K + 2)
  have hD40 : 0 < D4 := by
    have hK0 : 0 < C.K + 2 := by linarith only [cutsData_K_ge_thousand C]
    positivity
  have hev : ∀ᶠ a : ℝ in atTop,
      max (2 * Ct) (D4 * a ^ 6) ≤ Real.exp (a / 2) := by
    have h1 : ∀ᶠ a : ℝ in atTop, 2 * Ct ≤ Real.exp (a / 2) := by
      have hlim : Tendsto (fun a : ℝ => Real.exp (a / 2)) atTop atTop :=
        Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
      exact hlim.eventually_ge_atTop (2 * Ct)
    have h2 : ∀ᶠ a : ℝ in atTop, D4 * a ^ 6 ≤ Real.exp (a / 2) := by
      have hlim := tendsto_pow_mul_exp_neg_atTop_nhds_zero 6
      have hlim2 : Tendsto (fun a : ℝ => (a / 2) ^ 6 * Real.exp (-(a / 2))) atTop (𝓝 0) :=
        hlim.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
      have hpos : (0 : ℝ) < 1 / (64 * D4) := by positivity
      filter_upwards [hlim2.eventually (Iio_mem_nhds hpos), eventually_ge_atTop (1 : ℝ)] with a ha _
      have hmul : 64 * D4 * ((a / 2) ^ 6 * Real.exp (-(a / 2))) ≤ 1 := by
        have hlt := mul_le_mul_of_nonneg_left ha.le (by positivity : (0 : ℝ) ≤ 64 * D4)
        have e : 64 * D4 * (1 / (64 * D4)) = 1 := by field_simp [hD40.ne']
        linarith only [hlt, e]
      have hlhs : D4 * a ^ 6 * Real.exp (-(a / 2)) =
          64 * D4 * ((a / 2) ^ 6 * Real.exp (-(a / 2))) := by ring
      rw [← hlhs, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at hmul
      exact hmul
    filter_upwards [h1, h2] with a h1a h2a
    exact max_le h1a h2a
  obtain ⟨A₂, hA₂⟩ := eventually_atTop.mp hev
  refine ⟨max (max βT βR) (max βB (Real.exp A₂)), fun β hβ ν hν => ?_⟩
  have hβT : βT ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hβR : βR ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hβB : βB ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
  have hβe : Real.exp A₂ ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ
  obtain ⟨hy, hy0, F, ξm, hξm, hmax, hPs0, hPs_half, hPs_two, hPs_err, hPs_tiny,
    ha50, hP8, _, hlogβ_le_a, _, hlogP_le, hlogPs_hi, _, _, _, _, hxc1, _⟩ := hB β hβB ν hν
  obtain ⟨ξ₁, hξ₁, hmax₁, htail, _, _⟩ := hT β hβT ν hν _ hy hy0
  obtain ⟨ξ₂, hξ₂, hmax₂, _, _, _, _, _, _, _, _, _, hrel, _, _, _, _⟩ := hR β hβR ν hν
  have hPeq1 := asmP_congr hξm hξ₁ hmax hmax₁
  have hPeq2 := asmP_congr hξm hξ₂ hmax hmax₂
  rw [← hPeq1] at htail
  rw [← hPeq2] at hrel
  set a := refA ν β
  set P := refP ν β
  set Ps := asmP canonK canonK' β ν (mZero canonK canonK' β ν) ξm
  have hP0 : 0 < P := by linarith only [hP8]
  have ha1 : 1 ≤ a := by linarith only [ha50]
  have hexp_le_P : Real.exp (a / 2) ≤ P := by
    have h1 : Real.sqrt a * Real.exp (a / 2) ≤ P := (Pstar_bounds ha1).1
    have hsq : 1 ≤ Real.sqrt a := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ha1
    exact (le_mul_of_one_le_left (Real.exp_pos _).le hsq).trans h1
  have ha_ge_A2 : A₂ ≤ a := by
    have h1 : A₂ ≤ Real.log β :=
      (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) hβe)).mpr hβe
    exact h1.trans hlogβ_le_a
  have hCt_le_Ps : Ct ≤ Ps := by
    have h1 : 2 * Ct ≤ P := (le_trans (le_max_left _ _) (hA₂ a ha_ge_A2)).trans hexp_le_P
    linarith only [h1, hPs_half]
  have hD4_le_P : D4 * a ^ 6 ≤ P :=
    (le_trans (le_max_right _ _) (hA₂ a ha_ge_A2)).trans hexp_le_P
  have hCr_le_Ps : Cr * a ^ 6 ≤ Ps := by
    have h1 : 2 * Cr * a ^ 6 ≤ D4 * a ^ 6 := by
      have ha6 : 0 ≤ a ^ 6 := by positivity
      have hK0 : 0 ≤ 10 ^ 33 * (C.K + 2) := by linarith only [cutsData_K_ge_thousand C]
      simp only [D4]; nlinarith only [ha6, hK0]
    linarith only [h1, hD4_le_P, hPs_half]
  have hP_lo_a4 : 10 ^ 33 * (C.K + 2) * a ^ 4 ≤ P := by
    have ha46 : a ^ 4 ≤ a ^ 6 := pow_le_pow_right₀ ha1 (by norm_num)
    have h1 : 10 ^ 33 * (C.K + 2) * a ^ 4 ≤ 10 ^ 33 * (C.K + 2) * a ^ 6 :=
      mul_le_mul_of_nonneg_left ha46 (by linarith only [cutsData_K_ge_thousand C])
    have h2 : 10 ^ 33 * (C.K + 2) * a ^ 6 ≤ D4 * a ^ 6 := by
      have ha6 : 0 ≤ a ^ 6 := by positivity
      simp only [D4]; nlinarith only [ha6, hCr]
    exact h1.trans (h2.trans hD4_le_P)
  dsimp only
  intro x hx
  have hEx_eq : profEvalE ν β x = Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) := by
    unfold profEvalE profW; rw [abs_of_nonneg hx.1]
  rw [hEx_eq]
  rcases le_or_gt x (cutPoint (-(C.K + 1)) Ps) with hle | hgt
  · -- Case 1: `x ≤ cutPoint (-(C.K + 1)) Ps`, apply `ext_explicit_tails`
    have hx_s : x ∈ Icc 0 (1 + (-((C.K + 1) * Real.log Ps) - innerC0) / Ps) := by
      refine ⟨hx.1, hle.trans (le_of_eq ?_)⟩
      unfold cutPoint; ring
    have hE_tail := htail x hx_s
    -- Bound `Ct * Ps^(2 - (C.K + 1)) ≤ 8 * P^2 * exp (-C.K * log P)`
    have hsplit : Ps ^ (2 - (C.K + 1)) = Ps⁻¹ * Ps ^ 2 * Ps ^ (-C.K) := by
      have e1 : (2 - (C.K + 1) : ℝ) = (-1 : ℝ) + (2 : ℝ) + (-C.K) := by ring
      rw [e1, Real.rpow_add hPs0, Real.rpow_add hPs0, Real.rpow_neg_one, Real.rpow_two]
    rw [hsplit] at hE_tail
    have hCt_inv : Ct * Ps⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hPs0]; exact hCt_le_Ps
    have hPs_negK : Ps ^ (-C.K) ≤ 2 * Real.exp (-(C.K * Real.log P)) := by
      have hrat_lo : 1 - 1 / (8 * C.K) ≤ Ps / P := by linarith only [(abs_le.mp hPs_tiny).1]
      have hP_div_Ps : P / Ps ≤ 1 + 1 / (4 * C.K) := by
        rw [div_le_iff₀ hPs0]
        have h1 : (1 - 1 / (8 * C.K)) * P ≤ Ps := (le_div_iff₀ hP0).mp hrat_lo
        have hK0 : (0 : ℝ) < C.K := by linarith only [cutsData_K_ge_thousand C]
        have h2 : (1 + 1 / (4 * C.K)) * (1 - 1 / (8 * C.K)) =
            1 + 1 / (8 * C.K) - 1 / (32 * C.K ^ 2) := by field_simp [hK0.ne']; ring
        have h3 : 1 ≤ (1 + 1 / (4 * C.K)) * (1 - 1 / (8 * C.K)) := by
          rw [h2]
          have hsub : 1 / (32 * C.K ^ 2) ≤ 1 / (8 * C.K) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith only [cutsData_K_ge_thousand C]
          linarith only [hsub]
        have hm := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 + 1 / (4 * C.K))
        nlinarith only [hm, h3, hP0]
      have hpow_le : (P / Ps) ^ C.K ≤ 2 := by
        have hK0 : (0 : ℝ) < C.K := by linarith only [cutsData_K_ge_thousand C]
        have h1 : (P / Ps) ^ C.K ≤ (1 + 1 / (4 * C.K)) ^ C.K :=
          Real.rpow_le_rpow (by positivity) hP_div_Ps hK0.le
        have h2 : (1 + 1 / (4 * C.K)) ^ C.K ≤ Real.exp (1 / 4) := by
          rw [Real.rpow_def_of_pos (by positivity)]
          apply Real.exp_le_exp.mpr
          have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (4 * C.K))
          have hm := mul_le_mul_of_nonneg_right hlog hK0.le
          have e : (1 + 1 / (4 * C.K) - 1) * C.K = 1 / 4 := by field_simp [hK0.ne']; ring
          linarith only [hm, e]
        have h3 : Real.exp (1 / 4 : ℝ) ≤ 2 := by
          have h4 := Real.exp_le_exp.mpr (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)
          have h5 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
            have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
              rw [← Real.exp_nat_mul]; norm_num
            have he := Real.exp_one_lt_d9
            nlinarith only [hsq, he, Real.exp_pos (1 / 2 : ℝ)]
          exact h4.trans h5
        exact h1.trans (h2.trans h3)
      have heq : Ps ^ (-C.K) = (P / Ps) ^ C.K * Real.exp (-(C.K * Real.log P)) := by
        rw [Real.div_rpow hP0.le hPs0.le, Real.rpow_neg hPs0.le,
          Real.rpow_def_of_pos hP0, Real.exp_neg]
        field_simp [(Real.exp_pos _).ne', (Real.rpow_pos_of_pos hPs0 C.K).ne']
      rw [heq]
      exact mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
    have hPs2 : Ps ^ 2 ≤ 4 * P ^ 2 := by nlinarith only [hPs0, hPs_two]
    refine hE_tail.trans ?_
    have hstep1 : Ct * (Ps⁻¹ * Ps ^ 2 * Ps ^ (-C.K)) = (Ct * Ps⁻¹) * Ps ^ 2 * Ps ^ (-C.K) := by ring
    rw [hstep1]
    have hstep2 : (Ct * Ps⁻¹) * Ps ^ 2 ≤ 4 * P ^ 2 := by
      have hm := mul_le_mul hCt_inv hPs2 (by positivity) zero_le_one
      linarith only [hm]
    have hstep3 : (Ct * Ps⁻¹) * Ps ^ 2 * Ps ^ (-C.K) ≤ 4 * P ^ 2 * (2 * Real.exp (-(C.K * Real.log P))) :=
      mul_le_mul hstep2 hPs_negK (Real.rpow_nonneg hPs0.le _) (by positivity)
    have he0 := Real.exp_pos (-(C.K * Real.log P))
    nlinarith only [hstep3, sq_nonneg P, he0]
  · -- Case 2: `cutPoint (-(C.K + 1)) Ps < x ≤ cutPoint (-C.K) P`
    set η := etaCoord P x
    set ηs := etaCoord Ps x
    have hx1 : x ≤ 1 := hx.2.trans hxc1
    have hη_le : η ≤ -(C.K * Real.log P) := by
      have h1 := hx.2
      unfold cutPoint at h1
      have h2 := (le_div_iff₀ hP0).mp (by linarith only [h1] : x - 1 ≤ (-C.K * Real.log P - innerC0) / P)
      unfold η etaCoord; linarith only [h2]
    have hηs_gt : -((C.K + 1) * Real.log Ps) < ηs := by
      unfold cutPoint at hgt
      have h2 := (div_lt_iff₀ hPs0).mp (by linarith only [hgt] : (-(C.K + 1) * Real.log Ps - innerC0) / Ps < x - 1)
      unfold ηs etaCoord; linarith only [h2]
    have hηs_le1 : ηs ≤ 1 := by
      unfold ηs etaCoord
      have h1 : Ps * (x - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hPs0.le (by linarith only [hx1])
      linarith only [h1, innerC0_bounds.2]
    have hlogPs_ge : (1 : ℝ) ≤ Real.log Ps := by
      have h1 : Real.exp 1 ≤ Ps := by
        have hP2 : (2 : ℝ) * Real.exp 1 ≤ P := by
          have := Real.exp_one_lt_d9; linarith only [hP8, this]
        linarith only [hP2, hPs_half]
      exact (Real.le_log_iff_exp_le hPs0).mpr h1
    have hηs_abs : |ηs| ≤ (C.K + 1) * Real.log Ps := by
      rw [abs_le]
      exact ⟨by linarith only [hηs_gt], by nlinarith only [hηs_le1, hlogPs_ge, cutsData_K_ge_thousand C]⟩
    -- Prove `|ηs - η| ≤ 1` directly from `|ηs| ≤ (C.K + 1) log Ps` and `hPs_err`
    have hdiff_le1 : |ηs - η| ≤ 1 := by
      have heq : ηs - η = (Ps / P - 1) * (P / Ps) * (ηs - innerC0) := by
        unfold ηs η etaCoord; field_simp [hP0.ne', hPs0.ne']; ring
      rw [heq, abs_mul, abs_mul]
      have hP_div : |P / Ps| ≤ 2 := by
        rw [abs_of_pos (div_pos hP0 hPs0), div_le_iff₀ hPs0]
        linarith only [hPs_half]
      have hηs_sub : |ηs - innerC0| ≤ 2 * (C.K + 2) * a := by
        have ht := abs_sub ηs innerC0
        have hc := abs_innerC0_le_two
        have hlog : Real.log Ps ≤ a + 3 := by linarith only [hlogPs_hi, hlogP_le]
        have h1 : (C.K + 1) * Real.log Ps ≤ (C.K + 1) * (a + 3) :=
          mul_le_mul_of_nonneg_left hlog (by linarith only [cutsData_K_ge_thousand C])
        nlinarith only [ht, hc, hηs_abs, h1, ha50, cutsData_K_ge_thousand C]
      have hprod1 : |Ps / P - 1| * |P / Ps| ≤ 4 * 10 ^ 30 * a ^ 3 / P := by
        have hm := mul_le_mul hPs_err hP_div (abs_nonneg _) (by positivity)
        have he : 2 * 10 ^ 30 * a ^ 3 / P * 2 = 4 * 10 ^ 30 * a ^ 3 / P := by ring
        linarith only [hm, he]
      have hprod2 := mul_le_mul hprod1 hηs_sub (abs_nonneg _) (by positivity)
      refine hprod2.trans ?_
      rw [div_mul_eq_mul_div, div_le_one hP0]
      have ha4_nn : 0 ≤ a ^ 4 := by positivity
      have hmul_eq : 4 * 10 ^ 30 * a ^ 3 * (2 * (C.K + 2) * a) = 8 * 10 ^ 30 * (C.K + 2) * a ^ 4 := by ring
      nlinarith only [hP_lo_a4, hmul_eq, ha4_nn, cutsData_K_ge_thousand C]
    have hηs_upper : ηs ≤ -(C.K * Real.log P) + 1 := by
      have h1 := (abs_le.mp hdiff_le1).2
      linarith only [h1, hη_le]
    have hηs_nonpos : ηs ≤ 0 := by
      have hlogP1 : 1 ≤ Real.log P := by
        have := Real.exp_one_lt_d9
        exact (Real.le_log_iff_exp_le hP0).mpr (by linarith only [hP8, this])
      nlinarith only [hηs_upper, hlogP1, cutsData_K_ge_thousand C]
    have hrel_x : |momQ canonK canonK' β ν (mZero canonK canonK' β ν) Ps ηs / innerQ ηs - 1| ≤
        Cr * a ^ 6 / Ps :=
      (hrel ηs (hηs_abs.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (by linarith only [hlogPs_ge])))).1
    have hxs : 1 + (ηs - innerC0) / Ps = x := by
      unfold ηs etaCoord; field_simp [hPs0.ne']; ring
    have hmomQ_eq : momQ canonK canonK' β ν (mZero canonK canonK' β ν) Ps ηs =
        Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) / (ν * Ps ^ 2) := by
      unfold momQ; rw [hxs]
    rw [hmomQ_eq] at hrel_x
    have hq_le : Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) / (ν * Ps ^ 2) ≤
        2 * innerQ ηs := by
      have h1 : Cr * a ^ 6 / Ps ≤ 1 := (div_le_one hPs0).mpr hCr_le_Ps
      have h2 : Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) / (ν * Ps ^ 2) /
          innerQ ηs ≤ 2 := by linarith only [(abs_le.mp hrel_x).2, h1]
      exact (div_le_iff₀ (by unfold innerQ; positivity)).mp h2
    have h2q : 2 * innerQ ηs = Real.exp (-innerTheta ηs) := by unfold innerQ; ring
    rw [h2q] at hq_le
    have hν0 : 0 < ν := by linarith only [hν.1]
    have hE_le : Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) ≤
        ν * Ps ^ 2 * Real.exp (-innerTheta ηs) := by
      have h := (div_le_iff₀ (by positivity : 0 < ν * Ps ^ 2)).mp hq_le
      linarith only [h]
    have hinner : Real.exp (-innerTheta ηs) ≤ Real.exp (-innerC0) * Real.exp ηs :=
      exp_neg_innerTheta_le hηs_nonpos
    have hconst : Real.exp (-innerC0) * Real.exp 1 ≤ 25 := by
      have h1 : Real.exp (-innerC0) * Real.exp 1 = Real.exp (1 - innerC0) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h1]
      have h2 : Real.exp (1 - innerC0) ≤ Real.exp 3 :=
        Real.exp_le_exp.mpr (by linarith only [innerC0_bounds.1])
      have h3 : Real.exp (3 : ℝ) = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      have h4 : Real.exp 1 ^ 3 ≤ (2.8 : ℝ) ^ 3 :=
        pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith only [Real.exp_one_lt_d9]) 3
      calc Real.exp (1 - innerC0) ≤ Real.exp 3 := h2
        _ = Real.exp 1 ^ 3 := h3
        _ ≤ (2.8 : ℝ) ^ 3 := h4
        _ ≤ 25 := by norm_num
    have hexp_ηs : Real.exp (-innerTheta ηs) ≤ 25 * Real.exp (-(C.K * Real.log P)) := by
      refine hinner.trans ?_
      have h1 : Real.exp ηs ≤ Real.exp 1 * Real.exp (-(C.K * Real.log P)) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith only [hηs_upper])
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-innerC0)).le
      have h3 : Real.exp (-innerC0) * (Real.exp 1 * Real.exp (-(C.K * Real.log P))) =
          (Real.exp (-innerC0) * Real.exp 1) * Real.exp (-(C.K * Real.log P)) := by ring
      rw [h3] at h2
      exact h2.trans (mul_le_mul_of_nonneg_right hconst (Real.exp_pos _).le)
    refine hE_le.trans ?_
    have hνPs2 : ν * Ps ^ 2 ≤ 4 * P ^ 2 := by
      have hPs2 : Ps ^ 2 ≤ 4 * P ^ 2 := by nlinarith only [hPs0, hPs_two]
      nlinarith only [hν.2, hPs2, sq_nonneg Ps]
    have hm := mul_le_mul hνPs2 hexp_ηs (Real.exp_pos _).le (by positivity)
    have he0 := Real.exp_pos (-(C.K * Real.log P))
    nlinarith only [hm, sq_nonneg P, he0]

private lemma profile_H5_aux {Kc : ℝ} (hK : 0 < Kc) :
    ∃ C : ℝ, 0 < C ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      ∀ y ∈ (matchData canonK canonK' β ν).box, (matchData canonK canonK' β ν).Gt y = 0 →
      ∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW canonK canonK' β ν y ξ ≤ asmW canonK canonK' β ν y ξm) ∧
        ∀ η, |η| ≤ Kc * Real.log (asmP canonK canonK' β ν y ξm) →
          |-((1 + (η - innerC0) / asmP canonK canonK' β ν y ξm) *
                asmF' canonK canonK' β ν y (1 + (η - innerC0) / asmP canonK canonK' β ν y ξm)) /
              asmP canonK canonK' β ν y ξm - thw η| +
            |(-((1 + (η - innerC0) / asmP canonK canonK' β ν y ξm) *
                asmW' canonK canonK' β ν y (1 + (η - innerC0) / asmP canonK canonK' β ν y ξm)) - 2) /
              asmP canonK canonK' β ν y ξm + thw η| ≤
          2 * (Kc * (y.2.2.2.1 + 2) + 2 + 1) * (1 + C * y.2.2.2.1 ^ 6) /
            asmP canonK canonK' β ν y ξm := by
  obtain ⟨C, hC, β₁, hR⟩ := ext_relative canonColdFamily hK
  obtain ⟨β₂, hS⟩ := asm_scale canonColdFamily
  refine ⟨C, hC, max β₁ β₂, fun β hβ ν hν y hy hG => ?_⟩
  obtain ⟨ξm, hξm, hmax, hrel⟩ := hR β (le_trans (le_max_left _ _) hβ) ν hν y hy hG
  obtain ⟨F, ξm', hξm', hmax', hP0, hPr⟩ := hS β (le_trans (le_max_right _ _) hβ) ν hν y hy hG
  have hPP : asmP canonK canonK' β ν y ξm = asmP canonK canonK' β ν y ξm' :=
    asmP_congr hξm hξm' hmax hmax'
  rw [← hPP] at hP0 hPr
  refine ⟨ξm, hξm, hmax, fun η hη => ?_⟩
  obtain ⟨h1, h2⟩ := hrel η hη
  set P := asmP canonK canonK' β ν y ξm
  set x := 1 + (η - innerC0) / P
  set a := y.2.2.2.1
  have ha1 : 1 ≤ a := by linarith only [F.ha]
  have hc := innerC0_bounds
  have hPb := F.Pb_pos
  obtain ⟨_, hε1⟩ := F.eps_tiny
  have hP2 : P ≤ 2 * Pstar a := by
    have h := (abs_le.mp hPr).2
    have h3 : P / Pstar a ≤ 2 := by linarith only [h, hε1]
    rwa [div_le_iff₀ hPb] at h3
  have hlogP : Real.log P ≤ a + 2 := by
    have h1' := (log_Pstar ha1).2
    have h2' := Real.log_le_sub_one_of_pos (by linarith only [ha1] : (0 : ℝ) < a)
    have h3 : Real.log P ≤ Real.log (2 * Pstar a) := Real.log_le_log hP0 hP2
    rw [Real.log_mul (by norm_num) hPb.ne'] at h3
    have h4 := Real.log_two_lt_d9
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      have e : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [e, Real.log_pow]; norm_num
    linarith only [h1', h2', h3, h4, hlog4]
  have hP1 : 1 ≤ P := by
    have h := (abs_le.mp hPr).1
    have h3 : 1 / 2 ≤ P / Pstar a := by linarith only [h, hε1]
    rw [le_div_iff₀ hPb] at h3
    linarith only [h3, F.hPb]
  set D := Kc * (a + 2) + 2
  have hx1 : |x - 1| ≤ D / P := by
    have e : x - 1 = (η - innerC0) / P := by simp only [x]; ring
    rw [e, abs_div, abs_of_pos hP0]
    apply div_le_div_of_nonneg_right _ hP0.le
    have h3 := abs_sub η innerC0
    have h4 : |innerC0| ≤ 2 := abs_innerC0_le_two
    have h5 : Kc * Real.log P ≤ Kc * (a + 2) := mul_le_mul_of_nonneg_left hlogP hK.le
    linarith only [h3, h4, h5, hη]
  have hth := thw_pos η
  have hth1 := thw_le_one η
  set δ₁ := asmF' canonK canonK' β ν y x / P / -thw η - 1
  set δ₂ := asmW' canonK canonK' β ν y x / P - thw η
  have hδ1 : |δ₁| ≤ C * a ^ 6 / P := by
    have ha' := abs_nonneg (momQ canonK canonK' β ν y P η / innerQ η - 1)
    have hb' := abs_nonneg (momF canonK canonK' β ν y P η / innerTheta η - 1)
    linarith only [h1, ha', hb']
  have hδ2 : |δ₂| ≤ C * a ^ 6 / P := by
    have ha' := abs_nonneg (asmF' canonK canonK' β ν y x / (P * asmF canonK canonK' β ν y x) +
      thw η / innerTheta η)
    linarith only [h2, ha']
  have hq : asmF' canonK canonK' β ν y x / P / -thw η * -thw η = asmF' canonK canonK' β ν y x / P :=
    div_mul_cancel₀ _ (neg_ne_zero.mpr hth.ne')
  have hf' : asmF' canonK canonK' β ν y x / P = -thw η * (1 + δ₁) := by
    simp only [δ₁]; linarith only [hq]
  have hw' : asmW' canonK canonK' β ν y x / P = thw η + δ₂ := by simp only [δ₂]; ring
  have hu : -(x * asmF' canonK canonK' β ν y x) / P - thw η = thw η * ((x - 1) + x * δ₁) := by
    have e : -(x * asmF' canonK canonK' β ν y x) / P = -x * (asmF' canonK canonK' β ν y x / P) := by ring
    rw [e, hf']; ring
  have hv : (-(x * asmW' canonK canonK' β ν y x) - 2) / P + thw η =
      -(thw η * (x - 1)) - x * δ₂ - 2 / P := by
    have e : (-(x * asmW' canonK canonK' β ν y x) - 2) / P =
        -x * (asmW' canonK canonK' β ν y x / P) - 2 / P := by ring
    rw [e, hw']; ring
  have hxabs : |x| ≤ 1 + |x - 1| := by
    have := abs_add_le (x - 1) 1
    rw [sub_add_cancel, abs_one] at this; linarith only [this]
  have hcross : |x - 1| * |δ₁| ≤ D / P * (C * a ^ 6) :=
    mul_le_mul hx1 (hδ1.trans (div_le_self (by positivity) hP1)) (abs_nonneg _) (by positivity)
  have hcross2 : |x - 1| * |δ₂| ≤ D / P * (C * a ^ 6) :=
    mul_le_mul hx1 (hδ2.trans (div_le_self (by positivity) hP1)) (abs_nonneg _) (by positivity)
  have hbu : |-(x * asmF' canonK canonK' β ν y x) / P - thw η| ≤
      D / P + C * a ^ 6 / P + D / P * (C * a ^ 6) := by
    rw [hu, abs_mul, abs_of_pos hth]
    have h3 : |(x - 1) + x * δ₁| ≤ |x - 1| + |x| * |δ₁| := by
      rw [← abs_mul]; exact abs_add_le _ _
    have h4 : |x| * |δ₁| ≤ |δ₁| + |x - 1| * |δ₁| := by
      have := mul_le_mul_of_nonneg_right hxabs (abs_nonneg δ₁); linarith only [this]
    have h5 : |(x - 1) + x * δ₁| ≤ D / P + C * a ^ 6 / P + D / P * (C * a ^ 6) := by
      linarith only [h3, h4, hx1, hδ1, hcross]
    have h6 := mul_le_mul_of_nonneg_right hth1 (abs_nonneg ((x - 1) + x * δ₁))
    linarith only [h5, h6]
  have hbv : |(-(x * asmW' canonK canonK' β ν y x) - 2) / P + thw η| ≤
      D / P + C * a ^ 6 / P + D / P * (C * a ^ 6) + 2 / P := by
    rw [hv]
    have h3 := abs_sub (-(thw η * (x - 1)) - x * δ₂) (2 / P)
    have h4 := abs_sub (-(thw η * (x - 1))) (x * δ₂)
    have h5 : |-(thw η * (x - 1))| ≤ D / P := by
      rw [abs_neg, abs_mul, abs_of_pos hth]
      have := mul_le_mul_of_nonneg_right hth1 (abs_nonneg (x - 1))
      linarith only [this, hx1]
    have h6 : |x * δ₂| ≤ C * a ^ 6 / P + D / P * (C * a ^ 6) := by
      rw [abs_mul]
      have := mul_le_mul_of_nonneg_right hxabs (abs_nonneg δ₂)
      linarith only [this, hδ2, hcross2]
    have h7 : |2 / P| = 2 / P := abs_of_pos (by positivity)
    linarith only [h3, h4, h5, h6, h7]
  have htot : D / P + C * a ^ 6 / P + D / P * (C * a ^ 6) +
      (D / P + C * a ^ 6 / P + D / P * (C * a ^ 6) + 2 / P) =
      2 * (D + 1) * (1 + C * a ^ 6) / P := by ring
  linarith only [hbu, hbv, htot]

/-- **(H5) for the canonical constructed profile family** (for any `C : CutsData`,
uniformly in `ν ∈ [1/2, 1]`). -/
theorem canon_profile_H5 (C : CutsData) :
    ∃ (N5 : PosPoly) (β₅ : ℝ), ∀ β ≥ β₅, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      let a := refA ν β
      let P := refP ν β
      let Z := C.K * Real.log P
      ∀ x ≥ 0, |etaCoord P x| ≤ Z →
        |refFaU ν β x / P - (-(deriv innerTheta (etaCoord P x)))| +
          |refFaV ν β x / P - deriv innerTheta (etaCoord P x)| ≤ N5.eval a / P := by
  have hCK0 : 0 < C.K := by linarith only [cutsData_K_ge_thousand C]
  have hK1 : 0 < C.K + 1 := by linarith only [hCK0]
  obtain ⟨C₅, hC₅, βH5, hH5⟩ := profile_H5_aux hK1
  obtain ⟨βB, _, hB⟩ := canon_scale_bridge (Kc := C.K) (by linarith only [cutsData_K_ge_thousand C])
  -- Choose `A₃` so that `4 * ((C.K + 1) * (a + 2) + 3) * (1 + C₅ * a^6) ≤ exp (a / 2)` for `a ≥ A₃`
  have hev : ∀ᶠ a : ℝ in atTop,
      4 * ((C.K + 1) * (a + 2) + 3) * (1 + C₅ * a ^ 6) ≤ Real.exp (a / 2) := by
    set D : ℝ := 4 * (4 * (C.K + 1) + 3) * (1 + C₅)
    have hD0 : 0 < D := by positivity
    have hlim := tendsto_pow_mul_exp_neg_atTop_nhds_zero 7
    have hlim2 : Tendsto (fun a : ℝ => (a / 2) ^ 7 * Real.exp (-(a / 2))) atTop (𝓝 0) :=
      hlim.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    have hpos : (0 : ℝ) < 1 / (128 * D) := by positivity
    filter_upwards [hlim2.eventually (Iio_mem_nhds hpos), eventually_ge_atTop (1 : ℝ)] with a ha ha1
    have hmul : 128 * D * ((a / 2) ^ 7 * Real.exp (-(a / 2))) ≤ 1 := by
      have hlt := mul_le_mul_of_nonneg_left ha.le (by positivity : (0 : ℝ) ≤ 128 * D)
      have e : 128 * D * (1 / (128 * D)) = 1 := by field_simp [hD0.ne']
      linarith only [hlt, e]
    have hlhs : D * a ^ 7 * Real.exp (-(a / 2)) =
        128 * D * ((a / 2) ^ 7 * Real.exp (-(a / 2))) := by ring
    rw [← hlhs, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at hmul
    refine le_trans ?_ hmul
    have h1 : (C.K + 1) * (a + 2) + 3 ≤ (4 * (C.K + 1) + 3) * a := by
      nlinarith only [ha1, hCK0]
    have h2 : 1 + C₅ * a ^ 6 ≤ (1 + C₅) * a ^ 6 := by
      have : 1 ≤ a ^ 6 := one_le_pow₀ ha1
      nlinarith only [this, hC₅]
    have hm := mul_le_mul h1 h2 (by positivity) (by positivity)
    have hr : 4 * (((4 * (C.K + 1) + 3) * a) * ((1 + C₅) * a ^ 6)) = D * a ^ 7 := by
      simp only [D]; ring
    linarith only [hm, hr]
  obtain ⟨A₃, hA₃⟩ := eventually_atTop.mp hev
  set K_coef : ℝ := 4 * (3 * (C.K + 1) + 3) * (1 + C₅) + 12 * 10 ^ 30 * (1 + 3 * C.K) + 8 * 10 ^ 30
  set N5 : PosPoly := PosPoly.oneAddPow K_coef (by positivity) 7
  refine ⟨N5, max βH5 (max βB (Real.exp A₃)), fun β hβ ν hν => ?_⟩
  have hβH5 : βH5 ≤ β := le_trans (le_max_left _ _) hβ
  have hβB : βB ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
  have hβe : Real.exp A₃ ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ
  obtain ⟨hy, hy0, _, ξm, hξm, hmax, hPs0, hPs_half, _, hPs_err, _,
    ha50, hP8, _, hlogβ_le_a, _, hlogP_le, _, _, hstrip, _, _, _, _⟩ := hB β hβB ν hν
  obtain ⟨ξ₁, hξ₁, hmax₁, h5⟩ := hH5 β hβH5 ν hν _ hy hy0
  have hPeq := asmP_congr hξm hξ₁ hmax hmax₁
  rw [← hPeq] at h5
  set a := refA ν β
  set P := refP ν β
  set Ps := asmP canonK canonK' β ν (mZero canonK canonK' β ν) ξm
  have hP0 : 0 < P := by linarith only [hP8]
  have ha1 : 1 ≤ a := by linarith only [ha50]
  have hexp_le_P : Real.exp (a / 2) ≤ P := by
    have h1 : Real.sqrt a * Real.exp (a / 2) ≤ P := (Pstar_bounds ha1).1
    have hsq : 1 ≤ Real.sqrt a := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ha1
    exact (le_mul_of_one_le_left (Real.exp_pos _).le hsq).trans h1
  have ha_ge_A3 : A₃ ≤ a := by
    have h1 : A₃ ≤ Real.log β :=
      (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) hβe)).mpr hβe
    exact h1.trans hlogβ_le_a
  have herr_le1 : 2 * ((C.K + 1) * (a + 2) + 2 + 1) * (1 + C₅ * a ^ 6) / Ps ≤ 1 := by
    rw [div_le_one hPs0]
    have h1 : 4 * ((C.K + 1) * (a + 2) + 3) * (1 + C₅ * a ^ 6) ≤ P :=
      (hA₃ a ha_ge_A3).trans hexp_le_P
    linarith only [h1, hPs_half]
  dsimp only
  intro x hx0 hη
  obtain ⟨hdiff_bd, _, hηs_bd⟩ := hstrip x hx0 hη
  set η := etaCoord P x
  set ηs := etaCoord Ps x
  have hxs : 1 + (ηs - innerC0) / Ps = x := by
    unfold ηs etaCoord; field_simp [hPs0.ne']; ring
  have h5x : |-((1 + (ηs - innerC0) / Ps) * asmF' canonK canonK' β ν (mZero canonK canonK' β ν)
        (1 + (ηs - innerC0) / Ps)) / Ps - thw ηs| +
      |(-((1 + (ηs - innerC0) / Ps) * asmW' canonK canonK' β ν (mZero canonK canonK' β ν)
        (1 + (ηs - innerC0) / Ps)) - 2) / Ps + thw ηs| ≤
      2 * ((C.K + 1) * (a + 2) + 2 + 1) * (1 + C₅ * a ^ 6) / Ps := h5 ηs hηs_bd
  rw [hxs] at h5x
  have hFaU_eq : refFaU ν β x = -(x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x) := by
    unfold refFaU profF'; simp only [hx0, ↓reduceIte]
  have hFaV_eq : refFaV ν β x = -(x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x) - 2 := by
    unfold refFaV profW'; simp only [hx0, ↓reduceIte]
  rw [← hFaU_eq, ← hFaV_eq] at h5x
  rw [deriv_innerTheta_eq_neg_thw η, neg_neg, sub_neg_eq_add]
  have hFaU_le2 : |refFaU ν β x / Ps| ≤ 2 := by
    have ht : |refFaU ν β x / Ps| ≤ |refFaU ν β x / Ps - thw ηs| + |thw ηs| := by
      have := abs_add_le (refFaU ν β x / Ps - thw ηs) (thw ηs)
      simpa [sub_add_cancel] using this
    have hth : |thw ηs| ≤ 1 := by rw [abs_of_pos (thw_pos ηs)]; exact thw_le_one ηs
    linarith only [ht, hth, h5x, herr_le1, abs_nonneg (refFaV ν β x / Ps + thw ηs)]
  have hFaV_le2 : |refFaV ν β x / Ps| ≤ 2 := by
    have ht : |refFaV ν β x / Ps| ≤ |refFaV ν β x / Ps + thw ηs| + |thw ηs| := by
      have := abs_add_le (refFaV ν β x / Ps + thw ηs) (-thw ηs)
      simpa [add_neg_cancel_right, abs_neg] using this
    have hth : |thw ηs| ≤ 1 := by rw [abs_of_pos (thw_pos ηs)]; exact thw_le_one ηs
    linarith only [ht, hth, h5x, herr_le1, abs_nonneg (refFaU ν β x / Ps - thw ηs)]
  have hU_shift : |refFaU ν β x / P - refFaU ν β x / Ps| ≤ 4 * 10 ^ 30 * a ^ 3 / P := by
    have heq : refFaU ν β x / P - refFaU ν β x / Ps = (Ps / P - 1) * (refFaU ν β x / Ps) := by
      field_simp [hP0.ne', hPs0.ne']
    rw [heq, abs_mul]
    have hm := mul_le_mul hPs_err hFaU_le2 (abs_nonneg _) (by positivity)
    have he : 2 * 10 ^ 30 * a ^ 3 / P * 2 = 4 * 10 ^ 30 * a ^ 3 / P := by ring
    linarith only [hm, he]
  have hV_shift : |refFaV ν β x / P - refFaV ν β x / Ps| ≤ 4 * 10 ^ 30 * a ^ 3 / P := by
    have heq : refFaV ν β x / P - refFaV ν β x / Ps = (Ps / P - 1) * (refFaV ν β x / Ps) := by
      field_simp [hP0.ne', hPs0.ne']
    rw [heq, abs_mul]
    have hm := mul_le_mul hPs_err hFaV_le2 (abs_nonneg _) (by positivity)
    have he : 2 * 10 ^ 30 * a ^ 3 / P * 2 = 4 * 10 ^ 30 * a ^ 3 / P := by ring
    linarith only [hm, he]
  have hth_diff : |thw ηs - thw η| ≤ 6 * 10 ^ 30 * a ^ 3 * (1 + |η|) / P :=
    (thw_lip ηs η).trans hdiff_bd
  have htriU : |refFaU ν β x / P - thw η| ≤
      |refFaU ν β x / P - refFaU ν β x / Ps| + |refFaU ν β x / Ps - thw ηs| + |thw ηs - thw η| := by
    have h1 := abs_add_le (refFaU ν β x / P - refFaU ν β x / Ps) (refFaU ν β x / Ps - thw ηs)
    have h2 := abs_add_le (refFaU ν β x / P - thw ηs) (thw ηs - thw η)
    have e1 : refFaU ν β x / P - refFaU ν β x / Ps + (refFaU ν β x / Ps - thw ηs) =
        refFaU ν β x / P - thw ηs := by ring
    have e2 : refFaU ν β x / P - thw ηs + (thw ηs - thw η) = refFaU ν β x / P - thw η := by ring
    rw [e1] at h1; rw [e2] at h2; linarith only [h1, h2]
  have htriV : |refFaV ν β x / P + thw η| ≤
      |refFaV ν β x / P - refFaV ν β x / Ps| + |refFaV ν β x / Ps + thw ηs| + |thw ηs - thw η| := by
    have h1 := abs_add_le (refFaV ν β x / P - refFaV ν β x / Ps) (refFaV ν β x / Ps + thw ηs)
    have h2 := abs_add_le (refFaV ν β x / P + thw ηs) (-(thw ηs - thw η))
    have e1 : refFaV ν β x / P - refFaV ν β x / Ps + (refFaV ν β x / Ps + thw ηs) =
        refFaV ν β x / P + thw ηs := by ring
    have e2 : refFaV ν β x / P + thw ηs + -(thw ηs - thw η) = refFaV ν β x / P + thw η := by ring
    rw [e1] at h1; rw [e2, abs_neg] at h2; linarith only [h1, h2]
  have h5_P : 2 * ((C.K + 1) * (a + 2) + 2 + 1) * (1 + C₅ * a ^ 6) / Ps ≤
      4 * ((C.K + 1) * (a + 2) + 3) * (1 + C₅ * a ^ 6) / P := by
    rw [div_le_div_iff₀ hPs0 hP0]
    have hnn : 0 ≤ 2 * ((C.K + 1) * (a + 2) + 3) * (1 + C₅ * a ^ 6) := by positivity
    nlinarith only [hPs_half, hnn]
  have h1η : 1 + |η| ≤ (1 + 3 * C.K) * (1 + a) := by
    have h1 : C.K * Real.log P ≤ C.K * (a + 2) :=
      mul_le_mul_of_nonneg_left hlogP_le hCK0.le
    nlinarith only [hη, h1, ha50, hCK0]
  have hsum_bd : |refFaU ν β x / P - thw η| + |refFaV ν β x / P + thw η| ≤
      (4 * ((C.K + 1) * (a + 2) + 3) * (1 + C₅ * a ^ 6) +
        12 * 10 ^ 30 * a ^ 3 * ((1 + 3 * C.K) * (1 + a)) + 8 * 10 ^ 30 * a ^ 3) / P := by
    have hth2 : 2 * |thw ηs - thw η| ≤ 12 * 10 ^ 30 * a ^ 3 * ((1 + 3 * C.K) * (1 + a)) / P := by
      have hm := mul_le_mul_of_nonneg_left h1η (by positivity : 0 ≤ 12 * 10 ^ 30 * a ^ 3)
      have hd := div_le_div_of_nonneg_right hm hP0.le
      have he : 2 * (6 * 10 ^ 30 * a ^ 3 * (1 + |η|) / P) = 12 * 10 ^ 30 * a ^ 3 * (1 + |η|) / P := by ring
      linarith only [hth_diff, hd, he]
    have hadd : (4 * ((C.K + 1) * (a + 2) + 3) * (1 + C₅ * a ^ 6) +
        12 * 10 ^ 30 * a ^ 3 * ((1 + 3 * C.K) * (1 + a)) + 8 * 10 ^ 30 * a ^ 3) / P =
        4 * ((C.K + 1) * (a + 2) + 3) * (1 + C₅ * a ^ 6) / P +
        12 * 10 ^ 30 * a ^ 3 * ((1 + 3 * C.K) * (1 + a)) / P +
        8 * 10 ^ 30 * a ^ 3 / P := by ring
    have h8 : 4 * 10 ^ 30 * a ^ 3 / P + 4 * 10 ^ 30 * a ^ 3 / P = 8 * 10 ^ 30 * a ^ 3 / P := by ring
    linarith only [htriU, htriV, hU_shift, hV_shift, h5x, h5_P, hth2, hadd, h8]
  refine hsum_bd.trans (div_le_div_of_nonneg_right ?_ hP0.le)
  rw [PosPoly.eval_oneAddPow]
  have hA : 4 * ((C.K + 1) * (a + 2) + 3) * (1 + C₅ * a ^ 6) ≤
      4 * (3 * (C.K + 1) + 3) * (1 + C₅) * (1 + a) ^ 7 := by
    have h1 : (C.K + 1) * (a + 2) + 3 ≤ (3 * (C.K + 1) + 3) * (1 + a) := by
      nlinarith only [ha50, hCK0]
    have h2 : 1 + C₅ * a ^ 6 ≤ (1 + C₅) * (1 + a) ^ 6 := by
      have ha6 : a ^ 6 ≤ (1 + a) ^ 6 := pow_le_pow_left₀ (by linarith only [ha50]) (by linarith) 6
      have h16 : (1 : ℝ) ≤ (1 + a) ^ 6 := one_le_pow₀ (by linarith only [ha50])
      nlinarith only [ha6, h16, hC₅]
    have hm := mul_le_mul h1 h2 (by positivity) (by positivity)
    have hr : 4 * (((3 * (C.K + 1) + 3) * (1 + a)) * ((1 + C₅) * (1 + a) ^ 6)) =
        4 * (3 * (C.K + 1) + 3) * (1 + C₅) * (1 + a) ^ 7 := by ring
    linarith only [hm, hr]
  have hB' : 12 * 10 ^ 30 * a ^ 3 * ((1 + 3 * C.K) * (1 + a)) ≤
      12 * 10 ^ 30 * (1 + 3 * C.K) * (1 + a) ^ 7 := by
    have h1 : a ^ 3 * (1 + a) ≤ (1 + a) ^ 7 := by
      have h2 : a ^ 3 ≤ (1 + a) ^ 3 := pow_le_pow_left₀ (by linarith only [ha50]) (by linarith) 3
      have h3 : (1 + a) ^ 4 ≤ (1 + a) ^ 7 := pow_le_pow_right₀ (by linarith only [ha50]) (by norm_num)
      have h4 : a ^ 3 * (1 + a) ≤ (1 + a) ^ 3 * (1 + a) :=
        mul_le_mul_of_nonneg_right h2 (by linarith only [ha50])
      have e : (1 + a) ^ 3 * (1 + a) = (1 + a) ^ 4 := by ring
      linarith only [h4, e, h3]
    have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 12 * 10 ^ 30 * (1 + 3 * C.K))
    linarith only [hm]
  have hC' : 8 * 10 ^ 30 * a ^ 3 ≤ 8 * 10 ^ 30 * (1 + a) ^ 7 := by
    have h1 : a ^ 3 ≤ (1 + a) ^ 3 := pow_le_pow_left₀ (by linarith only [ha50]) (by linarith) 3
    have h2 : (1 + a) ^ 3 ≤ (1 + a) ^ 7 := pow_le_pow_right₀ (by linarith only [ha50]) (by norm_num)
    have hm := mul_le_mul_of_nonneg_left (h1.trans h2) (by norm_num : (0 : ℝ) ≤ 8 * 10 ^ 30)
    linarith only [hm]
  simp only [K_coef]
  linarith only [hA, hB', hC']

/-- **(H6) for the canonical constructed profile family** (for any `C : CutsData`,
uniformly in `ν ∈ [1/2, 1]`). -/
theorem canon_profile_H6 (C : CutsData) :
    ∃ (N6 : PosPoly) (β₆ : ℝ), ∀ β ≥ β₆, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      let a := refA ν β
      let P := refP ν β
      let Z := C.K * Real.log P
      let xc := cutPoint (-C.K) P
      let E := profEvalE ν β
      (∀ x ≥ 0, |etaCoord P x| ≤ Z → |refSdotV ν β x| ≤ N6.eval a) ∧
      (∀ x ≥ 2, |refSdotV ν β x| ≤ 40000) ∧
      (∀ x ∈ Icc 0 xc, |refDot (fun β' => profEvalE ν β' x) β| ≤ 40000 * P * E x) := by
  have hCK0 : 0 < C.K := by linarith only [cutsData_K_ge_thousand C]
  obtain ⟨βH6, hH6⟩ := profile_H6 canonColdFamily
  obtain ⟨βB, _, hB⟩ := canon_scale_bridge (Kc := C.K) (by linarith only [cutsData_K_ge_thousand C])
  set N6 : PosPoly := PosPoly.oneAddPow (10400 * (1 + 2 * C.K)) (by positivity) 1
  refine ⟨N6, max βH6 βB, fun β hβ ν hν => ?_⟩
  have hβH6 : βH6 ≤ β := le_trans (le_max_left _ _) hβ
  have hβB : βB ≤ β := le_trans (le_max_right _ _) hβ
  obtain ⟨_, _, F, _, _, _, _, _, _, _, _, ha50, _, _, _, _, hlogP_le, _, _, _, _, _, hxc1, _⟩ :=
    hB β hβB ν hν
  set a := refA ν β
  set P := refP ν β
  have hν0 : 0 < ν := by linarith only [hν.1]
  have hN6_eval : N6.eval a = 10400 * (1 + 2 * C.K) * (1 + a) ^ 1 :=
    PosPoly.eval_oneAddPow _ _ 1 a
  refine ⟨?_, ?_, ?_⟩
  · intro x hx0 hη
    obtain ⟨wd, _, rd, hwd, _, _, hstrip6, _, _, _⟩ := hH6 β hβH6 ν hν x hx0
    have hfun : (fun β' => profW ν β' x) = fun β' => asmW canonK canonK' β' ν (mZero canonK canonK' β' ν) x := by
      funext β'; unfold profW; rw [abs_of_nonneg hx0]
    have hsdot : refSdotV ν β x = β * wd := by
      unfold refSdotV refDot; rw [hfun, hwd.deriv]
    rw [hsdot]
    have hY : |innerC0 + P * (x - 1)| ≤ C.K * (a + 2) :=
      hη.trans (mul_le_mul_of_nonneg_left hlogP_le hCK0.le)
    have hb := hstrip6 (C.K * (a + 2)) hY
    set r := 1 / ν * Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) *
        asmF canonK canonK' β ν (mZero canonK canonK' β ν) x
    have hr0 : 0 < r := by
      have hf := F.fpos x hx0
      positivity
    have hle_r : |β * wd| * r ≤ 10400 * (1 + C.K * (a + 2)) * r := by
      linarith only [hb, abs_nonneg (β * rd)]
    have hle : |β * wd| ≤ 10400 * (1 + C.K * (a + 2)) := le_of_mul_le_mul_right hle_r hr0
    refine hle.trans ?_
    rw [hN6_eval, pow_one]
    nlinarith only [ha50, hCK0]
  · intro x hx2
    have hx0 : 0 ≤ x := by linarith only [hx2]
    obtain ⟨wd, _, _, hwd, _, _, _, hhot6, _, _⟩ := hH6 β hβH6 ν hν x hx0
    have hfun : (fun β' => profW ν β' x) = fun β' => asmW canonK canonK' β' ν (mZero canonK canonK' β' ν) x := by
      funext β'; unfold profW; rw [abs_of_nonneg hx0]
    have hsdot : refSdotV ν β x = β * wd := by
      unfold refSdotV refDot; rw [hfun, hwd.deriv]
    rw [hsdot]
    exact (hhot6 (by linarith only [hx2])).1.trans (by norm_num)
  · intro x hx
    obtain ⟨wd, _, _, hwd, _, _, _, _, hcold6, _⟩ := hH6 β hβH6 ν hν x hx.1
    have hfun : (fun β' => profEvalE ν β' x) =
        fun β' => Real.exp (asmW canonK canonK' β' ν (mZero canonK canonK' β' ν) x) := by
      funext β'; unfold profEvalE profW; rw [abs_of_nonneg hx.1]
    have hEd : HasDerivAt (fun β' => profEvalE ν β' x)
        (Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) * wd) β := by
      rw [hfun]; exact hwd.exp
    have hdot : refDot (fun β' => profEvalE ν β' x) β =
        β * (Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) * wd) := by
      unfold refDot; rw [hEd.deriv]
    rw [hdot]
    have hE_eq : profEvalE ν β x = Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) := by
      unfold profEvalE profW; rw [abs_of_nonneg hx.1]
    rw [hE_eq]
    have hb : |β * (Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) * wd)| ≤
        650 * P * Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) :=
      (hcold6 (hx.2.trans hxc1)).1
    refine hb.trans ?_
    have hP0 : 0 < P := F.Pb_pos
    have he0 := Real.exp_pos (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x)
    nlinarith only [hP0, he0]

/-- **(H7) for the canonical constructed profile family** (uniformly in `ν ∈ [1/2, 1]`). -/
theorem canon_profile_H7 :
    ∃ (N7 : PosPoly) (β₇ : ℝ), ∀ β ≥ β₇, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      let a := refA ν β
      let P := refP ν β
      x2Norm a (refFaU ν β) (refFaV ν β) + x2Norm a (refF0U ν β) (refF0V ν β) +
          x2Norm a (refSdotU ν β) (refSdotV ν β) ≤ N7.eval a * P ∧
      x2Norm a (dilOp (refFaU ν β)) (dilOp (refFaV ν β)) +
          x2Norm a (refFaDotU ν β) (refFaDotV ν β) ≤ N7.eval a * P ∧
      ∀ x ∈ Icc 0 3, |refFaDotU ν β x| + |refFaDotV ν β x| ≤ N7.eval a * P ^ 2 := by
  obtain ⟨CFa, hCFa, βFa, hFa⟩ := Fa_family canonColdFamily
  obtain ⟨CF0, hCF0, βF0, hF0⟩ := F0_family canonColdFamily
  obtain ⟨CWd, hCWd, βWd, hWd⟩ := Wdot_family canonColdFamily
  obtain ⟨CDFa, hCDFa, βDFa, hDFa⟩ := DFa_family canonColdFamily
  obtain ⟨CH7, hCH7, βH7, _, hH7⟩ := H7_family canonColdFamily
  obtain ⟨βB, _, hB⟩ := canon_scale_bridge (Kc := 10) (by norm_num)
  set Ctot : ℝ := CFa + 2 * CF0 + CWd + CDFa + CH7 + 1
  set N7 : PosPoly := PosPoly.oneAddPow Ctot (by positivity) 7
  refine ⟨N7, max (max (max βFa βF0) (max βWd βDFa)) (max βH7 βB), fun β hβ ν hν => ?_⟩
  have hm1 := le_max_left (max (max βFa βF0) (max βWd βDFa)) (max βH7 βB)
  have hm2 := le_max_right (max (max βFa βF0) (max βWd βDFa)) (max βH7 βB)
  have hβFa : βFa ≤ β := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm1) hβ
  have hβF0 : βF0 ≤ β := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm1) hβ
  have hβWd : βWd ≤ β := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm1) hβ
  have hβDFa : βDFa ≤ β := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm1) hβ
  have hβH7 : βH7 ≤ β := le_trans (le_trans (le_max_left _ _) hm2) hβ
  have hβB : βB ≤ β := le_trans (le_trans (le_max_right _ _) hm2) hβ
  obtain ⟨_, hFa_int, hFa_bd⟩ := hFa β hβFa ν hν
  obtain ⟨hF0_int1, hF0_int2, hF0_bd⟩ := hF0 β hβF0 ν hν
  obtain ⟨hWd_int, hWd_bd⟩ := hWd β hβWd ν hν
  obtain ⟨_, hDFa_bd⟩ := hDFa β hβDFa ν hν
  obtain ⟨hH7_pt, _, hH7_bd, _, _⟩ := hH7 β hβH7 ν hν
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ha50, hP8, _, _, _, _, _, _, _, _, _, _, _⟩ := hB β hβB ν hν
  set a := refA ν β
  set P := refP ν β
  have hP0 : 0 < P := by linarith only [hP8]
  have hP1 : 1 ≤ P := by linarith only [hP8]
  have ha1 : 1 ≤ a := by linarith only [ha50]
  have hN7_eval : N7.eval a = Ctot * (1 + a) ^ 7 := PosPoly.eval_oneAddPow Ctot _ 7 a
  -- Helper identities for `refFaDotU/V` on `x ≥ 0`
  have hFaDotU_eq : ∀ x ≥ 0, refFaDotU ν β x =
      -(x * (β * deriv (fun β' => asmF' canonK canonK' β' ν (mZero canonK canonK' β' ν) x) β)) := by
    intro x hx0
    unfold refFaDotU refDot
    have hfun : (fun β' => refFaU ν β' x) =
        fun β' => (-x) * asmF' canonK canonK' β' ν (mZero canonK canonK' β' ν) x := by
      funext β'; unfold refFaU profF'; simp only [hx0, ↓reduceIte]; ring
    rw [hfun, deriv_const_mul_field]; ring
  have hFaDotV_eq : ∀ x ≥ 0, refFaDotV ν β x =
      -(x * (β * deriv (fun β' => asmW' canonK canonK' β' ν (mZero canonK canonK' β' ν) x) β)) := by
    intro x hx0
    unfold refFaDotV refDot
    have hfun : (fun β' => refFaV ν β' x) =
        fun β' => (-x) * asmW' canonK canonK' β' ν (mZero canonK canonK' β' ν) x - 2 := by
      funext β'; unfold refFaV profW'; simp only [hx0, ↓reduceIte]; ring
    rw [hfun, deriv_sub_const, deriv_const_mul_field]; ring
  -- 1. `x2Norm a refFaU refFaV ≤ CFa * P`
  have hFa_x2 : x2Norm a (refFaU ν β) (refFaV ν β) ≤ CFa * P := by
    unfold x2Norm
    have heq : EqOn (fun x => (refFaU ν β x ^ 2 + refFaV ν β x ^ 2) * gw a x)
        (fun x => ((x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x) ^ 2 +
          (x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x + 2) ^ 2) * gw a x) (Ioi 0) := by
      intro x hx
      have hx0 : 0 ≤ x := le_of_lt (mem_Ioi.mp hx)
      simp only [refFaU, refFaV, profF', profW', hx0, ↓reduceIte]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi heq]
    exact hFa_bd
  -- 2. `x2Norm a refF0U refF0V + xNorm a refSdotU ≤ CF0 * (1 + a) * P`
  have hF0_x2 : x2Norm a (refF0U ν β) (refF0V ν β) + xNorm a (refSdotU ν β) ≤
      CF0 * (1 + a) * P := by
    unfold x2Norm xNorm
    have heq1 : EqOn (fun x => (refF0U ν β x ^ 2 + refF0V ν β x ^ 2) * gw a x)
        (fun x => asmF canonK canonK' β ν (mZero canonK canonK' β ν) x ^ 2 * gw a x) (Ioi 0) := by
      intro x hx
      have hx0 : 0 ≤ x := le_of_lt (mem_Ioi.mp hx)
      simp only [refF0U, refF0V, profF, abs_of_nonneg hx0]
      ring
    have heq2 : EqOn (fun x => refSdotU ν β x ^ 2 * gw a x)
        (fun x => (β * deriv (fun β' => asmF canonK canonK' β' ν (mZero canonK canonK' β' ν) x) β) ^ 2 *
          gw a x) (Ioi 0) := by
      intro x hx
      have hx0 : 0 ≤ x := le_of_lt (mem_Ioi.mp hx)
      have hfun : (fun β' => profF ν β' x) =
          fun β' => asmF canonK canonK' β' ν (mZero canonK canonK' β' ν) x := by
        funext β'; unfold profF; rw [abs_of_nonneg hx0]
      simp only [refSdotU, refDot, hfun]
    rw [setIntegral_congr_fun measurableSet_Ioi heq1, setIntegral_congr_fun measurableSet_Ioi heq2]
    exact hF0_bd
  -- 3. `x2Norm a refSdotU refSdotV ≤ xNorm a refSdotU + CWd * P`
  have hSdot_x2 : x2Norm a (refSdotU ν β) (refSdotV ν β) ≤
      xNorm a (refSdotU ν β) + CWd * P := by
    have heqU : EqOn (fun x => refSdotU ν β x ^ 2 * gw a x)
        (fun x => (β * deriv (fun β' => asmF canonK canonK' β' ν (mZero canonK canonK' β' ν) x) β) ^ 2 *
          gw a x) (Ioi 0) := by
      intro x hx
      have hx0 : 0 ≤ x := le_of_lt (mem_Ioi.mp hx)
      have hfun : (fun β' => profF ν β' x) =
          fun β' => asmF canonK canonK' β' ν (mZero canonK canonK' β' ν) x := by
        funext β'; unfold profF; rw [abs_of_nonneg hx0]
      simp only [refSdotU, refDot, hfun]
    have heqV : EqOn (fun x => refSdotV ν β x ^ 2 * gw a x)
        (fun x => (β * deriv (fun β' => asmW canonK canonK' β' ν (mZero canonK canonK' β' ν) x) β) ^ 2 *
          gw a x) (Ioi 0) := by
      intro x hx
      have hx0 : 0 ≤ x := le_of_lt (mem_Ioi.mp hx)
      have hfun : (fun β' => profW ν β' x) =
          fun β' => asmW canonK canonK' β' ν (mZero canonK canonK' β' ν) x := by
        funext β'; unfold profW; rw [abs_of_nonneg hx0]
      simp only [refSdotV, refDot, hfun]
    have hIU : IntegrableOn (fun x => refSdotU ν β x ^ 2 * gw a x) (Ioi 0) :=
      IntegrableOn.congr_fun hF0_int2 heqU.symm measurableSet_Ioi
    have hIV : IntegrableOn (fun x => refSdotV ν β x ^ 2 * gw a x) (Ioi 0) :=
      IntegrableOn.congr_fun hWd_int heqV.symm measurableSet_Ioi
    refine (x2Norm_le_add_xNorm hIU hIV).trans (add_le_add le_rfl ?_)
    unfold xNorm
    rw [setIntegral_congr_fun measurableSet_Ioi heqV]
    exact hWd_bd
  -- 4. `x2Norm a (dilOp refFaU) (dilOp refFaV) ≤ CDFa * a^7 * P`
  have hDFa_x2 : x2Norm a (dilOp (refFaU ν β)) (dilOp (refFaV ν β)) ≤ CDFa * a ^ 7 * P := by
    unfold x2Norm
    have heq : EqOn (fun x => (dilOp (refFaU ν β) x ^ 2 + dilOp (refFaV ν β) x ^ 2) * gw a x)
        (fun x => ((x * deriv (fun t => t * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) t) x) ^ 2 +
          (x * deriv (fun t => t * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) t + 2) x) ^ 2) *
            gw a x) (Ioi 0) := by
      intro x hx
      have hxpos : 0 < x := mem_Ioi.mp hx
      have hU_ev : refFaU ν β =ᶠ[𝓝 x]
          fun t => -(t * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) t) := by
        filter_upwards [Ioi_mem_nhds hxpos] with t ht
        have ht0 : 0 ≤ t := le_of_lt ht
        unfold refFaU profF'; simp only [ht0, ↓reduceIte]
      have hV_ev : refFaV ν β =ᶠ[𝓝 x]
          fun t => -(t * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) t + 2) := by
        filter_upwards [Ioi_mem_nhds hxpos] with t ht
        have ht0 : 0 ≤ t := le_of_lt ht
        unfold refFaV profW'; simp only [ht0, ↓reduceIte]; ring
      have hdU : deriv (refFaU ν β) x =
          -deriv (fun t => t * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) t) x := by
        rw [hU_ev.deriv_eq]; exact deriv.fun_neg
      have hdV : deriv (refFaV ν β) x =
          -deriv (fun t => t * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) t + 2) x := by
        rw [hV_ev.deriv_eq]; exact deriv.fun_neg
      simp only [dilOp, hdU, hdV]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi heq]
    exact hDFa_bd
  -- 5. `x2Norm a refFaDotU refFaDotV ≤ CH7 * a^7 * P`
  have hFaDot_x2 : x2Norm a (refFaDotU ν β) (refFaDotV ν β) ≤ CH7 * a ^ 7 * P := by
    unfold x2Norm
    have heq : EqOn (fun x => (refFaDotU ν β x ^ 2 + refFaDotV ν β x ^ 2) * gw a x)
        (fun x => ((x * (β * deriv (fun β' => asmF' canonK canonK' β' ν (mZero canonK canonK' β' ν) x) β)) ^ 2 +
          (x * (β * deriv (fun β' => asmW' canonK canonK' β' ν (mZero canonK canonK' β' ν) x) β)) ^ 2) *
            gw a x) (Ioi 0) := by
      intro x hx
      dsimp only
      rw [hFaDotU_eq x (le_of_lt (mem_Ioi.mp hx)), hFaDotV_eq x (le_of_lt (mem_Ioi.mp hx))]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi heq]
    exact hH7_bd
  have h1a7 : (1 : ℝ) ≤ (1 + a) ^ 7 := one_le_pow₀ (by linarith only [ha50])
  have h1a17 : 1 + a ≤ (1 + a) ^ 7 := by
    calc 1 + a = (1 + a) ^ 1 := (pow_one _).symm
      _ ≤ (1 + a) ^ 7 := pow_le_pow_right₀ (by linarith only [ha50]) (by norm_num)
  have ha77 : a ^ 7 ≤ (1 + a) ^ 7 := pow_le_pow_left₀ (by linarith only [ha50]) (by linarith) 7
  refine ⟨?_, ?_, ?_⟩
  · have hsum : x2Norm a (refFaU ν β) (refFaV ν β) + x2Norm a (refF0U ν β) (refF0V ν β) +
        x2Norm a (refSdotU ν β) (refSdotV ν β) ≤
        (CFa + 2 * CF0 * (1 + a) + CWd) * P := by
      have hnn2 : 0 ≤ CF0 * (1 + a) * P := by positivity
      have he : (CFa + 2 * CF0 * (1 + a) + CWd) * P =
          CFa * P + 2 * (CF0 * (1 + a) * P) + CWd * P := by ring
      linarith only [hFa_x2, hF0_x2, hSdot_x2, hnn2, he]
    refine hsum.trans (mul_le_mul_of_nonneg_right ?_ hP0.le)
    rw [hN7_eval]; simp only [Ctot]
    have h1 : CFa ≤ CFa * (1 + a) ^ 7 := le_mul_of_one_le_right hCFa h1a7
    have h2 : 2 * CF0 * (1 + a) ≤ 2 * CF0 * (1 + a) ^ 7 :=
      mul_le_mul_of_nonneg_left h1a17 (by positivity)
    have h3 : CWd ≤ CWd * (1 + a) ^ 7 := le_mul_of_one_le_right hCWd h1a7
    have h4 : 0 ≤ (CDFa + CH7 + 1) * (1 + a) ^ 7 := by positivity
    linarith only [h1, h2, h3, h4]
  · have hsum : x2Norm a (dilOp (refFaU ν β)) (dilOp (refFaV ν β)) +
        x2Norm a (refFaDotU ν β) (refFaDotV ν β) ≤ (CDFa + CH7) * a ^ 7 * P := by
      linarith only [hDFa_x2, hFaDot_x2]
    refine hsum.trans (mul_le_mul_of_nonneg_right ?_ hP0.le)
    rw [hN7_eval]; simp only [Ctot]
    have h1 : (CDFa + CH7) * a ^ 7 ≤ (CDFa + CH7) * (1 + a) ^ 7 :=
      mul_le_mul_of_nonneg_left ha77 (by positivity)
    have h2 : 0 ≤ (CFa + 2 * CF0 + CWd + 1) * (1 + a) ^ 7 := by positivity
    linarith only [h1, h2]
  · intro x hx
    rw [hFaDotU_eq x hx.1, hFaDotV_eq x hx.1, abs_neg, abs_neg]
    refine (hH7_pt x hx).trans ?_
    rw [hN7_eval]; simp only [Ctot]
    have h1 : CH7 * a ^ 7 ≤ Ctot * (1 + a) ^ 7 := by
      have hm := mul_le_mul_of_nonneg_left ha77 hCH7
      have hrest : 0 ≤ (CFa + 2 * CF0 + CWd + CDFa + 1) * (1 + a) ^ 7 := by positivity
      simp only [Ctot]; linarith only [hm, hrest]
    have hP12 : P ≤ P ^ 2 := by nlinarith only [hP1]
    have hm := mul_le_mul h1 hP12 hP0.le (by positivity)
    simp only [Ctot] at hm ⊢
    exact hm

/-- **(H8) for the canonical constructed profile family** (for any `C : CutsData`,
uniformly in `ν ∈ [1/2, 1]`). -/
theorem canon_profile_H8 (C : CutsData) :
    ∃ (N8 : PosPoly) (β₈ : ℝ), ∀ β ≥ β₈, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      let a := refA ν β
      let P := refP ν β
      let μ := refMu ν β
      let L := ν⁻¹
      let xc := cutPoint (-C.K) P
      let f := profF ν β
      (∀ x ∈ Icc 0 xc,
          gwNu a ν x * (|f x - refSdotU ν β x| + |dilOp f x| + |dilOp (refSdotU ν β) x|) ≤
            N8.eval a * μ * P) ∧
      (∀ x ≥ 0, (L * f x / β) ≤ 40000 * (1 + x) ^ (1 / 4 : ℝ)) := by
  have hK1 : 10 ≤ C.K - 1 := by linarith only [cutsData_K_ge_thousand C]
  obtain ⟨Cfdot, hCfdot, βfdot, hfdot⟩ := profile_H8_fdot canonColdFamily hK1
  obtain ⟨βflux, hflux⟩ := profile_H8_flux canonColdFamily hK1
  obtain ⟨CDf, hCDf, βDf, hDf⟩ := profile_H8_Dfdot canonColdFamily hK1
  obtain ⟨βx, _, hfx⟩ := fuel_dot_xderiv canonColdFamily
  obtain ⟨βenv, _, henv⟩ := core_envelope_family canonColdFamily
  obtain ⟨βB, _, hB⟩ := canon_scale_bridge (Kc := C.K) (by linarith only [cutsData_K_ge_thousand C])
  set N8 : PosPoly := PosPoly.oneAddPow (4 * Cfdot + 2 * CDf + 4) (by positivity) 1
  refine ⟨N8, max (max (max βfdot βflux) (max βDf βx)) (max βenv βB), fun β hβ ν hν => ?_⟩
  have hm1 := le_max_left (max (max βfdot βflux) (max βDf βx)) (max βenv βB)
  have hm2 := le_max_right (max (max βfdot βflux) (max βDf βx)) (max βenv βB)
  have hβfdot : βfdot ≤ β := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm1) hβ
  have hβflux : βflux ≤ β := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm1) hβ
  have hβDf : βDf ≤ β := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm1) hβ
  have hβx : βx ≤ β := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm1) hβ
  have hβenv : βenv ≤ β := le_trans (le_trans (le_max_left _ _) hm2) hβ
  have hβB : βB ≤ β := le_trans (le_trans (le_max_right _ _) hm2) hβ
  obtain ⟨hy, hy0, F, ξm, hξm, hmax, hPs0, _, hPs_two, _, _,
    ha50, hP8, _, _, _, _, _, _, _, hxc_le, _, _, _⟩ := hB β hβB ν hν
  obtain ⟨ξ₁, hξ₁, hmax₁, hfdot_x⟩ := hfdot β hβfdot ν hν
  obtain ⟨ξ₂, hξ₂, hmax₂, hflux_x⟩ := hflux β hβflux ν hν _ hy hy0
  obtain ⟨ξ₃, hξ₃, hmax₃, _, hDf_x⟩ := hDf β hβDf ν hν
  obtain ⟨_, henv_x⟩ := henv β hβenv ν hν
  have hPeq1 := asmP_congr hξm hξ₁ hmax hmax₁
  have hPeq2 := asmP_congr hξm hξ₂ hmax hmax₂
  have hPeq3 := asmP_congr hξm hξ₃ hmax hmax₃
  rw [← hPeq1] at hfdot_x
  rw [← hPeq2] at hflux_x
  rw [← hPeq3] at hDf_x
  set a := refA ν β
  set P := refP ν β
  set μ := refMu ν β
  set Ps := asmP canonK canonK' β ν (mZero canonK canonK' β ν) ξm
  have hP0 : 0 < P := by linarith only [hP8]
  have hμ0 : 0 < μ := F.hμ.1
  have hN8_eval : N8.eval a = (4 * Cfdot + 2 * CDf + 4) * (1 + a) ^ 1 :=
    PosPoly.eval_oneAddPow _ _ 1 a
  constructor
  · intro x hx
    have hx_s : x ∈ Icc 0 (1 + (-((C.K - 1) * Real.log Ps) - innerC0) / Ps) := by
      refine ⟨hx.1, hx.2.trans ?_⟩
      have he : cutPoint (-(C.K - 1)) Ps = 1 + (-((C.K - 1) * Real.log Ps) - innerC0) / Ps := by
        unfold cutPoint; ring
      rw [← he]; exact hxc_le
    have hgw_eq : gwNu a ν x = Real.exp (-(a * x ^ 2) / (2 * ν)) := by
      unfold gwNu; congr 1; ring
    rw [hgw_eq]
    -- Term 1: `|f x - refSdotU ν β x|`
    obtain ⟨fd, hfd, hbd1⟩ := hfdot_x x hx_s
    have hfx_eq : profF ν β x = asmF canonK canonK' β ν (mZero canonK canonK' β ν) x := by
      unfold profF; rw [abs_of_nonneg hx.1]
    have hsdot_eq : refSdotU ν β x = β * fd := by
      unfold refSdotU refDot
      have hfun : (fun β' => profF ν β' x) =
          fun β' => asmF canonK canonK' β' ν (mZero canonK canonK' β' ν) x := by
        funext β'; unfold profF; rw [abs_of_nonneg hx.1]
      rw [hfun, hfd.deriv]
    have hT1 : Real.exp (-(a * x ^ 2) / (2 * ν)) * |profF ν β x - refSdotU ν β x| ≤
        4 * Cfdot * a * μ * P := by
      rw [hfx_eq, hsdot_eq]
      have hbd1' : Real.exp (-(a * x ^ 2) / (2 * ν)) *
          |asmF canonK canonK' β ν (mZero canonK canonK' β ν) x - β * fd| ≤
          2 * Cfdot * a * μ * Ps := hbd1
      refine hbd1'.trans ?_
      have hm := mul_le_mul_of_nonneg_left hPs_two (by positivity : 0 ≤ 2 * Cfdot * a * μ)
      have he : 2 * Cfdot * a * μ * (2 * P) = 4 * Cfdot * a * μ * P := by ring
      linarith only [hm, he]
    -- Term 2: `|dilOp (profF ν β) x|`
    have hT2 : Real.exp (-(a * x ^ 2) / (2 * ν)) * |dilOp (profF ν β) x| ≤ 4 * μ * P := by
      rcases eq_or_lt_of_le hx.1 with rfl | hxpos
      · simp [dilOp]; positivity
      · have hev : profF ν β =ᶠ[𝓝 x] asmF canonK canonK' β ν (mZero canonK canonK' β ν) := by
          filter_upwards [Ioi_mem_nhds hxpos] with t ht
          unfold profF; rw [abs_of_nonneg (le_of_lt ht)]
        have hd : deriv (profF ν β) x = asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x := by
          rw [hev.deriv_eq, (F.ode x hx.1).1.deriv]
        have hdil : |dilOp (profF ν β) x| =
            |x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x| := by
          unfold dilOp; rw [hd, abs_neg]
        rw [hdil]
        have hfl : Real.exp (-(a * x ^ 2) / (2 * ν)) *
            |x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x| ≤ 2 * μ * Ps :=
          (hflux_x x hx_s).2.2
        refine hfl.trans ?_
        have hm := mul_le_mul_of_nonneg_left hPs_two (by positivity : 0 ≤ 2 * μ)
        have he : 2 * μ * (2 * P) = 4 * μ * P := by ring
        linarith only [hm, he]
    -- Term 3: `|dilOp (refSdotU ν β) x|`
    have hT3 : Real.exp (-(a * x ^ 2) / (2 * ν)) * |dilOp (refSdotU ν β) x| ≤
        2 * CDf * a * μ * P := by
      rcases eq_or_lt_of_le hx.1 with rfl | hxpos
      · simp [dilOp]; positivity
      · obtain ⟨fpd, hfpd, _, _, hbd3⟩ := hDf_x x hx_s
        have hev : refSdotU ν β =ᶠ[𝓝 x]
            fun t => β * deriv (fun β' => asmF canonK canonK' β' ν (mZero canonK canonK' β' ν) t) β := by
          filter_upwards [Ioi_mem_nhds hxpos] with t ht
          unfold refSdotU refDot
          have hfun : (fun β' => profF ν β' t) =
              fun β' => asmF canonK canonK' β' ν (mZero canonK canonK' β' ν) t := by
            funext β'; unfold profF; rw [abs_of_nonneg (le_of_lt ht)]
          rw [hfun]
        have hxd := (hfx β hβx ν hν x hxpos).const_mul β
        have hd : deriv (refSdotU ν β) x = β * fpd := by
          rw [hev.deriv_eq, hxd.deriv, hfpd.deriv]
        have hdil : |dilOp (refSdotU ν β) x| = |x * (β * fpd)| := by
          unfold dilOp; rw [hd, abs_neg]
        rw [hdil]
        have hbd3' : Real.exp (-(a * x ^ 2) / (2 * ν)) * |x * (β * fpd)| ≤
            CDf * a * μ * Ps := hbd3
        refine hbd3'.trans ?_
        have hm := mul_le_mul_of_nonneg_left hPs_two (by positivity : 0 ≤ CDf * a * μ)
        have he : CDf * a * μ * (2 * P) = 2 * CDf * a * μ * P := by ring
        linarith only [hm, he]
    rw [mul_add, mul_add]
    refine (add_le_add (add_le_add hT1 hT2) hT3).trans ?_
    rw [hN8_eval, pow_one]
    have hμP : 0 ≤ μ * P := by positivity
    have h1 : (4 * Cfdot * a + 4 + 2 * CDf * a) ≤ (4 * Cfdot + 2 * CDf + 4) * (1 + a) := by
      nlinarith only [ha50, hCfdot, hCDf]
    have hm := mul_le_mul_of_nonneg_right h1 hμP
    linarith only [hm]
  · intro x hx0
    have hfx_eq : profF ν β x = asmF canonK canonK' β ν (mZero canonK canonK' β ν) x := by
      unfold profF; rw [abs_of_nonneg hx0]
    rw [hfx_eq]
    have heq : ν⁻¹ * asmF canonK canonK' β ν (mZero canonK canonK' β ν) x / β =
        asmF canonK canonK' β ν (mZero canonK canonK' β ν) x / (β * ν) := by
      field_simp [(by linarith only [hν.1] : ν ≠ 0), F.hβ.ne']
    rw [heq]
    have h1 := (henv_x x hx0).2
    have hpos : 0 ≤ (1 + x) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by linarith only [hx0]) _
    linarith only [h1, hpos]

/-- **(H9) for the canonical constructed profile family** (for any `C : CutsData`,
uniformly in `ν ∈ [1/2, 1]`). -/
theorem canon_profile_H9 (C : CutsData) :
    ∃ (N9 : PosPoly) (β₉ : ℝ), ∀ β ≥ β₉, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      let a := refA ν β
      let P := refP ν β
      let xc := cutPoint (-C.K) P
      (∀ x ∈ Icc 0 xc, |refFaV ν β x| ≤ N9.eval a * (1 + x ^ 2 / gw a x)) ∧
      (∀ x ≥ 0, |refFaU ν β x| + |refFaV ν β x| ≤ N9.eval a * P * (1 + x)) := by
  obtain ⟨βcold, hcold⟩ := cold_Fav canonColdFamily
  obtain ⟨_, _, βFa, hFa⟩ := Fa_family canonColdFamily
  obtain ⟨βB, _, hB⟩ := canon_scale_bridge (Kc := C.K) (by linarith only [cutsData_K_ge_thousand C])
  set N9 : PosPoly := PosPoly.oneAddPow 60 (by positivity) 1
  refine ⟨N9, max (max βcold βFa) βB, fun β hβ ν hν => ?_⟩
  have hβcold : βcold ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hβFa : βFa ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hβB : βB ≤ β := le_trans (le_max_right _ _) hβ
  obtain ⟨hy, hy0, _, _, _, _, _, _, _, _, _, ha50, hP8, _, _, _, _, _, _, _, _, _, _, hxc_ell⟩ :=
    hB β hβB ν hν
  obtain ⟨hFa_pt, _, _⟩ := hFa β hβFa ν hν
  set a := refA ν β
  set P := refP ν β
  have hN9_eval : N9.eval a = 60 * (1 + a) ^ 1 := PosPoly.eval_oneAddPow 60 _ 1 a
  have hP0 : 0 < P := by linarith only [hP8]
  constructor
  · intro x hx
    have hx_ell : x ∈ Icc 0 (aEll β (mZero canonK canonK' β ν)) :=
      ⟨hx.1, hx.2.trans (hxc_ell (cutsData_K_ge_thousand C))⟩
    have hbd : |x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x + 2| ≤
        2 * a * x ^ 2 * Real.exp (a * x ^ 2 / 2) + 3 := hcold β hβcold ν hν _ hy hy0 x hx_ell
    have hV : |refFaV ν β x| = |x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x + 2| := by
      unfold refFaV profW'; simp only [hx.1, ↓reduceIte]
      have e : -(x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x) - 2 =
          -(x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x + 2) := by ring
      rw [e, abs_neg]
    rw [hV]
    refine hbd.trans ?_
    have hgw_inv : x ^ 2 / gw a x = x ^ 2 * Real.exp (a * x ^ 2 / 2) := by
      unfold gw
      have e : -(a * x ^ 2) / 2 = -(a * x ^ 2 / 2) := by ring
      rw [e, Real.exp_neg, div_inv_eq_mul]
    rw [hgw_inv, hN9_eval, pow_one]
    have hterm : 0 ≤ x ^ 2 * Real.exp (a * x ^ 2 / 2) := by positivity
    nlinarith only [ha50, hterm]
  · intro x hx0
    have h1 : |x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x| ≤ 30 * P * (1 + x) :=
      (hFa_pt x hx0).1
    have h2 : |x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x + 2| ≤ 30 * P * (1 + x) :=
      (hFa_pt x hx0).2
    have hU : |refFaU ν β x| = |x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x| := by
      unfold refFaU profF'; simp only [hx0, ↓reduceIte, abs_neg]
    have hV : |refFaV ν β x| = |x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x + 2| := by
      unfold refFaV profW'; simp only [hx0, ↓reduceIte]
      have e : -(x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x) - 2 =
          -(x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x + 2) := by ring
      rw [e, abs_neg]
    rw [hU, hV, hN9_eval, pow_one]
    have hPx : 0 ≤ P * (1 + x) := by positivity
    nlinarith only [h1, h2, ha50, hPx]

end IndividualHypotheses

/-! ### Section 4: Combined `ProfileHypH1_H9` Theorem -/

section CombinedProfileHyp

/-- **Combined `(H1)–(H9)` (`ProfileHypH1_H9`) for the canonical constructed profile family**:
for ANY admissible `C : CutsData`, there exists a single `PosPoly` `Np` and a uniform threshold
`βstar` such that `ProfileHypH1_H9 ν β C Np (1 / 800) 40000 (1 / 100) 21` holds for all
`β ≥ βstar` and all `ν ∈ [1/2, 1]`. -/
theorem canon_profileHypH1_H9 (C : CutsData) :
    ∃ (Np : PosPoly) (βstar : ℝ), ∀ β ≥ βstar, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      ProfileHypH1_H9 ν β C Np (1 / 800) 40000 (1 / 100) 21 := by
  obtain ⟨N1, β₁, hH1⟩ := canon_profile_H1 C
  obtain ⟨N2, β₂, hH2⟩ := canon_profile_H2 C
  obtain ⟨β₃, hH3⟩ := canon_profile_H3
  obtain ⟨β₄, hH4⟩ := canon_profile_H4 C
  obtain ⟨N5, β₅, hH5⟩ := canon_profile_H5 C
  obtain ⟨N6, β₆, hH6⟩ := canon_profile_H6 C
  obtain ⟨N7, β₇, hH7⟩ := canon_profile_H7
  obtain ⟨N8, β₈, hH8⟩ := canon_profile_H8 C
  obtain ⟨N9, β₉, hH9⟩ := canon_profile_H9 C
  obtain ⟨βB, _, hB⟩ := canon_scale_bridge (Kc := 10) (by norm_num)
  set N12 := N1.maxPoly N2
  set N56 := N5.maxPoly N6
  set N78 := N7.maxPoly N8
  set Np : PosPoly := (N12.maxPoly N56).maxPoly (N78.maxPoly N9)
  set βstar : ℝ := max (max (max β₁ β₂) (max β₃ β₄)) (max (max (max β₅ β₆) (max β₇ β₈)) (max β₉ βB))
  refine ⟨Np, βstar, fun β hβ ν hν => ?_⟩
  have hL := le_trans (le_max_left _ _) hβ
  have hR := le_trans (le_max_right _ _) hβ
  have hβ₁ : β₁ ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hβ₂ : β₂ ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hβ₃ : β₃ ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hβ₄ : β₄ ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hR1 := le_trans (le_max_left _ _) hR
  have hR2 := le_trans (le_max_right _ _) hR
  have hβ₅ : β₅ ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR1
  have hβ₆ : β₆ ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR1
  have hβ₇ : β₇ ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hR1
  have hβ₈ : β₈ ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hR1
  have hβ₉ : β₉ ≤ β := le_trans (le_max_left _ _) hR2
  have hβB : βB ≤ β := le_trans (le_max_right _ _) hR2
  obtain ⟨_, _, F, _, _, _, _, _, _, _, _, ha50, hP8, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    hB β hβB ν hν
  set a := refA ν β
  set P := refP ν β
  have ha0 : 0 ≤ a := by linarith only [ha50]
  have hP0 : 0 < P := by linarith only [hP8]
  have hμ0 : 0 < refMu ν β := F.hμ.1
  -- Domination of each `Nk` by `Np`
  have hN1_le : N1.eval a ≤ Np.eval a :=
    (N1.eval_le_maxPoly_left N2 ha0).trans
      ((N12.eval_le_maxPoly_left N56 ha0).trans ((N12.maxPoly N56).eval_le_maxPoly_left _ ha0))
  have hN2_le : N2.eval a ≤ Np.eval a :=
    (N1.eval_le_maxPoly_right N2 ha0).trans
      ((N12.eval_le_maxPoly_left N56 ha0).trans ((N12.maxPoly N56).eval_le_maxPoly_left _ ha0))
  have hN5_le : N5.eval a ≤ Np.eval a :=
    (N5.eval_le_maxPoly_left N6 ha0).trans
      ((N12.eval_le_maxPoly_right N56 ha0).trans ((N12.maxPoly N56).eval_le_maxPoly_left _ ha0))
  have hN6_le : N6.eval a ≤ Np.eval a :=
    (N5.eval_le_maxPoly_right N6 ha0).trans
      ((N12.eval_le_maxPoly_right N56 ha0).trans ((N12.maxPoly N56).eval_le_maxPoly_left _ ha0))
  have hN7_le : N7.eval a ≤ Np.eval a :=
    (N7.eval_le_maxPoly_left N8 ha0).trans
      ((N78.eval_le_maxPoly_left N9 ha0).trans ((N12.maxPoly N56).eval_le_maxPoly_right _ ha0))
  have hN8_le : N8.eval a ≤ Np.eval a :=
    (N7.eval_le_maxPoly_right N8 ha0).trans
      ((N78.eval_le_maxPoly_left N9 ha0).trans ((N12.maxPoly N56).eval_le_maxPoly_right _ ha0))
  have hN9_le : N9.eval a ≤ Np.eval a :=
    (N78.eval_le_maxPoly_right N9 ha0).trans ((N12.maxPoly N56).eval_le_maxPoly_right _ ha0)
  have hN2_deg : N2.deg ≤ Np.deg := by
    have h1 : N2.deg ≤ N12.deg := le_max_right _ _
    have h2 : N12.deg ≤ (N12.maxPoly N56).deg := le_max_left _ _
    have h3 : (N12.maxPoly N56).deg ≤ Np.deg := le_max_left _ _
    exact h1.trans (h2.trans h3)
  obtain ⟨h1a, h1b, h1c, h1d, h1e⟩ := hH1 β hβ₁ ν hν
  have h2 := hH2 β hβ₂ ν hν
  obtain ⟨h3a, h3b⟩ := hH3 β hβ₃ ν hν
  have h4 := hH4 β hβ₄ ν hν
  have h5 := hH5 β hβ₅ ν hν
  obtain ⟨h6a, h6b, h6c⟩ := hH6 β hβ₆ ν hν
  obtain ⟨h7a, h7b, h7c⟩ := hH7 β hβ₇ ν hν
  obtain ⟨h8a, h8b⟩ := hH8 β hβ₈ ν hν
  obtain ⟨h9a, h9b⟩ := hH9 β hβ₉ ν hν
  have hN1_inv : (Np.eval a)⁻¹ ≤ (N1.eval a)⁻¹ := inv_anti₀ (N1.eval_pos ha0) hN1_le
  refine ⟨⟨hN1_inv.trans h1a, h1b.trans hN1_le,
    (mul_le_mul_of_nonneg_right hN1_inv (Real.rpow_nonneg hP0.le _)).trans h1c,
    h1d.trans (mul_le_mul_of_nonneg_right hN1_le (Real.rpow_nonneg hP0.le _)), h1e⟩,
    ?_, ⟨?_, ?_⟩, h4, ?_, ⟨?_, h6b, h6c⟩, ⟨?_, ?_, ?_⟩, ⟨?_, h8b⟩, ⟨?_, ?_⟩⟩
  · -- (H2)
    intro x hx0 hη
    refine (h2 x hx0 hη).trans ?_
    have hpow : (1 + |etaCoord P x|) ^ N2.deg ≤ (1 + |etaCoord P x|) ^ Np.deg :=
      pow_le_pow_right₀ (by linarith only [abs_nonneg (etaCoord P x)]) hN2_deg
    exact mul_le_mul (mul_le_mul_of_nonneg_right hN2_le (inv_nonneg.mpr hP0.le)) hpow
      (by positivity) (mul_nonneg (Np.eval_nonneg ha0) (inv_nonneg.mpr hP0.le))
  · -- (H3a)
    intro x hx0 hη hx2
    obtain ⟨hq, hf⟩ := h3a x hx0 hη hx2
    refine ⟨hq, hf.trans ?_⟩
    have he0 := Real.exp_pos (-((1 / 100 : ℝ) * (etaCoord P x - 21)))
    linarith only [he0]
  · -- (H3b)
    intro x hx2
    obtain ⟨hlo, hhi, hef⟩ := h3b x hx2
    refine ⟨hlo, hhi.trans ?_, hef⟩
    have hpos : 0 ≤ P ^ 2 * (1 + x) ^ (-2 : ℝ) :=
      mul_nonneg (sq_nonneg P) (Real.rpow_nonneg (by linarith only [hx2]) _)
    nlinarith only [hpos]
  · -- (H5)
    intro x hx0 hη
    exact (h5 x hx0 hη).trans (div_le_div_of_nonneg_right hN5_le hP0.le)
  · -- (H6a)
    intro x hx0 hη
    exact (h6a x hx0 hη).trans hN6_le
  · -- (H7a)
    exact h7a.trans (mul_le_mul_of_nonneg_right hN7_le hP0.le)
  · -- (H7b)
    exact h7b.trans (mul_le_mul_of_nonneg_right hN7_le hP0.le)
  · -- (H7c)
    intro x hx
    exact (h7c x hx).trans (mul_le_mul_of_nonneg_right hN7_le (sq_nonneg P))
  · -- (H8a)
    intro x hx
    exact (h8a x hx).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN8_le hμ0.le) hP0.le)
  · -- (H9a)
    intro x hx
    exact (h9a x hx).trans (mul_le_mul_of_nonneg_right hN9_le
      (add_nonneg zero_le_one (div_nonneg (sq_nonneg x) (gw_pos a x).le)))
  · -- (H9b)
    intro x hx0
    exact (h9b x hx0).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN9_le hP0.le)
      (by linarith only [hx0]))

/-- Existential-constants wrapper matching the exact shape of `ProfileHypH1_H9` with explicit
positivity of `(ch, Cf, cf, ηh)`, aligned with `canonBetaMin ν` for `canonPF'`. -/
theorem canonPF'_profileHypH1_H9 (C : CutsData) :
    ∃ (Np : PosPoly) (ch Cf cf ηh βstar : ℝ),
      0 < ch ∧ 0 < Cf ∧ 0 < cf ∧ 0 < ηh ∧
      ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ β ≥ max (canonBetaMin ν) βstar,
        ProfileHypH1_H9 ν β C Np ch Cf cf ηh := by
  obtain ⟨Np, βstar, h⟩ := canon_profileHypH1_H9 C
  exact ⟨Np, 1 / 800, 40000, 1 / 100, 21, βstar, by norm_num, by norm_num, by norm_num, by norm_num,
    fun ν hν β hβ => h β (le_trans (le_max_right _ _) hβ) ν hν⟩

end CombinedProfileHyp

end ThermoBlowup.Dyn.PF
