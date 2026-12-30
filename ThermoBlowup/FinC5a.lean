/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track C (File 5a): Hot Tail Decay for `Φ.PF` Central Columns and `refFaU`

Isolated lightweight module wrapping `DynPF6.canonPF_centralspacev4_hot_of_large_Kin` and
`HotProfileFamily.hot_profile_family` for `Φ.PF = Φ.base.flip Φ.σ Φ.hσ`:
1. `centralspacev4_hot_flip`: `SignFlip` invariance of `Dyn.VIIA.Need.centralspacev4_hot`.
2. `finalData_centralspacev4_hot`: for every `H ≥ 6`, produces `K_hot ≥ 20` (depending only on
   `Φ` and `H`, in strict paper cut order) such that `C.H = H → K_hot ≤ C.Kin → centralspacev4_hot Φ.PF C`.
3. `refFaU_hot_decay`: `|refFaU ν β x| ≤ 5 * P ^ (-C.H) * (1 + x) ^ (1 / 4 : ℝ)` on
   `x ≥ cutPoint C.Kin P` (using only `C.hKin_gt_prof`).
4. `refFa_poly_bound`: `|refFaU ν β x| + |refFaV ν β x| ≤ 60 * P * (1 + x)` for all `x ≥ 0`.
-/
import ThermoBlowup.DynPF6
import ThermoBlowup.FinalFamily

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup.Dyn.Final.C

open ThermoBlowup
open ThermoBlowup.Dyn
open ThermoBlowup.Dyn.Final

/-- `Dyn.VIIA.Need.centralspacev4_hot` is invariant under `ProfileFamily.flip`. -/
lemma centralspacev4_hot_flip {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    {PF : ProfileFamily ν wPin βmin} {C : CutsData}
    {σ : ℝ → ModeIdx → ℝ} (hσ : ∀ β, IsSign (σ β))
    (h : Dyn.VIIA.Need.centralspacev4_hot PF C) :
    Dyn.VIIA.Need.centralspacev4_hot (PF.flip σ hσ) C := by
  obtain ⟨N, β₀, hβ₀, hall⟩ := h
  refine ⟨N, β₀, hβ₀, fun β hβ hβs i hi x hx => ?_⟩
  have hflip : ((PF.flip σ hσ).five β hβ).chiU i x = σ β i * (PF.five β hβ).chiU i x :=
    FiveModeData.flip_chiU (PF.five β hβ) (hσ β) i x
  rw [hflip, abs_mul, (hσ β).abs i, one_mul]
  exact hall β hβ hβs i hi x hx

/-- Paper-cut-order discharge of `Dyn.VIIA.Need.centralspacev4_hot Φ.PF C`:
for each fixed `H ≥ 6`, there is `K_hot ≥ 20` (depending only on `Φ` and `H`) such that
every `C : CutsData` with `C.H ≤ H` and `K_hot ≤ C.Kin` satisfies `centralspacev4_hot Φ.PF C`. -/
theorem finalData_centralspacev4_hot {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    {Hmax : ℝ} (hHmax : 6 ≤ Hmax) :
    ∃ K_hot : ℝ, 20 ≤ K_hot ∧
      ∀ C : CutsData, C.H ≤ Hmax → K_hot ≤ C.Kin →
        Dyn.VIIA.Need.centralspacev4_hot Φ.PF C := by
  obtain ⟨K_hot, hK20, hall⟩ := Dyn.PF.canonPF_centralspacev4_hot_of_large_Kin
    Φ.hL1 Φ.hL2 Φ.hwPin Φ.hβ₁ Φ.hpin hHmax
  exact ⟨K_hot, hK20, fun C hCH hKin => centralspacev4_hot_flip Φ.hσ (hall C hCH hKin)⟩

/-- Unconditional hot decay of `refFaU` on `x ≥ cutPoint C.Kin P` from `hot_profile_family`
and `C.hKin_gt_prof` (no extra cut lower bound beyond `CutsData`). -/
theorem refFaU_hot_decay {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (C : CutsData) :
    ∃ β₀ : ℝ, 1 < β₀ ∧
      ∀ β ≥ β₀, ∀ x ≥ cutPoint C.Kin (refP ν β),
        |refFaU ν β x| ≤ 5 * (refP ν β) ^ (-C.H) * (1 + x) ^ (1 / 4 : ℝ) := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨β_hp, hhp⟩ := hot_profile_family canonColdFamily (B := C.H + 1) (by linarith [C.hH])
  obtain ⟨β_Z, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨β_A, hA⟩ := asm_facts canonColdFamily
  obtain ⟨β_cf, hcf⟩ := cold_facts canonColdFamily (Kc := 10) (by norm_num)
  refine ⟨max (max β_hp β_Z) (max (max β_A β_cf) 2),
    lt_of_lt_of_le one_lt_two (le_trans (le_max_right _ _) (le_max_right _ _)), fun β hβ x hx => ?_⟩
  have hβ_hp : β_hp ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hβ_Z : β_Z ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hβ_A : β_A ≤ β := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hβ
  have hβ_cf : β_cf ≤ β := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hβ
  obtain ⟨hy, hy0⟩ := hZ β hβ_Z ν hνI
  have Fasm := hA β hβ_A ν hνI _ hy hy0
  have hCF := hcf β hβ_cf ν hνI
  have hhot_prof := hhp β hβ_hp ν hνI
  set a := refA ν β
  set P := refP ν β
  have hP8 : (10 : ℝ) ^ 8 ≤ P := hCF.hPb
  have hP0 : 0 < P := by linarith only [hP8]
  have hP1 : 1 ≤ P := by linarith only [hP8]
  have ha0 : 0 < a := by have : 50000 ≤ a := hCF.ha; linarith only [this]
  have hlogP_ge10 : 10 ≤ Real.log P := by
    have he : Real.exp 10 ≤ P := by
      have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have h2 : Real.exp 10 = Real.exp 1 ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
      have h3 : (3 : ℝ) ^ 10 ≤ 10 ^ 8 := by norm_num
      rw [h2]; exact (pow_le_pow_left₀ (Real.exp_pos _).le h1 10).trans (h3.trans hP8)
    exact (Real.le_log_iff_exp_le hP0).mpr he
  have hcut_prof : aR β (mZero canonK canonK' β ν) +
      20 * (C.H + 1) * Real.log P / P ≤ cutPoint C.Kin P := by
    have hR_eq : aR β (mZero canonK canonK' β ν) = 1 + (cutZ β - innerC0) / P := by
      have hηR : innerC0 + P * (aR β (mZero canonK canonK' β ν) - 1) = cutZ β := Fasm.hηR
      have h1 : aR β (mZero canonK canonK' β ν) - 1 = (cutZ β - innerC0) / P :=
        (eq_div_iff hP0.ne').mpr (by linarith only [hηR])
      linarith only [h1]
    have hZ_le : cutZ β ≤ 6 * Real.log P := by
      unfold cutZ
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith [hCF.hβ]) hCF.hPβ) (by norm_num)
    unfold cutPoint; rw [hR_eq]
    have hdiv : (cutZ β - innerC0) / P + 20 * (C.H + 1) * Real.log P / P ≤
        (C.Kin * Real.log P - innerC0) / P := by
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ hP0.le
      nlinarith only [hZ_le, C.hKin_gt_prof, hlogP_ge10]
    linarith only [hdiv]
  have hx1 : 1 ≤ x := by
    have h1 : 1 ≤ aR β (mZero canonK canonK' β ν) := Fasm.hR1
    have h2 : 0 ≤ 20 * (C.H + 1) * Real.log P / P := by
      have : 0 ≤ C.H + 1 := by linarith only [C.hH]
      positivity
    linarith only [h1, h2, hcut_prof, hx]
  have hx0 : 0 ≤ x := by linarith only [hx1]
  have h1x : 1 ≤ 1 + x := by linarith only [hx0]
  have hhp_x := hhot_prof.2 x (hcut_prof.trans hx)
  have hμ_a_le : mMu canonK ν a (mZero canonK canonK' β ν).2.2.1 / a ≤ 1 / 4 := hhot_prof.1
  have hFaU_eq : |refFaU ν β x| = |x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x| := by
    unfold refFaU profF'; simp [hx0]
  rw [hFaU_eq]
  have h1 := hhp_x.2.1
  have h2 : asmF canonK canonK' β ν (mZero canonK canonK' β ν) x ≤
      P ^ (-(C.H + 1)) * (1 + x) ^ (1 / 4 : ℝ) :=
    hhp_x.1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le h1x hμ_a_le) (Real.rpow_nonneg hP0.le _))
  have h3 : |x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x| ≤
      5 * P * (P ^ (-(C.H + 1)) * (1 + x) ^ (1 / 4 : ℝ)) :=
    h1.trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num) hP0.le))
  refine h3.trans_eq ?_
  have hPpow : P * P ^ (-(C.H + 1)) = P ^ (-C.H) := by
    calc P * P ^ (-(C.H + 1)) = P ^ (1 : ℝ) * P ^ (-(C.H + 1)) := by rw [Real.rpow_one]
      _ = P ^ (1 + -(C.H + 1)) := (Real.rpow_add hP0 _ _).symm
      _ = P ^ (-C.H) := by congr 1; ring
  calc 5 * P * (P ^ (-(C.H + 1)) * (1 + x) ^ (1 / 4 : ℝ))
      = 5 * (P * P ^ (-(C.H + 1))) * (1 + x) ^ (1 / 4 : ℝ) := by ring
    _ = 5 * P ^ (-C.H) * (1 + x) ^ (1 / 4 : ℝ) := by rw [hPpow]

/-- Unconditional global linear bound `|refFaU| + |refFaV| ≤ 60 * P * (1 + x)` on `x ≥ 0`. -/
theorem refFa_poly_bound {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) :
    ∃ β₀ : ℝ, 1 < β₀ ∧
      ∀ β ≥ β₀, ∀ x ≥ 0,
        |refFaU ν β x| + |refFaV ν β x| ≤ 60 * refP ν β * (1 + x) := by
  obtain ⟨_, _, β₁, hFa⟩ := Fa_family canonColdFamily
  refine ⟨max β₁ 2, lt_of_lt_of_le one_lt_two (le_max_right _ _), fun β hβ x hx => ?_⟩
  obtain ⟨h1, h2⟩ := (hFa β (le_trans (le_max_left _ _) hβ) ν ⟨hν1, hν2.le⟩).1 x hx
  have he1 : |refFaU ν β x| = |x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x| := by
    unfold refFaU profF'; simp [hx]
  have he2 : |refFaV ν β x| = |x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x + 2| := by
    unfold refFaV profW'
    simp only [hx, ↓reduceIte]
    rw [show -(x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x) - 2 =
      -(x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x + 2) by ring, abs_neg]
  rw [he1, he2]
  change |x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x| +
      |x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x + 2| ≤
    60 * Pstar (mZero canonK canonK' β ν).2.2.2.1 * (1 + x)
  linarith only [h1, h2]

end ThermoBlowup.Dyn.Final.C
