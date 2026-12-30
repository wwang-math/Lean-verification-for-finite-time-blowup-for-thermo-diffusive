/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track Z (Part 1): Pin Weight, Physical PDE, and Paper-Order Cut Constructor

Delivers the foundational ingredients for the final assembly in `ThermoBlowup.Dyn.Final`:
1. `exists_pinWeight`: unconditional existence of a smooth pin weight `wPin` (`IsPinWeight wPin`),
   discharged directly from `DynStmt1.pinWeight` and `DynStmt1.isPinWeight_pinWeight`.
2. `rc9_physical_proved`: unconditional proof of `rc9_physical_statement'` (Lemma `rc9:physical`,
   paper line 30085), re-exported from `Dyn.VIIC.rc9_physical_proved'` (`DynVIIC1.lean`).
3. `mkCutsData_paper` & `mkCutsData_final`: flexible `CutsData` constructors respecting the exact
   paper cut order (`ROUND12_OVERVIEW.md` §3):
     `(H, Jsp, H0, Xc, R, Kminus, Kplus)` → `Kf` → `(Jf, kL, kR, K0, K1, Kh, Kg, Kc)` →
     `Kin` → `M` → `(Kout, K)`,
   together with exact field equalities, arbitrary lower-bound lemmas, and automatic satisfaction
   of all Track S, Track C, Track A, Track T, Track B, and `FinStmt2` cut requirements.
-/
import ThermoBlowup.DynStmt1
import ThermoBlowup.DynVIIC1

open Real Set Filter Topology MeasureTheory
open scoped ContDiff

namespace ThermoBlowup.Dyn.Final

open ThermoBlowup ThermoBlowup.Dyn

/-! ### 1. Existence of a smooth pin weight (`IsPinWeight`) -/

/-- Explicit smooth pin weight `pinWeight` satisfies `IsPinWeight`. -/
lemma pinWeight_isPinWeight : IsPinWeight pinWeight :=
  isPinWeight_pinWeight

/-- **Unconditional existence of a smooth pin weight** (`TRACK_Z_final.md` Z1). -/
theorem exists_pinWeight : ∃ wPin : ℝ → ℝ, IsPinWeight wPin :=
  ⟨pinWeight, isPinWeight_pinWeight⟩

/-! ### 2. Unconditional physical PDE Lemma `rc9:physical` -/

/-- **Unconditional proof of Lemma `rc9:physical` (`rc9_physical_statement'`)**
(paper line 30085), eliminating `hPhys` as a hypothesis from all downstream assembly theorems. -/
theorem rc9_physical_proved : rc9_physical_statement' :=
  Dyn.VIIC.rc9_physical_proved'

/-! ### 3. Flexible paper-order `CutsData` constructor (`ROUND12_OVERVIEW.md` §3) -/

section PaperOrderCuts

/-- Level 1 spatial truncation radius `Xc` satisfying `0 < Xc`, `Xc_lb ≤ Xc`, and
`2 H₀ + 2 H + 14 ≤ Xc²`. -/
def paperXc (H H0 Xc_lb : ℝ) : ℝ :=
  max (max Xc_lb 10) (2 * H0 + 2 * H + 14)

/-- Level 2 column fuel-tail cut `Kf` satisfying `0 < Kf` and `Kf_lb ≤ Kf`. -/
def paperKf (Kf_lb : ℝ) : ℝ :=
  max 1 Kf_lb

/-- Level 3 hot fuel suppression order `Jf` satisfying `H ≤ Jf` and `Jf_lb ≤ Jf`. -/
def paperJf (H Jf_lb : ℝ) : ℝ :=
  max H Jf_lb

/-- Level 3 absorbing-strip left cut `kL` satisfying `2 Kf + 2 < kL` and `kL_lb ≤ kL`. -/
def paperkL (Kf_lb kL_lb : ℝ) : ℝ :=
  max (2 * paperKf Kf_lb + 3) kL_lb

/-- Level 3 absorbing-strip right cut `kR` satisfying `kL < kR` and `kR_lb ≤ kR`. -/
def paperkR (Kf_lb kL_lb kR_lb : ℝ) : ℝ :=
  max (paperkL Kf_lb kL_lb + 1) kR_lb

/-- Level 3 hot fuel gradient left cut `K0` satisfying `2 Kf + 2 < K0` and `K0_lb ≤ K0`. -/
def paperK0 (Kf_lb K0_lb : ℝ) : ℝ :=
  max (2 * paperKf Kf_lb + 3) K0_lb

/-- Level 3 hot fuel gradient right cut `K1` satisfying `K0 < K1` and `K1_lb ≤ K1`. -/
def paperK1 (Kf_lb K0_lb K1_lb : ℝ) : ℝ :=
  max (paperK0 Kf_lb K0_lb + 1) K1_lb

/-- Level 3 hot temperature left cut `Kh` satisfying `2 Kf + 2 < Kh` and `Kh_lb ≤ Kh`. -/
def paperKh (Kf_lb Kh_lb : ℝ) : ℝ :=
  max (2 * paperKf Kf_lb + 3) Kh_lb

/-- Level 3 hot temperature right cut `Kg` satisfying `Kh < Kg` and `Kg_lb ≤ Kg`. -/
def paperKg (Kf_lb Kh_lb Kg_lb : ℝ) : ℝ :=
  max (paperKh Kf_lb Kh_lb + 1) Kg_lb

/-- Level 3 cold cut `Kc` satisfying `0 < Kc` and `Kc_lb ≤ Kc`. -/
def paperKc (Kc_lb : ℝ) : ℝ :=
  max 1 Kc_lb

/-- Level 4 own-profile source cut `Kin` satisfying `K1 < Kin`, `Kg < Kin`, `kR < Kin`,
`20 (H + 1) + 6 ≤ Kin`, and `Kin_lb ≤ Kin`. -/
def paperKin (H Kf_lb kL_lb kR_lb K0_lb K1_lb Kh_lb Kg_lb Kin_lb : ℝ) : ℝ :=
  max (max (max (paperK1 Kf_lb K0_lb K1_lb + 1) (paperKg Kf_lb Kh_lb Kg_lb + 1))
           (max (paperkR Kf_lb kL_lb kR_lb + 1) (20 * (H + 1) + 6)))
      Kin_lb

/-- Level 5 observation strip width `M` satisfying `0 < M`, `Kin + 2 < M`, `Kc + 2 < M`,
and `M_lb ≤ M`. -/
def paperM (H Kf_lb kL_lb kR_lb K0_lb K1_lb Kh_lb Kg_lb Kc_lb Kin_lb M_lb : ℝ) : ℝ :=
  max (max (paperKin H Kf_lb kL_lb kR_lb K0_lb K1_lb Kh_lb Kg_lb Kin_lb + 3)
           (paperKc Kc_lb + 3))
      M_lb

/-- Level 6 frozen kernel input cut `Kout = 8 (Kin + |c₀| + 1)`. -/
noncomputable def paperKout (H Kf_lb kL_lb kR_lb K0_lb K1_lb Kh_lb Kg_lb Kin_lb : ℝ) : ℝ :=
  8 * (paperKin H Kf_lb kL_lb kR_lb K0_lb K1_lb Kh_lb Kg_lb Kin_lb + |innerC0| + 1)

/-- Level 6 analysis cut `K` satisfying `(K4)` and `K_lb ≤ K`. -/
noncomputable def paperK (H Kf_lb kL_lb kR_lb K0_lb K1_lb Kh_lb Kg_lb Kc_lb Kin_lb M_lb K_lb : ℝ) :
    ℝ :=
  max (max (paperKout H Kf_lb kL_lb kR_lb K0_lb K1_lb Kh_lb Kg_lb Kin_lb + 2)
           (4 * (paperM H Kf_lb kL_lb kR_lb K0_lb K1_lb Kh_lb Kg_lb Kc_lb Kin_lb M_lb + 1) +
             3 * |innerC0| + 1))
      (max (8 * paperKf Kf_lb + 8) K_lb)

/-- **Flexible paper-order `CutsData` constructor**: accepts arbitrary Level-1 parameters
`(H, Jsp, H0, Xc_lb, R, Kminus, Kplus)` and arbitrary lower bounds at Levels 2–6 in the strict
paper cut order `(K1)–(K4)` (`ROUND12_OVERVIEW.md` §3). -/
noncomputable def mkCutsData_paper
    (H Jsp H0 Xc_lb R Kminus Kplus : ℝ)
    (hH : 6 ≤ H) (hJsp : 4 ≤ Jsp) (hH0 : 8 ≤ H0)
    (hR : 0 < R) (hKminus : 0 < Kminus) (hKmp : Kminus ≤ Kplus)
    (Kf_lb : ℝ)
    (Jf_lb kL_lb kR_lb K0_lb K1_lb Kh_lb Kg_lb Kc_lb : ℝ)
    (Kin_lb : ℝ)
    (M_lb : ℝ)
    (K_lb : ℝ) : CutsData where
  H := H
  Jsp := Jsp
  H0 := H0
  Xc := paperXc H H0 Xc_lb
  Jf := paperJf H Jf_lb
  Kf := paperKf Kf_lb
  kL := paperkL Kf_lb kL_lb
  kR := paperkR Kf_lb kL_lb kR_lb
  K0 := paperK0 Kf_lb K0_lb
  K1 := paperK1 Kf_lb K0_lb K1_lb
  Kh := paperKh Kf_lb Kh_lb
  Kg := paperKg Kf_lb Kh_lb Kg_lb
  Kc := paperKc Kc_lb
  Kin := paperKin H Kf_lb kL_lb kR_lb K0_lb K1_lb Kh_lb Kg_lb Kin_lb
  M := paperM H Kf_lb kL_lb kR_lb K0_lb K1_lb Kh_lb Kg_lb Kc_lb Kin_lb M_lb
  Kout := paperKout H Kf_lb kL_lb kR_lb K0_lb K1_lb Kh_lb Kg_lb Kin_lb
  K := paperK H Kf_lb kL_lb kR_lb K0_lb K1_lb Kh_lb Kg_lb Kc_lb Kin_lb M_lb K_lb
  R := R
  Kminus := Kminus
  Kplus := Kplus
  hH := hH
  hJsp := hJsp
  hH0 := hH0
  hXc_pos := by
    unfold paperXc
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10)
      ((le_max_right Xc_lb 10).trans (le_max_left _ _))
  hXc_sq := by
    unfold paperXc
    have h1 : (10 : ℝ) ≤ max (max Xc_lb 10) (2 * H0 + 2 * H + 14) :=
      (le_max_right Xc_lb 10).trans (le_max_left _ _)
    have h2 : 2 * H0 + 2 * H + 14 ≤ max (max Xc_lb 10) (2 * H0 + 2 * H + 14) :=
      le_max_right _ _
    nlinarith only [h1, h2, hH, hH0]
  hJf := le_max_left H Jf_lb
  hKf := lt_of_lt_of_le one_pos (le_max_left 1 Kf_lb)
  hkL := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  hkLR := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  hK0 := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  hK01 := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  hKh := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  hKhg := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  hKc := lt_of_lt_of_le one_pos (le_max_left 1 Kc_lb)
  hKin_gt_K1 :=
    lt_of_lt_of_le (by linarith)
      (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
  hKin_gt_Kg :=
    lt_of_lt_of_le (by linarith)
      (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
  hKin_gt_kR :=
    lt_of_lt_of_le (by linarith)
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
  hKin_gt_prof :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  hM_pos := by
    have hKc1 : (1 : ℝ) ≤ paperKc Kc_lb := le_max_left 1 Kc_lb
    exact lt_of_lt_of_le (by linarith)
      ((le_max_right _ _).trans (le_max_left _ _))
  hM_gt_Kin :=
    lt_of_lt_of_le (by linarith) ((le_max_left _ _).trans (le_max_left _ _))
  hM_gt_Kc :=
    lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans (le_max_left _ _))
  hKout_eq := rfl
  hK_ge_out := (le_max_left _ _).trans (le_max_left _ _)
  hK_ge_M := (le_max_right _ _).trans (le_max_left _ _)
  hK_ge_Kf := (le_max_left _ _).trans (le_max_right _ _)
  hR_pos := hR
  hKminus_pos := hKminus
  hKmp := hKmp

section PaperProjections

variable (H Jsp H0 Xc_lb R Kminus Kplus : ℝ)
  (hH : 6 ≤ H) (hJsp : 4 ≤ Jsp) (hH0 : 8 ≤ H0)
  (hR : 0 < R) (hKminus : 0 < Kminus) (hKmp : Kminus ≤ Kplus)
  (Kf_lb Jf_lb kL_lb kR_lb K0_lb K1_lb Kh_lb Kg_lb Kc_lb Kin_lb M_lb K_lb : ℝ)

lemma mkCutsData_paper_H :
    (mkCutsData_paper H Jsp H0 Xc_lb R Kminus Kplus hH hJsp hH0 hR hKminus hKmp
      Kf_lb Jf_lb kL_lb kR_lb K0_lb K1_lb Kh_lb Kg_lb Kc_lb Kin_lb M_lb K_lb).H = H := rfl

lemma mkCutsData_paper_Jsp :
    (mkCutsData_paper H Jsp H0 Xc_lb R Kminus Kplus hH hJsp hH0 hR hKminus hKmp
      Kf_lb Jf_lb kL_lb kR_lb K0_lb K1_lb Kh_lb Kg_lb Kc_lb Kin_lb M_lb K_lb).Jsp = Jsp := rfl

lemma mkCutsData_paper_H0 :
    (mkCutsData_paper H Jsp H0 Xc_lb R Kminus Kplus hH hJsp hH0 hR hKminus hKmp
      Kf_lb Jf_lb kL_lb kR_lb K0_lb K1_lb Kh_lb Kg_lb Kc_lb Kin_lb M_lb K_lb).H0 = H0 := rfl

lemma mkCutsData_paper_R :
    (mkCutsData_paper H Jsp H0 Xc_lb R Kminus Kplus hH hJsp hH0 hR hKminus hKmp
      Kf_lb Jf_lb kL_lb kR_lb K0_lb K1_lb Kh_lb Kg_lb Kc_lb Kin_lb M_lb K_lb).R = R := rfl

lemma mkCutsData_paper_Kminus :
    (mkCutsData_paper H Jsp H0 Xc_lb R Kminus Kplus hH hJsp hH0 hR hKminus hKmp
      Kf_lb Jf_lb kL_lb kR_lb K0_lb K1_lb Kh_lb Kg_lb Kc_lb Kin_lb M_lb K_lb).Kminus = Kminus :=
  rfl

lemma mkCutsData_paper_Kplus :
    (mkCutsData_paper H Jsp H0 Xc_lb R Kminus Kplus hH hJsp hH0 hR hKminus hKmp
      Kf_lb Jf_lb kL_lb kR_lb K0_lb K1_lb Kh_lb Kg_lb Kc_lb Kin_lb M_lb K_lb).Kplus = Kplus :=
  rfl

lemma le_mkCutsData_paper_Xc :
    Xc_lb ≤ (mkCutsData_paper H Jsp H0 Xc_lb R Kminus Kplus hH hJsp hH0 hR hKminus hKmp
      Kf_lb Jf_lb kL_lb kR_lb K0_lb K1_lb Kh_lb Kg_lb Kc_lb Kin_lb M_lb K_lb).Xc :=
  (le_max_left Xc_lb 10).trans (le_max_left _ _)

lemma le_mkCutsData_paper_Kf :
    Kf_lb ≤ (mkCutsData_paper H Jsp H0 Xc_lb R Kminus Kplus hH hJsp hH0 hR hKminus hKmp
      Kf_lb Jf_lb kL_lb kR_lb K0_lb K1_lb Kh_lb Kg_lb Kc_lb Kin_lb M_lb K_lb).Kf :=
  le_max_right 1 Kf_lb

lemma le_mkCutsData_paper_Jf :
    Jf_lb ≤ (mkCutsData_paper H Jsp H0 Xc_lb R Kminus Kplus hH hJsp hH0 hR hKminus hKmp
      Kf_lb Jf_lb kL_lb kR_lb K0_lb K1_lb Kh_lb Kg_lb Kc_lb Kin_lb M_lb K_lb).Jf :=
  le_max_right H Jf_lb

lemma le_mkCutsData_paper_kL :
    kL_lb ≤ (mkCutsData_paper H Jsp H0 Xc_lb R Kminus Kplus hH hJsp hH0 hR hKminus hKmp
      Kf_lb Jf_lb kL_lb kR_lb K0_lb K1_lb Kh_lb Kg_lb Kc_lb Kin_lb M_lb K_lb).kL :=
  le_max_right _ _

lemma le_mkCutsData_paper_kR :
    kR_lb ≤ (mkCutsData_paper H Jsp H0 Xc_lb R Kminus Kplus hH hJsp hH0 hR hKminus hKmp
      Kf_lb Jf_lb kL_lb kR_lb K0_lb K1_lb Kh_lb Kg_lb Kc_lb Kin_lb M_lb K_lb).kR :=
  le_max_right _ _

lemma le_mkCutsData_paper_K0 :
    K0_lb ≤ (mkCutsData_paper H Jsp H0 Xc_lb R Kminus Kplus hH hJsp hH0 hR hKminus hKmp
      Kf_lb Jf_lb kL_lb kR_lb K0_lb K1_lb Kh_lb Kg_lb Kc_lb Kin_lb M_lb K_lb).K0 :=
  le_max_right _ _

lemma le_mkCutsData_paper_K1 :
    K1_lb ≤ (mkCutsData_paper H Jsp H0 Xc_lb R Kminus Kplus hH hJsp hH0 hR hKminus hKmp
      Kf_lb Jf_lb kL_lb kR_lb K0_lb K1_lb Kh_lb Kg_lb Kc_lb Kin_lb M_lb K_lb).K1 :=
  le_max_right _ _

lemma le_mkCutsData_paper_Kh :
    Kh_lb ≤ (mkCutsData_paper H Jsp H0 Xc_lb R Kminus Kplus hH hJsp hH0 hR hKminus hKmp
      Kf_lb Jf_lb kL_lb kR_lb K0_lb K1_lb Kh_lb Kg_lb Kc_lb Kin_lb M_lb K_lb).Kh :=
  le_max_right _ _

lemma le_mkCutsData_paper_Kg :
    Kg_lb ≤ (mkCutsData_paper H Jsp H0 Xc_lb R Kminus Kplus hH hJsp hH0 hR hKminus hKmp
      Kf_lb Jf_lb kL_lb kR_lb K0_lb K1_lb Kh_lb Kg_lb Kc_lb Kin_lb M_lb K_lb).Kg :=
  le_max_right _ _

lemma le_mkCutsData_paper_Kc :
    Kc_lb ≤ (mkCutsData_paper H Jsp H0 Xc_lb R Kminus Kplus hH hJsp hH0 hR hKminus hKmp
      Kf_lb Jf_lb kL_lb kR_lb K0_lb K1_lb Kh_lb Kg_lb Kc_lb Kin_lb M_lb K_lb).Kc :=
  le_max_right 1 Kc_lb

lemma le_mkCutsData_paper_Kin :
    Kin_lb ≤ (mkCutsData_paper H Jsp H0 Xc_lb R Kminus Kplus hH hJsp hH0 hR hKminus hKmp
      Kf_lb Jf_lb kL_lb kR_lb K0_lb K1_lb Kh_lb Kg_lb Kc_lb Kin_lb M_lb K_lb).Kin :=
  le_max_right _ _

lemma le_mkCutsData_paper_M :
    M_lb ≤ (mkCutsData_paper H Jsp H0 Xc_lb R Kminus Kplus hH hJsp hH0 hR hKminus hKmp
      Kf_lb Jf_lb kL_lb kR_lb K0_lb K1_lb Kh_lb Kg_lb Kc_lb Kin_lb M_lb K_lb).M :=
  le_max_right _ _

lemma le_mkCutsData_paper_K :
    K_lb ≤ (mkCutsData_paper H Jsp H0 Xc_lb R Kminus Kplus hH hJsp hH0 hR hKminus hKmp
      Kf_lb Jf_lb kL_lb kR_lb K0_lb K1_lb Kh_lb Kg_lb Kc_lb Kin_lb M_lb K_lb).K :=
  (le_max_right _ _).trans (le_max_right _ _)

end PaperProjections

/-- Enforcing `Kout_lb / 8 ≤ C.Kin` automatically yields `Kout_lb ≤ C.Kout` via `C.hKout_eq`. -/
lemma cutsData_le_Kout_of_div_eight_le_Kin (C : CutsData) {Kout_lb : ℝ}
    (h : Kout_lb / 8 ≤ C.Kin) : Kout_lb ≤ C.Kout := by
  rw [C.hKout_eq]
  have habs : 0 ≤ |innerC0| := abs_nonneg _
  linarith

/-- For `2 / 3 < ν` and `pExp ρ < ν⁻¹`, the Track C hot cut lower bound
`200 * (C.Jf + 7) + 1 ≤ C.Kh` implies the `FinStmt1`/`FinStmt2` hot cut lower bound
`20 * (C.Jf + 2 * pExp ρ + 4) + 7 ≤ C.Kh`. -/
lemma cutsData_kh_cut_of_hot_cut (C : CutsData) {ν : ℝ} {ρ : ℕ}
    (hν1 : 2 / 3 < ν) (hpL : pExp ρ < ν⁻¹)
    (hKh : 200 * (C.Jf + 7) + 1 ≤ C.Kh) :
    20 * (C.Jf + 2 * pExp ρ + 4) + 7 ≤ C.Kh := by
  have hν0 : 0 < ν := by linarith only [hν1]
  have hinv : ν⁻¹ < 3 / 2 := by
    rw [inv_lt_comm₀ hν0 (by norm_num : (0 : ℝ) < 3 / 2)]
    linarith only [hν1]
  have hJf0 : 0 ≤ C.Jf := by linarith only [C.hH, C.hJf]
  linarith only [hpL, hinv, hJf0, hKh]

/-- **Staged paper-order `CutsData` specialization** for the final assembly:
given Level-1 parameters `(H, Jsp, H0, R, Kminus, Kplus)` and lower bounds `(Kf_lb, Kin_lb, M_lb, K_lb)`,
automatically satisfies ALL Track S, Track C, Track A, Track T, Track B, and `FinStmt2` cut
conditions (`21 ≤ C.Kc`, `200 * (C.Jf + 7) + 1 ≤ C.Kh`, `22 + 220 * (C.H + 10) ≤ C.Kin`,
`C.Kh + 200 * (C.Jf + 7) ≤ C.M`, `Kf_lb ≤ C.Kf`, `Kin_lb ≤ C.Kin`, `M_lb ≤ C.M`, `K_lb ≤ C.K`). -/
noncomputable def mkCutsData_final
    (H Jsp H0 R Kminus Kplus : ℝ)
    (hH : 6 ≤ H) (hJsp : 4 ≤ Jsp) (hH0 : 8 ≤ H0)
    (hR : 0 < R) (hKminus : 0 < Kminus) (hKmp : Kminus ≤ Kplus)
    (Kf_lb Kin_lb M_lb K_lb : ℝ) : CutsData :=
  mkCutsData_paper H Jsp H0 10 R Kminus Kplus hH hJsp hH0 hR hKminus hKmp
    Kf_lb
    H 0 0 0 0 (200 * (H + 7) + 1) 0 21
    (max (22 + 220 * (H + 10)) Kin_lb)
    (max (paperKh Kf_lb (200 * (H + 7) + 1) + 200 * (H + 7)) M_lb)
    K_lb

section FinalCutsLemmas

variable (H Jsp H0 R Kminus Kplus : ℝ)
  (hH : 6 ≤ H) (hJsp : 4 ≤ Jsp) (hH0 : 8 ≤ H0)
  (hR : 0 < R) (hKminus : 0 < Kminus) (hKmp : Kminus ≤ Kplus)
  (Kf_lb Kin_lb M_lb K_lb : ℝ)

lemma mkCutsData_final_H :
    (mkCutsData_final H Jsp H0 R Kminus Kplus hH hJsp hH0 hR hKminus hKmp
      Kf_lb Kin_lb M_lb K_lb).H = H := rfl

lemma mkCutsData_final_Jsp :
    (mkCutsData_final H Jsp H0 R Kminus Kplus hH hJsp hH0 hR hKminus hKmp
      Kf_lb Kin_lb M_lb K_lb).Jsp = Jsp := rfl

lemma mkCutsData_final_H0 :
    (mkCutsData_final H Jsp H0 R Kminus Kplus hH hJsp hH0 hR hKminus hKmp
      Kf_lb Kin_lb M_lb K_lb).H0 = H0 := rfl

lemma mkCutsData_final_Jf :
    (mkCutsData_final H Jsp H0 R Kminus Kplus hH hJsp hH0 hR hKminus hKmp
      Kf_lb Kin_lb M_lb K_lb).Jf = H :=
  max_self H

lemma mkCutsData_final_R :
    (mkCutsData_final H Jsp H0 R Kminus Kplus hH hJsp hH0 hR hKminus hKmp
      Kf_lb Kin_lb M_lb K_lb).R = R := rfl

lemma mkCutsData_final_Kminus :
    (mkCutsData_final H Jsp H0 R Kminus Kplus hH hJsp hH0 hR hKminus hKmp
      Kf_lb Kin_lb M_lb K_lb).Kminus = Kminus := rfl

lemma mkCutsData_final_Kplus :
    (mkCutsData_final H Jsp H0 R Kminus Kplus hH hJsp hH0 hR hKminus hKmp
      Kf_lb Kin_lb M_lb K_lb).Kplus = Kplus := rfl

lemma le_mkCutsData_final_Kf :
    Kf_lb ≤ (mkCutsData_final H Jsp H0 R Kminus Kplus hH hJsp hH0 hR hKminus hKmp
      Kf_lb Kin_lb M_lb K_lb).Kf :=
  le_max_right 1 Kf_lb

lemma mkCutsData_final_Kc_ge21 :
    21 ≤ (mkCutsData_final H Jsp H0 R Kminus Kplus hH hJsp hH0 hR hKminus hKmp
      Kf_lb Kin_lb M_lb K_lb).Kc :=
  le_max_right 1 21

lemma mkCutsData_final_Kh_hot :
    let C := mkCutsData_final H Jsp H0 R Kminus Kplus hH hJsp hH0 hR hKminus hKmp
      Kf_lb Kin_lb M_lb K_lb
    200 * (C.Jf + 7) + 1 ≤ C.Kh := by
  dsimp only
  rw [mkCutsData_final_Jf]
  exact le_max_right _ _

lemma mkCutsData_final_Kh_cut {ν : ℝ} {ρ : ℕ} (hν1 : 2 / 3 < ν) (hpL : pExp ρ < ν⁻¹) :
    let C := mkCutsData_final H Jsp H0 R Kminus Kplus hH hJsp hH0 hR hKminus hKmp
      Kf_lb Kin_lb M_lb K_lb
    20 * (C.Jf + 2 * pExp ρ + 4) + 7 ≤ C.Kh :=
  cutsData_kh_cut_of_hot_cut
    (mkCutsData_final H Jsp H0 R Kminus Kplus hH hJsp hH0 hR hKminus hKmp
      Kf_lb Kin_lb M_lb K_lb) hν1 hpL
    (mkCutsData_final_Kh_hot H Jsp H0 R Kminus Kplus hH hJsp hH0 hR hKminus hKmp
      Kf_lb Kin_lb M_lb K_lb)

lemma mkCutsData_final_Kin_ge_pin :
    let C := mkCutsData_final H Jsp H0 R Kminus Kplus hH hJsp hH0 hR hKminus hKmp
      Kf_lb Kin_lb M_lb K_lb
    22 + 220 * (C.H + 10) ≤ C.Kin :=
  (le_max_left _ _).trans (le_max_right _ _)

lemma le_mkCutsData_final_Kin :
    Kin_lb ≤ (mkCutsData_final H Jsp H0 R Kminus Kplus hH hJsp hH0 hR hKminus hKmp
      Kf_lb Kin_lb M_lb K_lb).Kin :=
  (le_max_right _ _).trans (le_max_right _ _)

lemma mkCutsData_final_M_hot :
    let C := mkCutsData_final H Jsp H0 R Kminus Kplus hH hJsp hH0 hR hKminus hKmp
      Kf_lb Kin_lb M_lb K_lb
    C.Kh + 200 * (C.Jf + 7) ≤ C.M := by
  dsimp only
  rw [mkCutsData_final_Jf]
  exact (le_max_left _ _).trans (le_max_right _ _)

lemma le_mkCutsData_final_M :
    M_lb ≤ (mkCutsData_final H Jsp H0 R Kminus Kplus hH hJsp hH0 hR hKminus hKmp
      Kf_lb Kin_lb M_lb K_lb).M :=
  (le_max_right _ _).trans (le_max_right _ _)

lemma le_mkCutsData_final_K :
    K_lb ≤ (mkCutsData_final H Jsp H0 R Kminus Kplus hH hJsp hH0 hR hKminus hKmp
      Kf_lb Kin_lb M_lb K_lb).K :=
  (le_max_right _ _).trans (le_max_right _ _)

end FinalCutsLemmas

end PaperOrderCuts

end ThermoBlowup.Dyn.Final
