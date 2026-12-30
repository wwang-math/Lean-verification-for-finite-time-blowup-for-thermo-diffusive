/-
# Lemma `cutv3:overlap`, III: the recut is the matching zero of the larger cut

The assembled profile of the cut `Ẑ = 6 log βh` at the physical `β` (`asmFF`, from the cold
solution of the shifted constant, the middle and the hot solutions of the cut `Ẑ`), and the main
recut theorem `recut_core`: at the matching zero `y` of the standard cut, the recut parameters
`ŷ = rcY` lie in the matching box of the cut `Ẑ`, solve its five matching equations, and the
assembled profile of the cut `Ẑ` at `ŷ` is the assembled profile of the standard cut at `y`.
-/
import ThermoBlowup.RecutZero

open Real Set Filter Topology MeasureTheory intervalIntegral

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

/-! ### The assembled profile at a fixed cut -/

section FixedCut

variable (K K' : ℝ → ℝ → ℝ) (β βh ν : ℝ) (y : V5)

/-- The cold piece of the cut `Ẑ = cutZ βh` at the physical `β`: the cold solution of the shifted
constant `c₀ + d` at the shifted Kummer zero `z + d` (`d = Ẑ - Z`) and `θ = Ẑy₅`. -/
noncomputable def cPieceF : Fun4 :=
  coldSol K K' ν (innerC0 + (cutZ βh - cutZ β)) β y.2.2.2.1 (y.2.2.1 + (cutZ βh - cutZ β))
    (cutZ βh * y.2.2.2.2)

/-- The assembled fuel of the cut `Ẑ` (cold, middle and hot solutions of the cut `Ẑ`). -/
noncomputable def asmFF : ℝ → ℝ :=
  glue3 (aEll βh y) (aR βh y) (fun ξ => β * ν * (cPieceF K K' β βh ν y).1 ξ)
    (fun ξ => (mPiece K βh ν y).1 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1))) (hPiece K βh ν y).1

/-- Its derivative. -/
noncomputable def asmFF' : ℝ → ℝ :=
  glue3 (aEll βh y) (aR βh y) (fun ξ => β * ν * (cPieceF K K' β βh ν y).2.1 ξ)
    (fun ξ => Pstar y.2.2.2.1 * (mPiece K βh ν y).2.1 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1)))
    (hPiece K βh ν y).2.1

/-- The assembled temperature of the cut `Ẑ`. -/
noncomputable def asmWF : ℝ → ℝ :=
  glue3 (aEll βh y) (aR βh y) (cPieceF K K' β βh ν y).2.2.1
    (fun ξ => log (ν * Pstar y.2.2.2.1 ^ 2 / 2) -
      (mPiece K βh ν y).1 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1)) +
      (mPiece K βh ν y).2.2.1 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1)))
    (hPiece K βh ν y).2.2.1

/-- Its derivative. -/
noncomputable def asmWF' : ℝ → ℝ :=
  glue3 (aEll βh y) (aR βh y) (cPieceF K K' β βh ν y).2.2.2
    (fun ξ => Pstar y.2.2.2.1 * (-(mPiece K βh ν y).2.1 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1)) +
      (mPiece K βh ν y).2.2.2 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1))))
    (hPiece K βh ν y).2.2.2

end FixedCut

/-- **At the standard cut the fixed-cut profile is the standard one.** -/
theorem asmFF_self (K K' : ℝ → ℝ → ℝ) (β ν : ℝ) (y : V5) :
    asmFF K K' β β ν y = asmF K K' β ν y ∧ asmFF' K K' β β ν y = asmF' K K' β ν y ∧
      asmWF K K' β β ν y = asmW K K' β ν y ∧ asmWF' K K' β β ν y = asmW' K K' β ν y := by
  simp only [asmFF, asmFF', asmWF, asmWF', asmF, asmF', asmW, asmW', cPieceF, cPiece, sub_self,
    add_zero, and_self]

lemma asmFF_cold {β βh ν ξ : ℝ} {y : V5} (h : ξ ≤ aEll βh y) :
    asmFF K K' β βh ν y ξ = β * ν * (cPieceF K K' β βh ν y).1 ξ ∧
      asmFF' K K' β βh ν y ξ = β * ν * (cPieceF K K' β βh ν y).2.1 ξ ∧
      asmWF K K' β βh ν y ξ = (cPieceF K K' β βh ν y).2.2.1 ξ ∧
      asmWF' K K' β βh ν y ξ = (cPieceF K K' β βh ν y).2.2.2 ξ := by
  unfold asmFF asmFF' asmWF asmWF'
  simp only [glue3_left h]
  all_goals trivial

lemma asmFF_mid {β βh ν ξ : ℝ} {y : V5} (h1 : aEll βh y < ξ) (h2 : ξ ≤ aR βh y) :
    asmFF K K' β βh ν y ξ = (mPiece K βh ν y).1 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1)) ∧
      asmFF' K K' β βh ν y ξ =
        Pstar y.2.2.2.1 * (mPiece K βh ν y).2.1 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1)) ∧
      asmWF K K' β βh ν y ξ = log (ν * Pstar y.2.2.2.1 ^ 2 / 2) -
        (mPiece K βh ν y).1 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1)) +
        (mPiece K βh ν y).2.2.1 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1)) ∧
      asmWF' K K' β βh ν y ξ =
        Pstar y.2.2.2.1 * (-(mPiece K βh ν y).2.1 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1)) +
          (mPiece K βh ν y).2.2.2 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1))) := by
  unfold asmFF asmFF' asmWF asmWF'
  simp only [glue3_mid h1 h2]
  all_goals trivial

lemma asmFF_hot {β βh ν ξ : ℝ} {y : V5} (hℓR : aEll βh y ≤ aR βh y) (h : aR βh y < ξ) :
    asmFF K K' β βh ν y ξ = (hPiece K βh ν y).1 ξ ∧
      asmFF' K K' β βh ν y ξ = (hPiece K βh ν y).2.1 ξ ∧
      asmWF K K' β βh ν y ξ = (hPiece K βh ν y).2.2.1 ξ ∧
      asmWF' K K' β βh ν y ξ = (hPiece K βh ν y).2.2.2 ξ := by
  unfold asmFF asmFF' asmWF asmWF'
  simp only [glue3_right hℓR h]
  all_goals trivial

/-! ### The cold data of the cut `Ẑ` -/

lemma ellZ_shift' (β βh a : ℝ) :
    ellZ (innerC0 + (cutZ βh - cutZ β)) (cutZ β) a = ellZ innerC0 (cutZ βh) a := by
  unfold ellZ; ring

lemma cL1F_eq (K K' : ℝ → ℝ → ℝ) (ν β βh a z θ : ℝ) :
    cL1F K K' ν β βh a z θ =
      log ((coldSol K K' ν (innerC0 + (cutZ βh - cutZ β)) β a (z + (cutZ βh - cutZ β)) θ).1
          (ellZ innerC0 (cutZ βh) a) /
        (-UKc' K K' ν innerC0 a z (xiM innerC0 a z) * (z + cutZ βh) / Pstar a)) := by
  have e2 : z + (cutZ βh - cutZ β) + cutZ β = z + cutZ βh := by ring
  unfold cL1F cL1
  rw [ellZ_shift', UKc'_shift, xiM_shift, e2]

lemma cL2F_eq (K K' : ℝ → ℝ → ℝ) (ν β βh a z θ : ℝ) :
    cL2F K K' ν β βh a z θ =
      (z + cutZ βh) *
        (-(coldSol K K' ν (innerC0 + (cutZ βh - cutZ β)) β a (z + (cutZ βh - cutZ β)) θ).2.1
            (ellZ innerC0 (cutZ βh) a) /
          (coldSol K K' ν (innerC0 + (cutZ βh - cutZ β)) β a (z + (cutZ βh - cutZ β)) θ).1
            (ellZ innerC0 (cutZ βh) a)) / Pstar a - 1 := by
  have e2 : z + (cutZ βh - cutZ β) + cutZ β = z + cutZ βh := by ring
  unfold cL2F cL2
  rw [ellZ_shift', e2]

lemma cL3F_eq (K K' : ℝ → ℝ → ℝ) (ν β βh a z θ : ℝ) :
    cL3F K K' ν β βh a z θ =
      (coldSol K K' ν (innerC0 + (cutZ βh - cutZ β)) β a (z + (cutZ βh - cutZ β)) θ).2.2.2
        (ellZ innerC0 (cutZ βh) a) / Pstar a - 1 := by
  unfold cL3F cL3
  rw [ellZ_shift']

lemma cGF_eq (K K' : ℝ → ℝ → ℝ) (ν β βh a z θ : ℝ) :
    cGF K K' ν β βh a z θ =
      β * ∫ ξ in (0 : ℝ)..ellZ innerC0 (cutZ βh) a, (ξ - 1) *
        exp ((coldSol K K' ν (innerC0 + (cutZ βh - cutZ β)) β a (z + (cutZ βh - cutZ β)) θ).2.2.1
          ξ) *
        (coldSol K K' ν (innerC0 + (cutZ βh - cutZ β)) β a (z + (cutZ βh - cutZ β)) θ).1 ξ := by
  unfold cGF cG
  rw [ellZ_shift']

/-! ### The recut theorem -/

set_option maxHeartbeats 64000000 in
/-- **Lemma `cutv3:overlap` (outward recut).** At the matching zero `y` of the standard cut, with
the regional facts (`AsmFacts`, `RelFacts`), the standard cold and hot solutions in their classes,
the vanishing localized centroid, and the regional constructions of the cut
`Ẑ ∈ (Z, Z + 1/2]` (the hot regime of the cut `Ẑ` on the box, the cold solutions of the shifted
constant), the recut parameters `ŷ = (λ̂, ŝ, η_z, a, θ̂/Ẑ)` lie in the matching box of the cut `Ẑ`
and solve its five matching equations, and the assembled profile of the cut `Ẑ` at `ŷ` is the
assembled profile of the standard cut at `y`. -/
theorem recut_core {β βh ν : ℝ} {y : V5} (F : AsmFacts K K' β ν y) (G : RelFacts K K' β ν y)
    (hd0 : 0 < cutZ βh - cutZ β) (hd1 : cutZ βh - cutZ β ≤ 1 / 2)
    (hC : ColdRegionSol K K' ν innerC0 β y.2.2.2.1 y.2.2.1 (cutZ β * y.2.2.2.2)
      (cPiece K K' β ν y).1 (cPiece K K' β ν y).2.1 (cPiece K K' β ν y).2.2.1
      (cPiece K K' β ν y).2.2.2)
    (hH : HotRegionSol ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) innerC0 β y.1 y.2.1
      (hPiece K β ν y).1 (hPiece K β ν y).2.1 (hPiece K β ν y).2.2.1 (hPiece K β ν y).2.2.2)
    (hθ : |cutZ β * y.2.2.2.2 - mThc K K' β ν| ≤ 30 * (10 ^ 25 * asmEps K K' β ν * cutZ β))
    (hcent : ∫ ξ in (0 : ℝ)..2,
      (ξ - 1) * (1 / ν * exp (asmW K K' β ν y ξ) * asmF K K' β ν y ξ) = 0)
    (hxi : 0 < xiM innerC0 y.2.2.2.1 y.2.2.1)
    (hk : 0 < -UKc' K K' ν innerC0 y.2.2.2.1 y.2.2.1 (xiM innerC0 y.2.2.2.1 y.2.2.1))
    (hz : |y.2.2.1 - innerC0| ≤ 1) (haw : |y.2.2.2.1 - mAc K K' β ν| ≤ 1)
    (hreg : ∀ lam s, lam ∈ Icc (9 / 10 : ℝ) (11 / 10) → s ∈ Icc (-1 : ℝ) 1 →
      HotReg 1000 innerC0 βh ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) lam s)
    (hcold : ∀ θ, |θ - mThcF K K' β βh ν| ≤ 1 → ∃ U U' w w' : ℝ → ℝ,
      ColdRegionSol K K' ν (innerC0 + (cutZ βh - cutZ β)) β y.2.2.2.1
        (y.2.2.1 + (cutZ βh - cutZ β)) θ U U' w w' ∧
      ColdRegionEdge K K' ν (innerC0 + (cutZ βh - cutZ β)) β y.2.2.2.1
        (y.2.2.1 + (cutZ βh - cutZ β)) θ U U' w w') :
    rcY K K' β βh ν y ∈ (matchDataF K K' β βh ν).box ∧
      (matchDataF K K' β βh ν).Gt (rcY K K' β βh ν y) = 0 ∧
      ∀ ξ ≥ 0, asmFF K K' β βh ν (rcY K K' β βh ν y) ξ = asmF K K' β ν y ξ ∧
        asmFF' K K' β βh ν (rcY K K' β βh ν y) ξ = asmF' K K' β ν y ξ ∧
        asmWF K K' β βh ν (rcY K K' β βh ν y) ξ = asmW K K' β ν y ξ ∧
        asmWF' K K' β βh ν (rcY K K' β βh ν y) ξ = asmW' K K' β ν y ξ := by
  obtain ⟨hℓ0, hℓℓ, hRR, hR2, -, -, -, -, eXiℓ, eXiR⟩ := F.recut_geom hd0 hd1
  obtain ⟨hf0, -, hlamZ⟩ := F.recut_lam G hd0 hd1
  have hs : |rcS K K' β βh ν y| ≤ 1 := (F.recut_s G hd0 hd1).trans (by norm_num)
  obtain ⟨hθ1, -, -⟩ := F.recut_theta hC hθ hd0 hd1
  have hb := F.hβ
  have hν0 : 0 < ν := by linarith [F.hν.1]
  have ha0 : 0 < y.2.2.2.1 := by linarith [F.ha]
  have hP := F.Pb_pos
  have hZ := F.Z_ge
  have hℓ1 := F.hℓ1
  have hR1 := F.hR1
  have hZh : 0 < cutZ βh := by linarith
  have hZ1 : 1 ≤ cutZ βh := by linarith
  have hlam1 : |rcLam K K' β βh ν y - 1| ≤ 1 / 10 := by
    have : |rcLam K K' β βh ν y - 1| ≤ |rcLam K K' β βh ν y - 1| * cutZ βh :=
      le_mul_of_one_le_right (abs_nonneg _) hZ1
    linarith
  have hlamI : rcLam K K' β βh ν y ∈ Icc (9 / 10 : ℝ) (11 / 10) :=
    ⟨by linarith [(abs_le.mp hlam1).1], by linarith [(abs_le.mp hlam1).2]⟩
  have hsI : rcS K K' β βh ν y ∈ Icc (-1 : ℝ) 1 := ⟨(abs_le.mp hs).1, (abs_le.mp hs).2⟩
  have hlam0 : 0 < rcLam K K' β βh ν y := by linarith [hlamI.1]
  -- the box
  have hY5 : cutZ βh * (rcY K K' β βh ν y).2.2.2.2 = asmW K K' β ν y (rcEll βh y) := by
    show cutZ βh * (asmW K K' β ν y (rcEll βh y) / cutZ βh) = _
    field_simp
  have hbox : rcY K K' β βh ν y ∈ (matchDataF K K' β βh ν).box := by
    refine ⟨hlam1, hs, hz, haw, ?_⟩
    show |asmW K K' β ν y (rcEll βh y) / cutZ βh - mThcF K K' β βh ν / cutZ βh| ≤ 1 / cutZ βh
    rw [← sub_div, abs_div, abs_of_pos hZh]
    exact div_le_div_of_nonneg_right hθ1 hZh.le
  refine ⟨hbox, ?_⟩
  -- the hot problem of the cut `Ẑ`
  have hreg' := hreg _ _ hlamI hsI
  have hN := hotSol_spec hreg'
  have hfR : asmF K K' β ν y (rcR βh y) =
      hotA βh (rcLam K K' β βh ν y) (rcS K K' β βh ν y) := by
    unfold hotA
    have e : rcLam K K' β βh ν y * (cutZ βh - rcS K K' β βh ν y) =
        thetaInv (asmF K K' β ν y (rcR βh y)) := by
      unfold rcS; field_simp; ring
    rw [e, innerTheta_thetaInv hf0]
  have hlog2 : 2 * log (rcLam K K' β βh ν y) = asmF K K' β ν y (rcR βh y) +
      asmW K K' β ν y (rcR βh y) - log (ν * Pstar y.2.2.2.1 ^ 2 / 2) := by
    unfold rcLam; rw [log_exp]; ring
  have hwR : asmW K K' β ν y (rcR βh y) =
      hotwp ν y.2.2.2.1 βh (rcLam K K' β βh ν y) (rcS K K' β βh ν y) := by
    unfold hotwp hotq
    rw [← hfR]
    have hA : 0 < ν * Pstar y.2.2.2.1 ^ 2 / 2 := by positivity
    have hl2 : rcLam K K' β βh ν y ^ 2 = exp (asmF K K' β ν y (rcR βh y) +
        asmW K K' β ν y (rcR βh y) - log (ν * Pstar y.2.2.2.1 ^ 2 / 2)) := by
      unfold rcLam; rw [← exp_nat_mul]; congr 1; push_cast; ring
    have e : ν * Pstar y.2.2.2.1 ^ 2 * (rcLam K K' β βh ν y ^ 2 *
        exp (-asmF K K' β ν y (rcR βh y)) / 2) = exp (asmW K K' β ν y (rcR βh y)) := by
      rw [hl2]
      have e1 : exp (asmF K K' β ν y (rcR βh y) + asmW K K' β ν y (rcR βh y) -
          log (ν * Pstar y.2.2.2.1 ^ 2 / 2)) * exp (-asmF K K' β ν y (rcR βh y)) =
          exp (asmW K K' β ν y (rcR βh y)) / (ν * Pstar y.2.2.2.1 ^ 2 / 2) := by
        rw [← exp_add, show asmF K K' β ν y (rcR βh y) + asmW K K' β ν y (rcR βh y) -
          log (ν * Pstar y.2.2.2.1 ^ 2 / 2) + -asmF K K' β ν y (rcR βh y) =
          asmW K K' β ν y (rcR βh y) - log (ν * Pstar y.2.2.2.1 ^ 2 / 2) by ring,
          exp_sub, exp_log hA]
      rw [show ν * Pstar y.2.2.2.1 ^ 2 * (exp (asmF K K' β ν y (rcR βh y) +
          asmW K K' β ν y (rcR βh y) - log (ν * Pstar y.2.2.2.1 ^ 2 / 2)) *
          exp (-asmF K K' β ν y (rcR βh y)) / 2) =
          (ν * Pstar y.2.2.2.1 ^ 2 / 2) * (exp (asmF K K' β ν y (rcR βh y) +
          asmW K K' β ν y (rcR βh y) - log (ν * Pstar y.2.2.2.1 ^ 2 / 2)) *
          exp (-asmF K K' β ν y (rcR βh y))) by ring, e1]
      field_simp
    rw [e, log_exp]
  have hα : mMu K ν y.2.2.2.1 y.2.2.1 / y.2.2.2.1 ≤ 1 := by
    rw [div_le_one ha0]; linarith [F.hμ.2, F.hμ.1]
  have HI := recut_hot hH hN F.ode F.fpos (by linarith [F.hℓ1, F.hR1]) F.hR1 hRR hα
    (F.recut_hot_delta hd1) hfR hwR
  obtain ⟨HI0, HI1, HI2, HI3⟩ := HI (rcR βh y) le_rfl
  -- the middle problem of the cut `Ẑ`
  have HZ := hreg'.zoneHyp
  have hX := zoneAt_spec hreg'
  have hRdef : hotR innerC0 βh y.2.2.2.1 = rcR βh y := rfl
  have hzA : zA (rcLam K K' β βh ν y) (cutZ βh) (rcS K K' β βh ν y) =
      asmF K K' β ν y (rcR βh y) := by rw [hfR]; rfl
  have ZI := recut_zone HZ hX F.ode (by rw [eXiℓ]; exact hℓ0.le) (by rw [eXiR, hzA])
    (by
      rw [eXiR, hzA]
      unfold hotU
      rw [hRdef, HI0, HI1]
      field_simp)
    (by rw [eXiR]; linarith)
    (by
      rw [eXiR, hzA]
      unfold hotU hotPp
      rw [hRdef, HI0, HI1, HI3]
      field_simp
      ring)
  -- the cold problem of the cut `Ẑ`
  obtain ⟨hNc, -⟩ := coldSol_spec (hcold (asmW K K' β ν y (rcEll βh y)) hθ1)
  have hq' : 800 * β * coldQ ν y.2.2.2.1 (cutZ β * y.2.2.2.2) ≤ 1 := by
    have hq := F.hq
    have hβ28 : (10 : ℝ) ^ 28 ≤ β := by
      have h7 : (1 : ℝ) ≤ cutZ β ^ 7 := one_le_pow₀ (by linarith)
      linarith [F.hbig]
    have h1 : 800 * β * coldQ ν y.2.2.2.1 (cutZ β * y.2.2.2.2) ≤ 800 * β * (10 ^ 4 / β ^ 6) :=
      mul_le_mul_of_nonneg_left hq (by positivity)
    have h2 : 800 * β * (10 ^ 4 / β ^ 6) = 8 * 10 ^ 6 / β ^ 5 := by field_simp; ring
    have h3 : 8 * 10 ^ 6 / β ^ 5 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (10 : ℝ) ^ 28 ≤ β ^ 5 := hβ28.trans (le_self_pow₀ (by linarith) (by norm_num))
      linarith
    linarith
  have CI := recut_cold hC hNc F.ode hb hν0 ha0 hq' hℓ0 hℓℓ
  have hcP : cPieceF K K' β βh ν (rcY K K' β βh ν y) =
      coldSol K K' ν (innerC0 + (cutZ βh - cutZ β)) β y.2.2.2.1 (y.2.2.1 + (cutZ βh - cutZ β))
        (asmW K K' β ν y (rcEll βh y)) := by
    show coldSol K K' ν (innerC0 + (cutZ βh - cutZ β)) β y.2.2.2.1
      (y.2.2.1 + (cutZ βh - cutZ β)) (cutZ βh * (rcY K K' β βh ν y).2.2.2.2) = _
    rw [hY5]
  set U := coldSol K K' ν (innerC0 + (cutZ βh - cutZ β)) β y.2.2.2.1
    (y.2.2.1 + (cutZ βh - cutZ β)) (asmW K K' β ν y (rcEll βh y)) with hUdef
  set X := zoneAt 1000 innerC0 βh ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1)
    (rcLam K K' β βh ν y) (rcS K K' β βh ν y) with hXdef
  -- the values at the cold interface
  obtain ⟨CU, CU', Cw, Cw'⟩ := CI (rcEll βh y) ⟨hℓ0.le, le_rfl⟩
  obtain ⟨ZF, ZF', ZD, ZD'⟩ := ZI (-cutZ βh) ⟨le_rfl, by linarith⟩
  rw [eXiℓ] at ZF ZF' ZD ZD'
  have hU0 : 0 < U.1 (rcEll βh y) := by
    rw [CU]; exact div_pos (F.fpos _ hℓ0.le) (mul_pos hb hν0)
  have hhz : 0 < (matchDataF K K' β βh ν).hh (rcY K K' β βh ν y) := by
    show 0 < y.2.2.1 + cutZ βh
    have := (abs_le.mp hz).1
    have hc := innerC0_bounds
    linarith
  have hM := match_of_values (matchDataF K K' β βh ν) (rcY K K' β βh ν y)
    (P := Pstar y.2.2.2.1) (b := β * ν)
    (k := -UKc' K K' ν innerC0 y.2.2.2.1 y.2.2.1 (xiM innerC0 y.2.2.2.1 y.2.2.1))
    (U₀ := U.1 (rcEll βh y)) (U₁ := U.2.1 (rcEll βh y)) (W₀ := U.2.2.1 (rcEll βh y))
    (W₁ := U.2.2.2 (rcEll βh y)) (F₀ := X.1 (-cutZ βh)) (F₁ := X.2.1 (-cutZ βh))
    (D₀ := X.2.2.1 (-cutZ βh)) (D₁ := X.2.2.2 (-cutZ βh))
    hP (mul_pos hb hν0) hk hU0 hhz hlam0
    (by
      show cL1F K K' ν β βh y.2.2.2.1 y.2.2.1 (cutZ βh * (rcY K K' β βh ν y).2.2.2.2) = _
      rw [cL1F_eq, hY5]; rfl)
    (by
      show cL2F K K' ν β βh y.2.2.2.1 y.2.2.1 (cutZ βh * (rcY K K' β βh ν y).2.2.2.2) = _
      rw [cL2F_eq, hY5]; rfl)
    (by
      show cL3F K K' ν β βh y.2.2.2.1 y.2.2.1 (cutZ βh * (rcY K K' β βh ν y).2.2.2.2) = _
      rw [cL3F_eq, hY5]; rfl)
    rfl rfl rfl rfl
    (cold_flux_normalization hb hν0 ha0 hxi hk)
    (by rw [CU, ZF]; field_simp)
    (by rw [CU', ZF']; field_simp)
    (by
      show U.2.2.1 (rcEll βh y) = log (ν * Pstar y.2.2.2.1 ^ 2 / 2) - X.1 (-cutZ βh) +
        X.2.2.1 (-cutZ βh)
      rw [Cw, ZF, ZD]; ring)
    (by rw [Cw', ZF', ZD']; field_simp; ring)
    (by show cutZ βh * (rcY K K' β βh ν y).2.2.2.2 = _; rw [hY5, Cw])
  obtain ⟨hG1, hG2, hG3, hG4⟩ := hM
  -- the fifth equation: the localized centroid
  set g : ℝ → ℝ := fun ξ => (ξ - 1) * (1 / ν * exp (asmW K K' β ν y ξ) * asmF K K' β ν y ξ)
    with hgdef
  have hgc : ContinuousOn g (Icc 0 2) := by
    intro ξ hξ
    obtain ⟨o1, -, o3, -⟩ := F.ode ξ hξ.1
    exact ((continuousAt_id.sub continuousAt_const).mul ((continuousAt_const.mul
      o3.continuousAt.rexp).mul o1.continuousAt)).continuousWithinAt
  have hℓ2 : rcEll βh y ≤ 2 := by linarith
  have i1 : IntervalIntegrable g volume 0 (rcEll βh y) :=
    (hgc.mono (Icc_subset_Icc le_rfl hℓ2)).intervalIntegrable_of_Icc hℓ0.le
  have i2 : IntervalIntegrable g volume (rcEll βh y) (rcR βh y) :=
    (hgc.mono (Icc_subset_Icc hℓ0.le hR2)).intervalIntegrable_of_Icc (by linarith)
  have i3 : IntervalIntegrable g volume (rcR βh y) 2 :=
    (hgc.mono (Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc hR2
  have hsplit : (∫ ξ in (0 : ℝ)..2, g ξ) = (∫ ξ in (0 : ℝ)..rcEll βh y, g ξ) +
      (∫ ξ in (rcEll βh y)..(rcR βh y), g ξ) + ∫ ξ in (rcR βh y)..2, g ξ := by
    rw [intervalIntegral.integral_add_adjacent_intervals i1 i2,
      intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3]
  have icold : cGF K K' ν β βh y.2.2.2.1 y.2.2.1 (cutZ βh * (rcY K K' β βh ν y).2.2.2.2) =
      ∫ ξ in (0 : ℝ)..rcEll βh y, g ξ := by
    rw [cGF_eq, hY5, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro ξ hξ
    have hξ' : ξ ∈ uIcc 0 (rcEll βh y) := hξ
    rw [uIcc_of_le hℓ0.le] at hξ'
    obtain ⟨c1, -, c3, -⟩ := CI ξ hξ'
    simp only [hgdef]
    show β * ((ξ - 1) * exp (U.2.2.1 ξ) * U.1 ξ) = _
    rw [c1, c3]
    field_simp
  have imid : zMid 1000 innerC0 βh ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1)
      (rcLam K K' β βh ν y) (rcS K K' β βh ν y) = ∫ ξ in (rcEll βh y)..(rcR βh y), g ξ := by
    unfold zMid
    rw [← middle_centroid hP hν0]
    apply intervalIntegral.integral_congr
    intro ξ hξ0
    have hξ : ξ ∈ uIcc (rcEll βh y) (rcR βh y) := hξ0
    rw [uIcc_of_le (by linarith)] at hξ
    have hη : innerC0 + Pstar y.2.2.2.1 * (ξ - 1) ∈ Icc (-cutZ βh) (cutZ βh) := by
      obtain ⟨-, -, -, -, -, -, eℓ, eR, -, -⟩ := F.recut_geom hd0 hd1
      constructor
      · rw [← eℓ]
        have := mul_le_mul_of_nonneg_left (sub_le_sub_right hξ.1 1) hP.le; linarith
      · rw [← eR]
        have := mul_le_mul_of_nonneg_left (sub_le_sub_right hξ.2 1) hP.le; linarith
    have hxi' : zXi (Pstar y.2.2.2.1) innerC0 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1)) = ξ := by
      unfold zXi; field_simp; ring
    obtain ⟨z1, -, z3, -⟩ := ZI _ hη
    rw [hxi'] at z1 z3
    simp only [hgdef]
    rw [z1, z3]
    congr 3
    ring
  have ihot : hotCent 1000 innerC0 βh ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1)
      (rcLam K K' β βh ν y) (rcS K K' β βh ν y) = ∫ ξ in (rcR βh y)..2, g ξ := by
    unfold hotCent
    rw [hRdef, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro ξ hξ
    rw [uIcc_of_le hR2] at hξ
    obtain ⟨h1, -, h3, -⟩ := HI ξ hξ.1
    simp only [hgdef]
    rw [h1, h3]
    ring
  have hG5 : (matchDataF K K' β βh ν).G5 (rcY K K' β βh ν y) = 0 := by
    have e : (matchDataF K K' β βh ν).G5 (rcY K K' β βh ν y) =
        mG5F K K' β βh ν (rcY K K' β βh ν y) := by
      show (rcY K K' β βh ν y).1 * ((rcY K K' β βh ν y).2.1 - innerC0) + innerC0 +
        (mG5F K K' β βh ν (rcY K K' β βh ν y) - ((rcY K K' β βh ν y).1 *
          ((rcY K K' β βh ν y).2.1 - innerC0) + innerC0)) = _
      ring
    rw [e]
    show cGF K K' ν β βh y.2.2.2.1 y.2.2.1 (cutZ βh * (rcY K K' β βh ν y).2.2.2.2) +
      zMid 1000 innerC0 βh ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1)
        (rcLam K K' β βh ν y) (rcS K K' β βh ν y) +
      hotCent 1000 innerC0 βh ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1)
        (rcLam K K' β βh ν y) (rcS K K' β βh ν y) = 0
    rw [icold, imid, ihot, ← hsplit]
    exact hcent
  refine ⟨?_, ?_⟩
  · show ((matchDataF K K' β βh ν).G4 (rcY K K' β βh ν y),
      (matchDataF K K' β βh ν).G5 (rcY K K' β βh ν y),
      (matchDataF K K' β βh ν).Z * (matchDataF K K' β βh ν).G2 (rcY K K' β βh ν y),
      (matchDataF K K' β βh ν).G1 (rcY K K' β βh ν y),
      (matchDataF K K' β βh ν).G3 (rcY K K' β βh ν y) / (matchDataF K K' β βh ν).Z) =
      ((0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ))
    rw [hG4, hG5, hG2, hG1, hG3]
    simp
  -- the profile
  intro ξ hξ
  have hℓR' : aEll βh (rcY K K' β βh ν y) ≤ aR βh (rcY K K' β βh ν y) := by
    show rcEll βh y ≤ rcR βh y
    linarith
  rcases le_or_gt ξ (rcEll βh y) with h | h
  · obtain ⟨a1, a2, a3, a4⟩ := asmFF_cold (K := K) (K' := K') (β := β) (ν := ν)
      (y := rcY K K' β βh ν y) (show ξ ≤ aEll βh (rcY K K' β βh ν y) from h)
    rw [hcP] at a1 a2 a3 a4
    obtain ⟨c1, c2, c3, c4⟩ := CI ξ ⟨hξ, h⟩
    rw [a1, a2, a3, a4, c1, c2, c3, c4]
    refine ⟨by field_simp, by field_simp, rfl, rfl⟩
  · rcases le_or_gt ξ (rcR βh y) with h' | h'
    · obtain ⟨a1, a2, a3, a4⟩ := asmFF_mid (K := K) (K' := K') (β := β) (ν := ν)
        (y := rcY K K' β βh ν y) (show aEll βh (rcY K K' β βh ν y) < ξ from h)
        (show ξ ≤ aR βh (rcY K K' β βh ν y) from h')
      have hη : innerC0 + Pstar y.2.2.2.1 * (ξ - 1) ∈ Icc (-cutZ βh) (cutZ βh) := by
        obtain ⟨-, -, -, -, -, -, eℓ, eR, -, -⟩ := F.recut_geom hd0 hd1
        constructor
        · rw [← eℓ]
          have := mul_le_mul_of_nonneg_left (sub_le_sub_right h.le 1) hP.le; linarith
        · rw [← eR]
          have := mul_le_mul_of_nonneg_left (sub_le_sub_right h' 1) hP.le; linarith
      have hxi' : zXi (Pstar y.2.2.2.1) innerC0 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1)) = ξ := by
        unfold zXi; field_simp; ring
      obtain ⟨z1, z2, z3, z4⟩ := ZI _ hη
      rw [hxi'] at z1 z2 z3 z4
      have m1 : (mPiece K βh ν (rcY K K' β βh ν y)).1 = X.1 := rfl
      have m2 : (mPiece K βh ν (rcY K K' β βh ν y)).2.1 = X.2.1 := rfl
      have m3 : (mPiece K βh ν (rcY K K' β βh ν y)).2.2.1 = X.2.2.1 := rfl
      have m4 : (mPiece K βh ν (rcY K K' β βh ν y)).2.2.2 = X.2.2.2 := rfl
      have hPy : Pstar (rcY K K' β βh ν y).2.2.2.1 = Pstar y.2.2.2.1 := rfl
      rw [m1, hPy] at a1
      rw [m2, hPy] at a2
      rw [m1, m3, hPy] at a3
      rw [m2, m4, hPy] at a4
      rw [a1, a2, a3, a4, z1, z2, z3, z4]
      refine ⟨rfl, by field_simp, by ring, by field_simp; ring⟩
    · obtain ⟨a1, a2, a3, a4⟩ := asmFF_hot (K := K) (K' := K') (β := β) (ν := ν)
        (y := rcY K K' β βh ν y) hℓR' (show aR βh (rcY K K' β βh ν y) < ξ from h')
      obtain ⟨h1, h2, h3, h4⟩ := HI ξ h'.le
      exact ⟨a1.trans h1, a2.trans h2, a3.trans h3, a4.trans h4⟩

set_option maxHeartbeats 16000000 in
/-- **Lemma `cutv3:overlap` for the constructed family (outward recut).** For every sufficiently
large `β`, every `βh > β` with `log βh ≤ log β + 1/12` (so `0 < Ẑ - Z ≤ 1/2`), uniformly in
`ν ∈ [1/2, 1]`: at the matching zero `y` of the standard cut, the recut parameters `ŷ = rcY` lie
in the matching box of the cut `Ẑ = 6 log βh`, solve its five matching equations, and the
assembled profile of the cut `Ẑ` at `ŷ` is the assembled profile of the standard cut at `y`
(values and first derivatives on `[0, ∞)`). -/
theorem recut_zero (hF : ColdFamily K K') :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ βh : ℝ, β < βh → log βh ≤ log β + 1 / 12 →
      ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ y ∈ (matchData K K' β ν).box, (matchData K K' β ν).Gt y = 0 →
      rcY K K' β βh ν y ∈ (matchDataF K K' β βh ν).box ∧
      (matchDataF K K' β βh ν).Gt (rcY K K' β βh ν y) = 0 ∧
      ∀ ξ ≥ 0, asmFF K K' β βh ν (rcY K K' β βh ν y) ξ = asmF K K' β ν y ξ ∧
        asmFF' K K' β βh ν (rcY K K' β βh ν y) ξ = asmF' K K' β ν y ξ ∧
        asmWF K K' β βh ν (rcY K K' β βh ν y) ξ = asmW K K' β ν y ξ ∧
        asmWF' K K' β βh ν (rcY K K' β βh ν y) ξ = asmW' K K' β ν y ξ := by
  obtain ⟨βR, hRF⟩ := rel_facts hF
  obtain ⟨βM, hM⟩ := input_matching hF
  obtain ⟨βI, hI⟩ := input_facts hF
  obtain ⟨βF, hIF⟩ := input_factsF hF
  obtain ⟨βE, hE⟩ := hF.cold_region_edge innerC0 (10 ^ 4)
  obtain ⟨βU, hU⟩ := hF.cold_region_edge_unif (|innerC0| + 1) (10 ^ 4)
  obtain ⟨βA, hA⟩ := assembled_profile hF
  refine ⟨max (max (max βR βM) (max βI βF)) (max (max βE βU) βA), ?_⟩
  intro β hβ βh hββh hlog ν hν y hy hG
  have hβR : βR ≤ β := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_max_left _ _)) hβ
  have hβM : βM ≤ β := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_max_left _ _)) hβ
  have hβI : βI ≤ β := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_left _ _)) hβ
  have hβF : βF ≤ β := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_left _ _)) hβ
  have hβE : βE ≤ β := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_max_right _ _)) hβ
  have hβU : βU ≤ β := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_max_right _ _)) hβ
  have hβA : βA ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ
  obtain ⟨F, G⟩ := hRF β hβR ν hν y hy hG
  have I := hI β hβI ν hν
  have hb := F.hβ
  have hβh0 : 0 < βh := by linarith
  have hlogβ : log β < log βh := Real.log_lt_log hb hββh
  have hd0 : 0 < cutZ βh - cutZ β := by unfold cutZ; linarith
  have hd1 : cutZ βh - cutZ β ≤ 1 / 2 := by unfold cutZ; linarith
  have IF := hIF β hβF βh hβh0 (abs_le.mpr ⟨by linarith, by linarith⟩) ν hν
  -- the standard pieces
  obtain ⟨h1, h2, hz, ha, -, hθw⟩ := I.box_mem hy
  obtain ⟨-, haw, hzw, hq, -⟩ := I.cold_point ha hz hθw
  obtain ⟨hC, -⟩ := coldSol_spec (hE β hβE ν hν _ _ _ haw hzw hq)
  have hμ := I.hμ _ ha _ hz
  have hreg := I.hotBox.reg ha hμ.1 hμ.2 h1 h2
  have hH := hotSol_spec hreg
  -- the matching estimates and the centroid
  obtain ⟨huniq, hest, -, -⟩ := hM β hβM ν hν
  have hθ' : |y.2.1| + |y.2.2.1 - innerC0| + |cutZ β * y.2.2.2.2 - mThc K K' β ν| ≤
      30 * (10 ^ 25 * asmEps K K' β ν * cutZ β) := (hest y hy hG).2
  have hθ : |cutZ β * y.2.2.2.2 - mThc K K' β ν| ≤ 30 * (10 ^ 25 * asmEps K K' β ν * cutZ β) := by
    have := abs_nonneg y.2.1
    have := abs_nonneg (y.2.2.1 - innerC0)
    linarith
  obtain ⟨y', hy', hG', -, -, -, -, -, hcent, -⟩ := hA β hβA ν hν
  have hyy : y' = y := huniq.unique ⟨hy', hG'⟩ ⟨hy, hG⟩
  rw [hyy] at hcent
  -- the cold flux
  have ha0 : 0 < y.2.2.2.1 := by linarith [F.ha]
  have hP := F.Pb_pos
  have hxi : 0 < xiM innerC0 y.2.2.2.1 y.2.2.1 := by
    unfold xiM
    have h3 : -1 / Pstar y.2.2.2.1 ≤ (y.2.2.1 - innerC0) / Pstar y.2.2.2.1 :=
      div_le_div_of_nonneg_right (by linarith [(abs_le.mp hzw).1]) hP.le
    have h4 : 1 / Pstar y.2.2.2.1 < 1 := by rw [div_lt_one hP]; linarith [F.hPb]
    rw [neg_div] at h3
    linarith
  have h400 : (400 : ℝ) ≤ y.2.2.2.1 := by linarith [F.ha]
  have hk := (ColdFamily.edge_ivp_regime hF (c₀ := innerC0) (a := y.2.2.2.1) (z := y.2.2.1)
    (T := 0) hν h400 hzw le_rfl (by positivity)).1
  -- the regional constructions of the cut `Ẑ`
  have hμ' := IF.hμ _ ha _ hz
  have hreg' : ∀ lam s, lam ∈ Icc (9 / 10 : ℝ) (11 / 10) → s ∈ Icc (-1 : ℝ) 1 →
      HotReg 1000 innerC0 βh ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) lam s :=
    fun lam s hl hs => IF.hotBox.reg ha hμ'.1 hμ'.2 hl hs
  have hcold : ∀ θ, |θ - mThcF K K' β βh ν| ≤ 1 → ∃ U U' w w' : ℝ → ℝ,
      ColdRegionSol K K' ν (innerC0 + (cutZ βh - cutZ β)) β y.2.2.2.1
        (y.2.2.1 + (cutZ βh - cutZ β)) θ U U' w w' ∧
      ColdRegionEdge K K' ν (innerC0 + (cutZ βh - cutZ β)) β y.2.2.2.1
        (y.2.2.1 + (cutZ βh - cutZ β)) θ U U' w w' := by
    intro θ hθF
    have hc : |innerC0 + (cutZ βh - cutZ β)| ≤ |innerC0| + 1 := by
      have := abs_add_le innerC0 (cutZ βh - cutZ β)
      rw [abs_of_pos hd0] at this
      linarith
    refine hU _ hc β hβU ν hν _ _ θ ?_ ?_ (IF.S.hq _ ha θ hθF)
    · rw [acRoot_congr K K' ν (innerC0 + (cutZ βh - cutZ β)) innerC0]; exact haw
    · rw [add_sub_add_right_eq_sub]; exact hzw
  exact recut_core F G hd0 hd1 hC hH hθ hcent hxi hk hzw haw hreg' hcold

/-- **The recut is the matching zero of the cut `Ẑ`** (uniqueness of the zero in the box of the cut
`Ẑ`, Lemma `matchv3:closure` at the admissible cut): consequently the assembled matching solution
of the cut `Ẑ` is that of the standard cut. -/
theorem recut_zero_unique (hF : ColdFamily K K') :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ βh : ℝ, β < βh → log βh ≤ log β + 1 / 12 →
      ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ y ∈ (matchData K K' β ν).box, (matchData K K' β ν).Gt y = 0 →
      ∀ y' ∈ (matchDataF K K' β βh ν).box, (matchDataF K K' β βh ν).Gt y' = 0 →
      y' = rcY K K' β βh ν y := by
  obtain ⟨β₁, h₁⟩ := recut_zero hF
  obtain ⟨β₂, h₂⟩ := input_all_premisesF hF
  refine ⟨max (max β₁ β₂) 1, fun β hβ βh hββh hlog ν hν y hy hG y' hy' hG' => ?_⟩
  have hβ1 : β₁ ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hβ2 : β₂ ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hb : 0 < β := by linarith [le_max_right (max β₁ β₂) 1]
  obtain ⟨hbox, hzero, -⟩ := h₁ β hβ1 βh hββh hlog ν hν y hy hG
  have hl : log β < log βh := Real.log_lt_log hb hββh
  have H := h₂ β hβ2 βh (by linarith) (abs_le.mpr ⟨by linarith, by linarith⟩) ν hν
  have := H.injective_bound hy' hbox
  rw [hG', hzero, dist_self, mul_zero] at this
  exact dist_le_zero.mp this

end ThermoBlowup
