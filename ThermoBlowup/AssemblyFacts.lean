/-
# The assembled profile at the matching zero: the regional facts in one place

For every sufficiently large `β`, uniformly in `ν ∈ [1/2, 1]`, at the zero `y = (λ, s, z, a, ϑ)`
of the matching map, the assembled profile `(f, w) = (asmF, asmW)` of `assembled_profile`
satisfies the following, collected in `AsmFacts` (with `Z = 6 log β`, `P_b = P_*(a)`,
`ε = a_cZ²/P_*(a_c)`, `ℓ = 1 - (Z + c₀)/P_b`, `R = 1 + (Z - c₀)/P_b`, `θ = Zϑ`,
`q = e^θ/(νP_b²)`, `A = ϑ(λ(Z - s))`):

* the scales: `|a - 2 log β| ≤ log log β + 7`, `|P_b - βa| ≤ 4β`, `ε ≤ 2Z²/β`, `CεZ⁵ ≤ 1/1000`,
  `|λ - 1| ≤ 40Cε`, `|s| + |z - c₀| ≤ 30CεZ` (`C = 10²⁵`);
* the cold region `[0, ℓ]`: `f = βνU`, `0 < U ≤ 2`, `w ≤ θ + 800βq`, `q ≤ 10⁴β⁻⁶`, and the
  reaction mass `β∫_0^ℓ e^wU ≤ 1600βP_bq` (from the temperature integral `I(ℓ)`);
* the middle region `(ℓ, R]`: `f = ϑ(λ(ζ + Δ - s))`, `|Δ| ≤ 70(3·10⁹ + 5)ε_zZ`,
  `|w - (w_* - f) - 2 log λ| ≤ 2(3·10⁹ + 13)ε_z` (`ζ = c₀ + P_b(ξ - 1)`, `w_* = log(νP_b²/2)`);
* the hot region `[R, ∞)`: `P_b²/(50ξ²) ≤ e^w ≤ 6P_b²/ξ²`, `f ≤ Ae^{-P_b(ξ - R)/20}` on `(R, 2]`,
  `f ≤ Ae^{-P_b/25}(ξ/2)^{μ/a}` on `[2, ∞)`, `4μ ≤ a`, `A ≤ 6β⁻³`, `w' ≥ -2/ξ`, and
  `w(R) = w_* - A + 2 log λ`.
-/
import ThermoBlowup.AssemblyHot

open Real Set Filter Topology MeasureTheory intervalIntegral

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

/-- `ε = a_cZ²/P_*(a_c)`. -/
noncomputable def asmEps (K K' : ℝ → ℝ → ℝ) (β ν : ℝ) : ℝ :=
  mAc K K' β ν * cutZ β ^ 2 / Pstar (mAc K K' β ν)

/-- **The regional facts about the assembled profile at the matching zero.** -/
structure AsmFacts (K K' : ℝ → ℝ → ℝ) (β ν : ℝ) (y : V5) : Prop where
  hν : ν ∈ Icc (1 / 2 : ℝ) 1
  hβ : 0 < β
  hlog : 10 ^ 6 ≤ log β
  hbig : 2 * 10 ^ 28 * cutZ β ^ 7 ≤ β
  ha : 50000 ≤ y.2.2.2.1
  hPb : 10 ^ 8 ≤ Pstar y.2.2.2.1
  hPZ : 4 * cutZ β + 4 ≤ Pstar y.2.2.2.1
  hPβ : |Pstar y.2.2.2.1 - β * y.2.2.2.1| ≤ 4 * β
  haβ : |y.2.2.2.1 - 2 * log β| ≤ log (log β) + 7
  hε0 : 0 < asmEps K K' β ν
  hεβ : asmEps K K' β ν ≤ 2 * cutZ β ^ 2 / β
  hsmall : 10 ^ 25 * asmEps K K' β ν * cutZ β ^ 5 ≤ 1 / 1000
  hexp25 : exp (-(2 * cutZ β / 5)) ≤ 1 / β ^ 2
  hlam1 : y.1 ∈ Icc (9 / 10 : ℝ) (11 / 10)
  hs1 : y.2.1 ∈ Icc (-1 : ℝ) 1
  hlam : |y.1 - 1| ≤ 40 * (10 ^ 25 * asmEps K K' β ν)
  hs : |y.2.1| ≤ 30 * (10 ^ 25 * asmEps K K' β ν * cutZ β)
  hz : |y.2.2.1 - innerC0| ≤ 30 * (10 ^ 25 * asmEps K K' β ν * cutZ β)
  hzEps : zEps y.2.2.2.1 (Pstar y.2.2.2.1) (cutZ β) ≤ 32 * asmEps K K' β ν
  hℓ0 : 1 / 2 ≤ aEll β y
  hℓ1 : aEll β y < 1
  hR1 : 1 ≤ aR β y
  hR2 : aR β y < 2
  hηℓ : innerC0 + Pstar y.2.2.2.1 * (aEll β y - 1) = -cutZ β
  hηR : innerC0 + Pstar y.2.2.2.1 * (aR β y - 1) = cutZ β
  ode : ∀ ξ ≥ 0, PhysODE y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) ν (asmF K K' β ν y)
    (asmF' K K' β ν y) (asmW K K' β ν y) (asmW' K K' β ν y) ξ
  fpos : ∀ ξ ≥ 0, 0 < asmF K K' β ν y ξ
  -- the cold region
  hq : coldQ ν y.2.2.2.1 (cutZ β * y.2.2.2.2) ≤ 10 ^ 4 / β ^ 6
  cold : ∀ ξ ∈ Icc 0 (aEll β y), asmF K K' β ν y ξ = β * ν * (cPiece K K' β ν y).1 ξ ∧
    asmW K K' β ν y ξ = (cPiece K K' β ν y).2.2.1 ξ ∧
    0 < (cPiece K K' β ν y).1 ξ ∧ (cPiece K K' β ν y).1 ξ ≤ 2 ∧
    (cPiece K K' β ν y).2.2.1 ξ ≤
      cutZ β * y.2.2.2.2 + 800 * β * coldQ ν y.2.2.2.1 (cutZ β * y.2.2.2.2)
  colddepth : ∀ ξ ∈ Icc 0 (aEll β y), (cPiece K K' β ν y).2.2.1 ξ ≤
    cutZ β * y.2.2.2.2 - depth y.2.2.2.1 (aEll β y) ξ +
      800 * β * coldQ ν y.2.2.2.1 (cutZ β * y.2.2.2.2)
  coldcont : ContinuousOn (fun t => exp ((cPiece K K' β ν y).2.2.1 t) * (cPiece K K' β ν y).1 t)
    (Icc 0 (aEll β y))
  coldI : β * ∫ t in (0 : ℝ)..aEll β y,
      exp ((cPiece K K' β ν y).2.2.1 t) * (cPiece K K' β ν y).1 t ≤
    1600 * β * Pstar y.2.2.2.1 * coldQ ν y.2.2.2.1 (cutZ β * y.2.2.2.2)
  -- the middle region
  mid : ∀ ξ, aEll β y < ξ → ξ ≤ aR β y → ∃ Δ,
    asmF K K' β ν y ξ =
        innerTheta (y.1 * (innerC0 + Pstar y.2.2.2.1 * (ξ - 1) + Δ - y.2.1)) ∧
      |Δ| ≤ 70 * (3 * 10 ^ 9 + 5) * zEps y.2.2.2.1 (Pstar y.2.2.2.1) (cutZ β) * cutZ β ∧
      |asmW K K' β ν y ξ - (log (ν * Pstar y.2.2.2.1 ^ 2 / 2) - asmF K K' β ν y ξ) -
          2 * log y.1| ≤
        2 * (3 * 10 ^ 9 + 13) * zEps y.2.2.2.1 (Pstar y.2.2.2.1) (cutZ β)
  -- the hot region
  hotE : ∀ ξ ≥ aR β y, Pstar y.2.2.2.1 ^ 2 / (50 * ξ ^ 2) ≤ exp (asmW K K' β ν y ξ) ∧
    exp (asmW K K' β ν y ξ) ≤ 6 * Pstar y.2.2.2.1 ^ 2 / ξ ^ 2
  hotf12 : ∀ ξ ∈ Ioc (aR β y) 2,
    asmF K K' β ν y ξ ≤ hotA β y.1 y.2.1 * exp (-(Pstar y.2.2.2.1 * (ξ - aR β y) / 20))
  hotf2 : ∀ ξ ≥ 2, asmF K K' β ν y ξ ≤ hotA β y.1 y.2.1 * exp (-(Pstar y.2.2.2.1 / 25)) *
    (ξ / 2) ^ (mMu K ν y.2.2.2.1 y.2.2.1 / y.2.2.2.1)
  hμ : 0 < mMu K ν y.2.2.2.1 y.2.2.1 ∧ 4 * mMu K ν y.2.2.2.1 y.2.2.1 ≤ y.2.2.2.1
  hA : 0 < hotA β y.1 y.2.1 ∧ hotA β y.1 y.2.1 ≤ 6 / β ^ 3
  hotw' : ∀ ξ, aR β y < ξ → -(2 / ξ) ≤ asmW' K K' β ν y ξ
  hwR : asmW K K' β ν y (aR β y) =
    log (ν * Pstar y.2.2.2.1 ^ 2 / 2) - hotA β y.1 y.2.1 + 2 * log y.1
  hfR : asmF K K' β ν y (aR β y) = hotA β y.1 y.2.1
  hotw'R : -(2 / aR β y) ≤ asmW' K K' β ν y (aR β y)

set_option maxHeartbeats 16000000 in
/-- **The regional facts hold at the matching zero** for every sufficiently large `β`. -/
theorem asm_facts (hF : ColdFamily K K') :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ y ∈ (matchData K K' β ν).box,
      (matchData K K' β ν).Gt y = 0 → AsmFacts K K' β ν y := by
  obtain ⟨βM, hM⟩ := input_matching hF
  obtain ⟨βI, hI⟩ := input_facts hF
  obtain ⟨βE, hE⟩ := hF.cold_region_edge innerC0 (10 ^ 4)
  obtain ⟨βA, hA⟩ := assembled_profile hF
  obtain ⟨βS, hS⟩ := assembled_scales hF
  refine ⟨max (max (max βM βI) (max βE βA)) βS, ?_⟩
  intro β hβ ν hν y hy hG
  have hβ' : max (max βM βI) (max βE βA) ≤ β := le_trans (le_max_left _ _) hβ
  have hβM : βM ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ'
  have hβI : βI ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ'
  have hβE : βE ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ'
  have hβA : βA ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ'
  have hβS : βS ≤ β := le_trans (le_max_right _ _) hβ
  obtain ⟨⟨y₀, ⟨hy₀, hG₀⟩, huniq⟩, hest, -, hsm⟩ := hM β hβM ν hν
  have I := hI β hβI ν hν
  have S := I.S
  have hb := S.β_pos
  have hν0 : 0 < ν := by linarith [hν.1]
  have hZ := S.Z_pos
  obtain ⟨h1, h2, hz, ha, -, hθw⟩ := I.box_mem hy
  have ha0 : 0 < y.2.2.2.1 := S.a_pos ha
  have hP : 0 < Pstar y.2.2.2.1 := Pstar_pos ha0
  have hε0 := S.ε_pos
  -- the matching estimates
  obtain ⟨hest1, hest2⟩ := hest y hy hG
  have hC : (matchData K K' β ν).C * (matchData K K' β ν).ε = 10 ^ 25 * asmEps K K' β ν := rfl
  have hCZ : (matchData K K' β ν).C * (matchData K K' β ν).ε * (matchData K K' β ν).Z =
      10 ^ 25 * asmEps K K' β ν * cutZ β := rfl
  rw [hC] at hest1
  rw [hCZ] at hest2
  have hsm' : 10 ^ 25 * asmEps K K' β ν * cutZ β ^ 5 ≤ 1 / 1000 := hsm
  have hlam : |y.1 - 1| ≤ 40 * (10 ^ 25 * asmEps K K' β ν) := by
    have := abs_nonneg (y.2.2.2.1 - (matchData K K' β ν).ac); linarith
  have hs : |y.2.1| ≤ 30 * (10 ^ 25 * asmEps K K' β ν * cutZ β) := by
    have := abs_nonneg (y.2.2.1 - (matchData K K' β ν).c₀)
    have := abs_nonneg ((matchData K K' β ν).Z * y.2.2.2.2 - (matchData K K' β ν).thc)
    linarith
  have hzc : |y.2.2.1 - innerC0| ≤ 30 * (10 ^ 25 * asmEps K K' β ν * cutZ β) := by
    have := abs_nonneg y.2.1
    have := abs_nonneg ((matchData K K' β ν).Z * y.2.2.2.2 - (matchData K K' β ν).thc)
    have e : (matchData K K' β ν).c₀ = innerC0 := rfl
    rw [e] at hest2
    linarith
  -- the scales
  obtain ⟨haβ, hPβ, -⟩ := hS β hβS ν hν y hy hG
  -- the regional pieces
  have hμ := I.hμ _ ha _ hz
  have hreg := I.hotBox.reg ha hμ.1 hμ.2 h1 h2
  obtain ⟨-, -, ha5, -, hR1, -, hA0, -, hμ0, hμa4, -, -⟩ := hreg.facts
  obtain ⟨-, -, -, -, -, hHt, hHE, hHpos, hHf12, hHf2, -⟩ := hotSol_spec hreg
  have hMid := zoneAt_spec hreg
  unfold ZoneOut at hMid
  obtain ⟨-, hMZ1, hMZ2, hMZ3, hMZ4, hMpt, -, -⟩ := hMid
  obtain ⟨-, haw, hzw, hq, -, -, -, -⟩ := I.cold_point ha hz hθw
  obtain ⟨hCsol, -⟩ := coldSol_spec (hE β hβE ν hν _ _ _ haw hzw hq)
  obtain ⟨hCode, -, -, -, -, hCcls, hCU, hCI, -⟩ := hCsol
  -- the assembled profile at `y` (the zero is unique)
  obtain ⟨y', hy', hG', hode, -, -, -, hpos, -, hEb⟩ := hA β hβA ν hν
  have hyy : y' = y := (huniq y' ⟨hy', hG'⟩).trans (huniq y ⟨hy, hG⟩).symm
  subst hyy
  have hc := innerC0_bounds
  -- the size of `P_b`
  have hPbig : 10 ^ 8 ≤ Pstar y'.2.2.2.1 := by
    have h7 : (1 : ℝ) ≤ cutZ β ^ 7 := one_le_pow₀ S.Z_one
    have h3 := S.hPc₁
    have hac := S.ac_ge
    have hPc := (S.hPwin _ ha).1
    have hbig := S.hbig
    have h4 : β * 10 ^ 6 ≤ β * mAc K K' β ν := mul_le_mul_of_nonneg_left hac hb.le
    linarith
  have hPZ : 4 * cutZ β + 4 ≤ Pstar y'.2.2.2.1 := by
    have h7 : cutZ β ≤ cutZ β ^ 7 := by
      calc cutZ β = cutZ β ^ 1 := (pow_one _).symm
        _ ≤ cutZ β ^ 7 := pow_le_pow_right₀ S.Z_one (by norm_num)
    have h3 := S.hPc₁
    have hac := S.ac_ge
    have hPc := (S.hPwin _ ha).1
    have hbig := S.hbig
    have h70 : (0 : ℝ) ≤ cutZ β ^ 7 := by positivity
    have h4 : β * 10 ^ 6 ≤ β * mAc K K' β ν := mul_le_mul_of_nonneg_left hac hb.le
    have hZ1 := S.Z_one
    linarith
  -- the interfaces
  have hℓ0 : 1 / 2 ≤ aEll β y' := by
    unfold aEll ellZ
    have : (cutZ β + innerC0) / Pstar y'.2.2.2.1 ≤ 1 / 2 := by
      rw [div_le_iff₀ hP]; linarith [hc.2]
    linarith
  have hℓ1 : aEll β y' < 1 := by
    unfold aEll ellZ
    have : 0 < (cutZ β + innerC0) / Pstar y'.2.2.2.1 := div_pos (by linarith [hc.1, S.Z_ge]) hP
    linarith
  have hℓR : aEll β y' < aR β y' := by
    unfold aEll ellZ aR hotR
    have : -(cutZ β + innerC0) / Pstar y'.2.2.2.1 < (cutZ β - innerC0) / Pstar y'.2.2.2.1 :=
      div_lt_div_of_pos_right (by linarith [hc.2]) hP
    rw [neg_div] at this; linarith
  have hR2 : aR β y' < 2 := by
    unfold aR hotR
    have : (cutZ β - innerC0) / Pstar y'.2.2.2.1 < 1 := by
      rw [div_lt_one hP]; linarith [hc.1]
    linarith
  have hηR : innerC0 + Pstar y'.2.2.2.1 * (aR β y' - 1) = cutZ β := by
    unfold aR hotR; field_simp; ring
  have hηℓ : innerC0 + Pstar y'.2.2.2.1 * (aEll β y' - 1) = -cutZ β := by
    unfold aEll ellZ; field_simp; ring
  have hηmem : ∀ ξ, aEll β y' < ξ → ξ ≤ aR β y' →
      innerC0 + Pstar y'.2.2.2.1 * (ξ - 1) ∈ Icc (-cutZ β) (cutZ β) := by
    intro ξ h h'
    constructor
    · rw [← hηℓ]
      have := mul_le_mul_of_nonneg_left (sub_le_sub_right h.le 1) hP.le; linarith
    · rw [← hηR]
      have := mul_le_mul_of_nonneg_left (sub_le_sub_right h' 1) hP.le; linarith
  -- the cold facts in the assembled form
  have hCcls' : ∀ ξ ∈ Icc 0 (aEll β y'),
      0 ≤ (cPiece K K' β ν y').2.2.1 ξ -
          (cutZ β * y'.2.2.2.2 - depth y'.2.2.2.1 (aEll β y') ξ) ∧
        (cPiece K K' β ν y').2.2.1 ξ -
            (cutZ β * y'.2.2.2.2 - depth y'.2.2.2.1 (aEll β y') ξ) ≤
          800 * β * (exp (cutZ β * y'.2.2.2.2) / (ν * Pstar y'.2.2.2.1 ^ 2)) := hCcls
  have hCU' : ∀ ξ ∈ Icc 0 (aEll β y'), 0 < (cPiece K K' β ν y').1 ξ ∧
      UKc K ν innerC0 y'.2.2.2.1 y'.2.2.1 ξ ≤ (cPiece K K' β ν y').1 ξ ∧
      0 ≤ log ((cPiece K K' β ν y').1 ξ / UKc K ν innerC0 y'.2.2.2.1 y'.2.2.1 ξ) ∧
      log ((cPiece K K' β ν y').1 ξ / UKc K ν innerC0 y'.2.2.2.1 y'.2.2.1 ξ) ≤
        800 * (exp (cutZ β * y'.2.2.2.2) / (ν * Pstar y'.2.2.2.1 ^ 2)) ∧
      0 ≤ (cPiece K K' β ν y').2.1 ξ / (cPiece K K' β ν y').1 ξ -
          UKc' K K' ν innerC0 y'.2.2.2.1 y'.2.2.1 ξ / UKc K ν innerC0 y'.2.2.2.1 y'.2.2.1 ξ ∧
      (cPiece K K' β ν y').2.1 ξ / (cPiece K K' β ν y').1 ξ -
          UKc' K K' ν innerC0 y'.2.2.2.1 y'.2.2.1 ξ / UKc K ν innerC0 y'.2.2.2.1 y'.2.2.1 ξ ≤
        800 * Pstar y'.2.2.2.1 ^ 2 * (exp (cutZ β * y'.2.2.2.2) / (ν * Pstar y'.2.2.2.1 ^ 2)) *
          kernelB (Pstar y'.2.2.2.1) (aEll β y') ξ := hCU
  have hCI' : ∀ ξ ∈ Icc 0 (aEll β y'),
      (cPiece K K' β ν y').2.2.2 ξ = Wd y'.2.2.2.1 ξ - β * innerI y'.2.2.2.1
          (fun t => exp ((cPiece K K' β ν y').2.2.1 t) * (cPiece K K' β ν y').1 t) ξ ∧
      0 ≤ β * innerI y'.2.2.2.1
          (fun t => exp ((cPiece K K' β ν y').2.2.1 t) * (cPiece K K' β ν y').1 t) ξ ∧
      β * innerI y'.2.2.2.1
          (fun t => exp ((cPiece K K' β ν y').2.2.1 t) * (cPiece K K' β ν y').1 t) ξ ≤
        800 * β * Pstar y'.2.2.2.1 ^ 2 * (exp (cutZ β * y'.2.2.2.2) / (ν * Pstar y'.2.2.2.1 ^ 2)) *
          kernelB (Pstar y'.2.2.2.1) (aEll β y') ξ := hCI
  have hCode' : ∀ ξ ∈ Icc 0 (aEll β y'),
      HasDerivAt (cPiece K K' β ν y').1 ((cPiece K K' β ν y').2.1 ξ) ξ ∧
      HasDerivAt (cPiece K K' β ν y').2.1 ((y'.2.2.2.1 * ξ * (cPiece K K' β ν y').2.1 ξ -
        (muK K ν innerC0 y'.2.2.2.1 y'.2.2.1 - exp ((cPiece K K' β ν y').2.2.1 ξ)) *
          (cPiece K K' β ν y').1 ξ) / ν) ξ ∧
      HasDerivAt (cPiece K K' β ν y').2.2.1 ((cPiece K K' β ν y').2.2.2 ξ) ξ ∧
      HasDerivAt (cPiece K K' β ν y').2.2.2 (y'.2.2.2.1 * ξ * (cPiece K K' β ν y').2.2.2 ξ -
        β * exp ((cPiece K K' β ν y').2.2.1 ξ) * (cPiece K K' β ν y').1 ξ + 2 * y'.2.2.2.1) ξ :=
    hCode
  have hq' : coldQ ν y'.2.2.2.1 (cutZ β * y'.2.2.2.2) ≤ 10 ^ 4 / β ^ 6 := hq
  have hq0 : 0 ≤ coldQ ν y'.2.2.2.1 (cutZ β * y'.2.2.2.2) := by unfold coldQ; positivity
  have hβq : β * coldQ ν y'.2.2.2.1 (cutZ β * y'.2.2.2.2) ≤ 1 / 1000 := by
    have h6 : β ^ 5 * 10 ^ 7 ≤ β ^ 6 := by
      have hb1 : (10 : ℝ) ^ 7 ≤ β := by
        have h7 : (1 : ℝ) ≤ cutZ β ^ 7 := one_le_pow₀ S.Z_one
        linarith [S.hbig]
      have := mul_le_mul_of_nonneg_left hb1 (pow_nonneg hb.le 5)
      calc β ^ 5 * 10 ^ 7 ≤ β ^ 5 * β := this
        _ = β ^ 6 := by ring
    have h1' : β * coldQ ν y'.2.2.2.1 (cutZ β * y'.2.2.2.2) ≤ β * (10 ^ 4 / β ^ 6) :=
      mul_le_mul_of_nonneg_left hq' hb.le
    have h2' : β * (10 ^ 4 / β ^ 6) ≤ 1 / 1000 := by
      have hb7 : (10 : ℝ) ^ 7 ≤ β := by
        have h7 : (1 : ℝ) ≤ cutZ β ^ 7 := one_le_pow₀ S.Z_one
        linarith [S.hbig]
      have hb5 : ((10 : ℝ) ^ 7) ^ 5 ≤ β ^ 5 := pow_le_pow_left₀ (by norm_num) hb7 5
      rw [show β * (10 ^ 4 / β ^ 6) = 10 ^ 4 / β ^ 5 by field_simp, div_le_div_iff₀ (by positivity)
        (by norm_num)]
      norm_num at hb5 ⊢
      linarith
    linarith
  -- the cold Kummer profile is at most one
  have hc54 : |innerC0| ≤ 5 / 4 := abs_le.mpr ⟨by linarith [hc.1], by linarith [hc.2]⟩
  have hD := hF.coldData_regime (c₀ := innerC0) (β := β) (a := y'.2.2.2.1) (z := y'.2.2.1) hν
    (by linarith [S.hlog]) (by linarith [ha.1, S.hac₁]) hzw
  have hUK1 : ∀ ξ ∈ Icc 0 (aEll β y'), UKc K ν innerC0 y'.2.2.2.1 y'.2.2.1 ξ ≤ 1 :=
    fun ξ hξ => hD.le_one ξ hξ
  refine
    { hν := hν, hβ := hb, hlog := S.hlog, hbig := S.hbig, ha := ha5, hPb := hPbig, hPZ := hPZ,
      hPβ := hPβ, haβ := haβ, hε0 := hε0, hεβ := ?_, hsmall := hsm', hexp25 := S.hexp25,
      hlam1 := h1, hs1 := h2, hlam := hlam, hs := hs,
      hz := hzc, hzEps := S.zEps_le ha, hℓ0 := hℓ0, hℓ1 := hℓ1, hR1 := hR1, hR2 := hR2,
      hηℓ := hηℓ, hηR := hηR, ode := hode, fpos := hpos, hq := hq', cold := ?_,
      colddepth := fun ξ hξ => by
        obtain ⟨-, hcl⟩ := hCcls' ξ hξ
        have e : 800 * β * (exp (cutZ β * y'.2.2.2.2) / (ν * Pstar y'.2.2.2.1 ^ 2)) =
            800 * β * coldQ ν y'.2.2.2.1 (cutZ β * y'.2.2.2.2) := rfl
        linarith,
      coldcont := ?_, coldI := ?_, mid := ?_, hotE := hEb, hotf12 := ?_, hotf2 := ?_,
      hμ := ⟨hμ0, hμa4⟩, hA := ⟨hA0, ?_⟩, hotw' := ?_, hwR := ?_, hfR := ?_, hotw'R := ?_ }
  -- `ε ≤ 2Z²/β`
  · rw [le_div_iff₀ hb]; have := S.βε_le; unfold asmEps; linarith
  -- the cold region
  · intro ξ hξ
    have hf : asmF K K' β ν y' ξ = β * ν * (cPiece K K' β ν y').1 ξ := glue3_left hξ.2
    have hw : asmW K K' β ν y' ξ = (cPiece K K' β ν y').2.2.1 ξ := glue3_left hξ.2
    obtain ⟨hU0, hUK, -, hlogU, -, -⟩ := hCU' ξ hξ
    obtain ⟨-, hcl⟩ := hCcls' ξ hξ
    have hdep : 0 ≤ depth y'.2.2.2.1 (aEll β y') ξ := depth_nonneg ha0.le hξ
    refine ⟨hf, hw, hU0, ?_, ?_⟩
    · -- `U ≤ U_K e^{800q} ≤ 2`
      have hUKp : 0 < UKc K ν innerC0 y'.2.2.2.1 y'.2.2.1 ξ := hD.pos ξ hξ
      have h800 : 800 * (exp (cutZ β * y'.2.2.2.2) / (ν * Pstar y'.2.2.2.1 ^ 2)) ≤ 1 / 2 := by
        have hb7 : (10 : ℝ) ^ 7 ≤ β := by
          have h7 : (1 : ℝ) ≤ cutZ β ^ 7 := one_le_pow₀ S.Z_one
          linarith [S.hbig]
        have : 10 ^ 7 * coldQ ν y'.2.2.2.1 (cutZ β * y'.2.2.2.2) ≤
            β * coldQ ν y'.2.2.2.1 (cutZ β * y'.2.2.2.2) := mul_le_mul_of_nonneg_right hb7 hq0
        have e : 800 * (exp (cutZ β * y'.2.2.2.2) / (ν * Pstar y'.2.2.2.1 ^ 2)) =
            800 * coldQ ν y'.2.2.2.1 (cutZ β * y'.2.2.2.2) := rfl
        rw [e]; linarith
      have hratio : (cPiece K K' β ν y').1 ξ / UKc K ν innerC0 y'.2.2.2.1 y'.2.2.1 ξ ≤ 2 := by
        have h3 : log ((cPiece K K' β ν y').1 ξ / UKc K ν innerC0 y'.2.2.2.1 y'.2.2.1 ξ) ≤
            log 2 := by
          have : (1 / 2 : ℝ) ≤ log 2 := by
            have := Real.log_two_gt_d9; linarith
          linarith
        have hpos' : 0 < (cPiece K K' β ν y').1 ξ / UKc K ν innerC0 y'.2.2.2.1 y'.2.2.1 ξ :=
          div_pos hU0 hUKp
        exact (log_le_log_iff hpos' (by norm_num)).mp h3
      have := (div_le_iff₀ hUKp).mp hratio
      have := hUK1 ξ hξ
      nlinarith
    · have e : 800 * β * (exp (cutZ β * y'.2.2.2.2) / (ν * Pstar y'.2.2.2.1 ^ 2)) =
          800 * β * coldQ ν y'.2.2.2.1 (cutZ β * y'.2.2.2.2) := rfl
      linarith
  -- continuity of the cold reaction
  · intro ξ hξ
    obtain ⟨hU, -, hw, -⟩ := hCode' ξ hξ
    exact ContinuousAt.continuousWithinAt
      (ContinuousAt.mul (Real.continuous_exp.continuousAt.comp hw.continuousAt) hU.continuousAt)
  -- the cold reaction mass
  · have hcont : ContinuousOn (fun t => exp ((cPiece K K' β ν y').2.2.1 t) *
        (cPiece K K' β ν y').1 t) (Icc 0 (aEll β y')) := by
      intro ξ hξ
      obtain ⟨hU, -, hw, -⟩ := hCode' ξ hξ
      exact ContinuousAt.continuousWithinAt
        (ContinuousAt.mul (Real.continuous_exp.continuousAt.comp hw.continuousAt) hU.continuousAt)
    have hℓmem : aEll β y' ∈ Icc 0 (aEll β y') := ⟨by linarith, le_rfl⟩
    obtain ⟨-, -, hIb⟩ := hCI' _ hℓmem
    have hkB : kernelB (Pstar y'.2.2.2.1) (aEll β y') (aEll β y') =
        1 / Pstar y'.2.2.2.1 + 1 / Pstar y'.2.2.2.1 ^ 2 := by
      unfold kernelB; simp
    rw [hkB] at hIb
    -- `∫_0^ℓ e^wU ≤ e^{aℓ²/2}∫_0^ℓ e^{-at²/2}e^wU`
    have hle : ∫ t in (0 : ℝ)..aEll β y', exp ((cPiece K K' β ν y').2.2.1 t) *
        (cPiece K K' β ν y').1 t ≤ innerI y'.2.2.2.1
          (fun t => exp ((cPiece K K' β ν y').2.2.1 t) * (cPiece K K' β ν y').1 t)
          (aEll β y') := by
      unfold innerI
      beta_reduce
      rw [← intervalIntegral.integral_const_mul]
      have hℓ0' : (0 : ℝ) ≤ aEll β y' := by linarith
      apply intervalIntegral.integral_mono_on hℓ0'
      · exact (hcont.intervalIntegrable_of_Icc hℓ0')
      · have hc2 : ContinuousOn (fun t => exp (y'.2.2.2.1 * aEll β y' ^ 2 / 2) *
            (exp (-(y'.2.2.2.1 * t ^ 2) / 2) * (exp ((cPiece K K' β ν y').2.2.1 t) *
              (cPiece K K' β ν y').1 t))) (Icc 0 (aEll β y')) := by
          apply ContinuousOn.mul continuousOn_const
          apply ContinuousOn.mul (by fun_prop) hcont
        exact hc2.intervalIntegrable_of_Icc hℓ0'
      · intro t ht
        obtain ⟨hU, -, -, -, -, -⟩ := hCU' t ht
        have hF0 : 0 ≤ exp ((cPiece K K' β ν y').2.2.1 t) * (cPiece K K' β ν y').1 t :=
          mul_nonneg (exp_pos _).le hU.le
        have hexp : 1 ≤ exp (y'.2.2.2.1 * aEll β y' ^ 2 / 2) * exp (-(y'.2.2.2.1 * t ^ 2) / 2) := by
          rw [← exp_add]
          apply one_le_exp
          have : t ^ 2 ≤ aEll β y' ^ 2 := pow_le_pow_left₀ ht.1 ht.2 2
          have := mul_le_mul_of_nonneg_left this ha0.le
          linarith
        calc exp ((cPiece K K' β ν y').2.2.1 t) * (cPiece K K' β ν y').1 t
            = 1 * (exp ((cPiece K K' β ν y').2.2.1 t) * (cPiece K K' β ν y').1 t) := by ring
          _ ≤ (exp (y'.2.2.2.1 * aEll β y' ^ 2 / 2) * exp (-(y'.2.2.2.1 * t ^ 2) / 2)) *
              (exp ((cPiece K K' β ν y').2.2.1 t) * (cPiece K K' β ν y').1 t) :=
            mul_le_mul_of_nonneg_right hexp hF0
          _ = _ := by ring
    have hPb1 : 1 ≤ Pstar y'.2.2.2.1 := by linarith
    have h3 : 800 * β * Pstar y'.2.2.2.1 ^ 2 *
        (exp (cutZ β * y'.2.2.2.2) / (ν * Pstar y'.2.2.2.1 ^ 2)) *
        (1 / Pstar y'.2.2.2.1 + 1 / Pstar y'.2.2.2.1 ^ 2) =
        800 * β * coldQ ν y'.2.2.2.1 (cutZ β * y'.2.2.2.2) * (Pstar y'.2.2.2.1 + 1) := by
      unfold coldQ; field_simp; try ring
    rw [h3] at hIb
    have h4 : 800 * β * coldQ ν y'.2.2.2.1 (cutZ β * y'.2.2.2.2) * (Pstar y'.2.2.2.1 + 1) ≤
        1600 * β * Pstar y'.2.2.2.1 * coldQ ν y'.2.2.2.1 (cutZ β * y'.2.2.2.2) := by
      have h0 : 0 ≤ β * coldQ ν y'.2.2.2.1 (cutZ β * y'.2.2.2.2) := mul_nonneg hb.le hq0
      have := mul_le_mul_of_nonneg_left (by linarith : Pstar y'.2.2.2.1 + 1 ≤ 2 * Pstar y'.2.2.2.1)
        h0
      linarith
    have h5 := mul_le_mul_of_nonneg_left hle hb.le
    linarith
  -- the middle region
  · intro ξ h h'
    have hfm : asmF K K' β ν y' ξ =
        (mPiece K β ν y').1 (innerC0 + Pstar y'.2.2.2.1 * (ξ - 1)) := glue3_mid h h'
    have hwm : asmW K K' β ν y' ξ = log (ν * Pstar y'.2.2.2.1 ^ 2 / 2) -
        (mPiece K β ν y').1 (innerC0 + Pstar y'.2.2.2.1 * (ξ - 1)) +
        (mPiece K β ν y').2.2.1 (innerC0 + Pstar y'.2.2.2.1 * (ξ - 1)) := glue3_mid h h'
    have hMpt' : ∀ η ∈ Icc (-cutZ β) (cutZ β), 0 < (mPiece K β ν y').1 η ∧
        (mPiece K β ν y').2.1 η < 0 ∧
        |(mPiece K β ν y').2.2.1 η - 2 * log y'.1| ≤
          2 * (3 * 10 ^ 9 + 13) * zEps y'.2.2.2.1 (Pstar y'.2.2.2.1) (cutZ β) ∧
        |(mPiece K β ν y').2.2.2 η| ≤
          (3 * 10 ^ 9 + 13) * zEps y'.2.2.2.1 (Pstar y'.2.2.2.1) (cutZ β) / cutZ β ∧
        ∃ Δ, (mPiece K β ν y').1 η = innerTheta (y'.1 * (η + Δ - y'.2.1)) ∧
          |Δ| ≤ 70 * (3 * 10 ^ 9 + 5) * zEps y'.2.2.2.1 (Pstar y'.2.2.2.1) (cutZ β) * cutZ β :=
      hMpt
    obtain ⟨-, -, hd, -, Δ, hFΔ, hΔ⟩ := hMpt' _ (hηmem ξ h h')
    refine ⟨Δ, by rw [hfm, hFΔ], hΔ, ?_⟩
    rw [hwm, hfm]
    have e : log (ν * Pstar y'.2.2.2.1 ^ 2 / 2) -
        (mPiece K β ν y').1 (innerC0 + Pstar y'.2.2.2.1 * (ξ - 1)) +
        (mPiece K β ν y').2.2.1 (innerC0 + Pstar y'.2.2.2.1 * (ξ - 1)) -
        (log (ν * Pstar y'.2.2.2.1 ^ 2 / 2) -
          (mPiece K β ν y').1 (innerC0 + Pstar y'.2.2.2.1 * (ξ - 1))) - 2 * log y'.1 =
        (mPiece K β ν y').2.2.1 (innerC0 + Pstar y'.2.2.2.1 * (ξ - 1)) - 2 * log y'.1 := by ring
    rw [e]; exact hd
  -- the hot fuel on `(R, 2]`
  · intro ξ hξ
    have hf : asmF K K' β ν y' ξ = (hPiece K β ν y').1 ξ := glue3_right hℓR.le hξ.1
    rw [hf]
    exact hHf12 ξ ⟨hξ.1.le, hξ.2⟩
  -- the hot fuel past `2`
  · intro ξ hξ
    have hf : asmF K K' β ν y' ξ = (hPiece K β ν y').1 ξ := glue3_right hℓR.le (by linarith)
    rw [hf]
    exact hHf2 ξ hξ
  -- `A ≤ 6/β³`
  · have hAl := hotA_le S.Z_one h1 h2
    have he := S.hexpA
    calc hotA β y'.1 y'.2.1 ≤ 2 * exp (-(9 / 10 * (cutZ β - 1) / √2)) := hAl
      _ ≤ 2 * (3 / β ^ 3) := by linarith
      _ = 6 / β ^ 3 := by ring
  -- `w' ≥ v_a ≥ -2/ξ`
  · intro ξ hξ
    have hw' : asmW' K K' β ν y' ξ = (hPiece K β ν y').2.2.2 ξ := glue3_right hℓR.le hξ
    rw [hw']
    have hv : 0 ≤ (hPiece K β ν y').2.2.2 ξ - vA y'.2.2.2.1 ξ := (hHt ξ hξ.le).1
    have hvA := vA_ge ha0 (by linarith : (0 : ℝ) < ξ)
    linarith
  -- `w(R) = w_* - A + 2 log λ`
  · have hwm : asmW K K' β ν y' (aR β y') = log (ν * Pstar y'.2.2.2.1 ^ 2 / 2) -
        (mPiece K β ν y').1 (innerC0 + Pstar y'.2.2.2.1 * (aR β y' - 1)) +
        (mPiece K β ν y').2.2.1 (innerC0 + Pstar y'.2.2.2.1 * (aR β y' - 1)) :=
      glue3_mid hℓR le_rfl
    rw [hwm, hηR]
    have e1 : (mPiece K β ν y').1 (cutZ β) = zA y'.1 (cutZ β) y'.2.1 := hMZ1
    have e3 : (mPiece K β ν y').2.2.1 (cutZ β) = 2 * log y'.1 := hMZ3
    rw [e1, e3]
    rfl
  -- `f(R) = A`
  · have hfm : asmF K K' β ν y' (aR β y') =
        (mPiece K β ν y').1 (innerC0 + Pstar y'.2.2.2.1 * (aR β y' - 1)) := glue3_mid hℓR le_rfl
    rw [hfm, hηR]
    exact hMZ1
  -- `w'(R) ≥ -2/R`
  · have hwm : asmW' K K' β ν y' (aR β y') = Pstar y'.2.2.2.1 *
        (-(mPiece K β ν y').2.1 (innerC0 + Pstar y'.2.2.2.1 * (aR β y' - 1)) +
          (mPiece K β ν y').2.2.2 (innerC0 + Pstar y'.2.2.2.1 * (aR β y' - 1))) :=
      glue3_mid hℓR le_rfl
    rw [hwm, hηR]
    have e2 : (mPiece K β ν y').2.1 (cutZ β) =
        -(hotU 1000 innerC0 β ν y'.2.2.2.1 (mMu K ν y'.2.2.2.1 y'.2.2.1) y'.1 y'.2.1 *
          zA y'.1 (cutZ β) y'.2.1) := hMZ2
    have e4 : (mPiece K β ν y').2.2.2 (cutZ β) =
        hotPp 1000 innerC0 β ν y'.2.2.2.1 (mMu K ν y'.2.2.2.1 y'.2.2.1) y'.1 y'.2.1 -
          hotU 1000 innerC0 β ν y'.2.2.2.1 (mMu K ν y'.2.2.2.1 y'.2.2.1) y'.1 y'.2.1 *
            zA y'.1 (cutZ β) y'.2.1 := hMZ4
    rw [e2, e4]
    have e5 : Pstar y'.2.2.2.1 *
        (hotPp 1000 innerC0 β ν y'.2.2.2.1 (mMu K ν y'.2.2.2.1 y'.2.2.1) y'.1 y'.2.1) =
        (hPiece K β ν y').2.2.2 (aR β y') := by
      unfold hotPp hPiece aR
      field_simp
    have hv : 0 ≤ (hPiece K β ν y').2.2.2 (aR β y') - vA y'.2.2.2.1 (aR β y') :=
      (hHt _ le_rfl).1
    have hvA := vA_ge ha0 (by linarith : (0 : ℝ) < aR β y')
    have e6 : Pstar y'.2.2.2.1 *
        (-(-(hotU 1000 innerC0 β ν y'.2.2.2.1 (mMu K ν y'.2.2.2.1 y'.2.2.1) y'.1 y'.2.1 *
          zA y'.1 (cutZ β) y'.2.1)) +
        (hotPp 1000 innerC0 β ν y'.2.2.2.1 (mMu K ν y'.2.2.2.1 y'.2.2.1) y'.1 y'.2.1 -
          hotU 1000 innerC0 β ν y'.2.2.2.1 (mMu K ν y'.2.2.2.1 y'.2.2.1) y'.1 y'.2.1 *
            zA y'.1 (cutZ β) y'.2.1)) =
        Pstar y'.2.2.2.1 *
          (hotPp 1000 innerC0 β ν y'.2.2.2.1 (mMu K ν y'.2.2.2.1 y'.2.2.1) y'.1 y'.2.1) := by ring
    rw [e6, e5]
    linarith

end ThermoBlowup
