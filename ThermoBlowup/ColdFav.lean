/-
# The first bound of (H9) for the constructed family

Hypothesis (H9) asks `|F_{a,v}| ≤ N(a)(1 + x²/m)` on the cold interval (`m = e^{-ax²/2}`,
`F_{a,v} = -xw' - 2`). On the cold region `w' = W' - βI` with `0 ≤ βI ≤ 1600βPq ≤ 1` and
`0 ≤ W'(x) = 2ae^{ax²/2}∫_0^xe^{-at²/2} ≤ 2axe^{ax²/2}`, so `|xw' + 2| ≤ 2ax²e^{ax²/2} + 3`.
-/
import ThermoBlowup.FaFamily

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

/-- `0 ≤ W'(x) ≤ 2axe^{ax²/2}` for `a, x ≥ 0`. -/
lemma Wd_le_linear {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    Wd a x ≤ 2 * a * x * exp (a * x ^ 2 / 2) := by
  unfold Wd
  have h : ∫ t in (0 : ℝ)..x, exp (-(a * t ^ 2) / 2) ≤ x := by
    have h1 : ∫ t in (0 : ℝ)..x, exp (-(a * t ^ 2) / 2) ≤ ∫ t in (0 : ℝ)..x, (1 : ℝ) := by
      apply intervalIntegral.integral_mono_on hx
      · exact (by fun_prop : Continuous fun t : ℝ => exp (-(a * t ^ 2) / 2)).intervalIntegrable _ _
      · exact intervalIntegrable_const
      · intro t _
        rw [Real.exp_le_one_iff]
        have : 0 ≤ a * t ^ 2 := by positivity
        linarith
    simpa using h1
  have h2 : 0 ≤ 2 * a * exp (a * x ^ 2 / 2) := by positivity
  calc 2 * a * exp (a * x ^ 2 / 2) * ∫ t in (0 : ℝ)..x, exp (-(a * t ^ 2) / 2)
      ≤ 2 * a * exp (a * x ^ 2 / 2) * x := mul_le_mul_of_nonneg_left h h2
    _ = 2 * a * x * exp (a * x ^ 2 / 2) := by ring

set_option maxHeartbeats 8000000 in
/-- **The first bound of (H9) for the constructed family**: on the cold region `[0, ℓ]`,
`|xw'(x) + 2| ≤ 2ax²e^{ax²/2} + 3`, i.e. `|F_{a,v}| ≤ N(a)(1 + x²/m)`. -/
theorem cold_Fav (hF : ColdFamily K K') :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ y ∈ (matchData K K' β ν).box,
      (matchData K K' β ν).Gt y = 0 → ∀ ξ ∈ Icc 0 (aEll β y),
        |ξ * asmW' K K' β ν y ξ + 2| ≤
          2 * y.2.2.2.1 * ξ ^ 2 * exp (y.2.2.2.1 * ξ ^ 2 / 2) + 3 := by
  obtain ⟨βI, hI⟩ := input_facts hF
  obtain ⟨βE, hE⟩ := hF.cold_region_edge innerC0 (10 ^ 4)
  obtain ⟨βA, hA⟩ := asm_facts hF
  refine ⟨max (max βI βE) βA, fun β hβ ν hν y hy hG ξ hξ => ?_⟩
  have hβI : βI ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hβE : βE ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hβA : βA ≤ β := le_trans (le_max_right _ _) hβ
  have I := hI β hβI ν hν
  have F := hA β hβA ν hν y hy hG
  obtain ⟨-, -, hz, ha, -, hθw⟩ := I.box_mem hy
  obtain ⟨-, haw, hzw, hq, -, -, -, -⟩ := I.cold_point ha hz hθw
  obtain ⟨hCsol, -⟩ := coldSol_spec (hE β hβE ν hν _ _ _ haw hzw hq)
  obtain ⟨-, -, -, -, -, -, -, hCI, -⟩ := hCsol
  have hCI' : ∀ ξ ∈ Icc 0 (aEll β y),
      (cPiece K K' β ν y).2.2.2 ξ = Wd y.2.2.2.1 ξ -
        β * innerI y.2.2.2.1 (fun t => exp ((cPiece K K' β ν y).2.2.1 t) *
          (cPiece K K' β ν y).1 t) ξ ∧
      0 ≤ β * innerI y.2.2.2.1 (fun t => exp ((cPiece K K' β ν y).2.2.1 t) *
          (cPiece K K' β ν y).1 t) ξ ∧
      β * innerI y.2.2.2.1 (fun t => exp ((cPiece K K' β ν y).2.2.1 t) *
          (cPiece K K' β ν y).1 t) ξ ≤
        800 * β * Pstar y.2.2.2.1 ^ 2 * (exp (cutZ β * y.2.2.2.2) / (ν * Pstar y.2.2.2.1 ^ 2)) *
          kernelB (Pstar y.2.2.2.1) (aEll β y) ξ := hCI
  obtain ⟨hw', hI0, hI1⟩ := hCI' ξ hξ
  have hb := F.hβ
  have hν0 : 0 < ν := by linarith [hν.1]
  have hPb := F.Pb_pos
  have hP1 : 1 ≤ Pstar y.2.2.2.1 := by linarith [F.hPb]
  have ha0 : 0 < y.2.2.2.1 := by linarith [F.ha]
  set q := exp (cutZ β * y.2.2.2.2) / (ν * Pstar y.2.2.2.1 ^ 2) with hqdef
  have hq0 : 0 ≤ q := by rw [hqdef]; positivity
  have hq1 : q ≤ 10 ^ 4 / β ^ 6 := F.hq
  have hb7 : (10 : ℝ) ^ 7 ≤ β := by
    have h7 : (1 : ℝ) ≤ cutZ β ^ 7 := one_le_pow₀ (by linarith [F.Z_ge])
    linarith [F.hbig]
  -- `βPq ≤ 10⁻²⁰`, using `P ≤ 2β²`
  have hPβ2 : Pstar y.2.2.2.1 ≤ 2 * β ^ 2 := by
    have h := (abs_le.mp F.hPβ).2
    have haZ := F.a_le_half_Z
    have hZ1 : 1 ≤ cutZ β := by linarith [F.Z_ge]
    have h7 : cutZ β ≤ cutZ β ^ 7 := by
      calc cutZ β = cutZ β ^ 1 := (pow_one _).symm
        _ ≤ cutZ β ^ 7 := pow_le_pow_right₀ hZ1 (by norm_num)
    have hbig := F.hbig
    have haβ : y.2.2.2.1 ≤ β := by linarith
    nlinarith
  have hβPq : β * Pstar y.2.2.2.1 * q ≤ 1 / 10 ^ 10 := by
    have hb3 : (10 : ℝ) ^ 21 ≤ β ^ 3 := by
      calc (10 : ℝ) ^ 21 = ((10 : ℝ) ^ 7) ^ 3 := by norm_num
        _ ≤ β ^ 3 := pow_le_pow_left₀ (by norm_num) hb7 3
    have h1 : q * β ^ 6 ≤ 10 ^ 4 := by rwa [le_div_iff₀ (by positivity)] at hq1
    have h2 : β * Pstar y.2.2.2.1 * q ≤ 2 * (q * β ^ 6) / β ^ 3 := by
      rw [le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hPβ2 (by positivity : (0 : ℝ) ≤ β * q * β ^ 3)
      nlinarith
    have h3 : 2 * (q * β ^ 6) / β ^ 3 ≤ 2 * 10 ^ 4 / 10 ^ 21 := by
      apply div_le_div₀ (by norm_num) (by linarith) (by norm_num) hb3
    calc β * Pstar y.2.2.2.1 * q ≤ 2 * 10 ^ 4 / 10 ^ 21 := h2.trans h3
      _ ≤ 1 / 10 ^ 10 := by norm_num
  have hkB : kernelB (Pstar y.2.2.2.1) (aEll β y) ξ ≤ 2 / Pstar y.2.2.2.1 :=
    kernelB_le_two hP1 hξ.2
  have hI2 : β * innerI y.2.2.2.1 (fun t => exp ((cPiece K K' β ν y).2.2.1 t) *
      (cPiece K K' β ν y).1 t) ξ ≤ 1 := by
    have h1 : 800 * β * Pstar y.2.2.2.1 ^ 2 * q * kernelB (Pstar y.2.2.2.1) (aEll β y) ξ ≤
        800 * β * Pstar y.2.2.2.1 ^ 2 * q * (2 / Pstar y.2.2.2.1) :=
      mul_le_mul_of_nonneg_left hkB (by positivity)
    have e : 800 * β * Pstar y.2.2.2.1 ^ 2 * q * (2 / Pstar y.2.2.2.1) =
        1600 * (β * Pstar y.2.2.2.1 * q) := by field_simp; ring
    linarith
  have hwe : asmW' K K' β ν y ξ = (cPiece K K' β ν y).2.2.2 ξ := glue3_left hξ.2
  have hWd0 : 0 ≤ Wd y.2.2.2.1 ξ := Wd_nonneg ha0.le hξ.1
  have hWd := Wd_le_linear ha0.le hξ.1
  have hξ1 : ξ ≤ 1 := hξ.2.trans F.hℓ1.le
  rw [hwe, hw']
  have hx0 := hξ.1
  have e1 : ξ * (Wd y.2.2.2.1 ξ - β * innerI y.2.2.2.1 (fun t => exp ((cPiece K K' β ν y).2.2.1 t) *
      (cPiece K K' β ν y).1 t) ξ) + 2 = ξ * Wd y.2.2.2.1 ξ + 2 -
      ξ * (β * innerI y.2.2.2.1 (fun t => exp ((cPiece K K' β ν y).2.2.1 t) *
        (cPiece K K' β ν y).1 t) ξ) := by ring
  rw [e1]
  have hxW : ξ * Wd y.2.2.2.1 ξ ≤ 2 * y.2.2.2.1 * ξ ^ 2 * exp (y.2.2.2.1 * ξ ^ 2 / 2) := by
    have := mul_le_mul_of_nonneg_left hWd hx0
    nlinarith
  have hxI : ξ * (β * innerI y.2.2.2.1 (fun t => exp ((cPiece K K' β ν y).2.2.1 t) *
      (cPiece K K' β ν y).1 t) ξ) ≤ 1 := by
    have := mul_le_mul hξ1 hI2 hI0 zero_le_one
    linarith
  have hxI0 : 0 ≤ ξ * (β * innerI y.2.2.2.1 (fun t => exp ((cPiece K K' β ν y).2.2.1 t) *
      (cPiece K K' β ν y).1 t) ξ) := mul_nonneg hx0 hI0
  have hxW0 : 0 ≤ ξ * Wd y.2.2.2.1 ξ := mul_nonneg hx0 hWd0
  rw [abs_le]; constructor <;> linarith

end ThermoBlowup
