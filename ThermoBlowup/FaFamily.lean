/-
# The geometric column `F_a = (-xf', -xw' - 2)` of the constructed family

Pointwise derivative bounds for the profile at the matching zero (`P = P_*(a)`):

* cold region `[0, ℓ]` (`asm_cold_deriv`): `|w'| ≤ P` from `w' = W' - βI`, `0 ≤ W' ≤ P`; and
  `|f'| ≤ 6P` from the Kummer comparison function: `U_K'' = (aξU_K' - μU_K)/ν ≤ 0`, so `U_K'` is
  nonincreasing and `|U_K'| ≤ |U_K'(ℓ)| = U_K(ℓ)·|U_K'/U_K|(ℓ) ≤ U(ℓ)·2P/(z + Z)` (the Kummer
  edge), `βνU(ℓ) = f(ℓ) ≤ Z + 2` (continuity from the middle interval, `AsmFacts.edge_f_le`), and
  `0 ≤ U'/U - U_K'/U_K ≤ 1600Pq` (the class of the cold solution) — this is the paper's
  "concavity of the scalar Kummer profile";
* middle interval `(ℓ, R]` (`AsmFacts.mid_deriv`): `(f'/P)² ≤ (1 + O(ε))e^{w - w_* + f}F(f) ≤ 3`
  and `|w' + f'| ≤ O(ε)P`, so `|f'| ≤ 2P`, `|w'| ≤ 3P`;
* hot region `(R, ∞)` (`AsmFacts.hot_deriv`): `|xw'| ≤ 3` and, from the Riccati bound
  `|-f'/f - ρ_r| ≤ 6/x` with `|ρ_r| ≤ 4P/x + 1/(2x)`, `|xf'| ≤ 5Pf`.

Hence (equation of (H9), `filteredprepv6:Favalues`) `|F_a(x)| ≤ 30P(1 + x)` componentwise on
`[0, ∞)`, and the Gaussian norm `‖F_a‖_{X²} ≤ CP` with an absolute `C` (`Fa_family`), which is the
input `‖F_a‖ ≤ N(a)P` of Lemma `pairmeasurev4:lemma` and part of (H7).
-/
import ThermoBlowup.F0Family
import ThermoBlowup.RelFacts

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

namespace AsmFacts

variable {β ν : ℝ} {y : V5}

/-- On the middle interval `f ≤ Z + 2`. -/
lemma mid_f_le (F : AsmFacts K K' β ν y) {ξ : ℝ} (h1 : aEll β y < ξ) (h2 : ξ ≤ aR β y) :
    asmF K K' β ν y ξ ≤ cutZ β + 2 := by
  have hPb := F.Pb_pos
  have hρ : |Pstar y.2.2.2.1 / Pstar y.2.2.2.1 - 1| ≤ 10 ^ 28 * asmEps K K' β ν := by
    rw [div_self hPb.ne', sub_self, abs_zero]; have := F.hε0; positivity
  obtain ⟨hf, -⟩ := F.mid_compare hPb hρ h1 h2
  obtain ⟨hεZ, -⟩ := F.eps_tiny
  have hsmall : 10 ^ 30 * asmEps K K' β ν * cutZ β ≤ 1 := by linarith
  have hf' := (abs_le.mp hf).2
  have hZ := F.Z_ge
  have hηZ : -cutZ β ≤ innerC0 + Pstar y.2.2.2.1 * (ξ - 1) := by
    have h := F.hηℓ
    have := mul_le_mul_of_nonneg_left (sub_le_sub_right h1.le 1) hPb.le
    linarith
  have h3 := innerTheta_strictAnti.antitone hηZ
  have h4 := innerTheta_le_one_add_abs (-cutZ β)
  rw [abs_neg, abs_of_pos (by linarith)] at h4
  linarith

/-- `f(ℓ) ≤ Z + 2`, by continuity from the middle interval. -/
lemma edge_f_le (F : AsmFacts K K' β ν y) : asmF K K' β ν y (aEll β y) ≤ cutZ β + 2 := by
  have hℓ0 : 0 ≤ aEll β y := by linarith [F.hℓ0]
  have hℓR : aEll β y < aR β y := by linarith [F.hℓ1, F.hR1]
  have hc : ContinuousAt (asmF K K' β ν y) (aEll β y) := (F.ode _ hℓ0).1.continuousAt
  have hev : ∀ᶠ ξ in 𝓝[>] (aEll β y), asmF K K' β ν y ξ ≤ cutZ β + 2 := by
    filter_upwards [Ioo_mem_nhdsGT hℓR] with ξ hξ
    exact F.mid_f_le hξ.1 hξ.2.le
  exact le_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds) hev

set_option maxHeartbeats 1000000 in
/-- **The middle derivatives**: `|f'| ≤ 2P` and `|w'| ≤ 3P` on `(ℓ, R]`. -/
lemma mid_deriv (F : AsmFacts K K' β ν y) (G : RelFacts K K' β ν y) {ξ : ℝ}
    (h1 : aEll β y < ξ) (h2 : ξ ≤ aR β y) :
    |asmF' K K' β ν y ξ| ≤ 2 * Pstar y.2.2.2.1 ∧ |asmW' K K' β ν y ξ| ≤ 3 * Pstar y.2.2.2.1 := by
  have hPb := F.Pb_pos
  obtain ⟨Δ, -, -, hd⟩ := F.mid ξ h1 h2
  have hEn := G.midEn ξ h1 h2
  have hD := G.midD' ξ h1 h2
  obtain ⟨hεZ, hε1⟩ := F.eps_tiny
  have hzE := F.hzEps
  have hε0 := F.hε0
  have hZ := F.Z_ge
  have hZ1 : 1 ≤ cutZ β := by linarith
  have hl := F.hlam1
  have hlam : |y.1 - 1| ≤ 40 * (10 ^ 25 * asmEps K K' β ν) := F.hlam
  have hzE0 : 0 ≤ zEps y.2.2.2.1 (Pstar y.2.2.2.1) (cutZ β) := by
    unfold zEps; have : (0 : ℝ) ≤ y.2.2.2.1 := by linarith [F.ha]
    positivity
  have hf0 : 0 < asmF K K' β ν y ξ := F.fpos ξ (by linarith [F.hℓ0])
  have hlog : |log y.1| ≤ 2 * |y.1 - 1| := by
    have hl0 : 0 < y.1 := by linarith [hl.1]
    have a1 := Real.log_le_sub_one_of_pos hl0
    have a2 := Real.one_sub_inv_le_log_of_pos hl0
    have a3 : |1 - y.1⁻¹| ≤ 2 * |y.1 - 1| := by
      have e : 1 - y.1⁻¹ = (y.1 - 1) / y.1 := by field_simp
      rw [e, abs_div, abs_of_pos hl0, div_le_iff₀ hl0]
      have := abs_nonneg (y.1 - 1)
      nlinarith [hl.1]
    rw [abs_le]; constructor
    · have := neg_abs_le (1 - y.1⁻¹); linarith
    · have := le_abs_self (y.1 - 1); have := abs_nonneg (y.1 - 1); linarith
  set L := log (ν * Pstar y.2.2.2.1 ^ 2 / 2) with hL
  set f := asmF K K' β ν y ξ with hfdef
  -- `w - L + f ≤ 1/2`
  have hx : asmW K K' β ν y ξ - L + f ≤ 1 / 2 := by
    have h := (abs_le.mp hd).2
    have h2l := le_abs_self (log y.1)
    linarith
  have hexp : exp (asmW K K' β ν y ξ - L + f) ≤ 2 :=
    (exp_le_exp.mpr hx).trans exp_half_lt_two.le
  have hF1 : innerF f ≤ 1 := by
    unfold innerF
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + f) (exp_pos (-f)).le
    linarith
  have hF0 : 0 ≤ innerF f := by
    unfold innerF
    have h1' := add_one_le_exp f
    have h2' : exp f * exp (-f) = 1 := by rw [← exp_add]; simp
    have h3' := exp_pos (-f)
    nlinarith
  set X := exp (asmW K K' β ν y ξ - L + f) * innerF f with hX
  have hX0 : 0 ≤ X := mul_nonneg (exp_pos _).le hF0
  have hX2 : X ≤ 2 := by
    have := mul_le_mul hexp hF1 hF0 (by norm_num)
    linarith
  have hc : 25 * (3 * 10 ^ 9 + 4) * zEps y.2.2.2.1 (Pstar y.2.2.2.1) (cutZ β) ≤ 1 / 2 := by
    linarith
  have hsq : (asmF' K K' β ν y ξ / Pstar y.2.2.2.1) ^ 2 ≤ 3 := by
    have h := (abs_le.mp hEn).2
    have h3 : 25 * (3 * 10 ^ 9 + 4) * zEps y.2.2.2.1 (Pstar y.2.2.2.1) (cutZ β) * X ≤ 1 / 2 * 2 :=
      mul_le_mul hc hX2 hX0 (by norm_num)
    linarith
  have habs : |asmF' K K' β ν y ξ / Pstar y.2.2.2.1| ≤ 2 := by
    have := sq_abs (asmF' K K' β ν y ξ / Pstar y.2.2.2.1)
    nlinarith [abs_nonneg (asmF' K K' β ν y ξ / Pstar y.2.2.2.1)]
  have hfP : |asmF' K K' β ν y ξ| ≤ 2 * Pstar y.2.2.2.1 := by
    rw [abs_div, abs_of_pos hPb, div_le_iff₀ hPb] at habs
    linarith
  refine ⟨hfP, ?_⟩
  -- `|w' + f'| ≤ P·O(ε)`
  have hsmall : (3 * 10 ^ 9 + 13) * zEps y.2.2.2.1 (Pstar y.2.2.2.1) (cutZ β) / cutZ β ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hD' : |asmW' K K' β ν y ξ + asmF' K K' β ν y ξ| ≤ Pstar y.2.2.2.1 :=
    hD.trans (by have := mul_le_mul_of_nonneg_left hsmall hPb.le; linarith)
  have := abs_sub_abs_le_abs_sub (asmW' K K' β ν y ξ + asmF' K K' β ν y ξ) (asmF' K K' β ν y ξ)
  have e : asmW' K K' β ν y ξ + asmF' K K' β ν y ξ - asmF' K K' β ν y ξ = asmW' K K' β ν y ξ := by
    ring
  rw [e] at this
  have h4 := abs_sub_abs_le_abs_sub (asmW' K K' β ν y ξ) (-asmF' K K' β ν y ξ)
  rw [sub_neg_eq_add, abs_neg] at h4
  linarith

set_option maxHeartbeats 1000000 in
/-- **The hot derivatives**: `|xf'| ≤ 5Pf` and `|xw'| ≤ 3` on `(R, ∞)`. -/
lemma hot_deriv (F : AsmFacts K K' β ν y) (G : RelFacts K K' β ν y) {ξ : ℝ} (h : aR β y < ξ) :
    |ξ * asmF' K K' β ν y ξ| ≤ 5 * Pstar y.2.2.2.1 * asmF K K' β ν y ξ ∧
      |ξ * asmW' K K' β ν y ξ| ≤ 3 := by
  have hR1 := F.hR1
  have hξ1 : 1 ≤ ξ := by linarith
  have hξ0 : 0 < ξ := by linarith
  have hPb := F.Pb_pos
  have hP8 := F.hPb
  have hf0 : 0 < asmF K K' β ν y ξ := F.fpos ξ hξ0.le
  have ha0 : 0 < y.2.2.2.1 := by linarith [F.ha]
  have hν2 : 1 / 2 ≤ ν := F.hν.1
  have hν1 : ν ≤ 1 := F.hν.2
  obtain ⟨hμ0, hμa⟩ := F.hμ
  have hW := G.hotW' ξ h
  have hRic := G.hotRic ξ h
  obtain ⟨hE1, hE2⟩ := F.hotE ξ h.le
  have hμ8 : 8 * ν * mMu K ν y.2.2.2.1 y.2.2.1 ≤ y.2.2.2.1 ^ 2 * ξ ^ 2 := by
    have h1 : 8 * ν * mMu K ν y.2.2.2.1 y.2.2.1 ≤ 2 * y.2.2.2.1 := by nlinarith
    have h2 : 2 * y.2.2.2.1 ≤ y.2.2.2.1 ^ 2 := by nlinarith [F.ha]
    have h3 : y.2.2.2.1 ^ 2 ≤ y.2.2.2.1 ^ 2 * ξ ^ 2 := by
      have : 1 ≤ ξ ^ 2 := one_le_pow₀ hξ1
      nlinarith [sq_nonneg y.2.2.2.1]
    linarith
  have hρ : |rhoR ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1)
      (fun t => exp (asmW K K' β ν y t)) ξ| ≤ 4 * Pstar y.2.2.2.1 / ξ + 1 / (2 * ξ) := by
    unfold rhoR Qf
    exact (rhoR_bounds_abs hν2 hν1 ha0 hξ0 hμ0.le hμ8 hμa hPb.le hE1 hE2).2
  constructor
  · -- `|f'/f| ≤ |ρ| + 6/ξ`
    have h1 : |asmF' K K' β ν y ξ / asmF K K' β ν y ξ| ≤
        4 * Pstar y.2.2.2.1 / ξ + 1 / (2 * ξ) + 6 / ξ := by
      have h0 := abs_sub_abs_le_abs_sub (-(asmF' K K' β ν y ξ / asmF K K' β ν y ξ))
        (rhoR ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) (fun t => exp (asmW K K' β ν y t)) ξ)
      rw [abs_neg] at h0
      have hRic' : |-(asmF' K K' β ν y ξ / asmF K K' β ν y ξ) -
          rhoR ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) (fun t => exp (asmW K K' β ν y t)) ξ| ≤
          6 / ξ := by
        rw [← neg_div]; exact hRic
      linarith
    have hfne : asmF K K' β ν y ξ ≠ 0 := hf0.ne'
    have hξne : ξ ≠ 0 := hξ0.ne'
    have e : |ξ * asmF' K K' β ν y ξ| =
        ξ * asmF K K' β ν y ξ * |asmF' K K' β ν y ξ / asmF K K' β ν y ξ| := by
      rw [abs_mul, abs_div, abs_of_pos hξ0, abs_of_pos hf0]
      field_simp
    rw [e]
    have e1 : 4 * Pstar y.2.2.2.1 / ξ + 1 / (2 * ξ) + 6 / ξ = (4 * Pstar y.2.2.2.1 + 13 / 2) / ξ := by
      ring
    rw [e1] at h1
    have h2 : ξ * asmF K K' β ν y ξ * ((4 * Pstar y.2.2.2.1 + 13 / 2) / ξ) =
        asmF K K' β ν y ξ * (4 * Pstar y.2.2.2.1 + 13 / 2) := by
      field_simp
    have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ξ * asmF K K' β ν y ξ)
    rw [h2] at h3
    have h4 : asmF K K' β ν y ξ * (4 * Pstar y.2.2.2.1 + 13 / 2) ≤
        5 * Pstar y.2.2.2.1 * asmF K K' β ν y ξ := by nlinarith
    linarith
  · rw [abs_mul, abs_of_pos hξ0]
    have hξne : ξ ≠ 0 := hξ0.ne'
    calc ξ * |asmW' K K' β ν y ξ| ≤ ξ * (3 / ξ) := mul_le_mul_of_nonneg_left hW hξ0.le
      _ = 3 := by field_simp

end AsmFacts

set_option maxHeartbeats 8000000 in
/-- **The cold derivatives at the matching zero**: on `[0, ℓ]`, `|f'| ≤ 6P` and `|w'| ≤ P`. -/
theorem asm_cold_deriv (hF : ColdFamily K K') :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ y ∈ (matchData K K' β ν).box,
      (matchData K K' β ν).Gt y = 0 → ∀ ξ ∈ Icc 0 (aEll β y),
        |asmF' K K' β ν y ξ| ≤ 6 * Pstar y.2.2.2.1 ∧ |asmW' K K' β ν y ξ| ≤ Pstar y.2.2.2.1 := by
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
  obtain ⟨-, -, -, -, -, -, hCU, hCI, -⟩ := hCsol
  have hCU' : ∀ ξ ∈ Icc 0 (aEll β y), 0 < (cPiece K K' β ν y).1 ξ ∧
      UKc K ν innerC0 y.2.2.2.1 y.2.2.1 ξ ≤ (cPiece K K' β ν y).1 ξ ∧
      0 ≤ log ((cPiece K K' β ν y).1 ξ / UKc K ν innerC0 y.2.2.2.1 y.2.2.1 ξ) ∧
      log ((cPiece K K' β ν y).1 ξ / UKc K ν innerC0 y.2.2.2.1 y.2.2.1 ξ) ≤
        800 * (exp (cutZ β * y.2.2.2.2) / (ν * Pstar y.2.2.2.1 ^ 2)) ∧
      0 ≤ (cPiece K K' β ν y).2.1 ξ / (cPiece K K' β ν y).1 ξ -
        UKc' K K' ν innerC0 y.2.2.2.1 y.2.2.1 ξ / UKc K ν innerC0 y.2.2.2.1 y.2.2.1 ξ ∧
      (cPiece K K' β ν y).2.1 ξ / (cPiece K K' β ν y).1 ξ -
          UKc' K K' ν innerC0 y.2.2.2.1 y.2.2.1 ξ / UKc K ν innerC0 y.2.2.2.1 y.2.2.1 ξ ≤
        800 * Pstar y.2.2.2.1 ^ 2 * (exp (cutZ β * y.2.2.2.2) / (ν * Pstar y.2.2.2.1 ^ 2)) *
          kernelB (Pstar y.2.2.2.1) (aEll β y) ξ := hCU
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
  -- the sizes
  have hb := F.hβ
  have hν0 : 0 < ν := by linarith [hν.1]
  have hPb := F.Pb_pos
  have hP8 := F.hPb
  have hP1 : 1 ≤ Pstar y.2.2.2.1 := by linarith
  have ha0 : 0 < y.2.2.2.1 := by linarith [F.ha]
  have hZ := F.Z_ge
  have hc := innerC0_bounds
  have hℓ0 : 0 < aEll β y := by linarith [F.hℓ0]
  have hℓ1 := F.hℓ1
  set q := exp (cutZ β * y.2.2.2.2) / (ν * Pstar y.2.2.2.1 ^ 2) with hqdef
  have hq0 : 0 ≤ q := by rw [hqdef]; positivity
  have hq1 : q ≤ 10 ^ 4 / β ^ 6 := F.hq
  have hb7 : (10 : ℝ) ^ 7 ≤ β := by
    have h7 : (1 : ℝ) ≤ cutZ β ^ 7 := one_le_pow₀ (by linarith)
    linarith [F.hbig]
  have hβq : β * q ≤ 1 / 10 ^ 20 := by
    have hb6 : (10 : ℝ) ^ 35 ≤ β ^ 5 := by
      calc (10 : ℝ) ^ 35 = ((10 : ℝ) ^ 7) ^ 5 := by norm_num
        _ ≤ β ^ 5 := pow_le_pow_left₀ (by norm_num) hb7 5
    have h1 : q * β ^ 6 ≤ 10 ^ 4 := by rwa [le_div_iff₀ (by positivity)] at hq1
    have e : q * β ^ 6 = (β * q) * β ^ 5 := by ring
    rw [e] at h1
    have hβq0 : 0 ≤ β * q := by positivity
    have : β * q * 10 ^ 35 ≤ 10 ^ 4 := (mul_le_mul_of_nonneg_left hb6 hβq0).trans h1
    nlinarith
  have hq' : q ≤ 1 / 10 ^ 20 := by
    have : q ≤ β * q := le_mul_of_one_le_left hq0 (by linarith)
    linarith
  have hkB : kernelB (Pstar y.2.2.2.1) (aEll β y) ξ ≤ 2 / Pstar y.2.2.2.1 :=
    kernelB_le_two hP1 hξ.2
  have hkB' : Pstar y.2.2.2.1 ^ 2 * kernelB (Pstar y.2.2.2.1) (aEll β y) ξ ≤ 2 * Pstar y.2.2.2.1 := by
    have := mul_le_mul_of_nonneg_left hkB (sq_nonneg (Pstar y.2.2.2.1))
    have e : Pstar y.2.2.2.1 ^ 2 * (2 / Pstar y.2.2.2.1) = 2 * Pstar y.2.2.2.1 := by
      field_simp
    linarith
  have hkB0 : 0 ≤ kernelB (Pstar y.2.2.2.1) (aEll β y) ξ := (kernelB_pos hPb).le
  constructor
  swap
  · -- `w' = W' - βI`
    obtain ⟨hw', hI0, hI1⟩ := hCI' ξ hξ
    have hwe : asmW' K K' β ν y ξ = (cPiece K K' β ν y).2.2.2 ξ := glue3_left hξ.2
    rw [hwe, hw']
    have hWd0 : 0 ≤ Wd y.2.2.2.1 ξ := Wd_nonneg ha0.le hξ.1
    have hWd1 : Wd y.2.2.2.1 ξ ≤ Pstar y.2.2.2.1 := by
      rw [← Wd_one ha0]; exact Wd_mono ha0.le hξ.1 (hξ.2.trans hℓ1.le)
    have hI2 : β * innerI y.2.2.2.1 (fun t => exp ((cPiece K K' β ν y).2.2.1 t) *
        (cPiece K K' β ν y).1 t) ξ ≤ Pstar y.2.2.2.1 := by
      have h1 : 800 * β * Pstar y.2.2.2.1 ^ 2 * q * kernelB (Pstar y.2.2.2.1) (aEll β y) ξ =
          800 * (β * q) * (Pstar y.2.2.2.1 ^ 2 * kernelB (Pstar y.2.2.2.1) (aEll β y) ξ) := by ring
      have h2 : 800 * (β * q) * (Pstar y.2.2.2.1 ^ 2 * kernelB (Pstar y.2.2.2.1) (aEll β y) ξ) ≤
          800 * (1 / 10 ^ 20) * (2 * Pstar y.2.2.2.1) :=
        mul_le_mul (by linarith) hkB' (mul_nonneg (sq_nonneg _) hkB0) (by norm_num)
      linarith
    rw [abs_le]; constructor <;> linarith
  · -- the fuel: the Kummer function
    obtain ⟨hU0, hUK, hl0, hl1, hψ0, hψ1⟩ := hCU' ξ hξ
    obtain ⟨hUℓ0, hUKℓ, -, -, -, -⟩ := hCU' (aEll β y) ⟨hℓ0.le, le_rfl⟩
    have hfe : asmF' K K' β ν y ξ = β * ν * (cPiece K K' β ν y).2.1 ξ := glue3_left hξ.2
    -- the Kummer data
    have hzc : |y.2.2.1 - innerC0| ≤ 1 := by
      have h1 := F.hz
      obtain ⟨hεZ, -⟩ := F.eps_tiny
      linarith [abs_nonneg (y.2.2.1 - innerC0)]
    have hloga : log β ≤ y.2.2.2.1 := by
      have h1 := (abs_le.mp F.haβ).1
      have h2 := F.loglog_le
      linarith
    have hlog6 : 10 ^ 6 ≤ log β := F.hlog
    obtain ⟨hCD, -, -⟩ := hF.coldDataH_regimeZ (c₀ := innerC0) (Z := cutZ β) (z := y.2.2.1)
      (a := y.2.2.2.1) hν
      (by linarith [F.ha]) (by have := (abs_le.mp hzc).1; linarith) (by linarith)
      (by unfold cutZ; linarith) hzc
    have hμK : 0 < muK K ν innerC0 y.2.2.2.1 y.2.2.1 := hF.muK_pos hν (by linarith [F.ha]) hzc
    obtain ⟨hUK'0, -⟩ := hCD.logderiv_anti hμK
    have hℓe : ellZ innerC0 (cutZ β) y.2.2.2.1 = aEll β y := rfl
    rw [hℓe] at hCD hUK'0
    have hξm : ξ ∈ Icc 0 (aEll β y) := hξ
    have hℓm : aEll β y ∈ Icc 0 (aEll β y) := ⟨hℓ0.le, le_rfl⟩
    -- concavity: `U_K'` is nonincreasing
    have hanti : AntitoneOn (UKc' K K' ν innerC0 y.2.2.2.1 y.2.2.1) (Icc 0 (aEll β y)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
      · exact fun t ht => (hCD.hUK' t ht).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        exact (hCD.hUK' t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have ht' := Ioo_subset_Icc_self ht
        rw [(hCD.hUK' t ht').deriv]
        have h1 := hUK'0 t ht'
        have h2 := hCD.pos t ht'
        have h3 : y.2.2.2.1 * t * UKc' K K' ν innerC0 y.2.2.2.1 y.2.2.1 t ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha0.le ht'.1) h1
        have h4 : 0 ≤ muK K ν innerC0 y.2.2.2.1 y.2.2.1 * UKc K ν innerC0 y.2.2.2.1 y.2.2.1 t :=
          mul_nonneg hμK.le h2.le
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) hν0.le
    have hUK'ξ := hanti hξm hℓm hξ.2
    -- the Kummer edge
    have hcβ : |innerC0| + 1000 ≤ log β := by
      have : |innerC0| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    obtain ⟨-, -, hKe⟩ := hF.kummer_edge_regime (c₀ := innerC0) (β := β) (a := y.2.2.2.1)
      (z := y.2.2.1) hν hcβ hloga hzc
    rw [ellC_eq_ellZ, hℓe] at hKe
    have hεK : 80 * y.2.2.2.1 * cutZ β / Pstar y.2.2.2.1 ≤ 1 := by
      rw [div_le_one hPb]
      have haZ := F.a_le_half_Z
      have hbig := F.hbig
      have hPβ := F.beta_le_Pb
      have h7 : cutZ β ^ 2 ≤ cutZ β ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h1 : 80 * y.2.2.2.1 * cutZ β ≤ 40 * cutZ β ^ 2 := by nlinarith
      nlinarith
    have hzZ : 0 < y.2.2.1 + cutZ β := by have := (abs_le.mp hzc).1; linarith
    have hKe' := (abs_le.mp (hKe.trans hεK)).2
    have hPz : 0 < Pstar y.2.2.2.1 / (y.2.2.1 + cutZ β) := div_pos hPb hzZ
    set UKℓ := UKc K ν innerC0 y.2.2.2.1 y.2.2.1 (aEll β y) with hUKℓdef
    set UK'ℓ := UKc' K K' ν innerC0 y.2.2.2.1 y.2.2.1 (aEll β y) with hUK'ℓdef
    have hUKℓpos : 0 < UKℓ := hCD.pos _ hℓm
    have hedge : -UK'ℓ ≤ UKℓ * (2 * (Pstar y.2.2.2.1 / (y.2.2.1 + cutZ β))) := by
      have h1 : -UK'ℓ / UKℓ / (Pstar y.2.2.2.1 / (y.2.2.1 + cutZ β)) ≤ 2 := by linarith
      rw [div_le_iff₀ hPz, div_le_iff₀ hUKℓpos] at h1
      linarith
    -- `βνU(ℓ) = f(ℓ) ≤ Z + 2`
    have hfℓ := F.edge_f_le
    obtain ⟨hfℓe, -, -, -, -⟩ := F.cold (aEll β y) hℓm
    rw [hfℓe] at hfℓ
    have hUKℓf : β * ν * UKℓ ≤ cutZ β + 2 := by
      have := mul_le_mul_of_nonneg_left hUKℓ (by positivity : (0 : ℝ) ≤ β * ν)
      linarith
    -- the lower bound `U' ≥ 2U_K'(ℓ)`
    set U := (cPiece K K' β ν y).1 ξ with hUdef
    set U' := (cPiece K K' β ν y).2.1 ξ with hU'def
    set UKξ := UKc K ν innerC0 y.2.2.2.1 y.2.2.1 ξ with hUKξdef
    set UK'ξ := UKc' K K' ν innerC0 y.2.2.2.1 y.2.2.1 ξ with hUK'ξdef
    have hUKξpos : 0 < UKξ := hCD.pos _ hξm
    have hUK'ξ0 : UK'ξ ≤ 0 := hUK'0 ξ hξm
    have hratio : U / UKξ ≤ 2 := by
      have h1 : log (U / UKξ) ≤ log 2 := by
        have : (1 / 2 : ℝ) ≤ log 2 := by have := Real.log_two_gt_d9; linarith
        have : 800 * q ≤ 1 / 2 := by linarith
        linarith
      exact (log_le_log_iff (div_pos hU0 hUKξpos) (by norm_num)).mp h1
    have hU2 : U ≤ 2 * UKξ := by rwa [div_le_iff₀ hUKξpos] at hratio
    have hUK1 : UKξ ≤ 1 := hCD.le_one ξ hξm
    -- `U' = U(U'/U)` with `U'/U ∈ [U_K'/U_K, U_K'/U_K + 1600Pq]`
    have hUne : U ≠ 0 := hU0.ne'
    have hUU : U' = U * (U' / U) := by field_simp
    have hlow : 2 * UK'ℓ ≤ U' := by
      have h1 : U * (UK'ξ / UKξ) ≤ U' := by
        rw [hUU]; exact mul_le_mul_of_nonneg_left (by linarith) hU0.le
      have h2 : U * (UK'ξ / UKξ) = (U / UKξ) * UK'ξ := by ring
      have h3 : 2 * UK'ξ ≤ (U / UKξ) * UK'ξ :=
        mul_le_mul_of_nonpos_right hratio hUK'ξ0
      linarith
    have hup : U' ≤ U * (1600 * Pstar y.2.2.2.1 * q) := by
      have h1 : U' / U ≤ 800 * Pstar y.2.2.2.1 ^ 2 * q * kernelB (Pstar y.2.2.2.1) (aEll β y) ξ := by
        have h2 : UK'ξ / UKξ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hUK'ξ0 hUKξpos.le
        linarith
      have h3 : 800 * Pstar y.2.2.2.1 ^ 2 * q * kernelB (Pstar y.2.2.2.1) (aEll β y) ξ ≤
          1600 * Pstar y.2.2.2.1 * q := by
        have := mul_le_mul_of_nonneg_left hkB' (by positivity : (0 : ℝ) ≤ 800 * q)
        nlinarith
      rw [hUU]
      exact mul_le_mul_of_nonneg_left (h1.trans h3) hU0.le
    -- assembly
    rw [hfe]
    have hβν : 0 < β * ν := by positivity
    have hZz : cutZ β - 3 ≤ y.2.2.1 + cutZ β := by have := (abs_le.mp hzc).1; linarith
    rw [abs_le]; constructor
    · -- `βνU' ≥ 2βνU_K'(ℓ) ≥ -4P(Z + 2)/(z + Z) ≥ -6P`
      have h1 : β * ν * (2 * UK'ℓ) ≤ β * ν * U' := mul_le_mul_of_nonneg_left hlow hβν.le
      have h2 : -(β * ν * UK'ℓ) ≤ β * ν * UKℓ * (2 * (Pstar y.2.2.2.1 / (y.2.2.1 + cutZ β))) := by
        have := mul_le_mul_of_nonneg_left hedge hβν.le
        linarith
      have h3 : β * ν * UKℓ * (2 * (Pstar y.2.2.2.1 / (y.2.2.1 + cutZ β))) ≤
          (cutZ β + 2) * (2 * (Pstar y.2.2.2.1 / (y.2.2.1 + cutZ β))) :=
        mul_le_mul_of_nonneg_right hUKℓf (by positivity)
      have h4 : (cutZ β + 2) * (2 * (Pstar y.2.2.2.1 / (y.2.2.1 + cutZ β))) ≤
          3 * Pstar y.2.2.2.1 := by
        rw [show (cutZ β + 2) * (2 * (Pstar y.2.2.2.1 / (y.2.2.1 + cutZ β))) =
          2 * Pstar y.2.2.2.1 * ((cutZ β + 2) / (y.2.2.1 + cutZ β)) by ring]
        have h5 : (cutZ β + 2) / (y.2.2.1 + cutZ β) ≤ 3 / 2 := by
          rw [div_le_iff₀ hzZ]; linarith
        nlinarith
      linarith
    · have h1 : β * ν * U' ≤ β * ν * (U * (1600 * Pstar y.2.2.2.1 * q)) :=
        mul_le_mul_of_nonneg_left hup hβν.le
      have h2 : β * ν * (U * (1600 * Pstar y.2.2.2.1 * q)) ≤ 6 * Pstar y.2.2.2.1 := by
        have hU2' : U ≤ 2 := by linarith
        have hν1 : ν ≤ 1 := hν.2
        have e : β * ν * (U * (1600 * Pstar y.2.2.2.1 * q)) =
            1600 * (β * q) * (ν * U) * Pstar y.2.2.2.1 := by ring
        rw [e]
        have h3 : ν * U ≤ 2 := by nlinarith
        have h4 : 1600 * (β * q) * (ν * U) ≤ 1600 * (1 / 10 ^ 20) * 2 :=
          mul_le_mul (by linarith) h3 (by positivity) (by norm_num)
        have h5 := mul_le_mul_of_nonneg_right h4 hPb.le
        linarith
      linarith

set_option maxHeartbeats 4000000 in
/-- **The geometric column of the constructed family** (equation of (H9),
`filteredprepv6:Favalues`, and the input of Lemma `pairmeasurev4:lemma`): for all sufficiently
large `β`, uniformly in `ν ∈ [1/2, 1]`, at the matching zero, `F_a = (-xf', -xw' - 2)` satisfies
`|xf'| ≤ 30P(1 + x)` and `|xw' + 2| ≤ 30P(1 + x)` on `[0, ∞)`, lies in `X² = L²(e^{-ax²/2}dx)²`
on `(0, ∞)`, and `‖F_a‖_{X²} ≤ CP` with the absolute constant
`C = 43(∫_0^∞(1 + x)⁴e^{-x²/2})^{1/2}`. -/
theorem Fa_family (hF : ColdFamily K K') :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ β₁ : ℝ, ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      (∀ x, 0 ≤ x →
        |x * asmF' K K' β ν (mZero K K' β ν) x| ≤ 30 * Pstar (mZero K K' β ν).2.2.2.1 * (1 + x) ∧
        |x * asmW' K K' β ν (mZero K K' β ν) x + 2| ≤
          30 * Pstar (mZero K K' β ν).2.2.2.1 * (1 + x)) ∧
      IntegrableOn (fun x => ((x * asmF' K K' β ν (mZero K K' β ν) x) ^ 2 +
        (x * asmW' K K' β ν (mZero K K' β ν) x + 2) ^ 2) * gw (mZero K K' β ν).2.2.2.1 x)
        (Ioi 0) ∧
      √(∫ x in Ioi 0, ((x * asmF' K K' β ν (mZero K K' β ν) x) ^ 2 +
        (x * asmW' K K' β ν (mZero K K' β ν) x + 2) ^ 2) * gw (mZero K K' β ν).2.2.2.1 x) ≤
        C * Pstar (mZero K K' β ν).2.2.2.1 := by
  have hMi := integrableOn_poly4_gw
  set M := ∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x with hM
  have hM0 : 0 ≤ M := setIntegral_nonneg measurableSet_Ioi fun x hx =>
    mul_nonneg (pow_nonneg (by linarith [mem_Ioi.mp hx]) 4) (gw_pos 1 x).le
  refine ⟨43 * √M, by positivity, ?_⟩
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βR, hR⟩ := rel_facts hF
  obtain ⟨βC, hC⟩ := asm_cold_deriv hF
  refine ⟨max βZ (max βR βC), fun β hβ ν hν => ?_⟩
  have hβZ : βZ ≤ β := le_trans (le_max_left _ _) hβ
  have hβR : βR ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
  have hβC : βC ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ
  obtain ⟨hy, hy0⟩ := hZ β hβZ ν hν
  obtain ⟨F, G⟩ := hR β hβR ν hν _ hy hy0
  have hcold := hC β hβC ν hν _ hy hy0
  have hPb : 0 < Pstar (mZero K K' β ν).2.2.2.1 := F.Pb_pos
  have hP8 : 10 ^ 8 ≤ Pstar (mZero K K' β ν).2.2.2.1 := F.hPb
  have ha1 : 1 ≤ (mZero K K' β ν).2.2.2.1 := by linarith [F.ha]
  -- the pointwise bound
  have hpt : ∀ x, 0 ≤ x →
      |x * asmF' K K' β ν (mZero K K' β ν) x| ≤ 30 * Pstar (mZero K K' β ν).2.2.2.1 * (1 + x) ∧
      |x * asmW' K K' β ν (mZero K K' β ν) x + 2| ≤
        30 * Pstar (mZero K K' β ν).2.2.2.1 * (1 + x) := by
    intro x hx
    have hPx : Pstar (mZero K K' β ν).2.2.2.1 ≤ Pstar (mZero K K' β ν).2.2.2.1 * (1 + x) :=
      le_mul_of_one_le_right hPb.le (by linarith)
    have h2abs := abs_add_le (x * asmW' K K' β ν (mZero K K' β ν) x) 2
    rw [abs_two] at h2abs
    rcases le_or_gt x (aEll β (mZero K K' β ν)) with h1 | h1
    · obtain ⟨hf, hw⟩ := hcold x ⟨hx, h1⟩
      have hx1 : x ≤ 1 := h1.trans F.hℓ1.le
      rw [abs_mul, abs_of_nonneg hx] at h2abs ⊢
      have e1 := mul_le_mul hx1 hf (abs_nonneg _) zero_le_one
      have e2 := mul_le_mul hx1 hw (abs_nonneg _) zero_le_one
      constructor <;> linarith
    · rcases le_or_gt x (aR β (mZero K K' β ν)) with h2 | h2
      · obtain ⟨hf, hw⟩ := F.mid_deriv G h1 h2
        have hx2 : x ≤ 2 := h2.trans F.hR2.le
        rw [abs_mul, abs_of_nonneg hx] at h2abs ⊢
        have e1 := mul_le_mul hx2 hf (abs_nonneg _) (by norm_num)
        have e2 := mul_le_mul hx2 hw (abs_nonneg _) (by norm_num)
        constructor <;> linarith
      · obtain ⟨hf, hw⟩ := F.hot_deriv G h2
        have hx1 : 1 ≤ x := by linarith [F.hR1]
        have hfe := (F.f_envelope hx).2 hx1
        have h4 : (1 + x) ^ ((1 : ℝ) / 4) ≤ (1 + x) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        rw [Real.rpow_one] at h4
        have hf1 : asmF K K' β ν (mZero K K' β ν) x ≤ 4 * (1 + x) := by linarith
        have e1 : 5 * Pstar (mZero K K' β ν).2.2.2.1 * asmF K K' β ν (mZero K K' β ν) x ≤
            5 * Pstar (mZero K K' β ν).2.2.2.1 * (4 * (1 + x)) :=
          mul_le_mul_of_nonneg_left hf1 (by positivity)
        constructor
        · nlinarith
        · nlinarith
  refine ⟨hpt, ?_⟩
  -- continuity
  have hcf : ContinuousOn (asmF' K K' β ν (mZero K K' β ν)) (Ioi 0) := fun x hx =>
    (F.ode x (le_of_lt hx)).2.1.continuousAt.continuousWithinAt
  have hcw : ContinuousOn (asmW' K K' β ν (mZero K K' β ν)) (Ioi 0) := fun x hx =>
    (F.ode x (le_of_lt hx)).2.2.2.continuousAt.continuousWithinAt
  have hmeas : AEStronglyMeasurable (fun x => ((x * asmF' K K' β ν (mZero K K' β ν) x) ^ 2 +
      (x * asmW' K K' β ν (mZero K K' β ν) x + 2) ^ 2) * gw (mZero K K' β ν).2.2.2.1 x)
      (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact ((((continuousOn_id.mul hcf).pow 2).add (((continuousOn_id.mul hcw).add
      continuousOn_const).pow 2)).mul (continuous_gw _).continuousOn)
  have hgw : ∀ x, gw (mZero K K' β ν).2.2.2.1 x ≤ gw 1 x := fun x => by
    unfold gw; apply exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_right ha1 (sq_nonneg x)
    linarith
  have hb : ∀ x, 0 < x → ((x * asmF' K K' β ν (mZero K K' β ν) x) ^ 2 +
      (x * asmW' K K' β ν (mZero K K' β ν) x + 2) ^ 2) * gw (mZero K K' β ν).2.2.2.1 x ≤
      (43 * Pstar (mZero K K' β ν).2.2.2.1) ^ 2 * ((1 + x) ^ 4 * gw 1 x) := by
    intro x hx
    obtain ⟨h1, h2⟩ := hpt x hx.le
    have s1 : (x * asmF' K K' β ν (mZero K K' β ν) x) ^ 2 ≤
        (30 * Pstar (mZero K K' β ν).2.2.2.1 * (1 + x)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have s2 : (x * asmW' K K' β ν (mZero K K' β ν) x + 2) ^ 2 ≤
        (30 * Pstar (mZero K K' β ν).2.2.2.1 * (1 + x)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have h1x : 1 ≤ (1 + x) ^ 2 := one_le_pow₀ (by linarith)
    have s3 : 2 * (30 * Pstar (mZero K K' β ν).2.2.2.1 * (1 + x)) ^ 2 ≤
        (43 * Pstar (mZero K K' β ν).2.2.2.1) ^ 2 * (1 + x) ^ 4 := by
      have e : 2 * (30 * Pstar (mZero K K' β ν).2.2.2.1 * (1 + x)) ^ 2 =
          1800 * Pstar (mZero K K' β ν).2.2.2.1 ^ 2 * (1 + x) ^ 2 := by ring
      have e' : (43 * Pstar (mZero K K' β ν).2.2.2.1) ^ 2 * (1 + x) ^ 4 =
          1849 * Pstar (mZero K K' β ν).2.2.2.1 ^ 2 * ((1 + x) ^ 2 * (1 + x) ^ 2) := by ring
      rw [e, e']
      have hP2 : 0 ≤ Pstar (mZero K K' β ν).2.2.2.1 ^ 2 := sq_nonneg _
      have h0 : 0 ≤ (1 + x) ^ 2 := sq_nonneg _
      nlinarith
    have hS : 0 ≤ (x * asmF' K K' β ν (mZero K K' β ν) x) ^ 2 +
        (x * asmW' K K' β ν (mZero K K' β ν) x + 2) ^ 2 := by positivity
    calc ((x * asmF' K K' β ν (mZero K K' β ν) x) ^ 2 +
          (x * asmW' K K' β ν (mZero K K' β ν) x + 2) ^ 2) * gw (mZero K K' β ν).2.2.2.1 x
        ≤ ((43 * Pstar (mZero K K' β ν).2.2.2.1) ^ 2 * (1 + x) ^ 4) * gw 1 x :=
          mul_le_mul (by linarith) (hgw x) (gw_pos _ x).le (by positivity)
      _ = (43 * Pstar (mZero K K' β ν).2.2.2.1) ^ 2 * ((1 + x) ^ 4 * gw 1 x) := by ring
  have hI : IntegrableOn (fun x => ((x * asmF' K K' β ν (mZero K K' β ν) x) ^ 2 +
      (x * asmW' K K' β ν (mZero K K' β ν) x + 2) ^ 2) * gw (mZero K K' β ν).2.2.2.1 x)
      (Ioi 0) := by
    refine Integrable.mono' (hMi.const_mul ((43 * Pstar (mZero K K' β ν).2.2.2.1) ^ 2)) hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (gw_pos _ x).le)]
    exact hb x hx
  refine ⟨hI, ?_⟩
  have hJ : ∫ x in Ioi 0, ((x * asmF' K K' β ν (mZero K K' β ν) x) ^ 2 +
      (x * asmW' K K' β ν (mZero K K' β ν) x + 2) ^ 2) * gw (mZero K K' β ν).2.2.2.1 x ≤
      (43 * Pstar (mZero K K' β ν).2.2.2.1) ^ 2 * M := by
    calc _ ≤ ∫ x in Ioi 0, (43 * Pstar (mZero K K' β ν).2.2.2.1) ^ 2 * ((1 + x) ^ 4 * gw 1 x) :=
          setIntegral_mono_on hI (hMi.const_mul _) measurableSet_Ioi hb
      _ = (43 * Pstar (mZero K K' β ν).2.2.2.1) ^ 2 * M := integral_const_mul _ _
  calc _ ≤ √((43 * Pstar (mZero K K' β ν).2.2.2.1) ^ 2 * M) := Real.sqrt_le_sqrt hJ
    _ = 43 * Pstar (mZero K K' β ν).2.2.2.1 * √M := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    _ = 43 * √M * Pstar (mZero K K' β ν).2.2.2.1 := by ring

end ThermoBlowup
