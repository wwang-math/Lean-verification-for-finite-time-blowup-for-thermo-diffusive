/-
Copyright (c) 2026. All rights reserved.

# A localized fuel column and global bracket rows (Lemma `fixedlowv4:localized`)

For the constructed family, fixed `ν ∈ [1/2, 1)`, `0 < ρ ≤ 1`, `B ≥ 3/2` and all large `β`, at
every point `z = 2ab` with `b` in the low annulus `Ω(ρ, B) = {Re b > -1/32, ρ/4 < |b| < B}` (which
contains `Re z ≥ -a/32`, `ρa ≤ |z| ≤ Ba`):
* `‖Φ_z√r‖_HS ≤ K_ca^D/√P` and `‖𝒦_z√r‖_HS ≤ (9 + 12/ρ)K_ca^D/√P` (equation
  `fixedlowv4:column`; the column `fl_column_annulus_at` with the Kummer ratio `fl_free_ratio`);
* `‖√rΓ_z‖_HS, ‖√r𝒦_z‖_HS ≤ K_r√P/a^{3/4}` (equation `fixedlowv4:row`; the rows of
  `fl_point_bounds` and the total reaction `∫_0^∞ r ≤ (1 + 2C_ρ)P`, `fl_total_reaction`), and the
  same for `√rΓ_zEΦ_z = √r(Γ_z - 𝒦_z)`;
* `‖Φ_z‖ + ‖Γ_z‖ + ‖𝒦_z‖ ≤ K_n/a`
(`fixedlowv4_localized_family`). Here `𝒦_z = Γ_z(I - EΦ_z)`.
-/
import ThermoBlowup.FLRows
import ThermoBlowup.FLAnnulusRatio
import ThermoBlowup.FLFamily

open MeasureTheory Set Filter Topology Complex Metric
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup

section FLLocalizedArith

/-- `1/|z| ≤ 2/(ρa)` on `|z| ≥ ρa/2`. -/
lemma inv_norm_le_of {a ρ : ℝ} {z : ℂ} (ha : 0 < a) (hρ : 0 < ρ) (hz : ρ / 2 * a ≤ ‖z‖) :
    1 / ‖z‖ ≤ 2 / ρ / a := by
  have hzn : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hz
  rw [div_div, div_le_div_iff₀ hzn (by positivity)]
  nlinarith

/-- The thermal row constant: `16/|z|³ + 32a/|z|⁴ ≤ (128/ρ³ + 512/ρ⁴)/a³` on `|z| ≥ ρa/2`. -/
lemma rowΓ_le {a ρ : ℝ} {z : ℂ} (ha : 0 < a) (hρ : 0 < ρ) (hz : ρ / 2 * a ≤ ‖z‖) :
    16 / ‖z‖ ^ 3 + 32 * a / ‖z‖ ^ 4 ≤ (128 / ρ ^ 3 + 512 / ρ ^ 4) / a ^ 3 := by
  have hzn : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hz
  have h1 := inv_norm_le_of ha hρ hz
  have h0 : 0 ≤ 1 / ‖z‖ := by positivity
  have h3 : (1 / ‖z‖) ^ 3 ≤ (2 / ρ / a) ^ 3 := pow_le_pow_left₀ h0 h1 3
  have h4 : (1 / ‖z‖) ^ 4 ≤ (2 / ρ / a) ^ 4 := pow_le_pow_left₀ h0 h1 4
  calc 16 / ‖z‖ ^ 3 + 32 * a / ‖z‖ ^ 4 = 16 * (1 / ‖z‖) ^ 3 + 32 * a * (1 / ‖z‖) ^ 4 := by
        field_simp
    _ ≤ 16 * (2 / ρ / a) ^ 3 + 32 * a * (2 / ρ / a) ^ 4 := by gcongr
    _ = (128 / ρ ^ 3 + 512 / ρ ^ 4) / a ^ 3 := by field_simp; ring

/-- `x ≤ c/a³` gives `x^{1/4} ≤ c^{1/4}/a^{3/4}`. -/
lemma sqrt_sqrt_div_le {x c a : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (hx : x ≤ c / a ^ 3) :
    Real.sqrt (Real.sqrt x) ≤ Real.sqrt (Real.sqrt c) / Real.sqrt (Real.sqrt (a ^ 3)) := by
  have h1 : Real.sqrt (Real.sqrt x) ≤ Real.sqrt (Real.sqrt (c / a ^ 3)) :=
    Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hx)
  rw [Real.sqrt_div' _ (by positivity), Real.sqrt_div' _ (by positivity)] at h1
  exact h1

/-- The bracket row constant is `≤ 4c_N²(16c_D + c_N²/2)/a³` on `|z| ≥ ρa/2`. -/
lemma row𝒦_le {a ρ C₁ : ℝ} {z : ℂ} (ha : 0 < a) (hρ : 0 < ρ) (hC₁ : 0 ≤ C₁)
    (hz : ρ / 2 * a ≤ ‖z‖) :
    4 * ((9 + 6 / (ρ / 2)) * ((C₁ + 12 * (1 + C₁)) / ‖z‖)) ^ 2 *
      (16 * (2 * (3 * a / 5) * (C₁ / ‖z‖) ^ 2 + 2 * (130 * (1 + C₁) ^ 2 / (a + ‖z‖))) +
        a / 2 * ((9 + 6 / (ρ / 2)) * ((C₁ + 12 * (1 + C₁)) / ‖z‖)) ^ 2) ≤
      4 * ((9 + 12 / ρ) * (13 * C₁ + 12) * (2 / ρ)) ^ 2 *
        (16 * (24 / 5 * C₁ ^ 2 / ρ ^ 2 + 260 * (1 + C₁) ^ 2) +
          ((9 + 12 / ρ) * (13 * C₁ + 12) * (2 / ρ)) ^ 2 / 2) / a ^ 3 := by
  have hzn : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hz
  have h1 := inv_norm_le_of ha hρ hz
  have h0 : 0 ≤ 1 / ‖z‖ := by positivity
  set cN := (9 + 12 / ρ) * (13 * C₁ + 12) * (2 / ρ) with hcNd
  set cD := 24 / 5 * C₁ ^ 2 / ρ ^ 2 + 260 * (1 + C₁) ^ 2 with hcDd
  have e6 : 9 + 6 / (ρ / 2) = 9 + 12 / ρ := by field_simp; ring
  have hN : (9 + 6 / (ρ / 2)) * ((C₁ + 12 * (1 + C₁)) / ‖z‖) ≤ cN / a := by
    rw [e6, hcNd]
    have e : (C₁ + 12 * (1 + C₁)) / ‖z‖ = (13 * C₁ + 12) * (1 / ‖z‖) := by ring
    rw [e]
    calc (9 + 12 / ρ) * ((13 * C₁ + 12) * (1 / ‖z‖)) ≤ (9 + 12 / ρ) * ((13 * C₁ + 12) * (2 / ρ / a)) := by
          gcongr
      _ = (9 + 12 / ρ) * (13 * C₁ + 12) * (2 / ρ) / a := by ring
  have hN0 : 0 ≤ (9 + 6 / (ρ / 2)) * ((C₁ + 12 * (1 + C₁)) / ‖z‖) := by positivity
  have hD : 2 * (3 * a / 5) * (C₁ / ‖z‖) ^ 2 + 2 * (130 * (1 + C₁) ^ 2 / (a + ‖z‖)) ≤ cD / a := by
    rw [hcDd]
    have h2 : (C₁ / ‖z‖) ^ 2 ≤ (C₁ * (2 / ρ / a)) ^ 2 := by
      have : C₁ / ‖z‖ = C₁ * (1 / ‖z‖) := by ring
      rw [this]
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h1 hC₁) 2
    have h3 : 130 * (1 + C₁) ^ 2 / (a + ‖z‖) ≤ 130 * (1 + C₁) ^ 2 / a :=
      div_le_div_of_nonneg_left (by positivity) ha (by linarith)
    have e1 : 2 * (3 * a / 5) * (C₁ * (2 / ρ / a)) ^ 2 = 24 / 5 * C₁ ^ 2 / ρ ^ 2 / a := by
      field_simp; ring
    calc 2 * (3 * a / 5) * (C₁ / ‖z‖) ^ 2 + 2 * (130 * (1 + C₁) ^ 2 / (a + ‖z‖))
        ≤ 2 * (3 * a / 5) * (C₁ * (2 / ρ / a)) ^ 2 + 2 * (130 * (1 + C₁) ^ 2 / a) := by
          gcongr
      _ = (24 / 5 * C₁ ^ 2 / ρ ^ 2 + 260 * (1 + C₁) ^ 2) / a := by rw [e1]; field_simp; ring
  have hD0 : 0 ≤ 2 * (3 * a / 5) * (C₁ / ‖z‖) ^ 2 + 2 * (130 * (1 + C₁) ^ 2 / (a + ‖z‖)) := by
    positivity
  have hcN0 : 0 ≤ cN := by rw [hcNd]; positivity
  have hcD0 : 0 ≤ cD := by rw [hcDd]; positivity
  calc 4 * ((9 + 6 / (ρ / 2)) * ((C₁ + 12 * (1 + C₁)) / ‖z‖)) ^ 2 *
        (16 * (2 * (3 * a / 5) * (C₁ / ‖z‖) ^ 2 + 2 * (130 * (1 + C₁) ^ 2 / (a + ‖z‖))) +
          a / 2 * ((9 + 6 / (ρ / 2)) * ((C₁ + 12 * (1 + C₁)) / ‖z‖)) ^ 2)
      ≤ 4 * (cN / a) ^ 2 * (16 * (cD / a) + a / 2 * (cN / a) ^ 2) := by gcongr
    _ = 4 * cN ^ 2 * (16 * cD + cN ^ 2 / 2) / a ^ 3 := by field_simp


/-- Minkowski for a difference of Hilbert–Schmidt operators. -/
lemma hsNorm_sub_le' {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (b : HilbertBasis ι ℂ H) {A B : H →L[ℂ] H} (hA : BasisTrace.IsHS b A)
    (hB : BasisTrace.IsHS b B) :
    BasisTrace.IsHS b (A - B) ∧
      BasisTrace.hsNorm b (A - B) ≤ BasisTrace.hsNorm b A + BasisTrace.hsNorm b B := by
  obtain ⟨h1, h2⟩ := BasisTrace.IsHS.smul b (-1 : ℂ) hB
  obtain ⟨h3, h4⟩ := hsNorm_add_le b hA h1
  have e : A - B = A + (-1 : ℂ) • B := by rw [neg_one_smul, sub_eq_add_neg]
  rw [e]
  refine ⟨h3, h4.trans (le_of_eq ?_)⟩
  rw [h2, norm_neg, norm_one, one_mul]

end FLLocalizedArith


section FLLocalizedArith2

/-- The three scalar norms: `‖Φ_z‖ + ‖Γ_z‖ + ‖𝒦_z‖ ≤ K_n/a` on `|z| ≥ ρa/2`. -/
lemma fl_norms_le {a ρ C₁ x y w : ℝ} {z : ℂ} (ha : 0 < a) (hρ : 0 < ρ) (hC₁ : 0 ≤ C₁)
    (hz : ρ / 2 * a ≤ ‖z‖) (hx : x ≤ (C₁ + 12 * (1 + C₁)) / ‖z‖) (hy : y ≤ 2 / ‖z‖)
    (hw : w ≤ (9 + 6 / (ρ / 2)) * ((C₁ + 12 * (1 + C₁)) / ‖z‖)) :
    x + y + w ≤ (4 / ρ + 2 / ρ * (13 * C₁ + 12) + (9 + 12 / ρ) * (13 * C₁ + 12) * (2 / ρ)) / a := by
  have hzn : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hz
  have h1 := inv_norm_le_of ha hρ hz
  have e6 : 9 + 6 / (ρ / 2) = 9 + 12 / ρ := by field_simp; ring
  have ex : (C₁ + 12 * (1 + C₁)) / ‖z‖ = (13 * C₁ + 12) * (1 / ‖z‖) := by ring
  have ey : 2 / ‖z‖ = 2 * (1 / ‖z‖) := by ring
  rw [ex] at hx hw
  rw [ey] at hy
  rw [e6] at hw
  have hsum : x + y + w ≤ (2 + (13 * C₁ + 12) + (9 + 12 / ρ) * (13 * C₁ + 12)) * (1 / ‖z‖) := by
    nlinarith
  have hc0 : 0 ≤ 2 + (13 * C₁ + 12) + (9 + 12 / ρ) * (13 * C₁ + 12) := by positivity
  calc x + y + w ≤ (2 + (13 * C₁ + 12) + (9 + 12 / ρ) * (13 * C₁ + 12)) * (1 / ‖z‖) := hsum
    _ ≤ (2 + (13 * C₁ + 12) + (9 + 12 / ρ) * (13 * C₁ + 12)) * (2 / ρ / a) :=
        mul_le_mul_of_nonneg_left h1 hc0
    _ = (4 / ρ + 2 / ρ * (13 * C₁ + 12) + (9 + 12 / ρ) * (13 * C₁ + 12) * (2 / ρ)) / a := by
        field_simp; ring

/-- The column constant is polynomial in `a`: with `Z ≤ (K_N + 96)a`,
`5(6(1 + Z)√C_ρ + 1)(C_ra^D + 1) + C_f ≤ K_c a^{D+1}`. -/
lemma fl_col_const_le {a Z KN Cr₀ Dr Cf : ℝ} (ha : 1 ≤ a) (hZ0 : 0 ≤ Z)
    (hZ : Z ≤ (KN + 96) * a) (hKN : 0 ≤ KN) (hCr₀ : 0 ≤ Cr₀) (hDr : 0 ≤ Dr) (hCf : 0 ≤ Cf) :
    5 * (6 * (1 + Z) * Real.sqrt Crho + 1) * (Cr₀ * a ^ Dr + 1) + Cf ≤
      (5 * (6 * (KN + 97) * Real.sqrt Crho + 1) * (Cr₀ + 1) + Cf) * a ^ (Dr + 1) := by
  have ha0 : 0 < a := by linarith
  have hp1 : 1 ≤ a ^ Dr := Real.one_le_rpow ha hDr
  have hp2 : a ^ (Dr + 1) = a ^ Dr * a := Real.rpow_add_one ha0.ne' Dr
  have hp3 : 1 ≤ a ^ (Dr + 1) := Real.one_le_rpow ha (by linarith)
  have hs := Real.sqrt_nonneg Crho
  have h1 : 6 * (1 + Z) * Real.sqrt Crho + 1 ≤ (6 * (KN + 97) * Real.sqrt Crho + 1) * a := by
    have : 1 + Z ≤ (KN + 97) * a := by nlinarith
    have h2 : 6 * (1 + Z) * Real.sqrt Crho ≤ 6 * ((KN + 97) * a) * Real.sqrt Crho := by
      gcongr
    nlinarith
  have h2 : Cr₀ * a ^ Dr + 1 ≤ (Cr₀ + 1) * a ^ Dr := by nlinarith
  have hX0 : 0 ≤ 6 * (1 + Z) * Real.sqrt Crho + 1 := by positivity
  have hY0 : 0 ≤ Cr₀ * a ^ Dr + 1 := by positivity
  have h3 : 5 * (6 * (1 + Z) * Real.sqrt Crho + 1) * (Cr₀ * a ^ Dr + 1) ≤
      5 * ((6 * (KN + 97) * Real.sqrt Crho + 1) * a) * ((Cr₀ + 1) * a ^ Dr) := by
    gcongr
  have h4 : Cf ≤ Cf * a ^ (Dr + 1) := le_mul_of_one_le_right hCf hp3
  calc 5 * (6 * (1 + Z) * Real.sqrt Crho + 1) * (Cr₀ * a ^ Dr + 1) + Cf
      ≤ 5 * ((6 * (KN + 97) * Real.sqrt Crho + 1) * a) * ((Cr₀ + 1) * a ^ Dr) +
          Cf * a ^ (Dr + 1) := add_le_add h3 h4
    _ = (5 * (6 * (KN + 97) * Real.sqrt Crho + 1) * (Cr₀ + 1) + Cf) * a ^ (Dr + 1) := by
        rw [hp2]; ring

end FLLocalizedArith2

section FLTotalReaction

variable {K K' : ℝ → ℝ → ℝ}

/-- **The total reaction of the constructed profile at the scale `P`**: `∫_0^∞ r ≤ (1 + 2C_ρ)P`
(the window carries `P(1 + δ)²C_ρ`, the tails `P^{-20}`). -/
lemma fl_total_reaction {β ν : ℝ} {y : V5} (Fa : AsmFacts K K' β ν y) (Pr : CoupledProfile)
    (hν0 : 0 < ν) (hPF : ∀ x, Pr.F x = profE K K' β ν y x * asmF K K' β ν y (max x 0))
    (hPFc : Continuous Pr.F) {Ps KN C : ℝ} (hPs0 : 0 < Ps) (hP1 : 1 ≤ Ps) (hKN0 : 0 < KN)
    (hlog1 : 1 ≤ Real.log Ps) (hc0 : innerC0 - Ps < -(KN * Real.log Ps))
    (htail : (∫ η in (innerC0 - Ps)..(-(KN * Real.log Ps)),
        momQ K K' β ν y Ps η * momF K K' β ν y Ps η) +
      (∫ η in Ioi (KN * Real.log Ps), momQ K K' β ν y Ps η * momF K K' β ν y Ps η) ≤
      Ps ^ (-(((20 : ℕ) : ℝ) + 1)))
    (hrel : ∀ η, |η| ≤ (KN + 96) * Real.log Ps →
      |momQ K K' β ν y Ps η / innerQ η - 1| ≤ C * y.2.2.2.1 ^ 6 / Ps ∧
      |momF K K' β ν y Ps η / innerTheta η - 1| ≤ C * y.2.2.2.1 ^ 6 / Ps)
    (hC : 0 ≤ C) (hδ14 : 3 * C * y.2.2.2.1 ^ 6 / Ps ≤ 1 / 4)
    (hc0Z : |innerC0| + 1 ≤ (KN + 96) * Real.log Ps)
    (h4Z : 4 * ((KN + 96) * Real.log Ps) ≤ Ps) :
    IntegrableOn (fun x => (Pr.Sr hν0).f x ^ 2) (Ioi 0) ∧
      ∫ x in Ioi 0, (Pr.Sr hν0).f x ^ 2 ≤ (1 + 2 * Crho) * Ps := by
  have hSf : (fun x => (Pr.Sr hν0).f x ^ 2) = fun x => ν⁻¹ * Pr.F x := by
    funext x
    exact Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hν0.le) (Pr.hF0 x))
  rw [hSf]
  set Z := (KN + 96) * Real.log Ps with hZdef
  have hZ0 : 0 ≤ Z := by rw [hZdef]; nlinarith
  -- the window
  have hxc : 1 / 2 ≤ xof Ps innerC0 (-Z) := by
    unfold xof
    have : -(1 / 2 : ℝ) ≤ (-Z - innerC0) / Ps := by
      rw [le_div_iff₀ hPs0]; linarith [le_abs_self innerC0]
    linarith
  have hx : ∀ η ∈ Icc (-Z) Z, 0 ≤ xof Ps innerC0 η := by
    intro η hη
    have : xof Ps innerC0 (-Z) ≤ xof Ps innerC0 η := by
      unfold xof
      have := div_le_div_of_nonneg_right (show -Z - innerC0 ≤ η - innerC0 by linarith [hη.1])
        hPs0.le
      linarith
    linarith
  set ε := C * y.2.2.2.1 ^ 6 / Ps with hεd
  have hε0 : 0 ≤ ε := by rw [hεd]; positivity
  have h3ε : 3 * ε ≤ 1 / 4 := by
    have e : 3 * C * y.2.2.2.1 ^ 6 / Ps = 3 * ε := by rw [hεd]; ring
    rw [← e]; exact hδ14
  have hε1 : ε ≤ 1 := by linarith
  have hrel' : ∀ η ∈ Icc (-Z) Z,
      |momQ K K' β ν y Ps η / innerQ η - 1| ≤ ε ∧
      |momF K K' β ν y Ps η / innerTheta η - 1| ≤ ε :=
    fun η hη => hrel η (abs_le.mpr ⟨by linarith [hη.1], hη.2⟩)
  have hw := family_hw Fa hν0 hPs0 hx hrel' hε1 (le_refl (3 * ε)) hPF
  have hS := window_rint_le hPs0 hν0 hPFc Pr.hF0 (by linarith : (0 : ℝ) ≤ 3 * ε) hw hZ0 le_rfl
  -- the tails
  have hKNZ : KN * Real.log Ps ≤ Z := by rw [hZdef]; nlinarith
  have hFR : ∀ x, 0 < x → Pr.F x = asmR K K' β ν y x := by
    intro x hx0
    rw [hPF]
    unfold profE asmR
    rw [max_eq_left hx0.le]
  obtain ⟨hTi, hT⟩ := family_tail_mass_pow (k := 20) Fa hPs0 hKNZ (by positivity) hc0 htail hFR
  have hfc : Continuous fun x => ν⁻¹ * Pr.F x := continuous_const.mul hPFc
  obtain ⟨hint, hle⟩ := rint_window_le hfc
    (fun x => mul_nonneg (inv_nonneg.mpr hν0.le) (Pr.hF0 x)) hPs0 hZ0
    (by linarith : 0 < xof Ps innerC0 (-Z)) hTi hT hS
  refine ⟨hint, hle.trans ?_⟩
  have hCr := Crho_nonneg
  have hP20 : 1 / Ps ^ 20 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ hP1
  have hδ2 : (1 + 3 * ε) ^ 2 ≤ 2 := by nlinarith
  have e : Ps ^ 2 * (1 + 3 * ε) ^ 2 * Crho / Ps = Ps * ((1 + 3 * ε) ^ 2 * Crho) := by
    field_simp
  rw [e]
  have h2 : Ps * ((1 + 3 * ε) ^ 2 * Crho) ≤ Ps * (2 * Crho) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hδ2 hCr) hPs0.le
  nlinarith

end FLTotalReaction

section FLLocalized

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 32000000 in
/-- **Lemma `fixedlowv4:localized` for the constructed family** (on the low annulus
`Ω(ρ, B) = {Re b > -1/32, ρ/4 < |b| < B}`, `0 < ρ ≤ 1`, `B ≥ 3/2`, which contains
`Re z ≥ -a/32`, `ρa ≤ |z| ≤ Ba` in `z = 2ab`): for fixed `ν ∈ [1/2, 1)` there are constants such
that for all large `β`, with the coupled profile, the scalar resolvent families `Γ`, `Φ`, the
bracket `𝒦_z = Γ_z(I - EΦ_z)` and the maximum scale `P`, at every `z = 2ab`, `b ∈ Ω(ρ, B)`:
`‖Φ_z√r‖_HS ≤ K_ca^D/√P` and `‖𝒦_z√r‖_HS ≤ (9 + 12/ρ)K_ca^D/√P` (equation `fixedlowv4:column`),
`‖√rΓ_z‖_HS, ‖√r𝒦_z‖_HS ≤ K_r√P/a^{3/4}` (equation `fixedlowv4:row`), the same for
`√rΓ_zEΦ_z = √r(Γ_z - 𝒦_z)` with `2K_r`, and `‖Φ_z‖ + ‖Γ_z‖ + ‖𝒦_z‖ ≤ K_n/a`. -/
theorem fixedlowv4_localized_family (hF : ColdFamily K K') {ν ρ B : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hB : 3 / 2 ≤ B) :
    ∃ Kc Dc Kr Kn : ℝ, 0 ≤ Kc ∧ 0 ≤ Dc ∧ 0 ≤ Kr ∧ 0 ≤ Kn ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile)
        (Γ Φ : ℂ → Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) (Ps : ℝ) (hPs : 0 < Ps),
        P.E = profE K K' β ν (mZero K K' β ν) ∧
        P.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
        (∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ ∧
        IsResolventOn (commonLin ha hν1 hν2.le P.Vm) (nonEig (commonLin ha hν1 hν2.le P.Vm)) Φ ∧
        (∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν (mZero K K' β ν) ξ ≤
            asmW K K' β ν (mZero K K' β ν) ξm) ∧ Ps = asmP K K' β ν (mZero K K' β ν) ξm) ∧
        ∀ b ∈ lowAnnulus ρ B,
          (BasisTrace.IsHS (hermiteBasis ha) ((Φ (2 * (mZero K K' β ν).2.2.2.1 * b)).comp
              ((P.Sr (ν := ν) (by linarith)).op : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))) ∧
            BasisTrace.hsNorm (hermiteBasis ha) ((Φ (2 * (mZero K K' β ν).2.2.2.1 * b)).comp
              ((P.Sr (ν := ν) (by linarith)).op : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))) ≤
              Kc * (mZero K K' β ν).2.2.2.1 ^ Dc / Real.sqrt Ps) ∧
          (BasisTrace.IsHS (hermiteBasis ha) (((Γ (2 * (mZero K K' β ν).2.2.2.1 * b)).comp
              (1 - (P.ME.op : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).comp
                (Φ (2 * (mZero K K' β ν).2.2.2.1 * b)))).comp
              ((P.Sr (ν := ν) (by linarith)).op : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))) ∧
            BasisTrace.hsNorm (hermiteBasis ha) (((Γ (2 * (mZero K K' β ν).2.2.2.1 * b)).comp
              (1 - (P.ME.op : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).comp
                (Φ (2 * (mZero K K' β ν).2.2.2.1 * b)))).comp
              ((P.Sr (ν := ν) (by linarith)).op : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))) ≤
              (9 + 12 / ρ) * (Kc * (mZero K K' β ν).2.2.2.1 ^ Dc / Real.sqrt Ps)) ∧
          (BasisTrace.IsHS (hermiteBasis ha)
              (((P.Sr (ν := ν) (by linarith)).op : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).comp
                (Γ (2 * (mZero K K' β ν).2.2.2.1 * b))) ∧
            BasisTrace.hsNorm (hermiteBasis ha)
              (((P.Sr (ν := ν) (by linarith)).op : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).comp
                (Γ (2 * (mZero K K' β ν).2.2.2.1 * b))) ≤
              Kr * Real.sqrt Ps / Real.sqrt (Real.sqrt ((mZero K K' β ν).2.2.2.1 ^ 3))) ∧
          (BasisTrace.IsHS (hermiteBasis ha)
              (((P.Sr (ν := ν) (by linarith)).op : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).comp
                ((Γ (2 * (mZero K K' β ν).2.2.2.1 * b)).comp
                  (1 - (P.ME.op : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
                    Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).comp
                    (Φ (2 * (mZero K K' β ν).2.2.2.1 * b))))) ∧
            BasisTrace.hsNorm (hermiteBasis ha)
              (((P.Sr (ν := ν) (by linarith)).op : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).comp
                ((Γ (2 * (mZero K K' β ν).2.2.2.1 * b)).comp
                  (1 - (P.ME.op : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
                    Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).comp
                    (Φ (2 * (mZero K K' β ν).2.2.2.1 * b))))) ≤
              Kr * Real.sqrt Ps / Real.sqrt (Real.sqrt ((mZero K K' β ν).2.2.2.1 ^ 3))) ∧
          (BasisTrace.IsHS (hermiteBasis ha)
              (((P.Sr (ν := ν) (by linarith)).op : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).comp
                ((Γ (2 * (mZero K K' β ν).2.2.2.1 * b)).comp
                  ((P.ME.op : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
                    Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).comp
                    (Φ (2 * (mZero K K' β ν).2.2.2.1 * b))))) ∧
            BasisTrace.hsNorm (hermiteBasis ha)
              (((P.Sr (ν := ν) (by linarith)).op : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).comp
                ((Γ (2 * (mZero K K' β ν).2.2.2.1 * b)).comp
                  ((P.ME.op : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
                    Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).comp
                    (Φ (2 * (mZero K K' β ν).2.2.2.1 * b))))) ≤
              2 * (Kr * Real.sqrt Ps / Real.sqrt (Real.sqrt ((mZero K K' β ν).2.2.2.1 ^ 3)))) ∧
          ‖Φ (2 * (mZero K K' β ν).2.2.2.1 * b)‖ + ‖Γ (2 * (mZero K K' β ν).2.2.2.1 * b)‖ +
            ‖(Γ (2 * (mZero K K' β ν).2.2.2.1 * b)).comp
              (1 - (P.ME.op : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).comp
                (Φ (2 * (mZero K K' β ν).2.2.2.1 * b)))‖ ≤
            Kn / (mZero K K' β ν).2.2.2.1 := by
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨μ₀, hμ₀d⟩ : ∃ μ₀ : ℝ, μ₀ = (1 - ν) / 400 := ⟨_, rfl⟩
  have hμ₀ : 0 < μ₀ := by rw [hμ₀d]; linarith
  have hμ₀s : μ₀ ≤ (1 - ν) / 400 := hμ₀d.le
  have hμ₀1 : μ₀ ≤ 1 := by rw [hμ₀d]; linarith
  have hB1 : 1 ≤ B := by linarith
  obtain ⟨hΩo, hΩK, hΩ0, hΩs, hΩ1, hΩ2⟩ := lowAnnulus_facts hρ0 hρ1 hB
  obtain ⟨β₁, Kc₀, -, hmain⟩ :=
    lowv4_threshold_family hF hν1 hν2 hμ₀ hμ₀s hΩo hΩK hΩ0 hΩs hΩ1 hΩ2
  obtain ⟨A₀, M₀, hA₀, hM₀1, hout⟩ := local_outer (ν := ν) (μ₀ := μ₀) hν0 hμ₀.le
    (Kb := lowAnnulusCl ρ B) (isCompact_lowAnnulusCl ρ B)
    (fun b hb => lowAnnulusCl_ne hρ0 hb) (fun b hb => by have := hb.1; linarith)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = max M₀ (max (2 / ρ) (3 * B + 3)) := ⟨_, rfl⟩
  have hM₀M : M₀ ≤ M := by rw [hM]; exact le_max_left _ _
  have hM1 : 1 ≤ M := hM₀1.trans hM₀M
  have hM0 : 0 ≤ M := by linarith
  have hMρ : 2 ≤ M * ρ := by
    have : 2 / ρ ≤ M := by rw [hM]; exact (le_max_left _ _).trans (le_max_right _ _)
    rw [div_le_iff₀ hρ0] at this; linarith
  have hM3 : 3 * B + 3 ≤ M := by rw [hM]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hMB : 2 * B ≤ M := by linarith
  obtain ⟨KN, hKN0, hdata⟩ := family_scale_data hF (12 * M + 30) (by linarith)
  obtain ⟨C, hC, β₂, hdat⟩ := hdata (KN + 96) (by linarith)
  obtain ⟨β₃, hfuel⟩ := fuelcommonv4_family_uniform hF
  obtain ⟨β₄, hscale⟩ := asm_scale hF
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = Real.sqrt (12 * resN) := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; exact Real.sqrt_nonneg _
  obtain ⟨Cf, hCf⟩ : ∃ Cf : ℝ, Cf = 2 + 5 * M ^ 4 * C₁ ^ 4 + 116352 * (1 + C₁) ^ 4 := ⟨_, rfl⟩
  have hCf0 : 0 ≤ Cf := by rw [hCf]; positivity
  obtain ⟨L₀, hL₀1, herr⟩ := reduction_error_eventually M innerC0 C Cf (KN + 96) hM1
    (by linarith) hC.le hCf0
  obtain ⟨Ar, Cr₀, Dr, hAr, hCr₀, hDr, hfree⟩ := fl_free_ratio (B := B) hν0 hρ0 hρ1
  -- the constants
  have hCrho0 := Crho_nonneg
  obtain ⟨cN, hcN⟩ : ∃ cN : ℝ, cN = (9 + 12 / ρ) * (13 * C₁ + 12) * (2 / ρ) := ⟨_, rfl⟩
  obtain ⟨cD, hcD⟩ : ∃ cD : ℝ, cD = 24 / 5 * C₁ ^ 2 / ρ ^ 2 + 260 * (1 + C₁) ^ 2 := ⟨_, rfl⟩
  have hcN0 : 0 ≤ cN := by rw [hcN]; positivity
  have hcD0 : 0 ≤ cD := by rw [hcD]; positivity
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℝ,
      Kc = 5 * (6 * (KN + 97) * Real.sqrt Crho + 1) * (Cr₀ + 1) + Cf := ⟨_, rfl⟩
  obtain ⟨Kr, hKr⟩ : ∃ Kr : ℝ, Kr = (Real.sqrt (Real.sqrt (128 / ρ ^ 3 + 512 / ρ ^ 4)) +
      Real.sqrt (Real.sqrt (4 * cN ^ 2 * (16 * cD + cN ^ 2 / 2)))) *
        Real.sqrt (1 + 2 * Crho) := ⟨_, rfl⟩
  obtain ⟨Kn, hKn⟩ : ∃ Kn : ℝ, Kn = 4 / ρ + 2 / ρ * (13 * C₁ + 12) + cN := ⟨_, rfl⟩
  have hKc0 : 0 ≤ Kc := by rw [hKc]; positivity
  have hKr0 : 0 ≤ Kr := by rw [hKr]; positivity
  have hKn0 : 0 ≤ Kn := by rw [hKn]; positivity
  refine ⟨Kc, Dr + 1, Kr, Kn, hKc0, by linarith, hKr0, hKn0,
    max (max (max β₁ β₂) (max β₃ β₄)) (Real.exp (max (max L₀ A₀) (max (8 * M + 400) Ar))),
    fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβ₁, hβ₂⟩, hβ₃, hβ₄⟩, hβe⟩ := hβ
  have hβ0 : 0 < β := lt_of_lt_of_le (Real.exp_pos _) hβe
  have hlogβ : max (max L₀ A₀) (max (8 * M + 400) Ar) ≤ Real.log β := by
    rw [Real.le_log_iff_exp_le hβ0]; exact hβe
  simp only [max_le_iff] at hlogβ
  obtain ⟨⟨hlL₀, hlA₀⟩, hlM, hlAr⟩ := hlogβ
  obtain ⟨ha, Pr, Γ, Φ, R, hPE, hPμ, hPμ0, hPF, hPEc, hPFc, hPFb, HΓ, HΦ, HR, -⟩ :=
    hmain β hβ₁
  obtain ⟨ξm, hξm, hmax, hbox, hGt, Fa, hPs0, hβP, -, hla, ha3, hPstar, hrel, hhot, hc0, htail,
    hcold⟩ := hdat β hβ₂ ν hνI
  obtain ⟨ha', hEm, KEf, hEK, hcn, H, -, hPf, -⟩ := hfuel β hβ₃ ν hνI
  obtain ⟨-, ξm', hξm', hmax', -, hratio⟩ := hscale β hβ₄ ν hνI _ hbox hGt
  have hlogP : Real.log β ≤ Real.log (asmP K K' β ν (mZero K K' β ν) ξm) :=
    Real.log_le_log hβ0 hβP
  -- the scale `P ≤ 2P_*`
  have hPs' : asmP K K' β ν (mZero K K' β ν) ξm' = asmP K K' β ν (mZero K K' β ν) ξm := by
    have h1 := hmax ξm' hξm'
    have h2 := hmax' ξm hξm
    simp only [asmP]
    rw [le_antisymm h1 h2]
  have hcz : 1 ≤ cutZ β := by
    unfold cutZ; have := Fa.hlog; linarith
  have hsmall := Fa.hsmall
  have hε0 := Fa.hε0
  have hcz5 : 1 ≤ cutZ β ^ 5 := one_le_pow₀ hcz
  have hεs : 10 ^ 28 * asmEps K K' β ν ≤ 1 := by
    have : 10 ^ 25 * asmEps K K' β ν ≤ 1 / 1000 := by
      have h1 : 10 ^ 25 * asmEps K K' β ν * 1 ≤ 10 ^ 25 * asmEps K K' β ν * cutZ β ^ 5 :=
        mul_le_mul_of_nonneg_left hcz5 (by positivity)
      linarith
    linarith
  have hPup : asmP K K' β ν (mZero K K' β ν) ξm ≤ 2 * Pstar (mZero K K' β ν).2.2.2.1 := by
    rw [hPs'] at hratio
    have hPb := Fa.Pb_pos
    have := (abs_le.mp (hratio.trans hεs)).2
    rw [div_sub_one hPb.ne', div_le_iff₀ hPb] at this
    linarith
  have hLP : L₀ ≤ Real.log (asmP K K' β ν (mZero K K' β ν) ξm) := le_trans hlL₀ hlogP
  have ha400 : 400 ≤ (mZero K K' β ν).2.2.2.1 := by linarith
  have ha64 : 64 ≤ (mZero K K' β ν).2.2.2.1 := by linarith
  have ha1 : 1 ≤ (mZero K K' β ν).2.2.2.1 := by linarith
  have haA : A₀ ≤ (mZero K K' β ν).2.2.2.1 := by linarith
  have haM : 8 * M ≤ (mZero K K' β ν).2.2.2.1 := by linarith
  have haR : Ar ≤ (mZero K K' β ν).2.2.2.1 := by linarith
  have hPstar0 : 0 ≤ Pstar (mZero K K' β ν).2.2.2.1 := Fa.Pb_pos.le
  obtain ⟨hwin, hfin⟩ := herr (mZero K K' β ν).2.2.2.1 (asmP K K' β ν (mZero K K' β ν) ξm) ν
    (10 * Pstar (mZero K K' β ν).2.2.2.1) hPs0 hLP ha64 ha3 hνI (by positivity) (by linarith)
  have hVm : Pr.Vm.f = fun x => mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 -
      profE K K' β ν (mZero K K' β ν) x := by
    funext x
    show Pr.μ - Pr.E x = _
    rw [hPE, hPμ]
  have hzΦ : ∀ z : ℂ, -((mZero K K' β ν).2.2.2.1 / 16) ≤ z.re → z ≠ 0 →
      z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) := fun z hz hz0 =>
    mem_nonEig_commonLin ha hν1 hν2.le H Pr.Vm hVm hz hz0
  have hPf' : ‖commonProj (nullH ha' hνI.1 hνI.2 hcn) (hcn.toH ha')‖ ≤ C₁ := by
    rw [hC₁]; exact hPf
  have hr : ‖ContinuousLinearMap.id ℂ (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) -
      commonProj (nullH ha' hνI.1 hνI.2 hcn) (hcn.toH ha')‖ ≤ 1 + C₁ :=
    (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le hPf')
  have hΦadj : ∀ z : ℂ, z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) → z ≠ 0 →
      -((mZero K K' β ν).2.2.2.1 / 16) ≤ z.re → (mZero K K' β ν).2.2.2.1 ≤ M * ‖z‖ →
      ∀ g, ContinuousLinearMap.adjoint (Φ z) g ∈ formDomain ha ∧
        ∀ t, 0 ≤ t → ‖conjRep ha (ContinuousLinearMap.adjoint (Φ z) g) t‖ ≤ Cf * ‖g‖ := by
    intro z hzΦ' hz0 hzre hzM g
    obtain ⟨hmem, hpt⟩ := fuel_adjoint_point H Pr.Vm hVm HΦ hzΦ' hz0 hzre g
    refine ⟨hmem, fun t ht => (hpt t ht).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
    have hzn' : (mZero K K' β ν).2.2.2.1 / M ≤ ‖z‖ := by
      rw [div_le_iff₀ (by linarith)]; linarith
    rw [hCf]
    exact fuel_const_le (by linarith) hM1 hzn' (norm_nonneg _) hPf' (norm_nonneg _) hr
  have hP1w : 1 ≤ (asmP K K' β ν (mZero K K' β ν) ξm) := hwin.2.2.2.2.2.2.2.2.1
  have htail13 := htail.trans
    (Real.rpow_le_rpow_of_exponent_le (z := -(13 : ℝ)) hP1w (by linarith))
  have htail21 : (∫ η in (innerC0 - (asmP K K' β ν (mZero K K' β ν) ξm))..(-(KN *
        Real.log (asmP K K' β ν (mZero K K' β ν) ξm))),
        momQ K K' β ν (mZero K K' β ν) (asmP K K' β ν (mZero K K' β ν) ξm) η *
          momF K K' β ν (mZero K K' β ν) (asmP K K' β ν (mZero K K' β ν) ξm) η) +
      (∫ η in Ioi (KN * Real.log (asmP K K' β ν (mZero K K' β ν) ξm)),
        momQ K K' β ν (mZero K K' β ν) (asmP K K' β ν (mZero K K' β ν) ξm) η *
          momF K K' β ν (mZero K K' β ν) (asmP K K' β ν (mZero K K' β ν) ξm) η) ≤
      (asmP K K' β ν (mZero K K' β ν) ξm) ^ (-(((20 : ℕ) : ℝ) + 1)) := by
    refine htail.trans (Real.rpow_le_rpow_of_exponent_le hP1w ?_)
    push_cast; linarith
  have hlog1 : 1 ≤ Real.log (asmP K K' β ν (mZero K K' β ν) ξm) := le_trans hL₀1 hLP
  obtain ⟨hPlo, hPhi⟩ := Pstar_bounds ha1
  have hlogPa : Real.log (asmP K K' β ν (mZero K K' β ν) ξm) ≤ (mZero K K' β ν).2.2.2.1 :=
    log_Ps_le ha400 hPs0 (by linarith)
  -- the column through the compact-parameter Kummer ratio
  have hPμI : Pr.μ ∈ Icc (0 : ℝ) 1 := ⟨hPμ0.1, hPμ0.2.trans hμ₀1⟩
  have hkum : ∀ b ∈ lowAnnulus ρ B, ∀ X ∈ Icc (1 / 2 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) X,
      ‖freeH ν (mZero K K' β ν).2.2.2.1 (2 * (mZero K K' β ν).2.2.2.1 * b - Pr.μ -
          (mZero K K' β ν).2.2.2.1) x‖ ≤
        Cr₀ * (mZero K K' β ν).2.2.2.1 ^ Dr *
          Real.exp (-((mZero K K' β ν).2.2.2.1 * (X ^ 2 - x ^ 2) / (2 * ν))) *
          ‖freeH ν (mZero K K' β ν).2.2.2.1 (2 * (mZero K K' β ν).2.2.2.1 * b - Pr.μ -
            (mZero K K' β ν).2.2.2.1) X‖ :=
    fun b hb X hX x hx => hfree _ haR Pr.μ hPμI b hb X hX x hx
  have hcol := fl_column_annulus_at hν1 hν2 hμ₀1 ha Pr hPE hPμ0 hPF hPEc hPFc HΦ hCf0 hM₀1
    hM₀M haM hMρ hMB hzΦ hΦadj (hout _ haA) hmax Fa hPs0 ha64 hPstar hrel hhot hc0 htail13
    hcold hKN0 hlog1 hwin hfin htail21 ha3 ha400 hM3 hρ0 hB1 (by positivity) hkum
  -- the total reaction
  obtain ⟨hRi, hR⟩ := fl_total_reaction Fa Pr hν0 hPF hPFc hPs0 hP1w hKN0 hlog1 hc0 htail21
    hrel hC.le hwin.2.2.2.2.2.1 hwin.2.1 hwin.2.2.1
  -- the frame region
  obtain ⟨hΩΓ, hΩΦ⟩ := frame_region_nonEig ha hν1 hν2.le (Ω := lowAnnulus ρ B)
    (fun b hb => hb.1.le) (fun b hb => lowAnnulusCl_ne hρ0 (lowAnnulus_subset ρ B hb))
    H Pr.Vm hVm
  have hZ0 : 0 ≤ (KN + 96) * Real.log (asmP K K' β ν (mZero K K' β ν) ξm) := by
    have : 0 ≤ KN + 96 := by linarith
    positivity
  have hZle : (KN + 96) * Real.log (asmP K K' β ν (mZero K K' β ν) ξm) ≤
      (KN + 96) * (mZero K K' β ν).2.2.2.1 :=
    mul_le_mul_of_nonneg_left hlogPa (by linarith)
  have hcolC := fl_col_const_le ha1 hZ0 hZle hKN0.le hCr₀.le hDr hCf0
  rw [← hKc] at hcolC
  have hsP := Real.sqrt_nonneg (asmP K K' β ν (mZero K K' β ν) ξm)
  have hsR : Real.sqrt ((1 + 2 * Crho) * asmP K K' β ν (mZero K K' β ν) ξm) =
      Real.sqrt (1 + 2 * Crho) * Real.sqrt (asmP K K' β ν (mZero K K' β ν) ξm) :=
    Real.sqrt_mul (by positivity) _
  have ha3s : 0 < Real.sqrt (Real.sqrt ((mZero K K' β ν).2.2.2.1 ^ 3)) := by positivity
  have e6 : (9 : ℝ) + 6 / (ρ / 2) = 9 + 12 / ρ := by field_simp; ring
  refine ⟨ha, Pr, Γ, Φ, asmP K K' β ν (mZero K K' β ν) ξm, hPs0, hPE, hPμ, hPF, HΓ, HΦ,
    ⟨ξm, hξm, hmax, rfl⟩, fun b hb => ?_⟩
  obtain ⟨hcolI, hcolN⟩ := hcol b hb
  obtain ⟨hbre, hbρ, hbB⟩ := hb
  have hbn : 0 < ‖b‖ := lt_of_le_of_lt (by positivity) hbρ
  have hz0 : 2 * ((mZero K K' β ν).2.2.2.1 : ℂ) * b ≠ 0 := by
    have : ((mZero K K' β ν).2.2.2.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    exact mul_ne_zero (mul_ne_zero two_ne_zero this) (norm_pos_iff.mp hbn)
  have hzn : ‖2 * ((mZero K K' β ν).2.2.2.1 : ℂ) * b‖ = 2 * (mZero K K' β ν).2.2.2.1 * ‖b‖ := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]; norm_num
  have hzδ : ρ / 2 * (mZero K K' β ν).2.2.2.1 ≤ ‖2 * ((mZero K K' β ν).2.2.2.1 : ℂ) * b‖ := by
    rw [hzn]; nlinarith
  have hzre : (2 * ((mZero K K' β ν).2.2.2.1 : ℂ) * b).re = 2 * (mZero K K' β ν).2.2.2.1 * b.re := by
    simp [Complex.mul_re]
  have hz16 : -((mZero K K' β ν).2.2.2.1 / 16) ≤ (2 * ((mZero K K' β ν).2.2.2.1 : ℂ) * b).re := by
    rw [hzre]; nlinarith
  have hbΩ : b ∈ lowAnnulus ρ B := ⟨hbre, hbρ, hbB⟩
  obtain ⟨hΓn, hΦn, h𝒦n, ⟨hΓI, hΓH⟩, ⟨h𝒦I, h𝒦H⟩, hcolK⟩ :=
    fl_point_bounds Pr ha hν1 hν2 HΓ HΦ (hΩΓ b hbΩ) (hΩΦ b hbΩ) hz16 hz0 (δ := ρ / 2)
      (by positivity) hzδ hPμ0.1 (by linarith [hPμI.2]) H hVm hPf' hRi hR
  -- the column bound
  have hcol1 : BasisTrace.hsNorm (hermiteBasis ha) ((Φ (2 * (mZero K K' β ν).2.2.2.1 * b)).comp
      ((Pr.Sr (ν := ν) (by linarith)).op : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))) ≤
      Kc * (mZero K K' β ν).2.2.2.1 ^ (Dr + 1) /
        Real.sqrt (asmP K K' β ν (mZero K K' β ν) ξm) :=
    hcolN.trans (div_le_div_of_nonneg_right hcolC hsP)
  obtain ⟨hKI, hKH⟩ := hcolK hcolI
  -- the rows
  have hrowΓ : Real.sqrt (Real.sqrt (16 / ‖2 * ((mZero K K' β ν).2.2.2.1 : ℂ) * b‖ ^ 3 +
      32 * (mZero K K' β ν).2.2.2.1 / ‖2 * ((mZero K K' β ν).2.2.2.1 : ℂ) * b‖ ^ 4)) *
      Real.sqrt ((1 + 2 * Crho) * asmP K K' β ν (mZero K K' β ν) ξm) ≤
      Real.sqrt (Real.sqrt (128 / ρ ^ 3 + 512 / ρ ^ 4)) * Real.sqrt (1 + 2 * Crho) *
        Real.sqrt (asmP K K' β ν (mZero K K' β ν) ξm) /
        Real.sqrt (Real.sqrt ((mZero K K' β ν).2.2.2.1 ^ 3)) := by
    have h1 := sqrt_sqrt_div_le ha (by positivity) (rowΓ_le ha hρ0 hzδ)
    rw [hsR]
    calc _ ≤ Real.sqrt (Real.sqrt (128 / ρ ^ 3 + 512 / ρ ^ 4)) /
          Real.sqrt (Real.sqrt ((mZero K K' β ν).2.2.2.1 ^ 3)) *
          (Real.sqrt (1 + 2 * Crho) * Real.sqrt (asmP K K' β ν (mZero K K' β ν) ξm)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring
  have hrow𝒦 : Real.sqrt (Real.sqrt (4 * ((9 + 6 / (ρ / 2)) * ((C₁ + 12 * (1 + C₁)) /
        ‖2 * ((mZero K K' β ν).2.2.2.1 : ℂ) * b‖)) ^ 2 *
      (16 * (2 * (3 * (mZero K K' β ν).2.2.2.1 / 5) *
        (C₁ / ‖2 * ((mZero K K' β ν).2.2.2.1 : ℂ) * b‖) ^ 2 +
        2 * (130 * (1 + C₁) ^ 2 / ((mZero K K' β ν).2.2.2.1 +
          ‖2 * ((mZero K K' β ν).2.2.2.1 : ℂ) * b‖))) +
        (mZero K K' β ν).2.2.2.1 / 2 * ((9 + 6 / (ρ / 2)) * ((C₁ + 12 * (1 + C₁)) /
          ‖2 * ((mZero K K' β ν).2.2.2.1 : ℂ) * b‖)) ^ 2))) *
      Real.sqrt ((1 + 2 * Crho) * asmP K K' β ν (mZero K K' β ν) ξm) ≤
      Real.sqrt (Real.sqrt (4 * cN ^ 2 * (16 * cD + cN ^ 2 / 2))) * Real.sqrt (1 + 2 * Crho) *
        Real.sqrt (asmP K K' β ν (mZero K K' β ν) ξm) /
        Real.sqrt (Real.sqrt ((mZero K K' β ν).2.2.2.1 ^ 3)) := by
    have h0 := row𝒦_le ha hρ0 hC₁0 hzδ
    rw [← hcN, ← hcD] at h0
    have h1 := sqrt_sqrt_div_le ha (by positivity) h0
    rw [hsR]
    calc _ ≤ Real.sqrt (Real.sqrt (4 * cN ^ 2 * (16 * cD + cN ^ 2 / 2))) /
          Real.sqrt (Real.sqrt ((mZero K K' β ν).2.2.2.1 ^ 3)) *
          (Real.sqrt (1 + 2 * Crho) * Real.sqrt (asmP K K' β ν (mZero K K' β ν) ξm)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring
  have hKrΓ : Real.sqrt (Real.sqrt (128 / ρ ^ 3 + 512 / ρ ^ 4)) * Real.sqrt (1 + 2 * Crho) *
      Real.sqrt (asmP K K' β ν (mZero K K' β ν) ξm) /
      Real.sqrt (Real.sqrt ((mZero K K' β ν).2.2.2.1 ^ 3)) ≤
      Kr * Real.sqrt (asmP K K' β ν (mZero K K' β ν) ξm) /
        Real.sqrt (Real.sqrt ((mZero K K' β ν).2.2.2.1 ^ 3)) := by
    refine div_le_div_of_nonneg_right ?_ ha3s.le
    refine mul_le_mul_of_nonneg_right ?_ hsP
    rw [hKr]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)
  have hKr𝒦 : Real.sqrt (Real.sqrt (4 * cN ^ 2 * (16 * cD + cN ^ 2 / 2))) *
      Real.sqrt (1 + 2 * Crho) * Real.sqrt (asmP K K' β ν (mZero K K' β ν) ξm) /
      Real.sqrt (Real.sqrt ((mZero K K' β ν).2.2.2.1 ^ 3)) ≤
      Kr * Real.sqrt (asmP K K' β ν (mZero K K' β ν) ξm) /
        Real.sqrt (Real.sqrt ((mZero K K' β ν).2.2.2.1 ^ 3)) := by
    refine div_le_div_of_nonneg_right ?_ ha3s.le
    refine mul_le_mul_of_nonneg_right ?_ hsP
    rw [hKr]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)
  have hΓrow := hΓH.trans (hrowΓ.trans hKrΓ)
  have h𝒦row := h𝒦H.trans (hrow𝒦.trans hKr𝒦)
  -- `√rΓEΦ = √rΓ - √r𝒦`
  have hdiff : ((Pr.Sr (ν := ν) (by linarith)).op : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).comp
        ((Γ (2 * (mZero K K' β ν).2.2.2.1 * b)).comp
          ((Pr.ME.op : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).comp
            (Φ (2 * (mZero K K' β ν).2.2.2.1 * b)))) =
      ((Pr.Sr (ν := ν) (by linarith)).op : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).comp (Γ (2 * (mZero K K' β ν).2.2.2.1 * b)) -
      ((Pr.Sr (ν := ν) (by linarith)).op : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).comp
        ((Γ (2 * (mZero K K' β ν).2.2.2.1 * b)).comp
          (1 - (Pr.ME.op : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).comp
            (Φ (2 * (mZero K K' β ν).2.2.2.1 * b)))) := by
    ext1 g
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.one_apply, map_sub, sub_sub_cancel]
  obtain ⟨hDI, hDH⟩ := hsNorm_sub_le' (hermiteBasis ha) hΓI h𝒦I
  rw [← hdiff] at hDI hDH
  refine ⟨⟨hcolI, hcol1⟩, ⟨hKI, hKH.trans ?_⟩, ⟨hΓI, hΓrow⟩, ⟨h𝒦I, h𝒦row⟩,
    ⟨hDI, hDH.trans (by linarith)⟩, ?_⟩
  · rw [e6]
    exact mul_le_mul_of_nonneg_left hcol1 (by positivity)
  · have h := fl_norms_le ha hρ0 hC₁0 hzδ hΦn hΓn h𝒦n
    rw [← hcN, ← hKn] at h
    exact h

end FLLocalized

end ThermoBlowup
