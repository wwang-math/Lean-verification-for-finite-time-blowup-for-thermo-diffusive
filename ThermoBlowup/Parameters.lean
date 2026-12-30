/-
# The parameters `ν`, `L`, `ρ`, `p` and Remark `rc9:meaning`

The paper uses `L = ν⁻¹`, `p = ρ/(ρ-1)` and the threshold `ρ*(ν) = 1/(1-ν)` of Wang.
We record:

* the equivalence of the hypotheses of Theorem A (`1 < ν⁻¹ < 3/2`, `ρ > 1/(1-ν)`) and of
  Theorem `rc9:main` (`ν ∈ (2/3, 1)`, `ρ ≥ 2`, `p < L`);
* the two quantitative assertions of Remark `rc9:meaning`:
  - `exp(v^n) ≤ e · exp(v^γ)` for every real `γ ≥ n` and `v ≥ 0`;
  - for every `δ > 0` there are `ν` arbitrarily close to `1` and integers
    `n ∈ (ρ*(ν), ρ*(ν) + δ)` (sharpness across diffusivities).
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Real

namespace ThermoBlowup

/-- The exponent `p = ρ/(ρ-1)`. -/
noncomputable def pExp (ρ : ℝ) : ℝ := ρ / (ρ - 1)

/-- Wang's threshold `ρ*(ν) = 1/(1-ν)`. -/
noncomputable def rhoStar (ν : ℝ) : ℝ := 1 / (1 - ν)

/-- `1 < ν⁻¹ < 3/2` iff `2/3 < ν < 1`. -/
lemma inv_range_iff (ν : ℝ) : (1 < ν⁻¹ ∧ ν⁻¹ < 3 / 2) ↔ (2 / 3 < ν ∧ ν < 1) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hν : 0 < ν := by
      by_contra h
      push Not at h
      have : ν⁻¹ ≤ 0 := inv_nonpos.mpr h
      linarith
    refine ⟨?_, ?_⟩
    · have := (inv_lt_comm₀ hν (by norm_num : (0:ℝ) < 3 / 2)).mp h2
      norm_num at this
      linarith
    · have := (lt_inv_comm₀ (by norm_num : (0:ℝ) < 1) hν).mp h1
      simpa using this
  · rintro ⟨h1, h2⟩
    have hν : 0 < ν := by linarith
    refine ⟨?_, ?_⟩
    · rw [lt_inv_comm₀ (by norm_num) hν]; simpa using h2
    · rw [inv_lt_comm₀ hν (by norm_num)]; norm_num; linarith

/-- For `0 < ν < 1` and `ρ > 1`: `ρ > 1/(1-ν)` iff `p = ρ/(ρ-1) < L = ν⁻¹`. -/
lemma rho_gt_iff_p_lt_L {ν ρ : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) (hρ : 1 < ρ) :
    rhoStar ν < ρ ↔ pExp ρ < ν⁻¹ := by
  unfold rhoStar pExp
  have h1 : 0 < 1 - ν := by linarith
  have h2 : 0 < ρ - 1 := by linarith
  rw [div_lt_iff₀ h1, div_lt_iff₀ h2, inv_mul_eq_div, lt_div_iff₀ hν0]
  constructor <;> intro h <;> nlinarith

/-- Under the hypotheses of Theorem A, the integer `ρ` is at least `4` (since `ν > 2/3`). -/
lemma four_le_rho {ν : ℝ} {ρ : ℕ} (hν : 2 / 3 < ν) (hν1 : ν < 1) (hρ : rhoStar ν < ρ) :
    4 ≤ ρ := by
  unfold rhoStar at hρ
  have h1 : 0 < 1 - ν := by linarith
  have h3 : (3 : ℝ) < 1 / (1 - ν) := by
    rw [lt_div_iff₀ h1]; linarith
  have : (3 : ℝ) < ρ := lt_trans h3 hρ
  exact_mod_cast this

/-- `p = ρ/(ρ-1) > 1` for `ρ > 1`. -/
lemma one_lt_pExp {ρ : ℝ} (hρ : 1 < ρ) : 1 < pExp ρ := by
  unfold pExp
  rw [lt_div_iff₀ (by linarith)]
  linarith

/-- **Translation of the hypotheses of Theorem A into those of Theorem `rc9:main`.** -/
lemma hypotheses_A_to_main {ν : ℝ} {ρ : ℕ} {εstar : ℝ} (h1 : 1 < ν⁻¹)
    (h2 : ν⁻¹ < min (3 / 2) (1 + εstar)) (hρ : 1 / (1 - ν) < (ρ : ℝ)) :
    (2 / 3 < ν ∧ ν < 1) ∧ ν⁻¹ < 1 + εstar ∧ 2 ≤ ρ ∧ pExp ρ < ν⁻¹ ∧ 0 < ν := by
  have hν := (inv_range_iff ν).mp ⟨h1, lt_of_lt_of_le h2 (min_le_left _ _)⟩
  have h4 : 4 ≤ ρ := four_le_rho hν.1 hν.2 hρ
  have hρ1 : (1 : ℝ) < ρ := by
    have : (4 : ℝ) ≤ ρ := by exact_mod_cast h4
    linarith
  refine ⟨hν, lt_of_lt_of_le h2 (min_le_right _ _), by omega, ?_, by linarith [hν.1]⟩
  exact (rho_gt_iff_p_lt_L (by linarith [hν.1]) hν.2 hρ1).mp hρ

/-! ### Remark `rc9:meaning` -/

/-- For every real `γ ≥ n` the rate `exp(v^n)` is bounded by `e · exp(v^γ)` on `v ≥ 0`
(so the class of rates bounded by `C exp(Z v^γ)` contains `exp(v^n)`). -/
theorem exp_pow_le_e_mul_exp_rpow {n : ℕ} {γ : ℝ} (hγ : (n : ℝ) ≤ γ) {v : ℝ} (hv : 0 ≤ v) :
    exp (v ^ n) ≤ exp 1 * exp (v ^ γ) := by
  rw [← exp_add]
  apply exp_le_exp.mpr
  rcases le_total v 1 with h | h
  · have h1 : v ^ n ≤ 1 := pow_le_one₀ hv h
    have h2 : 0 ≤ v ^ γ := rpow_nonneg hv γ
    linarith
  · have h1 : v ^ (n : ℝ) ≤ v ^ γ := rpow_le_rpow_of_exponent_le h hγ
    rw [rpow_natCast] at h1
    linarith

/-- **Sharpness across diffusivities** (Remark `rc9:meaning`): for every `δ > 0` and every
`ν₀ < 1` there are `ν ∈ (ν₀, 1)` and an integer `n` with `ρ*(ν) < n < ρ*(ν) + δ`. -/
theorem exists_nu_near_one_integer_in_window {δ : ℝ} (hδ : 0 < δ) {ν₀ : ℝ} (hν₀ : ν₀ < 1) :
    ∃ ν : ℝ, ν₀ < ν ∧ ν < 1 ∧ ∃ n : ℕ, rhoStar ν < n ∧ (n : ℝ) < rhoStar ν + δ := by
  set η : ℝ := min 1 δ / 2 with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η < 1 := by
    have : min 1 δ ≤ 1 := min_le_left _ _
    linarith
  have hηδ : η < δ := by
    have : min 1 δ ≤ δ := min_le_right _ _
    linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - ν₀) + 2)
  have h1ν₀ : 0 < 1 - ν₀ := by linarith
  have hpos : 0 < 1 / (1 - ν₀) := by positivity
  have hnη : 1 < (n : ℝ) - η := by linarith
  have hnη0 : 0 < (n : ℝ) - η := by linarith
  refine ⟨1 - 1 / ((n : ℝ) - η), ?_, ?_, n, ?_, ?_⟩
  · -- `ν₀ < 1 - 1/(n-η)` iff `1/(n-η) < 1 - ν₀`
    have : 1 / ((n : ℝ) - η) < 1 - ν₀ := by
      rw [div_lt_iff₀ hnη0]
      have : 1 / (1 - ν₀) < (n : ℝ) - η := by linarith
      rw [div_lt_iff₀ h1ν₀] at this
      linarith
    linarith
  · have : 0 < 1 / ((n : ℝ) - η) := by positivity
    linarith
  · unfold rhoStar
    rw [sub_sub_cancel, one_div_one_div]
    linarith
  · unfold rhoStar
    rw [sub_sub_cancel, one_div_one_div]
    linarith

end ThermoBlowup
