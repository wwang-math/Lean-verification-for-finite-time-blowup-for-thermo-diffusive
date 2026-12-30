/-
# Corollaries of Theorem A

Formal derivations, from the formal statement `TheoremA`, of two consequences stated in the
paper:

* `sharpness_of_theoremA` — *Sharpness across diffusivities* (Introduction, "Highlights";
  Remark `rc9:meaning`): no fixed positive increment extends Wang's range `ρ < 1/(1-ν)` uniformly
  as `ν ↑ 1`; for every `δ > 0` there are `ν` arbitrarily close to one and integers
  `ρ ∈ (ρ*(ν), ρ*(ν) + δ)` for which blowup occurs.
* `vanishing_rate_of_theoremA` — Corollary `evo:vanishing` (*a reaction rate vanishing at
  zero*): with `v = T + 1`, a smooth rate `g` equal to `v` near zero with `g(v) ≥ v/2` gives a
  blowup example with data satisfying `u₀ + v₀ ≥ 1` (the setting of La–Roquejoffre–Ryzhik and
  Leontev–Ryzhik without their upper growth bound).
-/
import ThermoBlowup.Statement
import ThermoBlowup.MaxPrinciple
import ThermoBlowup.Maximality
import ThermoBlowup.Parameters
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Normed.Group.Bounded

open Set Filter Topology Real
open scoped ContDiff

namespace ThermoBlowup

/-! ### Sharpness across diffusivities -/

/-- **Sharpness across diffusivities.** Assuming Theorem A: for every `δ > 0` and every
`ν₀ < 1` there are `ν ∈ (ν₀, 1)` and an integer `ρ` with `ρ*(ν) < ρ < ρ*(ν) + δ` for which the
temperature of a classical solution with smooth compactly supported data blows up in finite time
while the fuel stays bounded. -/
theorem sharpness_of_theoremA (hA : TheoremA) {δ : ℝ} (hδ : 0 < δ) {ν₀ : ℝ} (hν₀ : ν₀ < 1) :
    ∃ ν : ℝ, ν₀ < ν ∧ ν < 1 ∧ ∃ ρ : ℕ, rhoStar ν < ρ ∧ (ρ : ℝ) < rhoStar ν + δ ∧
      ∃ F₀ T₀ : ℝ → ℝ, IsAdmissibleDatum F₀ ∧ IsAdmissibleDatum T₀ ∧
        ∃ τstar : ℝ, ∃ F T : ℝ → ℝ → ℝ,
          IsMaximalClassicalSolution ν (expPow ρ) F₀ T₀ τstar F T ∧
          (∀ τ ∈ Ico 0 τstar, ∀ X, 0 ≤ F τ X ∧ F τ X ≤ ⨆ x, F₀ x) ∧
          Tendsto (fun τ => T τ 0) (𝓝[<] τstar) atTop := by
  obtain ⟨εstar, hε, hmain⟩ := hA
  set ν₁ := max ν₀ (max (2 / 3) (1 / (1 + εstar))) with hν₁
  have hν₁lt : ν₁ < 1 := by
    refine max_lt hν₀ (max_lt (by norm_num) ?_)
    rw [div_lt_one (by linarith)]; linarith
  obtain ⟨ν, hν, hν1, n, hn1, hn2⟩ := exists_nu_near_one_integer_in_window hδ hν₁lt
  have hνa : ν₀ < ν := lt_of_le_of_lt (le_max_left _ _) hν
  have hνb : 2 / 3 < ν := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνc : 1 / (1 + εstar) < ν :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  have hν0 : 0 < ν := by linarith
  have h1 : 1 < ν⁻¹ := by rw [lt_inv_comm₀ one_pos hν0]; simpa using hν1
  have h2 : ν⁻¹ < 3 / 2 := ((inv_range_iff ν).mpr ⟨hνb, hν1⟩).2
  have h3 : ν⁻¹ < 1 + εstar := by
    rw [inv_lt_comm₀ hν0 (by linarith)]
    simpa [one_div] using hνc
  obtain ⟨F₀, T₀, hF₀, hT₀, τstar, F, T, hmax, hfuel, hblow, -⟩ :=
    hmain ν n h1 (lt_min h2 h3) (by simpa [rhoStar] using hn1)
  exact ⟨ν, hνa, hν1, n, hn1, hn2, F₀, T₀, hF₀, hT₀, τstar, F, T, hmax, hfuel, hblow⟩

/-! ### A reaction rate vanishing at zero (Corollary `evo:vanishing`) -/

/-- A smooth cutoff, `0` on `(-∞, 1/2]` and `1` on `[1, ∞)`. -/
noncomputable def chi0 (v : ℝ) : ℝ := smoothTransition (2 * v - 1)

lemma chi0_eq_zero {v : ℝ} (hv : v ≤ 1 / 2) : chi0 v = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

lemma chi0_eq_one {v : ℝ} (hv : 1 ≤ v) : chi0 v = 1 :=
  smoothTransition.one_of_one_le (by linarith)

lemma chi0_nonneg (v : ℝ) : 0 ≤ chi0 v := smoothTransition.nonneg _

lemma chi0_le_one (v : ℝ) : chi0 v ≤ 1 := smoothTransition.le_one _

/-- The rate of Corollary `evo:vanishing`:
`g(v) = (1 - χ₀(v)) v + χ₀(v) exp((v-1)^ρ)`. -/
noncomputable def vanishingRate (ρ : ℕ) (v : ℝ) : ℝ :=
  (1 - chi0 v) * v + chi0 v * exp ((v - 1) ^ ρ)

lemma vanishingRate_contDiff (ρ : ℕ) : ContDiff ℝ ∞ (vanishingRate ρ) := by
  have hχ : ContDiff ℝ ∞ chi0 :=
    (smoothTransition.contDiff (n := ⊤)).comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  unfold vanishingRate
  exact ((contDiff_const.sub hχ).mul contDiff_id).add
    (hχ.mul ((contDiff_id.sub contDiff_const).pow ρ).exp)

lemma vanishingRate_eq_self (ρ : ℕ) {v : ℝ} (hv : v ≤ 1 / 2) : vanishingRate ρ v = v := by
  simp [vanishingRate, chi0_eq_zero hv]

lemma vanishingRate_eq_exp (ρ : ℕ) {v : ℝ} (hv : 1 ≤ v) :
    vanishingRate ρ v = exp ((v - 1) ^ ρ) := by
  simp [vanishingRate, chi0_eq_one hv]

/-- `g(v) ≥ v/2` for `v ≥ 0` (so `g(v) ≥ c v` with `c = 1/2`). -/
lemma vanishingRate_ge {ρ : ℕ} (hρ : 1 ≤ ρ) {v : ℝ} (hv : 0 ≤ v) : v / 2 ≤ vanishingRate ρ v := by
  rcases le_or_gt v (1 / 2) with h1 | h1
  · rw [vanishingRate_eq_self ρ h1]; linarith
  rcases lt_or_ge v 1 with h2 | h2
  · -- `1/2 < v < 1`: a convex combination of `v` and `exp((v-1)^ρ) ≥ 1/2`
    have hpow : -(1 / 2) ≤ (v - 1) ^ ρ := by
      have habs : |v - 1| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
      have h3 : |(v - 1) ^ ρ| ≤ (1 / 2) ^ ρ := by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) habs ρ
      have h4 : ((1 : ℝ) / 2) ^ ρ ≤ 1 / 2 := by
        calc ((1 : ℝ) / 2) ^ ρ ≤ (1 / 2) ^ 1 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hρ
          _ = 1 / 2 := by norm_num
      have := neg_abs_le ((v - 1) ^ ρ)
      linarith
    have hexp : 1 / 2 ≤ exp ((v - 1) ^ ρ) := by
      have := add_one_le_exp ((v - 1) ^ ρ)
      linarith
    have hc0 := chi0_nonneg v
    have hc1 := chi0_le_one v
    unfold vanishingRate
    nlinarith
  · -- `v ≥ 1`
    rw [vanishingRate_eq_exp ρ h2]
    have hexp := add_one_le_exp ((v - 1) ^ ρ)
    rcases le_or_gt (v - 1) 1 with h3 | h3
    · have : 0 ≤ (v - 1) ^ ρ := pow_nonneg (by linarith) ρ
      linarith
    · have : v - 1 ≤ (v - 1) ^ ρ := le_self_pow₀ h3.le (by omega)
      linarith

lemma vanishingRate_zero (ρ : ℕ) : vanishingRate ρ 0 = 0 :=
  vanishingRate_eq_self ρ (by norm_num)

/-- Adding a constant to the temperature: if `g₂(T + c) = g₁(T)` along the solution, then
`(F, T + c)` solves the system with rate `g₂` and data `(F₀, T₀ + c)`. -/
theorem IsClassicalSolution.shift_temp {ν : ℝ} {g₁ g₂ : ℝ → ℝ} {F₀ T₀ : ℝ → ℝ} {τmax : ℝ}
    {F T : ℝ → ℝ → ℝ} (c : ℝ) (hsol : IsClassicalSolution ν g₁ F₀ T₀ τmax F T)
    (hg : ∀ τ ∈ Ioo 0 τmax, ∀ X, g₂ (T τ X + c) = g₁ (T τ X)) :
    IsClassicalSolution ν g₂ F₀ (fun x => T₀ x + c) τmax F (fun t x => T t x + c) := by
  have hdT : dTime (fun t x => T t x + c) = dTime T := by
    funext τ X; simp [dTime, deriv_add_const]
  have hdX : dSpace (fun t x => T t x + c) = dSpace T := by
    funext τ X; simp [dSpace, deriv_add_const]
  have hdX2 : dSpace2 (fun t x => T t x + c) = dSpace2 T := by
    funext τ X
    simp only [dSpace2]
    congr 1
    funext y
    exact deriv_add_const c
  refine
    { pos_time := hsol.pos_time
      initial_F := hsol.initial_F
      initial_T := fun X => by simp [hsol.initial_T]
      cont_F := hsol.cont_F
      cont_T := hsol.cont_T.add continuousOn_const
      diffTime_F := hsol.diffTime_F
      diffTime_T := fun τ hτ X => (hsol.diffTime_T τ hτ X).add_const c
      contDiffSpace_F := hsol.contDiffSpace_F
      contDiffSpace_T := fun τ hτ => (hsol.contDiffSpace_T τ hτ).add contDiff_const
      contDeriv_F := hsol.contDeriv_F
      contDeriv_T := by rw [hdT, hdX, hdX2]; exact hsol.contDeriv_T
      pde_F := fun τ hτ X => by rw [hsol.pde_F τ hτ X, hg τ hτ X]
      pde_T := fun τ hτ X => by rw [hdT, hdX2, hsol.pde_T τ hτ X, hg τ hτ X]
      bounded := fun τ' hτ' => ?_ }
  obtain ⟨M, hM⟩ := hsol.bounded τ' hτ'
  refine ⟨M + |c|, fun τ hτ X => ⟨by linarith [(hM τ hτ X).1, abs_nonneg c], ?_⟩⟩
  calc |T τ X + c| ≤ |T τ X| + |c| := abs_add_le _ _
    _ ≤ M + |c| := by linarith [(hM τ hτ X).2]

/-- **Corollary `evo:vanishing`**, derived from Theorem A. For every admissible `(ν, ρ)` there is
a blowup example for the smooth rate `g = vanishingRate ρ`, which equals `v` near zero, satisfies
`g(v) ≥ v/2` for `v ≥ 0` and `g(0) = 0`, with smooth bounded data `u₀ ≥ 0`, `u₀ + v₀ ≥ 1`. -/
theorem vanishing_rate_of_theoremA (hA : TheoremA) :
    ∃ εstar : ℝ, 0 < εstar ∧
      ∀ (ν : ℝ) (ρ : ℕ), 1 < ν⁻¹ → ν⁻¹ < min (3 / 2) (1 + εstar) → 1 / (1 - ν) < (ρ : ℝ) →
        ContDiff ℝ ∞ (vanishingRate ρ) ∧ (∀ v ≤ 1 / 2, vanishingRate ρ v = v) ∧
        (∀ v, 0 ≤ v → v / 2 ≤ vanishingRate ρ v) ∧ vanishingRate ρ 0 = 0 ∧
        ∃ u₀ v₀ : ℝ → ℝ, ContDiff ℝ ∞ u₀ ∧ ContDiff ℝ ∞ v₀ ∧
          (∃ M, ∀ x, |u₀ x| ≤ M ∧ |v₀ x| ≤ M) ∧ (∀ x, 0 ≤ u₀ x) ∧ (∀ x, 1 ≤ u₀ x + v₀ x) ∧
          ∃ τstar : ℝ, ∃ u v : ℝ → ℝ → ℝ,
            IsMaximalClassicalSolution ν (vanishingRate ρ) u₀ v₀ τstar u v ∧
            Tendsto (fun τ => v τ 0) (𝓝[<] τstar) atTop := by
  obtain ⟨εstar, hε, hmain⟩ := hA
  refine ⟨εstar, hε, fun ν ρ h1 h2 hρ => ?_⟩
  obtain ⟨hνr, -, hρ2, -, hν0⟩ := hypotheses_A_to_main h1 h2 hρ
  obtain ⟨F₀, T₀, hF₀, hT₀, τstar, F, T, ⟨hsol, -⟩, -, hblow, -⟩ := hmain ν ρ h1 h2 hρ
  have hρ1 : 1 ≤ ρ := by omega
  refine ⟨vanishingRate_contDiff ρ, fun v hv => vanishingRate_eq_self ρ hv,
    fun v hv => vanishingRate_ge hρ1 hv, vanishingRate_zero ρ, F₀, fun x => T₀ x + 1,
    hF₀.smooth, hT₀.smooth.add contDiff_const, ?_, hF₀.nonneg, ?_, ?_⟩
  · obtain ⟨M₁, hM₁⟩ := hF₀.smooth.continuous.bounded_above_of_compact_support hF₀.compactSupport
    obtain ⟨M₂, hM₂⟩ := hT₀.smooth.continuous.bounded_above_of_compact_support hT₀.compactSupport
    refine ⟨max M₁ (M₂ + 1), fun x => ⟨?_, ?_⟩⟩
    · exact le_trans (by simpa using hM₁ x) (le_max_left _ _)
    · have h := hM₂ x
      rw [Real.norm_eq_abs] at h
      calc |T₀ x + 1| ≤ |T₀ x| + |1| := abs_add_le _ _
        _ ≤ M₂ + 1 := by simp; linarith
        _ ≤ max M₁ (M₂ + 1) := le_max_right _ _
  · intro x
    have := hF₀.nonneg x
    have := hT₀.nonneg x
    linarith
  · -- the shifted solution `(F, T + 1)`
    have hTnn := hsol.temp_nonneg hν0.le (fun y => (expPow_pos ρ y).le) hF₀.nonneg hT₀.nonneg
    have hsol' := hsol.shift_temp (g₂ := vanishingRate ρ) 1 fun τ hτ X => by
      rw [vanishingRate_eq_exp ρ (by linarith [hTnn τ ⟨hτ.1.le, hτ.2⟩ X])]
      simp [expPow]
    have hblow' : Tendsto (fun τ => T τ 0 + 1) (𝓝[<] τstar) atTop :=
      tendsto_atTop_add_const_right _ 1 hblow
    exact ⟨τstar, F, fun t x => T t x + 1, isMaximal_of_tendsto_atTop hsol' hblow', hblow'⟩

end ThermoBlowup
