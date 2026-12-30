/-
# The hot half-line along curves of parameters, V: the regime

This file connects the abstract two-solution estimates (`HotTwo.lip`, `HotTwo.rem`,
`hot_cand_exists`) with the solutions of Lemma `hotv3:construction` (`HotRegionSol`).

* In the fixed coordinate `y = x - R`, a solution gives `ρ(y) = -f'/f`, `τ(y) = w' - v_a = ω'`,
  `W(y) = W(R + y)`, with `w(R + y) = W(y) + ∫₀^y τ`, `f(R + y) = A exp(-∫₀^y ρ)` and the
  differentiated system of `HotTwo` (`hot_y_system`, `hotTwo_of_sys`).
* In the regime of `hot_region_bvp`, the solution satisfies the bounds used in Step 5:
  `|ρ| ≤ 5P/x`, the kernel bound `ρ + ax/(2ν) ≥ ax/(6ν) + P/(16x) - 6/x` (from
  `Q ≥ c(a²x² + P²/x²)`), `0 ≤ τ ≤ 11b_*/x²`, `P²/(50x²) ≤ E ≤ 6P²/x²`, and the reaction bound
  with logarithmic weights `r(1 + Λℓ)² ≤ 4·10⁶P²A/(νx)` for `Λ ≤ 2P`, `ℓ ≤ min(y, log 2x)`
  (`hot_y_bounds`), which is the paper's absorption of `P log(x/R)` by the fuel decay.
-/
import ThermoBlowup.HotC1Cand
import ThermoBlowup.HotC1Free

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

/-- The fuel slope in the fixed coordinate: `ρ(y) = -f'(R + y)/f(R + y)`. -/
noncomputable def hotRhoY (f f' : ℝ → ℝ) (R y : ℝ) : ℝ := -f' (R + y) / f (R + y)

/-- The temperature correction slope `τ(y) = w'(R + y) - v_a(R + y)` (`= ω'`). -/
noncomputable def hotTauY (a : ℝ) (w' : ℝ → ℝ) (R y : ℝ) : ℝ := w' (R + y) - vA a (R + y)

/-- The free temperature in the fixed coordinate, `W(R + y)`. -/
noncomputable def hotWY (a R wp y : ℝ) : ℝ := Wfree a R wp (R + y)

lemma continuous_hotWY {a : ℝ} (ha : 0 < a) (R wp : ℝ) : Continuous (hotWY a R wp) :=
  continuous_iff_continuousAt.mpr fun y =>
    ((hasDerivAt_Wfree ha (R + y)).comp_const_add R y).continuousAt

/-- **The hot system in the fixed coordinate.** -/
theorem hot_y_system {ν a μ R A wp : ℝ} {f f' w w' : ℝ → ℝ} (hν : 0 < ν) (ha : 0 < a)
    (hsys : ∀ x ≥ R, HasDerivAt f (f' x) x ∧
      HasDerivAt f' ((a * x * f' x - (μ - exp (w x)) * f x) / ν) x ∧
      HasDerivAt w (w' x) x ∧
      HasDerivAt w' (a * x * w' x - 1 / ν * exp (w x) * f x + 2 * a) x)
    (hfR : f R = A) (hwR : w R = wp) (hfpos : ∀ x ≥ R, 0 < f x) :
    (∀ y ≥ (0 : ℝ), w (R + y) = hotWY a R wp y + ∫ u in (0 : ℝ)..y, hotTauY a w' R u) ∧
    (∀ y ≥ (0 : ℝ), f (R + y) = exp (log A - ∫ u in (0 : ℝ)..y, hotRhoY f f' R u)) ∧
    (∀ y ≥ (0 : ℝ), HasDerivAt (hotRhoY f f' R) (hotRhoY f f' R y ^ 2 +
      a * (R + y) / ν * hotRhoY f f' R y -
      (exp (hotWY a R wp y + ∫ u in (0 : ℝ)..y, hotTauY a w' R u) - μ) / ν) y) ∧
    (∀ y ≥ (0 : ℝ), HasDerivAt (hotTauY a w' R) (a * (R + y) * hotTauY a w' R y -
      1 / ν * exp (hotWY a R wp y + ∫ u in (0 : ℝ)..y, hotTauY a w' R u) *
        exp (log A - ∫ u in (0 : ℝ)..y, hotRhoY f f' R u)) y) := by
  have hA : 0 < A := hfR ▸ hfpos R le_rfl
  -- raw derivatives
  have hρraw : ∀ y ≥ (0 : ℝ), HasDerivAt (hotRhoY f f' R) (hotRhoY f f' R y ^ 2 +
      a * (R + y) / ν * hotRhoY f f' R y - (exp (w (R + y)) - μ) / ν) y := by
    intro y hy
    obtain ⟨h1, h2, -, -⟩ := hsys (R + y) (by linarith)
    have hf0 := hfpos (R + y) (by linarith)
    have h3 := ((h2.comp_const_add R y).neg).fun_div (h1.comp_const_add R y) hf0.ne'
    unfold hotRhoY
    refine h3.congr_deriv ?_
    simp only [Pi.neg_apply]
    field_simp
    ring
  have hτraw : ∀ y ≥ (0 : ℝ), HasDerivAt (hotTauY a w' R) (a * (R + y) * hotTauY a w' R y -
      1 / ν * exp (w (R + y)) * f (R + y)) y := by
    intro y hy
    obtain ⟨-, -, -, h4⟩ := hsys (R + y) (by linarith)
    have h5 := (h4.comp_const_add R y).sub ((hasDerivAt_vA ha (R + y)).comp_const_add R y)
    unfold hotTauY
    refine h5.congr_deriv ?_
    ring
  have hcρ : ContinuousOn (hotRhoY f f' R) (Ici 0) := continuousOn_of_hasDerivAt_Ici hρraw
  have hcτ : ContinuousOn (hotTauY a w' R) (Ici 0) := continuousOn_of_hasDerivAt_Ici hτraw
  have hm : Continuous fun y : ℝ => max y 0 := continuous_id.max continuous_const
  have hmI : ∀ y : ℝ, max y 0 ∈ Ici (0 : ℝ) := fun y => le_max_right y 0
  have hcρ' : Continuous fun y => hotRhoY f f' R (max y 0) := hcρ.comp_continuous hm hmI
  have hcτ' : Continuous fun y => hotTauY a w' R (max y 0) := hcτ.comp_continuous hm hmI
  have hcongr : ∀ (g : ℝ → ℝ) (y : ℝ), 0 ≤ y →
      (∫ u in (0 : ℝ)..y, g (max u 0)) = ∫ u in (0 : ℝ)..y, g u := by
    intro g y hy
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hy] at hu
    simp only [max_eq_left hu.1]
  -- the temperature identity
  have hw : ∀ y ≥ (0 : ℝ), w (R + y) = hotWY a R wp y + ∫ u in (0 : ℝ)..y, hotTauY a w' R u := by
    intro Y hY
    have hd : ∀ t ∈ Icc (0 : ℝ) Y, HasDerivAt (fun y => w (R + y) - hotWY a R wp y -
        ∫ u in (0 : ℝ)..y, hotTauY a w' R (max u 0)) 0 t := by
      intro t ht
      obtain ⟨-, -, h3, -⟩ := hsys (R + t) (by linarith [ht.1])
      have h5 := ((h3.comp_const_add R t).sub
        ((hasDerivAt_Wfree (R := R) (wp := wp) ha (R + t)).comp_const_add R t)).sub
        (hcτ'.integral_hasStrictDerivAt 0 t).hasDerivAt
      unfold hotWY
      refine h5.congr_deriv ?_
      simp only [max_eq_left ht.1]
      unfold hotTauY
      ring
    have h := eq_of_hasDerivAt_zero hY hd
    simp only [add_zero, intervalIntegral.integral_same, sub_zero] at h
    rw [hcongr _ Y hY] at h
    have e : hotWY a R wp 0 = wp := by unfold hotWY; rw [add_zero, Wfree_self]
    rw [e, hwR, sub_self] at h
    linarith
  -- the fuel identity
  have hf : ∀ y ≥ (0 : ℝ), f (R + y) = exp (log A - ∫ u in (0 : ℝ)..y, hotRhoY f f' R u) := by
    intro Y hY
    have hd : ∀ t ∈ Icc (0 : ℝ) Y, HasDerivAt (fun y => log (f (R + y)) +
        ∫ u in (0 : ℝ)..y, hotRhoY f f' R (max u 0)) 0 t := by
      intro t ht
      obtain ⟨h1, -, -, -⟩ := hsys (R + t) (by linarith [ht.1])
      have hf0 := hfpos (R + t) (by linarith [ht.1])
      have h5 := ((h1.comp_const_add R t).log hf0.ne').add
        (hcρ'.integral_hasStrictDerivAt 0 t).hasDerivAt
      refine h5.congr_deriv ?_
      simp only [max_eq_left ht.1]
      unfold hotRhoY
      field_simp
      ring
    have h := eq_of_hasDerivAt_zero hY hd
    simp only [add_zero, intervalIntegral.integral_same] at h
    rw [hcongr _ Y hY, hfR] at h
    rw [← exp_log (hfpos (R + Y) (by linarith))]
    congr 1
    linarith
  refine ⟨hw, hf, fun y hy => ?_, fun y hy => ?_⟩
  · have h := hρraw y hy
    rw [hw y hy] at h
    exact h
  · have h := hτraw y hy
    rw [hw y hy, hf y hy] at h
    exact h

/-- **Two hot solutions give a `HotTwo` pair** in the fixed coordinate (`L = 1/ν`). -/
theorem hotTwo_of_sys {ν a₁ a₀ μ₁ μ₀ R₁ R₀ A₁ A₀ wp₁ wp₀ : ℝ}
    {f₁ f₁' w₁ w₁' f₀ f₀' w₀ w₀' : ℝ → ℝ} (hν : 0 < ν) (ha₁ : 0 < a₁) (ha₀ : 0 < a₀)
    (hR₁ : 1 ≤ R₁) (hR₀ : 1 ≤ R₀)
    (hsys₁ : ∀ x ≥ R₁, HasDerivAt f₁ (f₁' x) x ∧
      HasDerivAt f₁' ((a₁ * x * f₁' x - (μ₁ - exp (w₁ x)) * f₁ x) / ν) x ∧
      HasDerivAt w₁ (w₁' x) x ∧
      HasDerivAt w₁' (a₁ * x * w₁' x - 1 / ν * exp (w₁ x) * f₁ x + 2 * a₁) x)
    (hfR₁ : f₁ R₁ = A₁) (hwR₁ : w₁ R₁ = wp₁) (hfpos₁ : ∀ x ≥ R₁, 0 < f₁ x)
    (hsys₀ : ∀ x ≥ R₀, HasDerivAt f₀ (f₀' x) x ∧
      HasDerivAt f₀' ((a₀ * x * f₀' x - (μ₀ - exp (w₀ x)) * f₀ x) / ν) x ∧
      HasDerivAt w₀ (w₀' x) x ∧
      HasDerivAt w₀' (a₀ * x * w₀' x - 1 / ν * exp (w₀ x) * f₀ x + 2 * a₀) x)
    (hfR₀ : f₀ R₀ = A₀) (hwR₀ : w₀ R₀ = wp₀) (hfpos₀ : ∀ x ≥ R₀, 0 < f₀ x) :
    HotTwo ν (1 / ν) a₁ a₀ R₁ R₀ μ₁ μ₀ (log A₁) (log A₀) (hotWY a₁ R₁ wp₁) (hotWY a₀ R₀ wp₀)
      (hotRhoY f₁ f₁' R₁) (hotRhoY f₀ f₀' R₀) (hotTauY a₁ w₁' R₁) (hotTauY a₀ w₀' R₀) := by
  obtain ⟨-, -, h1ρ, h1τ⟩ := hot_y_system hν ha₁ hsys₁ hfR₁ hwR₁ hfpos₁
  obtain ⟨-, -, h0ρ, h0τ⟩ := hot_y_system hν ha₀ hsys₀ hfR₀ hwR₀ hfpos₀
  exact ⟨hν, by positivity, ha₀, ha₁, hR₀, hR₁, (continuous_hotWY ha₁ R₁ wp₁).continuousOn,
    (continuous_hotWY ha₀ R₀ wp₀).continuousOn, h1ρ, h0ρ, h1τ, h0τ⟩

/-! ### The regime -/

/-- The parameter regime of `hot_region_bvp`. -/
def HotReg (C₀ c₀ β ν a μ lam s : ℝ) : Prop :=
  4 * |C₀| + |c₀| + 60000 ≤ log β ∧ ν ∈ Icc (1 / 2 : ℝ) 1 ∧ log β ≤ a ∧ a ≤ 3 * log β ∧
    Pstar a ≤ 32 * β * a ∧ 0 < μ ∧ μ ≤ C₀ * a / β ∧ |lam - 1| ≤ 1 / 10 ∧ |s| ≤ 1

/-- `δ_β = β^{-1.7} ≤ 10⁻²⁰` once `log β ≥ 60000`. -/
lemma hotδ_le {β : ℝ} (hβ : 60000 ≤ log β) : hotδ β ≤ 1 / 10 ^ 20 := by
  unfold hotδ
  have h1 : (60000 : ℝ) ^ 5 / (5 : ℕ).factorial ≤ exp 60000 :=
    Real.pow_div_factorial_le_exp (x := 60000) (by norm_num) 5
  have h2 : exp 60000 ≤ exp (17 / 10 * log β) := exp_le_exp.mpr (by linarith)
  have h3 : (10 : ℝ) ^ 20 ≤ exp (17 / 10 * log β) := by
    have : (10 : ℝ) ^ 20 ≤ (60000 : ℝ) ^ 5 / (5 : ℕ).factorial := by
      norm_num [Nat.factorial]
    linarith
  rw [exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) h3

/-- **The facts of the regime**: `a ≥ 50000`, `P ≥ 1000a²`, `1 ≤ R ≤ 11/10`, `0 < A ≤ 1`,
`4μ ≤ a`, `8νμ ≤ a²R²`, and the smallness `b_* = P²A/a ≤ δ_β/8 ≤ 10⁻²¹`. -/
theorem HotReg.facts {C₀ c₀ β ν a μ lam s : ℝ} (h : HotReg C₀ c₀ β ν a μ lam s) :
    1 / 2 ≤ ν ∧ ν ≤ 1 ∧ 50000 ≤ a ∧ 1000 * a ^ 2 ≤ Pstar a ∧ 1 ≤ hotR c₀ β a ∧
      hotR c₀ β a ≤ 11 / 10 ∧ 0 < hotA β lam s ∧ hotA β lam s ≤ 1 ∧ 0 < μ ∧ 4 * μ ≤ a ∧
      8 * ν * μ ≤ a ^ 2 * hotR c₀ β a ^ 2 ∧
      Pstar a ^ 2 * hotA β lam s / a ≤ 1 / (8 * 10 ^ 20) := by
  obtain ⟨hβ, hν, ha, ha3, hP, hμ0, hμC, hlam, hs⟩ := h
  have hD := hotData_regime hν hβ ha ha3 hP hμ0 hμC hlam hs
  have hc := abs_nonneg c₀
  have hC := abs_nonneg C₀
  obtain ⟨ha5, -, hP2, hR1, hR2⟩ := hot_numeric (by linarith : |c₀| + 50000 ≤ log β) ha
  obtain ⟨hA0, hA1, -⟩ := hotA_bounds (by linarith) hlam hs
  have hδ := hotδ_le (by linarith : (60000 : ℝ) ≤ log β)
  have hsm := hD.hsmall
  have hΘ := hD.hTheta
  have hν0 : 0 < ν := by linarith [hν.1]
  have ha0 : 0 < a := by linarith
  have he : 2 < exp 1 := by linarith [exp_one_gt_d9]
  have hsmall : Pstar a ^ 2 * hotA β lam s / a ≤ 1 / (8 * 10 ^ 20) := by
    rw [div_le_iff₀ ha0]
    have h1 : 8 * (Pstar a ^ 2 * hotA β lam s) ≤
        2 * (1 / ν) * exp 1 * (2 * Pstar a ^ 2) * hotA β lam s *
          hotTheta ν (hotR c₀ β a) (2 * Pstar a ^ 2) (Pstar a / 5) (Pstar a / 20) := by
      have h2 : 1 ≤ 1 / ν := by rw [le_div_iff₀ hν0]; linarith [hν.2]
      have h3 : 0 ≤ Pstar a ^ 2 * hotA β lam s := by positivity
      have h4 : 2 * (1 / ν) * exp 1 * (2 * Pstar a ^ 2) * hotA β lam s *
          hotTheta ν (hotR c₀ β a) (2 * Pstar a ^ 2) (Pstar a / 5) (Pstar a / 20) =
          4 * ((1 / ν) * exp 1 * hotTheta ν (hotR c₀ β a) (2 * Pstar a ^ 2) (Pstar a / 5)
            (Pstar a / 20)) * (Pstar a ^ 2 * hotA β lam s) := by ring
      have h5 : 2 ≤ (1 / ν) * exp 1 * hotTheta ν (hotR c₀ β a) (2 * Pstar a ^ 2) (Pstar a / 5)
          (Pstar a / 20) := by
        have h6 : 2 ≤ (1 / ν) * exp 1 := by nlinarith
        nlinarith
      rw [h4]
      nlinarith
    have h7 : a * hotδ β ≤ a * (1 / 10 ^ 20) := mul_le_mul_of_nonneg_left hδ ha0.le
    have e : 1 / (8 * 10 ^ 20) * a = a * (1 / 10 ^ 20) / 8 := by ring
    rw [e]
    linarith
  exact ⟨hν.1, hν.2, ha5, hP2, hR1, hR2, hA0, hA1, hμ0, hD.hμa4, hD.hμ8, hsmall⟩

/-! ### Scalar inequalities -/

/-- `(1 + u)² ≤ 1602 e^{u/20}` for `u ≥ 0`. -/
lemma one_add_sq_le_exp20 {u : ℝ} (hu : 0 ≤ u) : (1 + u) ^ 2 ≤ 1602 * exp (u / 20) := by
  have h1 := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ u / 20)
  have h2 : 1 ≤ exp (u / 20) := one_le_exp (by positivity)
  nlinarith

/-- `(1 + u)² ≤ 18 e^{u/2}` for `u ≥ 0`. -/
lemma one_add_sq_le_exp2 {u : ℝ} (hu : 0 ≤ u) : (1 + u) ^ 2 ≤ 18 * exp (u / 2) := by
  have h1 := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ u / 2)
  have h2 : 1 ≤ exp (u / 2) := one_le_exp (by positivity)
  nlinarith

/-- `P²e^{-P/25} ≤ 1250`. -/
lemma sq_mul_exp_neg_le {P : ℝ} (hP : 0 ≤ P) : P ^ 2 * exp (-(P / 25)) ≤ 1250 := by
  have h1 := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ P / 25)
  have h2 : P ^ 2 ≤ 1250 * exp (P / 25) := by nlinarith
  have h3 : exp (P / 25) * exp (-(P / 25)) = 1 := by rw [← exp_add]; simp
  calc P ^ 2 * exp (-(P / 25)) ≤ 1250 * exp (P / 25) * exp (-(P / 25)) :=
        mul_le_mul_of_nonneg_right h2 (exp_pos _).le
    _ = 1250 := by rw [mul_assoc, h3, mul_one]

/-- `(1 + log z)² ≤ 18√z` for `z ≥ 1`. -/
lemma one_add_log_sq_le {z : ℝ} (hz : 1 ≤ z) : (1 + log z) ^ 2 ≤ 18 * √z := by
  have hl : 0 ≤ log z := log_nonneg hz
  have h1 := one_add_sq_le_exp2 hl
  have h2 : √z = exp (log z / 2) := by
    have h3 : exp (log z / 2) ^ 2 = z := by
      rw [← exp_nat_mul]; push_cast; rw [mul_div_cancel₀ _ two_ne_zero, exp_log (by linarith)]
    rw [← Real.sqrt_sq (exp_pos (log z / 2)).le, h3]
  rw [h2]; exact h1

/-- **The Riccati root bounds**: with `Q = a²x²/(4ν²) + (E - μ)/ν`, `P²/(50x²) ≤ E ≤ 6P²/x²`,
`8νμ ≤ a²x²` and `4μ ≤ a`: `√Q ≥ ax/(6ν) + P/(16x)` and `|ρ_r| ≤ 4P/x + 1/(2x)`. -/
lemma rhoR_bounds_abs {ν a μ x E P : ℝ} (hν2 : 1 / 2 ≤ ν) (hν1 : ν ≤ 1) (ha : 0 < a)
    (hx : 0 < x) (hμ : 0 ≤ μ) (hμ8 : 8 * ν * μ ≤ a ^ 2 * x ^ 2) (hμa : 4 * μ ≤ a) (hP : 0 ≤ P)
    (hE1 : P ^ 2 / (50 * x ^ 2) ≤ E) (hE2 : E ≤ 6 * P ^ 2 / x ^ 2) :
    a * x / (6 * ν) + P / (16 * x) ≤ √(a ^ 2 * x ^ 2 / (4 * ν ^ 2) + (E - μ) / ν) ∧
      |-(a * x) / (2 * ν) + √(a ^ 2 * x ^ 2 / (4 * ν ^ 2) + (E - μ) / ν)| ≤
        4 * P / x + 1 / (2 * x) := by
  have hν : 0 < ν := by linarith
  have hE0 : 0 ≤ E := le_trans (by positivity) hE1
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = a * x / ν := ⟨_, rfl⟩
  have hh0 : 0 < h := by rw [hh]; positivity
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = μ / ν := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := by rw [hm]; positivity
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = E / ν := ⟨_, rfl⟩
  have he0 : 0 ≤ e := by rw [he]; positivity
  have hμν : m ≤ h ^ 2 / 8 := by
    rw [hm, hh, div_pow, div_le_div_iff₀ hν (by norm_num), div_mul_eq_mul_div,
      le_div_iff₀ (by positivity)]
    nlinarith
  have hQh : a ^ 2 * x ^ 2 / (4 * ν ^ 2) + (E - μ) / ν = h ^ 2 / 4 + e - m := by
    rw [hh, he, hm]; field_simp; ring
  rw [hQh]
  have he1 : E ≤ e := by rw [he, le_div_iff₀ hν]; nlinarith
  have he2 : e ≤ 2 * E := by rw [he, div_le_iff₀ hν]; nlinarith
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = √e := ⟨_, rfl⟩
  have hv0 : 0 ≤ v := by rw [hv]; exact Real.sqrt_nonneg _
  have hv2 : v ^ 2 = e := by rw [hv]; exact Real.sq_sqrt he0
  have hvP : P / (8 * x) ≤ v := by
    rw [hv, Real.le_sqrt (by positivity) he0]
    have h2 : (P / (8 * x)) ^ 2 ≤ P ^ 2 / (50 * x ^ 2) := by
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg P, sq_nonneg x]
    linarith
  have hQ0 : 0 ≤ h ^ 2 / 4 + e - m := by nlinarith
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = √(h ^ 2 / 4 + e - m) := ⟨_, rfl⟩
  rw [← hS]
  have hS0 : 0 ≤ S := by rw [hS]; exact Real.sqrt_nonneg _
  have hS2 : S ^ 2 = h ^ 2 / 4 + e - m := by rw [hS]; exact Real.sq_sqrt hQ0
  have e1 : -(a * x) / (2 * ν) = -(h / 2) := by rw [hh]; ring
  rw [e1]
  refine ⟨?_, ?_⟩
  · have e2 : a * x / (6 * ν) = h / 6 := by rw [hh]; ring
    rw [e2]
    have h1 : P / (16 * x) ≤ v / 2 := by
      have e3 : P / (16 * x) = P / (8 * x) / 2 := by field_simp; ring
      linarith
    have h2 : (h / 6 + v / 2) ^ 2 ≤ S ^ 2 := by
      rw [hS2]; nlinarith [sq_nonneg (h / 6 - v / 2)]
    have h3 : h / 6 + v / 2 ≤ S :=
      (pow_le_pow_iff_left₀ (by positivity) hS0 two_ne_zero).mp h2
    linarith
  · -- upper bound `ρ_r ≤ v ≤ 4P/x`
    have hup : -(h / 2) + S ≤ v := by
      have h1 : S ^ 2 ≤ (h / 2 + v) ^ 2 := by
        rw [hS2]
        have e3 : (h / 2 + v) ^ 2 = h ^ 2 / 4 + h * v + e := by rw [← hv2]; ring
        rw [e3]
        linarith [mul_nonneg hh0.le hv0]
      have h2 : S ≤ h / 2 + v := (pow_le_pow_iff_left₀ hS0 (by positivity) two_ne_zero).mp h1
      linarith
    have hv4 : v ≤ 4 * P / x := by
      have h1 : v ^ 2 ≤ (4 * P / x) ^ 2 := by
        rw [hv2]
        have h2 : 2 * E ≤ (4 * P / x) ^ 2 := by
          have h3 : (4 * P / x) ^ 2 = 16 * P ^ 2 / x ^ 2 := by field_simp; ring
          rw [h3]
          have h4 : 2 * (6 * P ^ 2 / x ^ 2) ≤ 16 * P ^ 2 / x ^ 2 := by
            rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
            nlinarith [sq_nonneg P]
          linarith
        linarith
      have h5 : 0 ≤ 4 * P / x := by positivity
      exact (pow_le_pow_iff_left₀ hv0 h5 two_ne_zero).mp h1
    -- lower bound `ρ_r ≥ -2μ/(ax) ≥ -1/(2x)`
    have hlow : -(1 / (2 * x)) ≤ -(h / 2) + S := by
      have hprod : (-(h / 2) + S) * (S + h / 2) = e - m := by linear_combination hS2
      by_cases hr0 : 0 ≤ -(h / 2) + S
      · have : 0 ≤ 1 / (2 * x) := by positivity
        linarith
      · push Not at hr0
        have h1 : (-(h / 2) + S) * (S + h / 2) ≤ (-(h / 2) + S) * (h / 2) :=
          mul_le_mul_of_nonpos_left (by linarith) hr0.le
        have h3 : -m ≤ (-(h / 2) + S) * (h / 2) := by linarith
        have h4 : m / (h / 2) ≤ 1 / (2 * x) := by
          rw [hm, hh]
          have e5 : μ / ν / (a * x / ν / 2) = 2 * μ / (a * x) := by field_simp
          rw [e5, div_le_div_iff₀ (by positivity) (by positivity)]
          have h6 : 4 * μ * x ≤ a * x := mul_le_mul_of_nonneg_right hμa hx.le
          linarith
        have h5 : -(m / (h / 2)) ≤ -(h / 2) + S := by
          rw [← neg_div, div_le_iff₀ (by positivity)]
          linarith
        linarith
    rw [abs_le]
    constructor
    · have : 0 ≤ 4 * P / x := by positivity
      linarith
    · have : 0 ≤ 1 / (2 * x) := by positivity
      linarith
set_option maxHeartbeats 4000000 in
/-- **The bounds of one hot solution** in the fixed coordinate `x = R + y` (Steps 1–3 of
`hotv3:construction` in the form used for the parameter derivatives). -/
theorem hot_y_bounds {C₀ c₀ β ν a μ lam s : ℝ} {f f' w w' : ℝ → ℝ}
    (hreg : HotReg C₀ c₀ β ν a μ lam s) (hS : HotRegionSol ν a μ c₀ β lam s f f' w w') :
    (∀ y ≥ (0 : ℝ), |hotRhoY f f' (hotR c₀ β a) y| ≤ 5 * Pstar a / (hotR c₀ β a + y)) ∧
    (∀ y ≥ (0 : ℝ), a * (hotR c₀ β a + y) / (6 * ν) + Pstar a / (16 * (hotR c₀ β a + y)) -
      6 / (hotR c₀ β a + y) ≤
        hotRhoY f f' (hotR c₀ β a) y + a * (hotR c₀ β a + y) / (2 * ν)) ∧
    (∀ y ≥ (0 : ℝ), 0 ≤ hotTauY a w' (hotR c₀ β a) y ∧
      hotTauY a w' (hotR c₀ β a) y ≤
        11 * (Pstar a ^ 2 * hotA β lam s / a) / (hotR c₀ β a + y) ^ 2) ∧
    (∀ y ≥ (0 : ℝ), Pstar a ^ 2 / (50 * (hotR c₀ β a + y) ^ 2) ≤
        exp (hotWY a (hotR c₀ β a) (hotwp ν a β lam s) y +
          ∫ u in (0 : ℝ)..y, hotTauY a w' (hotR c₀ β a) u) ∧
      exp (hotWY a (hotR c₀ β a) (hotwp ν a β lam s) y +
          ∫ u in (0 : ℝ)..y, hotTauY a w' (hotR c₀ β a) u) ≤
        6 * Pstar a ^ 2 / (hotR c₀ β a + y) ^ 2) ∧
    (∀ y ≥ (0 : ℝ), ∀ ℓ Λ : ℝ, 0 ≤ ℓ → ℓ ≤ y → ℓ ≤ log (2 * (hotR c₀ β a + y)) → 0 ≤ Λ →
      Λ ≤ 2 * Pstar a →
      1 / ν * exp (hotWY a (hotR c₀ β a) (hotwp ν a β lam s) y +
          ∫ u in (0 : ℝ)..y, hotTauY a w' (hotR c₀ β a) u) *
        exp (log (hotA β lam s) - ∫ u in (0 : ℝ)..y, hotRhoY f f' (hotR c₀ β a) u) *
          (1 + Λ * ℓ) ^ 2 ≤
        2 * 10 ^ 6 * Pstar a ^ 2 * hotA β lam s / ν / (hotR c₀ β a + y)) := by
  obtain ⟨hν1, hν2, ha5, hP2, hR1, hR2, hA0, hA1, hμ0, hμa, hμ8, -⟩ := hreg.facts
  obtain ⟨hsys, hfR, hwR, -, hσ, hτb, hEb, hfpos, hfnear, hffar, -, -, -, -, -⟩ := hS
  have hν0 : 0 < ν := by linarith
  have ha0 : 0 < a := by linarith
  obtain ⟨hwy, hfy, -, -⟩ := hot_y_system hν0 ha0 hsys hfR hwR hfpos
  set P := Pstar a with hPdef
  set R := hotR c₀ β a with hRdef
  set A := hotA β lam s with hAdef
  have hP0 : 0 < P := by nlinarith
  have hP7 : 7 ≤ P := by nlinarith
  have hμa1 : μ / a ≤ 1 / 4 := by rw [div_le_iff₀ ha0]; linarith
  have hμa0 : 0 ≤ μ / a := by positivity
  -- the Riccati root at `x = R + y`
  have hroot : ∀ y ≥ (0 : ℝ),
      a * (R + y) / (6 * ν) + P / (16 * (R + y)) ≤
        √(a ^ 2 * (R + y) ^ 2 / (4 * ν ^ 2) + (exp (w (R + y)) - μ) / ν) ∧
      |-(a * (R + y)) / (2 * ν) +
        √(a ^ 2 * (R + y) ^ 2 / (4 * ν ^ 2) + (exp (w (R + y)) - μ) / ν)| ≤
        4 * P / (R + y) + 1 / (2 * (R + y)) := by
    intro y hy
    have hx : 0 < R + y := by linarith
    have hμ8' : 8 * ν * μ ≤ a ^ 2 * (R + y) ^ 2 := by
      have : a ^ 2 * R ^ 2 ≤ a ^ 2 * (R + y) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 2) (sq_nonneg a)
      linarith
    obtain ⟨hE1, hE2⟩ := hEb (R + y) (by linarith)
    exact rhoR_bounds_abs hν1 hν2 ha0 hx hμ0.le hμ8' hμa hP0.le hE1 hE2
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, ?_⟩
  · -- `|ρ| ≤ 5P/x`
    have hx : 0 < R + y := by linarith
    have h1 := hσ (R + y) (by linarith)
    obtain ⟨-, h2⟩ := hroot y hy
    unfold rhoR Qf at h1
    have h3 : |hotRhoY f f' R y| ≤ 6 / (R + y) + (4 * P / (R + y) + 1 / (2 * (R + y))) := by
      unfold hotRhoY
      have := abs_sub_abs_le_abs_sub (-f' (R + y) / f (R + y))
        (-(a * (R + y)) / (2 * ν) +
          √(a ^ 2 * (R + y) ^ 2 / (4 * ν ^ 2) + (exp (w (R + y)) - μ) / ν))
      linarith
    have e : 6 / (R + y) + (4 * P / (R + y) + 1 / (2 * (R + y))) = (4 * P + 13 / 2) / (R + y) := by
      field_simp; ring
    rw [e] at h3
    exact h3.trans (div_le_div_of_nonneg_right (by linarith) hx.le)
  · -- the kernel bound
    have hx : 0 < R + y := by linarith
    have h1 := hσ (R + y) (by linarith)
    obtain ⟨h2, -⟩ := hroot y hy
    unfold rhoR Qf at h1
    rw [abs_le] at h1
    unfold hotRhoY
    have e : -(a * (R + y)) / (2 * ν) + a * (R + y) / (2 * ν) = 0 := by ring
    linarith [h1.1]
  · -- the temperature correction
    have hx : 1 ≤ R + y := by linarith
    obtain ⟨h1, h2⟩ := hτb (R + y) (by linarith)
    refine ⟨h1, h2.trans ?_⟩
    have h3 : (R + y) ^ (μ / a) ≤ R + y := by
      have := Real.rpow_le_rpow_of_exponent_le hx (by linarith : μ / a ≤ 1)
      rwa [Real.rpow_one] at this
    have h4 : 0 ≤ 11 * (P ^ 2 * A / a) := by positivity
    calc 11 * (P ^ 2 * A / a) * (R + y) ^ (μ / a) / (R + y) ^ 3 ≤
          11 * (P ^ 2 * A / a) * (R + y) / (R + y) ^ 3 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3 h4) (by positivity)
      _ = 11 * (P ^ 2 * A / a) / (R + y) ^ 2 := by field_simp
  · rw [← hwy y hy]
    exact hEb (R + y) (by linarith)
  · -- the reaction with logarithmic weights
    intro y hy ℓ Λ hℓ0 hℓy hℓlog hΛ0 hΛP
    have hx1 : 1 ≤ R + y := by linarith
    have hx : 0 < R + y := by linarith
    rw [← hwy y hy, ← hfy y hy]
    obtain ⟨-, hE2⟩ := hEb (R + y) (by linarith)
    have hf0 := hfpos (R + y) (by linarith)
    have hΛℓ0 : 0 ≤ 1 + Λ * ℓ := by positivity
    rcases le_total (R + y) 2 with hx2 | hx2
    · -- near the edge: `(1 + Λℓ)² ≤ 4(1 + Py)² ≤ 6408e^{Py/20}`
      have hf1 := hfnear (R + y) ⟨by linarith, hx2⟩
      have e1 : R + y - R = y := by ring
      rw [e1] at hf1
      have h1 : (1 + Λ * ℓ) ^ 2 ≤ 4 * (1 + P * y) ^ 2 := by
        have h2 : 1 + Λ * ℓ ≤ 2 * (1 + P * y) := by
          have : Λ * ℓ ≤ 2 * P * y := mul_le_mul hΛP hℓy hℓ0 (by positivity)
          linarith
        have := pow_le_pow_left₀ hΛℓ0 h2 2
        nlinarith
      have h3 := one_add_sq_le_exp20 (by positivity : 0 ≤ P * y)
      have h4 : (1 + Λ * ℓ) ^ 2 ≤ 6408 * exp (P * y / 20) := by linarith
      have h5 : exp (-(P * y / 20)) * exp (P * y / 20) = 1 := by rw [← exp_add]; simp
      have h6 : 6 * P ^ 2 / (R + y) ^ 2 ≤ 6 * P ^ 2 / (R + y) :=
        div_le_div_of_nonneg_left (by positivity) hx (by nlinarith)
      calc 1 / ν * exp (w (R + y)) * f (R + y) * (1 + Λ * ℓ) ^ 2 ≤
            1 / ν * (6 * P ^ 2 / (R + y)) * (A * exp (-(P * y / 20))) *
              (6408 * exp (P * y / 20)) := by
            gcongr
            · exact hE2.trans h6
          _ = 38448 * P ^ 2 * A / ν / (R + y) * (exp (-(P * y / 20)) * exp (P * y / 20)) := by
            field_simp; ring
          _ ≤ 2 * 10 ^ 6 * P ^ 2 * A / ν / (R + y) := by
            rw [h5, mul_one]
            apply div_le_div_of_nonneg_right _ hx.le
            apply div_le_div_of_nonneg_right _ hν0.le
            nlinarith [mul_pos (pow_pos hP0 2) hA0]
    · -- far from the edge: `(1 + Λℓ)² ≤ 9P²·26√x`, `f ≤ Ae^{-P/25}√x`
      have hf1 := hffar (R + y) hx2
      have hsx : 0 ≤ √(R + y) := Real.sqrt_nonneg _
      have hrp : ((R + y) / 2) ^ (μ / a) ≤ √(R + y) := by
        have h1 : ((R + y) / 2) ^ (μ / a) ≤ ((R + y) / 2) ^ (1 / (2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        rw [← Real.sqrt_eq_rpow] at h1
        exact h1.trans (Real.sqrt_le_sqrt (by linarith))
      have hl0 : 0 ≤ log (2 * (R + y)) := log_nonneg (by linarith)
      have h1 : (1 + Λ * ℓ) ^ 2 ≤ (9 * P ^ 2) * (26 * √(R + y)) := by
        have h2 : 1 + Λ * ℓ ≤ (1 + 2 * P) * (1 + log (2 * (R + y))) := by
          have : Λ * ℓ ≤ 2 * P * log (2 * (R + y)) := mul_le_mul hΛP hℓlog hℓ0 (by positivity)
          nlinarith
        have h3 := pow_le_pow_left₀ hΛℓ0 h2 2
        have h4 := one_add_log_sq_le (by linarith : (1 : ℝ) ≤ 2 * (R + y))
        have h5 : √(2 * (R + y)) ≤ 142 / 100 * √(R + y) := by
          rw [Real.sqrt_mul (by norm_num)]
          exact mul_le_mul_of_nonneg_right sqrt_two_le hsx
        have h6 : (1 + 2 * P) ^ 2 ≤ 9 * P ^ 2 := by nlinarith
        have h7 : (1 + log (2 * (R + y))) ^ 2 ≤ 26 * √(R + y) := by nlinarith
        rw [mul_pow] at h3
        calc (1 + Λ * ℓ) ^ 2 ≤ (1 + 2 * P) ^ 2 * (1 + log (2 * (R + y))) ^ 2 := h3
          _ ≤ (9 * P ^ 2) * (26 * √(R + y)) :=
            mul_le_mul h6 h7 (sq_nonneg _) (by positivity)
      have hsq : √(R + y) * √(R + y) = R + y := Real.mul_self_sqrt hx.le
      have hPe := sq_mul_exp_neg_le hP0.le
      calc 1 / ν * exp (w (R + y)) * f (R + y) * (1 + Λ * ℓ) ^ 2 ≤
            1 / ν * (6 * P ^ 2 / (R + y) ^ 2) * (A * exp (-(P / 25)) * √(R + y)) *
              ((9 * P ^ 2) * (26 * √(R + y))) := by
            gcongr
            exact hf1.trans (mul_le_mul_of_nonneg_left hrp (by positivity))
          _ = 1404 * P ^ 2 * A / ν / (R + y) * (P ^ 2 * exp (-(P / 25))) *
              (√(R + y) * √(R + y) / (R + y)) := by
            field_simp; ring
          _ ≤ 2 * 10 ^ 6 * P ^ 2 * A / ν / (R + y) := by
            rw [hsq, div_self hx.ne', mul_one]
            have h8 : 0 ≤ 1404 * P ^ 2 * A / ν / (R + y) := by positivity
            calc 1404 * P ^ 2 * A / ν / (R + y) * (P ^ 2 * exp (-(P / 25))) ≤
                  1404 * P ^ 2 * A / ν / (R + y) * 1250 := mul_le_mul_of_nonneg_left hPe h8
              _ ≤ 2 * 10 ^ 6 * P ^ 2 * A / ν / (R + y) := by
                have e : 1404 * P ^ 2 * A / ν / (R + y) * 1250 =
                    1755000 * P ^ 2 * A / ν / (R + y) := by ring
                rw [e]
                apply div_le_div_of_nonneg_right _ hx.le
                apply div_le_div_of_nonneg_right _ hν0.le
                nlinarith [mul_pos (pow_pos hP0 2) hA0]

/-- `log(x₀/R₀) ≤ y` and `log(x₀/R₀) ≤ log(2x₁)` for nearby edges. -/
lemma log_ratio_le {R₀ R₁ y : ℝ} (hR₀ : 1 ≤ R₀) (hR₁ : 1 ≤ R₁) (hy : 0 ≤ y)
    (hdR : |R₁ - R₀| ≤ 1 / 12) :
    0 ≤ log ((R₀ + y) / R₀) ∧ log ((R₀ + y) / R₀) ≤ y ∧
      log ((R₀ + y) / R₀) ≤ log (2 * (R₁ + y)) := by
  have hR₀0 : 0 < R₀ := by linarith
  have h1 : 1 ≤ (R₀ + y) / R₀ := by rw [le_div_iff₀ hR₀0]; linarith
  refine ⟨log_nonneg h1, ?_, ?_⟩
  · have h2 := Real.log_le_sub_one_of_pos (by positivity : 0 < (R₀ + y) / R₀)
    have h3 : (R₀ + y) / R₀ - 1 = y / R₀ := by field_simp; ring
    have h4 : y / R₀ ≤ y := div_le_self hy hR₀
    linarith
  · apply log_le_log (by positivity)
    have h5 : (R₀ + y) / R₀ ≤ R₀ + y := div_le_self (by linarith) hR₀
    have := (abs_le.mp hdR).1
    linarith

set_option maxHeartbeats 8000000 in
/-- **The bounds for two nearby hot solutions** (the hypotheses of `HotTwo.lip` and
`HotTwo.rem`), with `k₁ = P₀/32`, `k₂ = a₀/(16ν)`, `C_ρ = 20P₀`, `δ_τ = 1`, `C_E = 96P₀²`,
`Λ = P₀` and `C_r = 32·10⁶P₀²A₀/ν`. -/
theorem hot_pair_bounds {C₀ c₀ β ν a₁ μ₁ lam₁ s₁ a₀ μ₀ lam₀ s₀ : ℝ}
    {f₁ f₁' w₁ w₁' f₀ f₀' w₀ w₀' : ℝ → ℝ}
    (hreg₁ : HotReg C₀ c₀ β ν a₁ μ₁ lam₁ s₁) (hS₁ : HotRegionSol ν a₁ μ₁ c₀ β lam₁ s₁ f₁ f₁' w₁ w₁')
    (hreg₀ : HotReg C₀ c₀ β ν a₀ μ₀ lam₀ s₀) (hS₀ : HotRegionSol ν a₀ μ₀ c₀ β lam₀ s₀ f₀ f₀' w₀ w₀')
    (hda : |a₁ - a₀| ≤ a₀ / 12) (hdR : |hotR c₀ β a₁ - hotR c₀ β a₀| ≤ 1 / 12)
    (hP1 : Pstar a₁ ≤ 2 * Pstar a₀) (hP2 : Pstar a₀ ≤ 2 * Pstar a₁)
    (hA : hotA β lam₁ s₁ ≤ 2 * hotA β lam₀ s₀) :
    (∀ y ≥ (0 : ℝ), Pstar a₀ / 32 / (hotR c₀ β a₀ + y) ≤
        hotRhoY f₁ f₁' (hotR c₀ β a₁) y + hotRhoY f₀ f₀' (hotR c₀ β a₀) y +
          a₁ * (hotR c₀ β a₁ + y) / ν ∧
      a₀ / (16 * ν) * (hotR c₀ β a₀ + y) ≤
        hotRhoY f₁ f₁' (hotR c₀ β a₁) y + hotRhoY f₀ f₀' (hotR c₀ β a₀) y +
          a₁ * (hotR c₀ β a₁ + y) / ν) ∧
    (∀ y ≥ (0 : ℝ), |hotRhoY f₁ f₁' (hotR c₀ β a₁) y| ≤ 20 * Pstar a₀ / (hotR c₀ β a₀ + y) ∧
      |hotRhoY f₀ f₀' (hotR c₀ β a₀) y| ≤ 20 * Pstar a₀ / (hotR c₀ β a₀ + y)) ∧
    (∀ y ≥ (0 : ℝ), |hotTauY a₁ w₁' (hotR c₀ β a₁) y| ≤ 1 / (hotR c₀ β a₀ + y) ^ 2 ∧
      |hotTauY a₀ w₀' (hotR c₀ β a₀) y| ≤ 1 / (hotR c₀ β a₀ + y) ^ 2) ∧
    (∀ y ≥ (0 : ℝ), exp (hotWY a₁ (hotR c₀ β a₁) (hotwp ν a₁ β lam₁ s₁) y +
          ∫ u in (0 : ℝ)..y, hotTauY a₁ w₁' (hotR c₀ β a₁) u) ≤
        96 * Pstar a₀ ^ 2 / (hotR c₀ β a₀ + y) ^ 2 ∧
      exp (hotWY a₀ (hotR c₀ β a₀) (hotwp ν a₀ β lam₀ s₀) y +
          ∫ u in (0 : ℝ)..y, hotTauY a₀ w₀' (hotR c₀ β a₀) u) ≤
        96 * Pstar a₀ ^ 2 / (hotR c₀ β a₀ + y) ^ 2) ∧
    (∀ y ≥ (0 : ℝ),
      1 / ν * exp (hotWY a₁ (hotR c₀ β a₁) (hotwp ν a₁ β lam₁ s₁) y +
          ∫ u in (0 : ℝ)..y, hotTauY a₁ w₁' (hotR c₀ β a₁) u) *
        exp (log (hotA β lam₁ s₁) - ∫ u in (0 : ℝ)..y, hotRhoY f₁ f₁' (hotR c₀ β a₁) u) *
          (1 + Pstar a₀ * log ((hotR c₀ β a₀ + y) / hotR c₀ β a₀)) ^ 2 ≤
        32 * 10 ^ 6 * Pstar a₀ ^ 2 * hotA β lam₀ s₀ / ν / (hotR c₀ β a₀ + y) ∧
      1 / ν * exp (hotWY a₀ (hotR c₀ β a₀) (hotwp ν a₀ β lam₀ s₀) y +
          ∫ u in (0 : ℝ)..y, hotTauY a₀ w₀' (hotR c₀ β a₀) u) *
        exp (log (hotA β lam₀ s₀) - ∫ u in (0 : ℝ)..y, hotRhoY f₀ f₀' (hotR c₀ β a₀) u) *
          (1 + Pstar a₀ * log ((hotR c₀ β a₀ + y) / hotR c₀ β a₀)) ^ 2 ≤
        32 * 10 ^ 6 * Pstar a₀ ^ 2 * hotA β lam₀ s₀ / ν / (hotR c₀ β a₀ + y)) := by
  obtain ⟨hν1, hν2, ha5, hP2₁, hR1₁, hR2₁, hA0₁, hA1₁, -, -, -, hsm₁⟩ := hreg₁.facts
  obtain ⟨hν1', hν2', ha5₀, hP2₀, hR1₀, hR2₀, hA0₀, hA1₀, -, -, -, hsm₀⟩ := hreg₀.facts
  obtain ⟨hρ₁, hk₁, hτ₁, hE₁, hr₁⟩ := hot_y_bounds hreg₁ hS₁
  obtain ⟨hρ₀, hk₀, hτ₀, hE₀, hr₀⟩ := hot_y_bounds hreg₀ hS₀
  have hν0 : 0 < ν := by linarith
  set P₁ := Pstar a₁ with hP₁def
  set P₀ := Pstar a₀ with hP₀def
  set R₁ := hotR c₀ β a₁ with hR₁def
  set R₀ := hotR c₀ β a₀ with hR₀def
  set A₁ := hotA β lam₁ s₁ with hA₁def
  set A₀ := hotA β lam₀ s₀ with hA₀def
  have hP₀0 : 0 < P₀ := by nlinarith
  have hP₁0 : 0 < P₁ := by nlinarith
  have hP₀big : 400 ≤ P₀ := by nlinarith
  have hP₁big : 400 ≤ P₁ := by nlinarith
  have ha₀0 : 0 < a₀ := by linarith
  obtain ⟨hdR1, hdR2⟩ := abs_le.mp hdR
  obtain ⟨hda1, hda2⟩ := abs_le.mp hda
  -- `x₀/2 ≤ x₁ ≤ 13x₀/12`
  have hx : ∀ y ≥ (0 : ℝ), (R₀ + y) / 2 ≤ R₁ + y ∧ R₁ + y ≤ 13 / 12 * (R₀ + y) := by
    intro y hy; constructor <;> linarith
  -- `b_* ≤ 1/44` at the first point
  have hb₁ : 44 * (P₁ ^ 2 * A₁ / a₁) ≤ 1 := by
    have : P₁ ^ 2 * A₁ / a₁ ≤ 1 / (8 * 10 ^ 20) := hsm₁
    have h2 : (0 : ℝ) < 8 * 10 ^ 20 := by norm_num
    have h3 : 1 / (8 * 10 ^ 20 : ℝ) ≤ 1 / 44 := by norm_num
    linarith
  have hb₀ : 11 * (P₀ ^ 2 * A₀ / a₀) ≤ 1 := by
    have : P₀ ^ 2 * A₀ / a₀ ≤ 1 / (8 * 10 ^ 20) := hsm₀
    have h3 : 1 / (8 * 10 ^ 20 : ℝ) ≤ 1 / 11 := by norm_num
    linarith
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · -- the kernel
    have hx0 : 1 ≤ R₀ + y := by linarith
    have hxp : 0 < R₀ + y := by linarith
    obtain ⟨hxl, hxu⟩ := hx y hy
    have hx1p : 0 < R₁ + y := by linarith
    have h1 := hk₁ y hy
    have h0 := hk₀ y hy
    -- `P₁/(16x₁) ≥ 6/x₁`
    have hP16 : 6 / (R₁ + y) ≤ P₁ / (16 * (R₁ + y)) := by
      rw [div_le_div_iff₀ hx1p (by positivity)]; nlinarith
    -- the `a` terms
    have hax : a₀ * (R₀ + y) / (16 * ν) ≤ a₁ * (R₁ + y) / (6 * ν) + a₀ * (R₀ + y) / (6 * ν) +
        a₁ * (R₁ + y) / (2 * ν) - a₀ * (R₀ + y) / (2 * ν) := by
      have e : a₁ * (R₁ + y) / (6 * ν) + a₀ * (R₀ + y) / (6 * ν) + a₁ * (R₁ + y) / (2 * ν) -
          a₀ * (R₀ + y) / (2 * ν) - a₀ * (R₀ + y) / (16 * ν) =
          (32 * (a₁ * (R₁ + y)) - 19 * (a₀ * (R₀ + y))) / (48 * ν) := by field_simp; ring
      have h2 : 19 * (a₀ * (R₀ + y)) ≤ 32 * (a₁ * (R₁ + y)) := by
        have h3 : 11 / 12 * a₀ ≤ a₁ := by linarith
        have h4 : 11 / 12 * (R₀ + y) ≤ R₁ + y := by linarith
        have h5 : 11 / 12 * a₀ * (11 / 12 * (R₀ + y)) ≤ a₁ * (R₁ + y) :=
          mul_le_mul h3 h4 (by positivity) (by linarith)
        nlinarith
      have : 0 ≤ (32 * (a₁ * (R₁ + y)) - 19 * (a₀ * (R₀ + y))) / (48 * ν) :=
        div_nonneg (by linarith) (by positivity)
      linarith
    have hP32 : P₀ / 32 / (R₀ + y) ≤ P₀ / (16 * (R₀ + y)) - 6 / (R₀ + y) := by
      have e : P₀ / (16 * (R₀ + y)) - 6 / (R₀ + y) = (P₀ / 16 - 6) / (R₀ + y) := by
        field_simp
      rw [e]
      exact div_le_div_of_nonneg_right (by linarith) hxp.le
    have hsum : a₀ * (R₀ + y) / (16 * ν) + P₀ / 32 / (R₀ + y) ≤
        hotRhoY f₁ f₁' R₁ y + hotRhoY f₀ f₀' R₀ y + a₁ * (R₁ + y) / ν := by
      have e : a₁ * (R₁ + y) / ν = a₁ * (R₁ + y) / (2 * ν) + a₁ * (R₁ + y) / (2 * ν) := by
        field_simp; ring
      linarith
    have hpos1 : 0 ≤ P₀ / 32 / (R₀ + y) := by positivity
    have hpos2 : 0 ≤ a₀ * (R₀ + y) / (16 * ν) := by positivity
    have e2 : a₀ / (16 * ν) * (R₀ + y) = a₀ * (R₀ + y) / (16 * ν) := by ring
    constructor
    · linarith
    · rw [e2]; linarith
  · -- the fuel slopes
    have hxp : 0 < R₀ + y := by linarith
    obtain ⟨hxl, hxu⟩ := hx y hy
    constructor
    · refine (hρ₁ y hy).trans ?_
      rw [div_le_div_iff₀ (by linarith) hxp]
      nlinarith
    · exact (hρ₀ y hy).trans (div_le_div_of_nonneg_right (by linarith) hxp.le)
  · -- the temperature corrections
    have hxp : 0 < R₀ + y := by linarith
    obtain ⟨hxl, hxu⟩ := hx y hy
    have hx1p : 0 < R₁ + y := by linarith
    constructor
    · obtain ⟨h1, h2⟩ := hτ₁ y hy
      rw [abs_of_nonneg h1]
      refine h2.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h3 : (R₀ + y) ^ 2 ≤ 4 * (R₁ + y) ^ 2 := by nlinarith
      have h4 : 0 ≤ 11 * (P₁ ^ 2 * A₁ / a₁) := by positivity
      nlinarith
    · obtain ⟨h1, h2⟩ := hτ₀ y hy
      rw [abs_of_nonneg h1]
      exact h2.trans (div_le_div_of_nonneg_right hb₀ (by positivity))
  · -- the potentials
    have hxp : 0 < R₀ + y := by linarith
    obtain ⟨hxl, hxu⟩ := hx y hy
    have hx1p : 0 < R₁ + y := by linarith
    constructor
    · refine (hE₁ y hy).2.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h3 : (R₀ + y) ^ 2 ≤ 4 * (R₁ + y) ^ 2 := by nlinarith
      have h4 : P₁ ^ 2 ≤ 4 * P₀ ^ 2 := by nlinarith
      have h5 : 6 * P₁ ^ 2 * (R₀ + y) ^ 2 ≤ 6 * (4 * P₀ ^ 2) * (4 * (R₁ + y) ^ 2) := by
        have := mul_le_mul h4 h3 (by positivity) (by positivity)
        nlinarith
      linarith
    · refine (hE₀ y hy).2.trans (div_le_div_of_nonneg_right ?_ (by positivity))
      nlinarith
  · -- the reactions
    have hxp : 0 < R₀ + y := by linarith
    obtain ⟨hxl, hxu⟩ := hx y hy
    have hx1p : 0 < R₁ + y := by linarith
    obtain ⟨hl0, hly, hl2⟩ := log_ratio_le hR1₀ hR1₁ hy hdR
    have hl20 : log ((R₀ + y) / R₀) ≤ log (2 * (R₀ + y)) :=
      log_le_log (by positivity) (by
        have := div_le_self hxp.le hR1₀
        linarith)
    constructor
    · refine (hr₁ y hy _ _ hl0 hly hl2 hP₀0.le (by linarith)).trans ?_
      rw [div_le_div_iff₀ hx1p hxp]
      have h1 : P₁ ^ 2 * A₁ ≤ 4 * P₀ ^ 2 * (2 * A₀) := by
        have h4 : P₁ ^ 2 ≤ 4 * P₀ ^ 2 := by nlinarith
        exact mul_le_mul h4 hA (by positivity) (by positivity)
      have h2 : 2 * 10 ^ 6 * P₁ ^ 2 * A₁ / ν ≤ 16 * 10 ^ 6 * P₀ ^ 2 * A₀ / ν := by
        apply div_le_div_of_nonneg_right _ hν0.le; nlinarith
      have h3 : 0 ≤ 2 * 10 ^ 6 * P₁ ^ 2 * A₁ / ν := by positivity
      have h5 : 16 * 10 ^ 6 * P₀ ^ 2 * A₀ / ν * (R₀ + y) ≤
          32 * 10 ^ 6 * P₀ ^ 2 * A₀ / ν * (R₁ + y) := by
        have e : 32 * 10 ^ 6 * P₀ ^ 2 * A₀ / ν * (R₁ + y) =
            16 * 10 ^ 6 * P₀ ^ 2 * A₀ / ν * (2 * (R₁ + y)) := by ring
        rw [e]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h6 := mul_le_mul_of_nonneg_right h2 hxp.le
      linarith
    · refine (hr₀ y hy _ _ hl0 (by linarith) hl20 hP₀0.le (by linarith)).trans ?_
      apply div_le_div_of_nonneg_right _ hxp.le
      apply div_le_div_of_nonneg_right _ hν0.le
      nlinarith [mul_pos (pow_pos hP₀0 2) hA0₀]

/-- **The bounds at one hot solution** used for the derivative candidates: the kernel
`2ρ₀ + a₀x₀/ν ≥ (P₀/16)/x₀, (a₀/(3ν))x₀`, `|ρ₀| ≤ 5P₀/x₀`, `|τ₀| ≤ 11b_*/x₀²`,
`E₀ ≤ 6P₀²/x₀²`, `r₀(1 + P₀ log(x₀/R₀)) ≤ 2·10⁶P₀²A₀/(νx₀)`. -/
theorem hot_cand_bounds {C₀ c₀ β ν a μ lam s : ℝ} {f f' w w' : ℝ → ℝ}
    (hreg : HotReg C₀ c₀ β ν a μ lam s) (hS : HotRegionSol ν a μ c₀ β lam s f f' w w') :
    (∀ y ≥ (0 : ℝ), Pstar a / 16 / (hotR c₀ β a + y) ≤
        2 * hotRhoY f f' (hotR c₀ β a) y + a * (hotR c₀ β a + y) / ν ∧
      a / (3 * ν) * (hotR c₀ β a + y) ≤
        2 * hotRhoY f f' (hotR c₀ β a) y + a * (hotR c₀ β a + y) / ν) ∧
    (∀ y ≥ (0 : ℝ), |hotTauY a w' (hotR c₀ β a) y| ≤
      11 * (Pstar a ^ 2 * hotA β lam s / a) / (hotR c₀ β a + y) ^ 2) ∧
    (∀ y ≥ (0 : ℝ),
      1 / ν * exp (hotWY a (hotR c₀ β a) (hotwp ν a β lam s) y +
          ∫ u in (0 : ℝ)..y, hotTauY a w' (hotR c₀ β a) u) *
        exp (log (hotA β lam s) - ∫ u in (0 : ℝ)..y, hotRhoY f f' (hotR c₀ β a) u) *
          (1 + Pstar a * log ((hotR c₀ β a + y) / hotR c₀ β a)) ≤
        2 * 10 ^ 6 * Pstar a ^ 2 * hotA β lam s / ν / (hotR c₀ β a + y)) := by
  obtain ⟨hν1, hν2, ha5, hP2, hR1, hR2, hA0, hA1, -, -, -, -⟩ := hreg.facts
  obtain ⟨-, hk, hτ, -, hr⟩ := hot_y_bounds hreg hS
  have hν0 : 0 < ν := by linarith
  set P := Pstar a with hPdef
  set R := hotR c₀ β a with hRdef
  have hP0 : 0 < P := by nlinarith
  have hPbig : 400 ≤ P := by nlinarith
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · have hxp : 0 < R + y := by linarith
    have h1 := hk y hy
    have e : 2 * hotRhoY f f' R y + a * (R + y) / ν =
        2 * (hotRhoY f f' R y + a * (R + y) / (2 * ν)) := by field_simp
    rw [e]
    have h2 : P / 16 / (R + y) ≤ 2 * (P / (16 * (R + y)) - 6 / (R + y)) := by
      have e2 : 2 * (P / (16 * (R + y)) - 6 / (R + y)) = (P / 8 - 12) / (R + y) := by
        field_simp; ring
      rw [e2]
      exact div_le_div_of_nonneg_right (by linarith) hxp.le
    have h3 : 0 ≤ a * (R + y) / (6 * ν) := by positivity
    have h4 : 0 ≤ P / 16 / (R + y) := by positivity
    have e3 : a / (3 * ν) * (R + y) = 2 * (a * (R + y) / (6 * ν)) := by field_simp; ring
    constructor
    · linarith
    · rw [e3]
      have h5 : 0 ≤ P / (16 * (R + y)) - 6 / (R + y) := by
        have e4 : P / (16 * (R + y)) - 6 / (R + y) = (P / 16 - 6) / (R + y) := by field_simp
        rw [e4]; exact div_nonneg (by linarith) hxp.le
      linarith
  · obtain ⟨h1, h2⟩ := hτ y hy
    rw [abs_of_nonneg h1]; exact h2
  · have hxp : 0 < R + y := by linarith
    obtain ⟨hl0, hly, hl2⟩ := log_ratio_le hR1 hR1 hy (by simp)
    have h1 := hr y hy _ _ hl0 hly hl2 hP0.le (by linarith)
    have h2 : 1 + P * log ((R + y) / R) ≤ (1 + P * log ((R + y) / R)) ^ 2 := by
      have : 1 ≤ 1 + P * log ((R + y) / R) := by nlinarith [mul_nonneg hP0.le hl0]
      nlinarith
    have h3 : 0 ≤ 1 / ν * exp (hotWY a R (hotwp ν a β lam s) y +
        ∫ u in (0 : ℝ)..y, hotTauY a w' R u) *
          exp (log (hotA β lam s) - ∫ u in (0 : ℝ)..y, hotRhoY f f' R u) := by positivity
    exact (mul_le_mul_of_nonneg_left h2 h3).trans h1

/-! ### Little-o bookkeeping for the remainder constants -/

/-- The first-difference constants are `O(δ)`. -/
lemma hotG0_le {ν a₀ k₁ k₂ Cρ CE Δa ΔR Δμ ΔW K d : ℝ} (hν : 0 < ν) (hk₁ : 0 < k₁)
    (hk₂ : 0 < k₂) (ha₀ : 0 ≤ a₀) (hCρ : 0 ≤ Cρ) (hCE : 0 ≤ CE)
    (hΔa : Δa ≤ K * d) (hΔR : ΔR ≤ K * d) (hΔμ : Δμ ≤ K * d) (hΔW : ΔW ≤ K * d) :
    hotG0 ν a₀ k₁ k₂ Cρ CE Δa ΔR Δμ ΔW ≤
      K * d * ((2 + a₀) * Cρ / (ν * k₂) + CE / (ν * k₁) + 1 / (ν * k₂)) := by
  unfold hotG0
  have h1 : (2 * Δa + a₀ * ΔR) * Cρ / (ν * k₂) ≤ (2 + a₀) * (K * d) * Cρ / (ν * k₂) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ hCρ
    nlinarith
  have h2 : CE * ΔW / (ν * k₁) ≤ CE * (K * d) / (ν * k₁) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hΔW hCE) (by positivity)
  have h3 : Δμ / (ν * k₂) ≤ K * d / (ν * k₂) := div_le_div_of_nonneg_right hΔμ (by positivity)
  have e : K * d * ((2 + a₀) * Cρ / (ν * k₂) + CE / (ν * k₁) + 1 / (ν * k₂)) =
      (2 + a₀) * (K * d) * Cρ / (ν * k₂) + CE * (K * d) / (ν * k₁) + K * d / (ν * k₂) := by ring
  linarith

lemma hotA0_le {ν a₁ a₀ k₁ k₂ Cρ δτ CE Cr Λ Δa ΔR Δμ Δl ΔW K d : ℝ} (hν : 0 < ν)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (ha₁ : 1 ≤ a₁) (ha₀ : 0 ≤ a₀) (hCρ : 0 ≤ Cρ) (hCE : 0 ≤ CE)
    (hδτ : 0 ≤ δτ) (hCr : 0 ≤ Cr) (hΛ : 0 < Λ) (hKd : 0 ≤ K * d)
    (hΔa : Δa ≤ K * d) (hΔR : ΔR ≤ K * d) (hΔμ : Δμ ≤ K * d) (hΔl : Δl ≤ K * d)
    (hΔW : ΔW ≤ K * d) (hΔa0 : 0 ≤ Δa) (hΔR0 : 0 ≤ ΔR) (hΔμ0 : 0 ≤ Δμ) (hΔl0 : 0 ≤ Δl)
    (hΔW0 : 0 ≤ ΔW) :
    hotA0 ν a₁ a₀ k₁ k₂ Cρ δτ CE Cr Λ Δa ΔR Δμ Δl ΔW ≤
      K * d * (2 * ((2 + a₀) * δτ + Cr * (2 +
        ((2 + a₀) * Cρ / (ν * k₂) + CE / (ν * k₁) + 1 / (ν * k₂)) / Λ))) := by
  have hG := hotG0_le (Δa := Δa) (ΔR := ΔR) (Δμ := Δμ) (ΔW := ΔW) (a₀ := a₀) hν hk₁ hk₂ ha₀ hCρ
    hCE hΔa hΔR hΔμ hΔW
  set MG := (2 + a₀) * Cρ / (ν * k₂) + CE / (ν * k₁) + 1 / (ν * k₂) with hMG
  have hG0 : 0 ≤ hotG0 ν a₀ k₁ k₂ Cρ CE Δa ΔR Δμ ΔW := by unfold hotG0; positivity
  unfold hotA0
  have h1 : 2 / a₁ ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h2 : (2 * Δa + a₀ * ΔR) * δτ ≤ (2 + a₀) * (K * d) * δτ :=
    mul_le_mul_of_nonneg_right (by nlinarith) hδτ
  have h3 : hotG0 ν a₀ k₁ k₂ Cρ CE Δa ΔR Δμ ΔW / Λ ≤ K * d * MG / Λ :=
    div_le_div_of_nonneg_right hG hΛ.le
  have h4 : Cr * (ΔW + Δl + hotG0 ν a₀ k₁ k₂ Cρ CE Δa ΔR Δμ ΔW / Λ) ≤
      Cr * (K * d * 2 + K * d * MG / Λ) := mul_le_mul_of_nonneg_left (by linarith) hCr
  have h5 : 0 ≤ (2 * Δa + a₀ * ΔR) * δτ +
      Cr * (ΔW + Δl + hotG0 ν a₀ k₁ k₂ Cρ CE Δa ΔR Δμ ΔW / Λ) := by positivity
  have h6 := mul_le_mul h1 (le_refl ((2 * Δa + a₀ * ΔR) * δτ +
      Cr * (ΔW + Δl + hotG0 ν a₀ k₁ k₂ Cρ CE Δa ΔR Δμ ΔW / Λ))) h5 (by norm_num)
  have e : K * d * (2 * ((2 + a₀) * δτ + Cr * (2 + MG / Λ))) =
      2 * ((2 + a₀) * (K * d) * δτ + Cr * (K * d * 2 + K * d * MG / Λ)) := by ring
  rw [e]
  linarith

/-- The remainder constants are `o(δ)`: `G_r⁰ ≤ M_G e|δ|`. -/
lemma hotGr0_le {ν a₀ k₁ k₂ Cρ CE δ Cρd Δa ΔR ΔW NL εa εR εμ εW K e : ℝ} (hν : 0 < ν)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (ha₀ : 0 ≤ a₀) (hCρ : 0 ≤ Cρ) (hCE : 0 ≤ CE)
    (hCρd : 0 ≤ Cρd) (hK : 0 ≤ K) (he : 0 ≤ e) (hδe : |δ| ≤ e)
    (hΔa : Δa ≤ K * |δ|) (hΔR : ΔR ≤ K * |δ|) (hΔW : ΔW ≤ K * |δ|) (hNL : NL ≤ K * |δ|)
    (hΔa0 : 0 ≤ Δa) (hΔR0 : 0 ≤ ΔR) (hΔW0 : 0 ≤ ΔW) (hNL0 : 0 ≤ NL)
    (hεa : εa ≤ e * |δ|) (hεR : εR ≤ e * |δ|) (hεμ : εμ ≤ e * |δ|) (hεW : εW ≤ e * |δ|) :
    hotGr0 ν a₀ k₁ k₂ Cρ CE δ Cρd Δa ΔR ΔW NL εa εR εμ εW ≤
      e * |δ| * (2 * Cρd ^ 2 / k₁ + 2 * (2 + a₀) * K * Cρd / (ν * k₂) +
        2 * (1 + a₀ + K ^ 2) * Cρ / (ν * k₂) + 2 * CE * (2 * K ^ 2 + 1) / (ν * k₁) +
          2 / (ν * k₂)) := by
  have hd := abs_nonneg δ
  have hd2 : δ ^ 2 ≤ e * |δ| := by rw [← sq_abs]; nlinarith
  unfold hotGr0
  have t1 : 2 * δ ^ 2 * Cρd ^ 2 / k₁ ≤ e * |δ| * (2 * Cρd ^ 2 / k₁) := by
    have e1 : 2 * δ ^ 2 * Cρd ^ 2 / k₁ = δ ^ 2 * (2 * Cρd ^ 2 / k₁) := by ring
    rw [e1]
    exact mul_le_mul_of_nonneg_right hd2 (by positivity)
  have t2 : 2 * |δ| * (2 * Δa + a₀ * ΔR) * Cρd / (ν * k₂) ≤
      e * |δ| * (2 * (2 + a₀) * K * Cρd / (ν * k₂)) := by
    rw [mul_div_assoc']
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h1 : 2 * Δa + a₀ * ΔR ≤ (2 + a₀) * (K * |δ|) := by nlinarith
    have h2 : |δ| * (K * |δ|) ≤ e * |δ| * K := by nlinarith
    have h3 : 2 * |δ| * (2 * Δa + a₀ * ΔR) * Cρd ≤ 2 * |δ| * ((2 + a₀) * (K * |δ|)) * Cρd :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) hCρd
    have h4 : 2 * |δ| * ((2 + a₀) * (K * |δ|)) * Cρd = 2 * (2 + a₀) * Cρd * (|δ| * (K * |δ|)) := by
      ring
    have h5 : 2 * (2 + a₀) * Cρd * (|δ| * (K * |δ|)) ≤ 2 * (2 + a₀) * Cρd * (e * |δ| * K) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    nlinarith
  have t3 : 2 * (εa + a₀ * εR + Δa * ΔR) * Cρ / (ν * k₂) ≤
      e * |δ| * (2 * (1 + a₀ + K ^ 2) * Cρ / (ν * k₂)) := by
    rw [mul_div_assoc']
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h1 : Δa * ΔR ≤ K ^ 2 * (e * |δ|) := by
      have h5 := mul_le_mul hΔa hΔR hΔR0 (by positivity)
      have h6 : K * |δ| * (K * |δ|) = K ^ 2 * δ ^ 2 := by rw [← sq_abs δ]; ring
      have h7 := mul_le_mul_of_nonneg_left hd2 (sq_nonneg K)
      linarith
    have h2 : εa + a₀ * εR + Δa * ΔR ≤ (1 + a₀ + K ^ 2) * (e * |δ|) := by
      have h8 : a₀ * εR ≤ a₀ * (e * |δ|) := mul_le_mul_of_nonneg_left hεR ha₀
      have e2 : (1 + a₀ + K ^ 2) * (e * |δ|) = e * |δ| + a₀ * (e * |δ|) + K ^ 2 * (e * |δ|) := by
        ring
      linarith
    have := mul_le_mul_of_nonneg_right h2 hCρ
    linarith
  have t4 : 2 * CE * ((ΔW + NL) ^ 2 / 2 + εW) / (ν * k₁) ≤
      e * |δ| * (2 * CE * (2 * K ^ 2 + 1) / (ν * k₁)) := by
    rw [mul_div_assoc']
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h1 : (ΔW + NL) ^ 2 ≤ 4 * K ^ 2 * (e * |δ|) := by
      have h2 : ΔW + NL ≤ 2 * K * |δ| := by linarith
      have h3 := pow_le_pow_left₀ (by positivity) h2 2
      have h6 : (2 * K * |δ|) ^ 2 = 4 * K ^ 2 * δ ^ 2 := by rw [← sq_abs δ]; ring
      have h7 := mul_le_mul_of_nonneg_left hd2 (by positivity : (0 : ℝ) ≤ 4 * K ^ 2)
      linarith
    have h4 : (ΔW + NL) ^ 2 / 2 + εW ≤ (2 * K ^ 2 + 1) * (e * |δ|) := by linarith
    have := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 2 * CE)
    linarith
  have t5 : 2 * εμ / (ν * k₂) ≤ e * |δ| * (2 / (ν * k₂)) := by
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have e1 : e * |δ| * (2 * Cρd ^ 2 / k₁ + 2 * (2 + a₀) * K * Cρd / (ν * k₂) +
      2 * (1 + a₀ + K ^ 2) * Cρ / (ν * k₂) + 2 * CE * (2 * K ^ 2 + 1) / (ν * k₁) + 2 / (ν * k₂)) =
      e * |δ| * (2 * Cρd ^ 2 / k₁) + e * |δ| * (2 * (2 + a₀) * K * Cρd / (ν * k₂)) +
        e * |δ| * (2 * (1 + a₀ + K ^ 2) * Cρ / (ν * k₂)) +
        e * |δ| * (2 * CE * (2 * K ^ 2 + 1) / (ν * k₁)) + e * |δ| * (2 / (ν * k₂)) := by ring
  linarith

/-- `A_r⁰ ≤ M_A e|δ|`. -/
lemma hotAr0_le {a₁ a₀ δτ Cr Cr₂ Λ δ Cτd Δa ΔR εa εR εl εW ML Gr0 K e MG : ℝ}
    (ha₁ : 1 ≤ a₁) (ha₀ : 0 ≤ a₀) (hδτ : 0 ≤ δτ) (hCr : 0 ≤ Cr) (hCr₂ : 0 ≤ Cr₂) (hΛ : 0 < Λ)
    (hCτd : 0 ≤ Cτd) (hK : 0 ≤ K) (he : 0 ≤ e) (hδe : |δ| ≤ e)
    (hΔa : Δa ≤ K * |δ|) (hΔR : ΔR ≤ K * |δ|) (hΔa0 : 0 ≤ Δa) (hΔR0 : 0 ≤ ΔR)
    (hML : |ML| ≤ K * |δ|) (hεa : εa ≤ e * |δ|) (hεR : εR ≤ e * |δ|) (hεl : εl ≤ e * |δ|)
    (hεW : εW ≤ e * |δ|) (hεa0 : 0 ≤ εa) (hεR0 : 0 ≤ εR) (hεl0 : 0 ≤ εl) (hεW0 : 0 ≤ εW)
    (hGr0 : Gr0 ≤ e * |δ| * MG) (hGr00 : 0 ≤ Gr0) :
    hotAr0 a₁ a₀ δτ Cr Cr₂ Λ δ Cτd Δa ΔR εa εR εl εW ML Gr0 ≤
      e * |δ| * (2 * ((2 + a₀) * K * Cτd + (1 + a₀ + K ^ 2) * δτ + Cr₂ * K ^ 2 / 2 +
        Cr * (2 + MG / Λ))) := by
  have hd := abs_nonneg δ
  unfold hotAr0
  have h1 : 2 / a₁ ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have t1 : |δ| * (2 * Δa + a₀ * ΔR) * Cτd ≤ e * |δ| * ((2 + a₀) * K * Cτd) := by
    have h2 : 2 * Δa + a₀ * ΔR ≤ (2 + a₀) * (K * |δ|) := by nlinarith
    have h3 : |δ| * (2 * Δa + a₀ * ΔR) ≤ |δ| * ((2 + a₀) * (K * |δ|)) :=
      mul_le_mul_of_nonneg_left h2 hd
    have h4 : |δ| * ((2 + a₀) * (K * |δ|)) ≤ e * |δ| * ((2 + a₀) * K) := by
      have : |δ| * |δ| ≤ e * |δ| := mul_le_mul_of_nonneg_right hδe hd
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 + a₀) hK]
    have := mul_le_mul_of_nonneg_right (h3.trans h4) hCτd
    nlinarith
  have t2 : (εa + a₀ * εR + Δa * ΔR) * δτ ≤ e * |δ| * ((1 + a₀ + K ^ 2) * δτ) := by
    have h2 : Δa * ΔR ≤ K ^ 2 * (e * |δ|) := by
      have := mul_le_mul hΔa hΔR hΔR0 (by positivity)
      have h3 : |δ| * |δ| ≤ e * |δ| := mul_le_mul_of_nonneg_right hδe hd
      nlinarith [sq_nonneg K]
    have h3 : εa + a₀ * εR + Δa * ΔR ≤ (1 + a₀ + K ^ 2) * (e * |δ|) := by nlinarith
    have := mul_le_mul_of_nonneg_right h3 hδτ
    nlinarith
  have t3 : Cr₂ * ML ^ 2 / 2 ≤ e * |δ| * (Cr₂ * K ^ 2 / 2) := by
    have h2 : ML ^ 2 ≤ K ^ 2 * (e * |δ|) := by
      rw [← sq_abs]
      have h3 := pow_le_pow_left₀ (abs_nonneg ML) hML 2
      have h4 : |δ| * |δ| ≤ e * |δ| := mul_le_mul_of_nonneg_right hδe hd
      nlinarith [sq_nonneg K]
    have := mul_le_mul_of_nonneg_left h2 hCr₂
    nlinarith
  have t4 : Cr * (εW + εl + Gr0 / Λ) ≤ e * |δ| * (Cr * (2 + MG / Λ)) := by
    have h2 : Gr0 / Λ ≤ e * |δ| * MG / Λ := div_le_div_of_nonneg_right hGr0 hΛ.le
    have h3 : εW + εl + Gr0 / Λ ≤ e * |δ| * (2 + MG / Λ) := by
      have e2 : e * |δ| * (2 + MG / Λ) = 2 * (e * |δ|) + e * |δ| * MG / Λ := by ring
      linarith
    have := mul_le_mul_of_nonneg_left h3 hCr
    nlinarith
  have h5 : 0 ≤ |δ| * (2 * Δa + a₀ * ΔR) * Cτd + (εa + a₀ * εR + Δa * ΔR) * δτ +
      Cr₂ * ML ^ 2 / 2 + Cr * (εW + εl + Gr0 / Λ) := by positivity
  have h6 := mul_le_mul h1 (le_refl (|δ| * (2 * Δa + a₀ * ΔR) * Cτd +
    (εa + a₀ * εR + Δa * ΔR) * δτ + Cr₂ * ML ^ 2 / 2 + Cr * (εW + εl + Gr0 / Λ))) h5 (by norm_num)
  have e1 : e * |δ| * (2 * ((2 + a₀) * K * Cτd + (1 + a₀ + K ^ 2) * δτ + Cr₂ * K ^ 2 / 2 +
      Cr * (2 + MG / Λ))) = 2 * (e * |δ| * ((2 + a₀) * K * Cτd) +
        e * |δ| * ((1 + a₀ + K ^ 2) * δτ) + e * |δ| * (Cr₂ * K ^ 2 / 2) +
        e * |δ| * (Cr * (2 + MG / Λ))) := by ring
  rw [e1]
  linarith

end ThermoBlowup
