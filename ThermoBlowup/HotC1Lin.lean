/-
# Linear tools for the parameter derivatives on the hot half-line

Steps 5 and 6 of the proof of Lemma `hotv3:construction` differentiate the fuel and temperature
equations and bound the bounded solutions of the differentiated equations by the kernel
inequality. Here the same is done for the first-order differences and for the remainders of the
difference quotients, which satisfy linear equations `e' = ke + F` on `[y, ∞)`:
* `bdd_sol_le`: a bounded solution of `e' = ke + F` on `[y, ∞)` with `k ≥ c > 0` continuous
  satisfies `|e(y)| ≤ G` whenever `|F| ≤ Gk` on `[y, ∞)` (uniqueness of bounded solutions and
  the kernel inequality, `BackIntegral.lean`);
* `absorb`: closing an inequality `N ≤ B + κN` (`κ < 1`) for a quantity that is only known to be
  bounded;
* the elementary exponential bounds `|e^D - 1| ≤ max(1, e^D)|D|` and
  `|e^D - 1 - D| ≤ max(1, e^D)D²/2`.
-/
import ThermoBlowup.BackIntegral

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

/-- **Bounded solutions are controlled by the forcing.** If `e' = ke + F` on `[y, ∞)`, `e` is
bounded there, `k` is continuous with `k ≥ c > 0` on `[y, ∞)`, `F` is continuous on `[y, ∞)`
and `|F| ≤ Gk` there, then `|e(y)| ≤ G`. -/
lemma bdd_sol_le {k F e : ℝ → ℝ} {y c G B : ℝ} (hk : Continuous k) (hc : 0 < c)
    (hkc : ∀ t ≥ y, c ≤ k t) (hF : ContinuousOn F (Ici y))
    (he : ∀ t ≥ y, HasDerivAt e (k t * e t + F t) t) (hbdd : ∀ t ≥ y, |e t| ≤ B)
    (hFG : ∀ t ≥ y, |F t| ≤ G * k t) : |e y| ≤ G := by
  have hB := backKernel_of_integral hk hc hkc
  have hFn : ContinuousOn (fun t => -F t) (Ici y) := hF.neg
  have hint : IntegrableOn (fun t => exp (-(∫ s in y..t, k s)) * (-F t)) (Ioi y) :=
    hB.integrableOn_back (g := fun t => -F t) (G := G) hFn
      (fun t ht => by rw [abs_neg]; exact hFG t ht) le_rfl
  have heq := hB.back_unique (g := fun t => -F t) hint
    (fun t ht => (he t ht).congr_deriv (by ring)) hbdd
  rw [heq]
  exact hB.abs_back_le (g := fun t => -F t) le_rfl (fun t ht => by rw [abs_neg]; exact hFG t ht)

/-- **Absorption**: if a property `P` of bounds is monotone, holds for some `N₀ ≥ 0`, and
`P N → P (B + κN)` with `0 ≤ κ < 1`, then `P (B/(1 - κ) + ε)` for every `ε > 0`. -/
lemma absorb {P : ℝ → Prop} (hmono : ∀ N N', N ≤ N' → P N → P N') {N₀ B κ : ℝ}
    (h0 : P N₀) (hstep : ∀ N, P N → P (B + κ * N)) (hκ : 0 ≤ κ) (hκ1 : κ < 1) {ε : ℝ}
    (hε : 0 < ε) : P (B / (1 - κ) + ε) := by
  have h1κ : 0 < 1 - κ := by linarith
  set L := B / (1 - κ) with hL
  have hLfix : B + κ * L = L := by rw [hL]; field_simp; ring
  -- `P (L + κⁿ(N₀ - L))` for all `n`
  have hn : ∀ n : ℕ, P (L + κ ^ n * (N₀ - L)) := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      have := hstep _ ih
      have e : B + κ * (L + κ ^ n * (N₀ - L)) = L + κ ^ (n + 1) * (N₀ - L) := by
        rw [pow_succ]; linear_combination hLfix
      rwa [e] at this
  -- `κⁿ|N₀ - L| → 0`
  have ht : Tendsto (fun n : ℕ => κ ^ n * |N₀ - L|) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hκ hκ1).mul_const |N₀ - L|
  obtain ⟨n, hn'⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  refine hmono _ _ ?_ (hn n)
  have h1 : κ ^ n * (N₀ - L) ≤ κ ^ n * |N₀ - L| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) (pow_nonneg hκ n)
  linarith

/-- `|e^D - 1| ≤ max(1, e^D)|D|`. -/
lemma abs_exp_sub_one_le (D : ℝ) : |exp D - 1| ≤ max 1 (exp D) * |D| := by
  have h := abs_exp_sub_exp_le D 0
  rw [exp_zero, sub_zero] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  rcases le_total D 0 with hD | hD
  · rw [max_eq_right hD, exp_zero]; exact le_max_left _ _
  · rw [max_eq_left hD]; exact le_max_right _ _

/-- `|e^D - 1 - D| ≤ max(1, e^D)D²/2`. -/
lemma abs_exp_sub_one_sub_le_max (D : ℝ) : |exp D - 1 - D| ≤ max 1 (exp D) * D ^ 2 / 2 := by
  -- `φ(u) = e^u - 1 - u`, `φ' = e^u - 1`, `|φ'| ≤ max(1, e^D)|u|` on `[0, D]`
  have hφ : ∀ u, HasDerivAt (fun u => exp u - 1 - u) (exp u - 1) u := fun u =>
    ((hasDerivAt_exp u).sub_const 1).sub (hasDerivAt_id u)
  have hM : ∀ u ∈ uIcc 0 D, exp u ≤ max 1 (exp D) := by
    intro u hu
    rcases le_total 0 D with hD | hD
    · rw [uIcc_of_le hD] at hu
      exact (exp_le_exp.mpr hu.2).trans (le_max_right _ _)
    · rw [uIcc_of_ge hD] at hu
      exact (exp_le_one_iff.mpr hu.2).trans (le_max_left _ _)
  -- integrate `|φ'(u)| ≤ max(1, e^D)|u|` from `0` to `D`
  have hint : exp D - 1 - D = ∫ u in (0 : ℝ)..D, (exp u - 1) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hφ u)
      ((continuous_exp.sub continuous_const).intervalIntegrable 0 D)]
    simp
  rw [hint]
  set K := max 1 (exp D) with hK
  have hK1 : 1 ≤ K := le_max_left _ _
  rcases le_total 0 D with hD | hD
  · have h1 : ∀ u ∈ Icc 0 D, |exp u - 1| ≤ K * u := by
      intro u hu
      have := abs_exp_sub_exp_le u 0
      rw [exp_zero, sub_zero, max_eq_left hu.1, abs_of_nonneg hu.1] at this
      exact this.trans (mul_le_mul_of_nonneg_right (hM u (by rw [uIcc_of_le hD]; exact hu))
        hu.1)
    have h2 := intervalIntegral.norm_integral_le_of_norm_le hD
      (Eventually.of_forall fun u hu => by rw [Real.norm_eq_abs]; exact h1 u ⟨hu.1.le, hu.2⟩)
      ((by fun_prop : Continuous fun u : ℝ => K * u).intervalIntegrable (μ := volume) 0 D)
    rw [Real.norm_eq_abs] at h2
    have h3 : ∫ u in (0 : ℝ)..D, K * u = K * D ^ 2 / 2 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => K * u ^ 2 / 2)
        (fun u _ => by
          have := ((hasDerivAt_pow 2 u).const_mul K).div_const 2
          convert this using 1; push_cast; ring)
        ((by fun_prop : Continuous fun u : ℝ => K * u).intervalIntegrable (μ := volume) 0 D)]
      ring
    linarith
  · have h1 : ∀ u ∈ Icc D 0, |exp u - 1| ≤ K * -u := by
      intro u hu
      have := abs_exp_sub_exp_le u 0
      rw [exp_zero, sub_zero, max_eq_right hu.2, exp_zero, abs_of_nonpos hu.2] at this
      exact this.trans (mul_le_mul_of_nonneg_right hK1 (by linarith [hu.2]))
    have h2 := intervalIntegral.norm_integral_le_of_norm_le hD
      (Eventually.of_forall fun u hu => by rw [Real.norm_eq_abs]; exact h1 u ⟨hu.1.le, hu.2⟩)
      ((by fun_prop : Continuous fun u : ℝ => K * -u).intervalIntegrable (μ := volume) D 0)
    rw [intervalIntegral.integral_symm, norm_neg, Real.norm_eq_abs] at h2
    have h3 : ∫ u in D..(0 : ℝ), K * -u = K * D ^ 2 / 2 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => -(K * u ^ 2 / 2))
        (fun u _ => by
          have := (((hasDerivAt_pow 2 u).const_mul K).div_const 2).neg
          convert this using 1; push_cast; ring)
        ((by fun_prop : Continuous fun u : ℝ => K * -u).intervalIntegrable (μ := volume) D 0)]
      ring
    linarith

/-- `bdd_sol_le` with `k` only continuous on `[y, ∞)` (extended by `k(max t y)`). -/
lemma bdd_sol_le' {k F e : ℝ → ℝ} {y c G B : ℝ} (hk : ContinuousOn k (Ici y)) (hc : 0 < c)
    (hkc : ∀ t ≥ y, c ≤ k t) (hF : ContinuousOn F (Ici y))
    (he : ∀ t ≥ y, HasDerivAt e (k t * e t + F t) t) (hbdd : ∀ t ≥ y, |e t| ≤ B)
    (hFG : ∀ t ≥ y, |F t| ≤ G * k t) : |e y| ≤ G := by
  set k' : ℝ → ℝ := fun t => k (max t y) with hk'
  have hk'c : Continuous k' := by
    have h1 : Continuous fun t : ℝ => max t y := continuous_id.max continuous_const
    exact hk.comp_continuous h1 (fun t => le_max_right t y)
  have hk'e : ∀ t ≥ y, k' t = k t := fun t ht => by simp only [hk', max_eq_left ht]
  exact bdd_sol_le (k := k') hk'c hc (fun t ht => by rw [hk'e t ht]; exact hkc t ht) hF
    (fun t ht => by rw [hk'e t ht]; exact he t ht) hbdd
    (fun t ht => by rw [hk'e t ht]; exact hFG t ht)

end ThermoBlowup
