/-
Copyright (c) 2026. All rights reserved.

# Holomorphy of the recessive logarithmic derivative for small `|λ|/a²`

The shooting argument of `OuterHolomorphy.lean`, for general `d > 0` and without the sector
condition: for `aX₁² ≥ 200d` and `32d|λ| ≤ (aX₁)²` the combination `G_X` of the series basis
with `G_X'(X) = v₋(X)G_X(X)` has `G_X(X₁) ≠ 0` and
`|G_X'(X₁)/G_X(X₁) - g₋'(X₁)/g₋(X₁)| ≤ 24/X` for every recessive solution `g₋`
(`shoot_close_low`). The limit `recUlow a d X₁ λ` is therefore the logarithmic derivative at
`X₁` of every recessive solution (`recUlow_eq`) and is holomorphic on the open disc
`32d|λ| < (aX₁)²` (`recUlow_differentiableOn`). For the thermal branch near the central
parameter this gives `Y'(1)/Y(1) = -2b(1 + O(a⁻¹))` (`pocket_thermal_branch`): the function
`U(1) + a + 2b` is holomorphic in `b`, vanishes at `b = 0` (the Gaussian), and is `O(1/a)` by the
second-order expansion, so the Schwarz lemma gives `O(|b|/a)`.
-/
import ThermoBlowup.RecessiveExpansion
import Mathlib.Analysis.Complex.Schwarz

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

/-- The shooting combination `G_X = (O'(X) - vO(X))E + (vE(X) - E'(X))O` for
`dg'' + axg' = λg`, `v = v₋(X)`. -/
noncomputable def shG (d a : ℝ) (lam : ℂ) (X t : ℝ) : ℂ :=
  (serSol1 d a 1 lam X - rootVmd a d lam X * serSol d a 1 lam X) * serSol d a 0 lam t +
    (rootVmd a d lam X * serSol d a 0 lam X - serSol1 d a 0 lam X) * serSol d a 1 lam t

noncomputable def shG1 (d a : ℝ) (lam : ℂ) (X t : ℝ) : ℂ :=
  (serSol1 d a 1 lam X - rootVmd a d lam X * serSol d a 1 lam X) * serSol1 d a 0 lam t +
    (rootVmd a d lam X * serSol d a 0 lam X - serSol1 d a 0 lam X) * serSol1 d a 1 lam t

noncomputable def shG2 (d a : ℝ) (lam : ℂ) (X t : ℝ) : ℂ :=
  (serSol1 d a 1 lam X - rootVmd a d lam X * serSol d a 1 lam X) * serSol2 d a 0 lam t +
    (rootVmd a d lam X * serSol d a 0 lam X - serSol1 d a 0 lam X) * serSol2 d a 1 lam t

/-- The shooting value `G_X'(X₁)/G_X(X₁)`. -/
noncomputable def shU (d a : ℝ) (lam : ℂ) (X₁ X : ℝ) : ℂ := shG1 d a lam X X₁ / shG d a lam X X₁

section LowShooting

variable {d a : ℝ} {lam : ℂ}

lemma shG_hasDerivAt (hd : 0 < d) (X t : ℝ) : HasDerivAt (shG d a lam X) (shG1 d a lam X t) t :=
  ((serSol_hasDerivAt hd a (by norm_num) lam t).const_mul _).add
    ((serSol_hasDerivAt hd a (by norm_num) lam t).const_mul _)

lemma shG1_hasDerivAt (hd : 0 < d) (X t : ℝ) :
    HasDerivAt (shG1 d a lam X) (shG2 d a lam X t) t :=
  ((serSol1_hasDerivAt hd a (by norm_num) lam t).const_mul _).add
    ((serSol1_hasDerivAt hd a (by norm_num) lam t).const_mul _)

lemma shG_ode (hd : 0 < d) (X t : ℝ) :
    (d : ℂ) * shG2 d a lam X t + ((a * t : ℝ) : ℂ) * shG1 d a lam X t = lam * shG d a lam X t := by
  have e0 := serSol_ode hd a (p := 0) (by norm_num) lam t
  have e1 := serSol_ode hd a (p := 1) (by norm_num) lam t
  unfold shG shG1 shG2
  linear_combination (serSol1 d a 1 lam X - rootVmd a d lam X * serSol d a 1 lam X) * e0 +
    (rootVmd a d lam X * serSol d a 0 lam X - serSol1 d a 0 lam X) * e1

set_option maxHeartbeats 1000000 in
/-- **The shooting estimate without sector condition.** -/
theorem shoot_close_low {gm gm1 gm2 : ℝ → ℂ} {X₁ X : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hX₁ : 0 < X₁) (haX : 200 * d ≤ a * X₁ ^ 2) (hlam : 32 * d * ‖lam‖ ≤ (a * X₁) ^ 2)
    (hm : ∀ x, HasDerivAt gm (gm1 x) x) (hm1 : ∀ x, HasDerivAt gm1 (gm2 x) x)
    (hodem : ∀ x, X₁ ≤ x → (d : ℂ) * gm2 x + (a * x : ℝ) * gm1 x = lam * gm x)
    (hmnz : ∀ x, X₁ ≤ x → gm x ≠ 0)
    (hmb : ∀ x, X₁ ≤ x → ‖gm1 x / gm x - rootVmd a d lam x‖ ≤ 12 / x) (hX : X₁ ≤ X) :
    shG d a lam X X₁ ≠ 0 ∧ ‖shU d a lam X₁ X - gm1 X₁ / gm X₁‖ ≤ 24 / X := by
  have hX0 : 0 < X := by linarith
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hlam1 : 16 * d * ‖lam‖ ≤ (a * X₁) ^ 2 := by
    have := mul_nonneg hd.le (norm_nonneg lam)
    linarith
  -- opaque names
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w = serSol d a 0 lam X * serSol1 d a 1 lam X -
      serSol1 d a 0 lam X * serSol d a 1 lam X := ⟨_, rfl⟩
  have hw0 : w ≠ 0 := by
    have := serSol_wronskian hd a lam hX0.le
    intro h
    rw [← hw, h, zero_mul] at this
    exact zero_ne_one this
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℂ, G = shG d a lam X := ⟨_, rfl⟩
  obtain ⟨G1, hG1⟩ : ∃ G1 : ℝ → ℂ, G1 = shG1 d a lam X := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ → ℂ, v = rootVmd a d lam := ⟨_, rfl⟩
  have hGX : G X = w := by rw [hG, hw]; unfold shG; ring
  have hG1X : G1 X = v X * w := by rw [hG1, hw, hv]; unfold shG1; ring
  obtain ⟨e, he⟩ : ∃ e : ℂ, e = gm1 X / gm X - v X := ⟨_, rfl⟩
  have heb : ‖e‖ ≤ 12 / X := by rw [he, hv]; exact hmb X hX
  have hgmX := hmnz X hX
  -- Abel's identity for `(G, g₋)`
  have hab := abel_identity (d := d) (a := a) (c := lam) (g := G) (g1 := G1)
    (g2 := shG2 d a lam X) (h := gm) (h1 := gm1) (h2 := gm2) hd hX
    (fun t _ => by rw [hG, hG1]; exact shG_hasDerivAt hd X t)
    (fun t _ => by rw [hG1]; exact shG1_hasDerivAt hd X t)
    (fun t _ => hm t) (fun t _ => hm1 t)
    (fun t _ => by rw [hG, hG1]; exact shG_ode hd X t)
    (fun t ht => hodem t ht.1)
  have hWX : G X * gm1 X - G1 X * gm X = w * gm X * e := by
    rw [hGX, hG1X, he]; field_simp
  have hWt : ∀ t ∈ Icc X₁ X, G t * gm1 t - G1 t * gm t =
      w * gm X * e * Complex.exp ((a * X ^ 2 / (2 * d) : ℝ)) *
        Complex.exp (-((a * t ^ 2 / (2 * d) : ℝ) : ℂ)) := by
    intro t ht
    have h1 := hab t ht
    have h2 := hab X ⟨hX, le_rfl⟩
    rw [hWX] at h2
    have hinv : Complex.exp ((a * t ^ 2 / (2 * d) : ℝ)) *
        Complex.exp (-((a * t ^ 2 / (2 * d) : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    calc G t * gm1 t - G1 t * gm t
        = ((G t * gm1 t - G1 t * gm t) * Complex.exp ((a * t ^ 2 / (2 * d) : ℝ))) *
            Complex.exp (-((a * t ^ 2 / (2 * d) : ℝ) : ℂ)) := by
          rw [mul_assoc, hinv, mul_one]
      _ = _ := by rw [h1, ← h2]
  -- the ratio `R`
  obtain ⟨R, hR⟩ : ∃ R : ℝ → ℂ, R = fun t => gm X ^ 2 * Complex.exp ((a * X ^ 2 / (2 * d) : ℝ)) *
      Complex.exp (-((a * t ^ 2 / (2 * d) : ℝ) : ℂ)) / gm t ^ 2 := ⟨_, rfl⟩
  have hRX : R X = 1 := by
    rw [hR]
    simp only
    rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one,
      div_self (pow_ne_zero 2 hgmX)]
  have hRd : ∀ t ∈ Icc X₁ X, HasDerivAt R
      ((rootQ a d lam t / d - 2 * (gm1 t / gm t - v t)) * R t) t := by
    intro t ht
    have hgt := hmnz t ht.1
    have hq' : HasDerivAt (fun t : ℝ => -((a * t ^ 2 / (2 * d) : ℝ) : ℂ))
        (-((a * t / d : ℝ) : ℂ)) t := by
      have h0 : HasDerivAt (fun t : ℝ => a * t ^ 2 / (2 * d)) (a * t / d) t := by
        have := ((hasDerivAt_pow 2 t).const_mul a).div_const (2 * d)
        refine this.congr_deriv ?_
        field_simp; ring
      exact h0.ofReal_comp.neg
    have h := (hq'.cexp.const_mul (gm X ^ 2 * Complex.exp ((a * X ^ 2 / (2 * d) : ℝ)))).div
      ((hm t).pow 2) (pow_ne_zero 2 hgt)
    rw [hR]
    refine h.congr_deriv ?_
    have hvt : v t = (-((a * t : ℝ) : ℂ) - rootQ a d lam t) / (2 * d) := by rw [hv]; rfl
    have hQv : rootQ a d lam t = -2 * d * v t - ((a * t : ℝ) : ℂ) := by
      rw [hvt]; field_simp; ring
    rw [hQv]
    simp only [Pi.pow_apply]
    push_cast
    field_simp
    ring
  -- the rate
  have hκ : (0 : ℝ) < a * X₁ / (8 * d) := by positivity
  have hω : ∀ y ∈ Icc X₁ X, a * X₁ / (8 * d) ≤
      (rootQ a d lam y / d - 2 * (gm1 y / gm y - v y)).re := by
    intro y hy
    have hy0 : 0 < y := by linarith [hy.1]
    obtain ⟨-, -, hQre, hax⟩ := rootQ_facts_low (x := y) hd hlam1 hX₁.le hy.1
    rw [abs_of_nonneg (by positivity)] at hax
    have hey : ‖gm1 y / gm y - v y‖ ≤ 12 / y := by rw [hv]; exact hmb y hy.1
    have h12 : 12 / y ≤ 12 / X₁ := div_le_div_of_nonneg_left (by norm_num) hX₁ hy.1
    have hre := Complex.re_le_norm (gm1 y / gm y - v y)
    generalize gm1 y / gm y - v y = E at hey hre ⊢
    have hsplit : (rootQ a d lam y / d - 2 * E).re = (rootQ a d lam y).re / d - 2 * E.re := by
      simp [Complex.sub_re, Complex.mul_re, Complex.div_ofReal_re]
    rw [hsplit]
    have hQ4 : a * y / 4 ≤ (rootQ a d lam y).re := by linarith
    have hQd : a * X₁ / 4 / d ≤ (rootQ a d lam y).re / d := by
      apply div_le_div_of_nonneg_right _ hd.le
      have : a * X₁ ≤ a * y := mul_le_mul_of_nonneg_left hy.1 ha.le
      linarith
    have h24 : 2 * (12 / X₁) ≤ a * X₁ / (8 * d) := by
      rw [show 2 * (12 / X₁) = 24 / X₁ by ring, div_le_div_iff₀ hX₁ (by positivity)]
      nlinarith
    have e1 : a * X₁ / 4 / d = 2 * (a * X₁ / (8 * d)) := by field_simp; ring
    rw [e1] at hQd
    linarith
  have hRb := factor_ratio hX hRd hω
  simp only [hRX, norm_one, one_mul] at hRb
  -- `φ = g₋(X)G/(w g₋)`
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℂ, φ = fun t => gm X / w * (G t / gm t) := ⟨_, rfl⟩
  have hderiv_eq : ∀ t ∈ Icc X₁ X,
      gm X / w * ((G1 t * gm t - G t * gm1 t) / gm t ^ 2) = -e * R t := by
    intro t ht
    have hgt := hmnz t ht.1
    have h1 : G1 t * gm t - G t * gm1 t = -(G t * gm1 t - G1 t * gm t) := by ring
    rw [h1, hWt t ht, hR]
    field_simp
  have hφd : ∀ t ∈ Icc X₁ X, HasDerivAt φ (-e * R t) t := by
    intro t ht
    have hGd : HasDerivAt G (G1 t) t := by rw [hG, hG1]; exact shG_hasDerivAt hd X t
    have h := (hGd.div (hm t) (hmnz t ht.1)).const_mul (gm X / w)
    rw [hφ]
    exact h.congr_deriv (hderiv_eq t ht)
  have hφX : φ X = 1 := by rw [hφ]; simp only; rw [hGX]; field_simp
  have hRc : ContinuousOn R (uIcc X₁ X) := by
    rw [uIcc_of_le hX]
    exact fun t ht => (hRd t ht).continuousAt.continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hφd t (by rwa [uIcc_of_le hX] at ht))
    ((hRc.intervalIntegrable).const_mul (-e))
  rw [intervalIntegral.integral_const_mul, hφX] at hftc
  have hφ1 : φ X₁ = 1 + e * ∫ t in X₁..X, R t := by linear_combination hftc
  have hint : ‖∫ t in X₁..X, R t‖ ≤ 1 / (a * X₁ / (8 * d)) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le hX
      (Eventually.of_forall fun t ht => hRb t ⟨le_of_lt ht.1, ht.2⟩)
      ((by fun_prop : Continuous fun s => Real.exp (-(a * X₁ / (8 * d) * (X - s)))).intervalIntegrable
        _ _)).trans ?_
    exact exp_decay_integral_le hκ
  have hsmall : ‖φ X₁ - 1‖ ≤ 1 / 2 := by
    rw [hφ1, add_sub_cancel_left, norm_mul]
    have h12 : 12 / X ≤ 12 / X₁ := div_le_div_of_nonneg_left (by norm_num) hX₁ hX
    have hk : 12 / X₁ * (1 / (a * X₁ / (8 * d))) ≤ 1 / 2 := by
      have : 12 / X₁ * (1 / (a * X₁ / (8 * d))) = 96 * d / (a * X₁ ^ 2) := by field_simp; ring
      rw [this, div_le_iff₀ (by positivity)]
      linarith
    calc ‖e‖ * ‖∫ t in X₁..X, R t‖ ≤ 12 / X₁ * (1 / (a * X₁ / (8 * d))) :=
          mul_le_mul (heb.trans h12) hint (norm_nonneg _) (by positivity)
      _ ≤ 1 / 2 := hk
  have hφ1n : 1 / 2 ≤ ‖φ X₁‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (φ X₁)
    rw [norm_sub_rev, norm_one] at h
    linarith
  have hφ10 : φ X₁ ≠ 0 := by
    intro h; rw [h, norm_zero] at hφ1n; linarith
  have hG10 : G X₁ ≠ 0 := by
    intro h; apply hφ10; rw [hφ]; simp only; rw [h, zero_div, mul_zero]
  have hgm1 := hmnz X₁ le_rfl
  refine ⟨by rw [← hG]; exact hG10, ?_⟩
  have hkey : (shU d a lam X₁ X - gm1 X₁ / gm X₁) * φ X₁ = -e * R X₁ := by
    rw [← hderiv_eq X₁ ⟨le_rfl, hX⟩, hφ]
    simp only [shU]
    rw [← hG, ← hG1]
    field_simp
  have hR1 : ‖R X₁‖ ≤ 1 := by
    refine (hRb X₁ ⟨le_rfl, hX⟩).trans ?_
    rw [Real.exp_le_one_iff]
    have : 0 ≤ a * X₁ / (8 * d) * (X - X₁) := mul_nonneg hκ.le (by linarith)
    linarith
  have hφpos : 0 < ‖φ X₁‖ := by linarith
  have hnorm : ‖shU d a lam X₁ X - gm1 X₁ / gm X₁‖ = ‖e‖ * ‖R X₁‖ / ‖φ X₁‖ := by
    rw [eq_div_iff hφpos.ne', ← norm_mul, hkey, norm_mul, norm_neg]
  rw [hnorm, div_le_iff₀ hφpos]
  have : ‖e‖ * ‖R X₁‖ ≤ 12 / X := by
    calc ‖e‖ * ‖R X₁‖ ≤ 12 / X * 1 := mul_le_mul heb hR1 (norm_nonneg _) (by positivity)
      _ = 12 / X := mul_one _
  have h24 : 0 ≤ 24 / X := by positivity
  have h12 : 12 / X ≤ 24 / X * ‖φ X₁‖ :=
    calc 12 / X = 24 / X * (1 / 2) := by ring
      _ ≤ 24 / X * ‖φ X₁‖ := mul_le_mul_of_nonneg_left hφ1n h24
  linarith

end LowShooting

/-! ### The limit, uniqueness and holomorphy -/

/-- The open disc `32d|λ| < (aX₁)²`. -/
def lowDisc (d a X₁ : ℝ) : Set ℂ := {l | 32 * d * ‖l‖ < (a * X₁) ^ 2}

lemma lowDisc_isOpen (d a X₁ : ℝ) : IsOpen (lowDisc d a X₁) :=
  isOpen_lt (continuous_const.mul continuous_norm) continuous_const

/-- The recessive logarithmic derivative at `X₁`: the limit of the shooting values. -/
noncomputable def recUlow (d a X₁ : ℝ) (lam : ℂ) : ℂ :=
  limUnder atTop (fun n : ℕ => shU d a lam X₁ (X₁ + n))

section LowLimit

variable {d a : ℝ} {lam : ℂ}

lemma rootVmd_differentiableAt_low {X₀ X : ℝ} (hd : 0 < d) (ha : 0 < a)
    (hlam : 16 * d * ‖lam‖ ≤ (a * X₀) ^ 2) (hX₀ : 0 < X₀) (hX : X₀ ≤ X) :
    DifferentiableAt ℂ (fun l => rootVmd a d l X) lam := by
  have hslit := rootW_slit_low (lam := lam) hd ha hlam hX₀ hX
  have hw : DifferentiableAt ℂ (fun l : ℂ => rootW a d l X) lam := by
    unfold rootW; fun_prop
  have hQ : DifferentiableAt ℂ (fun l => rootQ a d l X) lam := by
    unfold rootQ
    exact hw.cpow_const hslit
  unfold rootVmd
  exact (hQ.const_sub _).div_const _

theorem shU_tendsto_low {gm gm1 gm2 : ℝ → ℂ} {X₁ : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hX₁ : 0 < X₁) (haX : 200 * d ≤ a * X₁ ^ 2) (hlam : 32 * d * ‖lam‖ ≤ (a * X₁) ^ 2)
    (hm : ∀ x, HasDerivAt gm (gm1 x) x) (hm1 : ∀ x, HasDerivAt gm1 (gm2 x) x)
    (hodem : ∀ x, X₁ ≤ x → (d : ℂ) * gm2 x + (a * x : ℝ) * gm1 x = lam * gm x)
    (hmnz : ∀ x, X₁ ≤ x → gm x ≠ 0)
    (hmb : ∀ x, X₁ ≤ x → ‖gm1 x / gm x - rootVmd a d lam x‖ ≤ 12 / x) :
    Tendsto (fun n : ℕ => shU d a lam X₁ (X₁ + n)) atTop (𝓝 (gm1 X₁ / gm X₁)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h24 : Tendsto (fun n : ℕ => 24 / (X₁ + n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h24
  have hn : X₁ ≤ X₁ + n := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  exact (shoot_close_low ha hd hX₁ haX hlam hm hm1 hodem hmnz hmb hn).2

/-- **Uniqueness**: every recessive solution has the logarithmic derivative `recUlow` at `X₁`. -/
theorem recUlow_eq {gm gm1 gm2 : ℝ → ℂ} {X₁ : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hX₁ : 0 < X₁) (haX : 200 * d ≤ a * X₁ ^ 2) (hlam : 32 * d * ‖lam‖ ≤ (a * X₁) ^ 2)
    (hm : ∀ x, HasDerivAt gm (gm1 x) x) (hm1 : ∀ x, HasDerivAt gm1 (gm2 x) x)
    (hodem : ∀ x, X₁ ≤ x → (d : ℂ) * gm2 x + (a * x : ℝ) * gm1 x = lam * gm x)
    (hmnz : ∀ x, X₁ ≤ x → gm x ≠ 0)
    (hmb : ∀ x, X₁ ≤ x → ‖gm1 x / gm x - rootVmd a d lam x‖ ≤ 12 / x) :
    recUlow d a X₁ lam = gm1 X₁ / gm X₁ :=
  (shU_tendsto_low ha hd hX₁ haX hlam hm hm1 hodem hmnz hmb).limUnder_eq

theorem shU_differentiableOn_low {X₁ X : ℝ} (ha : 0 < a) (hd : 0 < d) (hX₁ : 0 < X₁)
    (haX : 200 * d ≤ a * X₁ ^ 2) (hX : X₁ ≤ X) :
    DifferentiableOn ℂ (fun l => shU d a l X₁ X) (lowDisc d a X₁) := by
  intro l hl
  have hl' : 32 * d * ‖l‖ ≤ (a * X₁) ^ 2 := le_of_lt hl
  obtain ⟨gm, gm1, gm2, hm, hm1, -, -, hodem, hmnz, -, hmb⟩ :=
    recessive_exists_low (lam := l) ha hd hX₁ haX hl'
  have hne := (shoot_close_low ha hd hX₁ haX hl' hm hm1 hodem (fun x _ => hmnz x) hmb hX).1
  have hl16 : 16 * d * ‖l‖ ≤ (a * X₁) ^ 2 := by
    have := mul_nonneg hd.le (norm_nonneg l); linarith
  have hE : ∀ x : ℝ, DifferentiableAt ℂ (fun c => serSol d a 0 c x) l := fun x =>
    serSol_differentiable hd a (by norm_num) x l
  have hE1 : ∀ x : ℝ, DifferentiableAt ℂ (fun c => serSol1 d a 0 c x) l := fun x =>
    serSol1_differentiable hd a (by norm_num) x l
  have hO : ∀ x : ℝ, DifferentiableAt ℂ (fun c => serSol d a 1 c x) l := fun x =>
    serSol_differentiable hd a (by norm_num) x l
  have hO1 : ∀ x : ℝ, DifferentiableAt ℂ (fun c => serSol1 d a 1 c x) l := fun x =>
    serSol1_differentiable hd a (by norm_num) x l
  have hv := rootVmd_differentiableAt_low (X := X) hd ha hl16 hX₁ hX
  have hD : DifferentiableAt ℂ (fun c => shG d a c X X₁) l := by
    unfold shG
    exact (((hO1 X).sub (hv.mul (hO X))).mul (hE X₁)).add
      (((hv.mul (hE X)).sub (hE1 X)).mul (hO X₁))
  have hN : DifferentiableAt ℂ (fun c => shG1 d a c X X₁) l := by
    unfold shG1
    exact (((hO1 X).sub (hv.mul (hO X))).mul (hE1 X₁)).add
      (((hv.mul (hE X)).sub (hE1 X)).mul (hO1 X₁))
  unfold shU
  exact (hN.div hD hne).differentiableWithinAt

/-- **Holomorphy of the recessive logarithmic derivative** on the disc `32d|λ| < (aX₁)²`. -/
theorem recUlow_differentiableOn {X₁ : ℝ} (ha : 0 < a) (hd : 0 < d) (hX₁ : 0 < X₁)
    (haX : 200 * d ≤ a * X₁ ^ 2) : DifferentiableOn ℂ (recUlow d a X₁) (lowDisc d a X₁) := by
  have hU : TendstoUniformlyOn (fun n : ℕ => fun l => shU d a l X₁ (X₁ + n)) (recUlow d a X₁)
      atTop (lowDisc d a X₁) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (24 / ε)
    filter_upwards [eventually_ge_atTop N] with n hn l hl
    have hl' : 32 * d * ‖l‖ ≤ (a * X₁) ^ 2 := le_of_lt hl
    obtain ⟨gm, gm1, gm2, hm, hm1, -, -, hodem, hmnz, -, hmb⟩ :=
      recessive_exists_low (lam := l) ha hd hX₁ haX hl'
    have hn1 : X₁ ≤ X₁ + n := by have := Nat.cast_nonneg (α := ℝ) n; linarith
    have hc := (shoot_close_low ha hd hX₁ haX hl' hm hm1 hodem (fun x _ => hmnz x) hmb hn1).2
    rw [recUlow_eq ha hd hX₁ haX hl' hm hm1 hodem (fun x _ => hmnz x) hmb, dist_eq_norm,
      norm_sub_rev]
    refine lt_of_le_of_lt hc ?_
    have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_lt_iff₀ (by linarith)]
    rw [div_lt_iff₀ hε] at hN
    nlinarith
  exact hU.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun n => shU_differentiableOn_low ha hd hX₁ haX
      (by have := Nat.cast_nonneg (α := ℝ) n; linarith)) (lowDisc_isOpen d a X₁)

end LowLimit

/-! ### The thermal branch near the central parameter (`pocketv4:thermalbranch`) -/

/-- The Gaussian `e^{-ax²/2}` is the recessive solution for `λ = -a`: `recUlow 1 a 1 (-a) = -a`. -/
theorem recUlow_gaussian {a : ℝ} (ha : 800 ≤ a) : recUlow 1 a 1 (-(a : ℂ)) = -(a : ℂ) := by
  have ha0 : 0 < a := by linarith
  have hlam : 32 * 1 * ‖-(a : ℂ)‖ ≤ (a * 1) ^ 2 := by
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]; nlinarith
  set gm : ℝ → ℂ := fun x => Complex.exp (((-(a * x ^ 2 / 2)) : ℝ) : ℂ) with hgm
  have hq : ∀ x : ℝ, HasDerivAt (fun x : ℝ => -(a * x ^ 2 / 2)) (-(a * x)) x := by
    intro x
    have := (((hasDerivAt_pow 2 x).const_mul a).div_const 2).neg
    refine this.congr_deriv ?_
    push_cast; ring
  have hm : ∀ x, HasDerivAt gm (-((a * x : ℝ) : ℂ) * gm x) x := by
    intro x
    have := (hq x).ofReal_comp.cexp
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    simp only [hgm]
    push_cast; ring
  have hm1 : ∀ x, HasDerivAt (fun x => -((a * x : ℝ) : ℂ) * gm x)
      ((((a * x : ℝ) : ℂ) ^ 2 - a) * gm x) x := by
    intro x
    have hl : HasDerivAt (fun x : ℝ => -((a * x : ℝ) : ℂ)) (-(a : ℂ)) x := by
      have := ((hasDerivAt_id' x).const_mul a).ofReal_comp.neg
      refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
      simp
    refine ((hl.mul (hm x)).congr_deriv ?_)
    ring
  have hode : ∀ x, 1 ≤ x → ((1 : ℝ) : ℂ) * ((((a * x : ℝ) : ℂ) ^ 2 - a) * gm x) +
      (a * x : ℝ) * (-((a * x : ℝ) : ℂ) * gm x) = -(a : ℂ) * gm x := by
    intro x _; push_cast; ring
  have hnz : ∀ x, 1 ≤ x → gm x ≠ 0 := fun x _ => Complex.exp_ne_zero _
  have hb : ∀ x, 1 ≤ x → ‖-((a * x : ℝ) : ℂ) * gm x / gm x - rootVmd a 1 (-(a : ℂ)) x‖ ≤ 12 / x := by
    intro x hx
    have hx0 : 0 < x := by linarith
    have hlam16 : 16 * 1 * ‖-(a : ℂ)‖ ≤ (a * 1) ^ 2 := by linarith [norm_nonneg (-(a : ℂ))]
    obtain ⟨hsq, -, hre, -⟩ := rootQ_facts_low (x := x) one_pos hlam16 zero_le_one hx
    set Q := rootQ a 1 (-(a : ℂ)) x with hQdef
    have hQre0 : 0 ≤ Q.re := le_trans (by positivity) hre
    have hQa : a * x ≤ ‖Q + ((a * x : ℝ) : ℂ)‖ := by
      have : (Q + ((a * x : ℝ) : ℂ)).re = Q.re + a * x := by simp
      have h2 := Complex.re_le_norm (Q + ((a * x : ℝ) : ℂ))
      linarith
    have hQa0 : Q + ((a * x : ℝ) : ℂ) ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hQa; have : 0 < a * x := by positivity
      linarith
    have hsq' : Q ^ 2 = ((a * x : ℝ) : ℂ) ^ 2 - 4 * a := by
      rw [hsq]; unfold rootW; push_cast; ring
    have hval : -((a * x : ℝ) : ℂ) * gm x / gm x - rootVmd a 1 (-(a : ℂ)) x =
        -(2 * a) / (Q + ((a * x : ℝ) : ℂ)) := by
      rw [mul_div_assoc, div_self (Complex.exp_ne_zero _), mul_one]
      unfold rootVmd
      rw [← hQdef]
      field_simp
      push_cast at hsq' ⊢
      linear_combination hsq'
    rw [hval, norm_div, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ha0, div_le_div_iff₀ (by positivity) hx0]
    have : (‖(2 : ℂ)‖) = 2 := by norm_num
    rw [this]
    nlinarith
  have := recUlow_eq (d := 1) (a := a) (X₁ := 1) (lam := -(a : ℂ)) ha0 one_pos one_pos
    (by linarith) hlam hm hm1 hode hnz hb
  rw [this, mul_div_assoc, div_self (Complex.exp_ne_zero _), mul_one]
  push_cast; ring

/-- **The thermal branch near the central parameter** (`pocketv4:thermalbranch`): for
`a ≥ 1600` and `|b| < 1/2`, the recessive logarithmic derivative of `g'' + axg' = (2ab - a)g` at
`1` satisfies `|U(1) + a + 2b| ≤ 1248|b|/a`, i.e. `t = Y'(1)/Y(1) = -2b(1 + O(1/a))`. -/
theorem pocket_thermal_branch {a : ℝ} (ha : 1600 ≤ a) {b : ℂ} (hb : ‖b‖ < 1 / 2) :
    ‖recUlow 1 a 1 (2 * a * b - a) + a + 2 * b‖ ≤ 1248 * ‖b‖ / a := by
  have ha0 : 0 < a := by linarith
  set F : ℂ → ℂ := fun b => recUlow 1 a 1 (2 * a * b - a) + a + 2 * b with hF
  have hmap : ∀ b : ℂ, ‖b‖ < 1 / 2 → 2 * (a : ℂ) * b - a ∈ lowDisc 1 a 1 := by
    intro b hb
    show 32 * 1 * ‖2 * (a : ℂ) * b - a‖ < (a * 1) ^ 2
    have : ‖2 * (a : ℂ) * b - a‖ ≤ a * (2 * ‖b‖ + 1) := by
      calc ‖2 * (a : ℂ) * b - a‖ ≤ ‖2 * (a : ℂ) * b‖ + ‖(a : ℂ)‖ := norm_sub_le _ _
        _ = 2 * a * ‖b‖ + a := by
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]; norm_num
        _ = a * (2 * ‖b‖ + 1) := by ring
    nlinarith [norm_nonneg b]
  have hdiff : DifferentiableOn ℂ F (Metric.ball 0 (1 / 2)) := by
    intro b hb
    have hb' : ‖b‖ < 1 / 2 := by simpa using hb
    have h1 : DifferentiableAt ℂ (recUlow 1 a 1) (2 * (a : ℂ) * b - a) :=
      (recUlow_differentiableOn ha0 one_pos one_pos (by linarith)).differentiableAt
        ((lowDisc_isOpen 1 a 1).mem_nhds (hmap b hb'))
    have h2 : DifferentiableAt ℂ (fun b : ℂ => 2 * (a : ℂ) * b - a) b := by fun_prop
    have h3 := h1.comp b h2
    exact ((h3.add_const _).add (differentiableAt_id.const_mul 2)).differentiableWithinAt
  have hF0 : F 0 = 0 := by
    simp only [hF, mul_zero, zero_sub, add_zero]
    rw [recUlow_gaussian (by linarith)]
    ring
  -- the bound `|F| ≤ 624/a` on the disc
  have hbound : ∀ b : ℂ, ‖b‖ < 1 / 2 → ‖F b‖ ≤ 624 / a := by
    intro b hb
    have hl := hmap b hb
    have hl' : 32 * 1 * ‖2 * (a : ℂ) * b - a‖ ≤ (a * 1) ^ 2 := le_of_lt hl
    obtain ⟨gm, gm1, gm2, hm, hm1, -, -, hodem, hmnz, hlim, hmb⟩ :=
      recessive_exists_low (d := 1) (lam := 2 * (a : ℂ) * b - a) (X₁ := 1) ha0 one_pos one_pos
        (by linarith) hl'
    have hU := recUlow_eq (d := 1) (a := a) (X₁ := 1) ha0 one_pos one_pos (by linarith) hl' hm
      hm1 hodem (fun x _ => hmnz x) hmb
    have hode1 : ∀ x, 1 ≤ x → gm2 x + (a * x : ℝ) * gm1 x = (2 * (a : ℂ) * b - a) * gm x := by
      intro x hx
      have := hodem x hx
      push_cast at this ⊢
      linear_combination this
    have hexp := recessive_U_expansion (lam := 2 * (a : ℂ) * b - a) ha0 one_pos (by linarith)
      (by linarith) hm hm1 hode1 (fun x _ => hmnz x) hmb hlim 1 le_rfl
    have hb2 : (2 * (a : ℂ) * b - a) / a + 1 = 2 * b := by
      have : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
      field_simp; ring
    rw [hb2] at hexp
    simp only [hF]
    rw [hU]
    have e1 : gm1 1 / gm 1 + a + 2 * b = gm1 1 / gm 1 + ((a * 1 : ℝ) : ℂ) + 2 * b / ((1 : ℝ) : ℂ) := by
      push_cast; ring
    rw [e1]
    refine hexp.trans ?_
    have hn : ‖2 * (a : ℂ) * b - a‖ ≤ 2 * a := by
      calc ‖2 * (a : ℂ) * b - a‖ ≤ ‖2 * (a : ℂ) * b‖ + ‖(a : ℂ)‖ := norm_sub_le _ _
        _ = 2 * a * ‖b‖ + a := by
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]; norm_num
        _ ≤ 2 * a := by nlinarith
    rw [div_le_div_iff₀ (by positivity) ha0]
    have h1 : ‖2 * (a : ℂ) * b - a‖ / a ≤ 2 := by rw [div_le_iff₀ ha0]; linarith
    have h2 : ‖2 * (a : ℂ) * b - a‖ ^ 2 / a ^ 2 ≤ 4 := by
      rw [← div_pow]; nlinarith [div_nonneg (norm_nonneg (2 * (a : ℂ) * b - a)) ha0.le]
    have h3 : 4 * ‖2 * (a : ℂ) * b - a‖ ^ 2 / a ^ 2 ≤ 16 := by rw [mul_div_assoc]; linarith
    have h4 : 40 * ‖2 * (a : ℂ) * b - a‖ / a ≤ 80 := by rw [mul_div_assoc]; linarith
    have h5 : 528 + 4 * ‖2 * (a : ℂ) * b - a‖ ^ 2 / a ^ 2 + 40 * ‖2 * (a : ℂ) * b - a‖ / a ≤ 624 := by
      linarith
    have : (a * 1 ^ 3) = a := by ring
    rw [this]
    nlinarith
  -- the Schwarz lemma
  have hmaps : MapsTo F (Metric.ball 0 (1 / 2)) (Metric.closedBall (F 0) (624 / a)) := by
    intro b hb
    rw [hF0, Metric.mem_closedBall, dist_zero_right]
    exact hbound b (by simpa using hb)
  have hs := Complex.dist_le_div_mul_dist_of_mapsTo_ball hdiff hmaps (by simpa using hb)
  rw [hF0, dist_zero_right, dist_zero_right] at hs
  have : 624 / a / (1 / 2) * ‖b‖ = 1248 * ‖b‖ / a := by field_simp; ring
  rw [this] at hs
  exact hs

end ThermoBlowup
