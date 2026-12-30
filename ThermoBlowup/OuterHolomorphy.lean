/-
Copyright (c) 2026. All rights reserved.

# Holomorphy of the outer coefficient (`sectorcoupledv4:outer`, `outv4:theorem`)

The logarithmic derivatives entering `c_out(z)` are holomorphic in the spectral parameter:

* the even ones through the power series of `SeriesSolutions.lean`: every even solution has the
  logarithmic derivative of the series solution at a point where both are nonzero (Abel's
  identity, `abel_identity`, `even_logDeriv_eq`);
* the recessive one as a locally uniform limit of shooting values. With the series basis `E, O`
  (Wronskian `e^{-ax²/2}`), the combination `G_X` with `G_X'(X)/G_X(X) = v₋(X)` is an entire
  function of `λ`, and for every recessive solution `g₋` Abel's identity gives
  `G_X/g₋ = (w/g₋(X))(1 + e₋(X)∫_t^X R)`, `|R(t)| ≤ e^{-(a/4 - 24)(X - t)}`, whence `G_X(1) ≠ 0`
  and `|G_X'(1)/G_X(1) - g₋'(1)/g₋(1)| ≤ 24/X` (`shoot_close`). The limit `recU1` is therefore
  holomorphic on the open sector (`recU1_differentiableOn`) and equals the logarithmic
  derivative of every recessive solution (`recU1_eq`), so `c_out` is well defined.
-/
import ThermoBlowup.OuterExistence
import ThermoBlowup.SeriesSolutions

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

/-- **Abel's identity** for `d g'' + axg' = c g`: `(gh' - g'h)e^{ax²/(2d)}` is constant. -/
theorem abel_identity {g g1 g2 h h1 h2 : ℝ → ℂ} {d a : ℝ} {c : ℂ} {x₀ x : ℝ} (hd : 0 < d)
    (_hx : x₀ ≤ x)
    (hg : ∀ t ∈ Icc x₀ x, HasDerivAt g (g1 t) t) (hg1 : ∀ t ∈ Icc x₀ x, HasDerivAt g1 (g2 t) t)
    (hh : ∀ t ∈ Icc x₀ x, HasDerivAt h (h1 t) t) (hh1 : ∀ t ∈ Icc x₀ x, HasDerivAt h1 (h2 t) t)
    (hodeg : ∀ t ∈ Icc x₀ x, (d : ℂ) * g2 t + ((a * t : ℝ) : ℂ) * g1 t = c * g t)
    (hodeh : ∀ t ∈ Icc x₀ x, (d : ℂ) * h2 t + ((a * t : ℝ) : ℂ) * h1 t = c * h t) :
    ∀ t ∈ Icc x₀ x, (g t * h1 t - g1 t * h t) * Complex.exp ((a * t ^ 2 / (2 * d) : ℝ)) =
      (g x₀ * h1 x₀ - g1 x₀ * h x₀) * Complex.exp ((a * x₀ ^ 2 / (2 * d) : ℝ)) := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hF : ∀ t ∈ Icc x₀ x, HasDerivAt (fun t => (g t * h1 t - g1 t * h t) *
      Complex.exp ((a * t ^ 2 / (2 * d) : ℝ))) 0 t := by
    intro t ht
    have hW := ((hg t ht).mul (hh1 t ht)).sub ((hg1 t ht).mul (hh t ht))
    have hq : HasDerivAt (fun t : ℝ => a * t ^ 2 / (2 * d)) (a * t / d) t := by
      have := ((hasDerivAt_pow 2 t).const_mul a).div_const (2 * d)
      refine this.congr_deriv ?_
      field_simp
      ring
    have hE := hq.ofReal_comp.cexp
    refine (hW.mul hE).congr_deriv ?_
    have e1 := hodeg t ht
    have e2 := hodeh t ht
    have key : (d : ℂ) * (g t * h2 t - g2 t * h t) = -((a * t : ℝ) : ℂ) * (g t * h1 t - g1 t * h t) := by
      linear_combination g t * e2 - h t * e1
    have key' : g t * h2 t - g2 t * h t = -(((a * t / d : ℝ)) : ℂ) * (g t * h1 t - g1 t * h t) := by
      have : (((a * t / d : ℝ)) : ℂ) = ((a * t : ℝ) : ℂ) / d := by push_cast; ring
      rw [this]
      field_simp
      linear_combination key
    simp only [Pi.sub_apply, Pi.mul_apply]
    linear_combination (Complex.exp ((a * t ^ 2 / (2 * d) : ℝ))) * key'
  have hcont : ContinuousOn (fun t => (g t * h1 t - g1 t * h t) *
      Complex.exp ((a * t ^ 2 / (2 * d) : ℝ))) (Icc x₀ x) :=
    fun t ht => (hF t ht).continuousAt.continuousWithinAt
  exact constant_of_has_deriv_right_zero hcont fun t ht =>
    (hF t (Ico_subset_Icc_self ht)).hasDerivWithinAt

/-- The Wronskian of the series basis: `(EO' - E'O)(x)e^{ax²/(2d)} = 1` for `x ≥ 0`. -/
theorem serSol_wronskian {d : ℝ} (hd : 0 < d) (a : ℝ) (c : ℂ) {x : ℝ} (hx : 0 ≤ x) :
    (serSol d a 0 c x * serSol1 d a 1 c x - serSol1 d a 0 c x * serSol d a 1 c x) *
      Complex.exp ((a * x ^ 2 / (2 * d) : ℝ)) = 1 := by
  have := abel_identity (g := serSol d a 0 c) (h := serSol d a 1 c) (g2 := serSol2 d a 0 c)
    (h2 := serSol2 d a 1 c) hd hx
    (fun t _ => serSol_hasDerivAt hd a (by norm_num) c t)
    (fun t _ => serSol1_hasDerivAt hd a (by norm_num) c t)
    (fun t _ => serSol_hasDerivAt hd a (by norm_num) c t)
    (fun t _ => serSol1_hasDerivAt hd a (by norm_num) c t)
    (fun t _ => serSol_ode hd a (by norm_num) c t)
    (fun t _ => serSol_ode hd a (by norm_num) c t) x ⟨hx, le_rfl⟩
  rw [this, serSol_even_zero, serSol1_even_zero, serSol_odd_zero, serSol1_odd_zero]
  simp

/-- Every even solution has the logarithmic derivative of the series solution. -/
theorem even_logDeriv_eq {g g1 g2 : ℝ → ℂ} {d a X : ℝ} {c : ℂ} (hd : 0 < d) (hX : 0 ≤ X)
    (hg : ∀ x, HasDerivAt g (g1 x) x) (hg1 : ∀ x, HasDerivAt g1 (g2 x) x)
    (hode : ∀ x ∈ Icc (0 : ℝ) X, (d : ℂ) * g2 x + ((a * x : ℝ) : ℂ) * g1 x = c * g x)
    (hneu : g1 0 = 0) (hg0 : g 0 = 1) (hgX : g X ≠ 0) (hSX : serSol d a 0 c X ≠ 0) :
    g1 X / g X = serSol1 d a 0 c X / serSol d a 0 c X := by
  have := abel_identity (g := g) (h := serSol d a 0 c) (h2 := serSol2 d a 0 c) hd hX
    (fun t _ => hg t) (fun t _ => hg1 t)
    (fun t _ => serSol_hasDerivAt hd a (by norm_num) c t)
    (fun t _ => serSol1_hasDerivAt hd a (by norm_num) c t) hode
    (fun t _ => serSol_ode hd a (by norm_num) c t) X ⟨hX, le_rfl⟩
  rw [hneu, hg0, serSol1_even_zero] at this
  simp only [mul_zero, zero_mul, sub_zero] at this
  have hW : g X * serSol1 d a 0 c X - g1 X * serSol d a 0 c X = 0 := by
    have hexp := Complex.exp_ne_zero ((a * X ^ 2 / (2 * d) : ℝ))
    exact (mul_eq_zero.mp this).resolve_right hexp
  field_simp
  linear_combination -hW

/-! ### The shooting values -/

/-- The shooting combination `G_X = (O'(X) - vO(X))E + (vE(X) - E'(X))O`, `v = v₋(X)`, of the
series basis (`d = 1`, `c = λ`): `G_X'(X) = v₋(X)G_X(X)`. -/
noncomputable def shootG (a : ℝ) (lam : ℂ) (X t : ℝ) : ℂ :=
  (serSol1 1 a 1 lam X - rootVm a lam X * serSol 1 a 1 lam X) * serSol 1 a 0 lam t +
    (rootVm a lam X * serSol 1 a 0 lam X - serSol1 1 a 0 lam X) * serSol 1 a 1 lam t

/-- Its derivative. -/
noncomputable def shootG1 (a : ℝ) (lam : ℂ) (X t : ℝ) : ℂ :=
  (serSol1 1 a 1 lam X - rootVm a lam X * serSol 1 a 1 lam X) * serSol1 1 a 0 lam t +
    (rootVm a lam X * serSol 1 a 0 lam X - serSol1 1 a 0 lam X) * serSol1 1 a 1 lam t

/-- Its second derivative. -/
noncomputable def shootG2 (a : ℝ) (lam : ℂ) (X t : ℝ) : ℂ :=
  (serSol1 1 a 1 lam X - rootVm a lam X * serSol 1 a 1 lam X) * serSol2 1 a 0 lam t +
    (rootVm a lam X * serSol 1 a 0 lam X - serSol1 1 a 0 lam X) * serSol2 1 a 1 lam t

/-- The shooting value `G_X'(1)/G_X(1)` of the recessive logarithmic derivative at `1`. -/
noncomputable def shootU (a : ℝ) (lam : ℂ) (X : ℝ) : ℂ := shootG1 a lam X 1 / shootG a lam X 1

lemma shootG_hasDerivAt (a : ℝ) (lam : ℂ) (X t : ℝ) :
    HasDerivAt (shootG a lam X) (shootG1 a lam X t) t :=
  ((serSol_hasDerivAt one_pos a (by norm_num) lam t).const_mul _).add
    ((serSol_hasDerivAt one_pos a (by norm_num) lam t).const_mul _)

lemma shootG1_hasDerivAt (a : ℝ) (lam : ℂ) (X t : ℝ) :
    HasDerivAt (shootG1 a lam X) (shootG2 a lam X t) t :=
  ((serSol1_hasDerivAt one_pos a (by norm_num) lam t).const_mul _).add
    ((serSol1_hasDerivAt one_pos a (by norm_num) lam t).const_mul _)

lemma shootG_ode (a : ℝ) (lam : ℂ) (X t : ℝ) :
    shootG2 a lam X t + ((a * t : ℝ) : ℂ) * shootG1 a lam X t = lam * shootG a lam X t := by
  have e0 := serSol_ode one_pos a (p := 0) (by norm_num) lam t
  have e1 := serSol_ode one_pos a (p := 1) (by norm_num) lam t
  unfold shootG shootG1 shootG2
  push_cast at e0 e1 ⊢
  linear_combination (serSol1 1 a 1 lam X - rootVm a lam X * serSol 1 a 1 lam X) * e0 +
    (rootVm a lam X * serSol 1 a 0 lam X - serSol1 1 a 0 lam X) * e1

section Shooting

variable {a : ℝ} {lam : ℂ}

/-- **The shooting estimate**: for `a ≥ 200`, `λ ≠ 0` in the `1/48`-sector, a solution `g₋` of
`g₋'' + axg₋' = λg₋` on `[1, ∞)` without zeros there and with `|g₋'/g₋ - v₋| ≤ 12/x`, and
`X ≥ 1`: `G_X(1) ≠ 0` and `|G_X'(1)/G_X(1) - g₋'(1)/g₋(1)| ≤ 24/X`. -/
theorem shoot_close {gm gm1 gm2 : ℝ → ℂ} {X : ℝ} (ha : 200 ≤ a)
    (hsec : -(1 / 48 * ‖lam‖) ≤ lam.re)
    (hm : ∀ x, HasDerivAt gm (gm1 x) x) (hm1 : ∀ x, HasDerivAt gm1 (gm2 x) x)
    (hodem : ∀ x, 1 ≤ x → gm2 x + (a * x : ℝ) * gm1 x = lam * gm x)
    (hmnz : ∀ x, 1 ≤ x → gm x ≠ 0)
    (hmb : ∀ x, 1 ≤ x → ‖gm1 x / gm x - rootVm a lam x‖ ≤ 12 / x) (hX : 1 ≤ X) :
    shootG a lam X 1 ≠ 0 ∧ ‖shootU a lam X - gm1 1 / gm 1‖ ≤ 24 / X := by
  have ha0 : 0 ≤ a := by linarith
  have hX0 : 0 < X := by linarith
  -- the Wronskian of the basis at `X`
  set w := serSol 1 a 0 lam X * serSol1 1 a 1 lam X - serSol1 1 a 0 lam X * serSol 1 a 1 lam X
    with hw
  have hw0 : w ≠ 0 := by
    have := serSol_wronskian one_pos a lam hX0.le
    intro h
    rw [← hw, h, zero_mul] at this
    exact zero_ne_one this
  set G := shootG a lam X with hGdef
  set G1 := shootG1 a lam X with hG1def
  have hGX : G X = w := by rw [hGdef, hw]; unfold shootG; ring
  have hG1X : G1 X = rootVm a lam X * w := by rw [hG1def, hw]; unfold shootG1; ring
  set e := gm1 X / gm X - rootVm a lam X with he
  have heb : ‖e‖ ≤ 12 / X := hmb X hX
  have hgmX := hmnz X hX
  -- Abel's identity for `(G, g₋)` on `[1, X]`
  have hab := abel_identity (d := 1) (a := a) (c := lam) (g := G) (g1 := G1)
    (g2 := shootG2 a lam X) (h := gm) (h1 := gm1) (h2 := gm2) one_pos hX
    (fun t _ => shootG_hasDerivAt a lam X t) (fun t _ => shootG1_hasDerivAt a lam X t)
    (fun t _ => hm t) (fun t _ => hm1 t)
    (fun t _ => by
      have := shootG_ode a lam X t
      rw [← hGdef, ← hG1def] at this
      push_cast at this ⊢
      linear_combination this)
    (fun t ht => by
      have := hodem t ht.1
      push_cast at this ⊢
      linear_combination this)
  have hWX : G X * gm1 X - G1 X * gm X = w * gm X * e := by
    rw [hGX, hG1X, he]; field_simp
  have hWt : ∀ t ∈ Icc 1 X, G t * gm1 t - G1 t * gm t =
      w * gm X * e * Complex.exp ((a * X ^ 2 / (2 * 1) : ℝ)) *
        Complex.exp (-((a * t ^ 2 / (2 * 1) : ℝ) : ℂ)) := by
    intro t ht
    have h1 := hab t ht
    have h2 := hab X ⟨hX, le_rfl⟩
    rw [hWX] at h2
    have hinv : Complex.exp ((a * t ^ 2 / (2 * 1) : ℝ)) *
        Complex.exp (-((a * t ^ 2 / (2 * 1) : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    calc G t * gm1 t - G1 t * gm t
        = ((G t * gm1 t - G1 t * gm t) * Complex.exp ((a * t ^ 2 / (2 * 1) : ℝ))) *
            Complex.exp (-((a * t ^ 2 / (2 * 1) : ℝ) : ℂ)) := by
          rw [mul_assoc, hinv, mul_one]
      _ = _ := by rw [h1, ← h2]
  -- the ratio `R = g₋(X)²e^{a(X² - t²)/2}/g₋(t)²`
  set R : ℝ → ℂ := fun t => gm X ^ 2 * Complex.exp ((a * X ^ 2 / (2 * 1) : ℝ)) *
      Complex.exp (-((a * t ^ 2 / (2 * 1) : ℝ) : ℂ)) / gm t ^ 2 with hRdef
  have hRX : R X = 1 := by
    simp only [hRdef]
    rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one,
      div_self (pow_ne_zero 2 hgmX)]
  have hR : ∀ t ∈ Icc 1 X, HasDerivAt R
      ((rootQ a 1 lam t - 2 * (gm1 t / gm t - rootVm a lam t)) * R t) t := by
    intro t ht
    have hgt := hmnz t ht.1
    have hq' : HasDerivAt (fun t : ℝ => -((a * t ^ 2 / (2 * 1) : ℝ) : ℂ))
        (-((a * t : ℝ) : ℂ)) t := by
      have h0 : HasDerivAt (fun t : ℝ => a * t ^ 2 / (2 * 1)) (a * t) t := by
        have := ((hasDerivAt_pow 2 t).const_mul a).div_const (2 * 1)
        refine this.congr_deriv ?_
        push_cast; ring
      exact h0.ofReal_comp.neg
    have h := (hq'.cexp.const_mul (gm X ^ 2 * Complex.exp ((a * X ^ 2 / (2 * 1) : ℝ)))).div
      ((hm t).pow 2) (pow_ne_zero 2 hgt)
    refine h.congr_deriv ?_
    have hQv : rootQ a 1 lam t = -2 * rootVm a lam t - ((a * t : ℝ) : ℂ) := by
      unfold rootVm; ring
    rw [hQv]
    simp only [hRdef, Pi.pow_apply]
    field_simp
    ring
  -- the rate `Re(Q - 2e₋) ≥ a/4 - 24`
  have hκ : (0 : ℝ) < a / 4 - 24 := by linarith
  have hω : ∀ y ∈ Icc 1 X, a / 4 - 24 ≤
      (rootQ a 1 lam y - 2 * (gm1 y / gm y - rootVm a lam y)).re := by
    intro y hy
    have hy0 : 0 ≤ y := by linarith [hy.1]
    obtain ⟨-, -, hQre⟩ := rootQ_facts (a := a) one_pos (by norm_num) (by norm_num) hsec y
    have hQh := rootQ_ge_half ha0 hsec hy0
    have hey := hmb y hy.1
    have h12 : 12 / y ≤ 12 := by rw [div_le_iff₀ (by linarith [hy.1])]; linarith [hy.1]
    have hre := Complex.re_le_norm (gm1 y / gm y - rootVm a lam y)
    have hay : a ≤ a * y := le_mul_of_one_le_right ha0 hy.1
    generalize gm1 y / gm y - rootVm a lam y = E at hey hre ⊢
    have hsplit : (rootQ a 1 lam y - 2 * E).re = (rootQ a 1 lam y).re - 2 * E.re := by
      simp [Complex.sub_re, Complex.mul_re]
    rw [hsplit]
    linarith
  have hRb := factor_ratio hX hR hω
  simp only [hRX, norm_one, one_mul] at hRb
  -- `φ = g₋(X)G/(w g₋)` and its derivative `-e₋(X)R`
  set φ : ℝ → ℂ := fun t => gm X / w * (G t / gm t) with hφdef
  have hderiv_eq : ∀ t ∈ Icc 1 X,
      gm X / w * ((G1 t * gm t - G t * gm1 t) / gm t ^ 2) = -e * R t := by
    intro t ht
    have hgt := hmnz t ht.1
    have h1 : G1 t * gm t - G t * gm1 t = -(G t * gm1 t - G1 t * gm t) := by ring
    rw [h1, hWt t ht]
    simp only [hRdef]
    field_simp
  have hφ : ∀ t ∈ Icc 1 X, HasDerivAt φ (-e * R t) t := by
    intro t ht
    have h := ((shootG_hasDerivAt a lam X t).div (hm t) (hmnz t ht.1)).const_mul (gm X / w)
    exact h.congr_deriv (hderiv_eq t ht)
  have hφX : φ X = 1 := by
    simp only [hφdef]
    rw [hGX]
    field_simp
  have hRc : ContinuousOn R (uIcc 1 X) := by
    rw [uIcc_of_le hX]
    exact fun t ht => (hR t ht).continuousAt.continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hφ t (by rwa [uIcc_of_le hX] at ht))
    ((hRc.intervalIntegrable).const_mul (-e))
  rw [intervalIntegral.integral_const_mul, hφX] at hftc
  have hφ1 : φ 1 = 1 + e * ∫ t in (1 : ℝ)..X, R t := by linear_combination hftc
  have hint : ‖∫ t in (1 : ℝ)..X, R t‖ ≤ 1 / (a / 4 - 24) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le hX
      (Eventually.of_forall fun t ht => hRb t ⟨le_of_lt ht.1, ht.2⟩)
      ((by fun_prop : Continuous fun s => Real.exp (-((a / 4 - 24) * (X - s)))).intervalIntegrable
        _ _)).trans ?_
    exact exp_decay_integral_le hκ
  have hsmall : ‖φ 1 - 1‖ ≤ 1 / 2 := by
    rw [hφ1, add_sub_cancel_left, norm_mul]
    have h12 : 12 / X ≤ 12 := by rw [div_le_iff₀ hX0]; linarith
    have hk : 1 / (a / 4 - 24) ≤ 1 / 26 := by
      rw [div_le_div_iff₀ hκ (by norm_num)]; linarith
    calc ‖e‖ * ‖∫ t in (1 : ℝ)..X, R t‖ ≤ 12 * (1 / 26) :=
          mul_le_mul (heb.trans h12) (hint.trans hk) (norm_nonneg _) (by norm_num)
      _ ≤ 1 / 2 := by norm_num
  have hφ1n : 1 / 2 ≤ ‖φ 1‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (φ 1)
    rw [norm_sub_rev, norm_one] at h
    linarith
  have hφ10 : φ 1 ≠ 0 := by
    intro h; rw [h, norm_zero] at hφ1n; linarith
  have hG10 : G 1 ≠ 0 := by
    intro h; apply hφ10; simp only [hφdef]; rw [h, zero_div, mul_zero]
  have hgm1 := hmnz 1 le_rfl
  refine ⟨hG10, ?_⟩
  have hkey : (shootU a lam X - gm1 1 / gm 1) * φ 1 = -e * R 1 := by
    rw [← hderiv_eq 1 ⟨le_rfl, hX⟩]
    simp only [hφdef, shootU]
    rw [← hGdef, ← hG1def]
    field_simp
  have hR1 : ‖R 1‖ ≤ 1 := by
    refine (hRb 1 ⟨le_rfl, hX⟩).trans ?_
    rw [Real.exp_le_one_iff]
    have : 0 ≤ (a / 4 - 24) * (X - 1) := mul_nonneg hκ.le (by linarith)
    linarith
  have hφpos : 0 < ‖φ 1‖ := by linarith
  have hnorm : ‖shootU a lam X - gm1 1 / gm 1‖ = ‖e‖ * ‖R 1‖ / ‖φ 1‖ := by
    rw [eq_div_iff hφpos.ne', ← norm_mul, hkey, norm_mul, norm_neg]
  rw [hnorm, div_le_iff₀ hφpos]
  have : ‖e‖ * ‖R 1‖ ≤ 12 / X := by
    calc ‖e‖ * ‖R 1‖ ≤ 12 / X * 1 := mul_le_mul heb hR1 (norm_nonneg _) (by positivity)
      _ = 12 / X := mul_one _
  have h24 : 0 ≤ 24 / X := by positivity
  have h12 : 12 / X ≤ 24 / X * ‖φ 1‖ :=
    calc 12 / X = 24 / X * (1 / 2) := by ring
      _ ≤ 24 / X * ‖φ 1‖ := mul_le_mul_of_nonneg_left hφ1n h24
  linarith

end Shooting

/-! ### The limit and its holomorphy -/

/-- The open `1/48`-sector. -/
def openSector : Set ℂ := {l | l ≠ 0 ∧ -(1 / 48 * ‖l‖) < l.re}

lemma openSector_isOpen : IsOpen openSector :=
  isOpen_ne.inter (isOpen_lt (continuous_const.mul continuous_norm).neg Complex.continuous_re)

section Limit

variable {a : ℝ}

lemma rootVm_differentiableAt {X : ℝ} {lam : ℂ} (hsec : -(1 / 48 * ‖lam‖) ≤ lam.re)
    (hlam0 : lam ≠ 0) : DifferentiableAt ℂ (fun l => rootVm a l X) lam := by
  have hslit : rootW a 1 lam X ∈ Complex.slitPlane :=
    mem_slitPlane_of_sector (s := 1 / 48) (by norm_num)
      (rootW_ne_zero (a := a) one_pos (by norm_num) (by norm_num) hsec hlam0 X)
      (rootW_sector (a := a) one_pos (by norm_num) (by norm_num) hsec X).1
  have hw : DifferentiableAt ℂ (fun l : ℂ => rootW a 1 l X) lam := by
    unfold rootW; fun_prop
  have hQ : DifferentiableAt ℂ (fun l => rootQ a 1 l X) lam := by
    unfold rootQ
    exact hw.cpow_const hslit
  unfold rootVm
  exact (hQ.const_sub _).div_const 2

/-- The shooting values are holomorphic on the open sector. -/
theorem shootU_differentiableOn (ha : 200 ≤ a) {X : ℝ} (hX : 1 ≤ X) :
    DifferentiableOn ℂ (fun l => shootU a l X) openSector := by
  intro l hl
  have hsec : -(1 / 48 * ‖l‖) ≤ l.re := hl.2.le
  obtain ⟨gm, gm1, gm2, hm, hm1, -, -, hodem, hmnz, -, hmb⟩ :=
    recessive_exists (a := a) (X₁ := 1) (by linarith) one_pos (by linarith) hsec hl.1
  have hne := (shoot_close ha hsec hm hm1 hodem (fun x _ => hmnz x) hmb hX).1
  have hE : ∀ x : ℝ, DifferentiableAt ℂ (fun c => serSol 1 a 0 c x) l := fun x =>
    serSol_differentiable one_pos a (by norm_num) x l
  have hE1 : ∀ x : ℝ, DifferentiableAt ℂ (fun c => serSol1 1 a 0 c x) l := fun x =>
    serSol1_differentiable one_pos a (by norm_num) x l
  have hO : ∀ x : ℝ, DifferentiableAt ℂ (fun c => serSol 1 a 1 c x) l := fun x =>
    serSol_differentiable one_pos a (by norm_num) x l
  have hO1 : ∀ x : ℝ, DifferentiableAt ℂ (fun c => serSol1 1 a 1 c x) l := fun x =>
    serSol1_differentiable one_pos a (by norm_num) x l
  have hv := rootVm_differentiableAt (a := a) (X := X) hsec hl.1
  have hD : DifferentiableAt ℂ (fun c => shootG a c X 1) l := by
    unfold shootG
    exact (((hO1 X).sub (hv.mul (hO X))).mul (hE 1)).add
      (((hv.mul (hE X)).sub (hE1 X)).mul (hO 1))
  have hN : DifferentiableAt ℂ (fun c => shootG1 a c X 1) l := by
    unfold shootG1
    exact (((hO1 X).sub (hv.mul (hO X))).mul (hE1 1)).add
      (((hv.mul (hE X)).sub (hE1 X)).mul (hO1 1))
  unfold shootU
  exact (hN.div hD hne).differentiableWithinAt

/-- The recessive logarithmic derivative at `1`: the limit of the shooting values. -/
noncomputable def recU1 (a : ℝ) (lam : ℂ) : ℂ := limUnder atTop (fun n : ℕ => shootU a lam (n + 1))

/-- The shooting values converge to the logarithmic derivative of every recessive solution. -/
theorem shootU_tendsto {lam : ℂ} {gm gm1 gm2 : ℝ → ℂ} (ha : 200 ≤ a)
    (hsec : -(1 / 48 * ‖lam‖) ≤ lam.re)
    (hm : ∀ x, HasDerivAt gm (gm1 x) x) (hm1 : ∀ x, HasDerivAt gm1 (gm2 x) x)
    (hodem : ∀ x, 1 ≤ x → gm2 x + (a * x : ℝ) * gm1 x = lam * gm x)
    (hmnz : ∀ x, 1 ≤ x → gm x ≠ 0)
    (hmb : ∀ x, 1 ≤ x → ‖gm1 x / gm x - rootVm a lam x‖ ≤ 12 / x) :
    Tendsto (fun n : ℕ => shootU a lam (n + 1)) atTop (𝓝 (gm1 1 / gm 1)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h24 : Tendsto (fun n : ℕ => 24 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (24 : ℝ)
    rw [mul_zero] at this
    exact this.congr fun n => mul_one_div _ _
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h24
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  exact (shoot_close ha hsec hm hm1 hodem hmnz hmb hn).2

/-- **Uniqueness**: every recessive solution has the logarithmic derivative `recU1` at `1`. -/
theorem recU1_eq {lam : ℂ} {gm gm1 gm2 : ℝ → ℂ} (ha : 200 ≤ a)
    (hsec : -(1 / 48 * ‖lam‖) ≤ lam.re)
    (hm : ∀ x, HasDerivAt gm (gm1 x) x) (hm1 : ∀ x, HasDerivAt gm1 (gm2 x) x)
    (hodem : ∀ x, 1 ≤ x → gm2 x + (a * x : ℝ) * gm1 x = lam * gm x)
    (hmnz : ∀ x, 1 ≤ x → gm x ≠ 0)
    (hmb : ∀ x, 1 ≤ x → ‖gm1 x / gm x - rootVm a lam x‖ ≤ 12 / x) :
    recU1 a lam = gm1 1 / gm 1 :=
  (shootU_tendsto ha hsec hm hm1 hodem hmnz hmb).limUnder_eq

/-- **Holomorphy of the recessive logarithmic derivative** on the open `1/48`-sector. -/
theorem recU1_differentiableOn (ha : 200 ≤ a) : DifferentiableOn ℂ (recU1 a) openSector := by
  have hU : TendstoUniformlyOn (fun n : ℕ => fun l => shootU a l (n + 1)) (recU1 a) atTop
      openSector := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (24 / ε)
    filter_upwards [eventually_ge_atTop N] with n hn l hl
    have hsec : -(1 / 48 * ‖l‖) ≤ l.re := hl.2.le
    obtain ⟨gm, gm1, gm2, hm, hm1, -, -, hodem, hmnz, -, hmb⟩ :=
      recessive_exists (a := a) (X₁ := 1) (by linarith) one_pos (by linarith) hsec hl.1
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
    have hc := (shoot_close ha hsec hm hm1 hodem (fun x _ => hmnz x) hmb hn1).2
    rw [recU1_eq ha hsec hm hm1 hodem (fun x _ => hmnz x) hmb, dist_eq_norm, norm_sub_rev]
    refine lt_of_le_of_lt hc ?_
    have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_lt_iff₀ (by linarith)]
    rw [div_lt_iff₀ hε] at hN
    nlinarith
  exact hU.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun n => shootU_differentiableOn ha
      (by have := Nat.cast_nonneg (α := ℝ) n; linarith)) openSector_isOpen

end Limit

/-! ### The outer coefficient as a holomorphic function -/

/-- The outer coefficient `c_out(z) = (V_ν(1) - V₁(1))/(V₁(1) - U(1))`: the even logarithmic
derivatives of the series solutions (`λ₁ = z - a`, `λ_ν = z - a - μ`) and the recessive one,
`recU1`. -/
noncomputable def cOut (a ν μ : ℝ) (z : ℂ) : ℂ :=
  (serSol1 ν a 0 (z - a - μ) 1 / serSol ν a 0 (z - a - μ) 1 -
      serSol1 1 a 0 (z - a) 1 / serSol 1 a 0 (z - a) 1) /
    (serSol1 1 a 0 (z - a) 1 / serSol 1 a 0 (z - a) 1 - recU1 a (z - a))

/-- The even series solution has no zero on `[0, ∞)` off `(-∞, 0]`. -/
lemma serSol_even_ne_zero {d a : ℝ} {c : ℂ} (hd : 0 < d) (hc : c.im ≠ 0 ∨ 0 < c.re) {x : ℝ}
    (hx : 0 ≤ x) : serSol d a 0 c x ≠ 0 :=
  (outer_even_nonvanishing (X := x) hd (serSol_hasDerivAt hd a (by norm_num) c)
    (serSol1_hasDerivAt hd a (by norm_num) c)
    (continuous_iff_continuousAt.mpr fun y => (serSol_hasDerivAt hd a (by norm_num) c y).continuousAt)
    (continuous_iff_continuousAt.mpr fun y =>
      (serSol1_hasDerivAt hd a (by norm_num) c y).continuousAt)
    (fun y _ => serSol_ode hd a (by norm_num) c y) (serSol1_even_zero d a c)
    (serSol_even_zero d a c) hc).1 x ⟨hx, le_rfl⟩

/-- Every even solution on `[0, 1]` has the logarithmic derivative of the series at `1`. -/
lemma even_logDeriv_series {g g1 g2 : ℝ → ℂ} {d a : ℝ} {c : ℂ} (hd : 0 < d)
    (hc : c.im ≠ 0 ∨ 0 < c.re)
    (hg : ∀ x, HasDerivAt g (g1 x) x) (hg1 : ∀ x, HasDerivAt g1 (g2 x) x)
    (hgc : Continuous g) (hg1c : Continuous g1)
    (hode : ∀ x ∈ Icc (0 : ℝ) 1, (d : ℂ) * g2 x + ((a * x : ℝ) : ℂ) * g1 x = c * g x)
    (hneu : g1 0 = 0) (hg0 : g 0 = 1) :
    g1 1 / g 1 = serSol1 d a 0 c 1 / serSol d a 0 c 1 :=
  even_logDeriv_eq hd zero_le_one hg hg1 hode hneu hg0
    ((outer_even_nonvanishing hd hg hg1 hgc hg1c hode hneu hg0 hc).1 1 ⟨zero_le_one, le_rfl⟩)
    (serSol_even_ne_zero hd hc zero_le_one)

section Coefficient

variable {a ν μ σ : ℝ}

/-- The sector facts for `λ₁ = z - a` and `λ_ν = z - a - μ`. -/
lemma cout_sector_facts {z : ℂ} (ha : 200 ≤ a) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hσ : σ ≤ 1 / 192) (hre : -(σ * ‖z‖) ≤ z.re) (hR : 400 * a ^ 2 ≤ ‖z‖) :
    z - (a : ℂ) ∈ openSector ∧ -(1 / 48 * ‖z - (a : ℂ)‖) ≤ (z - (a : ℂ)).re ∧
      ((z - (a : ℂ)).im ≠ 0 ∨ 0 < (z - (a : ℂ)).re) ∧
      ((z - (a : ℂ) - (μ : ℂ)).im ≠ 0 ∨ 0 < (z - (a : ℂ) - (μ : ℂ)).re) := by
  obtain ⟨hl1, -, hs1⟩ := sector_lam_facts (a := a) (μ := 0) (by linarith) le_rfl zero_le_one
    hσ hre hR
  simp only [Complex.ofReal_zero, sub_zero] at hl1 hs1
  obtain ⟨hlν1, -, hsν⟩ := sector_lam_facts (a := a) (μ := μ) (by linarith) hμ0 hμ1 hσ hre hR
  have hz0 : 0 < ‖z‖ := by have : 0 < a ^ 2 := by positivity
                           linarith
  have hl0 : z - (a : ℂ) ≠ 0 := by intro h; rw [h, norm_zero] at hl1; linarith
  have hlν0 : z - (a : ℂ) - (μ : ℂ) ≠ 0 := by intro h; rw [h, norm_zero] at hlν1; linarith
  have hpos : 0 < ‖z - (a : ℂ)‖ := norm_pos_iff.mpr hl0
  exact ⟨⟨hl0, by linarith⟩, by linarith, sector_not_nonpos (s := 1 / 96) (by norm_num) hl0 hs1,
    sector_not_nonpos (s := 1 / 96) (by norm_num) hlν0 hsν⟩

/-- `c_out(z)` equals the quotient of logarithmic derivatives for every choice of the solutions
(region of `sector_cout_bounds`). -/
theorem cOut_eq {z : ℂ} {g g1 g2 h h1 h2 gm gm1 gm2 : ℝ → ℂ}
    (ha : 200 ≤ a) (hν0 : 1 / 2 ≤ ν) (hν1 : ν < 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hσ : σ ≤ 1 / 192) (hre : -(σ * ‖z‖) ≤ z.re) (hR : 400 * a ^ 2 ≤ ‖z‖)
    (hg : ∀ x, HasDerivAt g (g1 x) x) (hg1 : ∀ x, HasDerivAt g1 (g2 x) x)
    (hgc : Continuous g) (hg1c : Continuous g1)
    (hodeg : ∀ x ∈ Icc (0 : ℝ) 1, g2 x + (a * x : ℝ) * g1 x = (z - a) * g x)
    (hneug : g1 0 = 0) (hg0 : g 0 = 1)
    (hh : ∀ x, HasDerivAt h (h1 x) x) (hh1 : ∀ x, HasDerivAt h1 (h2 x) x)
    (hhc : Continuous h) (hh1c : Continuous h1)
    (hodeh : ∀ x ∈ Icc (0 : ℝ) 1, (ν : ℂ) * h2 x + (a * x : ℝ) * h1 x = (z - a - μ) * h x)
    (hneuh : h1 0 = 0) (hh0 : h 0 = 1)
    (hm : ∀ x, HasDerivAt gm (gm1 x) x) (hm1 : ∀ x, HasDerivAt gm1 (gm2 x) x)
    (hmc : Continuous gm) (hm1c : Continuous gm1)
    (hodem : ∀ x, 1 ≤ x → gm2 x + (a * x : ℝ) * gm1 x = (z - a) * gm x)
    (hmnz : ∀ x, 1 ≤ x → gm x ≠ 0)
    (hmlim : Tendsto (fun x => gm1 x / gm x - rootVm a (z - a) x) atTop (𝓝 0)) :
    (h1 1 / h 1 - g1 1 / g 1) / (g1 1 / g 1 - gm1 1 / gm 1) = cOut a ν μ z := by
  obtain ⟨-, hsec, hc1, hcν⟩ := cout_sector_facts (z := z) ha hμ0 hμ1 hσ hre hR
  have hl0 : z - (a : ℂ) ≠ 0 := by
    intro h0; rw [h0] at hc1; simp at hc1
  have hg' := even_logDeriv_series (d := 1) one_pos hc1 hg hg1 hgc hg1c
    (fun x hx => by have := hodeg x hx; push_cast at this ⊢; linear_combination this) hneug hg0
  have hh' := even_logDeriv_series (d := ν) (by linarith) hcν hh hh1 hhc hh1c hodeh hneuh hh0
  have hmb := recessive_error_bound (x₁ := 1) one_pos le_rfl (by linarith) hsec hl0 hm hm1 hmc
    hm1c hodem hmnz hmlim
  have hU := recU1_eq ha hsec hm hm1 hodem hmnz hmb
  unfold cOut
  rw [hg', hh', hU]

/-- **`sectorcoupledv4:outer`: `c_out` is well defined, holomorphic and bounded.** For `a ≥ 200`,
`ν ∈ [1/2, 1)`, `μ ∈ [0, 1]`, `σ ≤ 1/192`: `c_out` (`cOut`) is holomorphic on the open region
`Re z > -σ|z|`, `(1 - ν)|z| > 497664a²`; on its closure `(1 - ν)/432 ≤ |c_out(z)| ≤ 1536(1 - ν)`;
and it equals the quotient of logarithmic derivatives for every choice of the even solutions and
of the recessive solution (`cOut_eq`). -/
theorem sector_cout_holomorphic (ha : 200 ≤ a) (hν0 : 1 / 2 ≤ ν) (hν1 : ν < 1) (hμ0 : 0 ≤ μ)
    (hμ1 : μ ≤ 1) (hσ : σ ≤ 1 / 192) :
    DifferentiableOn ℂ (cOut a ν μ)
        {z : ℂ | -(σ * ‖z‖) < z.re ∧ 497664 * a ^ 2 < (1 - ν) * ‖z‖} ∧
      ∀ z : ℂ, -(σ * ‖z‖) ≤ z.re → 497664 * a ^ 2 ≤ (1 - ν) * ‖z‖ →
        cOut a ν μ z ≠ 0 ∧ (1 - ν) / 432 ≤ ‖cOut a ν μ z‖ ∧ ‖cOut a ν μ z‖ ≤ 1536 * (1 - ν) := by
  -- the pointwise facts on the closed region
  have hpt : ∀ z : ℂ, -(σ * ‖z‖) ≤ z.re → 497664 * a ^ 2 ≤ (1 - ν) * ‖z‖ →
      serSol 1 a 0 (z - a) 1 ≠ 0 ∧ serSol ν a 0 (z - a - μ) 1 ≠ 0 ∧
      serSol1 1 a 0 (z - a) 1 / serSol 1 a 0 (z - a) 1 - recU1 a (z - a) ≠ 0 ∧
      (1 - ν) / 432 ≤ ‖cOut a ν μ z‖ ∧ ‖cOut a ν μ z‖ ≤ 1536 * (1 - ν) := by
    intro z hre hR
    have hzR : 400 * a ^ 2 ≤ ‖z‖ := by
      have : (1 - ν) * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      have : 0 ≤ a ^ 2 := sq_nonneg a
      linarith
    obtain ⟨hΩ, hsec, hc1, hcν⟩ := cout_sector_facts (z := z) ha hμ0 hμ1 hσ hre hzR
    have hS1 := serSol_even_ne_zero (d := 1) (a := a) one_pos hc1 zero_le_one
    have hSν := serSol_even_ne_zero (d := ν) (a := a) (by linarith) hcν zero_le_one
    obtain ⟨gm, gm1, gm2, hm, hm1, hmc, hm1c, hodem, hmnz, hmlim, hmb⟩ :=
      recessive_exists (a := a) (X₁ := 1) (by linarith) one_pos (by linarith) hsec hΩ.1
    have hEc : ∀ (d : ℝ) (c : ℂ), 0 < d → Continuous (serSol d a 0 c) := fun d c hd =>
      continuous_iff_continuousAt.mpr fun y => (serSol_hasDerivAt hd a (by norm_num) c y).continuousAt
    have hE1c : ∀ (d : ℝ) (c : ℂ), 0 < d → Continuous (serSol1 d a 0 c) := fun d c hd =>
      continuous_iff_continuousAt.mpr fun y =>
        (serSol1_hasDerivAt hd a (by norm_num) c y).continuousAt
    obtain ⟨hD, hlo, hup⟩ := sector_cout_bounds (g := serSol 1 a 0 (z - a))
      (g1 := serSol1 1 a 0 (z - a)) (g2 := serSol2 1 a 0 (z - a))
      (h := serSol ν a 0 (z - a - μ)) (h1 := serSol1 ν a 0 (z - a - μ))
      (h2 := serSol2 ν a 0 (z - a - μ)) ha hν0 hν1 hμ0 hμ1 hσ hre hR
      (serSol_hasDerivAt one_pos a (by norm_num) _) (serSol1_hasDerivAt one_pos a (by norm_num) _)
      (hEc 1 _ one_pos) (hE1c 1 _ one_pos)
      (fun x _ => by
        have := serSol_ode one_pos a (p := 0) (by norm_num) (z - a) x
        push_cast at this ⊢
        linear_combination this)
      (serSol1_even_zero 1 a _) (serSol_even_zero 1 a _)
      (serSol_hasDerivAt (by linarith) a (by norm_num) _)
      (serSol1_hasDerivAt (by linarith) a (by norm_num) _)
      (hEc ν _ (by linarith)) (hE1c ν _ (by linarith))
      (fun x _ => serSol_ode (by linarith) a (by norm_num) _ x)
      (serSol1_even_zero ν a _) (serSol_even_zero ν a _)
      hm hm1 hmc hm1c (fun x hx => hodem x hx) (fun x _ => hmnz x) hmlim
    have hU := recU1_eq ha hsec hm hm1 (fun x hx => hodem x hx) (fun x _ => hmnz x) hmb
    have hc : cOut a ν μ z = (serSol1 ν a 0 (z - a - μ) 1 / serSol ν a 0 (z - a - μ) 1 -
        serSol1 1 a 0 (z - a) 1 / serSol 1 a 0 (z - a) 1) /
        (serSol1 1 a 0 (z - a) 1 / serSol 1 a 0 (z - a) 1 - gm1 1 / gm 1) := by
      unfold cOut; rw [hU]
    refine ⟨hS1, hSν, ?_, ?_, ?_⟩
    · rw [hU]; exact hD
    · rw [hc]; exact hlo
    · rw [hc]; exact hup
  refine ⟨?_, fun z hre hR => ?_⟩
  · intro z hz
    obtain ⟨hS1, hSν, hden, -, -⟩ := hpt z hz.1.le hz.2.le
    have hzR : 400 * a ^ 2 ≤ ‖z‖ := by
      have : (1 - ν) * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      have : 0 ≤ a ^ 2 := sq_nonneg a
      linarith [hz.2]
    obtain ⟨hΩ, -, -, -⟩ := cout_sector_facts (z := z) ha hμ0 hμ1 hσ hz.1.le hzR
    have hsub : DifferentiableAt ℂ (fun z : ℂ => z - (a : ℂ)) z := differentiableAt_id.sub_const _
    have hsubμ : DifferentiableAt ℂ (fun z : ℂ => z - (a : ℂ) - (μ : ℂ)) z :=
      (differentiableAt_id.sub_const _).sub_const _
    have hν : 0 < ν := by linarith
    have hE : DifferentiableAt ℂ (fun z : ℂ => serSol 1 a 0 (z - a) 1) z := by
      have := (serSol_differentiable (d := 1) (p := 0) one_pos a (by norm_num) 1 (z - a)).comp z hsub
      exact this
    have hE1 : DifferentiableAt ℂ (fun z : ℂ => serSol1 1 a 0 (z - a) 1) z := by
      have := (serSol1_differentiable (d := 1) (p := 0) one_pos a (by norm_num) 1 (z - a)).comp z
        hsub
      exact this
    have hEν : DifferentiableAt ℂ (fun z : ℂ => serSol ν a 0 (z - a - μ) 1) z := by
      have := (serSol_differentiable (d := ν) (p := 0) hν a (by norm_num) 1 (z - a - μ)).comp z
        hsubμ
      exact this
    have hE1ν : DifferentiableAt ℂ (fun z : ℂ => serSol1 ν a 0 (z - a - μ) 1) z := by
      have := (serSol1_differentiable (d := ν) (p := 0) hν a (by norm_num) 1 (z - a - μ)).comp z
        hsubμ
      exact this
    have hRU : DifferentiableAt ℂ (fun z : ℂ => recU1 a (z - a)) z := by
      have h0 : DifferentiableAt ℂ (recU1 a) (z - a) :=
        (recU1_differentiableOn ha).differentiableAt (openSector_isOpen.mem_nhds hΩ)
      have := h0.comp z hsub
      exact this
    unfold cOut
    exact (((hE1ν.div hEν hSν).sub (hE1.div hE hS1)).div ((hE1.div hE hS1).sub hRU)
      hden).differentiableWithinAt
  · obtain ⟨-, -, -, hlo, hup⟩ := hpt z hre hR
    refine ⟨fun h0 => ?_, hlo, hup⟩
    rw [h0, norm_zero] at hlo
    have : 0 < (1 - ν) / 432 := by have : 0 < 1 - ν := by linarith
                                   positivity
    linarith

end Coefficient

end ThermoBlowup
