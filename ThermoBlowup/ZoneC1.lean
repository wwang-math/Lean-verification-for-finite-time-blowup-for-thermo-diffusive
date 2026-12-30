/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# Lemma `zonev3:C1`: first derivatives without an exponential transfer loss

The quantitative part of Lemma `zonev3:C1`. The parameter derivatives `∂_r(f, f', d, d')` exist
by `zone_param_deriv` (`ZoneDeriv.lean`); here they are compared with the derivatives of the
reference profile `F₀(η) = ϑ(λ(η - s))`, in the relative norm determined by
`W(η) = |ϑ'(λ(η - s))|`, following the paper's proof: the scalar equation for
`Ψ = ∂_rf - ∂_rF₀` is integrated with the positive solution `W` of the homogeneous equation
(`weighted_backward`), the equation for `Υ = ∂_rd - 2∂_r log λ` with its integrating factor
(`backward_linear_bound`), and the two estimates are closed by absorption.
-/
import ThermoBlowup.ZoneDeriv
import ThermoBlowup.ZoneC1Tools

open Real Set Filter Topology Metric

namespace ThermoBlowup

/-! ### The profile weight -/

/-- `ϑ'' = ½ϑe^{-ϑ}`. -/
noncomputable def th2 (x : ℝ) : ℝ := innerTheta x * exp (-innerTheta x) / 2

/-- The weight `w(x) = |ϑ'(x)| = √F(ϑ(x))`. -/
noncomputable def thw (x : ℝ) : ℝ := √(innerF (innerTheta x))

lemma thw_pos (x : ℝ) : 0 < thw x := sqrt_pos.mpr (innerF_pos (innerTheta_pos x))

lemma thw_le_one (x : ℝ) : thw x ≤ 1 :=
  sqrt_le_one.mpr (innerF_le_one (innerTheta_pos x).le)

lemma hasDerivAt_innerTheta' (x : ℝ) : HasDerivAt innerTheta (-thw x) x :=
  hasDerivAt_innerTheta x

lemma hasDerivAt_thw (x : ℝ) : HasDerivAt thw (-th2 x) x := by
  have h := (hasDerivAt_innerTheta_deriv x).neg
  have e : (-fun x => -√(innerF (innerTheta x))) = thw := by
    funext y; simp [thw]
  rw [e] at h
  exact h

lemma th2_pos (x : ℝ) : 0 < th2 x := (innerTheta_dd_bounds x).1

lemma th2_le (x : ℝ) : th2 x ≤ thw x / √2 := by
  have h := (innerTheta_dd_bounds x).2
  rw [abs_neg, abs_of_nonneg (sqrt_nonneg _)] at h
  exact h

lemma th2_le_thw (x : ℝ) : th2 x ≤ thw x := by
  have h1 := th2_le x
  have h2 : (1 : ℝ) ≤ √2 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  exact h1.trans (div_le_self (thw_pos x).le h2)

lemma hasDerivAt_th2 (x : ℝ) :
    HasDerivAt th2 (-thw x * exp (-innerTheta x) * (1 - innerTheta x) / 2) x := by
  have h := ((hasDerivAt_innerTheta' x).mul (hasDerivAt_innerTheta' x).neg.exp).div_const 2
  refine h.congr_deriv ?_
  simp only [Pi.neg_apply]
  ring

lemma thw_anti {x y : ℝ} (hxy : x ≤ y) : thw y ≤ thw x := by
  unfold thw
  apply Real.sqrt_le_sqrt
  exact innerF_monotoneOn (innerTheta_pos y).le (innerTheta_pos x).le
    (innerTheta_strictAnti.antitone hxy)

/-- The weight changes by at most a factor `e^δ` over a distance `δ`. -/
lemma thw_shift_le {x y δ : ℝ} (h : |x - y| ≤ δ) : thw x ≤ exp δ * thw y := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans h
  rcases le_total y x with hyx | hxy
  · calc thw x ≤ thw y := thw_anti hyx
      _ ≤ exp δ * thw y := le_mul_of_one_le_left (thw_pos y).le (one_le_exp hδ)
  · have hd : ∀ t ∈ Icc x y, HasDerivAt (fun t => log (thw t)) (-th2 t / thw t) t :=
      fun t _ => (hasDerivAt_thw t).log (thw_pos t).ne'
    have hb : ∀ t ∈ Icc x y, |-th2 t / thw t| ≤ 1 := by
      intro t _
      rw [abs_div, abs_neg, abs_of_pos (th2_pos t), abs_of_pos (thw_pos t),
        div_le_one (thw_pos t)]
      exact th2_le_thw t
    have hmv := abs_sub_le_of_hasDerivAt hxy hd hb
    have h1 : log (thw x) ≤ log (thw y) + δ := by
      have := (abs_le.mp hmv).1
      have hyx : y - x ≤ δ := by rw [abs_sub_comm, abs_of_nonneg (by linarith)] at h; exact h
      linarith
    calc thw x = exp (log (thw x)) := (exp_log (thw_pos x)).symm
      _ ≤ exp (log (thw y) + δ) := exp_le_exp.mpr h1
      _ = exp δ * thw y := by rw [exp_add, exp_log (thw_pos y)]; ring

/-- `|ϑ(x + δ) - ϑ(x)| ≤ |δ|e^{|δ|}w(x)`. -/
lemma innerTheta_shift (x δ : ℝ) :
    |innerTheta (x + δ) - innerTheta x| ≤ |δ| * exp |δ| * thw x := by
  rcases le_total 0 δ with hδ | hδ
  · have hmv := abs_sub_le_of_hasDerivAt (φ := innerTheta) (φ' := fun t => -thw t)
      (M := thw x) (by linarith : x ≤ x + δ) (fun t _ => hasDerivAt_innerTheta' t)
      (fun t ht => by rw [abs_neg, abs_of_pos (thw_pos t)]; exact thw_anti ht.1)
    rw [abs_of_nonneg hδ]
    have h1 : thw x * (x + δ - x) = δ * thw x := by ring
    rw [h1] at hmv
    have h2 : δ * thw x ≤ δ * exp δ * thw x := by
      have := one_le_exp hδ
      have h3 : 0 ≤ δ * thw x := mul_nonneg hδ (thw_pos x).le
      nlinarith
    linarith
  · have hmv := abs_sub_le_of_hasDerivAt (φ := innerTheta) (φ' := fun t => -thw t)
      (M := exp |δ| * thw x) (by linarith : x + δ ≤ x) (fun t _ => hasDerivAt_innerTheta' t)
      (fun t ht => by
        rw [abs_neg, abs_of_pos (thw_pos t)]
        apply thw_shift_le
        rw [abs_sub_comm, abs_of_nonneg (by linarith [ht.2]), abs_of_nonpos hδ]
        linarith [ht.1])
    rw [abs_sub_comm] at hmv
    calc |innerTheta (x + δ) - innerTheta x| ≤ exp |δ| * thw x * (x - (x + δ)) := hmv
      _ = |δ| * exp |δ| * thw x := by rw [abs_of_nonpos hδ]; ring

/-! ### Elementary inequalities -/

lemma mul_exp_neg_le_one {v : ℝ} (hv : 0 ≤ v) : v * exp (-v) ≤ 1 := by
  have h1 : v ≤ exp v := by linarith [add_one_le_exp v]
  have e : exp v * exp (-v) = 1 := by rw [← exp_add]; simp
  have := mul_le_mul_of_nonneg_right h1 (exp_pos (-v)).le
  linarith

lemma abs_exp_neg_one_sub_le {v : ℝ} (hv : 0 ≤ v) : |exp (-v) * (1 - v)| ≤ 1 := by
  have h1 := mul_exp_neg_le_one hv
  have h2 : exp (-v) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have h3 := exp_pos (-v)
  rw [abs_le]; constructor <;> nlinarith

/-- `v ↦ e^{-v}(1 - v)` is `2`-Lipschitz on `[0, ∞)`. -/
lemma abs_exp_one_sub_diff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |exp (-x) * (1 - x) - exp (-y) * (1 - y)| ≤ 2 * |x - y| := by
  have hd : ∀ v ∈ Ici (0 : ℝ), HasDerivWithinAt (fun v => exp (-v) * (1 - v))
      (exp (-v) * (v - 2)) (Ici 0) v := by
    intro v _
    have h := ((hasDerivAt_neg v).exp.mul ((hasDerivAt_id v).const_sub 1))
    exact (h.congr_deriv (by simp; ring)).hasDerivWithinAt
  have hb : ∀ v ∈ Ici (0 : ℝ), ‖exp (-v) * (v - 2)‖ ≤ 2 := by
    intro v hv
    have hv0 : (0 : ℝ) ≤ v := hv
    have h1 := mul_exp_neg_le_one hv0
    have h2 : exp (-v) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    have h3 := exp_pos (-v)
    rw [Real.norm_eq_abs, abs_le]; constructor <;> nlinarith
  have := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (show y ∈ Ici (0 : ℝ) from hy) (show x ∈ Ici (0 : ℝ) from hx)
  simpa [Real.norm_eq_abs] using this

/-- `v ↦ ve^{-v}` is `1`-Lipschitz on `[0, ∞)`. -/
lemma abs_mul_exp_diff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |x * exp (-x) - y * exp (-y)| ≤ |x - y| := by
  have hd : ∀ v ∈ Ici (0 : ℝ), HasDerivWithinAt (fun v => v * exp (-v))
      ((1 - v) * exp (-v)) (Ici 0) v := by
    intro v _
    have h := (hasDerivAt_id v).mul (hasDerivAt_neg v).exp
    exact (h.congr_deriv (by simp; ring)).hasDerivWithinAt
  have hb : ∀ v ∈ Ici (0 : ℝ), ‖(1 - v) * exp (-v)‖ ≤ 1 := by
    intro v hv
    have := abs_exp_neg_one_sub_le (show (0 : ℝ) ≤ v from hv)
    rw [Real.norm_eq_abs, mul_comm]; exact this
  have := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (show y ∈ Ici (0 : ℝ) from hy) (show x ∈ Ici (0 : ℝ) from hx)
  simpa [Real.norm_eq_abs] using this

/-- `ve^{-v} ≤ √2·√F(v)`. -/
lemma mul_exp_neg_le_sqrt {v : ℝ} (hv : 0 ≤ v) : v * exp (-v) ≤ √2 * √(innerF v) := by
  have h := theta_dd_le hv
  have h0 : 0 ≤ v * exp (-v) := by positivity
  rw [← sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  apply Real.le_sqrt_of_sq_le
  nlinarith

/-- `v ≤ (2 + 2R)√F(v)` for `0 < v ≤ R`, `R ≥ 1`. -/
lemma le_mul_sqrt_innerF {v R : ℝ} (hv : 0 < v) (hR : 1 ≤ R) (hvR : v ≤ R) :
    v ≤ (2 + 2 * R) * √(innerF v) := by
  rcases le_total v 1 with h1 | h1
  · have hF := innerF_ge_sixth hv.le h1
    have hs : v / 3 ≤ √(innerF v) := by
      apply Real.le_sqrt_of_sq_le
      nlinarith
    nlinarith [sqrt_nonneg (innerF v)]
  · have hF : 1 / 4 ≤ innerF v :=
      innerF_one_ge.trans (innerF_monotoneOn (by norm_num) hv.le h1)
    have hs : 1 / 2 ≤ √(innerF v) := by
      apply Real.le_sqrt_of_sq_le
      nlinarith
    nlinarith

lemma sqrt_two_le_three_halves : √2 ≤ 3 / 2 := by
  rw [show (3 / 2 : ℝ) = √((3 / 2) ^ 2) by rw [sqrt_sq]; norm_num]
  exact Real.sqrt_le_sqrt (by norm_num)

/-! ### Pointwise bounds on the zone solution -/

namespace ZoneHyp

variable {ν a P μ c Z s lam C₀ u p : ℝ}

set_option maxHeartbeats 1000000 in
/-- **Pointwise bounds in the relative norm of `W`.** With `X = λ(η - s)`, `W = w(X)` and
`F₀ = ϑ(X)`: `|f'| ≤ 4W`, `f ≤ 20ZW`, `|q(1 - f) - q₀(1 - F₀)| ≤ 232KεZ`,
`|qf - q₀F₀| ≤ 102KεZW` and `qf ≤ 3W`, where `q = e^{d-f}/2`, `q₀ = λ²e^{-F₀}/2`,
`K = C₀ + 13` and `ε = aZ²/P`. -/
theorem c1_pointwise (H : ZoneHyp ν a P μ c Z s lam C₀ u p)
    (hsm : 5000 * (C₀ + 13) * zEps a P Z * Z ^ 3 ≤ 1) {f f' d d' : ℝ → ℝ}
    (hsol : ZoneSol ν a P μ c (Icc (-Z) Z) f f' d d')
    (hf0 : f Z = zA lam Z s) (hf'0 : f' Z = -(u * zA lam Z s)) (hd0 : d Z = 2 * log lam)
    (hd'0 : d' Z = p - u * zA lam Z s) :
    ∀ η ∈ Icc (-Z) Z,
      0 < f η ∧ f η ≤ 1 + 4 * Z ∧ |f' η| ≤ 4 * thw (lam * (η - s)) ∧
      f η ≤ 20 * Z * thw (lam * (η - s)) ∧ |f' η| ≤ 2 ∧
      |d η - 2 * log lam| ≤ 2 * (C₀ + 13) * zEps a P Z ∧
      |d' η| ≤ (C₀ + 13) * zEps a P Z / Z ∧ |d η| ≤ 1 ∧
      |exp (d η - f η) / 2 * (1 - f η) - lam ^ 2 * exp (-innerTheta (lam * (η - s))) / 2 *
        (1 - innerTheta (lam * (η - s)))| ≤ 232 * (C₀ + 13) * zEps a P Z * Z ∧
      |exp (d η - f η) / 2 * f η - lam ^ 2 * exp (-innerTheta (lam * (η - s))) / 2 *
        innerTheta (lam * (η - s))| ≤ 102 * (C₀ + 13) * zEps a P Z * Z * thw (lam * (η - s)) ∧
      exp (d η - f η) / 2 * f η ≤ 3 * thw (lam * (η - s)) := by
  obtain ⟨g₀, g₁, e₀, e₁, -, -, -, -, -, hest, -, -, huniq⟩ := zone_nonlinear H
  have heq := huniq f f' d d' hsol hf0 hf'0 hd0 hd'0
  have hbox := H.mem_zBox hsol hf0 hf'0 hd0 hd'0
  intro η hη
  have hb := hbox η hη
  simp only [zBox, zPar, mem_prod, mem_Icc] at hb
  obtain ⟨⟨⟨-, hf4⟩, ⟨hg1, hg2⟩, ⟨hdm, hdp⟩, ⟨hhm, hhp⟩⟩, -⟩ := hb
  obtain ⟨e1, e2, e3, e4⟩ := heq η hη
  obtain ⟨hpos, -, hd, hd', hen, Δ, hΔf, hΔ⟩ := hest η hη
  rw [← e1] at hpos hen hΔf
  rw [← e2] at hen
  rw [← e3] at hd hen
  rw [← e4] at hd'
  -- constants
  have hZ := H.hZ
  have hε0 := H.eps_pos
  have hC := H.hC₀
  have hεs := H.hε
  set K := C₀ + 13 with hK
  set ε := zEps a P Z with hεdef
  have hK13 : 13 ≤ K := by linarith
  have hKε0 : 0 ≤ K * ε := mul_nonneg (by linarith) hε0.le
  have hKεZ0 : 0 ≤ K * ε * Z := mul_nonneg hKε0 (by linarith)
  have hKε : K * ε * Z ≤ 1 / 500000 := by
    have h1 : 5000 * K * ε * Z ^ 3 ≤ 1 := hsm
    have h2 : 100 * (K * ε * Z) ≤ K * ε * Z ^ 3 := by
      have : (100 : ℝ) ≤ Z ^ 2 := by nlinarith
      have h4 := mul_le_mul_of_nonneg_left this hKεZ0
      have e : K * ε * Z * Z ^ 2 = K * ε * Z ^ 3 := by ring
      linarith
    linarith
  have hKε1 : K * ε ≤ 1 / 5000000 := by
    have : K * ε * 10 ≤ K * ε * Z := mul_le_mul_of_nonneg_left hZ hKε0
    linarith
  -- the phase shift
  set X := lam * (η - s) with hX
  set W := thw X with hW
  set F₀ := innerTheta X with hF₀
  have hW0 : 0 < W := thw_pos X
  have hW1 : W ≤ 1 := thw_le_one X
  set δ := lam * Δ with hδ
  have hlam0 := H.lam_pos
  have hδb : |δ| ≤ 77 * K * ε * Z := by
    rw [hδ, abs_mul, abs_of_pos hlam0]
    have h1 : |Δ| ≤ 70 * K * ε * Z := by
      have : 70 * (C₀ + 5) * ε * Z ≤ 70 * K * ε * Z := by
        have h0 : 0 ≤ ε * Z := mul_nonneg hε0.le (by linarith)
        nlinarith
      linarith
    have := mul_le_mul H.hlam2 h1 (abs_nonneg _) (by norm_num)
    linarith
  have hδ1 : |δ| ≤ 1 / 2 := by linarith
  have hexpδ : exp |δ| ≤ 2 := (exp_le_exp.mpr hδ1).trans exp_half_le_two
  have hfX : f η = innerTheta (X + δ) := by
    rw [hΔf, hX, hδ]; ring_nf
  have hfF : |f η - F₀| ≤ 2 * |δ| * W := by
    rw [hfX]
    have := innerTheta_shift X δ
    have h2 : |δ| * exp |δ| * W ≤ |δ| * 2 * W := by
      have : 0 ≤ |δ| * W := by positivity
      nlinarith
    linarith
  have hfF' : |f η - F₀| ≤ 154 * K * ε * Z * W := by
    have := mul_le_mul_of_nonneg_right hδb hW0.le
    linarith
  have hsF : √(innerF (f η)) ≤ 2 * W := by
    rw [hfX]
    have h := thw_shift_le (x := X + δ) (y := X) (δ := |δ|) (by simp)
    have : exp |δ| * W ≤ 2 * W := mul_le_mul_of_nonneg_right hexpδ hW0.le
    exact h.trans this
  -- `d`
  have hlog := abs_le.mp (abs_two_log_le H.hlam1 H.hlam2)
  have hd2 := abs_le.mp hd
  have hdK : |d η - 2 * log lam| ≤ 2 * K * ε := hd
  have hdle : d η ≤ 1 / 2 := by linarith
  have hexpd : exp (d η) ≤ 2 := (exp_le_exp.mpr hdle).trans exp_half_le_two
  -- `f'`
  have hFf := innerF_le_one hpos.le
  have hFf0 := (innerF_pos hpos).le
  have hf'sq : f' η ^ 2 ≤ 4 * innerF (f η) := by
    have h5 := (abs_le.mp hen).2
    have hk : 25 * (C₀ + 4) * ε ≤ 1 / 40 := by linarith
    have hG0 : 0 ≤ exp (d η) * innerF (f η) := by positivity
    have hk' := mul_le_mul_of_nonneg_right hk hG0
    have hG : exp (d η) * innerF (f η) ≤ 2 * innerF (f η) :=
      mul_le_mul_of_nonneg_right hexpd hFf0
    linarith
  have hf'F : |f' η| ≤ 2 * √(innerF (f η)) := by
    rw [← sqrt_sq_eq_abs, show (2 : ℝ) * √(innerF (f η)) = √(4 * innerF (f η)) by
      rw [sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hf'sq
  have hf'W : |f' η| ≤ 4 * W := by linarith
  -- `f ≤ 20ZW`
  have hfW : f η ≤ 20 * Z * W := by
    have h := le_mul_sqrt_innerF hpos (by linarith : (1 : ℝ) ≤ 1 + 4 * Z) hf4
    have h2 : (2 + 2 * (1 + 4 * Z)) * √(innerF (f η)) ≤ (2 + 2 * (1 + 4 * Z)) * (2 * W) :=
      mul_le_mul_of_nonneg_left hsF (by positivity)
    have h3 : (8 + 16 * Z) * W ≤ 20 * Z * W := mul_le_mul_of_nonneg_right (by linarith) hW0.le
    linarith
  -- `fe^{-f} ≤ 3W`
  have hfe : f η * exp (-f η) ≤ 3 * W := by
    have h1 := mul_exp_neg_le_sqrt hpos.le
    have h2 := sqrt_two_le_three_halves
    have h3 : √2 * √(innerF (f η)) ≤ 3 / 2 * (2 * W) :=
      mul_le_mul h2 hsF (sqrt_nonneg _) (by norm_num)
    linarith
  have hfe0 : 0 ≤ f η * exp (-f η) := by positivity
  -- the factorizations
  set D := d η - 2 * log lam with hD
  have hexpD : exp (d η - f η) = lam ^ 2 * exp D * exp (-f η) := by
    rw [hD, show d η - f η = (d η - 2 * log lam) + 2 * log lam + -f η by ring, exp_add, exp_add,
      exp_two_log hlam0]
    ring
  have hD1 : |D| ≤ 1 := by linarith
  have hexpD1 : |exp D - 1| ≤ 4 * K * ε := by
    have := abs_exp_sub_one_le hD1
    linarith
  have hlam2 : lam ^ 2 / 2 ≤ 61 / 100 := by
    have := mul_le_mul H.hlam2 H.hlam2 hlam0.le (by norm_num)
    have e : lam ^ 2 = lam * lam := by ring
    linarith
  have hlam2' : 0 ≤ lam ^ 2 / 2 := by positivity
  have hF₀0 : 0 ≤ F₀ := (innerTheta_pos X).le
  refine ⟨hpos, hf4, hf'W, hfW, abs_le.mpr ⟨by linarith, by linarith⟩, hd, hd', ?_, ?_, ?_, ?_⟩
  · rw [abs_le]; constructor <;> linarith
  · -- `q(1 - f) - q₀(1 - F₀)`
    have e : exp (d η - f η) / 2 * (1 - f η) - lam ^ 2 * exp (-F₀) / 2 * (1 - F₀) =
        lam ^ 2 / 2 * ((exp D - 1) * (exp (-f η) * (1 - f η)) +
          (exp (-f η) * (1 - f η) - exp (-F₀) * (1 - F₀))) := by
      rw [hexpD]; ring
    rw [e, abs_mul, abs_of_nonneg hlam2']
    have h1 := abs_exp_neg_one_sub_le hpos.le
    have h2 := abs_exp_one_sub_diff hpos.le hF₀0
    have h3 : |(exp D - 1) * (exp (-f η) * (1 - f η)) +
        (exp (-f η) * (1 - f η) - exp (-F₀) * (1 - F₀))| ≤ 4 * K * ε + 2 * |f η - F₀| := by
      calc _ ≤ |(exp D - 1) * (exp (-f η) * (1 - f η))| +
            |exp (-f η) * (1 - f η) - exp (-F₀) * (1 - F₀)| := abs_add_le _ _
        _ ≤ 4 * K * ε * 1 + 2 * |f η - F₀| := by
            rw [abs_mul]
            exact add_le_add (mul_le_mul hexpD1 h1 (abs_nonneg _) (by linarith)) h2
        _ = 4 * K * ε + 2 * |f η - F₀| := by ring
    have h4 : 2 * |f η - F₀| ≤ 308 * K * ε * Z := by
      have := mul_le_mul_of_nonneg_left hW1 (by linarith : (0 : ℝ) ≤ 154 * K * ε * Z)
      linarith
    have h5 : 4 * K * ε ≤ K * ε * Z := by
      have := mul_le_mul_of_nonneg_left hZ hKε0
      linarith
    have h6 : 0 ≤ |(exp D - 1) * (exp (-f η) * (1 - f η)) +
        (exp (-f η) * (1 - f η) - exp (-F₀) * (1 - F₀))| := abs_nonneg _
    calc lam ^ 2 / 2 * |(exp D - 1) * (exp (-f η) * (1 - f η)) +
          (exp (-f η) * (1 - f η) - exp (-F₀) * (1 - F₀))|
        ≤ 61 / 100 * (4 * K * ε + 2 * |f η - F₀|) := mul_le_mul hlam2 h3 h6 (by norm_num)
      _ ≤ 232 * K * ε * Z := by linarith
  · -- `qf - q₀F₀`
    have e : exp (d η - f η) / 2 * f η - lam ^ 2 * exp (-F₀) / 2 * F₀ =
        lam ^ 2 / 2 * ((exp D - 1) * (f η * exp (-f η)) +
          (f η * exp (-f η) - F₀ * exp (-F₀))) := by
      rw [hexpD]; ring
    rw [e, abs_mul, abs_of_nonneg hlam2']
    have h2 := abs_mul_exp_diff hpos.le hF₀0
    have h3 : |(exp D - 1) * (f η * exp (-f η)) + (f η * exp (-f η) - F₀ * exp (-F₀))| ≤
        4 * K * ε * (3 * W) + 154 * K * ε * Z * W := by
      calc _ ≤ |(exp D - 1) * (f η * exp (-f η))| + |f η * exp (-f η) - F₀ * exp (-F₀)| :=
            abs_add_le _ _
        _ ≤ 4 * K * ε * (3 * W) + 154 * K * ε * Z * W := by
            rw [abs_mul, abs_of_nonneg hfe0]
            exact add_le_add (mul_le_mul hexpD1 hfe hfe0 (by linarith)) (h2.trans hfF')
    have h5 : 4 * K * ε * (3 * W) ≤ 2 * K * ε * Z * W := by
      have : 12 * (K * ε * W) ≤ 2 * Z * (K * ε * W) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hKε0 hW0.le)
      linarith
    have h7 : 0 ≤ K * ε * Z * W := mul_nonneg hKεZ0 hW0.le
    have h6 : 0 ≤ |(exp D - 1) * (f η * exp (-f η)) + (f η * exp (-f η) - F₀ * exp (-F₀))| :=
      abs_nonneg _
    calc lam ^ 2 / 2 * |(exp D - 1) * (f η * exp (-f η)) + (f η * exp (-f η) - F₀ * exp (-F₀))|
        ≤ 61 / 100 * (4 * K * ε * (3 * W) + 154 * K * ε * Z * W) :=
          mul_le_mul hlam2 h3 h6 (by norm_num)
      _ ≤ 102 * K * ε * Z * W := by linarith
  · -- `qf ≤ 3W`
    have e : exp (d η - f η) / 2 * f η = exp (d η) / 2 * (f η * exp (-f η)) := by
      rw [sub_eq_add_neg, exp_add]; ring
    rw [e]
    have := mul_le_mul (by linarith : exp (d η) / 2 ≤ 1) hfe hfe0 (by norm_num)
    linarith

end ZoneHyp

/-! ### The reference profile `F₀(η) = ϑ(λ(η - s))` and its parameter derivatives

With `X = λ(η - s)` and `D = λ'(η - s) - λs'` (the derivative of `X` along the family):
`∂_rF₀ = Φ₀ = -w(X)D` and `∂_rF₀' = Φ₀₁ = -λ'w(X) + λϑ''(X)D`. -/

/-- `Φ₀ = ∂_rF₀`. -/
noncomputable def zPhi0 (lam s lam' s' η : ℝ) : ℝ :=
  -thw (lam * (η - s)) * (lam' * (η - s) - lam * s')

/-- `Φ₀₁ = ∂_rF₀'`. -/
noncomputable def zPhi01 (lam s lam' s' η : ℝ) : ℝ :=
  lam' * -thw (lam * (η - s)) + lam * th2 (lam * (η - s)) * (lam' * (η - s) - lam * s')

/-- The `η`-derivative of `Φ₀₁`: `2λλ'ϑ''(X) + λ²ϑ⁽³⁾(X)D`. -/
noncomputable def zPhi02 (lam s lam' s' η : ℝ) : ℝ :=
  2 * lam * lam' * th2 (lam * (η - s)) +
    lam ^ 2 * (-thw (lam * (η - s)) * exp (-innerTheta (lam * (η - s))) *
      (1 - innerTheta (lam * (η - s))) / 2) * (lam' * (η - s) - lam * s')

lemma hasDerivAt_zPhi0_r {lam s : ℝ → ℝ} {lam' s' r₀ : ℝ} (hlam : HasDerivAt lam lam' r₀)
    (hs : HasDerivAt s s' r₀) (η : ℝ) :
    HasDerivAt (fun r => innerTheta (lam r * (η - s r))) (zPhi0 (lam r₀) (s r₀) lam' s' η) r₀ := by
  have h1 : HasDerivAt (fun r => lam r * (η - s r)) (lam' * (η - s r₀) - lam r₀ * s') r₀ := by
    have := hlam.mul (hs.const_sub η)
    convert this using 1; ring
  have h2 := (hasDerivAt_innerTheta' (lam r₀ * (η - s r₀))).comp r₀ h1
  simpa [zPhi0, Function.comp_def] using h2

lemma hasDerivAt_zPhi01_r {lam s : ℝ → ℝ} {lam' s' r₀ : ℝ} (hlam : HasDerivAt lam lam' r₀)
    (hs : HasDerivAt s s' r₀) (η : ℝ) :
    HasDerivAt (fun r => lam r * -√(innerF (innerTheta (lam r * (η - s r)))))
      (zPhi01 (lam r₀) (s r₀) lam' s' η) r₀ := by
  have h1 : HasDerivAt (fun r => lam r * (η - s r)) (lam' * (η - s r₀) - lam r₀ * s') r₀ := by
    have := hlam.mul (hs.const_sub η)
    convert this using 1; ring
  have h2 := (hasDerivAt_innerTheta_deriv (lam r₀ * (η - s r₀))).comp r₀ h1
  have h3 := hlam.mul h2
  refine h3.congr_deriv ?_
  simp only [zPhi01, th2, thw, Function.comp_apply]
  ring

lemma hasDerivAt_zPhi0_eta (lam s lam' s' η : ℝ) :
    HasDerivAt (zPhi0 lam s lam' s') (zPhi01 lam s lam' s' η) η := by
  have hX : HasDerivAt (fun η => lam * (η - s)) lam η := by
    simpa using ((hasDerivAt_id η).sub_const s).const_mul lam
  have hD : HasDerivAt (fun η => lam' * (η - s) - lam * s') lam' η := by
    simpa using (((hasDerivAt_id η).sub_const s).const_mul lam').sub_const (lam * s')
  have h1 := ((hasDerivAt_thw (lam * (η - s))).comp η hX).neg.mul hD
  refine h1.congr_deriv ?_
  simp only [zPhi01, Function.comp_apply, Pi.neg_apply]
  ring

lemma hasDerivAt_zPhi01_eta (lam s lam' s' η : ℝ) :
    HasDerivAt (zPhi01 lam s lam' s') (zPhi02 lam s lam' s' η) η := by
  have hX : HasDerivAt (fun η => lam * (η - s)) lam η := by
    simpa using ((hasDerivAt_id η).sub_const s).const_mul lam
  have hD : HasDerivAt (fun η => lam' * (η - s) - lam * s') lam' η := by
    simpa using (((hasDerivAt_id η).sub_const s).const_mul lam').sub_const (lam * s')
  have h1 := ((hasDerivAt_thw (lam * (η - s))).comp η hX).neg.const_mul lam'
  have h2 := (((hasDerivAt_th2 (lam * (η - s))).comp η hX).const_mul lam).mul hD
  refine (h1.add h2).congr_deriv ?_
  simp only [zPhi02, Function.comp_apply, Pi.neg_apply]
  ring

lemma hasDerivAt_zW (lam s η : ℝ) :
    HasDerivAt (fun η => thw (lam * (η - s))) (-th2 (lam * (η - s)) * lam) η := by
  have hX : HasDerivAt (fun η => lam * (η - s)) lam η := by
    simpa using ((hasDerivAt_id η).sub_const s).const_mul lam
  have h := (hasDerivAt_thw (lam * (η - s))).comp η hX
  exact h

lemma hasDerivAt_zW1 (lam s η : ℝ) :
    HasDerivAt (fun η => -th2 (lam * (η - s)) * lam)
      (lam ^ 2 * exp (-innerTheta (lam * (η - s))) * (1 - innerTheta (lam * (η - s))) / 2 *
        thw (lam * (η - s))) η := by
  have hX : HasDerivAt (fun η => lam * (η - s)) lam η := by
    simpa using ((hasDerivAt_id η).sub_const s).const_mul lam
  have h := (((hasDerivAt_th2 (lam * (η - s))).comp η hX).neg).mul_const lam
  refine h.congr_deriv ?_
  ring

/-! ### Algebraic splittings of the differentiated equations -/

/-- The forcing of the `Ψ` equation, split as in the paper:
`H = [q(1 - f) - q₀(1 - F₀)]Φ + (qf - q₀F₀)ζ₀ + qfΥ + ε_νΦ' - δ_μΦ + h₁`. -/
lemma zVarF_split {ν a P μ c t f g d β₁ β₂ β₃ φ φ₁ θ lam s lam' s' : ℝ} (hlam : lam ≠ 0) :
    zVarF ν a P μ c t f g d β₁ β₂ β₃ φ φ₁ θ - zPhi02 lam s lam' s' t -
      lam ^ 2 * exp (-innerTheta (lam * (t - s))) * (1 - innerTheta (lam * (t - s))) / 2 *
        (φ - zPhi0 lam s lam' s' t) =
      (exp (d - f) / 2 * (1 - f) - lam ^ 2 * exp (-innerTheta (lam * (t - s))) / 2 *
        (1 - innerTheta (lam * (t - s)))) * φ +
      (exp (d - f) / 2 * f - lam ^ 2 * exp (-innerTheta (lam * (t - s))) / 2 *
        innerTheta (lam * (t - s))) * (2 * (lam' / lam)) +
      exp (d - f) / 2 * f * (θ - 2 * (lam' / lam)) +
      (zEpsN ν a P c t * φ₁ - zDel ν μ P * φ +
        ((β₁ + β₂ * (t - c)) / ν * g - β₃ / ν * f)) := by
  simp only [zVarF, zPhi02, zPhi0, th2]
  field_simp
  ring

/-- The forcing of the `Υ` equation: `g = (ε_ν - ε₁)Φ' - δ_μΦ + h₂`. -/
lemma zVarD_split {ν a P μ c t f g h β₁ β₂ β₃ φ φ₁ θ₁ : ℝ} :
    zVarD ν a P μ c t f g h β₁ β₂ β₃ φ φ₁ θ₁ - zEps1 a P c t * θ₁ =
      (zEpsN ν a P c t - zEps1 a P c t) * φ₁ - zDel ν μ P * φ +
        ((β₁ + β₂ * (t - c)) * h + ((β₁ + β₂ * (t - c)) / ν - (β₁ + β₂ * (t - c))) * g -
          β₃ / ν * f + 2 * β₂) := by
  simp only [zVarD]
  ring

namespace ZoneHyp

variable {ν a P μ c Z s lam C₀ u p : ℝ}

/-- `|Φ₀|, |Φ₀₁| ≤ 2ZW` on `[-Z, Z]`. -/
lemma zPhi_bounds (H : ZoneHyp ν a P μ c Z s lam C₀ u p) {lam' s' : ℝ} (hlam' : |lam'| ≤ 1)
    (hs' : |s'| ≤ 1) {t : ℝ} (ht : t ∈ Icc (-Z) Z) :
    |zPhi0 lam s lam' s' t| ≤ 2 * Z * thw (lam * (t - s)) ∧
      |zPhi01 lam s lam' s' t| ≤ 2 * Z * thw (lam * (t - s)) := by
  have hZ := H.hZ
  have hl0 := H.lam_pos
  have hl2 := H.hlam2
  have hss := abs_le.mp H.hs
  have hW0 := thw_pos (lam * (t - s))
  have hth2 := th2_le_thw (lam * (t - s))
  have hth20 := (th2_pos (lam * (t - s))).le
  have hD : |lam' * (t - s) - lam * s'| ≤ Z + 3 := by
    have h1 : |t - s| ≤ Z + 1 := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have h2 : |lam' * (t - s)| ≤ Z + 1 := by
      rw [abs_mul]; nlinarith [abs_nonneg lam', abs_nonneg (t - s)]
    have h3 : |lam * s'| ≤ 2 := by
      rw [abs_mul, abs_of_pos hl0]; nlinarith [abs_nonneg s']
    calc |lam' * (t - s) - lam * s'| ≤ |lam' * (t - s)| + |lam * s'| := abs_sub _ _
      _ ≤ Z + 3 := by linarith
  constructor
  · unfold zPhi0
    rw [abs_mul, abs_neg, abs_of_pos hW0]
    have := mul_le_mul_of_nonneg_left hD hW0.le
    nlinarith
  · unfold zPhi01
    have h1 : |lam' * -thw (lam * (t - s))| ≤ thw (lam * (t - s)) := by
      rw [abs_mul, abs_neg, abs_of_pos hW0]; nlinarith [abs_nonneg lam']
    have h2 : |lam * th2 (lam * (t - s)) * (lam' * (t - s) - lam * s')| ≤
        11 / 10 * thw (lam * (t - s)) * (Z + 3) := by
      rw [abs_mul, abs_mul, abs_of_pos hl0, abs_of_nonneg hth20]
      have h3 : lam * th2 (lam * (t - s)) ≤ 11 / 10 * thw (lam * (t - s)) :=
        mul_le_mul hl2 hth2 hth20 (by norm_num)
      exact mul_le_mul h3 hD (abs_nonneg _) (by positivity)
    calc |lam' * -thw (lam * (t - s)) + lam * th2 (lam * (t - s)) * (lam' * (t - s) - lam * s')|
        ≤ thw (lam * (t - s)) + 11 / 10 * thw (lam * (t - s)) * (Z + 3) :=
          (abs_add_le _ _).trans (add_le_add h1 h2)
      _ ≤ 2 * Z * thw (lam * (t - s)) := by nlinarith

/-- Bounds on the coefficient derivatives `∂(a/P, a/P², μ/P²)` in the directions `r = a, λ, s`
(`|a'| ≤ 1`, `|P'| ≤ C₀P`, `μ' = 0`). -/
lemma zParD_bounds (H : ZoneHyp ν a P μ c Z s lam C₀ u p) {a' P' : ℝ} (ha' : |a'| ≤ 1)
    (hP' : |P'| ≤ C₀ * P) {t : ℝ} (ht : t ∈ Icc (-Z) Z) :
    |(zParD a P μ a' P' 0).1 + (zParD a P μ a' P' 0).2.1 * (t - c)| ≤
        3 / 2 * (C₀ + 13) * (a / P) ∧
      |(zParD a P μ a' P' 0).2.1| ≤ (1 + 2 * C₀) * (a / P) / P ∧
      |(zParD a P μ a' P' 0).2.2| ≤ 2 * C₀ / P ^ 2 := by
  have hP := H.P_pos
  have hPge := H.P_ge
  have ha := H.ha
  have hC := H.hC₀
  have hμ1 := H.hμ2
  have hμ0 := H.hμ1
  have hZP := H.Z_div_P
  have hc := abs_le.mp H.hc
  have hiP := H.inv_P_le
  have hρ := H.rho_pos
  have hP'0 : 0 ≤ C₀ * P := (abs_nonneg _).trans hP'
  simp only [zParD]
  have ha0 : (0 : ℝ) ≤ a := by linarith
  have hP2 : 0 < P ^ 2 := pow_pos hP 2
  have hP3 : 0 < P ^ 3 := pow_pos hP 3
  have hnum1 : |a' * P - a * P'| ≤ P + a * (C₀ * P) := by
    have h1 : |a' * P| ≤ P := by rw [abs_mul, abs_of_pos hP]; nlinarith [abs_nonneg a']
    have h2 : |a * P'| ≤ a * (C₀ * P) := by
      rw [abs_mul, abs_of_nonneg ha0]; exact mul_le_mul_of_nonneg_left hP' ha0
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  have hnum2 : |a' * P - 2 * a * P'| ≤ P + 2 * a * (C₀ * P) := by
    have h1 : |a' * P| ≤ P := by rw [abs_mul, abs_of_pos hP]; nlinarith [abs_nonneg a']
    have h2 : |2 * a * P'| ≤ 2 * a * (C₀ * P) := by
      rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * a)]
      exact mul_le_mul_of_nonneg_left hP' (by linarith)
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  have hb1 : |(a' * P - a * P') / P ^ 2| ≤ (1 + C₀) * (a / P) := by
    rw [abs_div, abs_of_pos hP2, div_le_iff₀ hP2]
    have e : (1 + C₀) * (a / P) * P ^ 2 = a * P + a * (C₀ * P) := by field_simp
    rw [e]
    have : P ≤ a * P := le_mul_of_one_le_left hP.le ha
    linarith
  have hb2 : |(a' * P - 2 * a * P') / P ^ 3| ≤ (1 + 2 * C₀) * (a / P) / P := by
    rw [abs_div, abs_of_pos hP3, div_le_iff₀ hP3]
    have e : (1 + 2 * C₀) * (a / P) / P * P ^ 3 = a * P + 2 * a * (C₀ * P) := by field_simp
    rw [e]
    have : P ≤ a * P := le_mul_of_one_le_left hP.le ha
    linarith
  have hb3 : |(0 * P - 2 * μ * P') / P ^ 3| ≤ 2 * C₀ / P ^ 2 := by
    rw [abs_div, abs_of_pos hP3, div_le_iff₀ hP3]
    have e : 2 * C₀ / P ^ 2 * P ^ 3 = 2 * (C₀ * P) := by field_simp
    rw [e, zero_mul, zero_sub, abs_neg, abs_mul, abs_mul, abs_of_nonneg hμ0]
    norm_num
    nlinarith [abs_nonneg P']
  refine ⟨?_, hb2, hb3⟩
  have htc : |t - c| ≤ 2 * Z := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
  have h2 : |(a' * P - 2 * a * P') / P ^ 3 * (t - c)| ≤ (1 + 2 * C₀) * (a / P) / 5 := by
    rw [abs_mul]
    have h3 : (1 + 2 * C₀) * (a / P) / P * (2 * Z) ≤ (1 + 2 * C₀) * (a / P) / 5 := by
      have : 2 * Z / P ≤ 1 / 5 := by rw [div_le_iff₀ hP]; linarith [H.hZP]
      have e : (1 + 2 * C₀) * (a / P) / P * (2 * Z) = (1 + 2 * C₀) * (a / P) * (2 * Z / P) := by
        ring
      rw [e]
      have h4 : 0 ≤ (1 + 2 * C₀) * (a / P) := by positivity
      nlinarith
    exact (mul_le_mul hb2 htc (abs_nonneg _) (by positivity)).trans h3
  calc _ ≤ |(a' * P - a * P') / P ^ 2| + |(a' * P - 2 * a * P') / P ^ 3 * (t - c)| :=
        abs_add_le _ _
    _ ≤ (1 + C₀) * (a / P) + (1 + 2 * C₀) * (a / P) / 5 := add_le_add hb1 h2
    _ ≤ 3 / 2 * (C₀ + 13) * (a / P) := by nlinarith

end ZoneHyp


/-! ### The forcing bounds, as real inequalities -/

/-- The forcing of the `Ψ` equation: with the six pointwise bounds,
`|H| ≤ (500KεZ² + 240KεZM + 3|Υ|)W`. -/
lemma c1_forcingF {K ε ρ Z M W P X1 X2 qf ζ₀ εN δ h₁ Φ Φ₁ Υ : ℝ} (hZ : 10 ≤ Z) (hK : 13 ≤ K)
    (hε : 0 < ε) (hρ : 0 < ρ) (hρε : ρ * Z ^ 2 = ε) (hP2 : 2 / P ^ 2 ≤ ρ / 50) (hM : 0 ≤ M)
    (hW : 0 < W) (h1 : |X1| ≤ 232 * K * ε * Z) (h2 : |X2| ≤ 102 * K * ε * Z * W)
    (h3 : 0 ≤ qf) (h3' : qf ≤ 3 * W) (h4 : |ζ₀| ≤ 3) (h5 : 0 ≤ εN) (h5' : εN ≤ 3 * ρ)
    (h6 : 0 ≤ δ) (h6' : δ ≤ 2 / P ^ 2) (h7 : |h₁| ≤ 20 * K * ρ * W)
    (hΦ : |Φ| ≤ (2 * Z + M) * W) (hΦ₁ : |Φ₁| ≤ (2 * Z + M) * W) :
    |X1 * Φ + X2 * ζ₀ + qf * Υ + (εN * Φ₁ - δ * Φ + h₁)| ≤
      (500 * K * ε * Z ^ 2 + 240 * K * ε * Z * M + 3 * |Υ|) * W := by
  have hK0 : 0 ≤ K := by linarith
  have hKε : 0 ≤ K * ε := mul_nonneg hK0 hε.le
  have hKεZ : 0 ≤ K * ε * Z := mul_nonneg hKε (by linarith)
  have hZM : 0 ≤ (2 * Z + M) * W := mul_nonneg (by linarith) hW.le
  have T1 : |X1 * Φ| ≤ 232 * K * ε * Z * ((2 * Z + M) * W) := by
    rw [abs_mul]; exact mul_le_mul h1 hΦ (abs_nonneg _) (by linarith)
  have T2 : |X2 * ζ₀| ≤ 102 * K * ε * Z * W * 3 := by
    rw [abs_mul]; exact mul_le_mul h2 h4 (abs_nonneg _) (by positivity)
  have T3 : |qf * Υ| ≤ 3 * W * |Υ| := by
    rw [abs_mul, abs_of_nonneg h3]; exact mul_le_mul_of_nonneg_right h3' (abs_nonneg _)
  have T4 : |εN * Φ₁| ≤ 3 * ρ * ((2 * Z + M) * W) := by
    rw [abs_mul, abs_of_nonneg h5]; exact mul_le_mul h5' hΦ₁ (abs_nonneg _) (by linarith)
  have T5 : |δ * Φ| ≤ ρ / 50 * ((2 * Z + M) * W) := by
    rw [abs_mul, abs_of_nonneg h6]
    exact mul_le_mul (h6'.trans hP2) hΦ (abs_nonneg _) (by linarith)
  have hsum : |X1 * Φ + X2 * ζ₀ + qf * Υ + (εN * Φ₁ - δ * Φ + h₁)| ≤
      232 * K * ε * Z * ((2 * Z + M) * W) + 102 * K * ε * Z * W * 3 + 3 * W * |Υ| +
        (3 * ρ * ((2 * Z + M) * W) + ρ / 50 * ((2 * Z + M) * W) + 20 * K * ρ * W) := by
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add T1 T2)) T3)) ?_)
    exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add T4 T5)) h7)
  refine hsum.trans ?_
  -- the bracket
  have hZ2 : 100 ≤ Z ^ 2 := by nlinarith
  have hρ1 : ρ * 100 ≤ ε := by rw [← hρε]; exact mul_le_mul_of_nonneg_left hZ2 hρ.le
  have k1 : 306 * (K * ε * Z) ≤ 31 * (K * ε * Z ^ 2) := by
    have := mul_le_mul_of_nonneg_left hZ hKεZ
    have e : K * ε * Z * Z = K * ε * Z ^ 2 := by ring
    linarith
  have k2 : ρ * Z ≤ ε / 10 := by
    have := mul_le_mul_of_nonneg_left hZ (mul_nonneg hρ.le (by linarith : (0 : ℝ) ≤ Z))
    have e : ρ * Z * Z = ρ * Z ^ 2 := by ring
    linarith
  have k3 : ε ≤ K * ε * Z ^ 2 / 1300 := by
    have := mul_le_mul hK hZ2 (by norm_num) hK0
    have := mul_le_mul_of_nonneg_left this hε.le
    linarith
  have k4 : K * ρ ≤ K * ε / 100 := by
    have := mul_le_mul_of_nonneg_left hρ1 hK0
    linarith
  have k5 : K * ε ≤ K * ε * Z ^ 2 / 100 := by
    have := mul_le_mul_of_nonneg_left hZ2 hKε
    linarith
  have k6 : (3 * ρ + ρ / 50) * M ≤ 8 * (K * ε * Z) * M := by
    apply mul_le_mul_of_nonneg_right _ hM
    have : ρ ≤ K * ε * Z / 1000 := by
      have h1 : ε ≤ K * ε * Z / 130 := by
        have := mul_le_mul hK hZ (by norm_num) hK0
        have := mul_le_mul_of_nonneg_left this hε.le
        linarith
      linarith
    linarith
  have hb : 232 * K * ε * Z * (2 * Z + M) + 102 * K * ε * Z * 3 + (3 * ρ + ρ / 50) * (2 * Z + M) +
      20 * K * ρ ≤ 500 * K * ε * Z ^ 2 + 240 * K * ε * Z * M := by
    have e1 : 232 * K * ε * Z * (2 * Z + M) = 464 * (K * ε * Z ^ 2) + 232 * (K * ε * Z) * M := by
      ring
    have e2 : (3 * ρ + ρ / 50) * (2 * Z + M) = (3 * ρ + ρ / 50) * 2 * Z + (3 * ρ + ρ / 50) * M := by
      ring
    rw [e1, e2]
    have : (3 * ρ + ρ / 50) * 2 * Z ≤ 61 / 10 * (ρ * Z) := by
      have := mul_nonneg hρ.le (by linarith : (0 : ℝ) ≤ Z)
      nlinarith
    nlinarith
  have e : 232 * K * ε * Z * ((2 * Z + M) * W) + 102 * K * ε * Z * W * 3 + 3 * W * |Υ| +
      (3 * ρ * ((2 * Z + M) * W) + ρ / 50 * ((2 * Z + M) * W) + 20 * K * ρ * W) =
      (232 * K * ε * Z * (2 * Z + M) + 102 * K * ε * Z * 3 + (3 * ρ + ρ / 50) * (2 * Z + M) +
        20 * K * ρ + 3 * |Υ|) * W := by ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (by linarith) hW.le

/-- The forcing of the `Υ` equation: `|g| ≤ 2KρZ + 3ρM`. -/
lemma c1_forcingD {K ρ Z M P Y1 δ h₂ Φ Φ₁ : ℝ} (hZ : 10 ≤ Z) (hK : 13 ≤ K) (hρ : 0 < ρ)
    (hP2 : 2 / P ^ 2 ≤ ρ / 50) (hM : 0 ≤ M) (h1 : 0 ≤ Y1) (h1' : Y1 ≤ 2 * ρ) (h6 : 0 ≤ δ)
    (h6' : δ ≤ 2 / P ^ 2) (h7 : |h₂| ≤ 7 * K * ρ) (hΦ : |Φ| ≤ 2 * Z + M)
    (hΦ₁ : |Φ₁| ≤ 2 * Z + M) :
    |Y1 * Φ₁ - δ * Φ + h₂| ≤ 2 * K * ρ * Z + 3 * ρ * M := by
  have T1 : |Y1 * Φ₁| ≤ 2 * ρ * (2 * Z + M) := by
    rw [abs_mul, abs_of_nonneg h1]; exact mul_le_mul h1' hΦ₁ (abs_nonneg _) (by linarith)
  have T2 : |δ * Φ| ≤ ρ / 50 * (2 * Z + M) := by
    rw [abs_mul, abs_of_nonneg h6]; exact mul_le_mul (h6'.trans hP2) hΦ (abs_nonneg _) (by linarith)
  have hsum := (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add T1 T2)) h7)
  refine hsum.trans ?_
  have hρZ : 0 ≤ ρ * Z := mul_nonneg hρ.le (by linarith)
  have k1 : 4 * (ρ * Z) + ρ / 25 * Z ≤ K * ρ * Z / 2 := by
    have := mul_le_mul_of_nonneg_right hK hρZ
    have e : K * ρ * Z = K * (ρ * Z) := by ring
    nlinarith
  have k2 : 7 * (K * ρ) ≤ K * ρ * Z := by
    have := mul_le_mul_of_nonneg_left hZ (mul_nonneg (by linarith : (0 : ℝ) ≤ K) hρ.le)
    linarith
  have k3 : (2 * ρ + ρ / 50) * M ≤ 3 * ρ * M := mul_le_mul_of_nonneg_right (by linarith) hM
  nlinarith

namespace ZoneHyp

variable {ν a P μ c Z s lam C₀ u p : ℝ}

/-- `|h₁| ≤ 20KρW` for `h₁ = (∂ε_ν)f' - (∂δ_μ)f`. -/
lemma c1_h1 (H : ZoneHyp ν a P μ c Z s lam C₀ u p) {β₁ β₂ β₃ t f f' W : ℝ}
    (hb1 : |β₁ + β₂ * (t - c)| ≤ 3 / 2 * (C₀ + 13) * (a / P)) (hb3 : |β₃| ≤ 2 * C₀ / P ^ 2)
    (hf : 0 < f) (hfW : f ≤ 20 * Z * W) (hf'W : |f'| ≤ 4 * W) (hW : 0 < W) :
    |(β₁ + β₂ * (t - c)) / ν * f' - β₃ / ν * f| ≤ 20 * (C₀ + 13) * (a / P) * W := by
  have hν := H.nu_pos
  have hν1 := H.hν1
  have hP := H.P_pos
  have hC := H.hC₀
  have hρ := H.rho_pos
  have hiP := H.inv_P_le
  have hZP := H.Z_div_P
  have hKρ : 0 ≤ (C₀ + 13) * (a / P) := by positivity
  have k1 : |(β₁ + β₂ * (t - c)) / ν| ≤ 3 * (C₀ + 13) * (a / P) := by
    rw [abs_div, abs_of_pos hν, div_le_iff₀ hν]
    have := mul_le_mul_of_nonneg_left hν1 hKρ
    linarith
  have k2 : |β₃ / ν| ≤ 4 * C₀ / P ^ 2 := by
    rw [abs_div, abs_of_pos hν, div_le_iff₀ hν]
    have h0 : 0 ≤ C₀ / P ^ 2 := by positivity
    have e : 4 * C₀ / P ^ 2 * ν = 2 * C₀ / P ^ 2 + 4 * (C₀ / P ^ 2) * (ν - 1 / 2) := by ring
    rw [e]
    have : 0 ≤ 4 * (C₀ / P ^ 2) * (ν - 1 / 2) := mul_nonneg (by positivity) (by linarith)
    linarith
  have k3 : 4 * C₀ / P ^ 2 * (20 * Z * W) ≤ 8 * (C₀ + 13) * (a / P) * W := by
    have e : 4 * C₀ / P ^ 2 * (20 * Z * W) = 80 * (C₀ * (1 / P) * (Z / P)) * W := by
      field_simp
      ring
    rw [e]
    have h1 : C₀ * (1 / P) * (Z / P) ≤ C₀ * (a / P) * (1 / 10) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hiP hC) hZP (div_nonneg H.Z_pos.le hP.le)
        (mul_nonneg hC hρ.le)
    have h2 : 80 * (C₀ * (1 / P) * (Z / P)) ≤ 8 * (C₀ + 13) * (a / P) := by nlinarith
    exact mul_le_mul_of_nonneg_right h2 hW.le
  calc _ ≤ |(β₁ + β₂ * (t - c)) / ν * f'| + |β₃ / ν * f| := abs_sub _ _
    _ ≤ 3 * (C₀ + 13) * (a / P) * (4 * W) + 4 * C₀ / P ^ 2 * (20 * Z * W) := by
        rw [abs_mul, abs_mul, abs_of_pos hf]
        exact add_le_add (mul_le_mul k1 hf'W (abs_nonneg _) (by linarith))
          (mul_le_mul k2 hfW hf.le (div_nonneg (by linarith) (by positivity)))
    _ ≤ 20 * (C₀ + 13) * (a / P) * W := by nlinarith

/-- `|h₂| ≤ 7Kρ` for `h₂ = (∂ε₁)d' + ∂(ε_ν - ε₁)f' - (∂δ_μ)f + ∂γ`. -/
lemma c1_h2 (H : ZoneHyp ν a P μ c Z s lam C₀ u p) {β₁ β₂ β₃ t f f' d' : ℝ}
    (hb1 : |β₁ + β₂ * (t - c)| ≤ 3 / 2 * (C₀ + 13) * (a / P))
    (hb2 : |β₂| ≤ (1 + 2 * C₀) * (a / P) / P) (hb3 : |β₃| ≤ 2 * C₀ / P ^ 2)
    (hf : 0 < f) (hf4 : f ≤ 1 + 4 * Z) (hf'2 : |f'| ≤ 2) (hd' : |d'| ≤ 1) :
    |(β₁ + β₂ * (t - c)) * d' + ((β₁ + β₂ * (t - c)) / ν - (β₁ + β₂ * (t - c))) * f' -
      β₃ / ν * f + 2 * β₂| ≤ 7 * (C₀ + 13) * (a / P) := by
  have hν := H.nu_pos
  have hν1 := H.hν1
  have hν2 := H.hν2
  have hP := H.P_pos
  have hPge := H.P_ge
  have hC := H.hC₀
  have hρ := H.rho_pos
  have hiP := H.inv_P_le
  have hZP := H.Z_div_P
  have hKρ : 0 ≤ (C₀ + 13) * (a / P) := by positivity
  have hinvν1 : |1 / ν - 1| ≤ 1 := by
    have h1 : 1 ≤ 1 / ν := by rw [le_div_iff₀ hν]; linarith
    have h2 : 1 / ν ≤ 2 := by rw [div_le_iff₀ hν]; linarith
    rw [abs_le]; constructor <;> linarith
  have e1 : (β₁ + β₂ * (t - c)) / ν - (β₁ + β₂ * (t - c)) = (β₁ + β₂ * (t - c)) * (1 / ν - 1) := by
    ring
  have k1 : |(β₁ + β₂ * (t - c)) * d'| ≤ 3 / 2 * (C₀ + 13) * (a / P) := by
    rw [abs_mul]
    have := mul_le_mul hb1 hd' (abs_nonneg _) (by linarith)
    linarith
  have k2 : |((β₁ + β₂ * (t - c)) / ν - (β₁ + β₂ * (t - c))) * f'| ≤ 3 * (C₀ + 13) * (a / P) := by
    rw [e1, abs_mul, abs_mul]
    have h1 := mul_le_mul hb1 hinvν1 (abs_nonneg _) (by linarith)
    have h2 := mul_le_mul h1 hf'2 (abs_nonneg _) (by linarith)
    linarith
  have k3 : |β₃ / ν * f| ≤ 2 * (C₀ + 13) * (a / P) := by
    rw [abs_mul, abs_div, abs_of_pos hν, abs_of_pos hf]
    have h1 : |β₃| / ν ≤ 4 * C₀ / P ^ 2 := by
      rw [div_le_iff₀ hν]
      have h0 : 0 ≤ C₀ / P ^ 2 := by positivity
      have e : 4 * C₀ / P ^ 2 * ν = 2 * C₀ / P ^ 2 + 4 * (C₀ / P ^ 2) * (ν - 1 / 2) := by ring
      rw [e]
      have : 0 ≤ 4 * (C₀ / P ^ 2) * (ν - 1 / 2) := mul_nonneg (by positivity) (by linarith)
      linarith
    have h2 : 4 * C₀ / P ^ 2 * (1 + 4 * Z) ≤ 2 * (C₀ + 13) * (a / P) := by
      have e : 4 * C₀ / P ^ 2 * (1 + 4 * Z) = 4 * (C₀ * (1 / P)) * (1 / P + 4 * (Z / P)) := by
        field_simp
      rw [e]
      have h3 : 1 / P ≤ 1 / 100 := by rw [div_le_div_iff₀ hP (by norm_num)]; linarith
      have h4 : 1 / P + 4 * (Z / P) ≤ 1 / 2 := by linarith
      have h5 : C₀ * (1 / P) ≤ C₀ * (a / P) := mul_le_mul_of_nonneg_left hiP hC
      have hZP0 : 0 ≤ Z / P := div_nonneg H.Z_pos.le hP.le
      have h6 := mul_le_mul h5 h4 (add_nonneg (one_div_nonneg.mpr hP.le) (by linarith))
        (mul_nonneg hC hρ.le)
      linarith
    exact (mul_le_mul h1 hf4 hf.le (div_nonneg (by linarith) (by positivity))).trans h2
  have k4 : |2 * β₂| ≤ (C₀ + 13) * (a / P) / 10 := by
    rw [abs_mul, abs_two]
    have h1 : (1 + 2 * C₀) * (a / P) / P ≤ (C₀ + 13) * (a / P) / 20 := by
      rw [div_le_div_iff₀ hP (by norm_num)]
      have := mul_le_mul_of_nonneg_left hPge hKρ
      have h7 : 0 ≤ C₀ * (a / P) := mul_nonneg hC hρ.le
      linarith
    linarith
  have hA := abs_add_le ((β₁ + β₂ * (t - c)) * d' + ((β₁ + β₂ * (t - c)) / ν -
    (β₁ + β₂ * (t - c))) * f' - β₃ / ν * f) (2 * β₂)
  have hB := abs_sub ((β₁ + β₂ * (t - c)) * d' + ((β₁ + β₂ * (t - c)) / ν -
    (β₁ + β₂ * (t - c))) * f') (β₃ / ν * f)
  have hC := abs_add_le ((β₁ + β₂ * (t - c)) * d')
    (((β₁ + β₂ * (t - c)) / ν - (β₁ + β₂ * (t - c))) * f')
  linarith

end ZoneHyp

namespace ZoneHyp

variable {ν a P μ c Z s lam C₀ u p : ℝ}

set_option maxHeartbeats 2000000 in
/-- **The estimates of Lemma `zonev3:C1` at fixed parameters.** Given solutions
`(Φ, Φ', Θ, Θ')` of the differentiated zone equations with coefficient derivatives bounded as
in the directions `r = a, λ, s`, the edge values `Φ(Z) = ∂_rF₀(Z)`, `Θ(Z) = 2∂_r log λ` and
the edge bounds `|Φ'(Z) - ∂_rF₀'(Z)| ≤ 4KρZW(Z)`, `|Θ'(Z)| ≤ Kρ` (`K = C₀ + 13`, `ρ = a/P`),
the bounds `|Φ - ∂_rF₀| + |Φ' - ∂_rF₀'| ≤ 10⁴KεZ⁴W`, `|Θ - 2∂_r log λ| ≤ 20KεZ`,
`|Θ'| ≤ 10Kε` hold on `[-Z, Z]`. -/
theorem c1_core (H : ZoneHyp ν a P μ c Z s lam C₀ u p)
    (hsm : 5000 * (C₀ + 13) * zEps a P Z * Z ^ 3 ≤ 1) {f f' d d' : ℝ → ℝ}
    (hsol : ZoneSol ν a P μ c (Icc (-Z) Z) f f' d d')
    (hf0 : f Z = zA lam Z s) (hf'0 : f' Z = -(u * zA lam Z s)) (hd0 : d Z = 2 * log lam)
    (hd'0 : d' Z = p - u * zA lam Z s)
    {lam' s' β₁ β₂ β₃ : ℝ} (hlam' : |lam'| ≤ 1) (hs' : |s'| ≤ 1)
    (hb1 : ∀ t ∈ Icc (-Z) Z, |β₁ + β₂ * (t - c)| ≤ 3 / 2 * (C₀ + 13) * (a / P))
    (hb2 : |β₂| ≤ (1 + 2 * C₀) * (a / P) / P) (hb3 : |β₃| ≤ 2 * C₀ / P ^ 2)
    {Φ Φ₁ Θ Θ₁ : ℝ → ℝ}
    (hvar : ∀ η ∈ Icc (-Z) Z, HasDerivAt Φ (Φ₁ η) η ∧
      HasDerivAt Φ₁ (zVarF ν a P μ c η (f η) (f' η) (d η) β₁ β₂ β₃ (Φ η) (Φ₁ η) (Θ η)) η ∧
      HasDerivAt Θ (Θ₁ η) η ∧
      HasDerivAt Θ₁ (zVarD ν a P μ c η (f η) (f' η) (d' η) β₁ β₂ β₃ (Φ η) (Φ₁ η) (Θ₁ η)) η)
    (hΦZ : Φ Z = zPhi0 lam s lam' s' Z) (hΘZ : Θ Z = 2 * (lam' / lam))
    (hb₁ : |Φ₁ Z - zPhi01 lam s lam' s' Z| ≤ 4 * (C₀ + 13) * (a / P) * Z * thw (lam * (Z - s)))
    (hb₂ : |Θ₁ Z| ≤ (C₀ + 13) * (a / P)) :
    ∀ η ∈ Icc (-Z) Z,
      |Φ η - zPhi0 lam s lam' s' η| + |Φ₁ η - zPhi01 lam s lam' s' η| ≤
        10000 * (C₀ + 13) * zEps a P Z * Z ^ 4 * thw (lam * (η - s)) ∧
      |Θ η - 2 * (lam' / lam)| ≤ 20 * (C₀ + 13) * zEps a P Z * Z ∧
      |Θ₁ η| ≤ 10 * (C₀ + 13) * zEps a P Z := by
  have hpt := H.c1_pointwise hsm hsol hf0 hf'0 hd0 hd'0
  -- constants
  have hZ := H.hZ
  have hZ0 : 0 < Z := H.Z_pos
  have hC := H.hC₀
  have hP0 := H.P_pos
  have hPge := H.P_ge
  have hρ0 := H.rho_pos
  have hiP := H.inv_P_le
  have hε0 := H.eps_pos
  have hεeq := H.eps_eq
  have hl0 := H.lam_pos
  have hl1 := H.hlam1
  set K := C₀ + 13 with hK
  set ε := zEps a P Z with hεdef
  set ρ := a / P with hρdef
  have hK13 : 13 ≤ K := by linarith
  have hK0 : 0 ≤ K := by linarith
  have hKε0 : 0 ≤ K * ε := mul_nonneg hK0 hε0.le
  have hKρ0 : 0 ≤ K * ρ := mul_nonneg hK0 hρ0.le
  have hZ2 : 100 ≤ Z ^ 2 := by nlinarith
  have hZ3 : 1000 ≤ Z ^ 3 := by nlinarith
  have hεZ3 : K * ε * Z ^ 3 ≤ 1 / 5000 := by linarith
  have hρε : ρ * Z ^ 2 = ε := by rw [hεeq]
  have hP2 : 2 / P ^ 2 ≤ ρ / 50 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 : 1 / P * P = 1 := by field_simp
    have h2 := mul_le_mul_of_nonneg_right hiP hP0.le
    have h3 : 100 * P ≤ P ^ 2 := by nlinarith
    have h4 := mul_le_mul_of_nonneg_left h3 hρ0.le
    nlinarith
  -- the reference profile
  set W : ℝ → ℝ := fun t => thw (lam * (t - s)) with hWdef
  set W₁ : ℝ → ℝ := fun t => -th2 (lam * (t - s)) * lam with hW₁def
  set Q : ℝ → ℝ := fun t => lam ^ 2 * exp (-innerTheta (lam * (t - s))) *
    (1 - innerTheta (lam * (t - s))) / 2 with hQdef
  set Ψ : ℝ → ℝ := fun t => Φ t - zPhi0 lam s lam' s' t with hΨdef
  set Ψ₁ : ℝ → ℝ := fun t => Φ₁ t - zPhi01 lam s lam' s' t with hΨ₁def
  set ζ₀ := 2 * (lam' / lam) with hζ₀
  set Υ : ℝ → ℝ := fun t => Θ t - ζ₀ with hΥdef
  set Hf : ℝ → ℝ := fun t => zVarF ν a P μ c t (f t) (f' t) (d t) β₁ β₂ β₃ (Φ t) (Φ₁ t) (Θ t) -
    zPhi02 lam s lam' s' t - Q t * Ψ t with hHdef
  set e : ℝ → ℝ := fun t => zEps1 a P c t with hedef
  set g : ℝ → ℝ := fun t => zVarD ν a P μ c t (f t) (f' t) (d' t) β₁ β₂ β₃ (Φ t) (Φ₁ t) (Θ₁ t) -
    e t * Θ₁ t with hgdef
  have hWpos : ∀ t ∈ Icc (-Z) Z, 0 < W t := fun t _ => thw_pos _
  have hW1 : ∀ t, W t ≤ 1 := fun t => thw_le_one _
  have hWd : ∀ t ∈ Icc (-Z) Z, HasDerivAt W (W₁ t) t := fun t _ => hasDerivAt_zW _ _ t
  have hW₁d : ∀ t ∈ Icc (-Z) Z, HasDerivAt W₁ (Q t * W t) t := fun t _ => hasDerivAt_zW1 _ _ t
  have hWanti : ∀ t ∈ Icc (-Z) Z, ∀ v ∈ Icc t Z, W v ≤ W t := fun t _ v hv =>
    thw_anti (mul_le_mul_of_nonneg_left (by linarith [hv.1]) hl0.le)
  have hW₁b : ∀ t ∈ Icc (-Z) Z, |W₁ t| ≤ W t := by
    intro t _
    have h1 := th2_le (lam * (t - s))
    have h0 := (th2_pos (lam * (t - s))).le
    have hs2 : (11 / 10 : ℝ) ≤ √2 := by
      rw [show (11 / 10 : ℝ) = √((11 / 10) ^ 2) by rw [sqrt_sq]; norm_num]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hW0 := thw_pos (lam * (t - s))
    simp only [hW₁def, hWdef]
    rw [abs_mul, abs_neg, abs_of_nonneg h0, abs_of_pos hl0]
    have h2 : th2 (lam * (t - s)) * √2 ≤ thw (lam * (t - s)) := by
      rwa [le_div_iff₀ (by positivity)] at h1
    have h3 := mul_le_mul_of_nonneg_left H.hlam2 h0
    have h4 := mul_le_mul_of_nonneg_left hs2 h0
    linarith
  have hΨd : ∀ t ∈ Icc (-Z) Z, HasDerivAt Ψ (Ψ₁ t) t := fun t ht =>
    (hvar t ht).1.sub (hasDerivAt_zPhi0_eta _ _ _ _ t)
  have hΨ₁d : ∀ t ∈ Icc (-Z) Z, HasDerivAt Ψ₁ (Q t * Ψ t + Hf t) t := by
    intro t ht
    have h := (hvar t ht).2.1.sub (hasDerivAt_zPhi01_eta lam s lam' s' t)
    refine h.congr_deriv ?_
    simp only [hHdef]
    ring
  have hΨZ : Ψ Z = 0 := by simp only [hΨdef, hΦZ, sub_self]
  have hΥd : ∀ t ∈ Icc (-Z) Z, HasDerivAt Υ (Θ₁ t) t := fun t ht =>
    (hvar t ht).2.2.1.sub_const ζ₀
  have hΥ₁d : ∀ t ∈ Icc (-Z) Z, HasDerivAt Θ₁ (e t * Θ₁ t + g t) t := by
    intro t ht
    refine (hvar t ht).2.2.2.congr_deriv ?_
    simp only [hgdef]
    ring
  have hΥZ : Υ Z = 0 := by simp only [hΥdef, hΘZ, hζ₀, sub_self]
  have hζ₀b : |ζ₀| ≤ 3 := by
    rw [hζ₀, abs_mul, abs_div, abs_of_pos hl0, abs_two]
    have : |lam'| / lam ≤ 3 / 2 := by rw [div_le_iff₀ hl0]; linarith
    linarith
  -- the forcing of the `Ψ` equation
  have hHb : ∀ M, 0 ≤ M → (∀ t ∈ Icc (-Z) Z, |Ψ t| + |Ψ₁ t| ≤ M * W t) →
      ∀ t ∈ Icc (-Z) Z, |Hf t| ≤ (500 * K * ε * Z ^ 2 + 240 * K * ε * Z * M + 3 * |Υ t|) * W t := by
    intro M hM hMb t ht
    obtain ⟨hfpos, hf4, hf'W, hfW, hf'2, hdK, hd'K, hd1, hq1, hq2, hq3⟩ := hpt t ht
    have hWt := hWpos t ht
    obtain ⟨hp0, hp01⟩ := H.zPhi_bounds hlam' hs' ht
    have hΨt : |Ψ t| ≤ M * W t := by linarith [abs_nonneg (Ψ₁ t), hMb t ht]
    have hΨ₁t : |Ψ₁ t| ≤ M * W t := by linarith [abs_nonneg (Ψ t), hMb t ht]
    have hΦt : |Φ t| ≤ (2 * Z + M) * W t := by
      have e1 : Φ t = zPhi0 lam s lam' s' t + Ψ t := by simp [hΨdef]
      have h := abs_add_le (zPhi0 lam s lam' s' t) (Ψ t)
      rw [← e1] at h
      linarith
    have hΦ₁t : |Φ₁ t| ≤ (2 * Z + M) * W t := by
      have e1 : Φ₁ t = zPhi01 lam s lam' s' t + Ψ₁ t := by simp [hΨ₁def]
      have h := abs_add_le (zPhi01 lam s lam' s' t) (Ψ₁ t)
      rw [← e1] at h
      linarith
    have hsplit : Hf t = _ := zVarF_split (ν := ν) (a := a) (P := P) (μ := μ) (c := c) (t := t)
      (f := f t) (g := f' t) (d := d t) (β₁ := β₁) (β₂ := β₂) (β₃ := β₃)
      (φ := Φ t) (φ₁ := Φ₁ t) (θ := Θ t) (s := s) (lam' := lam') (s' := s') hl0.ne'
    rw [hsplit]
    obtain ⟨hN0, hN1⟩ := H.epsN_bounds ht
    obtain ⟨hδ0, hδ1⟩ := H.del_bounds
    have hh₁ := H.c1_h1 (hb1 t ht) hb3 hfpos hfW hf'W hWt
    exact c1_forcingF hZ hK13 hε0 hρ0 hρε hP2 hM hWt hq1 hq2 (by positivity) hq3 hζ₀b hN0 hN1
      hδ0 hδ1 hh₁ hΦt hΦ₁t
  -- the forcing of the `Υ` equation
  have hgb : ∀ M, 0 ≤ M → (∀ t ∈ Icc (-Z) Z, |Ψ t| + |Ψ₁ t| ≤ M * W t) →
      ∀ t ∈ Icc (-Z) Z, |g t| ≤ 2 * K * ρ * Z + 3 * ρ * M := by
    intro M hM hMb t ht
    obtain ⟨hfpos, hf4, hf'W, hfW, hf'2, hdK, hd'K, hd1, hq1, hq2, hq3⟩ := hpt t ht
    have hWt := hWpos t ht
    obtain ⟨hp0, hp01⟩ := H.zPhi_bounds hlam' hs' ht
    have hΨt : |Ψ t| ≤ M * W t := by linarith [abs_nonneg (Ψ₁ t), hMb t ht]
    have hΨ₁t : |Ψ₁ t| ≤ M * W t := by linarith [abs_nonneg (Ψ t), hMb t ht]
    have hWM : (2 * Z + M) * W t ≤ 2 * Z + M := by
      have := mul_le_mul_of_nonneg_left (hW1 t) (by linarith : (0 : ℝ) ≤ 2 * Z + M)
      linarith
    have hΦt : |Φ t| ≤ 2 * Z + M := by
      have e1 : Φ t = zPhi0 lam s lam' s' t + Ψ t := by simp [hΨdef]
      have h := abs_add_le (zPhi0 lam s lam' s' t) (Ψ t)
      rw [← e1] at h
      have : 2 * Z * W t + M * W t = (2 * Z + M) * W t := by ring
      linarith
    have hΦ₁t : |Φ₁ t| ≤ 2 * Z + M := by
      have e1 : Φ₁ t = zPhi01 lam s lam' s' t + Ψ₁ t := by simp [hΨ₁def]
      have h := abs_add_le (zPhi01 lam s lam' s' t) (Ψ₁ t)
      rw [← e1] at h
      have : 2 * Z * W t + M * W t = (2 * Z + M) * W t := by ring
      linarith
    have hgt : g t = _ := zVarD_split (ν := ν) (a := a) (P := P) (μ := μ) (c := c) (t := t)
      (f := f t) (g := f' t) (h := d' t) (β₁ := β₁) (β₂ := β₂) (β₃ := β₃) (φ := Φ t)
      (φ₁ := Φ₁ t) (θ₁ := Θ₁ t)
    rw [hgt]
    obtain ⟨hs0, hs1⟩ := H.epsN_sub_bounds ht
    obtain ⟨hδ0, hδ1⟩ := H.del_bounds
    have hd'1 : |d' t| ≤ 1 := by
      have : K * ε / Z ≤ 1 := by
        rw [div_le_one hZ0]
        have := mul_le_mul_of_nonneg_left hZ3 hKε0
        nlinarith
      linarith
    have hh₂ := H.c1_h2 (hb1 t ht) hb2 hb3 hfpos hf4 hf'2 hd'1
    exact c1_forcingD hZ hK13 hρ0 hP2 hM hs0 hs1 hδ0 hδ1 hh₂ hΦt hΦ₁t
  -- the coefficient of `Υ'`
  have he : ∀ t ∈ Icc (-Z) Z, |e t| ≤ 6 / 5 * ρ := by
    intro t ht
    obtain ⟨h1, h2⟩ := H.eps1_bounds ht
    rw [abs_of_nonneg h1]; exact h2
  have hρZ : ρ * Z ≤ ε / 10 := by
    have := mul_le_mul_of_nonneg_left hZ (mul_nonneg hρ0.le hZ0.le)
    have e1 : ρ * Z * Z = ρ * Z ^ 2 := by ring
    linarith
  have hε1 : ε ≤ 1 / 65000 := by
    have h1 := mul_le_mul_of_nonneg_left hZ3 hKε0
    have h2 := mul_le_mul_of_nonneg_right hK13 hε0.le
    nlinarith
  have he₀ : 6 / 5 * ρ * (2 * Z) ≤ 1 / 2 := by nlinarith
  have hθ : (4 * Z + 1) * (2 * Z * (240 * K * ε * Z) + 16 * Z ^ 3 * 3 * (3 * ρ)) ≤ 1 / 2 := by
    have h1 : 16 * Z ^ 3 * 3 * (3 * ρ) ≤ 12 * K * ε * Z ^ 2 := by
      have e1 : 16 * Z ^ 3 * 3 * (3 * ρ) = 144 * Z * (ρ * Z ^ 2) := by ring
      rw [e1, hρε]
      have h2 := mul_le_mul_of_nonneg_right hK13 (mul_nonneg hε0.le hZ0.le)
      have h3 := mul_le_mul_of_nonneg_left hZ (mul_nonneg hKε0 hZ0.le)
      nlinarith
    have h2 : 2 * Z * (240 * K * ε * Z) + 16 * Z ^ 3 * 3 * (3 * ρ) ≤ 492 * (K * ε * Z ^ 2) := by
      nlinarith
    have h3 : (4 * Z + 1) * (2 * Z * (240 * K * ε * Z) + 16 * Z ^ 3 * 3 * (3 * ρ)) ≤
        (41 / 10 * Z) * (492 * (K * ε * Z ^ 2)) :=
      mul_le_mul (by linarith) h2 (by positivity) (by positivity)
    have e1 : (41 / 10 * Z) * (492 * (K * ε * Z ^ 2)) = 41 / 10 * 492 * (K * ε * Z ^ 3) := by ring
    nlinarith
  have habs := c1_absorb (Ψ := Ψ) (Ψ₁ := Ψ₁) (Υ := Υ) (Υ₁ := Θ₁) (W := W) (W₁ := W₁) (Q := Q)
    (H := Hf) (e := e) (g := g) (B₀ := 500 * K * ε * Z ^ 2) (B₁ := 240 * K * ε * Z) (B₂ := 3)
    (G₀ := 2 * K * ρ * Z) (G₁ := 3 * ρ) (e₀ := 6 / 5 * ρ) hZ0 hWpos hWd hW₁d hWanti hW₁b
    hΨd hΨ₁d hΨZ hΥd hΥ₁d hΥZ he he₀ (by positivity) (by positivity) (by norm_num)
    (by positivity) (by positivity) hHb hgb hθ
  -- the edge bounds
  have hZmem : Z ∈ Icc (-Z) Z := ⟨by linarith, le_rfl⟩
  have hWZ0 : 0 < W Z := hWpos Z hZmem
  have hb₁' : |Ψ₁ Z| / W Z ≤ 4 * K * ρ * Z := by
    rw [div_le_iff₀ hWZ0]; exact hb₁
  set Mb := 2 * (4 * Z + 1) * (|Ψ₁ Z| / W Z + 2 * Z * (500 * K * ε * Z ^ 2) +
    8 * Z ^ 2 * 3 * |Θ₁ Z| + 16 * Z ^ 3 * 3 * (2 * K * ρ * Z)) with hMb
  have hMb' : Mb ≤ 10000 * K * ε * Z ^ 4 := by
    have e2 : 8 * Z ^ 2 * 3 * (K * ρ) = 24 * (K * ε) := by rw [← hρε]; ring
    have e3 : 16 * Z ^ 3 * 3 * (2 * K * ρ * Z) = 96 * (K * ε * Z ^ 2) := by rw [← hρε]; ring
    have k1 : 4 * K * ρ * Z ≤ K * ε / 2 := by
      have := mul_le_mul_of_nonneg_left hρZ hK0
      nlinarith
    have k2 : 8 * Z ^ 2 * 3 * |Θ₁ Z| ≤ 24 * (K * ε) := by
      rw [← e2]; exact mul_le_mul_of_nonneg_left hb₂ (by positivity)
    have k4 : K * ε ≤ K * ε * Z ^ 3 / 1000 := by
      have := mul_le_mul_of_nonneg_left hZ3 hKε0
      linarith
    have k5 : K * ε * Z ^ 2 ≤ K * ε * Z ^ 3 / 10 := by
      have := mul_le_mul_of_nonneg_left hZ (mul_nonneg hKε0 (by positivity : (0 : ℝ) ≤ Z ^ 2))
      have e1 : K * ε * Z ^ 2 * Z = K * ε * Z ^ 3 := by ring
      linarith
    have e4 : 2 * Z * (500 * K * ε * Z ^ 2) = 1000 * (K * ε * Z ^ 3) := by ring
    have h1 : |Ψ₁ Z| / W Z + 2 * Z * (500 * K * ε * Z ^ 2) + 8 * Z ^ 2 * 3 * |Θ₁ Z| +
        16 * Z ^ 3 * 3 * (2 * K * ρ * Z) ≤ 1012 * (K * ε * Z ^ 3) := by
      rw [e4, e3]; linarith
    have h2 : 2 * (4 * Z + 1) ≤ 41 / 5 * Z := by linarith
    have h3 : 0 ≤ |Ψ₁ Z| / W Z + 2 * Z * (500 * K * ε * Z ^ 2) + 8 * Z ^ 2 * 3 * |Θ₁ Z| +
        16 * Z ^ 3 * 3 * (2 * K * ρ * Z) := by
      have := div_nonneg (abs_nonneg (Ψ₁ Z)) hWZ0.le
      positivity
    have h4 : Mb ≤ 41 / 5 * Z * (1012 * (K * ε * Z ^ 3)) :=
      mul_le_mul h2 h1 h3 (by positivity)
    have e5 : 41 / 5 * Z * (1012 * (K * ε * Z ^ 3)) = 41 / 5 * 1012 * (K * ε * Z ^ 4) := by ring
    have h5 : 0 ≤ K * ε * Z ^ 4 := by positivity
    have e6 : 10000 * K * ε * Z ^ 4 = 10000 * (K * ε * Z ^ 4) := by ring
    linarith
  have hG : (2 * K * ρ * Z + 3 * ρ * Mb) * (2 * Z) ≤ 4 * (K * ε) + 12 * ε := by
    have h1 : 2 * K * ρ * Z * (2 * Z) = 4 * (K * ε) := by rw [← hρε]; ring
    have h3 : 3 * ρ * Mb * (2 * Z) ≤ 3 * ρ * (10000 * K * ε * Z ^ 4) * (2 * Z) := by
      have := mul_le_mul_of_nonneg_left hMb' (by positivity : (0 : ℝ) ≤ 3 * ρ * (2 * Z))
      nlinarith
    have e1 : 3 * ρ * (10000 * K * ε * Z ^ 4) * (2 * Z) = 60000 * (K * ε * Z ^ 3) * ε := by
      rw [← hρε]; ring
    have h4 : 60000 * (K * ε * Z ^ 3) * ε ≤ 12 * ε := by
      have := mul_le_mul_of_nonneg_right hεZ3 hε0.le
      nlinarith
    have e2 : (2 * K * ρ * Z + 3 * ρ * Mb) * (2 * Z) = 2 * K * ρ * Z * (2 * Z) +
        3 * ρ * Mb * (2 * Z) := by ring
    linarith
  have h12 : 12 * ε ≤ 12 / 13 * (K * ε) := by
    have := mul_le_mul_of_nonneg_right hK13 hε0.le
    linarith
  intro η hη
  obtain ⟨c1, c2, c3⟩ := habs η hη
  have hWη := hWpos η hη
  have hb₂' : K * ρ ≤ K * ε / 100 := by
    have h1 : ρ * 100 ≤ ε := by rw [← hρε]; exact mul_le_mul_of_nonneg_left hZ2 hρ0.le
    have := mul_le_mul_of_nonneg_left h1 hK0
    linarith
  have hin : |Θ₁ Z| + (2 * K * ρ * Z + 3 * ρ * Mb) * (2 * Z) ≤ 5 * (K * ε) - K * ε / 20 := by
    linarith
  refine ⟨c1.trans (mul_le_mul_of_nonneg_right hMb' hWη.le), ?_, ?_⟩
  · have h2 : 4 * Z * (|Θ₁ Z| + (2 * K * ρ * Z + 3 * ρ * Mb) * (2 * Z)) ≤
        4 * Z * (5 * (K * ε) - K * ε / 20) :=
      mul_le_mul_of_nonneg_left hin (by positivity)
    have e1 : 4 * Z * (5 * (K * ε) - K * ε / 20) = 99 / 5 * (K * ε * Z) := by ring
    have h3 : 0 ≤ K * ε * Z := by positivity
    have e2 : 20 * K * ε * Z = 20 * (K * ε * Z) := by ring
    have : |Θ η - 2 * (lam' / lam)| = |Υ η| := rfl
    linarith
  · have h2 : 2 * (|Θ₁ Z| + (2 * K * ρ * Z + 3 * ρ * Mb) * (2 * Z)) ≤
        2 * (5 * (K * ε) - K * ε / 20) := mul_le_mul_of_nonneg_left hin (by norm_num)
    have e2 : 10 * K * ε = 10 * (K * ε) := by ring
    linarith

end ZoneHyp

/-! ### Lemma `zonev3:C1` for the family -/

/-- **Lemma `zonev3:C1` (first derivatives without an exponential transfer loss), for
`r ∈ {a, λ, s}`.** Let `r ↦ (a, P, μ, λ, s, u₊, p₊)(r)` be zone data in the regime of
`ZoneHyp` near `r₀`, differentiable at `r₀` in a direction with `|a'|, |λ'|, |s'| ≤ 1`,
`μ' = 0` and `|P'| ≤ C₀P` (this covers the partial derivatives `∂_a`, `∂_λ`, `∂_s`), with
`|∂_rκ| ≤ C₀(ZA + a/P)` and `|∂_rp₊| ≤ C₀/P`, where `κ = u₊ - λ√F(A)/A`; and let
`5000(C₀ + 13)εZ³ ≤ 1`. Then the zone solution is differentiable in `r` at every
`η ∈ [-Z, Z]`, and
`|∂_rf - ∂_rF₀| + |∂_rf' - ∂_rF₀'| ≤ 10⁴(C₀ + 13)εZ⁴W`,
`|∂_rd - 2∂_r log λ| ≤ 20(C₀ + 13)εZ`, `|∂_rd'| ≤ 10(C₀ + 13)ε`,
where `F₀(η) = ϑ(λ(η - s))`, `F₀' = λϑ'(λ(η - s))` and `W = |ϑ'(λ(η - s))|`. -/
theorem zone_C1 {ν c Z C₀ r₀ ρ₀ : ℝ} {a P μ lam s u p : ℝ → ℝ}
    {a' P' lam' s' κ' p' : ℝ} {f f₁ d d₁ : ℝ → ℝ → ℝ} (hρ₀ : 0 < ρ₀)
    (hH : ∀ r ∈ ball r₀ ρ₀, ZoneHyp ν (a r) (P r) (μ r) c Z (s r) (lam r) C₀ (u r) (p r))
    (hsol : ∀ r ∈ ball r₀ ρ₀, ZoneSol ν (a r) (P r) (μ r) c (Icc (-Z) Z) (fun η => f η r)
      (fun η => f₁ η r) (fun η => d η r) (fun η => d₁ η r))
    (hf0 : ∀ r ∈ ball r₀ ρ₀, f Z r = zA (lam r) Z (s r))
    (hf₁0 : ∀ r ∈ ball r₀ ρ₀, f₁ Z r = -(u r * zA (lam r) Z (s r)))
    (hd0 : ∀ r ∈ ball r₀ ρ₀, d Z r = 2 * log (lam r))
    (hd₁0 : ∀ r ∈ ball r₀ ρ₀, d₁ Z r = p r - u r * zA (lam r) Z (s r))
    (hsm : 5000 * (C₀ + 13) * zEps (a r₀) (P r₀) Z * Z ^ 3 ≤ 1)
    (ha : HasDerivAt a a' r₀) (hP : HasDerivAt P P' r₀) (hμ : HasDerivAt μ 0 r₀)
    (hlam : HasDerivAt lam lam' r₀) (hs : HasDerivAt s s' r₀)
    (hκ : HasDerivAt (fun r => u r - lam r * √(innerF (zA (lam r) Z (s r))) /
      zA (lam r) Z (s r)) κ' r₀)
    (hp : HasDerivAt p p' r₀)
    (ha' : |a'| ≤ 1) (hlam' : |lam'| ≤ 1) (hs' : |s'| ≤ 1) (hP' : |P'| ≤ C₀ * P r₀)
    (hκ' : |κ'| ≤ C₀ * (Z * zA (lam r₀) Z (s r₀) + a r₀ / P r₀)) (hp' : |p'| ≤ C₀ / P r₀) :
    ∀ η ∈ Icc (-Z) Z, ∃ Φ Φ₁ Θ Θ₁ : ℝ,
      HasDerivAt (fun r => f η r) Φ r₀ ∧ HasDerivAt (fun r => f₁ η r) Φ₁ r₀ ∧
      HasDerivAt (fun r => d η r) Θ r₀ ∧ HasDerivAt (fun r => d₁ η r) Θ₁ r₀ ∧
      HasDerivAt (fun r => innerTheta (lam r * (η - s r)))
        (zPhi0 (lam r₀) (s r₀) lam' s' η) r₀ ∧
      HasDerivAt (fun r => lam r * -√(innerF (innerTheta (lam r * (η - s r)))))
        (zPhi01 (lam r₀) (s r₀) lam' s' η) r₀ ∧
      |Φ - zPhi0 (lam r₀) (s r₀) lam' s' η| + |Φ₁ - zPhi01 (lam r₀) (s r₀) lam' s' η| ≤
        10000 * (C₀ + 13) * zEps (a r₀) (P r₀) Z * Z ^ 4 * thw (lam r₀ * (η - s r₀)) ∧
      |Θ - 2 * (lam' / lam r₀)| ≤ 20 * (C₀ + 13) * zEps (a r₀) (P r₀) Z * Z ∧
      |Θ₁| ≤ 10 * (C₀ + 13) * zEps (a r₀) (P r₀) Z := by
  have hr₀ : r₀ ∈ ball r₀ ρ₀ := mem_ball_self hρ₀
  have H₀ := hH r₀ hr₀
  -- the derivative of `u = κ + λ√F(A)/A`
  have hAd : HasDerivAt (fun r => zA (lam r) Z (s r)) (zAD (lam r₀) Z (s r₀) lam' s') r₀ :=
    hasDerivAt_zPhi0_r hlam hs Z
  have hApos : ∀ r, 0 < zA (lam r) Z (s r) := fun r => innerTheta_pos _
  have hFd := (hasDerivAt_innerF (zA (lam r₀) Z (s r₀))).comp r₀ hAd
  have hsqd := hFd.sqrt (innerF_pos (hApos r₀)).ne'
  have hgd := (hlam.mul hsqd).div hAd (hApos r₀).ne'
  obtain ⟨g', hg'⟩ : ∃ g', HasDerivAt (fun r => lam r * √(innerF (zA (lam r) Z (s r))) /
      zA (lam r) Z (s r)) g' r₀ := ⟨_, hgd⟩
  have hu : HasDerivAt u (κ' + g') r₀ := by
    have h := hκ.add hg'
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
    simp
  -- `g'A + gA' = -∂_rF₀'(Z)`
  have hgA : g' * zA (lam r₀) Z (s r₀) + lam r₀ * √(innerF (zA (lam r₀) Z (s r₀))) /
      zA (lam r₀) Z (s r₀) * zAD (lam r₀) Z (s r₀) lam' s' =
      -zPhi01 (lam r₀) (s r₀) lam' s' Z := by
    have h1 := hg'.mul hAd
    have h2 := (hasDerivAt_zPhi01_r hlam hs Z).neg
    have h3 : HasDerivAt (fun r => lam r * √(innerF (zA (lam r) Z (s r))) /
        zA (lam r) Z (s r) * zA (lam r) Z (s r)) (-zPhi01 (lam r₀) (s r₀) lam' s' Z) r₀ := by
      refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
      show lam r * √(innerF (zA (lam r) Z (s r))) / zA (lam r) Z (s r) * zA (lam r) Z (s r) =
        -(lam r * -√(innerF (innerTheta (lam r * (Z - s r)))))
      rw [div_mul_cancel₀ _ (hApos r).ne']
      simp [zA]
    exact h1.unique h3
  obtain ⟨Φ, Φ₁, Θ, Θ₁, hder, hvar, hΦZ, hΦ₁Z, hΘZ, hΘ₁Z⟩ :=
    zone_param_deriv hρ₀ hH hsol hf0 hf₁0 hd0 hd₁0 ha hP hμ hlam hs hu hp
  -- the edge bounds
  have hZ := H₀.hZ
  have hZ0 : 0 < Z := H₀.Z_pos
  have hC := H₀.hC₀
  have hP0 := H₀.P_pos
  have hρ0 := H₀.rho_pos
  have hiP := H₀.inv_P_le
  have hZmem : Z ∈ Icc (-Z) Z := ⟨by linarith, le_rfl⟩
  obtain ⟨hsA1, hsA2⟩ := H₀.sqrtF_A
  have hA0 := H₀.A_pos
  have hAZ := H₀.hAZ
  have hκ0 := H₀.kappa_le
  set A₀ := zA (lam r₀) Z (s r₀) with hA₀
  set WZ := √(innerF A₀) with hWZ
  set ρ := a r₀ / P r₀ with hρdef
  have hWZ0 : 0 < WZ := sqrt_pos.mpr (innerF_pos hA0)
  have hWZt : thw (lam r₀ * (Z - s r₀)) = WZ := rfl
  have hZA : Z * A₀ ≤ ρ := by linarith
  have hDZ : |lam' * (Z - s r₀) - lam r₀ * s'| ≤ Z + 3 := by
    have hss := abs_le.mp H₀.hs
    have hl0 := H₀.lam_pos
    have h1 : |Z - s r₀| ≤ Z + 1 := by rw [abs_le]; constructor <;> linarith
    have h2 : |lam' * (Z - s r₀)| ≤ Z + 1 := by
      rw [abs_mul]
      have := mul_le_mul hlam' h1 (abs_nonneg _) (by norm_num)
      linarith
    have h3 : |lam r₀ * s'| ≤ 2 := by
      rw [abs_mul, abs_of_pos hl0]
      have := mul_le_mul H₀.hlam2 hs' (abs_nonneg _) (by norm_num)
      linarith
    have h4 := abs_sub (lam' * (Z - s r₀)) (lam r₀ * s')
    linarith
  have hAD : |zAD (lam r₀) Z (s r₀) lam' s'| ≤ WZ * (Z + 3) := by
    rw [zAD, abs_mul, abs_neg, abs_of_nonneg (sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left hDZ hWZ0.le
  have hΨ₁Z : Φ₁ Z - zPhi01 (lam r₀) (s r₀) lam' s' Z = -(κ' * A₀ + (u r₀ - lam r₀ * WZ / A₀) *
      zAD (lam r₀) Z (s r₀) lam' s') := by
    rw [hΦ₁Z]; linarith [hgA]
  have hb₁ : |Φ₁ Z - zPhi01 (lam r₀) (s r₀) lam' s' Z| ≤
      4 * (C₀ + 13) * ρ * Z * thw (lam r₀ * (Z - s r₀)) := by
    rw [hΨ₁Z, abs_neg, hWZt]
    have h1 : |κ'| ≤ 2 * C₀ * ρ := by
      have : C₀ * (Z * A₀ + ρ) ≤ C₀ * (ρ + ρ) := mul_le_mul_of_nonneg_left (by linarith) hC
      linarith
    have h2 : |κ' * A₀| ≤ 2 * C₀ * ρ * (5 / 2 * WZ) := by
      rw [abs_mul, abs_of_pos hA0]
      exact mul_le_mul h1 (by linarith) hA0.le (by positivity)
    have h3 : |(u r₀ - lam r₀ * WZ / A₀) * zAD (lam r₀) Z (s r₀) lam' s'| ≤
        2 * C₀ * ρ * (WZ * (Z + 3)) := by
      rw [abs_mul]
      exact mul_le_mul hκ0 hAD (abs_nonneg _) (by positivity)
    have h4 := abs_add_le (κ' * A₀) ((u r₀ - lam r₀ * WZ / A₀) * zAD (lam r₀) Z (s r₀) lam' s')
    have h5 : 2 * C₀ * ρ * (5 / 2 * WZ) + 2 * C₀ * ρ * (WZ * (Z + 3)) ≤
        4 * (C₀ + 13) * ρ * Z * WZ := by
      have e : 2 * C₀ * ρ * (5 / 2 * WZ) + 2 * C₀ * ρ * (WZ * (Z + 3)) =
          C₀ * ρ * WZ * (2 * Z + 11) := by ring
      rw [e]
      have h6 : 0 ≤ C₀ * ρ * WZ := by positivity
      have h7 : C₀ * ρ * WZ * (2 * Z + 11) ≤ C₀ * ρ * WZ * (4 * Z) :=
        mul_le_mul_of_nonneg_left (by linarith) h6
      have h8 : 0 ≤ 13 * ρ * WZ * (4 * Z) := by positivity
      nlinarith
    linarith
  have hb₂ : |Θ₁ Z| ≤ (C₀ + 13) * ρ := by
    have e : Θ₁ Z = p' + (Φ₁ Z - zPhi01 (lam r₀) (s r₀) lam' s' Z) +
        zPhi01 (lam r₀) (s r₀) lam' s' Z := by rw [hΘ₁Z, hΦ₁Z]; ring
    rw [e]
    have h2 := (H₀.zPhi_bounds hlam' hs' hZmem).2
    rw [hWZt] at h2 hb₁
    have hZW : Z * WZ ≤ ρ := by
      have := mul_le_mul_of_nonneg_left hsA2 hZ0.le
      linarith
    have hKρ : (C₀ + 13) * ρ ≤ 1 / 1000 := by
      have h3 := H₀.C₀rho_small
      linarith
    have h3 : 4 * (C₀ + 13) * ρ * Z * WZ ≤ ρ / 250 := by
      have e2 : 4 * (C₀ + 13) * ρ * Z * WZ = 4 * ((C₀ + 13) * ρ) * (Z * WZ) := by ring
      rw [e2]
      have := mul_le_mul hKρ hZW (by positivity) (by norm_num)
      linarith
    have h4 : |p'| ≤ C₀ * ρ := by
      have e3 : C₀ / P r₀ = C₀ * (1 / P r₀) := by ring
      rw [e3] at hp'
      exact hp'.trans (mul_le_mul_of_nonneg_left hiP hC)
    have h5 := abs_add_le (p' + (Φ₁ Z - zPhi01 (lam r₀) (s r₀) lam' s' Z))
      (zPhi01 (lam r₀) (s r₀) lam' s' Z)
    have h6 := abs_add_le p' (Φ₁ Z - zPhi01 (lam r₀) (s r₀) lam' s' Z)
    linarith
  have hbb := fun t (ht : t ∈ Icc (-Z) Z) => H₀.zParD_bounds ha' hP' ht
  have hcore := H₀.c1_core hsm (hsol r₀ hr₀) (hf0 r₀ hr₀) (hf₁0 r₀ hr₀) (hd0 r₀ hr₀)
    (hd₁0 r₀ hr₀) hlam' hs' (fun t ht => (hbb t ht).1) (hbb Z hZmem).2.1 (hbb Z hZmem).2.2
    hvar (by rw [hΦZ]; rfl) hΘZ hb₁ hb₂
  intro η hη
  obtain ⟨hd1, hd2, hd3, hd4⟩ := hder η hη
  exact ⟨Φ η, Φ₁ η, Θ η, Θ₁ η, hd1, hd2, hd3, hd4, hasDerivAt_zPhi0_r hlam hs η,
    hasDerivAt_zPhi01_r hlam hs η, hcore η hη⟩

/-! ### The derivative in `μ` -/

/-- The forcing of the `Ψ` equation in the `μ` direction (`∂_μF₀ = 0`). -/
lemma zVarF_split_mu {ν a P μ c t f g d β₃ φ φ₁ θ lam s : ℝ} :
    zVarF ν a P μ c t f g d 0 0 β₃ φ φ₁ θ -
      lam ^ 2 * exp (-innerTheta (lam * (t - s))) * (1 - innerTheta (lam * (t - s))) / 2 * φ =
      (exp (d - f) / 2 * (1 - f) - lam ^ 2 * exp (-innerTheta (lam * (t - s))) / 2 *
        (1 - innerTheta (lam * (t - s)))) * φ + exp (d - f) / 2 * f * θ +
      (zEpsN ν a P c t * φ₁ - zDel ν μ P * φ + ((0 + 0 * (t - c)) / ν * g - β₃ / ν * f)) := by
  simp only [zVarF]
  ring

/-- The forcing of the `Ψ` equation in the `μ` direction: `|H| ≤ (80Z/P² + 240KεZM + 3|Θ|)W`. -/
lemma c1_forcingF_mu {K ε ρ Z M W P X1 qf εN δ h₁ Φ Φ₁ Υ : ℝ} (hZ : 10 ≤ Z) (hK : 13 ≤ K)
    (hε : 0 < ε) (hρ : 0 < ρ) (hρε : ρ * Z ^ 2 = ε) (hP2 : 2 / P ^ 2 ≤ ρ / 50) (hM : 0 ≤ M)
    (hW : 0 < W) (h1 : |X1| ≤ 232 * K * ε * Z) (h3 : 0 ≤ qf) (h3' : qf ≤ 3 * W)
    (h5 : 0 ≤ εN) (h5' : εN ≤ 3 * ρ) (h6 : 0 ≤ δ) (h6' : δ ≤ 2 / P ^ 2)
    (h7 : |h₁| ≤ 80 * Z / P ^ 2 * W) (hΦ : |Φ| ≤ M * W) (hΦ₁ : |Φ₁| ≤ M * W) :
    |X1 * Φ + qf * Υ + (εN * Φ₁ - δ * Φ + h₁)| ≤
      (80 * Z / P ^ 2 + 240 * K * ε * Z * M + 3 * |Υ|) * W := by
  have hK0 : 0 ≤ K := by linarith
  have hKε : 0 ≤ K * ε := mul_nonneg hK0 hε.le
  have hKεZ : 0 ≤ K * ε * Z := mul_nonneg hKε (by linarith)
  have hMW : 0 ≤ M * W := mul_nonneg hM hW.le
  have T1 : |X1 * Φ| ≤ 232 * K * ε * Z * (M * W) := by
    rw [abs_mul]; exact mul_le_mul h1 hΦ (abs_nonneg _) (by linarith)
  have T3 : |qf * Υ| ≤ 3 * W * |Υ| := by
    rw [abs_mul, abs_of_nonneg h3]; exact mul_le_mul_of_nonneg_right h3' (abs_nonneg _)
  have T4 : |εN * Φ₁| ≤ 3 * ρ * (M * W) := by
    rw [abs_mul, abs_of_nonneg h5]; exact mul_le_mul h5' hΦ₁ (abs_nonneg _) (by linarith)
  have T5 : |δ * Φ| ≤ ρ / 50 * (M * W) := by
    rw [abs_mul, abs_of_nonneg h6]
    exact mul_le_mul (h6'.trans hP2) hΦ (abs_nonneg _) (by linarith)
  have hA := abs_add_le (X1 * Φ + qf * Υ) (εN * Φ₁ - δ * Φ + h₁)
  have hB := abs_add_le (X1 * Φ) (qf * Υ)
  have hC := abs_add_le (εN * Φ₁ - δ * Φ) h₁
  have hD := abs_sub (εN * Φ₁) (δ * Φ)
  have hZ2 : 100 ≤ Z ^ 2 := by nlinarith
  have hρ1 : ρ * 100 ≤ ε := by rw [← hρε]; exact mul_le_mul_of_nonneg_left hZ2 hρ.le
  have k6 : (3 * ρ + ρ / 50) * (M * W) ≤ 8 * (K * ε * Z) * (M * W) := by
    apply mul_le_mul_of_nonneg_right _ hMW
    have h1 : ε ≤ K * ε * Z / 130 := by
      have := mul_le_mul hK hZ (by norm_num) hK0
      have := mul_le_mul_of_nonneg_left this hε.le
      linarith
    linarith
  have e : (80 * Z / P ^ 2 + 240 * K * ε * Z * M + 3 * |Υ|) * W =
      80 * Z / P ^ 2 * W + 240 * (K * ε * Z) * (M * W) + 3 * W * |Υ| := by ring
  rw [e]
  have e2 : 232 * K * ε * Z * (M * W) = 232 * (K * ε * Z) * (M * W) := by ring
  have k7 : 0 ≤ (K * ε * Z) * (M * W) := mul_nonneg hKεZ hMW
  nlinarith

namespace ZoneHyp

variable {ν a P μ c Z s lam C₀ u p : ℝ}

set_option maxHeartbeats 2000000 in
/-- **The estimates of Lemma `zonev3:C1` in the `μ` direction, at fixed parameters.** -/
theorem c1_core_mu (H : ZoneHyp ν a P μ c Z s lam C₀ u p)
    (hsm : 5000 * (C₀ + 13) * zEps a P Z * Z ^ 3 ≤ 1) {f f' d d' : ℝ → ℝ}
    (hsol : ZoneSol ν a P μ c (Icc (-Z) Z) f f' d d')
    (hf0 : f Z = zA lam Z s) (hf'0 : f' Z = -(u * zA lam Z s)) (hd0 : d Z = 2 * log lam)
    (hd'0 : d' Z = p - u * zA lam Z s) {β₃ : ℝ} (hb3 : |β₃| ≤ 2 / P ^ 2)
    {Φ Φ₁ Θ Θ₁ : ℝ → ℝ}
    (hvar : ∀ η ∈ Icc (-Z) Z, HasDerivAt Φ (Φ₁ η) η ∧
      HasDerivAt Φ₁ (zVarF ν a P μ c η (f η) (f' η) (d η) 0 0 β₃ (Φ η) (Φ₁ η) (Θ η)) η ∧
      HasDerivAt Θ (Θ₁ η) η ∧
      HasDerivAt Θ₁ (zVarD ν a P μ c η (f η) (f' η) (d' η) 0 0 β₃ (Φ η) (Φ₁ η) (Θ₁ η)) η)
    (hΦZ : Φ Z = 0) (hΘZ : Θ Z = 0)
    (hb₁ : |Φ₁ Z| ≤ 3 * C₀ / P * thw (lam * (Z - s))) (hb₂ : |Θ₁ Z| ≤ 2 * C₀ / P) :
    ∀ η ∈ Icc (-Z) Z,
      |Φ η| + |Φ₁ η| ≤ 1000 * (C₀ + 13) * Z ^ 4 / P * thw (lam * (η - s)) ∧
      |Θ η| ≤ (C₀ + 13) * Z ^ 4 / P ∧ |Θ₁ η| ≤ (C₀ + 13) * Z ^ 4 / P := by
  have hpt := H.c1_pointwise hsm hsol hf0 hf'0 hd0 hd'0
  -- constants
  have hZ := H.hZ
  have hZ0 : 0 < Z := H.Z_pos
  have hC := H.hC₀
  have hP0 := H.P_pos
  have hPge := H.P_ge
  have hρ0 := H.rho_pos
  have hiP := H.inv_P_le
  have hZP := H.Z_div_P
  have hε0 := H.eps_pos
  have hεeq := H.eps_eq
  have hl0 := H.lam_pos
  set K := C₀ + 13 with hK
  set ε := zEps a P Z with hεdef
  set ρ := a / P with hρdef
  have hK13 : 13 ≤ K := by linarith
  have hK0 : 0 ≤ K := by linarith
  have hKε0 : 0 ≤ K * ε := mul_nonneg hK0 hε0.le
  have hZ2 : 100 ≤ Z ^ 2 := by nlinarith
  have hZ3 : 1000 ≤ Z ^ 3 := by nlinarith
  have hεZ3 : K * ε * Z ^ 3 ≤ 1 / 5000 := by linarith
  have hρε : ρ * Z ^ 2 = ε := by rw [hεeq]
  have hP2 : 2 / P ^ 2 ≤ ρ / 50 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h2 := mul_le_mul_of_nonneg_right hiP hP0.le
    have h3 : 100 * P ≤ P ^ 2 := by nlinarith
    have h4 := mul_le_mul_of_nonneg_left h3 hρ0.le
    have h1 : 1 / P * P = 1 := by field_simp
    nlinarith
  have hiP2 : 0 ≤ 1 / P := by positivity
  -- the profile weight
  set W : ℝ → ℝ := fun t => thw (lam * (t - s)) with hWdef
  set W₁ : ℝ → ℝ := fun t => -th2 (lam * (t - s)) * lam with hW₁def
  set Q : ℝ → ℝ := fun t => lam ^ 2 * exp (-innerTheta (lam * (t - s))) *
    (1 - innerTheta (lam * (t - s))) / 2 with hQdef
  set Hf : ℝ → ℝ := fun t => zVarF ν a P μ c t (f t) (f' t) (d t) 0 0 β₃ (Φ t) (Φ₁ t) (Θ t) -
    Q t * Φ t with hHdef
  set e : ℝ → ℝ := fun t => zEps1 a P c t with hedef
  set g : ℝ → ℝ := fun t => zVarD ν a P μ c t (f t) (f' t) (d' t) 0 0 β₃ (Φ t) (Φ₁ t) (Θ₁ t) -
    e t * Θ₁ t with hgdef
  have hWpos : ∀ t ∈ Icc (-Z) Z, 0 < W t := fun t _ => thw_pos _
  have hW1 : ∀ t, W t ≤ 1 := fun t => thw_le_one _
  have hWd : ∀ t ∈ Icc (-Z) Z, HasDerivAt W (W₁ t) t := fun t _ => hasDerivAt_zW _ _ t
  have hW₁d : ∀ t ∈ Icc (-Z) Z, HasDerivAt W₁ (Q t * W t) t := fun t _ => hasDerivAt_zW1 _ _ t
  have hWanti : ∀ t ∈ Icc (-Z) Z, ∀ v ∈ Icc t Z, W v ≤ W t := fun t _ v hv =>
    thw_anti (mul_le_mul_of_nonneg_left (by linarith [hv.1]) hl0.le)
  have hW₁b : ∀ t ∈ Icc (-Z) Z, |W₁ t| ≤ W t := by
    intro t _
    have h1 := th2_le (lam * (t - s))
    have h0 := (th2_pos (lam * (t - s))).le
    have hs2 : (11 / 10 : ℝ) ≤ √2 := by
      rw [show (11 / 10 : ℝ) = √((11 / 10) ^ 2) by rw [sqrt_sq]; norm_num]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hW0 := thw_pos (lam * (t - s))
    simp only [hW₁def, hWdef]
    rw [abs_mul, abs_neg, abs_of_nonneg h0, abs_of_pos hl0]
    have h2 : th2 (lam * (t - s)) * √2 ≤ thw (lam * (t - s)) := by
      rwa [le_div_iff₀ (by positivity)] at h1
    have h3 := mul_le_mul_of_nonneg_left H.hlam2 h0
    have h4 := mul_le_mul_of_nonneg_left hs2 h0
    linarith
  have hΨd : ∀ t ∈ Icc (-Z) Z, HasDerivAt Φ (Φ₁ t) t := fun t ht => (hvar t ht).1
  have hΨ₁d : ∀ t ∈ Icc (-Z) Z, HasDerivAt Φ₁ (Q t * Φ t + Hf t) t := by
    intro t ht
    refine (hvar t ht).2.1.congr_deriv ?_
    simp only [hHdef]
    ring
  have hΥd : ∀ t ∈ Icc (-Z) Z, HasDerivAt Θ (Θ₁ t) t := fun t ht => (hvar t ht).2.2.1
  have hΥ₁d : ∀ t ∈ Icc (-Z) Z, HasDerivAt Θ₁ (e t * Θ₁ t + g t) t := by
    intro t ht
    refine (hvar t ht).2.2.2.congr_deriv ?_
    simp only [hgdef]
    ring
  have hb3' : |β₃ / ν| ≤ 4 / P ^ 2 := by
    rw [abs_div, abs_of_pos H.nu_pos, div_le_iff₀ H.nu_pos]
    have h0 : 0 ≤ 1 / P ^ 2 := by positivity
    have e1 : 4 / P ^ 2 * ν = 2 / P ^ 2 + 4 * (1 / P ^ 2) * (ν - 1 / 2) := by ring
    rw [e1]
    have : 0 ≤ 4 * (1 / P ^ 2) * (ν - 1 / 2) := mul_nonneg (by positivity) (by linarith [H.hν1])
    linarith
  -- the forcing of the `Φ` equation
  have hHb : ∀ M, 0 ≤ M → (∀ t ∈ Icc (-Z) Z, |Φ t| + |Φ₁ t| ≤ M * W t) →
      ∀ t ∈ Icc (-Z) Z, |Hf t| ≤ (80 * Z / P ^ 2 + 240 * K * ε * Z * M + 3 * |Θ t|) * W t := by
    intro M hM hMb t ht
    obtain ⟨hfpos, hf4, hf'W, hfW, hf'2, hdK, hd'K, hd1, hq1, hq2, hq3⟩ := hpt t ht
    have hWt := hWpos t ht
    have hΦt : |Φ t| ≤ M * W t := by linarith [abs_nonneg (Φ₁ t), hMb t ht]
    have hΦ₁t : |Φ₁ t| ≤ M * W t := by linarith [abs_nonneg (Φ t), hMb t ht]
    have hsplit : Hf t = _ := zVarF_split_mu (ν := ν) (a := a) (P := P) (μ := μ) (c := c)
      (t := t) (f := f t) (g := f' t) (d := d t) (β₃ := β₃) (φ := Φ t) (φ₁ := Φ₁ t) (θ := Θ t)
      (lam := lam) (s := s)
    rw [hsplit]
    obtain ⟨hN0, hN1⟩ := H.epsN_bounds ht
    obtain ⟨hδ0, hδ1⟩ := H.del_bounds
    have hh₁ : |(0 + 0 * (t - c)) / ν * f' t - β₃ / ν * f t| ≤ 80 * Z / P ^ 2 * W t := by
      have e1 : (0 + 0 * (t - c)) / ν * f' t - β₃ / ν * f t = -(β₃ / ν * f t) := by ring
      rw [e1, abs_neg, abs_mul, abs_of_pos hfpos]
      have := mul_le_mul hb3' hfW hfpos.le (by positivity)
      have e2 : 4 / P ^ 2 * (20 * Z * W t) = 80 * Z / P ^ 2 * W t := by ring
      linarith
    exact c1_forcingF_mu hZ hK13 hε0 hρ0 hρε hP2 hM hWt hq1 (by positivity) hq3 hN0 hN1
      hδ0 hδ1 hh₁ hΦt hΦ₁t
  -- the forcing of the `Θ` equation
  have hgb : ∀ M, 0 ≤ M → (∀ t ∈ Icc (-Z) Z, |Φ t| + |Φ₁ t| ≤ M * W t) →
      ∀ t ∈ Icc (-Z) Z, |g t| ≤ 20 * Z / P ^ 2 + 3 * ρ * M := by
    intro M hM hMb t ht
    obtain ⟨hfpos, hf4, hf'W, hfW, hf'2, hdK, hd'K, hd1, hq1, hq2, hq3⟩ := hpt t ht
    have hWt := hWpos t ht
    have hMW : M * W t ≤ M := by
      have := mul_le_mul_of_nonneg_left (hW1 t) hM
      linarith
    have hΦt : |Φ t| ≤ M := by linarith [abs_nonneg (Φ₁ t), hMb t ht]
    have hΦ₁t : |Φ₁ t| ≤ M := by linarith [abs_nonneg (Φ t), hMb t ht]
    have hgt : g t = _ := zVarD_split (ν := ν) (a := a) (P := P) (μ := μ) (c := c) (t := t)
      (f := f t) (g := f' t) (h := d' t) (β₁ := 0) (β₂ := 0) (β₃ := β₃) (φ := Φ t)
      (φ₁ := Φ₁ t) (θ₁ := Θ₁ t)
    rw [hgt]
    obtain ⟨hs0, hs1⟩ := H.epsN_sub_bounds ht
    obtain ⟨hδ0, hδ1⟩ := H.del_bounds
    have hh₂ : |(0 + 0 * (t - c)) * d' t + ((0 + 0 * (t - c)) / ν - (0 + 0 * (t - c))) * f' t -
        β₃ / ν * f t + 2 * 0| ≤ 20 * Z / P ^ 2 := by
      have e1 : (0 + 0 * (t - c)) * d' t + ((0 + 0 * (t - c)) / ν - (0 + 0 * (t - c))) * f' t -
          β₃ / ν * f t + 2 * 0 = -(β₃ / ν * f t) := by ring
      rw [e1, abs_neg, abs_mul, abs_of_pos hfpos]
      have := mul_le_mul hb3' hf4 hfpos.le (by positivity)
      have e2 : 4 / P ^ 2 * (1 + 4 * Z) ≤ 20 * Z / P ^ 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
        linarith
      linarith
    have T1 : |(zEpsN ν a P c t - zEps1 a P c t) * Φ₁ t| ≤ 2 * ρ * M := by
      rw [abs_mul, abs_of_nonneg hs0]; exact mul_le_mul hs1 hΦ₁t (abs_nonneg _) (by positivity)
    have T2 : |zDel ν μ P * Φ t| ≤ ρ / 50 * M := by
      rw [abs_mul, abs_of_nonneg hδ0]
      exact mul_le_mul (hδ1.trans hP2) hΦt (abs_nonneg _) (by positivity)
    have hA := abs_add_le ((zEpsN ν a P c t - zEps1 a P c t) * Φ₁ t - zDel ν μ P * Φ t)
      ((0 + 0 * (t - c)) * d' t + ((0 + 0 * (t - c)) / ν - (0 + 0 * (t - c))) * f' t -
        β₃ / ν * f t + 2 * 0)
    have hB := abs_sub ((zEpsN ν a P c t - zEps1 a P c t) * Φ₁ t) (zDel ν μ P * Φ t)
    have k : 2 * ρ * M + ρ / 50 * M ≤ 3 * ρ * M := by nlinarith
    linarith
  -- the coefficient of `Θ'`
  have he : ∀ t ∈ Icc (-Z) Z, |e t| ≤ 6 / 5 * ρ := by
    intro t ht
    obtain ⟨h1, h2⟩ := H.eps1_bounds ht
    rw [abs_of_nonneg h1]; exact h2
  have hρZ : ρ * Z ≤ ε / 10 := by
    have := mul_le_mul_of_nonneg_left hZ (mul_nonneg hρ0.le hZ0.le)
    have e1 : ρ * Z * Z = ρ * Z ^ 2 := by ring
    linarith
  have hε1 : ε ≤ 1 / 65000 := by
    have h1 := mul_le_mul_of_nonneg_left hZ3 hKε0
    have h2 := mul_le_mul_of_nonneg_right hK13 hε0.le
    nlinarith
  have he₀ : 6 / 5 * ρ * (2 * Z) ≤ 1 / 2 := by nlinarith
  have hθ : (4 * Z + 1) * (2 * Z * (240 * K * ε * Z) + 16 * Z ^ 3 * 3 * (3 * ρ)) ≤ 1 / 2 := by
    have h1 : 16 * Z ^ 3 * 3 * (3 * ρ) ≤ 12 * K * ε * Z ^ 2 := by
      have e1 : 16 * Z ^ 3 * 3 * (3 * ρ) = 144 * Z * (ρ * Z ^ 2) := by ring
      rw [e1, hρε]
      have h2 := mul_le_mul_of_nonneg_right hK13 (mul_nonneg hε0.le hZ0.le)
      have h3 := mul_le_mul_of_nonneg_left hZ (mul_nonneg hKε0 hZ0.le)
      nlinarith
    have h2 : 2 * Z * (240 * K * ε * Z) + 16 * Z ^ 3 * 3 * (3 * ρ) ≤ 492 * (K * ε * Z ^ 2) := by
      nlinarith
    have h3 : (4 * Z + 1) * (2 * Z * (240 * K * ε * Z) + 16 * Z ^ 3 * 3 * (3 * ρ)) ≤
        (41 / 10 * Z) * (492 * (K * ε * Z ^ 2)) :=
      mul_le_mul (by linarith) h2 (by positivity) (by positivity)
    have e1 : (41 / 10 * Z) * (492 * (K * ε * Z ^ 2)) = 41 / 10 * 492 * (K * ε * Z ^ 3) := by ring
    nlinarith
  have habs := c1_absorb (Ψ := Φ) (Ψ₁ := Φ₁) (Υ := Θ) (Υ₁ := Θ₁) (W := W) (W₁ := W₁) (Q := Q)
    (H := Hf) (e := e) (g := g) (B₀ := 80 * Z / P ^ 2) (B₁ := 240 * K * ε * Z) (B₂ := 3)
    (G₀ := 20 * Z / P ^ 2) (G₁ := 3 * ρ) (e₀ := 6 / 5 * ρ) hZ0 hWpos hWd hW₁d hWanti hW₁b
    hΨd hΨ₁d hΦZ hΥd hΥ₁d hΘZ he he₀ (by positivity) (by positivity) (by norm_num)
    (by positivity) (by positivity) hHb hgb hθ
  -- the edge bounds and the arithmetic
  have hZmem : Z ∈ Icc (-Z) Z := ⟨by linarith, le_rfl⟩
  have hWZ0 : 0 < W Z := hWpos Z hZmem
  have hb₁' : |Φ₁ Z| / W Z ≤ 3 * C₀ / P := by rw [div_le_iff₀ hWZ0]; exact hb₁
  have hZP1 : Z * (1 / P) ≤ 1 / 10 := by
    have e1 : Z * (1 / P) = Z / P := by ring
    linarith
  set Mb := 2 * (4 * Z + 1) * (|Φ₁ Z| / W Z + 2 * Z * (80 * Z / P ^ 2) +
    8 * Z ^ 2 * 3 * |Θ₁ Z| + 16 * Z ^ 3 * 3 * (20 * Z / P ^ 2)) with hMb
  have hMb' : Mb ≤ 1000 * K * Z ^ 4 / P := by
    have e1 : 2 * Z * (80 * Z / P ^ 2) = 160 * (Z * (1 / P)) * (Z * (1 / P)) := by ring
    have e3 : 16 * Z ^ 3 * 3 * (20 * Z / P ^ 2) = 960 * Z ^ 3 * (Z * (1 / P)) * (1 / P) := by ring
    have k1 : 2 * Z * (80 * Z / P ^ 2) ≤ 16 * Z * (1 / P) := by
      rw [e1]
      have := mul_le_mul_of_nonneg_left hZP1 (by positivity : (0 : ℝ) ≤ 160 * (Z * (1 / P)))
      linarith
    have k2 : 8 * Z ^ 2 * 3 * |Θ₁ Z| ≤ 48 * C₀ * Z ^ 2 * (1 / P) := by
      have := mul_le_mul_of_nonneg_left hb₂ (by positivity : (0 : ℝ) ≤ 8 * Z ^ 2 * 3)
      have e2 : 8 * Z ^ 2 * 3 * (2 * C₀ / P) = 48 * C₀ * Z ^ 2 * (1 / P) := by ring
      linarith
    have k3 : 16 * Z ^ 3 * 3 * (20 * Z / P ^ 2) ≤ 96 * Z ^ 3 * (1 / P) := by
      rw [e3]
      have := mul_le_mul_of_nonneg_left hZP1 (by positivity : (0 : ℝ) ≤ 960 * Z ^ 3)
      have := mul_le_mul_of_nonneg_right this hiP2
      linarith
    have k0 : 3 * C₀ / P = 3 * C₀ * (1 / P) := by ring
    have hsum : |Φ₁ Z| / W Z + 2 * Z * (80 * Z / P ^ 2) + 8 * Z ^ 2 * 3 * |Θ₁ Z| +
        16 * Z ^ 3 * 3 * (20 * Z / P ^ 2) ≤ (3 * C₀ + 16 * Z + 48 * C₀ * Z ^ 2 + 96 * Z ^ 3) *
          (1 / P) := by
      have e4 : (3 * C₀ + 16 * Z + 48 * C₀ * Z ^ 2 + 96 * Z ^ 3) * (1 / P) =
          3 * C₀ * (1 / P) + 16 * Z * (1 / P) + 48 * C₀ * Z ^ 2 * (1 / P) + 96 * Z ^ 3 * (1 / P) :=
        by ring
      linarith
    have hpoly : 2 * (4 * Z + 1) * (3 * C₀ + 16 * Z + 48 * C₀ * Z ^ 2 + 96 * Z ^ 3) ≤
        1000 * K * Z ^ 4 := by
      have hZ4 : 10000 ≤ Z ^ 4 := by nlinarith
      have h1 : C₀ * Z ≤ C₀ * Z ^ 4 / 1000 := by
        have := mul_le_mul_of_nonneg_left hZ3 (mul_nonneg hC hZ0.le)
        have e1 : C₀ * Z * Z ^ 3 = C₀ * Z ^ 4 := by ring
        linarith
      have h2 : C₀ * Z ^ 2 ≤ C₀ * Z ^ 4 / 100 := by
        have := mul_le_mul_of_nonneg_left hZ2 (mul_nonneg hC (by positivity : (0 : ℝ) ≤ Z ^ 2))
        have e1 : C₀ * Z ^ 2 * Z ^ 2 = C₀ * Z ^ 4 := by ring
        linarith
      have h3 : C₀ * Z ^ 3 ≤ C₀ * Z ^ 4 / 10 := by
        have := mul_le_mul_of_nonneg_left hZ (mul_nonneg hC (by positivity : (0 : ℝ) ≤ Z ^ 3))
        have e1 : C₀ * Z ^ 3 * Z = C₀ * Z ^ 4 := by ring
        linarith
      have h4 : C₀ ≤ C₀ * Z ^ 4 / 10000 := by
        have := mul_le_mul_of_nonneg_left hZ4 hC
        linarith
      have h5 : Z ^ 2 ≤ Z ^ 4 / 100 := by
        have := mul_le_mul_of_nonneg_left hZ2 (sq_nonneg Z)
        have e1 : Z ^ 2 * Z ^ 2 = Z ^ 4 := by ring
        linarith
      have h6 : Z ^ 3 ≤ Z ^ 4 / 10 := by
        have := mul_le_mul_of_nonneg_left hZ (by positivity : (0 : ℝ) ≤ Z ^ 3)
        have e1 : Z ^ 3 * Z = Z ^ 4 := by ring
        linarith
      have h7 : Z ≤ Z ^ 4 / 1000 := by
        have := mul_le_mul_of_nonneg_left hZ3 hZ0.le
        have e1 : Z * Z ^ 3 = Z ^ 4 := by ring
        linarith
      have h8 : 0 ≤ C₀ * Z ^ 4 := by positivity
      have h9 : 0 ≤ Z ^ 4 := by positivity
      have e5 : 2 * (4 * Z + 1) * (3 * C₀ + 16 * Z + 48 * C₀ * Z ^ 2 + 96 * Z ^ 3) =
          24 * C₀ * Z + 6 * C₀ + 128 * Z ^ 2 + 32 * Z + 384 * C₀ * Z ^ 3 + 96 * C₀ * Z ^ 2 +
          768 * Z ^ 4 + 192 * Z ^ 3 := by ring
      have e6 : 1000 * K * Z ^ 4 = 1000 * (C₀ * Z ^ 4) + 13000 * Z ^ 4 := by rw [hK]; ring
      rw [e5, e6]
      linarith
    have h0 : 0 ≤ |Φ₁ Z| / W Z + 2 * Z * (80 * Z / P ^ 2) + 8 * Z ^ 2 * 3 * |Θ₁ Z| +
        16 * Z ^ 3 * 3 * (20 * Z / P ^ 2) := by
      have := div_nonneg (abs_nonneg (Φ₁ Z)) hWZ0.le
      positivity
    have hstep : Mb ≤ 2 * (4 * Z + 1) * ((3 * C₀ + 16 * Z + 48 * C₀ * Z ^ 2 + 96 * Z ^ 3) *
        (1 / P)) := mul_le_mul_of_nonneg_left hsum (by positivity)
    have e7 : 2 * (4 * Z + 1) * ((3 * C₀ + 16 * Z + 48 * C₀ * Z ^ 2 + 96 * Z ^ 3) * (1 / P)) =
        2 * (4 * Z + 1) * (3 * C₀ + 16 * Z + 48 * C₀ * Z ^ 2 + 96 * Z ^ 3) * (1 / P) := by ring
    have e8 : 1000 * K * Z ^ 4 / P = 1000 * K * Z ^ 4 * (1 / P) := by ring
    rw [e8]
    have := mul_le_mul_of_nonneg_right hpoly hiP2
    linarith
  have hG : (20 * Z / P ^ 2 + 3 * ρ * Mb) * (2 * Z) ≤ 4 * Z * (1 / P) + 2 * (1 / P) := by
    have h1 : 20 * Z / P ^ 2 * (2 * Z) ≤ 4 * Z * (1 / P) := by
      have e1 : 20 * Z / P ^ 2 * (2 * Z) = 40 * Z * (Z * (1 / P)) * (1 / P) := by ring
      rw [e1]
      have := mul_le_mul_of_nonneg_left hZP1 (by positivity : (0 : ℝ) ≤ 40 * Z)
      have := mul_le_mul_of_nonneg_right this hiP2
      linarith
    have h2 : 3 * ρ * Mb * (2 * Z) ≤ 2 * (1 / P) := by
      have h3 : 3 * ρ * Mb * (2 * Z) ≤ 3 * ρ * (1000 * K * Z ^ 4 / P) * (2 * Z) := by
        have := mul_le_mul_of_nonneg_left hMb' (by positivity : (0 : ℝ) ≤ 3 * ρ * (2 * Z))
        nlinarith
      have e1 : 3 * ρ * (1000 * K * Z ^ 4 / P) * (2 * Z) = 6000 * (K * ε * Z ^ 3) * (1 / P) := by
        rw [← hρε]; ring
      have := mul_le_mul_of_nonneg_right hεZ3 hiP2
      linarith
    have e2 : (20 * Z / P ^ 2 + 3 * ρ * Mb) * (2 * Z) = 20 * Z / P ^ 2 * (2 * Z) +
        3 * ρ * Mb * (2 * Z) := by ring
    linarith
  intro η hη
  obtain ⟨c1, c2, c3⟩ := habs η hη
  have hWη := hWpos η hη
  have hin : |Θ₁ Z| + (20 * Z / P ^ 2 + 3 * ρ * Mb) * (2 * Z) ≤
      (2 * C₀ + 4 * Z + 2) * (1 / P) := by
    have e1 : 2 * C₀ / P = 2 * C₀ * (1 / P) := by ring
    have e2 : (2 * C₀ + 4 * Z + 2) * (1 / P) = 2 * C₀ * (1 / P) + 4 * Z * (1 / P) + 2 * (1 / P) := by
      ring
    linarith
  have hfin : 4 * Z * ((2 * C₀ + 4 * Z + 2) * (1 / P)) ≤ (C₀ + 13) * Z ^ 4 / P := by
    have e1 : (C₀ + 13) * Z ^ 4 / P = (C₀ + 13) * Z ^ 4 * (1 / P) := by ring
    rw [e1]
    have hp : 4 * Z * (2 * C₀ + 4 * Z + 2) ≤ (C₀ + 13) * Z ^ 4 := by
      have h1 : C₀ * Z ≤ C₀ * Z ^ 4 / 1000 := by
        have := mul_le_mul_of_nonneg_left hZ3 (mul_nonneg hC hZ0.le)
        have e2 : C₀ * Z * Z ^ 3 = C₀ * Z ^ 4 := by ring
        linarith
      have h2 : Z ^ 2 ≤ Z ^ 4 / 100 := by
        have := mul_le_mul_of_nonneg_left hZ2 (sq_nonneg Z)
        have e1 : Z ^ 2 * Z ^ 2 = Z ^ 4 := by ring
        linarith
      have h3 : Z ≤ Z ^ 4 / 1000 := by
        have := mul_le_mul_of_nonneg_left hZ3 hZ0.le
        have e1 : Z * Z ^ 3 = Z ^ 4 := by ring
        linarith
      have h4 : 0 ≤ C₀ * Z ^ 4 := by positivity
      have h5 : 0 ≤ Z ^ 4 := by positivity
      linarith
    have := mul_le_mul_of_nonneg_right hp hiP2
    linarith
  refine ⟨?_, ?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_right hMb' hWη.le
    have e1 : 1000 * K * Z ^ 4 / P * W η = 1000 * (C₀ + 13) * Z ^ 4 / P * thw (lam * (η - s)) := by
      rw [hK]
    linarith
  · have h2 : 4 * Z * (|Θ₁ Z| + (20 * Z / P ^ 2 + 3 * ρ * Mb) * (2 * Z)) ≤
        4 * Z * ((2 * C₀ + 4 * Z + 2) * (1 / P)) := mul_le_mul_of_nonneg_left hin (by positivity)
    linarith
  · have h2 : 2 * (|Θ₁ Z| + (20 * Z / P ^ 2 + 3 * ρ * Mb) * (2 * Z)) ≤
        2 * ((2 * C₀ + 4 * Z + 2) * (1 / P)) := mul_le_mul_of_nonneg_left hin (by norm_num)
    have h3 : 2 * ((2 * C₀ + 4 * Z + 2) * (1 / P)) ≤ 4 * Z * ((2 * C₀ + 4 * Z + 2) * (1 / P)) := by
      have : 0 ≤ (2 * C₀ + 4 * Z + 2) * (1 / P) := by positivity
      nlinarith
    linarith

end ZoneHyp

/-- **Lemma `zonev3:C1` for `r = μ`.** For zone data depending on `r` only through `μ`, `u₊` and
`p₊` (`a' = P' = λ' = s' = 0`, `|μ'| ≤ 1`), with `|∂_μκ| + |∂_μp₊| ≤ C₀/P` and
`5000(C₀ + 13)εZ³ ≤ 1`, the derivatives of the zone solution satisfy
`|∂_μf| + |∂_μf'| ≤ 1000(C₀ + 13)Z⁴W/P`, `|∂_μd| ≤ (C₀ + 13)Z⁴/P` and
`|∂_μd'| ≤ (C₀ + 13)Z⁴/P` (here `∂_μF₀ = ∂_μ log λ = 0`). -/
theorem zone_C1_mu {ν c Z C₀ r₀ ρ₀ : ℝ} {a P μ lam s u p : ℝ → ℝ}
    {μ' κ' p' : ℝ} {f f₁ d d₁ : ℝ → ℝ → ℝ} (hρ₀ : 0 < ρ₀)
    (hH : ∀ r ∈ ball r₀ ρ₀, ZoneHyp ν (a r) (P r) (μ r) c Z (s r) (lam r) C₀ (u r) (p r))
    (hsol : ∀ r ∈ ball r₀ ρ₀, ZoneSol ν (a r) (P r) (μ r) c (Icc (-Z) Z) (fun η => f η r)
      (fun η => f₁ η r) (fun η => d η r) (fun η => d₁ η r))
    (hf0 : ∀ r ∈ ball r₀ ρ₀, f Z r = zA (lam r) Z (s r))
    (hf₁0 : ∀ r ∈ ball r₀ ρ₀, f₁ Z r = -(u r * zA (lam r) Z (s r)))
    (hd0 : ∀ r ∈ ball r₀ ρ₀, d Z r = 2 * log (lam r))
    (hd₁0 : ∀ r ∈ ball r₀ ρ₀, d₁ Z r = p r - u r * zA (lam r) Z (s r))
    (hsm : 5000 * (C₀ + 13) * zEps (a r₀) (P r₀) Z * Z ^ 3 ≤ 1)
    (ha : HasDerivAt a 0 r₀) (hP : HasDerivAt P 0 r₀) (hμ : HasDerivAt μ μ' r₀)
    (hlam : HasDerivAt lam 0 r₀) (hs : HasDerivAt s 0 r₀)
    (hκ : HasDerivAt (fun r => u r - lam r * √(innerF (zA (lam r) Z (s r))) /
      zA (lam r) Z (s r)) κ' r₀)
    (hp : HasDerivAt p p' r₀) (hμ' : |μ'| ≤ 1) (hκp : |κ'| + |p'| ≤ C₀ / P r₀) :
    ∀ η ∈ Icc (-Z) Z, ∃ Φ Φ₁ Θ Θ₁ : ℝ,
      HasDerivAt (fun r => f η r) Φ r₀ ∧ HasDerivAt (fun r => f₁ η r) Φ₁ r₀ ∧
      HasDerivAt (fun r => d η r) Θ r₀ ∧ HasDerivAt (fun r => d₁ η r) Θ₁ r₀ ∧
      |Φ| + |Φ₁| ≤ 1000 * (C₀ + 13) * Z ^ 4 / P r₀ * thw (lam r₀ * (η - s r₀)) ∧
      |Θ| ≤ (C₀ + 13) * Z ^ 4 / P r₀ ∧ |Θ₁| ≤ (C₀ + 13) * Z ^ 4 / P r₀ := by
  have hr₀ : r₀ ∈ ball r₀ ρ₀ := mem_ball_self hρ₀
  have H₀ := hH r₀ hr₀
  have hAd : HasDerivAt (fun r => zA (lam r) Z (s r)) (zAD (lam r₀) Z (s r₀) 0 0) r₀ :=
    hasDerivAt_zPhi0_r hlam hs Z
  have hApos : ∀ r, 0 < zA (lam r) Z (s r) := fun r => innerTheta_pos _
  have hFd := (hasDerivAt_innerF (zA (lam r₀) Z (s r₀))).comp r₀ hAd
  have hsqd := hFd.sqrt (innerF_pos (hApos r₀)).ne'
  have hgd := (hlam.mul hsqd).div hAd (hApos r₀).ne'
  obtain ⟨g', hg'⟩ : ∃ g', HasDerivAt (fun r => lam r * √(innerF (zA (lam r) Z (s r))) /
      zA (lam r) Z (s r)) g' r₀ := ⟨_, hgd⟩
  have hu : HasDerivAt u (κ' + g') r₀ := by
    have h := hκ.add hg'
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
    simp
  have hAD0 : zAD (lam r₀) Z (s r₀) 0 0 = 0 := by simp [zAD]
  have hg'0 : g' = 0 := by
    have h1 := hg'.mul hAd
    have h2 := (hasDerivAt_zPhi01_r hlam hs Z).neg
    have h3 : HasDerivAt (fun r => lam r * √(innerF (zA (lam r) Z (s r))) /
        zA (lam r) Z (s r) * zA (lam r) Z (s r)) (-zPhi01 (lam r₀) (s r₀) 0 0 Z) r₀ := by
      refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
      show lam r * √(innerF (zA (lam r) Z (s r))) / zA (lam r) Z (s r) * zA (lam r) Z (s r) =
        -(lam r * -√(innerF (innerTheta (lam r * (Z - s r)))))
      rw [div_mul_cancel₀ _ (hApos r).ne']
      simp [zA]
    have h4 := h1.unique h3
    simp only [hAD0, mul_zero, add_zero, zPhi01, zero_mul, sub_zero, neg_zero, mul_neg,
      zero_sub] at h4
    have h5 := hApos r₀
    rcases mul_eq_zero.mp h4 with h | h
    · exact h
    · linarith
  rw [hg'0, add_zero] at hu
  obtain ⟨Φ, Φ₁, Θ, Θ₁, hder, hvar, hΦZ, hΦ₁Z, hΘZ, hΘ₁Z⟩ :=
    zone_param_deriv hρ₀ hH hsol hf0 hf₁0 hd0 hd₁0 ha hP hμ hlam hs hu hp
  have hP0 := H₀.P_pos
  have hβ1 : (zParD (a r₀) (P r₀) (μ r₀) 0 0 μ').1 = 0 := by simp [zParD]
  have hβ2 : (zParD (a r₀) (P r₀) (μ r₀) 0 0 μ').2.1 = 0 := by simp [zParD]
  have hβ3 : |(zParD (a r₀) (P r₀) (μ r₀) 0 0 μ').2.2| ≤ 2 / P r₀ ^ 2 := by
    simp only [zParD, mul_zero, sub_zero]
    rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < P r₀ ^ 3), abs_of_pos hP0,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_right hμ' (by positivity : (0 : ℝ) ≤ P r₀ * P r₀ ^ 2)
    nlinarith [pow_pos hP0 3]
  simp only [hβ1, hβ2] at hvar
  have hA0 := H₀.A_pos
  have hA1 := H₀.A_le_one
  obtain ⟨hsA1, hsA2⟩ := H₀.sqrtF_A
  have hC := H₀.hC₀
  have hb₁ : |Φ₁ Z| ≤ 3 * C₀ / P r₀ * thw (lam r₀ * (Z - s r₀)) := by
    rw [hΦ₁Z, hAD0, mul_zero, add_zero, abs_neg, abs_mul, abs_of_pos hA0]
    have hκ1 : |κ'| ≤ C₀ / P r₀ := by linarith [abs_nonneg p']
    have hW : thw (lam r₀ * (Z - s r₀)) = √(innerF (zA (lam r₀) Z (s r₀))) := rfl
    rw [hW]
    have h1 : zA (lam r₀) Z (s r₀) ≤ 5 / 2 * √(innerF (zA (lam r₀) Z (s r₀))) := by linarith
    have h2 := mul_le_mul hκ1 h1 hA0.le (div_nonneg hC hP0.le)
    have e1 : C₀ / P r₀ * (5 / 2 * √(innerF (zA (lam r₀) Z (s r₀)))) ≤
        3 * C₀ / P r₀ * √(innerF (zA (lam r₀) Z (s r₀))) := by
      have h3 : 0 ≤ C₀ / P r₀ * √(innerF (zA (lam r₀) Z (s r₀))) := by positivity
      have e2 : 3 * C₀ / P r₀ * √(innerF (zA (lam r₀) Z (s r₀))) =
          3 * (C₀ / P r₀ * √(innerF (zA (lam r₀) Z (s r₀)))) := by ring
      have e3 : C₀ / P r₀ * (5 / 2 * √(innerF (zA (lam r₀) Z (s r₀)))) =
          5 / 2 * (C₀ / P r₀ * √(innerF (zA (lam r₀) Z (s r₀)))) := by ring
      linarith
    linarith
  have hb₂ : |Θ₁ Z| ≤ 2 * C₀ / P r₀ := by
    rw [hΘ₁Z, hAD0, mul_zero, add_zero]
    have h1 := abs_sub p' (κ' * zA (lam r₀) Z (s r₀))
    have h2 : |κ' * zA (lam r₀) Z (s r₀)| ≤ |κ'| := by
      rw [abs_mul, abs_of_pos hA0]
      exact mul_le_of_le_one_right (abs_nonneg _) hA1
    have h3 : 0 ≤ C₀ / P r₀ := div_nonneg hC hP0.le
    have e1 : 2 * C₀ / P r₀ = 2 * (C₀ / P r₀) := by ring
    linarith
  have hcore := H₀.c1_core_mu hsm (hsol r₀ hr₀) (hf0 r₀ hr₀) (hf₁0 r₀ hr₀) (hd0 r₀ hr₀)
    (hd₁0 r₀ hr₀) hβ3 hvar (by rw [hΦZ, hAD0]) (by rw [hΘZ]; simp) hb₁ hb₂
  intro η hη
  obtain ⟨hd1, hd2, hd3, hd4⟩ := hder η hη
  exact ⟨Φ η, Φ₁ η, Θ η, Θ₁ η, hd1, hd2, hd3, hd4, hcore η hη⟩

end ThermoBlowup
