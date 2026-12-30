/-
# The regional premises, II: the inner profile and the ideal middle centroid

Steps 4–5 of the proof of Proposition `inputv3:all-premises`, for the reference profile
`F₀(η) = ϑ(λ(η - s))`, `q₀ = ½λ²e^{-F₀}`:

> The profile energy identity gives `W ≍ min(F₀, 1)` ... `q₀F₀ ≍ J` ... The ideal reaction is
> `q₀F₀ = F₀''` ... `∫(η - c₀)q₀F₀ dη = λ(s - c₀) + c₀` ... The parts outside `[-Z, Z]`, and their
> `λ, s` derivatives, are bounded by `CZ³e^{-3Z/5}`.

Instead of integrating over `ℝ` and estimating the tails, the localized integral is computed
exactly: `G(η) = -(η - c₀)λϑ'... ` is an antiderivative of `(η - c₀)q₀F₀`
(`hasDerivAt_centroid_prim`), so `∫_{-Z}^Z(η - c₀)q₀F₀ = λ(s - c₀) + c₀ + E(λ, s)` with an explicit
boundary error `E` (`ideal_centroid_eq`), exponentially small together with its derivatives along
curves (`ideal_error_le`, `ideal_error_deriv`). The pointwise estimates used for the reaction
majorant are `ϑ(t)e^{t/√2} ≤ 2`, `ϑ''(t) ≤ 27e^{-|t|/2}` (`th2_decay`) and
`(1 + ϑ)e^{-ϑ}|ϑ'| ≤ 4ϑ''` (`J_le_th2`).
-/
import ThermoBlowup.InputHotEdge

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

/-! ### Pointwise bounds on the profile -/

/-- `ϑ(t) ≤ C₊e^{-t/√2} ≤ 2e^{-t/√2}` for `t ≥ 0`. -/
lemma innerTheta_le_two_exp {t : ℝ} (ht : 0 ≤ t) : innerTheta t ≤ 2 * exp (-(t / √2)) := by
  have h1 := innerTheta_le_exp ht
  have h2 := Cplus_lt_two
  have h3 := mul_le_mul_of_nonneg_right h2.le (exp_pos (-(t / √2))).le
  linarith

/-- `|ϑ'| = w ≤ ϑ/√2 ≤ ϑ`. -/
lemma thw_le_theta (t : ℝ) : thw t ≤ innerTheta t := by
  have h1 : thw t ≤ innerTheta t / √2 := sqrt_innerF_le (innerTheta_pos t).le
  have h2 : innerTheta t / √2 ≤ innerTheta t :=
    div_le_self (innerTheta_pos t).le (by
      rw [show (1 : ℝ) = √1 from sqrt_one.symm]; exact sqrt_le_sqrt (by norm_num))
  linarith

lemma one_add_le_two_exp_half {u : ℝ} (_hu : 0 ≤ u) : 1 + u ≤ 2 * exp (u / 2) := by
  have := add_one_le_exp (u / 2)
  linarith

/-- The constant `K_ϑ = 1 + (6 + |c₀|)e^{-c₀} ≤ 27`. -/
noncomputable def Kth : ℝ := 1 + (6 + |innerC0|) * exp (-innerC0)

lemma Kth_le : Kth ≤ 27 := by
  have := innerCc_le
  unfold Kth; linarith

lemma one_le_Kth : 1 ≤ Kth := by
  unfold Kth; have : 0 ≤ (6 + |innerC0|) * exp (-innerC0) := by positivity
  linarith

/-- **Two-sided decay of the reaction** `ϑ'' ≤ K_ϑe^{-|t|/2}`. -/
lemma th2_decay (t : ℝ) : th2 t ≤ Kth * exp (-(|t| / 2)) := by
  have hpos := innerTheta_pos t
  rcases le_total 0 t with ht | ht
  · have h1 : th2 t ≤ innerTheta t / 2 := by
      unfold th2
      have : exp (-innerTheta t) ≤ 1 := exp_le_one_iff.mpr (by linarith)
      have := mul_le_mul_of_nonneg_left this hpos.le
      linarith
    have h2 := innerTheta_le_two_exp ht
    have h3 : exp (-(t / √2)) ≤ exp (-(|t| / 2)) := by
      rw [abs_of_nonneg ht]
      apply exp_le_exp.mpr
      have : t / 2 ≤ t / √2 := by
        obtain ⟨-, h⟩ := sqrt_two_bounds
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith
      linarith
    have h4 : exp (-(|t| / 2)) ≤ Kth * exp (-(|t| / 2)) :=
      le_mul_of_one_le_left (exp_pos _).le one_le_Kth
    linarith
  · have h1 := exp_neg_innerTheta_le ht
    have h2 := two_add_innerTheta_le ht
    have h3 : th2 t ≤ (2 + innerTheta t) * exp (-innerTheta t) / 2 := by
      unfold th2
      have := mul_le_mul_of_nonneg_right (by linarith : innerTheta t ≤ 2 + innerTheta t)
        (exp_pos (-innerTheta t)).le
      linarith
    have h4 : (2 + innerTheta t) * exp (-innerTheta t) ≤
        (6 + |innerC0| + |t|) * (exp (-innerC0) * exp t) :=
      mul_le_mul h2 h1 (exp_pos _).le (by positivity)
    rw [abs_of_nonpos ht] at h4 ⊢
    have h5 : (6 + |innerC0| + -t) ≤ (6 + |innerC0|) * (1 + -t) := by
      have := abs_nonneg innerC0; nlinarith
    have h6 := one_add_le_two_exp_half (by linarith : (0 : ℝ) ≤ -t)
    have h7 : (1 + -t) * exp t ≤ 2 * exp (-(-t / 2)) := by
      have e : exp t = exp (-t / 2) * exp (-(-t / 2)) * exp t / (exp (-t / 2) * exp (-(-t / 2))) := by
        field_simp
      have h8 : (1 + -t) * exp t ≤ 2 * exp (-t / 2) * exp t :=
        mul_le_mul_of_nonneg_right h6 (exp_pos _).le
      have e2 : 2 * exp (-t / 2) * exp t = 2 * exp (-(-t / 2)) := by
        rw [mul_assoc, ← exp_add]; congr 1; ring
      linarith
    have h9 : (6 + |innerC0| + -t) * (exp (-innerC0) * exp t) ≤
        (6 + |innerC0|) * exp (-innerC0) * (2 * exp (-(-t / 2))) := by
      have h10 : (6 + |innerC0| + -t) * (exp (-innerC0) * exp t) ≤
          (6 + |innerC0|) * (1 + -t) * (exp (-innerC0) * exp t) :=
        mul_le_mul_of_nonneg_right h5 (by positivity)
      have h11 : (6 + |innerC0|) * (1 + -t) * (exp (-innerC0) * exp t) =
          (6 + |innerC0|) * exp (-innerC0) * ((1 + -t) * exp t) := by ring
      have h12 := mul_le_mul_of_nonneg_left h7 (by positivity : (0 : ℝ) ≤ (6 + |innerC0|) * exp (-innerC0))
      linarith
    have h13 : (6 + |innerC0|) * exp (-innerC0) * exp (-(-t / 2)) ≤ Kth * exp (-(-t / 2)) := by
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      unfold Kth; linarith
    linarith

/-- **The majorant `J`**: `(1 + ϑ)e^{-ϑ}|ϑ'| ≤ 4ϑ''`. -/
lemma J_le_th2 (t : ℝ) : (1 + innerTheta t) * exp (-innerTheta t) * thw t ≤ 4 * th2 t := by
  have hpos := innerTheta_pos t
  have hE := exp_pos (-innerTheta t)
  unfold th2
  rcases le_total (innerTheta t) 1 with h1 | h1
  · have h2 : thw t ≤ innerTheta t / √2 := sqrt_innerF_le hpos.le
    have h3 : innerTheta t / √2 ≤ innerTheta t := by
      apply div_le_self hpos.le
      obtain ⟨h, -⟩ := sqrt_two_bounds; linarith
    have h4 : (1 + innerTheta t) * exp (-innerTheta t) * thw t ≤
        2 * exp (-innerTheta t) * innerTheta t := by
      have h5 : (1 + innerTheta t) * exp (-innerTheta t) ≤ 2 * exp (-innerTheta t) := by
        nlinarith
      exact mul_le_mul h5 (by linarith) (thw_pos t).le (by positivity)
    nlinarith
  · have h2 : thw t ≤ 1 := thw_le_one t
    have h4 : (1 + innerTheta t) * exp (-innerTheta t) * thw t ≤
        (1 + innerTheta t) * exp (-innerTheta t) * 1 :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    nlinarith

/-! ### The exact localized ideal centroid -/

/-- An antiderivative of `(η - c)λ²ϑ''(λ(η - s))`. -/
lemma hasDerivAt_centroid_prim (lam s c η : ℝ) :
    HasDerivAt (fun η => -(η - c) * lam * thw (lam * (η - s)) - innerTheta (lam * (η - s)))
      ((η - c) * lam ^ 2 * th2 (lam * (η - s))) η := by
  have hin : HasDerivAt (fun η => lam * (η - s)) lam η := by
    simpa using ((hasDerivAt_id η).sub_const s).const_mul lam
  have h1 := (hasDerivAt_thw (lam * (η - s))).comp η hin
  have h2 := (hasDerivAt_innerTheta' (lam * (η - s))).comp η hin
  have h3 : HasDerivAt (fun η => -(η - c) * lam) (-lam) η := by
    simpa using (((hasDerivAt_id η).sub_const c).neg).mul_const lam
  have h := (h3.mul h1).sub h2
  refine h.congr_deriv ?_
  simp only [Function.comp]
  ring

/-- The boundary error of the localized ideal centroid. -/
noncomputable def idealErr (Z lam s : ℝ) : ℝ :=
  -(Z - innerC0) * lam * thw (lam * (Z - s)) - innerTheta (lam * (Z - s)) +
    (Z + innerC0) * lam * (1 - thw (lam * (-Z - s))) +
    (innerTheta (lam * (-Z - s)) - (innerC0 - lam * (-Z - s)))

/-- **The exact localized ideal centroid**: `∫_{-Z}^Z(η - c₀)q₀F₀ = λ(s - c₀) + c₀ + E`. -/
theorem ideal_centroid_eq (Z lam s : ℝ) :
    ∫ η in (-Z)..Z, (η - innerC0) * lam ^ 2 * th2 (lam * (η - s)) =
      lam * (s - innerC0) + innerC0 + idealErr Z lam s := by
  have hc : Continuous fun η => (η - innerC0) * lam ^ 2 * th2 (lam * (η - s)) := by
    have : Continuous th2 := by
      unfold th2; have := continuous_innerTheta; fun_prop
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun η _ => hasDerivAt_centroid_prim lam s innerC0 η) (hc.intervalIntegrable _ _)]
  unfold idealErr
  ring

/-- `1 - w(t) ≤ (6 + |c₀| + |t|)e^{-c₀}e^t` for `t ≤ 0`. -/
lemma one_sub_thw_le {t : ℝ} (ht : t ≤ 0) :
    1 - thw t ≤ (6 + |innerC0| + |t|) * exp (-innerC0) * exp t := by
  have hpos := innerTheta_pos t
  have hw0 := (thw_pos t).le
  have hw1 := thw_le_one t
  have hsq : thw t ^ 2 = innerF (innerTheta t) := sq_sqrt (innerF_pos hpos).le
  have h1 : 1 - thw t ≤ 1 - thw t ^ 2 := by nlinarith
  have h2 : 1 - thw t ^ 2 = (1 + innerTheta t) * exp (-innerTheta t) := by
    rw [hsq, one_sub_innerF]
  have h3 := exp_neg_innerTheta_le ht
  have h4 := two_add_innerTheta_le ht
  rw [abs_of_nonpos ht] at h4 ⊢
  have h5 : (1 + innerTheta t) * exp (-innerTheta t) ≤ (6 + |innerC0| + -t) * (exp (-innerC0) * exp t) :=
    mul_le_mul (by linarith) h3 (exp_pos _).le (by have := abs_nonneg innerC0; linarith)
  linarith

/-- `0 ≤ ϑ(t) - (c₀ - t) ≤ 2(6 + |c₀| + |t|)e^{-c₀}e^t` for `t ≤ 0`. -/
lemma theta_sub_lin_le {t : ℝ} (ht : t ≤ 0) :
    0 ≤ innerTheta t - (innerC0 - t) ∧
      innerTheta t - (innerC0 - t) ≤ 2 * (6 + |innerC0| + |t|) * exp (-innerC0) * exp t := by
  obtain ⟨h1, h2⟩ := innerTheta_sub_le ht
  have h3 := exp_neg_innerTheta_le ht
  have h4 := two_add_innerTheta_le ht
  refine ⟨h1, ?_⟩
  have h5 : 2 * (2 + innerTheta t) * exp (-innerTheta t) ≤
      2 * (6 + |innerC0| + |t|) * (exp (-innerC0) * exp t) := by
    have := mul_le_mul h4 h3 (exp_pos _).le (by positivity)
    linarith
  linarith

/-! ### The size of the boundary error -/

/-- The pointwise boundary facts behind the estimates of `E`. -/
lemma ideal_ends {Z lam s : ℝ} (hZ : 100 ≤ Z) (hlam : |lam - 1| ≤ 1 / 10) (hs : |s| ≤ 1) :
    thw (lam * (Z - s)) ≤ 2 * exp (-(2 * Z / 5)) ∧
    innerTheta (lam * (Z - s)) ≤ 2 * exp (-(2 * Z / 5)) ∧
    th2 (lam * (Z - s)) ≤ 27 * exp (-(2 * Z / 5)) ∧
    th2 (lam * (-Z - s)) ≤ 27 * exp (-(2 * Z / 5)) ∧
    1 - thw (lam * (-Z - s)) ≤ 26 * (2 * Z) * exp (-(2 * Z / 5)) ∧
    |innerTheta (lam * (-Z - s)) - (innerC0 - lam * (-Z - s))| ≤ 52 * (2 * Z) * exp (-(2 * Z / 5)) := by
  have hl := abs_le.mp hlam
  have hss := abs_le.mp hs
  have hl0 : 0 < lam := by linarith
  set Tp := lam * (Z - s) with hTp
  set Tm := lam * (-Z - s) with hTm
  have hTp1 : 9 / 10 * (Z - 1) ≤ Tp := by rw [hTp]; nlinarith
  have hTm1 : Tm ≤ -(9 / 10 * (Z - 1)) := by rw [hTm]; nlinarith
  have hTm2 : |Tm| ≤ 2 * Z - 1 := by
    rw [abs_of_nonpos (by linarith)]; rw [hTm]; nlinarith
  have hTp0 : 0 ≤ Tp := by linarith
  obtain ⟨-, hs2⟩ := sqrt_two_bounds
  have e1 : exp (-(Tp / √2)) ≤ exp (-(2 * Z / 5)) := by
    apply exp_le_exp.mpr
    have : 2 * Z / 5 ≤ Tp / √2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    linarith
  have hθp : innerTheta Tp ≤ 2 * exp (-(2 * Z / 5)) := by
    have := innerTheta_le_two_exp hTp0; linarith
  have hwp : thw Tp ≤ 2 * exp (-(2 * Z / 5)) := (thw_le_theta Tp).trans hθp
  have e2 : exp (-(|Tp| / 2)) ≤ exp (-(2 * Z / 5)) := by
    rw [abs_of_nonneg hTp0]; apply exp_le_exp.mpr; linarith
  have e3 : exp (-(|Tm| / 2)) ≤ exp (-(2 * Z / 5)) := by
    rw [abs_of_nonpos (by linarith)]; apply exp_le_exp.mpr; linarith
  have hK := Kth_le
  have hth2p : th2 Tp ≤ 27 * exp (-(2 * Z / 5)) := by
    have h := th2_decay Tp
    have := mul_le_mul hK e2 (exp_pos _).le (by norm_num)
    have := mul_le_mul_of_nonneg_left e2 (by linarith [one_le_Kth] : (0 : ℝ) ≤ Kth)
    nlinarith [exp_pos (-(|Tp| / 2)), exp_pos (-(2 * Z / 5))]
  have hth2m : th2 Tm ≤ 27 * exp (-(2 * Z / 5)) := by
    have h := th2_decay Tm
    have := mul_le_mul_of_nonneg_left e3 (by linarith [one_le_Kth] : (0 : ℝ) ≤ Kth)
    nlinarith [exp_pos (-(|Tm| / 2)), exp_pos (-(2 * Z / 5))]
  have e4 : exp Tm ≤ exp (-(2 * Z / 5)) := exp_le_exp.mpr (by linarith)
  have hc := innerCc_le
  have hc1 : (6 + |innerC0| + |Tm|) * exp (-innerC0) ≤ 26 * (2 * Z) := by
    have h1 : (6 + |innerC0| + |Tm|) ≤ (6 + |innerC0|) * (1 + |Tm|) := by
      have := abs_nonneg innerC0; have := abs_nonneg Tm; nlinarith
    have h2 : (6 + |innerC0| + |Tm|) * exp (-innerC0) ≤ (6 + |innerC0|) * exp (-innerC0) * (1 + |Tm|) := by
      have := mul_le_mul_of_nonneg_right h1 (exp_pos (-innerC0)).le; linarith
    have h3 : (6 + |innerC0|) * exp (-innerC0) * (1 + |Tm|) ≤ 26 * (1 + |Tm|) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  refine ⟨hwp, hθp, hth2p, hth2m, ?_, ?_⟩
  · have h := one_sub_thw_le (by linarith : Tm ≤ 0)
    have h2 : (6 + |innerC0| + |Tm|) * exp (-innerC0) * exp Tm ≤ 26 * (2 * Z) * exp (-(2 * Z / 5)) :=
      mul_le_mul hc1 e4 (exp_pos _).le (by positivity)
    linarith
  · obtain ⟨h1, h2⟩ := theta_sub_lin_le (by linarith : Tm ≤ 0)
    rw [abs_of_nonneg h1]
    have h3 : 2 * (6 + |innerC0| + |Tm|) * exp (-innerC0) * exp Tm ≤
        2 * (26 * (2 * Z)) * exp (-(2 * Z / 5)) := by
      have := mul_le_mul hc1 e4 (exp_pos _).le (by positivity)
      nlinarith [exp_pos Tm]
    linarith

/-- **The boundary error is exponentially small**: `|E| ≤ 200Z²e^{-2Z/5}`. -/
theorem idealErr_le {Z lam s : ℝ} (hZ : 100 ≤ Z) (hlam : |lam - 1| ≤ 1 / 10) (hs : |s| ≤ 1) :
    |idealErr Z lam s| ≤ 200 * Z ^ 2 * exp (-(2 * Z / 5)) := by
  obtain ⟨hwp, hθp, -, -, hwm, hlin⟩ := ideal_ends hZ hlam hs
  have hl := abs_le.mp hlam
  have hl0 : 0 < lam := by linarith
  have hc := innerC0_bounds
  have hE := exp_pos (-(2 * Z / 5))
  set E := exp (-(2 * Z / 5)) with hEdef
  unfold idealErr
  have t1 : |-(Z - innerC0) * lam * thw (lam * (Z - s))| ≤ (Z + 2) * 2 * (2 * E) := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (thw_pos _), abs_of_pos hl0,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ Z - innerC0)]
    exact mul_le_mul (mul_le_mul (by linarith) (by linarith) hl0.le (by linarith)) hwp
      (thw_pos _).le (by positivity)
  have t2 : |innerTheta (lam * (Z - s))| ≤ 2 * E := by
    rw [abs_of_pos (innerTheta_pos _)]; exact hθp
  have hw1 : 0 ≤ 1 - thw (lam * (-Z - s)) := by linarith [thw_le_one (lam * (-Z - s))]
  have t3 : |(Z + innerC0) * lam * (1 - thw (lam * (-Z - s)))| ≤ (Z + 2) * 2 * (26 * (2 * Z) * E) := by
    rw [abs_mul, abs_mul, abs_of_pos hl0, abs_of_nonneg hw1,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ Z + innerC0)]
    exact mul_le_mul (mul_le_mul (by linarith) (by linarith) hl0.le (by linarith)) hwm hw1
      (by positivity)
  have h1 := abs_add_le (-(Z - innerC0) * lam * thw (lam * (Z - s)) - innerTheta (lam * (Z - s)) +
    (Z + innerC0) * lam * (1 - thw (lam * (-Z - s))))
    (innerTheta (lam * (-Z - s)) - (innerC0 - lam * (-Z - s)))
  have h2 := abs_add_le (-(Z - innerC0) * lam * thw (lam * (Z - s)) - innerTheta (lam * (Z - s)))
    ((Z + innerC0) * lam * (1 - thw (lam * (-Z - s))))
  have h3 := abs_sub (-(Z - innerC0) * lam * thw (lam * (Z - s))) (innerTheta (lam * (Z - s)))
  have hsum : (Z + 2) * 2 * (2 * E) + 2 * E + (Z + 2) * 2 * (26 * (2 * Z) * E) +
      52 * (2 * Z) * E ≤ 200 * Z ^ 2 * E := by
    have : 0 ≤ E := hE.le
    nlinarith
  linarith

/-- The derivative of the boundary error along a curve `r ↦ (λ, s)`. -/
noncomputable def idealErrD (Z lam s lam' s' : ℝ) : ℝ :=
  -(Z - innerC0) * lam' * thw (lam * (Z - s)) +
    (Z - innerC0) * lam * th2 (lam * (Z - s)) * (lam' * (Z - s) - lam * s') +
    thw (lam * (Z - s)) * (lam' * (Z - s) - lam * s') +
    (Z + innerC0) * lam' * (1 - thw (lam * (-Z - s))) +
    (Z + innerC0) * lam * th2 (lam * (-Z - s)) * (lam' * (-Z - s) - lam * s') +
    (1 - thw (lam * (-Z - s))) * (lam' * (-Z - s) - lam * s')

theorem hasDerivAt_idealErr (Z : ℝ) {lam s : ℝ → ℝ} {r₀ lam' s' : ℝ}
    (hl : HasDerivAt lam lam' r₀) (hs : HasDerivAt s s' r₀) :
    HasDerivAt (fun r => idealErr Z (lam r) (s r)) (idealErrD Z (lam r₀) (s r₀) lam' s') r₀ := by
  have hTp : HasDerivAt (fun r => lam r * (Z - s r)) (lam' * (Z - s r₀) - lam r₀ * s') r₀ := by
    have := hl.mul (hs.const_sub Z)
    refine this.congr_deriv ?_; ring
  have hTm : HasDerivAt (fun r => lam r * (-Z - s r)) (lam' * (-Z - s r₀) - lam r₀ * s') r₀ := by
    have := hl.mul (hs.const_sub (-Z))
    refine this.congr_deriv ?_; ring
  have hwp := (hasDerivAt_thw _).comp r₀ hTp
  have hθp := (hasDerivAt_innerTheta' _).comp r₀ hTp
  have hwm := (hasDerivAt_thw _).comp r₀ hTm
  have hθm := (hasDerivAt_innerTheta' _).comp r₀ hTm
  have h1 := ((hl.const_mul (-(Z - innerC0))).mul hwp)
  have h2 := ((hl.const_mul (Z + innerC0)).mul (hwm.const_sub 1))
  have h := (((h1.sub hθp).add h2).add (hθm.sub (hTm.const_sub innerC0)))
  unfold idealErr idealErrD
  refine h.congr_deriv ?_
  simp only [Function.comp]
  ring

theorem abs_idealErrD_le {Z lam s lam' s' : ℝ} (hZ : 100 ≤ Z) (hlam : |lam - 1| ≤ 1 / 10)
    (hs : |s| ≤ 1) :
    |idealErrD Z lam s lam' s'| ≤ 200 * Z ^ 2 * exp (-(2 * Z / 5)) * (|lam'| + |s'|) := by
  obtain ⟨hwp, -, hth2p, hth2m, hwm, -⟩ := ideal_ends hZ hlam hs
  have hl := abs_le.mp hlam
  have hss := abs_le.mp hs
  have hl0 : 0 < lam := by linarith
  have hc := innerC0_bounds
  have hE := exp_pos (-(2 * Z / 5))
  set E := exp (-(2 * Z / 5)) with hEdef
  set L := |lam'| + |s'| with hLdef
  have hL : 0 ≤ L := by positivity
  have hlL : |lam'| ≤ L := by rw [hLdef]; linarith [abs_nonneg s']
  have hsL : |s'| ≤ L := by rw [hLdef]; linarith [abs_nonneg lam']
  have hT : ∀ σ : ℝ, |σ| ≤ Z + 1 → |lam' * σ - lam * s'| ≤ (Z + 2) * L := by
    intro σ hσ
    have h1 := abs_sub (lam' * σ) (lam * s')
    rw [abs_mul, abs_mul, abs_of_pos hl0] at h1
    have h2 : |lam'| * |σ| ≤ L * (Z + 1) := mul_le_mul hlL hσ (abs_nonneg _) hL
    have h3 : lam * |s'| ≤ 2 * L := mul_le_mul (by linarith) hsL (abs_nonneg _) (by norm_num)
    nlinarith
  have hTp := hT (Z - s) (by rw [abs_le]; constructor <;> linarith)
  have hTm := hT (-Z - s) (by rw [abs_le]; constructor <;> linarith)
  set Dp := lam' * (Z - s) - lam * s' with hDp
  set Dm := lam' * (-Z - s) - lam * s' with hDm
  have hw1 : 0 ≤ 1 - thw (lam * (-Z - s)) := by linarith [thw_le_one (lam * (-Z - s))]
  have hZc1 : |Z - innerC0| ≤ Z + 2 := by
    rw [abs_of_nonneg (by linarith)]; linarith
  have hZc2 : |Z + innerC0| ≤ Z + 2 := by
    rw [abs_of_nonneg (by linarith)]; linarith
  have hlam2 : |lam| ≤ 11 / 10 := by rw [abs_of_pos hl0]; linarith
  have hth2p0 := (th2_pos (lam * (Z - s))).le
  have hth2m0 := (th2_pos (lam * (-Z - s))).le
  have hwp0 := (thw_pos (lam * (Z - s))).le
  -- the six terms
  have t1 : |-(Z - innerC0) * lam' * thw (lam * (Z - s))| ≤ (Z + 2) * L * (2 * E) := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hwp0]
    exact mul_le_mul (mul_le_mul hZc1 hlL (abs_nonneg _) (by linarith)) hwp hwp0 (by positivity)
  have t2 : |(Z - innerC0) * lam * th2 (lam * (Z - s)) * Dp| ≤
      (Z + 2) * (11 / 10) * (27 * E) * ((Z + 2) * L) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hth2p0]
    exact mul_le_mul (mul_le_mul (mul_le_mul hZc1 hlam2 (abs_nonneg _) (by linarith)) hth2p
      hth2p0 (by positivity)) hTp (abs_nonneg _) (by positivity)
  have t3 : |thw (lam * (Z - s)) * Dp| ≤ 2 * E * ((Z + 2) * L) := by
    rw [abs_mul, abs_of_nonneg hwp0]
    exact mul_le_mul hwp hTp (abs_nonneg _) (by positivity)
  have t4 : |(Z + innerC0) * lam' * (1 - thw (lam * (-Z - s)))| ≤
      (Z + 2) * L * (26 * (2 * Z) * E) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hw1]
    exact mul_le_mul (mul_le_mul hZc2 hlL (abs_nonneg _) (by linarith)) hwm hw1 (by positivity)
  have t5 : |(Z + innerC0) * lam * th2 (lam * (-Z - s)) * Dm| ≤
      (Z + 2) * (11 / 10) * (27 * E) * ((Z + 2) * L) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hth2m0]
    exact mul_le_mul (mul_le_mul (mul_le_mul hZc2 hlam2 (abs_nonneg _) (by linarith)) hth2m
      hth2m0 (by positivity)) hTm (abs_nonneg _) (by positivity)
  have t6 : |(1 - thw (lam * (-Z - s))) * Dm| ≤ 26 * (2 * Z) * E * ((Z + 2) * L) := by
    rw [abs_mul, abs_of_nonneg hw1]
    exact mul_le_mul hwm hTm (abs_nonneg _) (by positivity)
  unfold idealErrD
  rw [← hDp, ← hDm]
  have s1 := abs_add_le (-(Z - innerC0) * lam' * thw (lam * (Z - s)) +
    (Z - innerC0) * lam * th2 (lam * (Z - s)) * Dp + thw (lam * (Z - s)) * Dp +
    (Z + innerC0) * lam' * (1 - thw (lam * (-Z - s))) +
    (Z + innerC0) * lam * th2 (lam * (-Z - s)) * Dm) ((1 - thw (lam * (-Z - s))) * Dm)
  have s2 := abs_add_le (-(Z - innerC0) * lam' * thw (lam * (Z - s)) +
    (Z - innerC0) * lam * th2 (lam * (Z - s)) * Dp + thw (lam * (Z - s)) * Dp +
    (Z + innerC0) * lam' * (1 - thw (lam * (-Z - s)))) ((Z + innerC0) * lam * th2 (lam * (-Z - s)) * Dm)
  have s3 := abs_add_le (-(Z - innerC0) * lam' * thw (lam * (Z - s)) +
    (Z - innerC0) * lam * th2 (lam * (Z - s)) * Dp + thw (lam * (Z - s)) * Dp)
    ((Z + innerC0) * lam' * (1 - thw (lam * (-Z - s))))
  have s4 := abs_add_le (-(Z - innerC0) * lam' * thw (lam * (Z - s)) +
    (Z - innerC0) * lam * th2 (lam * (Z - s)) * Dp) (thw (lam * (Z - s)) * Dp)
  have s5 := abs_add_le (-(Z - innerC0) * lam' * thw (lam * (Z - s)))
    ((Z - innerC0) * lam * th2 (lam * (Z - s)) * Dp)
  have hsum : (Z + 2) * L * (2 * E) + (Z + 2) * (11 / 10) * (27 * E) * ((Z + 2) * L) +
      2 * E * ((Z + 2) * L) + (Z + 2) * L * (26 * (2 * Z) * E) +
      (Z + 2) * (11 / 10) * (27 * E) * ((Z + 2) * L) + 26 * (2 * Z) * E * ((Z + 2) * L) ≤
      200 * Z ^ 2 * E * L := by
    have hEL : 0 ≤ E * L := mul_nonneg hE.le hL
    have e : (Z + 2) * L * (2 * E) + (Z + 2) * (11 / 10) * (27 * E) * ((Z + 2) * L) +
      2 * E * ((Z + 2) * L) + (Z + 2) * L * (26 * (2 * Z) * E) +
      (Z + 2) * (11 / 10) * (27 * E) * ((Z + 2) * L) + 26 * (2 * Z) * E * ((Z + 2) * L) =
        (4 * (Z + 2) + 2 * (297 / 10) * (Z + 2) ^ 2 + 104 * Z * (Z + 2)) * (E * L) := by ring
    rw [e]
    have e2 : 200 * Z ^ 2 * E * L = 200 * Z ^ 2 * (E * L) := by ring
    rw [e2]
    apply mul_le_mul_of_nonneg_right _ hEL
    nlinarith
  linarith

/-! ### A uniform integrable majorant -/

/-- `λ²ϑ''(λ(η - s)) ≤ 70e^{-9|η|/20}` uniformly for `|λ - 1| ≤ 1/10`, `|s| ≤ 1`. -/
lemma th2_majorant {lam s η : ℝ} (hlam : |lam - 1| ≤ 1 / 10) (hs : |s| ≤ 1) :
    lam ^ 2 * th2 (lam * (η - s)) ≤ 70 * exp (-(9 / 20 * |η|)) := by
  have hl := abs_le.mp hlam
  have hl0 : 0 < lam := by linarith
  have h1 := th2_decay (lam * (η - s))
  have hK := Kth_le
  have h2 : exp (-(|lam * (η - s)| / 2)) ≤ exp (11 / 20) * exp (-(9 / 20 * |η|)) := by
    rw [← exp_add]
    apply exp_le_exp.mpr
    rw [abs_mul, abs_of_pos hl0]
    have h3 : |η| - 1 ≤ |η - s| := by
      have := abs_sub_abs_le_abs_sub η s; linarith
    have h4 : 9 / 10 * (|η| - 1) ≤ lam * |η - s| := by
      have := abs_nonneg (η - s)
      nlinarith
    linarith
  have h5 : exp (11 / 20 : ℝ) ≤ 2 := by
    have := Real.exp_one_lt_d9
    have h6 : exp (11 / 20 : ℝ) ≤ exp 1 := exp_le_exp.mpr (by norm_num)
    have h7 : exp (11 / 20 : ℝ) ^ 2 ≤ exp 1 * exp (1 / 10) := by
      rw [← exp_nat_mul, ← exp_add]; apply exp_le_exp.mpr; norm_num
    have h8 : exp (1 / 10 : ℝ) ≤ 1 / (1 - 1 / 10) := by
      have := Real.exp_bound_div_one_sub_of_interval' (x := 1 / 10) (by norm_num) (by norm_num)
      linarith
    nlinarith [exp_pos (11 / 20 : ℝ)]
  have hl2 : lam ^ 2 ≤ 121 / 100 := by nlinarith
  have h9 : th2 (lam * (η - s)) ≤ 27 * (2 * exp (-(9 / 20 * |η|))) := by
    have h10 := mul_le_mul_of_nonneg_left h2 (by linarith [one_le_Kth] : (0 : ℝ) ≤ Kth)
    have h11 : Kth * (exp (11 / 20) * exp (-(9 / 20 * |η|))) ≤ 27 * (2 * exp (-(9 / 20 * |η|))) :=
      mul_le_mul hK (mul_le_mul_of_nonneg_right h5 (exp_pos _).le) (by positivity) (by norm_num)
    linarith
  have h12 := (th2_pos (lam * (η - s))).le
  calc lam ^ 2 * th2 (lam * (η - s)) ≤ 121 / 100 * (27 * (2 * exp (-(9 / 20 * |η|)))) :=
        mul_le_mul hl2 h9 h12 (by norm_num)
    _ ≤ 70 * exp (-(9 / 20 * |η|)) := by nlinarith [exp_pos (-(9 / 20 * |η|))]

/-- `∫_{-Z}^Z(1 + |η|)e^{-9|η|/20} ≤ 15`. -/
lemma integral_majorant_le {Z : ℝ} (hZ : 0 ≤ Z) :
    ∫ η in (-Z)..Z, (1 + |η|) * exp (-(9 / 20 * |η|)) ≤ 15 := by
  have hc : Continuous fun η : ℝ => (1 + |η|) * exp (-(9 / 20 * |η|)) := by fun_prop
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) (-Z) 0) (hc.intervalIntegrable (μ := volume) 0 Z)
  have hneg : ∫ η in (-Z)..0, (1 + |η|) * exp (-(9 / 20 * |η|)) =
      ∫ η in (0 : ℝ)..Z, (1 + |η|) * exp (-(9 / 20 * |η|)) := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := Z)
      (fun η : ℝ => (1 + |η|) * exp (-(9 / 20 * |η|)))
    simp only [abs_neg, neg_zero] at this
    exact this.symm
  have hpos : ∫ η in (0 : ℝ)..Z, (1 + |η|) * exp (-(9 / 20 * |η|)) =
      ∫ η in (0 : ℝ)..Z, (exp (-(9 / 20 * η)) + η * exp (-(9 / 20 * η))) := by
    apply intervalIntegral.integral_congr
    intro η hη
    rw [uIcc_of_le hZ] at hη
    simp only
    rw [abs_of_nonneg hη.1]; ring
  have h1 := integral_exp_neg_le (L := Z) (by norm_num : (0 : ℝ) < 9 / 20)
  have h2 := integral_mul_exp_neg_le (by norm_num : (0 : ℝ) < 9 / 20) hZ
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous fun η : ℝ =>
    exp (-(9 / 20 * η))).intervalIntegrable _ _) ((by fun_prop : Continuous fun η : ℝ =>
    η * exp (-(9 / 20 * η))).intervalIntegrable _ _)] at hpos
  rw [← hsplit, hneg, hpos]
  norm_num at h1 h2 ⊢
  linarith

end ThermoBlowup
