/-
# Theorem `fuelv4:theorem`, Step 3: every natural eigenfunction has a polynomial tail

For the natural realization `T_ν = ν𝒜_b + V` (`b = a/ν`) on `X_ν = L²((0, ∞), e^{-bx²/2})` with a
bounded continuous real multiplier `V`, an eigenvector `T_νu = λu` (`λ` real) has a classical
representative `y` (`C²`, `y'(0) = 0`) solving `y'' = bxy' + ν⁻¹(λ - V)y`. This file shows that
`y` and `y'` have polynomial growth, so that `y` is a classical Neumann function of polynomial
growth (the input of the common-weight realization).

* The Liouville transform `z = e^{-bx²/4}y` solves `z'' = qz` with
  `q = b²x²/4 - b/2 + ν⁻¹(λ - V)`, and `z ∈ L²(0, ∞)`. Where `q ≥ 0`, `zz'` is nondecreasing, so
  square integrability forces `zz' ≤ 0` and `z → 0` (`ode_decay`).
* A maximum principle on a half-line (`nonneg_of_max_principle`) compares `z` with the
  supersolution `Cxᵏe^{-bx²/4}` (`bk ≥ sup|Q| + 1`), giving `|y| ≤ C(1 + x)ᵏ` (`ode_poly_bound`).
  This replaces the Volterra construction `fuelv4:tail-volterra` of the paper: the a priori
  square integrability excludes the Gaussian branch `e^{bx²/2}x^{-p-1}`.
* The backward flux `m(x)y'(x) = -∫_x^∞ m𝒜u` holds on the whole Hermite domain (the coefficient
  of `h₀` in `𝒜u` vanishes), and the Gaussian tail estimate
  `∫_x^∞ e^{-bt²/2}(1 + t)ᵏ ≤ e^{-bx²/2}(1 + x)ᵏ∫_0^∞ e^{-bs²/2}(1 + s)ᵏ` bounds `y'`
  polynomially.
-/
import ThermoBlowup.FuelSimple

open Real MeasureTheory Set Filter Topology

namespace ThermoBlowup

/-! ### Decay of square-integrable solutions of `z'' = qz` with `q ≥ 0` -/

/-- A function bounded below by `c > 0` on `(R, ∞)` is not integrable there. -/
lemma not_integrableOn_Ioi_of_ge {g : ℝ → ℝ} {R c : ℝ} (hc : 0 < c)
    (hg : ∀ x, R < x → c ≤ g x) : ¬ IntegrableOn g (Ioi R) := by
  intro hi
  have h2 : IntegrableOn (fun _ => c) (Ioi R) := by
    refine Integrable.mono' hi aestronglyMeasurable_const ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx => ?_)
    rw [Real.norm_eq_abs, abs_of_pos hc]; exact hg x hx
  rw [integrableOn_const_iff] at h2
  rcases h2 with h | h
  · exact hc.ne' (eNorm_eq_zero.mp h)
  · rw [Real.volume_Ioi] at h; exact lt_irrefl _ h

lemma hasDerivAt_sq_of {z : ℝ → ℝ} {z' x : ℝ} (h : HasDerivAt z z' x) :
    HasDerivAt (fun t => z t ^ 2) (2 * (z x * z')) x := by
  have e : (fun t => z t ^ 2) = fun t => z t * z t := by funext t; ring
  rw [e]
  exact (h.mul h).congr_deriv (by ring)

/-- **A square-integrable solution of `z'' = qz` with `q ≥ 0` decays**: on `(R, ∞)`, `zz' ≤ 0`
(`z²` is nonincreasing) and `z → 0` at infinity. -/
theorem ode_decay {z z' q : ℝ → ℝ} {R : ℝ}
    (hd1 : ∀ x, R < x → HasDerivAt z (z' x) x)
    (hd2 : ∀ x, R < x → HasDerivAt z' (q x * z x) x)
    (hq : ∀ x, R < x → 0 ≤ q x)
    (hint : IntegrableOn (fun x => z x ^ 2) (Ioi R)) :
    (∀ x, R < x → z x * z' x ≤ 0) ∧ Tendsto z atTop (𝓝 0) := by
  have hφd : ∀ x, R < x → HasDerivAt (fun t => z t * z' t) (z' x ^ 2 + q x * z x ^ 2) x := by
    intro x hx
    exact ((hd1 x hx).mul (hd2 x hx)).congr_deriv (by ring)
  have hφmono : MonotoneOn (fun t => z t * z' t) (Ioi R) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi R) ?_ ?_ ?_
    · exact fun x hx => (hφd x hx).continuousAt.continuousWithinAt
    · rw [interior_Ioi]; exact fun x hx => (hφd x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]; intro x hx
      rw [(hφd x hx).deriv]
      have := hq x hx
      positivity
  have hsq : ∀ x, R < x → HasDerivAt (fun t => z t ^ 2) (2 * (z x * z' x)) x :=
    fun x hx => hasDerivAt_sq_of (hd1 x hx)
  have hneg : ∀ x, R < x → z x * z' x ≤ 0 := by
    intro x₁ hx₁
    by_contra hpos
    push_neg at hpos
    set c := z x₁ * z' x₁ with hc
    have hG : ∀ x, x₁ ≤ x → HasDerivAt (fun t => z t ^ 2 - 2 * c * t)
        (2 * (z x * z' x) - 2 * c) x := by
      intro x hx
      exact (hsq x (lt_of_lt_of_le hx₁ hx)).sub ((hasDerivAt_id x).const_mul (2 * c)) |>.congr_deriv
        (by simp)
    have hmono : MonotoneOn (fun t => z t ^ 2 - 2 * c * t) (Ici x₁) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici x₁) ?_ ?_ ?_
      · exact fun x hx => (hG x hx).continuousAt.continuousWithinAt
      · rw [interior_Ici]
        exact fun x hx => (hG x (le_of_lt hx)).differentiableAt.differentiableWithinAt
      · rw [interior_Ici]; intro x hx
        rw [(hG x (le_of_lt hx)).deriv]
        have := hφmono (mem_Ioi.mpr hx₁) (mem_Ioi.mpr (hx₁.trans hx)) (le_of_lt hx)
        simp only at this
        linarith
    refine not_integrableOn_Ioi_of_ge (R := x₁ + 1) (c := 2 * c) (by linarith) (fun x hx => ?_)
      (hint.mono_set (Ioi_subset_Ioi (by linarith)))
    have h1 := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr (by linarith : x₁ ≤ x)) (by linarith)
    simp only at h1
    nlinarith [sq_nonneg (z x₁)]
  refine ⟨hneg, ?_⟩
  have hanti : AntitoneOn (fun t => z t ^ 2) (Ioi R) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi R) ?_ ?_ ?_
    · exact fun x hx => (hsq x hx).continuousAt.continuousWithinAt
    · rw [interior_Ioi]; exact fun x hx => (hsq x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]; intro x hx; rw [(hsq x hx).deriv]; linarith [hneg x hx]
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hex : ∃ x₀, R < x₀ ∧ z x₀ ^ 2 < ε ^ 2 := by
    by_contra hno
    push_neg at hno
    exact not_integrableOn_Ioi_of_ge (pow_pos hε 2) hno hint
  obtain ⟨x₀, hx₀, hz₀⟩ := hex
  refine ⟨x₀, fun x hx => ?_⟩
  rw [Real.dist_eq, sub_zero]
  have h1 : z x ^ 2 ≤ z x₀ ^ 2 := hanti (mem_Ioi.mpr hx₀) (mem_Ioi.mpr (hx₀.trans_le hx)) hx
  exact abs_lt_of_sq_lt_sq (h1.trans_lt hz₀) hε.le

/-! ### A maximum principle on a half-line -/

/-- **Maximum principle on a half-line**: if `d'' < 0` wherever `d < 0` on `(R, ∞)`, `d(R) ≥ 0`
and `d → 0` at infinity, then `d ≥ 0` on `[R, ∞)`. -/
theorem nonneg_of_max_principle {d d' d'' : ℝ → ℝ} {R : ℝ}
    (hc : ContinuousWithinAt d (Ici R) R)
    (hd1 : ∀ x, R < x → HasDerivAt d (d' x) x)
    (hd2 : ∀ x, R < x → HasDerivAt d' (d'' x) x)
    (hneg : ∀ x, R < x → d x < 0 → d'' x < 0)
    (hR : 0 ≤ d R) (hlim : Tendsto d atTop (𝓝 0)) :
    ∀ x, R ≤ x → 0 ≤ d x := by
  intro x₀ hx₀
  by_contra h
  push_neg at h
  obtain ⟨A, hA⟩ := (hlim.eventually (lt_mem_nhds h)).exists_forall_of_atTop
  set X := max A x₀ with hXdef
  have hX0 : x₀ ≤ X := le_max_right _ _
  have hdX : d x₀ < d X := hA X (le_max_left _ _)
  have hcont : ContinuousOn d (Icc R X) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with h' | h'
    · rw [← h']; exact hc.mono Icc_subset_Ici_self
    · exact (hd1 x h').continuousAt.continuousWithinAt
  obtain ⟨xm, hxm, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (hx₀.trans hX0)) hcont
  have hle : d xm ≤ d x₀ := hmin ⟨hx₀, hX0⟩
  have hRxm : R < xm := by
    rcases eq_or_lt_of_le hxm.1 with h' | h'
    · rw [← h'] at hle; linarith
    · exact h'
  have hxmX : xm < X := by
    rcases eq_or_lt_of_le hxm.2 with h' | h'
    · rw [h'] at hle; linarith
    · exact h'
  have hloc : IsLocalMin d xm := hmin.isLocalMin (Icc_mem_nhds hRxm hxmX)
  have hd'0 : d' xm = 0 := hloc.hasDerivAt_eq_zero (hd1 xm hRxm)
  have hd''neg : d'' xm < 0 := hneg xm hRxm (by linarith)
  have hslope := (hasDerivAt_iff_tendsto_slope.mp (hd2 xm hRxm)).mono_left
    (nhdsWithin_mono xm (show Ioi xm ⊆ {xm}ᶜ from fun y (hy : y ∈ Ioi xm) => (ne_of_gt hy : y ≠ xm)))
  have hev : ∀ᶠ y in 𝓝[>] xm, slope d' xm y < 0 ∧ y < X :=
    (hslope.eventually_lt_const hd''neg).and
      (Filter.mem_of_superset (Ioo_mem_nhdsGT hxmX) fun y hy => hy.2)
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  have hneg' : ∀ t ∈ Ioo xm u, d' t < 0 := by
    intro t ht
    have h1 := (hsub ht).1
    rw [slope_def_field, hd'0, sub_zero] at h1
    have h2 : 0 < t - xm := by linarith [ht.1]
    exact (div_neg_iff.mp h1).resolve_left (fun h3 => by linarith [h3.2]) |>.1
  set y₁ := (xm + u) / 2 with hy₁
  have hy₁m : y₁ ∈ Ioo xm u := ⟨by rw [hy₁]; linarith [mem_Ioi.mp hu],
    by rw [hy₁]; linarith [mem_Ioi.mp hu]⟩
  have hanti : StrictAntiOn d (Icc xm y₁) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc xm y₁) ?_ ?_
    · intro x hx
      exact (hd1 x (hRxm.trans_le hx.1)).continuousAt.continuousWithinAt
    · rw [interior_Icc]; intro x hx
      rw [(hd1 x (hRxm.trans hx.1)).deriv]
      exact hneg' x ⟨hx.1, hx.2.trans hy₁m.2⟩
  have hlt : d y₁ < d xm := hanti ⟨le_rfl, hy₁m.1.le⟩ ⟨hy₁m.1.le, le_rfl⟩ hy₁m.1
  have hy₁X : y₁ < X := (hsub hy₁m).2
  have := hmin ⟨(hRxm.trans hy₁m.1).le, hy₁X.le⟩
  exact absurd this (not_le.mpr hlt)

/-! ### Comparison with `xᵏe^{-bx²/4}`: polynomial growth -/

/-- The comparison function `w = xᵏe^{-bx²/4} = exp(k log x - bx²/4)` (for `x > 0`). -/
noncomputable def cmpW (b k x : ℝ) : ℝ := exp (k * log x - b * x ^ 2 / 4)

lemma cmpW_pos (b k x : ℝ) : 0 < cmpW b k x := exp_pos _

lemma hasDerivAt_cmpW (b k : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (cmpW b k) ((k / x - b * x / 2) * cmpW b k x) x := by
  have h1 : HasDerivAt (fun t => k * log t - b * t ^ 2 / 4) (k / x - b * x / 2) x := by
    have h := ((hasDerivAt_log hx.ne').const_mul k).fun_sub
      (((hasDerivAt_pow 2 x).const_mul b).div_const 4)
    refine h.congr_deriv ?_
    rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    field_simp
    ring
  have := h1.exp
  exact this.congr_deriv (by unfold cmpW; ring)

lemma hasDerivAt_cmpW' (b k : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => (k / t - b * t / 2) * cmpW b k t)
      (((k / x - b * x / 2) ^ 2 - k / x ^ 2 - b / 2) * cmpW b k x) x := by
  have h1 : HasDerivAt (fun t => k / t - b * t / 2) (-k / x ^ 2 - b / 2) x := by
    have h := ((hasDerivAt_inv hx.ne').const_mul k).fun_sub
      (((hasDerivAt_id x).const_mul b).div_const 2)
    have e : (fun t => k * t⁻¹ - b * id t / 2) = (fun t => k / t - b * t / 2) := by
      funext t; simp [div_eq_mul_inv]
    rw [e] at h
    refine h.congr_deriv ?_
    field_simp
  exact (h1.fun_mul (hasDerivAt_cmpW b k hx)).congr_deriv (by ring)

lemma cmpW_mul_exp (b k : ℝ) {x : ℝ} (hx : 0 < x) (n : ℕ) (hn : (n : ℝ) = k) :
    cmpW b k x * exp (b * x ^ 2 / 4) = x ^ n := by
  unfold cmpW
  rw [← exp_add, show k * log x - b * x ^ 2 / 4 + b * x ^ 2 / 4 = n * log x by rw [hn]; ring,
    exp_nat_mul, exp_log hx]

lemma tendsto_cmpW {b k : ℝ} (hb : 0 < b) (hk0 : 0 ≤ k) : Tendsto (cmpW b k) atTop (𝓝 0) := by
  show Tendsto (fun x => exp (k * log x - b * x ^ 2 / 4)) atTop (𝓝 0)
  refine tendsto_exp_atBot.comp ?_
  refine tendsto_atBot_mono' atTop (f₁ := fun x => -x) (f₂ := fun x => k * log x - b * x ^ 2 / 4)
    ?_ tendsto_neg_atTop_atBot
  filter_upwards [eventually_ge_atTop (max 1 (4 * (k + 1) / b))] with x hx
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : 4 * (k + 1) / b ≤ x := le_trans (le_max_right _ _) hx
  have hlog : log x ≤ x := (log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h3 : 4 * (k + 1) ≤ x * b := by rwa [div_le_iff₀ hb] at hx2
  have h4 := mul_le_mul_of_nonneg_left hlog hk0
  have h5 := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ x)
  nlinarith

lemma exp_neg_sq_four_sq (b x : ℝ) : exp (-(b * x ^ 2 / 4)) ^ 2 = ouW b x := by
  rw [← exp_nat_mul, ouW]; congr 1; push_cast; ring

/-- **The comparison step**: for a solution of `y'' = bxy' + Qy` on `(0, ∞)` with `|Q| ≤ K` and
`∫_0^∞ e^{-bx²/2}y² < ∞`, the Liouville transform `z = e^{-bx²/4}y` satisfies
`z ≤ (|z(R)|/w(R))w` on `[R, ∞)`, `w = xᵏe^{-bx²/4}`, when `bk ≥ K + 1`, `R ≥ k + 1` and
`b²R²/4 ≥ b + K + 1`. -/
theorem ode_upper {b K : ℝ} (hb : 0 < b) {y y₁ Q : ℝ → ℝ} {k R : ℝ}
    (hd1 : ∀ x, 0 < x → HasDerivAt y (y₁ x) x)
    (hd2 : ∀ x, 0 < x → HasDerivAt y₁ (b * x * y₁ x + Q x * y x) x)
    (hQ : ∀ x, |Q x| ≤ K)
    (hint : IntegrableOn (fun x => ouW b x * y x ^ 2) (Ioi 0))
    (hk0 : 0 ≤ k) (hk : K + 1 ≤ b * k) (hRk : k + 1 ≤ R) (hRq : b + K + 1 ≤ b ^ 2 * R ^ 2 / 4) :
    ∀ x, R ≤ x → exp (-(b * x ^ 2 / 4)) * y x ≤
      |exp (-(b * R ^ 2 / 4)) * y R| / cmpW b k R * cmpW b k x := by
  have hR0 : 0 < R := by linarith
  have hE : ∀ x, HasDerivAt (fun t => exp (-(b * t ^ 2 / 4)))
      (exp (-(b * x ^ 2 / 4)) * (-(b * x / 2))) x := by
    intro x
    have h0 := (((hasDerivAt_pow 2 x).const_mul b).div_const 4).fun_neg
    refine h0.exp.congr_deriv ?_
    rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    push_cast
    ring
  have hzd : ∀ x, 0 < x → HasDerivAt (fun t => exp (-(b * t ^ 2 / 4)) * y t)
      (exp (-(b * x ^ 2 / 4)) * (y₁ x - b * x / 2 * y x)) x := by
    intro x hx
    exact ((hE x).fun_mul (hd1 x hx)).congr_deriv (by ring)
  have hz'd : ∀ x, 0 < x → HasDerivAt (fun t => exp (-(b * t ^ 2 / 4)) * (y₁ t - b * t / 2 * y t))
      ((b ^ 2 * x ^ 2 / 4 - b / 2 + Q x) * (exp (-(b * x ^ 2 / 4)) * y x)) x := by
    intro x hx
    have h1 : HasDerivAt (fun t => y₁ t - b * t / 2 * y t)
        ((b * x * y₁ x + Q x * y x) - (b / 2 * y x + b * x / 2 * y₁ x)) x := by
      have := (hd2 x hx).fun_sub ((((hasDerivAt_id x).const_mul b).div_const 2).fun_mul (hd1 x hx))
      exact this.congr_deriv (by simp only [id_eq]; ring)
    exact ((hE x).fun_mul h1).congr_deriv (by ring)
  have hqpos : ∀ x, R < x → 0 < b ^ 2 * x ^ 2 / 4 - b / 2 + Q x := by
    intro x hx
    have h1 : R ^ 2 ≤ x ^ 2 := by nlinarith
    have h2 : b ^ 2 * R ^ 2 ≤ b ^ 2 * x ^ 2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg b)
    have h3 := neg_abs_le (Q x)
    have h4 := hQ x
    nlinarith
  have hzint : IntegrableOn (fun x => (exp (-(b * x ^ 2 / 4)) * y x) ^ 2) (Ioi R) := by
    refine (hint.mono_set (Ioi_subset_Ioi hR0.le)).congr_fun (fun x _ => ?_) measurableSet_Ioi
    rw [mul_pow, exp_neg_sq_four_sq]
  obtain ⟨-, hzlim⟩ := ode_decay (R := R) (fun x hx => hzd x (hR0.trans hx))
    (fun x hx => hz'd x (hR0.trans hx)) (fun x hx => (hqpos x hx).le) hzint
  set C := |exp (-(b * R ^ 2 / 4)) * y R| / cmpW b k R with hC
  have hC0 : 0 ≤ C := div_nonneg (abs_nonneg _) (cmpW_pos _ _ _).le
  have hmp := nonneg_of_max_principle (R := R)
    (d := fun x => C * cmpW b k x - exp (-(b * x ^ 2 / 4)) * y x)
    (d' := fun x => C * ((k / x - b * x / 2) * cmpW b k x) -
      exp (-(b * x ^ 2 / 4)) * (y₁ x - b * x / 2 * y x))
    (d'' := fun x => C * (((k / x - b * x / 2) ^ 2 - k / x ^ 2 - b / 2) * cmpW b k x) -
      (b ^ 2 * x ^ 2 / 4 - b / 2 + Q x) * (exp (-(b * x ^ 2 / 4)) * y x))
    (((hasDerivAt_cmpW b k hR0).const_mul C).sub (hzd R hR0)).continuousAt.continuousWithinAt
    (fun x hx => ((hasDerivAt_cmpW b k (hR0.trans hx)).const_mul C).sub (hzd x (hR0.trans hx)))
    (fun x hx => ((hasDerivAt_cmpW' b k (hR0.trans hx)).const_mul C).sub (hz'd x (hR0.trans hx)))
    ?_ ?_ ?_
  · intro x hx
    have := hmp x hx
    linarith
  · intro x hx hneg
    have hx0 : 0 < x := hR0.trans hx
    have hxk : k + 1 ≤ x := hRk.trans hx.le
    have hw := cmpW_pos b k x
    have hq := hqpos x hx
    have e : (b ^ 2 * x ^ 2 / 4 - b / 2 + Q x) -
        ((k / x - b * x / 2) ^ 2 - k / x ^ 2 - b / 2) = Q x + b * k - (k ^ 2 - k) / x ^ 2 := by
      field_simp; ring
    have h1 : (k ^ 2 - k) / x ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have h2 := neg_abs_le (Q x)
    have h3 := hQ x
    have hqw : 0 ≤ (b ^ 2 * x ^ 2 / 4 - b / 2 + Q x) -
        ((k / x - b * x / 2) ^ 2 - k / x ^ 2 - b / 2) := by rw [e]; linarith
    have e2 : C * (((k / x - b * x / 2) ^ 2 - k / x ^ 2 - b / 2) * cmpW b k x) -
        (b ^ 2 * x ^ 2 / 4 - b / 2 + Q x) * (exp (-(b * x ^ 2 / 4)) * y x) =
        (b ^ 2 * x ^ 2 / 4 - b / 2 + Q x) * (C * cmpW b k x - exp (-(b * x ^ 2 / 4)) * y x) -
          C * ((b ^ 2 * x ^ 2 / 4 - b / 2 + Q x) -
            ((k / x - b * x / 2) ^ 2 - k / x ^ 2 - b / 2)) * cmpW b k x := by ring
    rw [e2]
    have h4 := mul_neg_of_pos_of_neg hq hneg
    have h5 := mul_nonneg (mul_nonneg hC0 hqw) hw.le
    linarith
  · rw [hC, div_mul_cancel₀ _ (cmpW_pos b k R).ne']
    linarith [le_abs_self (exp (-(b * R ^ 2 / 4)) * y R)]
  · have := ((tendsto_cmpW hb hk0).const_mul C).sub hzlim
    simpa using this

/-- **Polynomial growth of square-integrable solutions**: a solution of `y'' = bxy' + Qy` on
`(0, ∞)` (`b > 0`, `|Q| ≤ K`), continuous on `[0, ∞)`, with `∫_0^∞ e^{-bx²/2}y² < ∞`, satisfies
`|y(x)| ≤ C(1 + x)ᵏ` on `[0, ∞)`. -/
theorem ode_poly_bound {b K : ℝ} (hb : 0 < b) {y y₁ Q : ℝ → ℝ}
    (hc : ContinuousOn y (Ici 0))
    (hd1 : ∀ x, 0 < x → HasDerivAt y (y₁ x) x)
    (hd2 : ∀ x, 0 < x → HasDerivAt y₁ (b * x * y₁ x + Q x * y x) x)
    (hQ : ∀ x, |Q x| ≤ K)
    (hint : IntegrableOn (fun x => ouW b x * y x ^ 2) (Ioi 0)) :
    ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧ ∀ x, 0 ≤ x → |y x| ≤ C * (1 + x) ^ k := by
  have hK0 : 0 ≤ K := le_trans (abs_nonneg _) (hQ 0)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, K + 1 ≤ b * k := by
    refine ⟨⌈(K + 1) / b⌉₊, ?_⟩
    have := Nat.le_ceil ((K + 1) / b)
    rw [div_le_iff₀ hb] at this; linarith
  set R : ℝ := k + 1 + 2 * (b + K + 1) / b with hRdef
  have hRk : (k : ℝ) + 1 ≤ R := by
    have : 0 ≤ 2 * (b + K + 1) / b := by positivity
    linarith
  have hRq : b + K + 1 ≤ b ^ 2 * R ^ 2 / 4 := by
    have h1 : 2 * (b + K + 1) / b ≤ R := by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    have h2 : 2 * (b + K + 1) ≤ R * b := by rwa [div_le_iff₀ hb] at h1
    have h3 := mul_self_le_mul_self (by positivity) h2
    nlinarith
  have hR0 : 0 < R := by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
  have hup := ode_upper hb hd1 hd2 hQ hint (Nat.cast_nonneg k) hk hRk hRq
  have hup' := ode_upper (y := fun x => -y x) (y₁ := fun x => -y₁ x) hb
    (fun x hx => (hd1 x hx).fun_neg)
    (fun x hx => ((hd2 x hx).fun_neg).congr_deriv
      (by show -(b * x * y₁ x + Q x * y x) = b * x * -y₁ x + Q x * -y x; ring)) hQ
    (by simp only [neg_sq]; exact hint) (Nat.cast_nonneg k) hk hRk hRq
  set C₀ := |exp (-(b * R ^ 2 / 4)) * y R| / cmpW b k R with hC₀
  have hC₀0 : 0 ≤ C₀ := div_nonneg (abs_nonneg _) (cmpW_pos _ _ _).le
  have habs : |exp (-(b * R ^ 2 / 4)) * -y R| = |exp (-(b * R ^ 2 / 4)) * y R| := by
    rw [mul_neg, abs_neg]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc.mono (Icc_subset_Ici_self : Icc (0 : ℝ) R ⊆ Ici 0))
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 ⟨le_rfl, hR0.le⟩)
  refine ⟨C₀ + M, k, by positivity, fun x hx => ?_⟩
  have hpow : 1 ≤ (1 + x) ^ k := one_le_pow₀ (by linarith)
  rcases le_or_gt x R with hxR | hxR
  · have := hM x ⟨hx, hxR⟩
    rw [Real.norm_eq_abs] at this
    nlinarith
  · have hx0 : 0 < x := hR0.trans hxR
    have h1 := hup x hxR.le
    have h2 := hup' x hxR.le
    rw [habs] at h2
    have hexp := exp_pos (-(b * x ^ 2 / 4))
    have hE : exp (-(b * x ^ 2 / 4)) * |y x| ≤ C₀ * cmpW b k x := by
      rcases le_or_gt 0 (y x) with hy | hy
      · rw [abs_of_nonneg hy]; exact h1
      · rw [abs_of_neg hy]; linarith
    have hpw : cmpW b k x * exp (b * x ^ 2 / 4) = x ^ k := cmpW_mul_exp b k hx0 k rfl
    have hinv : exp (-(b * x ^ 2 / 4)) * exp (b * x ^ 2 / 4) = 1 := by rw [← exp_add]; simp
    have h3 : |y x| ≤ C₀ * x ^ k := by
      calc |y x| = (exp (-(b * x ^ 2 / 4)) * |y x|) * exp (b * x ^ 2 / 4) := by
            rw [mul_comm (exp _) |y x|, mul_assoc, hinv, mul_one]
        _ ≤ (C₀ * cmpW b k x) * exp (b * x ^ 2 / 4) :=
            mul_le_mul_of_nonneg_right hE (exp_pos _).le
        _ = C₀ * x ^ k := by rw [mul_assoc, hpw]
    have h4 : x ^ k ≤ (1 + x) ^ k := pow_le_pow_left₀ hx (by linarith) k
    calc |y x| ≤ C₀ * x ^ k := h3
      _ ≤ C₀ * (1 + x) ^ k := mul_le_mul_of_nonneg_left h4 hC₀0
      _ ≤ (C₀ + M) * (1 + x) ^ k := by nlinarith

/-! ### The Hermite domain: finiteness of `m dx` and the backward flux -/

section Domain

variable {b : ℝ}

lemma isFiniteMeasure_ouMeasure (hb : 0 < b) : IsFiniteMeasure (ouMeasure b) := by
  have hi : Integrable (ouW b) (volume.restrict (Ioi 0)) := by
    have := (integrable_exp_neg_mul_sq (b := b / 2) (by positivity)).integrableOn (s := Ioi (0 : ℝ))
    refine this.congr_fun (fun x _ => ?_) measurableSet_Ioi
    show rexp (-(b / 2) * x ^ 2) = ouW b x
    rw [ouW]; congr 1; ring
  have h2 : IsFiniteMeasure ((volume.restrict (Ioi (0 : ℝ))).withDensity
      (fun x => ENNReal.ofReal (ouW b x))) := isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral
  exact h2

lemma integrableOn_ouW_smul (hb : 0 < b) {g : ℝ → ℂ} (hg : Integrable g (ouMeasure b)) :
    IntegrableOn (fun x => (ouW b x : ℂ) * g x) (Ioi 0) := by
  unfold ouMeasure at hg
  rw [integrable_withDensity_iff_integrable_smul' (measurable_ouDensity b)
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)] at hg
  refine hg.congr (ae_of_all _ fun x => ?_)
  simp only [ENNReal.toReal_ofReal (ouW_pos b x).le, Complex.real_smul]

/-- **`∫_0^∞ m𝒜u = 0`** on the Hermite domain: the coefficient of `h₀ = const` in `𝒜u` vanishes. -/
lemma integral_ouGen_eq_zero (hb : 0 < b) (u : ouDomain hb) :
    ∫ t in Ioi 0, (ouW b t : ℂ) * (ouGen hb u : ℝ → ℂ) t = 0 := by
  have h0 := repr_ouGen hb u 0
  simp only [Nat.cast_zero, mul_zero, zero_mul, neg_zero] at h0
  rw [HilbertBasis.repr_apply_apply, L2.inner_def] at h0
  have e : (fun x => inner ℂ ((hermiteBasis hb 0 : Lp ℂ 2 (ouMeasure b)) x)
      ((ouGen hb u : Lp ℂ 2 (ouMeasure b)) x)) =ᵐ[ouMeasure b]
        fun x => (((hermC b 0)⁻¹ : ℝ) : ℂ) * (ouGen hb u : ℝ → ℂ) x := by
    filter_upwards [hermiteBasis_apply hb 0] with x hx
    rw [hx, RCLike.inner_apply, hermFun_zero, Complex.conj_ofReal]
    ring
  rw [integral_congr_ae e, integral_const_mul, integral_ouMeasure] at h0
  have hc : (((hermC b 0)⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (hermC_pos hb 0).ne')
  have := (mul_eq_zero.mp h0).resolve_left hc
  simpa [Complex.real_smul] using this

/-- **The backward flux on the Hermite domain**: `m(x)ŷ'(x) = -∫_x^∞ m𝒜u`. -/
theorem ouRep_backward_flux (hb : 0 < b) (u : ouDomain hb) {x : ℝ} (hx : 0 ≤ x) :
    (ouW b x : ℂ) * ouRepD hb u x = -∫ t in Ioi x, (ouW b t : ℂ) * (ouGen hb u : ℝ → ℂ) t := by
  have := isFiniteMeasure_ouMeasure hb
  obtain ⟨-, -, -, hflux⟩ := ouRep_domain hb u
  have hG : Integrable (ouGen hb u : ℝ → ℂ) (ouMeasure b) := (Lp.memLp _).integrable one_le_two
  have hint := integrableOn_ouW_smul hb hG
  have hsplit := setIntegral_union (Ioc_disjoint_Ioi_same (a := (0 : ℝ)) (b := x)) measurableSet_Ioi
    (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hx))
  rw [Ioc_union_Ioi_eq_Ioi hx, integral_ouGen_eq_zero hb u] at hsplit
  rw [hflux x hx, setIntegral_ouMeasure_Ioc hx, intervalIntegral.integral_of_le hx]
  linear_combination (-1 : ℂ) * hsplit

/-- `∫_0^∞ e^{-bx²/2}|f(u)|² < ∞` for a real-linear functional `f` with `|f(z)| ≤ ‖z‖` and a
continuous representative of `u ∈ L²(m)`. -/
lemma integrableOn_ouW_comp_sq (hb : 0 < b) (u : Lp ℂ 2 (ouMeasure b)) {y : ℝ → ℂ}
    (hy : (u : ℝ → ℂ) =ᵐ[ouMeasure b] y) (hyc : ContinuousOn y (Ici 0)) (L : ℂ →L[ℝ] ℝ)
    (hL1 : ∀ z, |L z| ≤ ‖z‖) :
    IntegrableOn (fun x => ouW b x * L (y x) ^ 2) (Ioi 0) := by
  have h1 : Integrable (fun x => ‖(u : ℝ → ℂ) x‖ ^ 2) (ouMeasure b) :=
    (Lp.memLp u).norm.integrable_sq
  have h2 := integrableOn_ouW_mul hb h1
  refine Integrable.mono' h2 ?_ ?_
  · exact ((continuous_ouW b).continuousOn.mul
      ((L.continuous.comp_continuousOn (hyc.mono Ioi_subset_Ici_self)).pow 2)).aestronglyMeasurable
      measurableSet_Ioi
  · have hae := (ouMeasure_ac b).ae_le hy
    filter_upwards [hae] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ouW_pos b x).le (sq_nonneg _)), hx]
    refine mul_le_mul_of_nonneg_left ?_ (ouW_pos b x).le
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hL1 _) 2

/-- **The Gaussian tail with a polynomial weight**:
`∫_x^∞ e^{-bt²/2}(1 + t)ᵏ ≤ e^{-bx²/2}(1 + x)ᵏ∫_0^∞ e^{-bs²/2}(1 + s)ᵏ` for `x ≥ 0`. -/
lemma gauss_poly_tail (hb : 0 < b) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∫ t in Ioi x, ouW b t * (1 + t) ^ k ≤
      ouW b x * (1 + x) ^ k * ∫ s in Ioi 0, ouW b s * (1 + s) ^ k := by
  have := isFiniteMeasure_ouMeasure hb
  have hI : IntegrableOn (fun s => ouW b s * (1 + s) ^ k) (Ioi 0) := by
    have hm : MemLp (fun s : ℝ => (1 + s) ^ k) 2 (ouMeasure b) :=
      memLp_of_poly_growth hb (by fun_prop) (C := 1) (k := k) fun s hs => by
        rw [one_mul, abs_of_nonneg (by positivity)]
    exact integrableOn_ouW_mul hb (hm.integrable one_le_two)
  -- the shifted integrand
  set h : ℝ → ℝ := fun s => ouW b s * (1 + s) ^ k with hh
  have hind : ∀ t, (Ioi (0 : ℝ)).indicator h (t - x) = (Ioi x).indicator (fun t => h (t - x)) t := by
    intro t
    by_cases ht : x < t
    · rw [indicator_of_mem (mem_Ioi.mpr (by linarith)), indicator_of_mem (mem_Ioi.mpr ht)]
    · rw [indicator_of_notMem (fun h' => ht (by have := mem_Ioi.mp h'; linarith)),
        indicator_of_notMem (fun h' => ht (mem_Ioi.mp h'))]
  have hshift : ∫ t in Ioi x, h (t - x) = ∫ s in Ioi 0, h s := by
    have e1 : ∫ t in Ioi x, h (t - x) = ∫ t, (Ioi (0 : ℝ)).indicator h (t - x) := by
      rw [← integral_indicator measurableSet_Ioi]
      exact integral_congr_ae (ae_of_all _ fun t => (hind t).symm)
    have e2 : ∫ s in Ioi 0, h s = ∫ s, (Ioi (0 : ℝ)).indicator h s :=
      (integral_indicator measurableSet_Ioi).symm
    rw [e1, e2]
    exact integral_sub_right_eq_self (fun s => (Ioi (0 : ℝ)).indicator h s) x
  have hIx : IntegrableOn (fun t => h (t - x)) (Ioi x) := by
    have h1 : Integrable ((Ioi (0 : ℝ)).indicator h) := (integrable_indicator_iff measurableSet_Ioi).mpr hI
    have h2 := h1.comp_sub_right x
    rw [← integrable_indicator_iff measurableSet_Ioi]
    exact h2.congr (ae_of_all _ hind)
  have hle : ∀ t ∈ Ioi x, ouW b t * (1 + t) ^ k ≤ ouW b x * (1 + x) ^ k * h (t - x) := by
    intro t ht
    have ht' : x < t := ht
    have h1 : ouW b t ≤ ouW b x * ouW b (t - x) := by
      unfold ouW; rw [← exp_add, exp_le_exp]
      nlinarith [mul_nonneg (mul_nonneg hb.le hx) (sub_nonneg.mpr ht'.le)]
    have h2 : (1 + t) ^ k ≤ (1 + x) ^ k * (1 + (t - x)) ^ k := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by nlinarith) k
    simp only [hh]
    calc ouW b t * (1 + t) ^ k ≤ (ouW b x * ouW b (t - x)) * ((1 + x) ^ k * (1 + (t - x)) ^ k) :=
          mul_le_mul h1 h2 (pow_nonneg (by linarith) k)
            (by have := ouW_pos b x; have := ouW_pos b (t - x); positivity)
      _ = ouW b x * (1 + x) ^ k * (ouW b (t - x) * (1 + (t - x)) ^ k) := by ring
  calc ∫ t in Ioi x, ouW b t * (1 + t) ^ k ≤ ∫ t in Ioi x, ouW b x * (1 + x) ^ k * h (t - x) :=
        setIntegral_mono_on (hI.mono_set (Ioi_subset_Ioi hx)) (hIx.const_mul _) measurableSet_Ioi hle
    _ = ouW b x * (1 + x) ^ k * ∫ s in Ioi 0, ouW b s * (1 + s) ^ k := by
        rw [integral_const_mul, hshift]

end Domain

/-! ### Eigenvectors of the natural realization: regularity and polynomial growth -/

section Eigen

variable {b : ℝ} {hb : 0 < b} {ν : ℝ} {V : ℝ → ℝ} {hV : Measurable V} {K : ℝ} {hK0 : 0 ≤ K}
  {hK : ∀ x, |V x| ≤ K}

/-- `(ouW b x)⁻¹ = e^{bx²/2}` has derivative `bx(ouW b x)⁻¹`. -/
lemma hasDerivAt_ouW_inv (b x : ℝ) :
    HasDerivAt (fun t => (ouW b t)⁻¹) (b * x * (ouW b x)⁻¹) x := by
  have := (hasDerivAt_ouW b x).inv (ouW_pos b x).ne'
  refine this.congr_deriv ?_
  have := (ouW_pos b x).ne'
  field_simp

/-- **The eigenvector's representative is `C²`**: `ŷ'' = bxŷ' + ν⁻¹(λ - V)ŷ` on `(0, ∞)` for a
real eigenvalue `λ` and continuous `V`. -/
lemma eigen_deriv2 (hν : 0 < ν) (hVc : Continuous V) (l : ℝ) (u : ouDomain hb)
    (hu : fuelOp hb ν V hV hK0 hK u = (l : ℂ) • (u : Lp ℂ 2 (ouMeasure b))) {x : ℝ}
    (hx : 0 < x) :
    HasDerivAt (ouRepD hb u) (((b * x : ℝ) : ℂ) * ouRepD hb u x +
      ((ν⁻¹ * (l - V x) : ℝ) : ℂ) * ouRep hb (u : Lp ℂ 2 (ouMeasure b)) x) x := by
  have hyc : ContinuousOn (ouRep hb (u : Lp ℂ 2 (ouMeasure b))) (Ici 0) :=
    (ouRep_spec hb (mem_formDomain_of_ouDomain hb u)).1
  have hgc : ContinuousOn (fun t => (ouW b t : ℂ) * (((ν : ℂ)⁻¹ * ((l : ℂ) - V t)) *
      ouRep hb (u : Lp ℂ 2 (ouMeasure b)) t)) (Ici 0) := by
    refine ((Complex.continuous_ofReal.comp (continuous_ouW b)).continuousOn).mul ?_
    refine ContinuousOn.mul ?_ hyc
    exact (continuous_const.mul (continuous_const.sub
      (Complex.continuous_ofReal.comp hVc))).continuousOn
  have hΦ := intervalIntegral.integral_hasDerivAt_right
    ((hgc.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hx.le)
    ((hgc.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi x hx)
    (hgc.continuousAt (Ici_mem_nhds hx))
  have hW := (hasDerivAt_ouW_inv b x).ofReal_comp
  have hprod := hW.fun_mul hΦ
  have heq : ouRepD hb u =ᶠ[𝓝 x] fun t => (((ouW b t)⁻¹ : ℝ) : ℂ) *
      ∫ s in (0 : ℝ)..t, (ouW b s : ℂ) * (((ν : ℂ)⁻¹ * ((l : ℂ) - V s)) *
        ouRep hb (u : Lp ℂ 2 (ouMeasure b)) s) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    rw [← eigen_flux hν (l : ℂ) u hu (le_of_lt ht), Complex.ofReal_inv, ← mul_assoc,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (ouW_pos b t).ne'), one_mul]
  refine (hprod.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [← eigen_flux hν (l : ℂ) u hu hx.le]
  have hw : (ouW b x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ouW_pos b x).ne'
  have hν' : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν.ne'
  push_cast
  field_simp

/-- A real-linear functional `L` (`re` or `im`) applied to the eigenvector's representative: the
`C²` real solution of `y'' = bxy' + ν⁻¹(λ - V)y`. -/
lemma eigen_comp_deriv2 (hν : 0 < ν) (hVc : Continuous V) (l : ℝ) (u : ouDomain hb)
    (hu : fuelOp hb ν V hV hK0 hK u = (l : ℂ) • (u : Lp ℂ 2 (ouMeasure b))) (L : ℂ →L[ℝ] ℝ)
    (hL : ∀ (r : ℝ) (z : ℂ), L ((r : ℂ) * z) = r * L z) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => L (ouRepD hb u t)) (b * x * L (ouRepD hb u x) +
      ν⁻¹ * (l - V x) * L (ouRep hb (u : Lp ℂ 2 (ouMeasure b)) x)) x := by
  have := L.hasFDerivAt.comp_hasDerivAt x (eigen_deriv2 hν hVc l u hu hx)
  refine this.congr_deriv ?_
  simp only [map_add, hL]

lemma comp_hasDerivAt (L : ℂ →L[ℝ] ℝ) {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun t => L (f t)) (L f') x :=
  L.hasFDerivAt.comp_hasDerivAt x h

/-- **Polynomial growth of a component of the eigenvector** (the comparison argument). -/
lemma eigen_comp_poly (hν : 0 < ν) (hVc : Continuous V) (l : ℝ) (u : ouDomain hb)
    (hu : fuelOp hb ν V hV hK0 hK u = (l : ℂ) • (u : Lp ℂ 2 (ouMeasure b))) (L : ℂ →L[ℝ] ℝ)
    (hL : ∀ (r : ℝ) (z : ℂ), L ((r : ℂ) * z) = r * L z) (hL1 : ∀ z, |L z| ≤ ‖z‖) :
    ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧ ∀ x, 0 ≤ x →
      |L (ouRep hb (u : Lp ℂ 2 (ouMeasure b)) x)| ≤ C * (1 + x) ^ k := by
  obtain ⟨hyc, hrep, -, -⟩ := ouRep_spec hb (mem_formDomain_of_ouDomain hb u)
  obtain ⟨-, -, hd, -⟩ := ouRep_domain hb u
  refine ode_poly_bound hb (K := ν⁻¹ * (|l| + K)) (Q := fun x => ν⁻¹ * (l - V x))
    (L.continuous.comp_continuousOn hyc) (fun x hx => comp_hasDerivAt L (hd x hx))
    (fun x hx => eigen_comp_deriv2 hν hVc l u hu L hL hx) (fun x => ?_)
    (integrableOn_ouW_comp_sq hb _ hrep hyc L hL1)
  rw [abs_mul, abs_of_pos (inv_pos.mpr hν)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hν.le)
  exact (abs_sub _ _).trans (by linarith [hK x])

lemma reCLM_ofReal_mul (r : ℝ) (z : ℂ) : Complex.reCLM ((r : ℂ) * z) = r * Complex.reCLM z := by
  simp [Complex.reCLM_apply]

lemma imCLM_ofReal_mul (r : ℝ) (z : ℂ) : Complex.imCLM ((r : ℂ) * z) = r * Complex.imCLM z := by
  simp [Complex.imCLM_apply]

/-- **Every natural eigenfunction grows at most polynomially**: `‖ŷ(x)‖ ≤ C(1 + x)ᵏ`. -/
theorem eigen_poly_bound (hν : 0 < ν) (hVc : Continuous V) (l : ℝ) (u : ouDomain hb)
    (hu : fuelOp hb ν V hV hK0 hK u = (l : ℂ) • (u : Lp ℂ 2 (ouMeasure b))) :
    ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧ ∀ x, 0 ≤ x →
      ‖ouRep hb (u : Lp ℂ 2 (ouMeasure b)) x‖ ≤ C * (1 + x) ^ k := by
  obtain ⟨C₁, k₁, hC₁, h₁⟩ := eigen_comp_poly hν hVc l u hu Complex.reCLM reCLM_ofReal_mul
    (fun z => by rw [Complex.reCLM_apply]; exact Complex.abs_re_le_norm z)
  obtain ⟨C₂, k₂, hC₂, h₂⟩ := eigen_comp_poly hν hVc l u hu Complex.imCLM imCLM_ofReal_mul
    (fun z => by rw [Complex.imCLM_apply]; exact Complex.abs_im_le_norm z)
  refine ⟨C₁ + C₂, k₁ + k₂, by positivity, fun x hx => ?_⟩
  have hx1 : 1 ≤ 1 + x := by linarith
  have e1 := h₁ x hx
  have e2 := h₂ x hx
  rw [Complex.reCLM_apply] at e1
  rw [Complex.imCLM_apply] at e2
  have p1 : (1 + x) ^ k₁ ≤ (1 + x) ^ (k₁ + k₂) := pow_le_pow_right₀ hx1 (by omega)
  have p2 : (1 + x) ^ k₂ ≤ (1 + x) ^ (k₁ + k₂) := pow_le_pow_right₀ hx1 (by omega)
  calc ‖ouRep hb (u : Lp ℂ 2 (ouMeasure b)) x‖ ≤
        |(ouRep hb (u : Lp ℂ 2 (ouMeasure b)) x).re| + |(ouRep hb (u : Lp ℂ 2 (ouMeasure b)) x).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ ≤ C₁ * (1 + x) ^ k₁ + C₂ * (1 + x) ^ k₂ := add_le_add e1 e2
    _ ≤ C₁ * (1 + x) ^ (k₁ + k₂) + C₂ * (1 + x) ^ (k₁ + k₂) :=
        add_le_add (mul_le_mul_of_nonneg_left p1 hC₁) (mul_le_mul_of_nonneg_left p2 hC₂)
    _ = (C₁ + C₂) * (1 + x) ^ (k₁ + k₂) := by ring

/-- **The derivative of a natural eigenfunction grows at most polynomially** (backward flux and
the Gaussian tail estimate). -/
theorem eigen_deriv_poly_bound (hν : 0 < ν) (hVc : Continuous V) (l : ℝ) (u : ouDomain hb)
    (hu : fuelOp hb ν V hV hK0 hK u = (l : ℂ) • (u : Lp ℂ 2 (ouMeasure b))) :
    ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧ ∀ x, 0 ≤ x → ‖ouRepD hb u x‖ ≤ C * (1 + x) ^ k := by
  obtain ⟨C, k, hC, hbd⟩ := eigen_poly_bound hν hVc l u hu
  obtain ⟨-, hrep, -, -⟩ := ouRep_spec hb (mem_formDomain_of_ouDomain hb u)
  have hfin := isFiniteMeasure_ouMeasure hb
  set N := ∫ s in Ioi 0, ouW b s * (1 + s) ^ k with hN
  have hN0 : 0 ≤ N := setIntegral_nonneg measurableSet_Ioi fun s hs => by
    have := ouW_pos b s; have : (0 : ℝ) < s := hs; positivity
  set κ := ν⁻¹ * (|l| + K) with hκ
  have hκ0 : 0 ≤ κ := by have := abs_nonneg l; positivity
  refine ⟨κ * C * N, k, by positivity, fun x hx => ?_⟩
  have hflux := ouRep_backward_flux hb u hx
  -- `𝒜u = ν⁻¹(λ - V)ŷ` almost everywhere on `(0, ∞)`
  have hν' : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν.ne'
  have hgen : ouGen hb u = (ν : ℂ)⁻¹ • ((l : ℂ) • (u : Lp ℂ 2 (ouMeasure b)) -
      mulOp V hV hK0 hK (u : Lp ℂ 2 (ouMeasure b))) := by
    rw [fuelOp] at hu
    rw [← hu, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hν', one_smul]
  have hae : ((ouGen hb u : Lp ℂ 2 (ouMeasure b)) : ℝ → ℂ) =ᵐ[ouMeasure b]
      fun t => ((ν : ℂ)⁻¹ * ((l : ℂ) - V t)) * ouRep hb (u : Lp ℂ 2 (ouMeasure b)) t := by
    rw [hgen]
    filter_upwards [Lp.coeFn_smul ((ν : ℂ)⁻¹) ((l : ℂ) • (u : Lp ℂ 2 (ouMeasure b)) -
        mulOp V hV hK0 hK (u : Lp ℂ 2 (ouMeasure b))),
      Lp.coeFn_sub ((l : ℂ) • (u : Lp ℂ 2 (ouMeasure b)))
        (mulOp V hV hK0 hK (u : Lp ℂ 2 (ouMeasure b))),
      Lp.coeFn_smul (l : ℂ) (u : Lp ℂ 2 (ouMeasure b)),
      mulOp_ae V hV hK0 hK (u : Lp ℂ 2 (ouMeasure b)), hrep] with t h1 h2 h3 h4 h5
    rw [h1, Pi.smul_apply, h2, Pi.sub_apply, h3, Pi.smul_apply, h4, h5, smul_eq_mul, smul_eq_mul]
    ring
  have hae' : ∀ᵐ t ∂(volume.restrict (Ioi x)), ‖(ouW b t : ℂ) * (ouGen hb u : ℝ → ℂ) t‖ ≤
      κ * C * (ouW b t * (1 + t) ^ k) := by
    have h1 := ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi hx) ((ouMeasure_ac b).ae_le hae)
    filter_upwards [h1, ae_restrict_mem measurableSet_Ioi] with t ht ht'
    have ht0 : 0 ≤ t := hx.trans (le_of_lt ht')
    rw [ht, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ouW_pos b t), norm_mul,
      norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν]
    have hlV : ‖(l : ℂ) - (V t : ℂ)‖ ≤ |l| + K := by
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      linarith [hK t]
    have hy := hbd t ht0
    have hw := ouW_pos b t
    calc ouW b t * (ν⁻¹ * ‖(l : ℂ) - (V t : ℂ)‖ * ‖ouRep hb (u : Lp ℂ 2 (ouMeasure b)) t‖) ≤
          ouW b t * (ν⁻¹ * (|l| + K) * (C * (1 + t) ^ k)) := by
          refine mul_le_mul_of_nonneg_left ?_ hw.le
          exact mul_le_mul (mul_le_mul_of_nonneg_left hlV (inv_nonneg.mpr hν.le)) hy
            (norm_nonneg _) (by positivity)
      _ = κ * C * (ouW b t * (1 + t) ^ k) := by rw [hκ]; ring
  have hI : IntegrableOn (fun t => ouW b t * (1 + t) ^ k) (Ioi x) := by
    have hm : MemLp (fun s : ℝ => (1 + s) ^ k) 2 (ouMeasure b) :=
      memLp_of_poly_growth hb (by fun_prop) (C := 1) (k := k) fun s hs => by
        rw [one_mul, abs_of_nonneg (by positivity)]
    exact (integrableOn_ouW_mul hb (hm.integrable one_le_two)).mono_set (Ioi_subset_Ioi hx)
  have hbound := norm_integral_le_of_norm_le (hI.const_mul (κ * C)) hae'
  rw [integral_const_mul] at hbound
  have htail := gauss_poly_tail hb k hx
  have hw := ouW_pos b x
  have h1 : ouW b x * ‖ouRepD hb u x‖ ≤ κ * C * (ouW b x * (1 + x) ^ k * N) := by
    have := congrArg norm hflux
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw, norm_neg] at this
    rw [this]
    exact hbound.trans (mul_le_mul_of_nonneg_left htail (by positivity))
  have h2 : ouW b x * ‖ouRepD hb u x‖ ≤ ouW b x * (κ * C * N * (1 + x) ^ k) := by
    calc ouW b x * ‖ouRepD hb u x‖ ≤ κ * C * (ouW b x * (1 + x) ^ k * N) := h1
      _ = ouW b x * (κ * C * N * (1 + x) ^ k) := by ring
  exact le_of_mul_le_mul_left h2 hw

end Eigen

/-! ### Natural eigenfunctions are common eigenfunctions -/

section Transfer

variable {b : ℝ} {hb : 0 < b} {ν : ℝ} {V : ℝ → ℝ} {hV : Measurable V} {K : ℝ} {hK0 : 0 ≤ K}
  {hK : ∀ x, |V x| ≤ K}

/-- **A component of a natural eigenfunction is a classical Neumann function of polynomial
growth** (`C²`, `y'(0) = 0`, `y'' = bxy' + ν⁻¹(λ - V)y`). -/
theorem eigen_classical (hν : 0 < ν) (hVc : Continuous V) (l : ℝ) (u : ouDomain hb)
    (hu : fuelOp hb ν V hV hK0 hK u = (l : ℂ) • (u : Lp ℂ 2 (ouMeasure b))) (L : ℂ →L[ℝ] ℝ)
    (hL : ∀ (r : ℝ) (z : ℂ), L ((r : ℂ) * z) = r * L z) (hL1 : ∀ z, |L z| ≤ ‖z‖) :
    ClassicalNeumann (fun x => L (ouRep hb (u : Lp ℂ 2 (ouMeasure b)) x))
      (fun x => L (ouRepD hb u x))
      (fun x => b * x * L (ouRepD hb u x) +
        ν⁻¹ * (l - V x) * L (ouRep hb (u : Lp ℂ 2 (ouMeasure b)) x)) where
  deriv1 x hx := comp_hasDerivAt L ((ouRep_domain hb u).2.2.1 x hx)
  deriv2 x hx := eigen_comp_deriv2 hν hVc l u hu L hL hx
  cont0 := L.continuous.comp_continuousOn (ouRep_spec hb (mem_formDomain_of_ouDomain hb u)).1
  cont1 := L.continuous.comp_continuousOn (ouRep_domain hb u).1
  cont2 := by
    have h0 := L.continuous.comp_continuousOn (ouRep_spec hb (mem_formDomain_of_ouDomain hb u)).1
    have h1 := L.continuous.comp_continuousOn (ouRep_domain hb u).1
    exact ((continuous_const.mul continuous_id).continuousOn.mul h1).add
      ((continuous_const.mul (continuous_const.sub hVc)).continuousOn.mul h0)
  neumann := by
    show L (ouRepD hb u 0) = 0
    rw [(ouRep_domain hb u).2.1, map_zero]
  growth := by
    obtain ⟨C₀, k₀, hC₀, h₀⟩ := eigen_poly_bound hν hVc l u hu
    obtain ⟨C₁, k₁, hC₁, h₁⟩ := eigen_deriv_poly_bound hν hVc l u hu
    have hκ : 0 ≤ ν⁻¹ * (|l| + K) := by have := abs_nonneg l; have := inv_pos.mpr hν; positivity
    refine ⟨C₀ + C₁ + b * C₁ + ν⁻¹ * (|l| + K) * C₀, k₀ + k₁ + 1, fun x hx => ⟨?_, ?_, ?_⟩⟩
    all_goals
      have hx1 : 1 ≤ 1 + x := by linarith
      have p0 : (1 + x) ^ k₀ ≤ (1 + x) ^ (k₀ + k₁ + 1) := pow_le_pow_right₀ hx1 (by omega)
      have p1 : (1 + x) ^ k₁ ≤ (1 + x) ^ (k₀ + k₁ + 1) := pow_le_pow_right₀ hx1 (by omega)
      have p2 : x * (1 + x) ^ k₁ ≤ (1 + x) ^ (k₀ + k₁ + 1) := by
        calc x * (1 + x) ^ k₁ ≤ (1 + x) ^ (k₁ + 1) := by
              rw [pow_succ]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + x) k₁]
          _ ≤ _ := pow_le_pow_right₀ hx1 (by omega)
      have hP : 0 ≤ (1 + x) ^ (k₀ + k₁ + 1) := by positivity
      have e0 := (hL1 _).trans (h₀ x hx.le)
      have e1 := (hL1 _).trans (h₁ x hx.le)
    · nlinarith [mul_le_mul_of_nonneg_left p0 hC₀, mul_nonneg hC₁ hP, mul_nonneg (mul_nonneg hb.le hC₁) hP,
        mul_nonneg (mul_nonneg hκ hC₀) hP]
    · nlinarith [mul_le_mul_of_nonneg_left p1 hC₁, mul_nonneg hC₀ hP, mul_nonneg (mul_nonneg hb.le hC₁) hP,
        mul_nonneg (mul_nonneg hκ hC₀) hP]
    · have hlV : |ν⁻¹ * (l - V x)| ≤ ν⁻¹ * (|l| + K) := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hν)]
        refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith [hK x])) (inv_nonneg.mpr hν.le)
      have t1 : |b * x * L (ouRepD hb u x)| ≤ b * C₁ * (1 + x) ^ (k₀ + k₁ + 1) := by
        rw [abs_mul, abs_mul, abs_of_pos hb, abs_of_pos hx]
        calc b * x * |L (ouRepD hb u x)| ≤ b * x * (C₁ * (1 + x) ^ k₁) :=
              mul_le_mul_of_nonneg_left e1 (by positivity)
          _ = b * C₁ * (x * (1 + x) ^ k₁) := by ring
          _ ≤ b * C₁ * (1 + x) ^ (k₀ + k₁ + 1) :=
              mul_le_mul_of_nonneg_left p2 (by positivity)
      have t2 : |ν⁻¹ * (l - V x) * L (ouRep hb (u : Lp ℂ 2 (ouMeasure b)) x)| ≤
          ν⁻¹ * (|l| + K) * C₀ * (1 + x) ^ (k₀ + k₁ + 1) := by
        rw [abs_mul]
        calc |ν⁻¹ * (l - V x)| * |L (ouRep hb (u : Lp ℂ 2 (ouMeasure b)) x)| ≤
              ν⁻¹ * (|l| + K) * (C₀ * (1 + x) ^ k₀) :=
              mul_le_mul hlV e0 (abs_nonneg _) hκ
          _ ≤ ν⁻¹ * (|l| + K) * (C₀ * (1 + x) ^ (k₀ + k₁ + 1)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left p0 hC₀) hκ
          _ = ν⁻¹ * (|l| + K) * C₀ * (1 + x) ^ (k₀ + k₁ + 1) := by ring
      have t3 := abs_add_le (b * x * L (ouRepD hb u x))
        (ν⁻¹ * (l - V x) * L (ouRep hb (u : Lp ℂ 2 (ouMeasure b)) x))
      nlinarith [mul_nonneg hC₀ hP, mul_nonneg hC₁ hP]

/-- **`T_m` on a classical eigenfunction**: if `φ'' = bxφ' + ν⁻¹(λ - V)φ` with `νb = a`, then
`T_mφ = λφ` in the common space. -/
theorem commonOp_classical_eigen {a : ℝ} (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (hab : ν * b = a) (l : ℝ) {φ φ₁ : ℝ → ℝ}
    (h : ClassicalNeumann φ φ₁ (fun x => b * x * φ₁ x + ν⁻¹ * (l - V x) * φ x)) :
    commonOp ha hν1 hν2 V hV hK0 hK ⟨h.toH ha, h.mem_ouDomain ha⟩ = (l : ℂ) • h.toH ha := by
  have hν : 0 < ν := by linarith
  rw [commonOp_classical_toLp]
  apply Lp.ext
  filter_upwards [(memLp_complex (h.memLpT ha hV hK ν)).coeFn_toLp,
    Lp.coeFn_smul (l : ℂ) (h.toH ha), (memLp_complex (h.memLp0 ha)).coeFn_toLp] with x h1 h2 h3
  rw [h1, h2, Pi.smul_apply, show ((h.toH ha : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) x = ((φ x : ℝ) : ℂ)
    from h3, smul_eq_mul]
  have e : ν * (b * x * φ₁ x + ν⁻¹ * (l - V x) * φ x) - a * x * φ₁ x + V x * φ x = l * φ x := by
    rw [← hab]; field_simp; ring
  rw [e]; push_cast; ring

/-- **Natural eigenvectors are common eigenvectors** (Step 3 of the proof of Theorem
`fuelv4:theorem`): if `T_νu = λu` on `X_ν` (`λ` real, `V` continuous, `νb = a`), the classical
representative of `u` defines `w` in the common domain with `T_mw = λw`, `w = u` almost everywhere
on `(0, ∞)`, and `w ≠ 0` when `u ≠ 0`. -/
theorem natural_eigen_common {a : ℝ} (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (hab : ν * b = a) (hVc : Continuous V) (l : ℝ) (u : ouDomain hb)
    (hu : fuelOp hb ν V hV hK0 hK u = (l : ℂ) • (u : Lp ℂ 2 (ouMeasure b))) :
    ∃ w : ouDomain ha,
      commonOp ha hν1 hν2 V hV hK0 hK w = (l : ℂ) • (w : Lp ℂ 2 (ouMeasure a)) ∧
      ((w : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)]
        ((u : Lp ℂ 2 (ouMeasure b)) : ℝ → ℂ) ∧
      ((u : Lp ℂ 2 (ouMeasure b)) ≠ 0 → (w : Lp ℂ 2 (ouMeasure a)) ≠ 0) := by
  have hν : 0 < ν := by linarith
  have hR := eigen_classical hν hVc l u hu Complex.reCLM reCLM_ofReal_mul
    (fun z => by rw [Complex.reCLM_apply]; exact Complex.abs_re_le_norm z)
  have hI := eigen_classical hν hVc l u hu Complex.imCLM imCLM_ofReal_mul
    (fun z => by rw [Complex.imCLM_apply]; exact Complex.abs_im_le_norm z)
  set wR : ouDomain ha := ⟨hR.toH ha, hR.mem_ouDomain ha⟩ with hwR
  set wI : ouDomain ha := ⟨hI.toH ha, hI.mem_ouDomain ha⟩ with hwI
  have hTR : commonOp ha hν1 hν2 V hV hK0 hK wR = (l : ℂ) • (wR : Lp ℂ 2 (ouMeasure a)) :=
    commonOp_classical_eigen ha hν1 hν2 hab l hR
  have hTI : commonOp ha hν1 hν2 V hV hK0 hK wI = (l : ℂ) • (wI : Lp ℂ 2 (ouMeasure a)) :=
    commonOp_classical_eigen ha hν1 hν2 hab l hI
  -- the representative of `w = w_R + i w_I`
  have hwae : (((wR + Complex.I • wI : ouDomain ha) : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ)
      =ᵐ[ouMeasure a] ouRep hb (u : Lp ℂ 2 (ouMeasure b)) := by
    filter_upwards [Lp.coeFn_add (wR : Lp ℂ 2 (ouMeasure a)) (Complex.I • (wI : Lp ℂ 2 (ouMeasure a))),
      Lp.coeFn_smul Complex.I (wI : Lp ℂ 2 (ouMeasure a)),
      (memLp_complex (hR.memLp0 ha)).coeFn_toLp, (memLp_complex (hI.memLp0 ha)).coeFn_toLp]
      with x h1 h2 h3 h4
    rw [Submodule.coe_add, Submodule.coe_smul, h1, Pi.add_apply, h2, Pi.smul_apply,
      show ((wR : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) x = _ from h3,
      show ((wI : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) x = _ from h4, smul_eq_mul]
    simp only [Complex.reCLM_apply, Complex.imCLM_apply]
    conv_rhs => rw [← Complex.re_add_im (ouRep hb (u : Lp ℂ 2 (ouMeasure b)) x)]
    ring
  obtain ⟨-, hrep, -, -⟩ := ouRep_spec hb (mem_formDomain_of_ouDomain hb u)
  have hwu : (((wR + Complex.I • wI : ouDomain ha) : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ)
      =ᵐ[volume.restrict (Ioi 0)] ((u : Lp ℂ 2 (ouMeasure b)) : ℝ → ℂ) := by
    filter_upwards [(ouMeasure_ac a).ae_le hwae, (ouMeasure_ac b).ae_le hrep] with x h1 h2
    rw [h1, h2]
  refine ⟨wR + Complex.I • wI, ?_, hwu, fun hu0 hw0 => hu0 ?_⟩
  · rw [commonOp_add, commonOp_smul, hTR, hTI, Submodule.coe_add, Submodule.coe_smul, smul_add,
      smul_comm Complex.I (l : ℂ)]
  · rw [Lp.eq_zero_iff_ae_eq_zero] at hw0 ⊢
    have h1 : ((u : Lp ℂ 2 (ouMeasure b)) : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)] 0 := by
      filter_upwards [hwu, (ouMeasure_ac a).ae_le hw0] with x h1 h2
      rw [← h1, h2]
    exact (ouMeasure_ac' b).ae_le h1

end Transfer

end ThermoBlowup
