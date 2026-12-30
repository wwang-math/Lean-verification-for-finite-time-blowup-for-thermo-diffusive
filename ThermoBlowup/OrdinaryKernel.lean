import ThermoBlowup.DriftKernel

/-!
# Ordinary kernels, paired inputs and the dyadic machinery: `ordinarykernelv4:bands`,
`ordinarykernelv4:theorem`, `ordinarykernelv4:field`, `pairmeasurev4:lemma`, `v3:dyadic-lemma`,
`v3:regularizer`, `frozenallv4:kernel`

* `half_line_sobolev`: `V(x)⁴ ≤ 4(∫_x^RV²)(∫_x^RV'²)` for `V(R) = 0` (the one-dimensional Sobolev
  inequality used in `ordinarykernelv4:bands` and `outerdiagv4:moments`).
* `band_ratio`: `√P R^{-9/16} ≤ C^{3/16}P^{7/8}R^{-3/4}` for `R ≤ CP²` (`ordinarykernelv4:bands`).
* `pow_exp_le_factorial`: `t^qe^{-kt} ≤ q!/k^q`, and `moment_weight_le`
  (`|t|^qe^{ca|t|} ≤ (q!/((b - c)a)^q)e^{ba|t|}`), which turn the `e^{ba|t|}` bound into the time
  moments (`ordinarykernelv4:theorem`, `frozenallv4:kernel`, `v3:dyadic-lemma`).
* `field_prep_chain` (`ordinarykernelv4:field`).
* `causal_filter_deriv` (`k' = j - ϖk`), `gamma_moment` (`∫_0^∞t^qe^{-κt} = q!/κ^{q+1}`)
  (`pairmeasurev4:lemma`).
* `band_profile_sup`, `band_profile_integral`, `band_pointwise` (`v3:dyadic-lemma`).
* `regularizer_pointwise`, `regularizer_counterexample` (`v3:regularizer`).
-/

open Real Set MeasureTheory Filter Topology

namespace ThermoBlowup

/-! ### The one-dimensional Sobolev inequality -/

/-- **The half-line Sobolev inequality.** For `C¹` functions with `V(R) = 0` and `x ≤ R`,
`V(x)⁴ ≤ 4(∫_x^RV²)(∫_x^RV'²)`, i.e. `|V(x)|² ≤ 2‖V‖‖V'‖`. -/
theorem half_line_sobolev {x R : ℝ} (hxR : x ≤ R) {V V' : ℝ → ℝ}
    (hV : ∀ t, HasDerivAt V (V' t) t) (hc : Continuous V') (hR0 : V R = 0) :
    V x ^ 4 ≤ 4 * ((∫ t in x..R, V t ^ 2) * ∫ t in x..R, V' t ^ 2) := by
  have cV : Continuous V := continuous_iff_continuousAt.mpr fun t => (hV t).continuousAt
  have hd : ∀ t, HasDerivAt (fun t => V t ^ 2) (2 * (V t * V' t)) t := by
    intro t
    have h := (hV t).mul (hV t)
    convert h using 1
    · funext s; simp [sq]
    · ring
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((continuous_const.mul (cV.mul hc)).intervalIntegrable x R)
  rw [intervalIntegral.integral_const_mul, hR0] at hint
  have hcs := interval_cs hxR (φ := V) (ψ := V') (w := fun _ => 1) cV.continuousOn
    hc.continuousOn continuousOn_const fun _ _ => zero_le_one
  simp only [mul_one] at hcs
  have e : V x ^ 2 = -(2 * ∫ t in x..R, V t * V' t) := by
    have : (0 : ℝ) ^ 2 = 0 := by norm_num
    linarith
  have e2 : V x ^ 4 = (V x ^ 2) ^ 2 := by ring
  rw [e2, e]
  nlinarith

/-! ### Lemma `ordinarykernelv4:bands` -/

/-- **Lemma `ordinarykernelv4:bands`, the lower-range ratio.** If `0 < R ≤ CP²` (`C, P > 0`), then
`P^{1/2}R^{-9/16} ≤ C^{3/16}P^{7/8}R^{-3/4}`: the second observation term is dominated. -/
theorem band_ratio {P R C : ℝ} (hP : 0 < P) (hR : 0 < R) (hC : 0 < C) (hRC : R ≤ C * P ^ 2) :
    P ^ ((1 : ℝ) / 2) * R ^ (-(9 : ℝ) / 16) ≤
      C ^ ((3 : ℝ) / 16) * P ^ ((7 : ℝ) / 8) * R ^ (-(3 : ℝ) / 4) := by
  have h1 : R ^ ((3 : ℝ) / 16) ≤ (C * P ^ 2) ^ ((3 : ℝ) / 16) :=
    Real.rpow_le_rpow hR.le hRC (by norm_num)
  have h2 : (C * P ^ 2) ^ ((3 : ℝ) / 16) = C ^ ((3 : ℝ) / 16) * P ^ ((3 : ℝ) / 8) := by
    rw [Real.mul_rpow hC.le (by positivity), ← Real.rpow_natCast P 2, ← Real.rpow_mul hP.le]
    norm_num
  have e1 : R ^ (-(9 : ℝ) / 16) = R ^ (-(3 : ℝ) / 4) * R ^ ((3 : ℝ) / 16) := by
    rw [← Real.rpow_add hR]; norm_num
  have e2 : P ^ ((7 : ℝ) / 8) = P ^ ((1 : ℝ) / 2) * P ^ ((3 : ℝ) / 8) := by
    rw [← Real.rpow_add hP]; norm_num
  rw [e1, e2]
  have hA : 0 ≤ P ^ ((1 : ℝ) / 2) * R ^ (-(3 : ℝ) / 4) := by positivity
  calc P ^ ((1 : ℝ) / 2) * (R ^ (-(3 : ℝ) / 4) * R ^ ((3 : ℝ) / 16))
      = P ^ ((1 : ℝ) / 2) * R ^ (-(3 : ℝ) / 4) * R ^ ((3 : ℝ) / 16) := by ring
    _ ≤ P ^ ((1 : ℝ) / 2) * R ^ (-(3 : ℝ) / 4) * (C ^ ((3 : ℝ) / 16) * P ^ ((3 : ℝ) / 8)) :=
        mul_le_mul_of_nonneg_left (h1.trans h2.le) hA
    _ = C ^ ((3 : ℝ) / 16) * (P ^ ((1 : ℝ) / 2) * P ^ ((3 : ℝ) / 8)) * R ^ (-(3 : ℝ) / 4) := by
        ring

/-! ### Time moments from exponential weights -/

/-- `t^qe^{-kt} ≤ q!/k^q` for `t ≥ 0`, `k > 0`. -/
theorem pow_exp_le_factorial {t k : ℝ} (ht : 0 ≤ t) (hk : 0 < k) (q : ℕ) :
    t ^ q * Real.exp (-(k * t)) ≤ q.factorial / k ^ q := by
  have h := Real.pow_div_factorial_le_exp (k * t) (mul_nonneg hk.le ht) q
  have hf : (0 : ℝ) < q.factorial := by exact_mod_cast Nat.factorial_pos q
  have hE := Real.exp_pos (k * t)
  rw [div_le_iff₀ hf] at h
  rw [le_div_iff₀ (by positivity), Real.exp_neg]
  have e : t ^ q * (Real.exp (k * t))⁻¹ * k ^ q = (k * t) ^ q * (Real.exp (k * t))⁻¹ := by
    rw [mul_pow]; ring
  rw [e, mul_inv_le_iff₀ hE]
  linarith

/-- **Theorems `ordinarykernelv4:theorem`, `frozenallv4:kernel`, Lemma `v3:dyadic-lemma`: the time
moments.** For `0 ≤ c < b`, `a > 0`: `|t|^qe^{ca|t|} ≤ (q!/((b - c)a)^q)e^{ba|t|}`. -/
theorem moment_weight_le {t a b c : ℝ} (ha : 0 < a) (hcb : c < b) (q : ℕ) :
    |t| ^ q * Real.exp (c * a * |t|) ≤ q.factorial / ((b - c) * a) ^ q * Real.exp (b * a * |t|) := by
  have hk : 0 < (b - c) * a := mul_pos (by linarith) ha
  have h := pow_exp_le_factorial (abs_nonneg t) hk q
  have e : Real.exp (c * a * |t|) = Real.exp (-((b - c) * a * |t|)) * Real.exp (b * a * |t|) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

/-! ### Corollary `ordinarykernelv4:field` -/

/-- **Corollary `ordinarykernelv4:field`, prepared and burning restrictions.** If
`‖K_Wg‖ ≤ k‖g‖_𝒳`, `‖g‖_𝒳 ≤ P^{-1/2}‖g‖_𝒢` and `‖C_rh‖_𝒳 ≤ CP‖h‖`, then
`‖K_Wg‖ ≤ kP^{-1/2}‖g‖_𝒢` and `‖K_WC_rh‖ ≤ kCP‖h‖`. -/
theorem field_prep_chain {Kg gX gG k sPinv KCh Ch h C P : ℝ} (hk : 0 ≤ k)
    (h1 : Kg ≤ k * gX) (h2 : gX ≤ sPinv * gG) (h3 : KCh ≤ k * Ch) (h4 : Ch ≤ C * P * h) :
    Kg ≤ k * sPinv * gG ∧ KCh ≤ k * (C * P) * h := by
  constructor
  · have := mul_le_mul_of_nonneg_left h2 hk
    linarith [show k * (sPinv * gG) = k * sPinv * gG by ring]
  · have := mul_le_mul_of_nonneg_left h4 hk
    linarith [show k * (C * P * h) = k * (C * P) * h by ring]

/-! ### Lemma `pairmeasurev4:lemma` -/

/-- **Lemma `pairmeasurev4:lemma`, the causal filter.** For continuous `j`,
`k(t) = ∫_{t₀}^te^{-ϖ(t-s)}j(s)ds` satisfies `k' = j - ϖk`. -/
theorem causal_filter_deriv {ϖ t₀ : ℝ} {j : ℝ → ℝ} (hj : Continuous j) (t : ℝ) :
    HasDerivAt (fun t => ∫ s in t₀..t, Real.exp (-(ϖ * (t - s))) * j s)
      (j t - ϖ * ∫ s in t₀..t, Real.exp (-(ϖ * (t - s))) * j s) t := by
  have hrep : (fun t => ∫ s in t₀..t, Real.exp (-(ϖ * (t - s))) * j s) =
      fun t => Real.exp (-(ϖ * t)) * ∫ s in t₀..t, Real.exp (ϖ * s) * j s := by
    funext t
    rw [← intervalIntegral.integral_const_mul]
    congr 1; funext s
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [hrep]
  have hc : Continuous fun s => Real.exp (ϖ * s) * j s := by fun_prop
  have h1 : HasDerivAt (fun t => ∫ s in t₀..t, Real.exp (ϖ * s) * j s)
      (Real.exp (ϖ * t) * j t) t := (hc.integral_hasStrictDerivAt t₀ t).hasDerivAt
  have h2 : HasDerivAt (fun t => Real.exp (-(ϖ * t))) (Real.exp (-(ϖ * t)) * (-(ϖ * 1))) t :=
    ((hasDerivAt_id' t).const_mul ϖ).neg.exp
  have h := h2.mul h1
  convert h using 1
  have e : Real.exp (-(ϖ * t)) * Real.exp (ϖ * t) = 1 := by rw [← Real.exp_add]; simp
  have hr : (∫ s in t₀..t, Real.exp (-(ϖ * (t - s))) * j s) =
      Real.exp (-(ϖ * t)) * ∫ s in t₀..t, Real.exp (ϖ * s) * j s := congrFun hrep t
  rw [hr]
  linear_combination (-j t) * e

/-- **Lemma `pairmeasurev4:lemma`, the moments of the continuous part.**
`∫_0^∞t^qe^{-κt}dt = q!/κ^{q+1}` for `κ > 0`. -/
theorem gamma_moment {κ : ℝ} (hκ : 0 < κ) (q : ℕ) :
    ∫ t in Ioi (0 : ℝ), t ^ q * Real.exp (-(κ * t)) = q.factorial / κ ^ (q + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (q : ℝ) + 1) (by positivity) hκ
  have e1 : ∫ t in Ioi (0 : ℝ), t ^ ((q : ℝ) + 1 - 1) * Real.exp (-(κ * t)) =
      ∫ t in Ioi (0 : ℝ), t ^ q * Real.exp (-(κ * t)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp only [add_sub_cancel_right, Real.rpow_natCast]
  rw [e1, Real.Gamma_nat_eq_factorial] at h
  rw [h, ← Real.rpow_natCast κ (q + 1), Nat.cast_add, Nat.cast_one, Real.div_rpow zero_le_one hκ.le,
    Real.one_rpow]
  ring

/-! ### Lemma `v3:dyadic-lemma` -/

/-- **Lemma `v3:dyadic-lemma`, the supremum.** `R|t|/(1 + (Rt)²) ≤ 1/2`. -/
theorem band_profile_sup (R t : ℝ) : |R * t| / (1 + (R * t) ^ 2) ≤ 1 / 2 := by
  rw [div_le_iff₀ (by positivity)]
  have h2 : (R * t) ^ 2 = |R * t| ^ 2 := (sq_abs _).symm
  nlinarith [sq_nonneg (|R * t| - 1)]

/-- **Lemma `v3:dyadic-lemma`, the `L¹` norm.** `∫_{-T}^T R/(1 + (Rt)²)dt = 2 arctan(RT) ≤ π`. -/
theorem band_profile_integral (R T : ℝ) :
    ∫ t in -T..T, R / (1 + (R * t) ^ 2) = 2 * Real.arctan (R * T) ∧
      2 * Real.arctan (R * T) ≤ π := by
  constructor
  · have hd : ∀ t, HasDerivAt (fun t => Real.arctan (R * t)) (R / (1 + (R * t) ^ 2)) t := by
      intro t
      have h := (Real.hasDerivAt_arctan (R * t)).comp t ((hasDerivAt_id' t).const_mul R)
      exact h.congr_deriv (by rw [mul_one, one_div_mul_eq_div])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((continuous_const.div (continuous_const.add ((continuous_const.mul continuous_id).pow 2))
        (fun t => by
          show (1 : ℝ) + (R * id t) ^ 2 ≠ 0
          have := sq_nonneg (R * id t)
          linarith) :
        Continuous fun t : ℝ => R / (1 + (R * t) ^ 2)).intervalIntegrable _ _)]
    rw [show R * -T = -(R * T) by ring, Real.arctan_neg]
    ring
  · have := Real.arctan_lt_pi_div_two (R * T)
    linarith

/-- **Lemma `v3:dyadic-lemma`, equation `v3:dyadic-pointwise`.** If `|g| ≤ X` and
`(Rt)²|g| ≤ X`, then `|g| ≤ 2X/(1 + (Rt)²)`. -/
theorem band_pointwise {g X R t : ℝ} (h1 : |g| ≤ X) (h2 : (R * t) ^ 2 * |g| ≤ X) :
    |g| ≤ 2 * X / (1 + (R * t) ^ 2) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-! ### Lemma `v3:regularizer` -/

section Regularizer

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Lemma `v3:regularizer`, equation `v3:regularizer-pointwise`.** If
`v e^{bav}‖K(v)‖ ≤ G` for `v > 0` and `λ + ba > 0`, then for `t > 0`
`t e^{bat}‖∫_0^∞e^{-λu}K(t + u)du‖ ≤ G/(λ + ba)`. -/
theorem regularizer_pointwise {K : ℝ → X} {G lam b a t : ℝ} (ht : 0 < t) (hG : 0 ≤ G)
    (hlb : 0 < lam + b * a) (hK : ∀ v, 0 < v → v * Real.exp (b * a * v) * ‖K v‖ ≤ G) :
    t * Real.exp (b * a * t) * ‖∫ u in Ioi (0 : ℝ), Real.exp (-(lam * u)) • K (t + u)‖ ≤
      G / (lam + b * a) := by
  have hT : 0 < t * Real.exp (b * a * t) := by positivity
  have hbound : ∀ u ∈ Ioi (0 : ℝ), ‖Real.exp (-(lam * u)) • K (t + u)‖ ≤
      G / (t * Real.exp (b * a * t)) * Real.exp ((-(lam + b * a)) * u) := by
    intro u hu
    have hu0 : 0 < u := hu
    have htu : 0 < t + u := by linarith
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h1 := hK (t + u) htu
    have hE := Real.exp_pos (b * a * (t + u))
    have h2 : ‖K (t + u)‖ ≤ G / ((t + u) * Real.exp (b * a * (t + u))) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have h3 : G / ((t + u) * Real.exp (b * a * (t + u))) ≤
        G / (t * Real.exp (b * a * (t + u))) := by
      apply div_le_div_of_nonneg_left hG (by positivity)
      exact mul_le_mul_of_nonneg_right (by linarith) hE.le
    have e : Real.exp (b * a * (t + u)) = Real.exp (b * a * t) * Real.exp (b * a * u) := by
      rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp (-(lam * u)) * (G / (t * Real.exp (b * a * (t + u)))) =
        G / (t * Real.exp (b * a * t)) * Real.exp ((-(lam + b * a)) * u) := by
      rw [e]
      have : Real.exp ((-(lam + b * a)) * u) = Real.exp (-(lam * u)) / Real.exp (b * a * u) := by
        rw [← Real.exp_sub]; ring_nf
      rw [this]
      field_simp
    calc Real.exp (-(lam * u)) * ‖K (t + u)‖
        ≤ Real.exp (-(lam * u)) * (G / (t * Real.exp (b * a * (t + u)))) :=
          mul_le_mul_of_nonneg_left (h2.trans h3) (Real.exp_pos _).le
      _ = G / (t * Real.exp (b * a * t)) * Real.exp ((-(lam + b * a)) * u) := e2
  have hint : IntegrableOn (fun u => G / (t * Real.exp (b * a * t)) *
      Real.exp (-(lam + b * a) * u)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 hlb).const_mul _
  have h := norm_integral_le_of_norm_le hint (ae_restrict_of_forall_mem measurableSet_Ioi hbound)
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -(lam + b * a) < 0) 0] at h
  have e : -Real.exp (-(lam + b * a) * 0) / -(lam + b * a) = 1 / (lam + b * a) := by
    simp only [mul_zero, Real.exp_zero]; field_simp
  rw [e] at h
  calc t * Real.exp (b * a * t) * ‖∫ u in Ioi (0 : ℝ), Real.exp (-(lam * u)) • K (t + u)‖
      ≤ t * Real.exp (b * a * t) * (G / (t * Real.exp (b * a * t)) * (1 / (lam + b * a))) :=
        mul_le_mul_of_nonneg_left h hT.le
    _ = G / (lam + b * a) := by field_simp

end Regularizer

/-- **Lemma `v3:regularizer`, the counterexample.** For `α < 1` and `r = λ + 2ba > 0`,
`∫_0^∞e^{-λu}a^{1-α}u^{-α}e^{-2bau}du = a^{1-α}Γ(1 - α)r^{α-1}`: the value `H_λ(0)` grows like
`a^{1-α}λ^α(λ + ca)⁻¹·…`, so no uniform pointwise bound at zero holds. -/
theorem regularizer_counterexample {α lam b a : ℝ} (hα1 : α < 1)
    (hr : 0 < lam + 2 * b * a) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-(lam * u)) * (a ^ (1 - α) * u ^ (-α) * Real.exp (-(2 * b * a * u))) =
      a ^ (1 - α) * Real.Gamma (1 - α) * (lam + 2 * b * a) ^ (α - 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 - α) (by linarith) hr
  have e1 : ∫ u in Ioi (0 : ℝ), Real.exp (-(lam * u)) *
      (a ^ (1 - α) * u ^ (-α) * Real.exp (-(2 * b * a * u))) =
      a ^ (1 - α) * ∫ u in Ioi (0 : ℝ), u ^ (1 - α - 1) * Real.exp (-((lam + 2 * b * a) * u)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    have e2 : Real.exp (-(lam * u)) * Real.exp (-(2 * b * a * u)) =
        Real.exp (-((lam + 2 * b * a) * u)) := by rw [← Real.exp_add]; ring_nf
    rw [show 1 - α - 1 = -α by ring]
    calc Real.exp (-(lam * u)) * (a ^ (1 - α) * u ^ (-α) * Real.exp (-(2 * b * a * u)))
        = a ^ (1 - α) * (u ^ (-α) * (Real.exp (-(lam * u)) * Real.exp (-(2 * b * a * u)))) := by
          ring
      _ = a ^ (1 - α) * (u ^ (-α) * Real.exp (-((lam + 2 * b * a) * u))) := by rw [e2]
  rw [e1, h]
  have e3 : (1 / (lam + 2 * b * a)) ^ (1 - α) = (lam + 2 * b * a) ^ (α - 1) := by
    rw [one_div, Real.inv_rpow hr.le, ← Real.rpow_neg hr.le]
    ring_nf
  rw [e3]
  ring


end ThermoBlowup
