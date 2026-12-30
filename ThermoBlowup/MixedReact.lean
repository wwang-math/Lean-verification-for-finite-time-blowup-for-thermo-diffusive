import ThermoBlowup.OrdinaryKernel

/-!
# The mixed reaction factorization: `mixedreactv4:thermal`, `mixedreactv4:theorem`,
`mixedreactv4:bounded`, `mixedsourcev4:Mkernel`

* Lemma `mixedreactv4:thermal`. With `V_a(y) = 2a∫_0^ye^{a(y²-z²)/2}dz`:
  `V_ratio_bounds` (`(a'/a)V_a ≤ V_{a'} ≤ (a'/a)e^{(a'-a)/2}V_a` for `a ≤ a'`, the integrated form of
  `0 ≤ ∂_a log V_a - 1/a ≤ 1/2`), `scale_ratio_numeric` (`e^{-11/20} ≤ a'/a·…` on unit intervals for
  `a ≥ 20`), `half_ratio_chain` (equation `mixedreactv4:halfratio`).
* Theorem `mixedreactv4:theorem`: `reaction_ftc` (the pointwise fundamental theorem of calculus
  in the parameter) and `depth_lower_bound` (`d_a(x) ≥ cP min(1 - x, 1/a)`).
* Corollary `mixedreactv4:bounded`: `remote_reaction_tail` (`|(Ef)˙| ≤ C³P³e^{-cP}` on `x > 2`),
  `oriented_integral_bound` (`‖∫_s^tB_r dr‖ ≤ K|t - s|`).
* Corollary `mixedsourcev4:Mkernel`: `Mkernel_chain`.
-/

open Real Set MeasureTheory

namespace ThermoBlowup

/-! ### Lemma `mixedreactv4:thermal` -/

/-- The thermal shape density `V_a(y) = 2a∫_0^ye^{a(y²-z²)/2}dz`. -/
noncomputable def thermalV (a y : ℝ) : ℝ := 2 * a * ∫ z in (0 : ℝ)..y, Real.exp (a * (y ^ 2 - z ^ 2) / 2)

/-- **Lemma `mixedreactv4:thermal`, equation `mixedreactv4:depthderivative` (integrated).** For
`0 < a ≤ a'` and `0 ≤ y ≤ 1`: `(a'/a)V_a(y) ≤ V_{a'}(y) ≤ (a'/a)e^{(a'-a)/2}V_a(y)`. -/
theorem V_ratio_bounds {a a' y : ℝ} (ha : 0 < a) (haa : a ≤ a') (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    a' / a * thermalV a y ≤ thermalV a' y ∧
      thermalV a' y ≤ a' / a * Real.exp ((a' - a) / 2) * thermalV a y := by
  have hc : ∀ b : ℝ, Continuous fun z : ℝ => Real.exp (b * (y ^ 2 - z ^ 2) / 2) := fun b => by
    fun_prop
  have hlow : ∀ z ∈ Icc (0 : ℝ) y, Real.exp (a * (y ^ 2 - z ^ 2) / 2) ≤
      Real.exp (a' * (y ^ 2 - z ^ 2) / 2) := by
    intro z hz
    apply Real.exp_le_exp.mpr
    have : 0 ≤ y ^ 2 - z ^ 2 := by nlinarith [hz.1, hz.2]
    have := mul_le_mul_of_nonneg_right haa this
    linarith
  have hupp : ∀ z ∈ Icc (0 : ℝ) y, Real.exp (a' * (y ^ 2 - z ^ 2) / 2) ≤
      Real.exp ((a' - a) / 2) * Real.exp (a * (y ^ 2 - z ^ 2) / 2) := by
    intro z hz
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1 : y ^ 2 - z ^ 2 ≤ 1 := by nlinarith [hz.1, hz.2]
    have h2 : (a' - a) * (y ^ 2 - z ^ 2) ≤ (a' - a) * 1 :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    linarith
  have I1 := intervalIntegral.integral_mono_on (μ := volume) hy0 ((hc a).intervalIntegrable 0 y)
    ((hc a').intervalIntegrable 0 y) hlow
  have I2 := intervalIntegral.integral_mono_on (μ := volume) hy0 ((hc a').intervalIntegrable 0 y)
    (((hc a).const_mul (Real.exp ((a' - a) / 2))).intervalIntegrable 0 y) hupp
  rw [intervalIntegral.integral_const_mul] at I2
  have hI0 : 0 ≤ ∫ z in (0 : ℝ)..y, Real.exp (a * (y ^ 2 - z ^ 2) / 2) :=
    intervalIntegral.integral_nonneg hy0 fun z _ => (Real.exp_pos _).le
  unfold thermalV
  constructor
  · rw [show a' / a * (2 * a * ∫ z in (0 : ℝ)..y, Real.exp (a * (y ^ 2 - z ^ 2) / 2)) =
      2 * a' * ∫ z in (0 : ℝ)..y, Real.exp (a * (y ^ 2 - z ^ 2) / 2) by field_simp]
    exact mul_le_mul_of_nonneg_left I1 (by linarith)
  · rw [show a' / a * Real.exp ((a' - a) / 2) *
        (2 * a * ∫ z in (0 : ℝ)..y, Real.exp (a * (y ^ 2 - z ^ 2) / 2)) =
      2 * a' * (Real.exp ((a' - a) / 2) * ∫ z in (0 : ℝ)..y, Real.exp (a * (y ^ 2 - z ^ 2) / 2))
        by field_simp]
    exact mul_le_mul_of_nonneg_left I2 (by linarith)

/-- **Lemma `mixedreactv4:thermal`, the numerical comparison.** For `a ≥ 20` and
`a ≤ a' ≤ a + 1`: `e^{-11/20} ≤ a'/a` and `(a'/a)e^{(a'-a)/2} ≤ e^{11/20}`; and
`κ = e^{-11/20} > 1/2`. -/
theorem scale_ratio_numeric {a a' : ℝ} (ha : 20 ≤ a) (haa : a ≤ a') (ha1 : a' ≤ a + 1) :
    Real.exp (-(11 / 20)) ≤ a' / a ∧ a' / a * Real.exp ((a' - a) / 2) ≤ Real.exp (11 / 20) ∧
      (1 : ℝ) / 2 < Real.exp (-(11 / 20)) := by
  have ha0 : 0 < a := by linarith
  have hr1 : 1 ≤ a' / a := by rw [le_div_iff₀ ha0]; linarith
  have hr2 : a' / a ≤ 1 + 1 / 20 := by
    rw [div_le_iff₀ ha0]
    have : a' ≤ a + a / 20 := by linarith
    linarith
  have hexp1 : Real.exp (-(11 / 20)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; norm_num
  refine ⟨le_trans hexp1 hr1, ?_, ?_⟩
  · -- `(1 + 1/20)e^{1/2} ≤ e^{11/20}` since `1 + 1/20 ≤ e^{1/20}`
    have h1 : a' / a ≤ Real.exp (1 / 20) := by
      have := Real.add_one_le_exp (1 / 20 : ℝ)
      linarith
    have h2 : Real.exp ((a' - a) / 2) ≤ Real.exp (1 / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    calc a' / a * Real.exp ((a' - a) / 2) ≤ Real.exp (1 / 20) * Real.exp (1 / 2) :=
          mul_le_mul h1 h2 (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp (11 / 20) := by rw [← Real.exp_add]; norm_num
  · -- `e^{11/20} < 2`
    have h : Real.exp (11 / 20) < 2 := by
      have h3 := Real.log_two_gt_d9
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      exact Real.exp_lt_exp.mpr (by linarith)
    rw [Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (Real.exp_pos _) h

/-- **Lemma `mixedreactv4:thermal`, equation `mixedreactv4:halfratio`.** If
`E_r ≤ CP_r²e^{-d_r}`, `E_s ≥ cP_s²e^{-d_s}` (`c > 0`), `P_r ≤ ρP_s` and `d_r ≥ κd_s`, then
`E_r ≤ (Cρ²/√c)P_s·e^{-(κ - 1/2)d_s}·√E_s`. -/
theorem half_ratio_chain {Er Es Pr Ps dr ds C c ρ κ : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hPs : 0 < Ps) (hPr : 0 ≤ Pr) (hρ : Pr ≤ ρ * Ps) (hdr : κ * ds ≤ dr)
    (hEr : Er ≤ C * Pr ^ 2 * Real.exp (-dr)) (hEs : c * Ps ^ 2 * Real.exp (-ds) ≤ Es) :
    Er ≤ C * ρ ^ 2 / √c * Ps * Real.exp (-((κ - 1 / 2) * ds)) * √Es := by
  have hsq : √c * Ps * Real.exp (-(ds / 2)) ≤ √Es := by
    have e : (√c * Ps * Real.exp (-(ds / 2))) ^ 2 = c * Ps ^ 2 * Real.exp (-ds) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hc.le, ← Real.exp_nat_mul]; congr 2; ring
    rw [Real.le_sqrt (by positivity) (le_trans (by positivity) hEs), e]
    exact hEs
  have hPr2 : Pr ^ 2 ≤ (ρ * Ps) ^ 2 := pow_le_pow_left₀ hPr hρ 2
  have hexp : Real.exp (-dr) ≤ Real.exp (-(κ * ds)) := Real.exp_le_exp.mpr (by linarith)
  have hsc : 0 < √c := Real.sqrt_pos.mpr hc
  calc Er ≤ C * Pr ^ 2 * Real.exp (-dr) := hEr
    _ ≤ C * (ρ * Ps) ^ 2 * Real.exp (-(κ * ds)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hPr2 hC) hexp (Real.exp_pos _).le (by positivity)
    _ = C * ρ ^ 2 / √c * Ps * Real.exp (-((κ - 1 / 2) * ds)) *
          (√c * Ps * Real.exp (-(ds / 2))) := by
        have e : Real.exp (-(κ * ds)) = Real.exp (-((κ - 1 / 2) * ds)) * Real.exp (-(ds / 2)) := by
          rw [← Real.exp_add]; ring_nf
        rw [e]; field_simp
    _ ≤ C * ρ ^ 2 / √c * Ps * Real.exp (-((κ - 1 / 2) * ds)) * √Es := by
        by_cases hρ0 : ρ ^ 2 = 0
        · rw [hρ0]; simp
        · exact mul_le_mul_of_nonneg_left hsq (by positivity)

/-! ### Theorem `mixedreactv4:theorem` -/

/-- **Theorem `mixedreactv4:theorem`, the pointwise fundamental theorem of calculus.** If
`r ↦ E_r(x)` is `C¹` along the parameter, `E_t(x) - E_s(x) = ∫_s^tĖ_r(x)dr`; dividing by
`√E_s(x)` gives the source `h_{t,s}`. -/
theorem reaction_ftc {E Ed : ℝ → ℝ} {s t : ℝ} (hE : ∀ r, HasDerivAt E (Ed r) r)
    (hc : Continuous Ed) : E t - E s = ∫ r in s..t, Ed r :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hE r)
    (hc.intervalIntegrable _ _)).symm

/-- **Theorem `mixedreactv4:theorem`, the depth lower bound.** If `V ≥ cP` on `[1 - 1/a, 1]`
and `V ≥ 0` on `[0, 1]`, then `∫_x^1V ≥ cP·min(1 - x, 1/a)` for `0 ≤ x ≤ 1`. -/
theorem depth_lower_bound {V : ℝ → ℝ} {c P a x : ℝ} (hV : Continuous V) (ha : 1 ≤ a)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hcP : 0 ≤ c * P) (hV0 : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ V y)
    (hVc : ∀ y ∈ Icc (1 - 1 / a) 1, c * P ≤ V y) :
    c * P * min (1 - x) (1 / a) ≤ ∫ y in x..1, V y := by
  set m := max x (1 - 1 / a) with hm
  have hxm : x ≤ m := le_max_left _ _
  have hm1 : m ≤ 1 := max_le hx1 (by have h : 0 < 1 / a := (by positivity); linarith)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hV.intervalIntegrable (μ := volume) x m) (hV.intervalIntegrable (μ := volume) m 1)
  have h1 : 0 ≤ ∫ y in x..m, V y := intervalIntegral.integral_nonneg hxm fun y hy =>
    hV0 y ⟨hx0.trans hy.1, hy.2.trans hm1⟩
  have h2 : c * P * (1 - m) ≤ ∫ y in m..1, V y := by
    have := intervalIntegral.integral_mono_on hm1 (intervalIntegrable_const (μ := volume)
      (c := c * P)) (hV.intervalIntegrable m 1) fun y hy =>
      hVc y ⟨le_trans (le_max_right _ _) hy.1, hy.2⟩
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  have h3 : min (1 - x) (1 / a) ≤ 1 - m := by
    rw [hm]
    rcases le_total x (1 - 1 / a) with h | h
    · rw [max_eq_right h]; simp
    · rw [max_eq_left h]; exact min_le_left _ _
  have h4 := mul_le_mul_of_nonneg_left h3 hcP
  linarith

/-! ### Corollary `mixedreactv4:bounded` -/

/-- **Corollary `mixedreactv4:bounded`, the remote temperature column.** If, on `x > 2`,
`Ef ≤ CP²x^{-2}·Ce^{-cP}(x/2)^α` with `α ≤ 1/4` and `|Ṙ/R| ≤ CP(1 + x)`, then
`|(Ef)˙| = Ef|Ṙ/R| ≤ (3/2)C³P³e^{-cP}`. -/
theorem remote_reaction_tail {Ef rr C P c α x : ℝ} (hx : 2 < x) (hC : 0 ≤ C) (hP : 0 ≤ P)
    (hα : α ≤ 1 / 4)
    (hEf : Ef ≤ C * P ^ 2 * x ^ (-(2 : ℝ)) * (C * Real.exp (-(c * P)) * (x / 2) ^ α))
    (hrr : |rr| ≤ C * P * (1 + x)) :
    Ef * |rr| ≤ 3 / 2 * C ^ 3 * P ^ 3 * Real.exp (-(c * P)) := by
  have hx0 : 0 < x := by linarith
  have hq : (x / 2) ^ α ≤ x / 2 := by
    have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ x / 2)
      (by linarith : α ≤ 1)
    rwa [Real.rpow_one] at this
  have hxm2 : x ^ (-(2 : ℝ)) = (x ^ 2)⁻¹ := by
    rw [Real.rpow_neg hx0.le, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  have hkey : x ^ (-(2 : ℝ)) * (x / 2) * (1 + x) ≤ 3 / 2 := by
    rw [hxm2]
    rw [show (x ^ 2)⁻¹ * (x / 2) * (1 + x) = (1 + x) / (2 * x) by field_simp]
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hEf' : Ef ≤ C * P ^ 2 * x ^ (-(2 : ℝ)) * (C * Real.exp (-(c * P)) * (x / 2)) := by
    refine le_trans hEf (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact mul_le_mul_of_nonneg_left hq (by positivity)
  calc Ef * |rr| ≤ C * P ^ 2 * x ^ (-(2 : ℝ)) * (C * Real.exp (-(c * P)) * (x / 2)) *
        (C * P * (1 + x)) := mul_le_mul hEf' hrr (abs_nonneg _) (by positivity)
    _ = C ^ 3 * P ^ 3 * Real.exp (-(c * P)) * (x ^ (-(2 : ℝ)) * (x / 2) * (1 + x)) := by ring
    _ ≤ C ^ 3 * P ^ 3 * Real.exp (-(c * P)) * (3 / 2) :=
        mul_le_mul_of_nonneg_left hkey (by positivity)
    _ = 3 / 2 * C ^ 3 * P ^ 3 * Real.exp (-(c * P)) := by ring

/-- **Corollary `mixedreactv4:bounded`, equation `mixedreactv4:boundednorms`.** If
`|B_r| ≤ K` for `r` between `s` and `t`, then `|∫_s^tB_r dr| ≤ K|t - s|`. -/
theorem oriented_integral_bound {B : ℝ → ℝ} {K s t : ℝ}
    (hB : ∀ r ∈ uIcc s t, |B r| ≤ K) : |∫ r in s..t, B r| ≤ K * |t - s| := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t) (f := B) (C := K)
    (fun r hr => by rw [Real.norm_eq_abs]; exact hB r (uIoc_subset_uIcc hr))
  rw [Real.norm_eq_abs] at h
  exact h

/-! ### Corollary `mixedsourcev4:Mkernel` -/

/-- **Corollary `mixedsourcev4:Mkernel`.** If the prepared kernel gains `N_q/(Pa^q)` and
`‖M_i‖_𝒢 ≤ N√P`, then the filtered modal source has moment `≤ N_qN/(√Pa^q)`. -/
theorem Mkernel_chain {Kq M Nq N P sP aq : ℝ} (hsP : sP ^ 2 = P) (hsP0 : 0 < sP)
    (haq : 0 < aq) (hK : Kq ≤ Nq / (P * aq)) (hM : M ≤ N * sP) (hK0 : 0 ≤ Kq) (hM0 : 0 ≤ M) :
    Kq * M ≤ Nq * N / (sP * aq) := by
  have hN : 0 ≤ Nq / (P * aq) := le_trans hK0 hK
  calc Kq * M ≤ Nq / (P * aq) * (N * sP) := mul_le_mul hK hM hM0 hN
    _ = Nq * N / (sP * aq) := by rw [← hsP]; field_simp

end ThermoBlowup
