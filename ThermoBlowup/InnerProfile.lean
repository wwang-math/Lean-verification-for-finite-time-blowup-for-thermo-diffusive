/-
# The scalar inner profile (Section `foundationv3:inner`)

> Let `F(v) = 1 - (1+v)e^{-v}` for `v > 0`. ... the inverse relation
> `η = -∫_1^{ϑ(η)} F(v)^{-1/2} dv` defines a smooth decreasing function from `ℝ` onto `(0, ∞)`.
> It satisfies `ϑ(0) = 1`, `ϑ' = -√F(ϑ)`, `ϑ'' = ½ ϑ e^{-ϑ}`. Expansion of the integral at its
> two ends gives finite constants `c₀ ∈ ℝ` and `C₊ > 0` such that
> `ϑ(η) = c₀ - η + O((1+|η|)e^η)` (`η → -∞`), `ϑ(η) = C₊ e^{-η/√2}(1 + o(1))` (`η → +∞`).
> ... `log C₊ = ∫_0^1 ((2F(v))^{-1/2} - v^{-1}) dv ≤ e^{1/2} - 1 < log 2`, so `C₊ < 2`.
> The inequality `0 < ϑ'' ≤ |ϑ'|/√2` follows from `e^{2v} - (1+v)e^v - v²/2 ≥ 0`.
> Writing `q = e^{-ϑ}/2`, integration of `qϑ = ϑ''` gives
> `∫_ℝ qϑ dη = 1`, `∫_ℝ η qϑ dη = c₀`.

This file constructs `ϑ` (`innerTheta`) and proves all of these statements:

| Statement | Lean |
|---|---|
| `ϑ : ℝ → (0, ∞)` decreasing, onto, `C^∞`, `ϑ(0) = 1` | `innerTheta_strictAnti`, `range_innerTheta`, `contDiff_innerTheta`, `innerTheta_zero` |
| `ϑ' = -√F(ϑ)`, `ϑ'' = ½ ϑ e^{-ϑ}`, `0 < ϑ'' ≤ |ϑ'|/√2` | `hasDerivAt_innerTheta`, `hasDerivAt_innerTheta_deriv`, `innerTheta_dd_bounds` |
| `ϑ(η) e^{η/√2} → C₊`, `log C₊ = ∫_0^1 ((2F)^{-1/2} - 1/v)`, `0 < C₊ < 2` | `innerTheta_asymp_atTop`, `logCplus`, `Cplus_pos`, `Cplus_lt_two` |
| `|ϑ(η) - (c₀ - η)| ≤ C (1+|η|) e^η` for `η ≤ 0` | `innerTheta_asymp_atBot` |
| `∫ qϑ = 1`, `∫ η qϑ = c₀`, absolutely convergent | `integral_innerQ_theta`, `integral_eta_innerQ_theta` |

* `Θ(u) = -∫_1^u F^{-1/2}` (`thetaInv`) is strictly decreasing on `(0, ∞)`. It satisfies
  `Θ(u) ≥ -√2 log u` on `(0, 1]` (from `F ≤ v²/2`) and `Θ(u) ≤ 1 - u` on `[1, ∞)`
  (from `F < 1`), so it maps `(0, ∞)` onto `ℝ`.
* `ϑ = Θ⁻¹` is continuous (from monotonicity) and differentiable with `ϑ' = -√F(ϑ)` (inverse
  function rule). It is `C^∞` by bootstrapping this equation.
-/
import ThermoBlowup.ProfileFacts
import ThermoBlowup.RealCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.Order.IntermediateValue

open Real Set Filter Topology MeasureTheory intervalIntegral
open scoped ContDiff

namespace ThermoBlowup

/-! ### The function `F` -/

lemma continuous_innerF : Continuous innerF := by
  unfold innerF
  fun_prop

lemma contDiff_innerF {n : WithTop ℕ∞} : ContDiff ℝ n innerF := by
  unfold innerF
  fun_prop

/-- `F(v) ≤ v²/2` for `v ≥ 0`. -/
lemma innerF_le_sq {v : ℝ} (hv : 0 ≤ v) : innerF v ≤ v ^ 2 / 2 := by
  have h := sub_le_sub_of_hasDerivAt_le (φ := innerF) (φ' := fun t => t * exp (-t))
    (ψ := fun t => t ^ 2 / 2) (ψ' := fun t => t) hv
    (fun t _ => hasDerivAt_innerF t)
    (fun t _ => ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by norm_num))
    (fun t ht => by
      have h1 : exp (-t) ≤ 1 := exp_le_one_iff.mpr (by linarith [ht.1])
      have h2 : 0 ≤ t := ht.1
      nlinarith)
  rw [innerF_zero] at h
  norm_num at h
  linarith

/-- `F^{-1/2}`. -/
noncomputable def rsF (v : ℝ) : ℝ := (√(innerF v))⁻¹

lemma continuousOn_rsF : ContinuousOn rsF (Ioi 0) := by
  intro v hv
  have hF : 0 < innerF v := innerF_pos hv
  exact ((continuous_innerF.continuousAt.sqrt).inv₀ (sqrt_pos.mpr hF).ne').continuousWithinAt

lemma rsF_pos {v : ℝ} (hv : 0 < v) : 0 < rsF v :=
  inv_pos.mpr (sqrt_pos.mpr (innerF_pos hv))

lemma one_lt_rsF {v : ℝ} (hv : 0 < v) : 1 < rsF v := by
  have h1 := innerF_pos hv
  have h2 := innerF_lt_one (by linarith : -1 < v)
  unfold rsF
  rw [one_lt_inv₀ (sqrt_pos.mpr h1), sqrt_lt' one_pos, one_pow]
  exact h2

lemma sqrt_innerF_le {v : ℝ} (hv : 0 ≤ v) : √(innerF v) ≤ v / √2 := by
  have h2 := innerF_le_sq hv
  rw [le_div_iff₀ (by positivity)]
  rcases le_or_gt (innerF v) 0 with hF | hF
  · rw [sqrt_eq_zero'.mpr hF, zero_mul]; exact hv
  calc √(innerF v) * √2 = √(innerF v * 2) := (sqrt_mul hF.le 2).symm
    _ ≤ √(v ^ 2) := sqrt_le_sqrt (by linarith)
    _ = v := sqrt_sq hv

lemma sqrt_two_div_le_rsF {v : ℝ} (hv : 0 < v) : √2 / v ≤ rsF v := by
  have h1 := innerF_pos hv
  have hs := sqrt_innerF_le hv.le
  unfold rsF
  rw [show √2 / v = (v / √2)⁻¹ by rw [inv_div]]
  exact inv_anti₀ (sqrt_pos.mpr h1) hs

/-! ### The inverse function `Θ` -/

/-- `Θ(u) = -∫_1^u F(v)^{-1/2} dv = ∫_u^1 F(v)^{-1/2} dv`. -/
noncomputable def thetaInv (u : ℝ) : ℝ := -∫ v in (1 : ℝ)..u, rsF v

lemma hasDerivAt_thetaInv {u : ℝ} (hu : 0 < u) : HasDerivAt thetaInv (-rsF u) u := by
  have hsub : uIcc 1 u ⊆ Ioi 0 := fun v hv => lt_of_lt_of_le (lt_min one_pos hu) hv.1
  have hint : IntervalIntegrable rsF volume 1 u := (continuousOn_rsF.mono hsub).intervalIntegrable
  have h := integral_hasDerivAt_right hint
    (continuousOn_rsF.stronglyMeasurableAtFilter isOpen_Ioi u hu)
    (continuousOn_rsF.continuousAt (Ioi_mem_nhds hu))
  exact h.fun_neg

lemma thetaInv_one : thetaInv 1 = 0 := by simp [thetaInv]

lemma strictAntiOn_thetaInv : StrictAntiOn thetaInv (Ioi 0) :=
  strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun u hu => (hasDerivAt_thetaInv hu).continuousAt.continuousWithinAt)
    (fun u hu => by
      rw [interior_Ioi] at hu
      rw [(hasDerivAt_thetaInv hu).deriv]
      linarith [one_lt_rsF hu])

/-- `Θ(u) ≤ 1 - u` for `u ≥ 1` (because `F < 1`). -/
lemma thetaInv_le {u : ℝ} (hu : 1 ≤ u) : thetaInv u ≤ 1 - u := by
  have h := sub_le_sub_of_hasDerivAt_le (φ := thetaInv) (φ' := fun v => -rsF v)
    (ψ := fun v => 1 - v) (ψ' := fun _ => -1) hu
    (fun v hv => hasDerivAt_thetaInv (by linarith [hv.1]))
    (fun v _ => (hasDerivAt_id' v).const_sub 1)
    (fun v hv => by linarith [one_lt_rsF (by linarith [hv.1] : (0 : ℝ) < v)])
  rw [thetaInv_one] at h
  linarith

/-- `Θ(u) ≥ -√2 log u` for `0 < u ≤ 1` (because `F(v) ≤ v²/2`). -/
lemma neg_log_le_thetaInv {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) : -(√2 * log u) ≤ thetaInv u := by
  have h := sub_le_sub_of_hasDerivAt_le (φ := thetaInv) (φ' := fun v => -rsF v)
    (ψ := fun v => -(√2 * log v)) (ψ' := fun v => -(√2 * v⁻¹)) hu1
    (fun v hv => hasDerivAt_thetaInv (by linarith [hv.1]))
    (fun v hv => ((hasDerivAt_log (by linarith [hv.1] : (0 : ℝ) < v).ne').const_mul √2).fun_neg)
    (fun v hv => by
      have hv0 : 0 < v := by linarith [hv.1]
      have := sqrt_two_div_le_rsF hv0
      rw [div_eq_mul_inv] at this
      linarith)
  rw [thetaInv_one, log_one, mul_zero, neg_zero] at h
  linarith

lemma exists_thetaInv_eq (η : ℝ) : ∃ u, 0 < u ∧ thetaInv u = η := by
  have hs2 : (0 : ℝ) < √2 := by positivity
  set u₁ := exp (-(|η| / √2) - 1) with hu₁
  set u₂ := 2 + |η| with hu₂
  have hu₁0 : 0 < u₁ := exp_pos _
  have hu₁1 : u₁ ≤ 1 := by
    rw [hu₁]
    apply exp_le_one_iff.mpr
    have : 0 ≤ |η| / √2 := by positivity
    linarith
  have hu₁₂ : u₁ ≤ u₂ := by have := abs_nonneg η; linarith
  have h1 : η ≤ thetaInv u₁ := by
    have h := neg_log_le_thetaInv hu₁0 hu₁1
    rw [hu₁, log_exp] at h
    have e : -(√2 * (-(|η| / √2) - 1)) = |η| + √2 := by
      field_simp
      ring
    rw [e] at h
    have := le_abs_self η
    linarith
  have h2 : thetaInv u₂ ≤ η := by
    have h := thetaInv_le (show 1 ≤ u₂ by have := abs_nonneg η; linarith)
    have := neg_abs_le η
    linarith
  have hcont : ContinuousOn thetaInv (Icc u₁ u₂) := fun v hv =>
    (hasDerivAt_thetaInv (lt_of_lt_of_le hu₁0 hv.1)).continuousAt.continuousWithinAt
  obtain ⟨u, hu, hue⟩ := intermediate_value_Icc' hu₁₂ hcont ⟨h2, h1⟩
  exact ⟨u, lt_of_lt_of_le hu₁0 hu.1, hue⟩

/-! ### The inner profile `ϑ = Θ⁻¹` -/

/-- **The inner profile** `ϑ : ℝ → (0, ∞)`, defined by `η = -∫_1^{ϑ(η)} F(v)^{-1/2} dv`. -/
noncomputable def innerTheta (η : ℝ) : ℝ := Classical.choose (exists_thetaInv_eq η)

lemma innerTheta_pos (η : ℝ) : 0 < innerTheta η :=
  (Classical.choose_spec (exists_thetaInv_eq η)).1

lemma thetaInv_innerTheta (η : ℝ) : thetaInv (innerTheta η) = η :=
  (Classical.choose_spec (exists_thetaInv_eq η)).2

lemma innerTheta_thetaInv {u : ℝ} (hu : 0 < u) : innerTheta (thetaInv u) = u :=
  strictAntiOn_thetaInv.injOn (innerTheta_pos _) hu (thetaInv_innerTheta _)

/-- `ϑ(0) = 1`. -/
theorem innerTheta_zero : innerTheta 0 = 1 := by
  have := innerTheta_thetaInv one_pos
  rwa [thetaInv_one] at this

/-- `ϑ` is strictly decreasing. -/
theorem innerTheta_strictAnti : StrictAnti innerTheta := by
  intro η₁ η₂ h
  by_contra hle
  push Not at hle
  have h1 : thetaInv (innerTheta η₂) ≤ thetaInv (innerTheta η₁) :=
    strictAntiOn_thetaInv.antitoneOn (innerTheta_pos η₁) (innerTheta_pos η₂) hle
  rw [thetaInv_innerTheta, thetaInv_innerTheta] at h1
  linarith

/-- `ϑ` maps `ℝ` onto `(0, ∞)`. -/
theorem range_innerTheta : range innerTheta = Ioi 0 := by
  ext u
  constructor
  · rintro ⟨η, rfl⟩; exact innerTheta_pos η
  · intro hu; exact ⟨thetaInv u, innerTheta_thetaInv hu⟩

theorem continuous_innerTheta : Continuous innerTheta := by
  rw [Metric.continuous_iff]
  intro η ε hε
  set θ₀ := innerTheta η with hθ₀def
  have hθ₀ : 0 < θ₀ := innerTheta_pos η
  set ε' := min ε (θ₀ / 2) with hε'
  have hε'0 : 0 < ε' := lt_min hε (by positivity)
  have hε'ε : ε' ≤ ε := min_le_left _ _
  have hε'1 : ε' ≤ θ₀ / 2 := min_le_right _ _
  have hlo : 0 < θ₀ - ε' := by linarith
  have hhi : 0 < θ₀ + ε' := by linarith
  have e0 : thetaInv θ₀ = η := thetaInv_innerTheta η
  have h1 : η < thetaInv (θ₀ - ε') := by
    have h : thetaInv θ₀ < thetaInv (θ₀ - ε') :=
      strictAntiOn_thetaInv (a := θ₀ - ε') (b := θ₀) hlo hθ₀ (by linarith)
    linarith
  have h2 : thetaInv (θ₀ + ε') < η := by
    have h : thetaInv (θ₀ + ε') < thetaInv θ₀ :=
      strictAntiOn_thetaInv (a := θ₀) (b := θ₀ + ε') hθ₀ hhi (by linarith)
    linarith
  refine ⟨min (thetaInv (θ₀ - ε') - η) (η - thetaInv (θ₀ + ε')),
    lt_min (by linarith) (by linarith), fun η' hη' => ?_⟩
  rw [Real.dist_eq] at hη' ⊢
  have hm1 := min_le_left (thetaInv (θ₀ - ε') - η) (η - thetaInv (θ₀ + ε'))
  have hm2 := min_le_right (thetaInv (θ₀ - ε') - η) (η - thetaInv (θ₀ + ε'))
  have habs := abs_lt.mp hη'
  have ha : η' < thetaInv (θ₀ - ε') := by linarith
  have hb : thetaInv (θ₀ + ε') < η' := by linarith
  have hc : θ₀ - ε' < innerTheta η' := by
    have h : innerTheta (thetaInv (θ₀ - ε')) < innerTheta η' := innerTheta_strictAnti ha
    rwa [innerTheta_thetaInv hlo] at h
  have hd : innerTheta η' < θ₀ + ε' := by
    have h : innerTheta η' < innerTheta (thetaInv (θ₀ + ε')) := innerTheta_strictAnti hb
    rwa [innerTheta_thetaInv hhi] at h
  rw [abs_lt]
  constructor <;> linarith

/-- **`ϑ' = -√F(ϑ)`.** -/
theorem hasDerivAt_innerTheta (η : ℝ) :
    HasDerivAt innerTheta (-√(innerF (innerTheta η))) η := by
  have hpos := innerTheta_pos η
  have h := HasDerivAt.of_local_left_inverse continuous_innerTheta.continuousAt
    (hasDerivAt_thetaInv hpos) (by have := one_lt_rsF hpos; linarith)
    (Eventually.of_forall thetaInv_innerTheta)
  convert h using 1
  unfold rsF
  rw [inv_neg, inv_inv]

/-- **`ϑ'' = ½ ϑ e^{-ϑ}`.** -/
theorem hasDerivAt_innerTheta_deriv (η : ℝ) :
    HasDerivAt (fun x => -√(innerF (innerTheta x))) (innerTheta η * exp (-innerTheta η) / 2) η :=
  theta_second_deriv (ϑ' := fun x => -√(innerF (innerTheta x))) hasDerivAt_innerTheta
    (fun _ => rfl) (innerTheta_pos η)

/-- **`0 < ϑ'' ≤ |ϑ'|/√2`.** -/
theorem innerTheta_dd_bounds (η : ℝ) :
    0 < innerTheta η * exp (-innerTheta η) / 2 ∧
      innerTheta η * exp (-innerTheta η) / 2 ≤ |-√(innerF (innerTheta η))| / √2 := by
  have hpos := innerTheta_pos η
  refine ⟨by positivity, ?_⟩
  rw [abs_neg, abs_of_nonneg (sqrt_nonneg _)]
  have h := theta_dd_le hpos.le
  have h0 : 0 ≤ innerTheta η * exp (-innerTheta η) / 2 := by positivity
  rw [le_div_iff₀ (by positivity), ← sqrt_sq h0, ← sqrt_mul (sq_nonneg _)]
  apply sqrt_le_sqrt
  have hF := innerF_pos hpos
  have e : √(innerF (innerTheta η)) ^ 2 = innerF (innerTheta η) := sq_sqrt hF.le
  nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- **`ϑ` is `C^∞`.** -/
theorem contDiff_innerTheta : ContDiff ℝ ∞ innerTheta := by
  have hd : deriv innerTheta = fun η => -√(innerF (innerTheta η)) :=
    funext fun η => (hasDerivAt_innerTheta η).deriv
  have hdiff : Differentiable ℝ innerTheta := fun η => (hasDerivAt_innerTheta η).differentiableAt
  have key : ∀ n : ℕ, ContDiff ℝ n innerTheta := by
    intro n
    induction n with
    | zero => exact contDiff_zero.mpr continuous_innerTheta
    | succ n ih =>
      rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      refine ⟨hdiff, fun h => absurd h (by simp), ?_⟩
      rw [hd]
      have h1 : ContDiff ℝ n (fun η => innerF (innerTheta η)) := contDiff_innerF.comp ih
      exact (h1.sqrt fun η => (innerF_pos (innerTheta_pos η)).ne').neg
  exact contDiff_infty.mpr key

/-! ### Behaviour at `±∞` -/

/-- `ϑ(η) → 0⁺` as `η → +∞`. -/
theorem tendsto_innerTheta_atTop : Tendsto innerTheta atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall innerTheta_pos⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨thetaInv ε + 1, fun η hη => ?_⟩
  have h : innerTheta η < innerTheta (thetaInv ε) := innerTheta_strictAnti (by linarith)
  rw [innerTheta_thetaInv hε] at h
  rw [Real.dist_eq, sub_zero, abs_of_pos (innerTheta_pos η)]
  exact h

/-- `ϑ(η) → +∞` as `η → -∞`. -/
theorem tendsto_innerTheta_atBot : Tendsto innerTheta atBot atTop := by
  rw [tendsto_atTop]
  intro M
  rw [eventually_atBot]
  refine ⟨thetaInv (max M 1) - 1, fun η hη => ?_⟩
  have hM : (0 : ℝ) < max M 1 := lt_max_of_lt_right one_pos
  have h : innerTheta (thetaInv (max M 1)) < innerTheta η := innerTheta_strictAnti (by linarith)
  rw [innerTheta_thetaInv hM] at h
  linarith [le_max_left M 1]

lemma innerTheta_le_one {η : ℝ} (hη : 0 ≤ η) : innerTheta η ≤ 1 := by
  rw [← innerTheta_zero]; exact innerTheta_strictAnti.antitone hη

lemma one_le_innerTheta {η : ℝ} (hη : η ≤ 0) : 1 ≤ innerTheta η := by
  rw [← innerTheta_zero]; exact innerTheta_strictAnti.antitone hη

/-! #### The end `η → +∞` -/

/-- The integrand `(2F(v))^{-1/2} - 1/v` of `log C₊`. -/
noncomputable def cplusIntegrand (v : ℝ) : ℝ := 1 / √(2 * innerF v) - 1 / v

lemma cplusIntegrand_nonneg {v : ℝ} (hv : 0 < v) : 0 ≤ cplusIntegrand v := by
  have hF := innerF_pos hv
  have h1 : √(2 * innerF v) ≤ v := by
    rw [sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have := sqrt_innerF_le hv.le
    have hs2 : (0 : ℝ) < √2 := by positivity
    calc √2 * √(innerF v) ≤ √2 * (v / √2) := mul_le_mul_of_nonneg_left this hs2.le
      _ = v := by field_simp
  have h2 : 0 < √(2 * innerF v) := sqrt_pos.mpr (by positivity)
  unfold cplusIntegrand
  rw [sub_nonneg]
  exact one_div_le_one_div_of_le h2 h1

lemma cplusIntegrand_le {v : ℝ} (hv : 0 ≤ v) : cplusIntegrand v ≤ exp (v / 2) / 2 := by
  rcases hv.eq_or_lt with rfl | hv
  · simp [cplusIntegrand, innerF_zero]
  obtain ⟨h1, h2⟩ := Cplus_integrand_le hv
  unfold cplusIntegrand
  linarith

lemma continuousOn_cplusIntegrand : ContinuousOn cplusIntegrand (Ioi 0) := by
  intro v hv
  have hF := innerF_pos hv
  have h1 : ContinuousAt (fun v => 1 / √(2 * innerF v)) v :=
    continuousAt_const.div ((continuousAt_const.mul continuous_innerF.continuousAt).sqrt)
      (sqrt_pos.mpr (by positivity)).ne'
  have h2 : ContinuousAt (fun v : ℝ => 1 / v) v := continuousAt_const.div continuousAt_id hv.ne'
  exact (h1.sub h2).continuousWithinAt

lemma measurable_cplusIntegrand : Measurable cplusIntegrand := by
  unfold cplusIntegrand
  exact (measurable_const.div (continuous_sqrt.measurable.comp
    (measurable_const.mul continuous_innerF.measurable))).sub (measurable_const.div measurable_id)

lemma integrableOn_cplusIntegrand : IntegrableOn cplusIntegrand (uIcc 0 1) := by
  rw [uIcc_of_le zero_le_one, integrableOn_Icc_iff_integrableOn_Ioc]
  refine Measure.integrableOn_of_bounded (M := exp (1 / 2) / 2) measure_Ioc_lt_top.ne
    measurable_cplusIntegrand.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioc fun v hv => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (cplusIntegrand_nonneg hv.1)]
  refine le_trans (cplusIntegrand_le hv.1.le) ?_
  have : exp (v / 2) ≤ exp (1 / 2) := exp_le_exp.mpr (by linarith [hv.2])
  linarith

/-- `log C₊ = ∫_0^1 ((2F(v))^{-1/2} - 1/v) dv`. -/
noncomputable def logCplus : ℝ := ∫ v in (0 : ℝ)..1, cplusIntegrand v

/-- The constant `C₊ = exp(log C₊) > 0`. -/
noncomputable def Cplus : ℝ := exp logCplus

lemma Cplus_pos : 0 < Cplus := exp_pos _

/-- **`C₊ < 2`**: `log C₊ ≤ ∫_0^1 e^{v/2}/2 dv = e^{1/2} - 1 < log 2`. -/
theorem Cplus_lt_two : Cplus < 2 := by
  have h1 : logCplus ≤ ∫ v in (0 : ℝ)..1, exp (v / 2) / 2 := by
    apply intervalIntegral.integral_mono_on zero_le_one
      integrableOn_cplusIntegrand.intervalIntegrable
      (by apply Continuous.intervalIntegrable; fun_prop)
    intro v hv
    exact cplusIntegrand_le hv.1
  have h2 : ∫ v in (0 : ℝ)..1, exp (v / 2) / 2 = exp (1 / 2) - 1 := by
    have hd : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun v : ℝ => exp (v / 2)) (exp (x / 2) / 2) x := by
      intro x _
      have := ((hasDerivAt_id' x).div_const 2).exp
      convert this using 1
      ring
    rw [integral_eq_sub_of_hasDerivAt hd (by apply Continuous.intervalIntegrable; fun_prop)]
    simp
  have h3 := Cplus_bound
  unfold Cplus
  calc exp logCplus < exp (log 2) := exp_lt_exp.mpr (by linarith)
    _ = 2 := exp_log (by norm_num)

/-- `G(u) = ∫_u^1 ((2F)^{-1/2} - 1/v) dv`. -/
noncomputable def cplusG (u : ℝ) : ℝ := ∫ v in u..1, cplusIntegrand v

lemma hasDerivAt_cplusG {u : ℝ} (hu : 0 < u) : HasDerivAt cplusG (-cplusIntegrand u) u := by
  have hsub : uIcc u 1 ⊆ Ioi 0 := fun v hv => lt_of_lt_of_le (lt_min hu one_pos) hv.1
  exact integral_hasDerivAt_left (continuousOn_cplusIntegrand.mono hsub).intervalIntegrable
    (continuousOn_cplusIntegrand.stronglyMeasurableAtFilter isOpen_Ioi u hu)
    (continuousOn_cplusIntegrand.continuousAt (Ioi_mem_nhds hu))

/-- `Θ(u) = √2 (G(u) - log u)` for `0 < u ≤ 1`. -/
lemma thetaInv_eq_cplusG {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    thetaInv u = √2 * (cplusG u - log u) := by
  have hs2 : (0 : ℝ) < √2 := by positivity
  have hderiv : ∀ v ∈ Icc u 1, HasDerivAt (fun v => √2 * (cplusG v - log v)) (-rsF v) v := by
    intro v hv
    have hv0 : 0 < v := lt_of_lt_of_le hu0 hv.1
    refine (((hasDerivAt_cplusG hv0).sub (hasDerivAt_log hv0.ne')).const_mul √2).congr_deriv ?_
    have hF := innerF_pos hv0
    unfold cplusIntegrand rsF
    rw [sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp
    ring
  have h1 := sub_le_sub_of_hasDerivAt_le (φ := thetaInv) (φ' := fun v => -rsF v)
    (ψ := fun v => √2 * (cplusG v - log v)) (ψ' := fun v => -rsF v) hu1
    (fun v hv => hasDerivAt_thetaInv (lt_of_lt_of_le hu0 hv.1)) hderiv (fun _ _ => le_rfl)
  have h2 := sub_le_sub_of_hasDerivAt_le (ψ := thetaInv) (ψ' := fun v => -rsF v)
    (φ := fun v => √2 * (cplusG v - log v)) (φ' := fun v => -rsF v) hu1
    hderiv (fun v hv => hasDerivAt_thetaInv (lt_of_lt_of_le hu0 hv.1)) (fun _ _ => le_rfl)
  have e1 : cplusG 1 = 0 := by simp [cplusG]
  rw [thetaInv_one, e1, log_one] at h1 h2
  linarith

/-- **The end `η → +∞`:** `ϑ(η) e^{η/√2} → C₊`, i.e. `ϑ(η) = C₊ e^{-η/√2}(1 + o(1))`. -/
theorem innerTheta_asymp_atTop :
    Tendsto (fun η => innerTheta η * exp (η / √2)) atTop (𝓝 Cplus) := by
  have hs2 : (0 : ℝ) < √2 := by positivity
  -- `G` is continuous at `0` from the right
  have hGc : ContinuousOn cplusG (uIcc 0 1) := continuousOn_primitive_interval_left
    integrableOn_cplusIntegrand
  have hG0 : cplusG 0 = logCplus := rfl
  have hGt : Tendsto cplusG (𝓝[>] 0) (𝓝 logCplus) := by
    have h := hGc 0 (by simp)
    rw [uIcc_of_le zero_le_one] at h
    have h' : Tendsto cplusG (𝓝[Icc 0 1] 0) (𝓝 (cplusG 0)) := h
    rw [hG0] at h'
    refine h'.mono_left ?_
    rw [← nhdsWithin_Ioc_eq_nhdsGT (show (0 : ℝ) < 1 by norm_num)]
    exact nhdsWithin_mono _ Ioc_subset_Icc_self
  have hlim := (continuous_exp.tendsto _).comp (hGt.comp tendsto_innerTheta_atTop)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with η hη
  have hpos := innerTheta_pos η
  have hle := innerTheta_le_one hη
  have h := thetaInv_eq_cplusG hpos hle
  rw [thetaInv_innerTheta] at h
  -- `exp G(ϑ) = exp(log ϑ + η/√2)`
  have e : cplusG (innerTheta η) = log (innerTheta η) + η / √2 := by
    field_simp
    linarith
  show exp (cplusG (innerTheta η)) = innerTheta η * exp (η / √2)
  rw [e, exp_add, exp_log hpos]

/-! #### The end `η → -∞` -/

lemma innerF_monotoneOn : MonotoneOn innerF (Ici 0) :=
  monotoneOn_of_deriv_nonneg (convex_Ici 0) continuous_innerF.continuousOn
    (fun v _ => (hasDerivAt_innerF v).differentiableAt.differentiableWithinAt)
    (fun v hv => by
      rw [interior_Ici] at hv
      rw [(hasDerivAt_innerF v).deriv]
      exact mul_nonneg (le_of_lt hv) (exp_pos _).le)

lemma one_sub_innerF (v : ℝ) : 1 - innerF v = (1 + v) * exp (-v) := by
  unfold innerF; ring

/-- `F^{-1/2} - 1 ≤ 2(1+v)e^{-v}` for `v ≥ 1`. -/
lemma rsF_sub_one_le {v : ℝ} (hv : 1 ≤ v) : rsF v - 1 ≤ 2 * ((1 + v) * exp (-v)) := by
  have hv0 : 0 < v := by linarith
  have hF := innerF_pos hv0
  have hF1 := innerF_lt_one (by linarith : -1 < v)
  have hF14 : 1 / 4 ≤ innerF 1 := by
    have he : (2 : ℝ) < exp 1 := by linarith [exp_one_gt_d9]
    have : innerF 1 = 1 - 2 * exp (-1) := by unfold innerF; norm_num
    rw [this, exp_neg]
    have hinv : (exp 1)⁻¹ < 1 / 2 := by
      rw [inv_lt_comm₀ (exp_pos 1) (by norm_num)]; norm_num; linarith [exp_one_gt_d9]
    have : (8 : ℝ) / 3 < exp 1 := by linarith [exp_one_gt_d9]
    have h83 : (exp 1)⁻¹ ≤ 3 / 8 := by
      rw [inv_le_comm₀ (exp_pos 1) (by norm_num)]; norm_num; linarith
    linarith
  have hFv : 1 / 4 ≤ innerF v := le_trans hF14 (innerF_monotoneOn (by norm_num) hv0.le hv)
  have hs : 1 / 2 ≤ √(innerF v) := by
    rw [show (1 : ℝ) / 2 = √(1 / 4) by
      rw [show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num, sqrt_sq (by norm_num)]]
    exact sqrt_le_sqrt hFv
  have hs1 : √(innerF v) ≤ 1 := by
    rw [show (1 : ℝ) = √1 by simp]; exact sqrt_le_sqrt hF1.le
  have hsF : innerF v ≤ √(innerF v) := by
    have h := sq_sqrt hF.le
    nlinarith [sqrt_nonneg (innerF v)]
  have hspos : 0 < √(innerF v) := by linarith
  unfold rsF
  rw [← one_sub_innerF]
  rw [inv_eq_one_div, div_sub_one hspos.ne', div_le_iff₀ hspos]
  nlinarith

lemma two_add_mul_exp_le {v : ℝ} (hv : 0 ≤ v) : (2 + v) * exp (-v) ≤ 2 := by
  have h1 : 1 + v ≤ exp v := by linarith [add_one_le_exp v]
  have he : exp (-v) * exp v = 1 := by rw [← exp_add]; simp
  have hpos : 0 < exp (-v) := exp_pos _
  nlinarith

lemma exists_innerC0 : ∃ c₀ : ℝ, Tendsto (fun u => thetaInv u + u) atTop (𝓝 c₀) ∧
    ∀ u ≥ 1, c₀ ≤ thetaInv u + u ∧ thetaInv u + u - c₀ ≤ 2 * (2 + u) * exp (-u) := by
  -- `R(u) = Θ(u) + u` and the comparison function `ψ(u) = 2(2+u)e^{-u}`
  have hRd : ∀ u ≥ 1, HasDerivAt (fun u => thetaInv u + u) (-rsF u + 1) u := fun u hu =>
    (hasDerivAt_thetaInv (by linarith)).fun_add (hasDerivAt_id' u)
  have hψd : ∀ u : ℝ, HasDerivAt (fun u => 2 * (2 + u) * exp (-u))
      (-(2 * ((1 + u) * exp (-u)))) u := by
    intro u
    have h := (((hasDerivAt_id' u).const_add 2).const_mul 2).fun_mul (hasDerivAt_neg u).exp
    refine h.congr_deriv ?_
    ring
  have hRanti : AntitoneOn (fun u => thetaInv u + u) (Ici 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 1) ?_ ?_ ?_
    · intro u hu; exact (hRd u hu).continuousAt.continuousWithinAt
    · intro u hu; rw [interior_Ici] at hu
      exact (hRd u hu.le).differentiableAt.differentiableWithinAt
    · intro u hu; rw [interior_Ici] at hu
      rw [(hRd u hu.le).deriv]
      linarith [one_lt_rsF (by linarith [mem_Ioi.mp hu] : (0 : ℝ) < u)]
  have hlow : ∀ u ≥ 1, 1 - 2 * (2 + 1) * exp (-1) ≤ thetaInv u + u := by
    intro u hu
    have h := sub_le_sub_of_hasDerivAt_le (φ := fun u => 2 * (2 + u) * exp (-u))
      (φ' := fun u => -(2 * ((1 + u) * exp (-u)))) (ψ := fun u => thetaInv u + u)
      (ψ' := fun u => -rsF u + 1) hu (fun v _ => hψd v) (fun v hv => hRd v hv.1)
      (fun v hv => by linarith [rsF_sub_one_le hv.1])
    rw [thetaInv_one] at h
    have : 0 ≤ 2 * (2 + u) * exp (-u) := by have := exp_pos (-u); positivity
    linarith
  obtain ⟨c₀, hc₀, hc₀le⟩ := exists_tendsto_of_antitoneOn_Ici hRanti hlow
  refine ⟨c₀, hc₀, fun u hu => ⟨hc₀le u hu, ?_⟩⟩
  have hψl : Tendsto (fun u : ℝ => 2 * (2 + u) * exp (-u)) atTop (𝓝 0) := by
    have h1 := tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h0 := tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
    have := ((h0.const_mul 4).add (h1.const_mul 2))
    simp only [pow_zero, one_mul, pow_one, mul_zero, add_zero] at this
    refine this.congr (fun u => ?_)
    ring
  have h := le_of_tail_deriv_le (φ := fun u => 2 * (2 + u) * exp (-u))
    (φ' := fun u => -(2 * ((1 + u) * exp (-u)))) (ψ := fun u => thetaInv u + u)
    (ψ' := fun u => -rsF u + 1) (x := u) (fun v _ => hψd v) (fun v hv => hRd v (le_trans hu hv))
    (fun v hv => by linarith [rsF_sub_one_le (le_trans hu hv)]) hψl hc₀
  linarith

/-- The constant `c₀` in `ϑ(η) = c₀ - η + O((1+|η|)e^η)`. -/
noncomputable def innerC0 : ℝ := Classical.choose exists_innerC0

lemma innerC0_spec : Tendsto (fun u => thetaInv u + u) atTop (𝓝 innerC0) ∧
    ∀ u ≥ 1, innerC0 ≤ thetaInv u + u ∧ thetaInv u + u - innerC0 ≤ 2 * (2 + u) * exp (-u) :=
  Classical.choose_spec exists_innerC0

/-- For `η ≤ 0`: `0 ≤ ϑ(η) - (c₀ - η) ≤ 2(2 + ϑ(η)) e^{-ϑ(η)}`. -/
lemma innerTheta_sub_le {η : ℝ} (hη : η ≤ 0) :
    0 ≤ innerTheta η - (innerC0 - η) ∧
      innerTheta η - (innerC0 - η) ≤ 2 * (2 + innerTheta η) * exp (-innerTheta η) := by
  have h1 := one_le_innerTheta hη
  obtain ⟨ha, hb⟩ := innerC0_spec.2 (innerTheta η) h1
  rw [thetaInv_innerTheta] at ha hb
  constructor <;> linarith

/-- **The end `η → -∞`:** `|ϑ(η) - (c₀ - η)| ≤ C (1 + |η|) e^η` for all `η ≤ 0`, with
`C = 2 (6 + |c₀|) e^{-c₀}`. -/
theorem innerTheta_asymp_atBot {η : ℝ} (hη : η ≤ 0) :
    |innerTheta η - (innerC0 - η)| ≤ 2 * (6 + |innerC0|) * exp (-innerC0) * ((1 + |η|) * exp η) := by
  obtain ⟨h1, h2⟩ := innerTheta_sub_le hη
  have hθ1 := one_le_innerTheta hη
  rw [abs_of_nonneg h1]
  -- `e^{-ϑ} ≤ e^{η - c₀}` and `2 + ϑ ≤ 6 + |c₀| + |η|`
  have he : exp (-innerTheta η) ≤ exp (-innerC0) * exp η := by
    rw [← exp_add]; apply exp_le_exp.mpr; linarith
  have hθup : 2 + innerTheta η ≤ 6 + |innerC0| + |η| := by
    have := two_add_mul_exp_le (by linarith : (0 : ℝ) ≤ innerTheta η)
    have := le_abs_self innerC0
    have := neg_abs_le η
    nlinarith
  have hpoly : 6 + |innerC0| + |η| ≤ (6 + |innerC0|) * (1 + |η|) := by
    have := abs_nonneg innerC0; have := abs_nonneg η; nlinarith
  have hpos : 0 ≤ 2 + innerTheta η := by linarith
  calc innerTheta η - (innerC0 - η) ≤ 2 * (2 + innerTheta η) * exp (-innerTheta η) := h2
    _ ≤ 2 * ((6 + |innerC0|) * (1 + |η|)) * (exp (-innerC0) * exp η) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left (le_trans hθup hpoly) (by norm_num)) he
          (exp_pos _).le (by positivity)
    _ = 2 * (6 + |innerC0|) * exp (-innerC0) * ((1 + |η|) * exp η) := by ring

/-! ### The moments `∫ qϑ = 1` and `∫ η qϑ = c₀` -/

/-- `q = e^{-ϑ}/2`. -/
noncomputable def innerQ (η : ℝ) : ℝ := exp (-innerTheta η) / 2

lemma tendsto_innerTheta_nhds_zero : Tendsto innerTheta atTop (𝓝 0) :=
  tendsto_nhds_of_tendsto_nhdsWithin tendsto_innerTheta_atTop

lemma tendsto_innerF_atTop : Tendsto innerF atTop (𝓝 1) := by
  have h1 := tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h0 := tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
  have h := tendsto_const_nhds (x := (1 : ℝ)) |>.sub (h0.add h1)
  rw [add_zero, sub_zero] at h
  refine h.congr (fun v => ?_)
  unfold innerF
  ring

/-- `ϑ' → 0` at `+∞`. -/
lemma tendsto_dtheta_atTop : Tendsto (fun η => -√(innerF (innerTheta η))) atTop (𝓝 0) := by
  have hc : Continuous (fun v => -√(innerF v)) := (continuous_innerF.sqrt).neg
  have h := (hc.tendsto 0).comp tendsto_innerTheta_nhds_zero
  rw [innerF_zero, sqrt_zero, neg_zero] at h
  exact h

/-- `ϑ' → -1` at `-∞`. -/
lemma tendsto_dtheta_atBot : Tendsto (fun η => -√(innerF (innerTheta η))) atBot (𝓝 (-1)) := by
  have h := (((continuous_sqrt.tendsto 1).comp tendsto_innerF_atTop).neg).comp
    tendsto_innerTheta_atBot
  rw [sqrt_one] at h
  exact h

lemma neg_one_le_dtheta (η : ℝ) : -1 ≤ -√(innerF (innerTheta η)) := by
  have h := innerF_lt_one (by linarith [innerTheta_pos η] : -1 < innerTheta η)
  have : √(innerF (innerTheta η)) ≤ 1 := by
    rw [show (1 : ℝ) = √1 by simp]; exact sqrt_le_sqrt h.le
  linarith

lemma continuous_dd : Continuous (fun η => innerTheta η * exp (-innerTheta η) / 2) := by
  have := continuous_innerTheta
  fun_prop

/-- **`∫_ℝ q ϑ dη = 1`** (the integral converges absolutely). -/
theorem integral_innerQ_theta :
    Integrable (fun η => innerQ η * innerTheta η) ∧ ∫ η, innerQ η * innerTheta η = 1 := by
  set f' : ℝ → ℝ := fun η => innerTheta η * exp (-innerTheta η) / 2 with hf'
  have hd : ∀ x, HasDerivAt (fun η => -√(innerF (innerTheta η))) (f' x) x :=
    hasDerivAt_innerTheta_deriv
  have hpos : ∀ x, 0 ≤ f' x := fun x => (innerTheta_dd_bounds x).1.le
  have hI1 : IntegrableOn f' (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun x _ => hd x) (fun x _ => hpos x) tendsto_dtheta_atTop
  have hI2 : IntegrableOn f' (Iic 0) := by
    refine integrableOn_Iic_of_intervalIntegral_norm_bounded
      (-√(innerF (innerTheta 0)) + 1) 0 (a := fun i => i) (l := atBot)
      (fun i => continuous_dd.integrableOn_Icc.mono_set Ioc_subset_Icc_self) tendsto_id ?_
    filter_upwards [eventually_le_atBot 0] with i hi
    have e : ∫ x in i..0, ‖f' x‖ = ∫ x in i..0, f' x :=
      integral_congr (fun x _ => by rw [Real.norm_eq_abs, abs_of_nonneg (hpos x)])
    rw [e, integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (continuous_dd.intervalIntegrable _ _)]
    linarith [neg_one_le_dtheta i]
  have hI : Integrable f' := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact hI2.union hI1
  have e : (fun η => innerQ η * innerTheta η) = f' := by
    funext η; simp only [innerQ, hf']; ring
  rw [e]
  refine ⟨hI, ?_⟩
  rw [integral_of_hasDerivAt_of_tendsto hd hI tendsto_dtheta_atBot tendsto_dtheta_atTop]
  norm_num

lemma exp_neg_innerTheta_le {η : ℝ} (hη : η ≤ 0) :
    exp (-innerTheta η) ≤ exp (-innerC0) * exp η := by
  obtain ⟨h1, -⟩ := innerTheta_sub_le hη
  rw [← exp_add]; apply exp_le_exp.mpr; linarith

lemma two_add_innerTheta_le {η : ℝ} (hη : η ≤ 0) :
    2 + innerTheta η ≤ 6 + |innerC0| + |η| := by
  obtain ⟨-, h2⟩ := innerTheta_sub_le hη
  have := two_add_mul_exp_le (by linarith [one_le_innerTheta hη] : (0 : ℝ) ≤ innerTheta η)
  have := le_abs_self innerC0
  have := neg_abs_le η
  nlinarith

lemma tendsto_poly_exp_atBot : Tendsto (fun η : ℝ => (1 + |η|) ^ 2 * exp η) atBot (𝓝 0) := by
  have h0 := tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
  have h1 := tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h2 := tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
  have h := ((h0.add (h1.const_mul 2)).add h2).comp tendsto_neg_atBot_atTop
  rw [mul_zero, add_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_le_atBot 0] with η hη
  simp only [Function.comp, abs_of_nonpos hη, neg_neg]
  ring

/-- **`∫_ℝ η q ϑ dη = c₀`** (the integral converges absolutely). -/
theorem integral_eta_innerQ_theta :
    Integrable (fun η => η * (innerQ η * innerTheta η)) ∧
      ∫ η, η * (innerQ η * innerTheta η) = innerC0 := by
  set g : ℝ → ℝ := fun η => η * (-√(innerF (innerTheta η))) - innerTheta η with hg
  set g' : ℝ → ℝ := fun η => η * (innerTheta η * exp (-innerTheta η) / 2) with hg'
  have hd : ∀ x, HasDerivAt g (g' x) x := by
    intro x
    refine (((hasDerivAt_id' x).fun_mul (hasDerivAt_innerTheta_deriv x)).fun_sub
      (hasDerivAt_innerTheta x)).congr_deriv ?_
    simp only [hg']
    ring
  have hg'c : Continuous g' := by have := continuous_dd; simp only [hg']; fun_prop
  -- `g → 0` at `+∞`
  have hgtop : Tendsto g atTop (𝓝 0) := by
    have hs2 : (0 : ℝ) < √2 := by positivity
    have hηθ : Tendsto (fun η => η * innerTheta η) atTop (𝓝 0) := by
      have h1 := innerTheta_asymp_atTop
      have h2 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (1 / √2) (by positivity)
      have h := h1.mul h2
      rw [mul_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with η hη
      rw [rpow_one]
      have e : exp (η / √2) * exp (-(1 / √2) * η) = 1 := by
        rw [← exp_add]; ring_nf; exact exp_zero
      calc innerTheta η * exp (η / √2) * (η * exp (-(1 / √2) * η))
          = η * innerTheta η * (exp (η / √2) * exp (-(1 / √2) * η)) := by ring
        _ = η * innerTheta η := by rw [e, mul_one]
    have hsq : Tendsto (fun η => η * √(innerF (innerTheta η))) atTop (𝓝 0) := by
      have hup := hηθ.div_const √2
      rw [zero_div] at hup
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
      · filter_upwards [eventually_ge_atTop 0] with η hη
        exact mul_nonneg hη (sqrt_nonneg _)
      · filter_upwards [eventually_ge_atTop 0] with η hη
        have := sqrt_innerF_le (innerTheta_pos η).le
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left this hη
    have h := (hsq.neg).sub tendsto_innerTheta_nhds_zero
    rw [neg_zero, sub_zero] at h
    refine h.congr (fun η => ?_)
    simp only [hg]
    ring
  -- `g → -c₀` at `-∞`
  have hgbot : Tendsto g atBot (𝓝 (-innerC0)) := by
    set K := 3 * (6 + |innerC0|) * exp (-innerC0) with hK
    have hbound : ∀ η ≤ 0, |g η - -innerC0| ≤ K * ((1 + |η|) ^ 2 * exp η) := by
      intro η hη
      have hθ := innerTheta_pos η
      have hF := innerF_pos hθ
      have hF1 := innerF_lt_one (by linarith : -1 < innerTheta η)
      have hsF : innerF (innerTheta η) ≤ √(innerF (innerTheta η)) := by
        have h := sq_sqrt hF.le
        have : √(innerF (innerTheta η)) ≤ 1 := by
          rw [show (1 : ℝ) = √1 by simp]; exact sqrt_le_sqrt hF1.le
        nlinarith [sqrt_nonneg (innerF (innerTheta η))]
      have hs1 : √(innerF (innerTheta η)) ≤ 1 := by
        rw [show (1 : ℝ) = √1 by simp]; exact sqrt_le_sqrt hF1.le
      have hA := innerTheta_asymp_atBot hη
      have he := exp_neg_innerTheta_le hη
      have h2θ := two_add_innerTheta_le hη
      have habsη : |η| = -η := abs_of_nonpos hη
      -- `|η| (1 - √F) ≤ |η| (1+ϑ) e^{-ϑ}`
      have h1 : |η| * (1 - √(innerF (innerTheta η))) ≤
          |η| * ((1 + innerTheta η) * exp (-innerTheta η)) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg η)
        rw [← one_sub_innerF]; linarith
      have h1' : |η| * ((1 + innerTheta η) * exp (-innerTheta η)) ≤
          (6 + |innerC0|) * exp (-innerC0) * ((1 + |η|) ^ 2 * exp η) := by
        have hb : 1 + innerTheta η ≤ (6 + |innerC0|) * (1 + |η|) := by
          have := abs_nonneg innerC0; have := abs_nonneg η; nlinarith
        have hpos1 : 0 ≤ 1 + innerTheta η := by linarith
        calc |η| * ((1 + innerTheta η) * exp (-innerTheta η))
            ≤ (1 + |η|) * (((6 + |innerC0|) * (1 + |η|)) * (exp (-innerC0) * exp η)) := by
              apply mul_le_mul (by linarith) (mul_le_mul hb he (exp_pos _).le (by positivity))
                (by positivity) (by positivity)
          _ = (6 + |innerC0|) * exp (-innerC0) * ((1 + |η|) ^ 2 * exp η) := by ring
      have h3 : (1 + |η|) * exp η ≤ (1 + |η|) ^ 2 * exp η := by
        apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
        nlinarith [abs_nonneg η]
      have hC : 0 ≤ 2 * (6 + |innerC0|) * exp (-innerC0) := by positivity
      have hA' : |innerTheta η - (innerC0 - η)| ≤
          2 * (6 + |innerC0|) * exp (-innerC0) * ((1 + |η|) ^ 2 * exp η) :=
        le_trans hA (mul_le_mul_of_nonneg_left h3 hC)
      have e : g η - -innerC0 = -(|η| * (1 - √(innerF (innerTheta η)))) -
          (innerTheta η - (innerC0 - η)) := by
        simp only [hg]; rw [habsη]; ring
      rw [e]
      have hnn : 0 ≤ |η| * (1 - √(innerF (innerTheta η))) :=
        mul_nonneg (abs_nonneg η) (by linarith)
      calc |(-(|η| * (1 - √(innerF (innerTheta η)))) - (innerTheta η - (innerC0 - η)))|
          ≤ |η| * (1 - √(innerF (innerTheta η))) + |innerTheta η - (innerC0 - η)| := by
            rw [abs_le]; constructor
            · have := le_abs_self (innerTheta η - (innerC0 - η)); linarith
            · have := neg_abs_le (innerTheta η - (innerC0 - η)); linarith
        _ ≤ K * ((1 + |η|) ^ 2 * exp η) := by rw [hK]; nlinarith
    have hlim := tendsto_poly_exp_atBot.const_mul K
    rw [mul_zero] at hlim
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun η => norm_nonneg _) ?_ hlim
    filter_upwards [eventually_le_atBot 0] with η hη
    rw [Real.norm_eq_abs]
    exact hbound η hη
  -- integrability
  have hI1 : IntegrableOn g' (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun x _ => hd x)
      (fun x hx => mul_nonneg (le_of_lt hx) (innerTheta_dd_bounds x).1.le) hgtop
  have hI2 : IntegrableOn g' (Iic 0) := by
    obtain ⟨i₀, hi₀⟩ := eventually_atBot.mp (hgbot.eventually (gt_mem_nhds
      (show -innerC0 < -innerC0 + 1 by linarith)))
    refine integrableOn_Iic_of_intervalIntegral_norm_bounded (-innerC0 + 1 - g 0) 0
      (a := fun i => i) (l := atBot)
      (fun i => hg'c.integrableOn_Icc.mono_set Ioc_subset_Icc_self) tendsto_id ?_
    filter_upwards [eventually_le_atBot (min i₀ 0)] with i hi
    have hi0 : i ≤ 0 := le_trans hi (min_le_right _ _)
    have e : ∫ x in i..0, ‖g' x‖ = ∫ x in i..0, -g' x := by
      refine integral_congr (fun x hx => ?_)
      rw [uIcc_of_le hi0] at hx
      have hx0 : x ≤ 0 := hx.2
      have : g' x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hx0 (innerTheta_dd_bounds x).1.le
      rw [Real.norm_eq_abs, abs_of_nonpos this]
    rw [e, intervalIntegral.integral_neg,
      integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hg'c.intervalIntegrable _ _)]
    have := hi₀ i (le_trans hi (min_le_left _ _))
    linarith
  have hI : Integrable g' := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact hI2.union hI1
  have e : (fun η => η * (innerQ η * innerTheta η)) = g' := by
    funext η; simp only [innerQ, hg']; ring
  rw [e]
  refine ⟨hI, ?_⟩
  rw [integral_of_hasDerivAt_of_tendsto hd hI hgbot hgtop]
  ring

end ThermoBlowup
