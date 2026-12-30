/-
# The inner fundamental system (Lemma `directv4:lem:fund`)

> **Lemma `directv4:lem:fund`.** Let `y₁ := ϑ'` and `y₂ := ϑ' ∫_0^η (ϑ')^{-2}`. Then
> `y₁'' = q(1-ϑ) y₁`, `y₂'' = q(1-ϑ) y₂`, and `y₁ y₂' - y₁' y₂ = 1`. Moreover:
> * `-1 ≤ y₁ < 0`, and `|y₁| + |y₁'| ≤ C e^{-η/√2}` for `η ≥ 0`;
> * `|y₂| ≤ C(1+|η|)` and `|y₂'| ≤ C` for `η ≤ 0`, and `|y₂| + |y₂'| ≤ C e^{η/√2}` for `η ≥ 0`;
> * `|y₁^{(i)}(s) y₂^{(j)}(t)| ≤ C e^{-(s-t)/√2}` for `0 ≤ t ≤ s` and `i, j ∈ {0, 1}`.

Here `ϑ` is the inner profile of `InnerProfile.lean` and `q = e^{-ϑ}/2`. The proof follows the
paper. The bounds come from the two ends of `ϑ`:
* for `η ≥ 0`, the exact identity `ϑ(η) e^{η/√2} = e^{G(ϑ(η))}` with `0 ≤ G ≤ log C₊`, i.e.
  `e^{-η/√2} ≤ ϑ(η) ≤ C₊ e^{-η/√2}`;
* for `η ≤ 0`, `ϑ ≥ 1`, `F(ϑ) ≥ F(1) ≥ 1/4` and `ϑ ≥ c₀ - η`.
-/
import ThermoBlowup.InnerProfile

open Real Set Filter Topology MeasureTheory intervalIntegral

namespace ThermoBlowup

/-! ### Two-sided bounds for `ϑ` on `[0, ∞)` -/

lemma intervalIntegrable_cplusIntegrand {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    IntervalIntegrable cplusIntegrand volume a b :=
  integrableOn_cplusIntegrand.intervalIntegrable.mono_set (by
    rw [uIcc_of_le hab, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc ha hb)

lemma cplusG_nonneg {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) : 0 ≤ cplusG u :=
  intervalIntegral.integral_nonneg hu1 fun x hx => cplusIntegrand_nonneg (by linarith [hx.1])

lemma cplusG_le {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) : cplusG u ≤ logCplus := by
  have h := integral_add_adjacent_intervals (intervalIntegrable_cplusIntegrand le_rfl hu1 hu0.le)
    (intervalIntegrable_cplusIntegrand hu0.le le_rfl hu1)
  have h0 : 0 ≤ ∫ v in (0 : ℝ)..u, cplusIntegrand v := by
    refine intervalIntegral.integral_nonneg hu0.le fun x hx => ?_
    rcases hx.1.eq_or_lt with h | h
    · rw [← h]; simp [cplusIntegrand, innerF_zero]
    · exact cplusIntegrand_nonneg h
  unfold cplusG logCplus
  linarith

/-- For `η ≥ 0`: `ϑ(η) e^{η/√2} = e^{G(ϑ(η))}`. -/
lemma innerTheta_mul_exp {η : ℝ} (hη : 0 ≤ η) :
    innerTheta η * exp (η / √2) = exp (cplusG (innerTheta η)) := by
  have hs2 : (0 : ℝ) < √2 := by positivity
  have hpos := innerTheta_pos η
  have h := thetaInv_eq_cplusG hpos (innerTheta_le_one hη)
  rw [thetaInv_innerTheta] at h
  have e : cplusG (innerTheta η) = log (innerTheta η) + η / √2 := by
    field_simp
    linarith
  rw [e, exp_add, exp_log hpos]

/-- For `η ≥ 0`: `e^{-η/√2} ≤ ϑ(η) ≤ C₊ e^{-η/√2}`. -/
theorem innerTheta_bounds_pos {η : ℝ} (hη : 0 ≤ η) :
    exp (-(η / √2)) ≤ innerTheta η ∧ innerTheta η ≤ Cplus * exp (-(η / √2)) := by
  have hpos := innerTheta_pos η
  have hle := innerTheta_le_one hη
  have h := innerTheta_mul_exp hη
  have he : exp (η / √2) * exp (-(η / √2)) = 1 := by rw [← exp_add]; simp
  have hG0 := cplusG_nonneg hpos hle
  have hG1 := cplusG_le hpos hle
  constructor
  · have h1 : 1 ≤ innerTheta η * exp (η / √2) := by
      rw [h]; exact one_le_exp hG0
    have := exp_pos (-(η / √2))
    nlinarith
  · have h1 : innerTheta η * exp (η / √2) ≤ Cplus := by
      rw [h]; exact exp_le_exp.mpr hG1
    have := exp_pos (-(η / √2))
    nlinarith

/-! ### The fundamental system -/

/-- `y₁ = ϑ' = -√F(ϑ)`. -/
noncomputable def fundY1 (η : ℝ) : ℝ := -√(innerF (innerTheta η))

/-- `y₁' = ϑ'' = ½ ϑ e^{-ϑ}`. -/
noncomputable def fundY1' (η : ℝ) : ℝ := innerTheta η * exp (-innerTheta η) / 2

/-- `I(η) = ∫_0^η (ϑ')^{-2}`. -/
noncomputable def fundI (η : ℝ) : ℝ := ∫ t in (0 : ℝ)..η, (innerF (innerTheta t))⁻¹

/-- `y₂ = ϑ' ∫_0^η (ϑ')^{-2}`. -/
noncomputable def fundY2 (η : ℝ) : ℝ := fundY1 η * fundI η

/-- `y₂' = ϑ'' I + 1/ϑ'`. -/
noncomputable def fundY2' (η : ℝ) : ℝ := fundY1' η * fundI η + (fundY1 η)⁻¹

lemma innerF_innerTheta_pos (η : ℝ) : 0 < innerF (innerTheta η) := innerF_pos (innerTheta_pos η)

lemma fundY1_neg (η : ℝ) : fundY1 η < 0 := by
  unfold fundY1; have := sqrt_pos.mpr (innerF_innerTheta_pos η); linarith

lemma fundY1_sq (η : ℝ) : fundY1 η ^ 2 = innerF (innerTheta η) := by
  unfold fundY1; rw [neg_sq, sq_sqrt (innerF_innerTheta_pos η).le]

lemma continuous_invF : Continuous (fun t => (innerF (innerTheta t))⁻¹) :=
  (continuous_innerF.comp continuous_innerTheta).inv₀ fun t => (innerF_innerTheta_pos t).ne'

lemma hasDerivAt_fundY1 (η : ℝ) : HasDerivAt fundY1 (fundY1' η) η :=
  hasDerivAt_innerTheta_deriv η

/-- `y₁'' = q (1 - ϑ) y₁`. -/
lemma hasDerivAt_fundY1' (η : ℝ) :
    HasDerivAt fundY1' (innerQ η * (1 - innerTheta η) * fundY1 η) η := by
  have h1 := hasDerivAt_innerTheta η
  have h := (h1.fun_mul (h1.fun_neg.exp)).div_const 2
  refine h.congr_deriv ?_
  unfold innerQ fundY1
  ring

lemma hasDerivAt_fundI (η : ℝ) : HasDerivAt fundI (innerF (innerTheta η))⁻¹ η :=
  (continuous_invF.integral_hasStrictDerivAt 0 η).hasDerivAt

lemma hasDerivAt_fundY2 (η : ℝ) : HasDerivAt fundY2 (fundY2' η) η := by
  refine ((hasDerivAt_fundY1 η).fun_mul (hasDerivAt_fundI η)).congr_deriv ?_
  unfold fundY2'
  have hF := innerF_innerTheta_pos η
  have hs := fundY1_sq η
  have hne := (fundY1_neg η).ne
  rw [← hs]
  field_simp

/-- `y₂'' = q (1 - ϑ) y₂`. -/
lemma hasDerivAt_fundY2' (η : ℝ) :
    HasDerivAt fundY2' (innerQ η * (1 - innerTheta η) * fundY2 η) η := by
  have hne := (fundY1_neg η).ne
  refine (((hasDerivAt_fundY1' η).fun_mul (hasDerivAt_fundI η)).fun_add
    ((hasDerivAt_fundY1 η).inv hne)).congr_deriv ?_
  unfold fundY2
  have hs := fundY1_sq η
  rw [← hs]
  field_simp
  ring

/-- The Wronskian: `y₁ y₂' - y₁' y₂ = 1`. -/
theorem fund_wronskian (η : ℝ) : fundY1 η * fundY2' η - fundY1' η * fundY2 η = 1 := by
  unfold fundY2' fundY2
  have hne := (fundY1_neg η).ne
  field_simp
  ring

/-! ### Bounds -/

lemma fundY1'_nonneg (η : ℝ) : 0 ≤ fundY1' η := (innerTheta_dd_bounds η).1.le

/-- `-1 ≤ y₁ < 0`. -/
theorem fundY1_bounds (η : ℝ) : -1 ≤ fundY1 η ∧ fundY1 η < 0 :=
  ⟨neg_one_le_dtheta η, fundY1_neg η⟩

lemma abs_fundY1_le (η : ℝ) : |fundY1 η| ≤ innerTheta η := by
  rw [abs_of_neg (fundY1_neg η)]
  unfold fundY1
  rw [neg_neg]
  have h := sqrt_innerF_le (innerTheta_pos η).le
  have hs2 : (1 : ℝ) ≤ √2 := by rw [show (1 : ℝ) = √1 by simp]; exact sqrt_le_sqrt (by norm_num)
  have : innerTheta η / √2 ≤ innerTheta η :=
    div_le_self (innerTheta_pos η).le hs2
  linarith

lemma fundY1'_le (η : ℝ) : fundY1' η ≤ innerTheta η := by
  unfold fundY1'
  have := innerTheta_pos η
  have : exp (-innerTheta η) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  nlinarith

/-- For `η ≥ 0`: `|y₁| + |y₁'| ≤ 2 C₊ e^{-η/√2}`. -/
theorem fundY1_bound_pos {η : ℝ} (hη : 0 ≤ η) :
    |fundY1 η| + |fundY1' η| ≤ 2 * Cplus * exp (-(η / √2)) := by
  have h := (innerTheta_bounds_pos hη).2
  rw [abs_of_nonneg (fundY1'_nonneg η)]
  linarith [abs_fundY1_le η, fundY1'_le η]

/-- On `[0, 1]`: `F(v) ≥ v²/(2e)`. -/
lemma innerF_ge_sq_div {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) : v ^ 2 / (2 * exp 1) ≤ innerF v := by
  have h := innerF_ge hv0
  have he : exp (-1) ≤ exp (-v) := exp_le_exp.mpr (by linarith)
  have he' : exp (-1) = (exp 1)⁻¹ := exp_neg 1
  have h1 : v ^ 2 / (2 * exp 1) = v ^ 2 * exp (-1) / 2 := by rw [he']; field_simp
  rw [h1]
  have : v ^ 2 * exp (-1) ≤ v ^ 2 * exp (-v) := mul_le_mul_of_nonneg_left he (sq_nonneg v)
  linarith

/-- For `η ≥ 0`: `0 ≤ I(η) ≤ √2 e · e^{√2 η}`. -/
lemma fundI_bound_pos {η : ℝ} (hη : 0 ≤ η) :
    0 ≤ fundI η ∧ fundI η ≤ √2 * exp 1 * exp (√2 * η) := by
  have hs2 : (0 : ℝ) < √2 := by positivity
  have hs2sq : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  constructor
  · exact intervalIntegral.integral_nonneg hη fun t _ => (inv_pos.mpr (innerF_innerTheta_pos t)).le
  · -- compare with `ψ(t) = √2 e · e^{√2 t}`, `ψ' = 2e e^{√2 t}`
    have h := sub_le_sub_of_hasDerivAt_le (φ := fundI) (φ' := fun t => (innerF (innerTheta t))⁻¹)
      (ψ := fun t => √2 * exp 1 * exp (√2 * t)) (ψ' := fun t => 2 * exp 1 * exp (√2 * t)) hη
      (fun t _ => hasDerivAt_fundI t)
      (fun t _ => by
        have := (((hasDerivAt_id' t).const_mul √2).exp).const_mul (√2 * exp 1)
        refine this.congr_deriv ?_
        linear_combination (exp 1 * exp (√2 * t)) * hs2sq)
      (fun t ht => by
        have ht0 := ht.1
        have hθ := innerTheta_pos t
        obtain ⟨hlo, -⟩ := innerTheta_bounds_pos ht0
        have hF := innerF_ge_sq_div hθ.le (innerTheta_le_one ht0)
        have hFpos := innerF_innerTheta_pos t
        -- `1/F(ϑ) ≤ 2e/ϑ² ≤ 2e e^{√2 t}`
        have h1 : (innerF (innerTheta t))⁻¹ ≤ 2 * exp 1 / innerTheta t ^ 2 := by
          rw [inv_le_comm₀ hFpos (by positivity), inv_div]
          exact hF
        have h2 : 1 / innerTheta t ^ 2 ≤ exp (√2 * t) := by
          have hsq : exp (-(t / √2)) ^ 2 ≤ innerTheta t ^ 2 :=
            pow_le_pow_left₀ (exp_pos _).le hlo 2
          have e : exp (-(t / √2)) ^ 2 * exp (√2 * t) = 1 := by
            rw [← exp_nat_mul, ← exp_add]
            have : (↑(2 : ℕ) : ℝ) * -(t / √2) + √2 * t = 0 := by
              field_simp; push_cast; nlinarith [hs2sq]
            rw [this, exp_zero]
          rw [div_le_iff₀ (by positivity)]
          nlinarith [exp_pos (√2 * t)]
        calc (innerF (innerTheta t))⁻¹ ≤ 2 * exp 1 / innerTheta t ^ 2 := h1
          _ = 2 * exp 1 * (1 / innerTheta t ^ 2) := by ring
          _ ≤ 2 * exp 1 * exp (√2 * t) :=
            mul_le_mul_of_nonneg_left h2 (by positivity))
    have hI0 : fundI 0 = 0 := by simp [fundI]
    rw [hI0] at h
    have : 0 ≤ √2 * exp 1 * exp (√2 * 0) := by positivity
    linarith

/-- For `η ≥ 0`: `|y₂| + |y₂'| ≤ C e^{η/√2}`. -/
theorem fundY2_bound_pos {η : ℝ} (hη : 0 ≤ η) :
    |fundY2 η| + |fundY2' η| ≤
      (Cplus * exp 1 * (1 + √2) + √(2 * exp 1)) * exp (η / √2) := by
  have hs2 : (0 : ℝ) < √2 := by positivity
  have hs2sq : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  have hθ := innerTheta_pos η
  obtain ⟨hlo, hhi⟩ := innerTheta_bounds_pos hη
  obtain ⟨hI0, hI1⟩ := fundI_bound_pos hη
  have hF := innerF_innerTheta_pos η
  -- `e^{-η/√2} e^{√2 η} = e^{η/√2}`
  have hexp : exp (-(η / √2)) * exp (√2 * η) = exp (η / √2) := by
    rw [← exp_add]; congr 1; field_simp; nlinarith [hs2sq]
  have hy1 : |fundY1 η| ≤ innerTheta η / √2 := by
    rw [abs_of_neg (fundY1_neg η)]; unfold fundY1; rw [neg_neg]
    exact sqrt_innerF_le hθ.le
  have hy1' : |fundY1' η| ≤ innerTheta η / 2 := by
    rw [abs_of_nonneg (fundY1'_nonneg η)]
    unfold fundY1'
    have : exp (-innerTheta η) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    nlinarith
  -- `|1/y₁| = 1/√F(ϑ) ≤ √(2e)/ϑ ≤ √(2e) e^{η/√2}`
  have hinv : |(fundY1 η)⁻¹| ≤ √(2 * exp 1) * exp (η / √2) := by
    rw [abs_inv, abs_of_neg (fundY1_neg η)]
    unfold fundY1
    rw [neg_neg]
    have hFl := innerF_ge_sq_div hθ.le (innerTheta_le_one hη)
    have hsF : innerTheta η / √(2 * exp 1) ≤ √(innerF (innerTheta η)) := by
      rw [div_le_iff₀ (by positivity), ← sqrt_mul hF.le]
      apply Real.le_sqrt_of_sq_le
      rw [div_le_iff₀ (by positivity)] at hFl
      linarith
    have hpos : 0 < innerTheta η / √(2 * exp 1) := by positivity
    calc (√(innerF (innerTheta η)))⁻¹ ≤ (innerTheta η / √(2 * exp 1))⁻¹ := inv_anti₀ hpos hsF
      _ = √(2 * exp 1) / innerTheta η := by rw [inv_div]
      _ ≤ √(2 * exp 1) * exp (η / √2) := by
          rw [div_le_iff₀ hθ]
          have h1 : 1 ≤ exp (η / √2) * innerTheta η := by
            have := mul_le_mul_of_nonneg_left hlo (exp_pos (η / √2)).le
            have e : exp (η / √2) * exp (-(η / √2)) = 1 := by rw [← exp_add]; simp
            linarith
          have := sqrt_nonneg (2 * exp 1)
          nlinarith
  -- `ϑ I ≤ C₊ √2 e e^{η/√2}`
  have hθI : innerTheta η * fundI η ≤ Cplus * √2 * exp 1 * exp (η / √2) := by
    calc innerTheta η * fundI η ≤ (Cplus * exp (-(η / √2))) * (√2 * exp 1 * exp (√2 * η)) :=
          mul_le_mul hhi hI1 hI0 (by have := Cplus_pos; positivity)
      _ = Cplus * √2 * exp 1 * (exp (-(η / √2)) * exp (√2 * η)) := by ring
      _ = Cplus * √2 * exp 1 * exp (η / √2) := by rw [hexp]
  have hY2 : |fundY2 η| ≤ Cplus * exp 1 * exp (η / √2) := by
    unfold fundY2
    rw [abs_mul, abs_of_nonneg hI0]
    calc |fundY1 η| * fundI η ≤ innerTheta η / √2 * fundI η :=
          mul_le_mul_of_nonneg_right hy1 hI0
      _ = innerTheta η * fundI η / √2 := by ring
      _ ≤ Cplus * √2 * exp 1 * exp (η / √2) / √2 := div_le_div_of_nonneg_right hθI hs2.le
      _ = Cplus * exp 1 * exp (η / √2) := by field_simp
  have hY2' : |fundY2' η| ≤ Cplus * √2 * exp 1 * exp (η / √2) / 2 +
      √(2 * exp 1) * exp (η / √2) := by
    unfold fundY2'
    calc |fundY1' η * fundI η + (fundY1 η)⁻¹| ≤ |fundY1' η * fundI η| + |(fundY1 η)⁻¹| :=
          abs_add_le _ _
      _ ≤ innerTheta η * fundI η / 2 + √(2 * exp 1) * exp (η / √2) := by
          rw [abs_mul, abs_of_nonneg hI0]
          have : |fundY1' η| * fundI η ≤ innerTheta η / 2 * fundI η :=
            mul_le_mul_of_nonneg_right hy1' hI0
          linarith
      _ ≤ Cplus * √2 * exp 1 * exp (η / √2) / 2 + √(2 * exp 1) * exp (η / √2) := by
          linarith
  have hCs : Cplus * √2 * exp 1 * exp (η / √2) / 2 ≤ Cplus * √2 * exp 1 * exp (η / √2) := by
    have : 0 ≤ Cplus * √2 * exp 1 * exp (η / √2) := by have := Cplus_pos; positivity
    linarith
  calc |fundY2 η| + |fundY2' η| ≤ Cplus * exp 1 * exp (η / √2) +
        (Cplus * √2 * exp 1 * exp (η / √2) + √(2 * exp 1) * exp (η / √2)) := by linarith
    _ = (Cplus * exp 1 * (1 + √2) + √(2 * exp 1)) * exp (η / √2) := by ring

/-- For `η ≤ 0`: `F(ϑ) ≥ 1/4`, hence `-4|η| ≤ I(η) ≤ 0`. -/
lemma fundI_bound_neg {η : ℝ} (hη : η ≤ 0) : -(4 * |η|) ≤ fundI η ∧ fundI η ≤ 0 := by
  have hF4 : ∀ t ≤ 0, 1 / 4 ≤ innerF (innerTheta t) := by
    intro t ht
    have h1 := one_le_innerTheta ht
    have hF1 : 1 / 4 ≤ innerF 1 := by
      have : innerF 1 = 1 - 2 * exp (-1) := by unfold innerF; norm_num
      rw [this, exp_neg]
      have h83 : (exp 1)⁻¹ ≤ 3 / 8 := by
        rw [inv_le_comm₀ (exp_pos 1) (by norm_num)]; norm_num; linarith [exp_one_gt_d9]
      linarith
    exact le_trans hF1 (innerF_monotoneOn (by norm_num) (mem_Ici.mpr (by linarith)) h1)
  have hsplit : fundI η = -∫ t in η..(0 : ℝ), (innerF (innerTheta t))⁻¹ := by
    unfold fundI; rw [integral_symm]
  constructor
  · rw [hsplit, abs_of_nonpos hη, neg_le_neg_iff]
    have h := intervalIntegral.integral_mono_on hη (continuous_invF.intervalIntegrable _ _)
      (intervalIntegrable_const : IntervalIntegrable (fun _ => (4 : ℝ)) volume η 0)
      (fun t ht => by
        have h1 := hF4 t ht.2
        have hpos := innerF_innerTheta_pos t
        rw [inv_le_comm₀ hpos (by norm_num)]
        linarith)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    linarith
  · rw [hsplit, neg_nonpos]
    exact intervalIntegral.integral_nonneg hη fun t _ => (inv_pos.mpr (innerF_innerTheta_pos t)).le

/-- For `η ≤ 0`: `|y₂| ≤ 4(1 + |η|)`. -/
theorem fundY2_bound_neg {η : ℝ} (hη : η ≤ 0) : |fundY2 η| ≤ 4 * (1 + |η|) := by
  obtain ⟨h1, h2⟩ := fundI_bound_neg hη
  obtain ⟨hy1, hy2⟩ := fundY1_bounds η
  unfold fundY2
  rw [abs_mul, abs_of_neg hy2, abs_of_nonpos h2]
  have : -fundY1 η ≤ 1 := by linarith
  have : -fundI η ≤ 4 * |η| := by linarith
  nlinarith [abs_nonneg η]

/-- For `η ≤ 0`: `|y₂'| ≤ 2 (2 + |c₀|) + 2`. -/
theorem fundY2'_bound_neg {η : ℝ} (hη : η ≤ 0) : |fundY2' η| ≤ 2 * (2 + |innerC0|) + 2 := by
  obtain ⟨h1, h2⟩ := fundI_bound_neg hη
  have hθ1 := one_le_innerTheta hη
  obtain ⟨hsub, -⟩ := innerTheta_sub_le hη
  -- `|η| ≤ ϑ + |c₀|`
  have hη' : |η| ≤ innerTheta η + |innerC0| := by
    rw [abs_of_nonpos hη]; have := neg_abs_le innerC0; linarith
  -- `v e^{-v} ≤ 1`, `v² e^{-v} ≤ 2`
  have hv1 : innerTheta η * exp (-innerTheta η) ≤ 1 := by
    have h := add_one_le_exp (innerTheta η)
    have he : exp (innerTheta η) * exp (-innerTheta η) = 1 := by rw [← exp_add]; simp
    nlinarith [exp_pos (-innerTheta η)]
  have hv2 : innerTheta η ^ 2 * exp (-innerTheta η) ≤ 2 := by
    have h := quadratic_le_exp (innerTheta_pos η).le
    have he : exp (innerTheta η) * exp (-innerTheta η) = 1 := by rw [← exp_add]; simp
    nlinarith [exp_pos (-innerTheta η), innerTheta_pos η]
  -- `|1/y₁| ≤ 2` since `F(ϑ) ≥ 1/4`
  have hinv : |(fundY1 η)⁻¹| ≤ 2 := by
    rw [abs_inv, abs_of_neg (fundY1_neg η)]
    unfold fundY1
    rw [neg_neg]
    have hF1 : 1 / 4 ≤ innerF (innerTheta η) := by
      have : innerF 1 = 1 - 2 * exp (-1) := by unfold innerF; norm_num
      have hF1 : 1 / 4 ≤ innerF 1 := by
        rw [this, exp_neg]
        have h83 : (exp 1)⁻¹ ≤ 3 / 8 := by
          rw [inv_le_comm₀ (exp_pos 1) (by norm_num)]; norm_num; linarith [exp_one_gt_d9]
        linarith
      exact le_trans hF1 (innerF_monotoneOn (by norm_num) (mem_Ici.mpr (by linarith)) hθ1)
    have hs : 1 / 2 ≤ √(innerF (innerTheta η)) := by
      rw [show (1 : ℝ) / 2 = √(1 / 4) by
        rw [show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num, sqrt_sq (by norm_num)]]
      exact sqrt_le_sqrt hF1
    calc (√(innerF (innerTheta η)))⁻¹ ≤ (1 / 2)⁻¹ := inv_anti₀ (by norm_num) hs
      _ = 2 := by norm_num
  have hY1' : |fundY1' η * fundI η| ≤ 2 * (2 + |innerC0|) := by
    rw [abs_mul, abs_of_nonneg (fundY1'_nonneg η), abs_of_nonpos h2]
    unfold fundY1'
    have hθ := innerTheta_pos η
    -- `ϑ e^{-ϑ}/2 · 4|η| ≤ 2 ϑ e^{-ϑ} (ϑ + |c₀|) ≤ 2(2 + |c₀|)`
    have h3 : innerTheta η * exp (-innerTheta η) / 2 * -fundI η ≤
        innerTheta η * exp (-innerTheta η) / 2 * (4 * (innerTheta η + |innerC0|)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    have h4 : innerTheta η * exp (-innerTheta η) / 2 * (4 * (innerTheta η + |innerC0|)) =
        2 * (innerTheta η ^ 2 * exp (-innerTheta η)) +
          2 * |innerC0| * (innerTheta η * exp (-innerTheta η)) := by ring
    have h5 : 2 * |innerC0| * (innerTheta η * exp (-innerTheta η)) ≤ 2 * |innerC0| :=
      by have := abs_nonneg innerC0; nlinarith
    linarith
  unfold fundY2'
  calc |fundY1' η * fundI η + (fundY1 η)⁻¹| ≤ |fundY1' η * fundI η| + |(fundY1 η)⁻¹| :=
        abs_add_le _ _
    _ ≤ 2 * (2 + |innerC0|) + 2 := by linarith

/-- The cross bound `|y₁^{(i)}(s) y₂^{(j)}(t)| ≤ C e^{-(s-t)/√2}` for `0 ≤ t ≤ s`. -/
theorem fund_cross_bound {s t : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) {a b : ℝ}
    (ha : a = fundY1 s ∨ a = fundY1' s) (hb : b = fundY2 t ∨ b = fundY2' t) :
    |a * b| ≤ 2 * Cplus * (Cplus * exp 1 * (1 + √2) + √(2 * exp 1)) * exp (-((s - t) / √2)) := by
  have hs0 : 0 ≤ s := le_trans ht hts
  have h1 := fundY1_bound_pos hs0
  have h2 := fundY2_bound_pos ht
  have ha' : |a| ≤ 2 * Cplus * exp (-(s / √2)) := by
    rcases ha with rfl | rfl
    · linarith [abs_nonneg (fundY1' s)]
    · linarith [abs_nonneg (fundY1 s)]
  have hb' : |b| ≤ (Cplus * exp 1 * (1 + √2) + √(2 * exp 1)) * exp (t / √2) := by
    rcases hb with rfl | rfl
    · linarith [abs_nonneg (fundY2' t)]
    · linarith [abs_nonneg (fundY2 t)]
  rw [abs_mul]
  have hC : 0 ≤ Cplus * exp 1 * (1 + √2) + √(2 * exp 1) := by have := Cplus_pos; positivity
  calc |a| * |b| ≤ (2 * Cplus * exp (-(s / √2))) *
        ((Cplus * exp 1 * (1 + √2) + √(2 * exp 1)) * exp (t / √2)) :=
        mul_le_mul ha' hb' (abs_nonneg _) (by have := Cplus_pos; positivity)
    _ = 2 * Cplus * (Cplus * exp 1 * (1 + √2) + √(2 * exp 1)) *
        (exp (-(s / √2)) * exp (t / √2)) := by ring
    _ = 2 * Cplus * (Cplus * exp 1 * (1 + √2) + √(2 * exp 1)) * exp (-((s - t) / √2)) := by
        rw [← exp_add]; congr 2; ring

/-- **Lemma `directv4:lem:fund`**, the bounds in the form of the paper: there is `C` such that
all the stated estimates hold. -/
theorem inner_fundamental_system : ∃ C : ℝ,
    (∀ η, -1 ≤ fundY1 η ∧ fundY1 η < 0) ∧
    (∀ η, 0 ≤ η → |fundY1 η| + |fundY1' η| ≤ C * exp (-(η / √2))) ∧
    (∀ η, η ≤ 0 → |fundY2 η| ≤ C * (1 + |η|) ∧ |fundY2' η| ≤ C) ∧
    (∀ η, 0 ≤ η → |fundY2 η| + |fundY2' η| ≤ C * exp (η / √2)) ∧
    (∀ s t, 0 ≤ t → t ≤ s → ∀ a b, (a = fundY1 s ∨ a = fundY1' s) →
      (b = fundY2 t ∨ b = fundY2' t) → |a * b| ≤ C * exp (-((s - t) / √2))) := by
  set C₂ := Cplus * exp 1 * (1 + √2) + √(2 * exp 1) with hC₂
  have hC₂0 : 0 ≤ C₂ := by have := Cplus_pos; positivity
  have hCp := Cplus_pos
  set C := 2 * Cplus + C₂ + 2 * Cplus * C₂ + 2 * (2 + |innerC0|) + 6 with hCdef
  have hC1 : 2 * Cplus ≤ C := by have := abs_nonneg innerC0; nlinarith
  have hC2 : C₂ ≤ C := by have := abs_nonneg innerC0; nlinarith
  have hC3 : 2 * Cplus * C₂ ≤ C := by have := abs_nonneg innerC0; nlinarith
  have hC4 : 4 ≤ C := by have := abs_nonneg innerC0; nlinarith
  have hC5 : 2 * (2 + |innerC0|) + 2 ≤ C := by nlinarith
  refine ⟨C, fundY1_bounds, fun η hη => ?_, fun η hη => ⟨?_, ?_⟩, fun η hη => ?_,
    fun s t ht hts a b ha hb => ?_⟩
  · exact le_trans (fundY1_bound_pos hη)
      (mul_le_mul_of_nonneg_right hC1 (exp_pos _).le)
  · exact le_trans (fundY2_bound_neg hη)
      (mul_le_mul_of_nonneg_right hC4 (by positivity))
  · exact le_trans (fundY2'_bound_neg hη) hC5
  · exact le_trans (fundY2_bound_pos hη) (mul_le_mul_of_nonneg_right hC2 (exp_pos _).le)
  · exact le_trans (fund_cross_bound ht hts ha hb)
      (mul_le_mul_of_nonneg_right hC3 (exp_pos _).le)

end ThermoBlowup
