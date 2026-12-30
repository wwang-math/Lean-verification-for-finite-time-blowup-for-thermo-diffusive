/-
# Scalar ingredients of Theorem `innercountv4:theorem`

> **Theorem `innercountv4:theorem`.** There exists `ε_* > 0` such that, for each fixed
> `1 < L < 1 + ε_*`, the only eigenvalue of `𝓛_L` in `{Re Ω ≥ 0}` is a positive algebraically
> simple eigenvalue `Ω₁(L)`, with `√Ω₁(L) = (√L - 1)/4 + O((L-1)²)`.

Here `𝓛_L(φ, ψ) = (L^{-1}(φ'' - qφ - Vψ), ψ'' + qφ + Vψ)` on `H²(ℝ)²`. The theorem rests on
Lemma `thresholdv4:lemma` (`ThresholdOperator.lean`), on a holomorphic Birman–Schwinger family
(`innercountv4:analytic`), Riesz projections and Rouché's theorem, which are not formalized. Its
proof also uses three scalar facts, proved here.

* `reaction_bound`: the reaction matrix `(φ, ψ) ↦ (-L^{-1}(qφ + Vψ), qφ + Vψ)` has pointwise
  operator norm at most `C_R = √((1 + L^{-2})(1/4 + 1/(4e²)))`, and `C_R < 1` for `L ≥ 1`.
* `ground_state_identity`: with `v = |ϑ'|` (which obeys `v'' = q(1-ϑ)v`), every real `ψ ∈ C¹`
  with compact support satisfies `∫ (ψ'² + q(1-ϑ)ψ²) = ∫ v² ((ψ/v)')² ≥ 0`. This is the
  nonnegativity of the scalar operator `-∂² + q(1-ϑ)` used to exclude `Ω ∉ (-∞, 0]` at `L = 1`
  (the potential `q(1-ϑ)` is negative where `ϑ > 1`).
* `zero_energy_not_L2`: the zero-energy solutions `v = |ϑ'|` and `v(x)∫_0^x v^{-2}` have no
  nonzero linear combination that is square integrable at the left end, so zero is not an
  eigenvalue.
-/
import ThermoBlowup.ThresholdOperator

open Real Set Filter Topology MeasureTheory intervalIntegral

namespace ThermoBlowup

/-! ### The reaction matrix -/

lemma innerQ_pos' (x : ℝ) : 0 < innerQ x := by unfold innerQ; positivity

lemma innerQ_le_half (x : ℝ) : innerQ x ≤ 1 / 2 := by
  unfold innerQ
  have := innerTheta_pos x
  have : exp (-innerTheta x) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  linarith

/-- `V = ϑe^{-ϑ}/2 ≤ 1/(2e)`. -/
lemma thV_le (x : ℝ) : thV x ≤ 1 / (2 * exp 1) := by
  rw [thV_eq]
  have h1 : innerTheta x ≤ exp (innerTheta x - 1) := by
    linarith [add_one_le_exp (innerTheta x - 1)]
  have h2 : innerTheta x * exp (-innerTheta x) ≤ exp (-1) := by
    calc innerTheta x * exp (-innerTheta x) ≤ exp (innerTheta x - 1) * exp (-innerTheta x) :=
          mul_le_mul_of_nonneg_right h1 (exp_pos _).le
      _ = exp (-1) := by rw [← exp_add]; congr 1; ring
  have h3 : exp (-1) = (exp 1)⁻¹ := exp_neg 1
  have he := exp_pos 1
  calc innerTheta x * exp (-innerTheta x) / 2 ≤ exp (-1) / 2 := by linarith
    _ = 1 / (2 * exp 1) := by rw [h3]; field_simp

/-- **The reaction matrix bound.** For `L ≥ 1`, at every point,
`|(-L^{-1}(qφ + Vψ), qφ + Vψ)|² ≤ C_R² (φ² + ψ²)` with
`C_R² = (1 + L^{-2})(1/4 + 1/(4e²))`, and `C_R² < 1`. -/
theorem reaction_bound {L : ℝ} (hL : 1 ≤ L) (x φ ψ : ℝ) :
    (-(innerQ x * φ + thV x * ψ) / L) ^ 2 + (innerQ x * φ + thV x * ψ) ^ 2 ≤
        (1 + L⁻¹ ^ 2) * (1 / 4 + 1 / (4 * exp 1 ^ 2)) * (φ ^ 2 + ψ ^ 2) ∧
      (1 + L⁻¹ ^ 2) * (1 / 4 + 1 / (4 * exp 1 ^ 2)) < 1 := by
  have hq0 := innerQ_pos' x
  have hq := innerQ_le_half x
  have hV0 := (thV_pos x).le
  have hV := thV_le x
  have he1 : 1 < exp 1 := by have := add_one_le_exp (1 : ℝ); linarith
  have hq2 : innerQ x ^ 2 ≤ 1 / 4 := by nlinarith
  have hV2 : thV x ^ 2 ≤ 1 / (4 * exp 1 ^ 2) := by
    have : thV x ^ 2 ≤ (1 / (2 * exp 1)) ^ 2 := pow_le_pow_left₀ hV0 hV 2
    calc thV x ^ 2 ≤ (1 / (2 * exp 1)) ^ 2 := this
      _ = 1 / (4 * exp 1 ^ 2) := by field_simp; ring
  have hCS : (innerQ x * φ + thV x * ψ) ^ 2 ≤ (innerQ x ^ 2 + thV x ^ 2) * (φ ^ 2 + ψ ^ 2) := by
    nlinarith [sq_nonneg (innerQ x * ψ - thV x * φ)]
  have hL0 : 0 < L := by linarith
  have hLi : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL
  have hLi0 : 0 ≤ L⁻¹ := by positivity
  have hL2 : L⁻¹ ^ 2 ≤ 1 := by nlinarith
  have hs0 : 0 < 1 / (4 * exp 1 ^ 2) := by positivity
  have hs : 1 / (4 * exp 1 ^ 2) < 1 / 4 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  constructor
  · have e : (-(innerQ x * φ + thV x * ψ) / L) ^ 2 =
        L⁻¹ ^ 2 * (innerQ x * φ + thV x * ψ) ^ 2 := by
      field_simp
    rw [e]
    have hsum : innerQ x ^ 2 + thV x ^ 2 ≤ 1 / 4 + 1 / (4 * exp 1 ^ 2) := by linarith
    have hpos : 0 ≤ φ ^ 2 + ψ ^ 2 := by positivity
    calc L⁻¹ ^ 2 * (innerQ x * φ + thV x * ψ) ^ 2 + (innerQ x * φ + thV x * ψ) ^ 2
        = (1 + L⁻¹ ^ 2) * (innerQ x * φ + thV x * ψ) ^ 2 := by ring
      _ ≤ (1 + L⁻¹ ^ 2) * ((innerQ x ^ 2 + thV x ^ 2) * (φ ^ 2 + ψ ^ 2)) :=
          mul_le_mul_of_nonneg_left hCS (by positivity)
      _ ≤ (1 + L⁻¹ ^ 2) * ((1 / 4 + 1 / (4 * exp 1 ^ 2)) * (φ ^ 2 + ψ ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsum hpos) (by positivity)
      _ = _ := by ring
  · have h1 : (1 + L⁻¹ ^ 2) * (1 / 4 + 1 / (4 * exp 1 ^ 2)) ≤
        2 * (1 / 4 + 1 / (4 * exp 1 ^ 2)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith

/-! ### The ground-state identity -/

lemma hasCompactSupport_of_vanish {ψ g : ℝ → ℝ} (hs : HasCompactSupport ψ)
    (h : ∀ x, ψ x = 0 → g x = 0) : HasCompactSupport g :=
  hs.mono (fun x hx h0 => hx (h x h0))

/-- `(ψ/v)' = (ψ'v - ψv')/v²` with `v = |ϑ'|`, `v' = -V`. -/
lemma hasDerivAt_div_absD {ψ ψ' : ℝ → ℝ} {x : ℝ} (hψ : HasDerivAt ψ (ψ' x) x) :
    HasDerivAt (fun y => ψ y / absD y) ((ψ' x * absD x - ψ x * (-thV x)) / absD x ^ 2) x :=
  hψ.fun_div (hasDerivAt_absD x) (absD_pos x).ne'

/-- **The ground-state identity** for `v = |ϑ'|`: for real `ψ ∈ C¹` with compact support,
`∫ (ψ'² + q(1-ϑ)ψ²) = ∫ v² ((ψ/v)')²`. The difference of the integrands is the derivative of the
compactly supported function `v'ψ²/v`, because `v'' = q(1-ϑ)v`. -/
theorem ground_state_identity {ψ ψ' : ℝ → ℝ} (hψ : ∀ x, HasDerivAt ψ (ψ' x) x)
    (hψ'c : Continuous ψ') (hs : HasCompactSupport ψ) :
    ∫ x, (ψ' x ^ 2 + innerQ x * (1 - innerTheta x) * ψ x ^ 2) =
      ∫ x, absD x ^ 2 * ((ψ' x * absD x - ψ x * (-thV x)) / absD x ^ 2) ^ 2 := by
  have hψc : Continuous ψ := continuous_iff_continuousAt.mpr fun x => (hψ x).continuousAt
  have hψ'eq : ψ' = deriv ψ := funext fun x => (hψ x).deriv.symm
  have hs' : HasCompactSupport ψ' := by rw [hψ'eq]; exact hs.deriv
  have hqc : Continuous innerQ := by unfold innerQ; have := continuous_innerTheta; fun_prop
  have hθc := continuous_innerTheta
  have hvc := continuous_absD
  have hVc := continuous_thV
  have hv0 : ∀ x, absD x ≠ 0 := fun x => (absD_pos x).ne'
  -- the two integrands
  set Lf : ℝ → ℝ := fun x => ψ' x ^ 2 + innerQ x * (1 - innerTheta x) * ψ x ^ 2 with hLf
  set Rf : ℝ → ℝ := fun x => absD x ^ 2 * ((ψ' x * absD x - ψ x * (-thV x)) / absD x ^ 2) ^ 2
    with hRf
  have hLc : Continuous Lf := by simp only [hLf]; fun_prop
  have hRc : Continuous Rf := by
    simp only [hRf]
    exact (hvc.pow 2).mul ((((hψ'c.mul hvc).sub (hψc.mul hVc.neg)).div (hvc.pow 2)
      (fun x => pow_ne_zero 2 (hv0 x))).pow 2)
  have hψ2 : HasCompactSupport (fun x => ψ x ^ 2) :=
    hasCompactSupport_of_vanish hs (fun x h => by rw [h]; ring)
  have hLs : HasCompactSupport Lf := by
    have h1 : HasCompactSupport (fun x => ψ' x ^ 2) :=
      hs'.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
    have h2 : HasCompactSupport (fun x => innerQ x * (1 - innerTheta x) * ψ x ^ 2) :=
      hψ2.mul_left (f := fun x => innerQ x * (1 - innerTheta x))
    exact h1.add h2
  have hRs : HasCompactSupport Rf := by
    have hK : HasCompactSupport (fun x => ψ x ^ 2 + ψ' x ^ 2) := by
      have h1 : HasCompactSupport (fun x => ψ' x ^ 2) :=
        hasCompactSupport_of_vanish hs' (fun x h => by rw [h]; ring)
      exact hψ2.add h1
    refine hasCompactSupport_of_vanish hK (fun x h => ?_)
    have h1 : ψ x = 0 := by nlinarith [sq_nonneg (ψ x), sq_nonneg (ψ' x)]
    have h2 : ψ' x = 0 := by nlinarith [sq_nonneg (ψ x), sq_nonneg (ψ' x)]
    simp only [hRf, h1, h2]; ring
  have hLi : Integrable Lf := hLc.integrable_of_hasCompactSupport hLs
  have hRi : Integrable Rf := hRc.integrable_of_hasCompactSupport hRs
  -- the boundary term `T = v'ψ²/v`
  set T : ℝ → ℝ := fun x => -thV x * (ψ x * ψ x) / absD x with hT
  have hTd : ∀ x, HasDerivAt T (Lf x - Rf x) x := by
    intro x
    have h := (((hasDerivAt_thV x).fun_neg).fun_mul ((hψ x).fun_mul (hψ x))).fun_div
      (hasDerivAt_absD x) (hv0 x)
    refine h.congr_deriv ?_
    simp only [hLf, hRf]
    have hvx := hv0 x
    field_simp
    ring
  have hTc : Continuous T := by
    simp only [hT]
    exact ((hVc.neg.mul (hψc.mul hψc)).div hvc hv0)
  have hTs : HasCompactSupport T :=
    hasCompactSupport_of_vanish hs (fun x h => by simp only [hT, h]; ring)
  have hTi : Integrable T := hTc.integrable_of_hasCompactSupport hTs
  have hT0 : ∫ x, (Lf x - Rf x) = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable hTd (hLi.sub hRi) hTi
  rw [integral_sub hLi hRi] at hT0
  linarith

/-- **The scalar operator `-∂² + q(1-ϑ)` is nonnegative** on real `C¹` functions with compact
support. -/
theorem scalar_form_nonneg {ψ ψ' : ℝ → ℝ} (hψ : ∀ x, HasDerivAt ψ (ψ' x) x)
    (hψ'c : Continuous ψ') (hs : HasCompactSupport ψ) :
    0 ≤ ∫ x, (ψ' x ^ 2 + innerQ x * (1 - innerTheta x) * ψ x ^ 2) := by
  rw [ground_state_identity hψ hψ'c hs]
  exact integral_nonneg fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-! ### Zero energy -/

/-- A function whose square is integrable on `(-∞, 0]` cannot stay above a positive constant on a
left half-line. -/
lemma not_sq_integrable_of_ge {g : ℝ → ℝ} {ε R : ℝ} (hε : 0 < ε)
    (hg : ∀ x ≤ R, ε ≤ g x ^ 2) (hint : IntegrableOn (fun x => g x ^ 2) (Iic 0)) : False := by
  have hR : IntegrableOn (fun x => g x ^ 2) (Iic (min R 0)) :=
    hint.mono_set (Iic_subset_Iic.mpr (min_le_right _ _))
  have hc : IntegrableOn (fun _ : ℝ => ε) (Iic (min R 0)) := by
    refine hR.mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    rw [Real.norm_eq_abs, abs_of_pos hε]
    exact hg x (le_trans hx (min_le_left _ _))
  rcases (integrableOn_const_iff (C := ε) eNorm_ne_top).1 hc with h | h
  · simp at h; linarith
  · rw [Real.volume_Iic] at h; exact absurd h (lt_irrefl _)

/-- `∫_0^x v^{-2} ≤ x` for `x ≤ 0` (since `v = |ϑ'| ≤ 1`). -/
lemma fundI_le_self {x : ℝ} (hx : x ≤ 0) : fundI x ≤ x := by
  unfold fundI
  rw [intervalIntegral.integral_symm]
  have h : ∫ t in x..0, (1 : ℝ) ≤ ∫ t in x..0, (innerF (innerTheta t))⁻¹ := by
    apply intervalIntegral.integral_mono_on hx (by simp) (continuous_invF.intervalIntegrable _ _)
    intro t _
    have h1 := innerF_innerTheta_pos t
    have h2 : innerF (innerTheta t) ≤ 1 := by
      rw [← absD_sq]; have := absD_le_one t; have := absD_pos t; nlinarith
    exact (one_le_inv₀ h1).mpr h2
  simp at h
  linarith

/-- **Zero is not an eigenvalue.** If a combination `αv + β v∫_0^x v^{-2}` of the zero-energy
solutions (`v = |ϑ'|`) is square integrable on `(-∞, 0]`, then `α = β = 0`. -/
theorem zero_energy_not_L2 {α β : ℝ}
    (hint : IntegrableOn (fun x => (α * absD x + β * (absD x * fundI x)) ^ 2) (Iic 0)) :
    α = 0 ∧ β = 0 := by
  by_cases hβ : β = 0
  · subst hβ
    refine ⟨?_, rfl⟩
    by_contra hα
    apply not_sq_integrable_of_ge (ε := α ^ 2 / 4) (R := 0) (by positivity) _ hint
    intro x hx
    simp only [zero_mul, add_zero]
    have h1 := half_le_absD hx
    have h2 : 1 / 4 ≤ absD x ^ 2 := by nlinarith
    have h3 : 0 ≤ α ^ 2 := sq_nonneg α
    calc α ^ 2 / 4 = α ^ 2 * (1 / 4) := by ring
      _ ≤ α ^ 2 * absD x ^ 2 := mul_le_mul_of_nonneg_left h2 h3
      _ = (α * absD x) ^ 2 := by ring
  · exfalso
    have hb : 0 < |β| := abs_pos.mpr hβ
    set R := -(2 * (|α| + 1) / |β|) with hR
    have hR0 : R ≤ 0 := by
      have : 0 ≤ 2 * (|α| + 1) / |β| := by positivity
      linarith
    apply not_sq_integrable_of_ge (ε := 1) (R := R) one_pos _ hint
    intro x hx
    have hx0 : x ≤ 0 := le_trans hx hR0
    have h1 := half_le_absD hx0
    have h2 := absD_le_one x
    have h3 := fundI_le_self hx0
    have hxR : 2 * (|α| + 1) / |β| ≤ -x := by rw [hR] at hx; linarith
    have hxb : 2 * (|α| + 1) ≤ |β| * (-x) := by
      rw [div_le_iff₀ hb] at hxR; linarith
    have hbig : |α| + 1 ≤ |β * (absD x * fundI x)| := by
      rw [abs_mul, abs_mul, abs_of_pos (absD_pos x), abs_of_nonpos (le_trans h3 hx0)]
      have h4 : 1 / 2 * (-x) ≤ absD x * (-fundI x) := by nlinarith
      have h5 := mul_le_mul_of_nonneg_left h4 hb.le
      linarith
    have hsmall : |α * absD x| ≤ |α| := by
      rw [abs_mul, abs_of_pos (absD_pos x)]
      exact mul_le_of_le_one_right (abs_nonneg α) h2
    have habs : 1 ≤ |α * absD x + β * (absD x * fundI x)| := by
      have := abs_sub_abs_le_abs_sub (β * (absD x * fundI x)) (-(α * absD x))
      rw [abs_neg, sub_neg_eq_add] at this
      have e : β * (absD x * fundI x) + α * absD x = α * absD x + β * (absD x * fundI x) := by
        ring
      rw [e] at this
      linarith
    exact one_le_sq_iff_one_le_abs _ |>.mpr habs

end ThermoBlowup
