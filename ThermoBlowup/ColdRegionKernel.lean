/-
# The cold-region boundary problem, Step 2: localization of the kernels

This file proves the kernel estimates `coldregv3:local-kernel` that the abstract theorem
`ColdData.cold_bvp` takes as inputs, following Step 2 of the proof of Theorem
`coldregv3:theorem`:

> Put `L₀ = 128 log P` and `ℓ_m = ℓ - L₀/P`. For large `β`, `W'(ξ)/P ≥ 1/4` on `[ℓ_m, ℓ]`.
> Consequently `d(t) ≥ P(ℓ - t)/4` on `[ℓ_m, ℓ]` and `d(t) ≥ L₀/4` on `[0, ℓ_m]`.
> Concavity of `U_K` gives `U_K(t)/U_K(ξ) ≤ 1 + ρ_K(ξ)(ξ - t) ≤ e^{CP(ξ-t)/Z}`.
> Also `U_K(t)/U_K(ξ) ≤ CP` and `e^{a(ξ²-t²)/(2ν)} ≤ CP²`. These facts imply
> `∫₀^ξ (U_K(t)/U_K(ξ))^j e^{a(ξ²-t²)/(2d_*)} e^{-d(t)/2} dt ≤ C B(ξ)`.

The estimate is proved here with the explicit constant `16`, for `j = 2`, `d_* = ν` and with
`e^{-d/2}` (`kernel_local`); the cases `j = 0`, `d_* = 1` and the weight `e^{-d}` used in
`ColdData` follow by monotonicity (`ColdData.of_inputs`). The inputs are:

* the lower bound `W' ≥ P/4` on `[ℓ - L₀/P, ℓ]` (`Wd_ge_quarter` proves it from
  `a(1 - ℓ + L₀/P) ≤ 1/2` and `P ≥ 4`, by a Gronwall argument for `W'`);
* the concavity ratio bound `U_K(ξ) ≤ U_K(t) ≤ U_K(ξ)(1 + R(ξ - t))` (`concave_ratio` proves it
  for a concave decreasing profile vanishing at `ζ`, with `R = 1/(ζ - ℓ)`);
* the smallness `2R + 2a ≤ P/16` and the polynomial bounds `e^a ≤ P²`, `P⁶ ≤ e^{L₀/8}`.
-/
import ThermoBlowup.ColdRegionBVP

open Real Set Filter Topology MeasureTheory intervalIntegral

namespace ThermoBlowup

/-! ### Concavity of the Kummer profile -/

/-- **The concavity ratio bound.** If `f' ≤ 0` is antitone on `[0, B]`, `f(B) = 0` and
`0 ≤ x ≤ y < B`, then `f(y) ≤ f(x) ≤ f(y)(1 + (y - x)/(B - y))`. -/
lemma concave_ratio {f f' : ℝ → ℝ} {B x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hyB : y < B)
    (hf : ∀ s ∈ Icc 0 B, HasDerivAt f (f' s) s) (hanti : AntitoneOn f' (Icc 0 B))
    (hfB : f B = 0) (hf'0 : ∀ s ∈ Icc 0 B, f' s ≤ 0) :
    f y ≤ f x ∧ f x ≤ f y * (1 + (y - x) / (B - y)) := by
  have hsub1 : Icc x y ⊆ Icc 0 B := Icc_subset_Icc hx hyB.le
  have hsub2 : Icc y B ⊆ Icc 0 B := Icc_subset_Icc (hx.trans hxy) le_rfl
  have hy : y ∈ Icc 0 B := ⟨hx.trans hxy, hyB.le⟩
  have hlin : ∀ s, HasDerivAt (fun s => f' y * s) (f' y) s := fun s =>
    ((hasDerivAt_id s).const_mul (f' y)).congr_deriv (mul_one _)
  have h1 := sub_le_sub_of_hasDerivAt_le (φ := f) (φ' := f') (ψ := fun _ => f x)
    (ψ' := fun _ => 0) hxy (fun s hs => hf s (hsub1 hs)) (fun s _ => hasDerivAt_const s _)
    (fun s hs => hf'0 s (hsub1 hs))
  have h2 := sub_le_sub_of_hasDerivAt_le (φ := fun s => f' y * s) (φ' := fun _ => f' y)
    (ψ := f) (ψ' := f') hxy (fun s _ => hlin s) (fun s hs => hf s (hsub1 hs))
    (fun s hs => hanti (hsub1 hs) hy hs.2)
  have h3 := sub_le_sub_of_hasDerivAt_le (φ := f) (φ' := f') (ψ := fun s => f' y * s)
    (ψ' := fun _ => f' y) hyB.le (fun s hs => hf s (hsub2 hs)) (fun s _ => hlin s)
    (fun s hs => hanti hy (hsub2 hs) hs.1)
  simp only [sub_self] at h1 h2 h3
  rw [hfB] at h3
  refine ⟨by linarith, ?_⟩
  have hBy : 0 < B - y := by linarith
  have h4 : -f' y * (B - y) ≤ f y := by linarith
  have h5 : f x ≤ f y + -f' y * (y - x) := by linarith
  have h6 : -f' y * (y - x) ≤ f y * ((y - x) / (B - y)) := by
    rw [← mul_div_assoc, le_div_iff₀ hBy]
    have : 0 ≤ y - x := by linarith
    calc -f' y * (y - x) * (B - y) = (-f' y * (B - y)) * (y - x) := by ring
      _ ≤ f y * (y - x) := mul_le_mul_of_nonneg_right h4 this
  linarith [show f y * (1 + (y - x) / (B - y)) = f y + f y * ((y - x) / (B - y)) by ring]

/-! ### The depth near the edge -/

/-- **A Gronwall bound for `W'`:** `(W'(1) + 2) e^{-a(1-s)} ≤ W'(s) + 2` for `0 ≤ s ≤ 1`. -/
lemma Wd_gronwall {a s : ℝ} (ha : 0 ≤ a) (hs : s ∈ Icc (0 : ℝ) 1) :
    (Wd a 1 + 2) * exp (-(a * (1 - s))) ≤ Wd a s + 2 := by
  have hg : ∀ x, HasDerivAt (fun x => (Wd a x + 2) * exp (-(a * x)))
      (a * exp (-(a * x)) * Wd a x * (x - 1)) x := by
    intro x
    have h := ((hasDerivAt_Wd a x).add_const 2).fun_mul
      ((((hasDerivAt_id' x).const_mul a).fun_neg).exp)
    refine h.congr_deriv ?_
    ring
  have h := sub_le_sub_of_hasDerivAt_le (φ := fun x => (Wd a x + 2) * exp (-(a * x)))
    (φ' := fun x => a * exp (-(a * x)) * Wd a x * (x - 1)) (ψ := fun _ => (0 : ℝ))
    (ψ' := fun _ => 0) hs.2 (fun x _ => hg x) (fun x _ => hasDerivAt_const x 0) (fun x hx => by
      have h1 : 0 ≤ a * exp (-(a * x)) * Wd a x :=
        mul_nonneg (mul_nonneg ha (exp_pos _).le) (Wd_nonneg ha (hs.1.trans hx.1))
      have h2 : x - 1 ≤ 0 := by linarith [hx.2]
      exact mul_nonpos_of_nonneg_of_nonpos h1 h2)
  simp only [sub_self] at h
  have e : exp (-(a * (1 - s))) = exp (-(a * 1)) * exp (a * s) := by
    rw [← exp_add]; ring_nf
  have hes := exp_pos (a * s)
  have e2 : exp (-(a * s)) * exp (a * s) = 1 := by rw [← exp_add]; simp
  calc (Wd a 1 + 2) * exp (-(a * (1 - s))) = (Wd a 1 + 2) * exp (-(a * 1)) * exp (a * s) := by
        rw [e]; ring
    _ ≤ (Wd a s + 2) * exp (-(a * s)) * exp (a * s) :=
        mul_le_mul_of_nonneg_right (by linarith) hes.le
    _ = Wd a s + 2 := by rw [mul_assoc, e2, mul_one]

/-- **`W' ≥ P/4` near the edge:** if `P = W'(1) ≥ 4`, `0 ≤ s ≤ 1` and `a(1 - s) ≤ 1/2`, then
`W'(s) ≥ P/4`. -/
lemma Wd_ge_quarter {a s : ℝ} (ha : 0 ≤ a) (hs : s ∈ Icc (0 : ℝ) 1) (hP : 4 ≤ Wd a 1)
    (has : a * (1 - s) ≤ 1 / 2) : Wd a 1 / 4 ≤ Wd a s := by
  have h := Wd_gronwall ha hs
  have h1 : 1 / 2 ≤ exp (-(a * (1 - s))) := by
    have h2 : exp (-(1 / 2)) ≤ exp (-(a * (1 - s))) := exp_le_exp.mpr (by linarith)
    have h3 : exp (-(1 / 2 : ℝ)) * exp (1 / 2) = 1 := by rw [← exp_add]; simp
    have h4 := exp_half_lt_two
    have h5 := exp_pos (-(1 / 2 : ℝ))
    nlinarith
  have h6 : (Wd a 1 + 2) * (1 / 2) ≤ (Wd a 1 + 2) * exp (-(a * (1 - s))) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  linarith

/-- **Depth localization** (`coldregv3:depth-localization`), near part:
if `W' ≥ P/4` on `[t, ℓ]`, then `d(t) ≥ P(ℓ - t)/4`. -/
lemma depth_ge_near {a ℓ P t : ℝ} (htℓ : t ≤ ℓ) (hW : ∀ s ∈ Icc t ℓ, P / 4 ≤ Wd a s) :
    P * (ℓ - t) / 4 ≤ depth a ℓ t := by
  have h := sub_le_sub_of_hasDerivAt_le (φ := fun s => P / 4 * s) (φ' := fun _ => P / 4)
    (ψ := fun s => -depth a ℓ s) (ψ' := fun s => Wd a s) htℓ
    (fun s _ => ((hasDerivAt_id s).const_mul (P / 4)).congr_deriv (mul_one _))
    (fun s _ => (hasDerivAt_depth a ℓ s).neg.congr_deriv (neg_neg _)) hW
  simp only [depth_self, neg_zero] at h
  linarith

/-- The depth is nonincreasing on `[0, ∞)`. -/
lemma depth_anti {a ℓ s t : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (hst : s ≤ t) :
    depth a ℓ t ≤ depth a ℓ s := by
  have h := sub_le_sub_of_hasDerivAt_le (φ := fun _ => (0 : ℝ)) (φ' := fun _ => 0)
    (ψ := fun s => -depth a ℓ s) (ψ' := fun s => Wd a s) hst
    (fun s _ => hasDerivAt_const s 0)
    (fun s _ => (hasDerivAt_depth a ℓ s).neg.congr_deriv (neg_neg _))
    (fun u hu => Wd_nonneg ha (hs.trans hu.1))
  simp only [sub_self] at h
  linarith

/-! ### The localized kernel estimate -/

/-- **The localized kernel estimate** `coldregv3:local-kernel` (for `j = 2`, `d_* = ν`):
`∫₀^ξ (U_K(t)/U_K(ξ))² e^{a(ξ²-t²)/(2ν)} e^{-d(t)/2} dt ≤ 16 B(ξ)`.

Inputs: `ν ∈ [1/2, 1]`, `W' ≥ P/4` on `[ℓ - L₀/P, ℓ]`, the ratio bound
`U_K(ξ) ≤ U_K(t) ≤ U_K(ξ)(1 + R(ξ - t))`, and `2R + 2a ≤ P/16`, `e^a ≤ P²`,
`P⁶ ≤ e^{L₀/8}`. The integrand is bounded by `e^{-P(ℓ-ξ)/8} e^{-P(ξ-t)/16}` on the near
interval and by `4/P²` on the far interval. -/
theorem kernel_local {ν a ℓ P R L₀ : ℝ} {UK : ℝ → ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) (ha : 0 ≤ a)
    (hℓ1 : ℓ ≤ 1) (hP : 1 ≤ P) (hR : 0 ≤ R) (hRa : 2 * R + 2 * a ≤ P / 16)
    (hea : exp a ≤ P ^ 2) (hL : P ^ 6 ≤ exp (L₀ / 8))
    (hW : ∀ s ∈ Icc (ℓ - L₀ / P) ℓ, P / 4 ≤ Wd a s) (hUKc : ContinuousOn UK (Icc 0 ℓ))
    (hratio : ∀ t ξ, 0 ≤ t → t ≤ ξ → ξ ≤ ℓ →
      0 < UK ξ ∧ UK ξ ≤ UK t ∧ UK t ≤ UK ξ * (1 + R * (ξ - t)))
    {ξ : ℝ} (hξ : ξ ∈ Icc 0 ℓ) :
    ∫ t in (0 : ℝ)..ξ, (UK t / UK ξ) ^ 2 * exp (a * (ξ ^ 2 - t ^ 2) / (2 * ν)) *
      exp (-depth a ℓ t / 2) ≤ 16 * kernelB P ℓ ξ := by
  have hP0 : 0 < P := by linarith
  have hν0 : 0 < ν := by linarith [hν.1]
  have hL₀ : 0 ≤ L₀ := by
    by_contra h
    push Not at h
    have h1 : exp (L₀ / 8) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have h2 : 1 ≤ P ^ 6 := one_le_pow₀ hP
    linarith
  obtain ⟨hξ0, hξℓ⟩ := hξ
  have hUKξ := (hratio ξ ξ hξ0 le_rfl hξℓ).1
  set A := exp (-(P * (ℓ - ξ)) / 8) with hA
  -- the pointwise bound
  have hpt : ∀ t ∈ Icc 0 ξ, (UK t / UK ξ) ^ 2 * exp (a * (ξ ^ 2 - t ^ 2) / (2 * ν)) *
      exp (-depth a ℓ t / 2) ≤ A * exp (-(P * (ξ - t)) / 16) + 4 / P ^ 2 := by
    intro t ht
    obtain ⟨-, h1, h2⟩ := hratio t ξ ht.1 ht.2 hξℓ
    have hr1 : 1 ≤ UK t / UK ξ := by rw [le_div_iff₀ hUKξ]; linarith
    have hr2 : UK t / UK ξ ≤ 1 + R * (ξ - t) := by rw [div_le_iff₀ hUKξ]; linarith
    have hr0 : 0 ≤ UK t / UK ξ := by linarith
    have hts : 0 ≤ ξ - t := by linarith [ht.2]
    -- the Gaussian exponent
    have hg0 : 0 ≤ a * (ξ ^ 2 - t ^ 2) / (2 * ν) := by
      apply div_nonneg _ (by linarith)
      apply mul_nonneg ha
      nlinarith [ht.1, ht.2]
    have hg1 : a * (ξ ^ 2 - t ^ 2) / (2 * ν) ≤ 2 * a * (ξ - t) := by
      rw [div_le_iff₀ (by linarith)]
      have e : ξ ^ 2 - t ^ 2 = (ξ - t) * (ξ + t) := by ring
      have h3 : ξ + t ≤ 2 := by linarith [ht.2]
      have h4 : a * (ξ - t) * (ξ + t) ≤ a * (ξ - t) * 2 :=
        mul_le_mul_of_nonneg_left h3 (mul_nonneg ha hts)
      have h5 : a * (ξ - t) * 2 ≤ 2 * a * (ξ - t) * (2 * ν) := by
        have : 0 ≤ a * (ξ - t) := mul_nonneg ha hts
        nlinarith [hν.1]
      calc a * (ξ ^ 2 - t ^ 2) = a * (ξ - t) * (ξ + t) := by rw [e]; ring
        _ ≤ 2 * a * (ξ - t) * (2 * ν) := h4.trans h5
    have hg2 : a * (ξ ^ 2 - t ^ 2) / (2 * ν) ≤ a := by
      rw [div_le_iff₀ (by linarith)]
      have h3 : ξ ^ 2 - t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
      have h4 : a * (ξ ^ 2 - t ^ 2) ≤ a * 1 := mul_le_mul_of_nonneg_left h3 ha
      nlinarith [hν.1]
    have hd0 : 0 ≤ depth a ℓ t := depth_nonneg ha ⟨ht.1, ht.2.trans hξℓ⟩
    by_cases hnear : ℓ - L₀ / P ≤ t
    · -- near interval
      have hd := depth_ge_near (a := a) (P := P) (ht.2.trans hξℓ)
        (fun s hs => hW s ⟨hnear.trans hs.1, hs.2⟩)
      have hsq : (UK t / UK ξ) ^ 2 ≤ exp (2 * R * (ξ - t)) := by
        have h3 : 1 + R * (ξ - t) ≤ exp (R * (ξ - t)) := by
          linarith [add_one_le_exp (R * (ξ - t))]
        calc (UK t / UK ξ) ^ 2 ≤ (exp (R * (ξ - t))) ^ 2 :=
              pow_le_pow_left₀ hr0 (hr2.trans h3) 2
          _ = exp (2 * R * (ξ - t)) := by rw [← exp_nat_mul]; ring_nf
      have hprod : (UK t / UK ξ) ^ 2 * exp (a * (ξ ^ 2 - t ^ 2) / (2 * ν)) *
          exp (-depth a ℓ t / 2) ≤
            exp (2 * R * (ξ - t)) * exp (2 * a * (ξ - t)) * exp (-(P * (ℓ - t)) / 8) := by
        apply mul_le_mul (mul_le_mul hsq (exp_le_exp.mpr hg1) (exp_pos _).le (exp_pos _).le)
          (exp_le_exp.mpr (by linarith)) (exp_pos _).le (by positivity)
      have hexp : exp (2 * R * (ξ - t)) * exp (2 * a * (ξ - t)) * exp (-(P * (ℓ - t)) / 8) ≤
          A * exp (-(P * (ξ - t)) / 16) := by
        rw [hA, ← exp_add, ← exp_add, ← exp_add]
        apply exp_le_exp.mpr
        have h3 : (2 * R + 2 * a) * (ξ - t) ≤ P / 16 * (ξ - t) :=
          mul_le_mul_of_nonneg_right hRa hts
        nlinarith
      have h4 : 0 ≤ 4 / P ^ 2 := by positivity
      linarith
    · -- far interval
      push Not at hnear
      have hm0 : 0 ≤ ℓ - L₀ / P := ht.1.trans hnear.le
      have hd1 := depth_anti (ℓ := ℓ) ha ht.1 hnear.le
      have hd2 := depth_ge_near (a := a) (P := P) (t := ℓ - L₀ / P)
        (by have : 0 ≤ L₀ / P := div_nonneg hL₀ hP0.le; linarith) hW
      have hd3 : L₀ / 4 ≤ depth a ℓ t := by
        have e : P * (ℓ - (ℓ - L₀ / P)) / 4 = L₀ / 4 := by field_simp; ring
        linarith
      have hsq : (UK t / UK ξ) ^ 2 ≤ 4 * P ^ 2 := by
        have h3 : R * (ξ - t) ≤ P := by
          have : ξ - t ≤ 1 := by linarith [ht.1, hξℓ]
          nlinarith
        have h5 : UK t / UK ξ ≤ 2 * P := by linarith
        calc (UK t / UK ξ) ^ 2 ≤ (2 * P) ^ 2 := pow_le_pow_left₀ hr0 h5 2
          _ = 4 * P ^ 2 := by ring
      have hde : exp (-depth a ℓ t / 2) ≤ 1 / P ^ 6 := by
        have h3 : exp (-depth a ℓ t / 2) ≤ exp (-(L₀ / 8)) := exp_le_exp.mpr (by linarith)
        have h4 : exp (-(L₀ / 8)) = (exp (L₀ / 8))⁻¹ := exp_neg _
        have h5 : (exp (L₀ / 8))⁻¹ ≤ (P ^ 6)⁻¹ := inv_anti₀ (by positivity) hL
        rw [one_div]
        linarith
      have hprod : (UK t / UK ξ) ^ 2 * exp (a * (ξ ^ 2 - t ^ 2) / (2 * ν)) *
          exp (-depth a ℓ t / 2) ≤ 4 * P ^ 2 * P ^ 2 * (1 / P ^ 6) := by
        apply mul_le_mul (mul_le_mul hsq ((exp_le_exp.mpr hg2).trans hea) (exp_pos _).le
          (by positivity)) hde (exp_pos _).le (by positivity)
      have e : 4 * P ^ 2 * P ^ 2 * (1 / P ^ 6) = 4 / P ^ 2 := by field_simp
      have h6 : 0 ≤ A * exp (-(P * (ξ - t)) / 16) := by positivity
      linarith
  -- integrate the pointwise bound
  have hint1 : IntervalIntegrable (fun t => (UK t / UK ξ) ^ 2 *
      exp (a * (ξ ^ 2 - t ^ 2) / (2 * ν)) * exp (-depth a ℓ t / 2)) volume 0 ξ := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hξ0]
    have hc : ContinuousOn UK (Icc 0 ξ) := hUKc.mono (Icc_subset_Icc le_rfl hξℓ)
    have hd := (continuous_depth a ℓ).continuousOn (s := Icc 0 ξ)
    exact ((hc.div_const _).pow 2).mul (by fun_prop) |>.mul
      ((hd.neg.div_const 2).rexp)
  have hG : ∀ t, HasDerivAt (fun t => A * (16 / P) * exp (-(P * (ξ - t)) / 16) + 4 / P ^ 2 * t)
      (A * exp (-(P * (ξ - t)) / 16) + 4 / P ^ 2) t := by
    intro t
    have h1 : HasDerivAt (fun t => -(P * (ξ - t)) / 16) (P / 16) t := by
      have := (((hasDerivAt_id t).const_sub ξ).const_mul P).neg.div_const 16
      refine this.congr_deriv ?_
      ring
    have h2 := (h1.exp.const_mul (A * (16 / P))).add ((hasDerivAt_id t).const_mul (4 / P ^ 2))
    refine h2.congr_deriv ?_
    field_simp
  have hint2 : IntervalIntegrable (fun t => A * exp (-(P * (ξ - t)) / 16) + 4 / P ^ 2)
      volume 0 ξ := (by fun_prop : Continuous fun t => A * exp (-(P * (ξ - t)) / 16) +
        4 / P ^ 2).intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on hξ0 hint1 hint2 hpt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hG t) hint2] at hmono
  have eG1 : A * (16 / P) * exp (-(P * (ξ - ξ)) / 16) + 4 / P ^ 2 * ξ =
      A * (16 / P) + 4 / P ^ 2 * ξ := by
    rw [sub_self, mul_zero, neg_zero, zero_div, exp_zero, mul_one]
  have eG0 : A * (16 / P) * exp (-(P * (ξ - 0)) / 16) + 4 / P ^ 2 * 0 =
      A * (16 / P) * exp (-(P * ξ) / 16) := by
    rw [sub_zero, mul_zero, add_zero]
  rw [eG1, eG0] at hmono
  have h1 : 0 ≤ A * (16 / P) * exp (-(P * ξ) / 16) := by positivity
  have h2 : 4 / P ^ 2 * ξ ≤ 4 / P ^ 2 * 1 :=
    mul_le_mul_of_nonneg_left (hξℓ.trans hℓ1) (by positivity)
  have h3 : 4 / P ^ 2 ≤ 16 / P ^ 2 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have e1 : A * (16 / P) = 16 * (A / P) := by ring
  have e2 : 16 * kernelB P ℓ ξ = 16 * (A / P) + 16 / P ^ 2 := by
    unfold kernelB; rw [← hA]; ring
  rw [e2]
  linarith

/-! ### The inputs of the abstract theorem -/

/-- **The kernel hypotheses of `ColdData` from elementary inputs** (Step 2): the localized kernel
estimate gives `kernel2` and `kernel0` with `C_B = 16`. -/
theorem ColdData.of_inputs {ν a μ ℓ P R L₀ : ℝ} {UK UK' : ℝ → ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1)
    (ha : 0 < a) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (hP : 1 ≤ P) (hR : 0 ≤ R)
    (hRa : 2 * R + 2 * a ≤ P / 16) (hea : exp a ≤ P ^ 2)
    (hL : P ^ 6 ≤ exp (L₀ / 8)) (hW : ∀ s ∈ Icc (ℓ - L₀ / P) ℓ, P / 4 ≤ Wd a s)
    (hUK : ∀ ξ ∈ Icc 0 ℓ, HasDerivAt UK (UK' ξ) ξ)
    (hUK' : ∀ ξ ∈ Icc 0 ℓ, HasDerivAt UK' ((a * ξ * UK' ξ - μ * UK ξ) / ν) ξ)
    (init : UK 0 = 1) (init' : UK' 0 = 0) (le_one : ∀ ξ ∈ Icc 0 ℓ, UK ξ ≤ 1)
    (hratio : ∀ t ξ, 0 ≤ t → t ≤ ξ → ξ ≤ ℓ →
      0 < UK ξ ∧ UK ξ ≤ UK t ∧ UK t ≤ UK ξ * (1 + R * (ξ - t))) :
    ColdData ν a μ ℓ P 16 UK UK' := by
  have hν0 : 0 < ν := by linarith [hν.1]
  have hUKc : ContinuousOn UK (Icc 0 ℓ) := fun ξ hξ => (hUK ξ hξ).continuousAt.continuousWithinAt
  have hK := fun ξ (hξ : ξ ∈ Icc (0 : ℝ) ℓ) =>
    kernel_local hν ha.le hℓ1 hP hR hRa hea hL hW hUKc hratio hξ
  -- integrability on `[0, ξ]`
  have hcont : ∀ ξ ∈ Icc (0 : ℝ) ℓ, ∀ (g : ℝ → ℝ), Continuous g →
      IntervalIntegrable (fun t => (UK t / UK ξ) ^ 2 * g t) volume 0 ξ := by
    intro ξ hξ g hg
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hξ.1]
    exact ((hUKc.mono (Icc_subset_Icc le_rfl hξ.2)).div_const _).pow 2 |>.mul hg.continuousOn
  have hdc := continuous_depth a ℓ
  refine ⟨hν0, ha, hℓ, hℓ1, by linarith, by norm_num, hUK, hUK', init, init',
    fun ξ hξ => (hratio ξ ξ hξ.1 le_rfl hξ.2).1, le_one, ?_, ?_⟩
  · intro ξ hξ
    refine le_trans (intervalIntegral.integral_mono_on hξ.1 ?_ ?_ fun t ht => ?_) (hK ξ hξ)
    · have := hcont ξ hξ (fun t => exp (a * (ξ ^ 2 - t ^ 2) / (2 * ν)) * exp (-depth a ℓ t))
        (by fun_prop)
      simpa only [mul_assoc] using this
    · have := hcont ξ hξ (fun t => exp (a * (ξ ^ 2 - t ^ 2) / (2 * ν)) * exp (-depth a ℓ t / 2))
        (by fun_prop)
      simpa only [mul_assoc] using this
    · have hd := depth_nonneg ha.le ⟨ht.1, ht.2.trans hξ.2⟩
      apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)
  · intro ξ hξ
    refine le_trans (intervalIntegral.integral_mono_on hξ.1 ?_ ?_ fun t ht => ?_) (hK ξ hξ)
    · exact (by fun_prop : Continuous fun t => exp (a * (ξ ^ 2 - t ^ 2) / 2) *
        exp (-depth a ℓ t)).intervalIntegrable _ _
    · have := hcont ξ hξ (fun t => exp (a * (ξ ^ 2 - t ^ 2) / (2 * ν)) * exp (-depth a ℓ t / 2))
        (by fun_prop)
      simpa only [mul_assoc] using this
    · have hd := depth_nonneg ha.le ⟨ht.1, ht.2.trans hξ.2⟩
      obtain ⟨hUKξ, h1, -⟩ := hratio t ξ ht.1 ht.2 hξ.2
      have hr1 : 1 ≤ (UK t / UK ξ) ^ 2 := by
        have : 1 ≤ UK t / UK ξ := by rw [le_div_iff₀ hUKξ]; linarith
        nlinarith
      have hg : a * (ξ ^ 2 - t ^ 2) / 2 ≤ a * (ξ ^ 2 - t ^ 2) / (2 * ν) := by
        have h2 : 0 ≤ a * (ξ ^ 2 - t ^ 2) := mul_nonneg ha.le (by nlinarith [ht.1, ht.2])
        exact div_le_div_of_nonneg_left h2 (by linarith) (by linarith [hν.2])
      calc exp (a * (ξ ^ 2 - t ^ 2) / 2) * exp (-depth a ℓ t) ≤
          1 * exp (a * (ξ ^ 2 - t ^ 2) / (2 * ν)) * exp (-depth a ℓ t / 2) := by
            rw [one_mul]
            exact mul_le_mul (exp_le_exp.mpr hg) (exp_le_exp.mpr (by linarith)) (exp_pos _).le
              (exp_pos _).le
        _ ≤ (UK t / UK ξ) ^ 2 * exp (a * (ξ ^ 2 - t ^ 2) / (2 * ν)) * exp (-depth a ℓ t / 2) := by
            apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr1 (exp_pos _).le)
              (exp_pos _).le

end ThermoBlowup
