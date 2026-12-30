/-
# Large-zero asymptotics of the cold scalar problem (Lemma `coldv3:asymptotics`)

> **Lemma `coldv3:asymptotics`.** As `b → ∞`,
> `σ(b) = √(2/π) b e^{-b²/2} (1 - b^{-2} + O(b^{-4}))`, `k(b) = b - b^{-1} + O(b^{-3})`,
> `σ'(b)/σ(b) = -b + b^{-1} + O(b^{-3})`, `d/db log(k(b)/b) = O(b^{-3})`.

Here `σ(b)` is the inverse of the first-zero map (`ColdFamily.sigmaOf`), `k(b) = -K'_{σ(b)}(b)`,
`J_∞ = √(π/2)`, `D(t) = ∫_0^t e^{s²/2} ds`, `J_b(t) = ∫_0^t m K`, `I₂(b) = ∫_0^b m K²` and
`m = e^{-x²/2}`.

The proof follows the paper. It uses the exact identities
`σ⁻¹ = J_b(b) D(b) - H_b` (with `0 ≤ H_b ≤ 8 log(1+b)`) and `k = σ e^{b²/2} J_b(b)`,
the mass bounds `0 ≤ J_∞ - J_b(b) ≤ e^{-b²/2}/b + 4 J_∞ σ log(1+b)` (and twice that for `I₂`),
the expansion `D(b) = e^{b²/2}(b^{-1} + b^{-3} + O(b^{-5}))`, and the shape formula
`σ'/σ = -k J_b(b)/I₂` from `ColdFamily.lean`.

This file contains the Gaussian and Dawson-type estimates and the first three formulas.
-/
import ThermoBlowup.ColdFamily
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Real.Pi.Bounds

open Real Set Filter Topology MeasureTheory intervalIntegral

namespace ThermoBlowup

/-! ### Gaussian and Dawson-type integrals -/

/-- `J_∞ = ∫_0^∞ e^{-s²/2} ds = √(π/2)`. -/
noncomputable def Jinf : ℝ := √(π / 2)

/-- `F(t) = ∫_0^t e^{-s²/2} ds`. -/
noncomputable def gaussF (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, exp (-s ^ 2 / 2)

/-- `D(t) = ∫_0^t e^{s²/2} ds`. -/
noncomputable def dawD (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, exp (s ^ 2 / 2)

lemma Jinf_pos : 0 < Jinf := sqrt_pos.mpr (by positivity)

lemma Jinf_le_two : Jinf ≤ 2 := by
  have h : π / 2 ≤ 2 ^ 2 := by have := pi_lt_d2; linarith
  calc Jinf = √(π / 2) := rfl
    _ ≤ √(2 ^ 2) := sqrt_le_sqrt h
    _ = 2 := sqrt_sq (by norm_num)

lemma hasDerivAt_gaussF (t : ℝ) : HasDerivAt gaussF (exp (-t ^ 2 / 2)) t :=
  ((by fun_prop : Continuous fun s : ℝ => exp (-s ^ 2 / 2)).integral_hasStrictDerivAt 0 t).hasDerivAt

lemma hasDerivAt_dawD (t : ℝ) : HasDerivAt dawD (exp (t ^ 2 / 2)) t :=
  ((by fun_prop : Continuous fun s : ℝ => exp (s ^ 2 / 2)).integral_hasStrictDerivAt 0 t).hasDerivAt

lemma gaussF_zero : gaussF 0 = 0 := by simp [gaussF]

lemma dawD_zero : dawD 0 = 0 := by simp [dawD]

lemma monotone_gaussF : Monotone gaussF :=
  monotone_of_deriv_nonneg (fun t => (hasDerivAt_gaussF t).differentiableAt)
    (fun t => by rw [(hasDerivAt_gaussF t).deriv]; exact (exp_pos _).le)

lemma gaussF_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ gaussF t := by
  rw [← gaussF_zero]; exact monotone_gaussF ht

/-- `F(t) → J_∞`. -/
theorem tendsto_gaussF : Tendsto gaussF atTop (𝓝 Jinf) := by
  have hint : IntegrableOn (fun s : ℝ => exp (-s ^ 2 / 2)) (Ioi 0) := by
    have := (integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).integrableOn (s := Ioi 0)
    refine this.congr_fun (fun s _ => ?_) measurableSet_Ioi
    simp only
    congr 1
    ring
  have h := intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  have hval : ∫ s in Ioi (0 : ℝ), exp (-s ^ 2 / 2) = Jinf := by
    have h1 := integral_gaussian_Ioi (1 / 2)
    have e : (fun x : ℝ => exp (-(1 / 2) * x ^ 2)) = fun x => exp (-x ^ 2 / 2) := by
      ext x; congr 1; ring
    rw [e] at h1
    rw [h1, Jinf, show π / (1 / 2) = 2 ^ 2 * (π / 2) by ring, sqrt_mul (by positivity),
      sqrt_sq (by norm_num)]
    ring
  rw [hval] at h
  exact h

lemma gaussF_le_Jinf (t : ℝ) : gaussF t ≤ Jinf :=
  monotone_gaussF.ge_of_tendsto tendsto_gaussF t

/-- The Gaussian tail: `J_∞ - F(t) ≤ e^{-t²/2}/t` for `t > 0`. -/
lemma Jinf_sub_gaussF_le {t : ℝ} (ht : 0 < t) : Jinf - gaussF t ≤ exp (-t ^ 2 / 2) / t := by
  have h := gauss_tail_bound (φ := fun s => gaussF s - Jinf) (φ' := fun s => exp (-s ^ 2 / 2))
    (M := 1) (q := 0) (c := 1) ht one_pos (by norm_num) zero_le_one
    (fun s _ => (hasDerivAt_gaussF s).sub_const Jinf)
    (fun s _ => by simp)
    (by have := tendsto_gaussF.sub_const Jinf; rwa [sub_self] at this)
  simp only [one_mul, div_one, zero_sub, rpow_neg_one] at h
  rw [div_eq_mul_inv, mul_comm]
  linarith

/-- `D(t) ≤ t e^{t²/2}` for `t ≥ 0`. -/
lemma dawD_le_mul {t : ℝ} (ht : 0 ≤ t) : dawD t ≤ t * exp (t ^ 2 / 2) := by
  have h := sub_le_sub_of_hasDerivAt_le (φ := dawD) (φ' := fun s => exp (s ^ 2 / 2))
    (ψ := fun s => s * exp (t ^ 2 / 2)) (ψ' := fun _ => exp (t ^ 2 / 2)) ht
    (fun s _ => hasDerivAt_dawD s)
    (fun s _ => ((hasDerivAt_id' s).mul_const _).congr_deriv (one_mul _))
    (fun s hs => exp_le_exp.mpr (by nlinarith [hs.1, hs.2]))
  rw [dawD_zero] at h
  linarith

/-- `D(t) ≤ (2/t)(e^{t²/2} - 1)` for `t > 0`. -/
lemma dawD_le {t : ℝ} (ht : 0 < t) : dawD t ≤ 2 / t * (exp (t ^ 2 / 2) - 1) := by
  have h := sub_le_sub_of_hasDerivAt_le (φ := dawD) (φ' := fun s => exp (s ^ 2 / 2))
    (ψ := fun s => 2 / t * exp (t * s / 2)) (ψ' := fun s => exp (t * s / 2)) ht.le
    (fun s _ => hasDerivAt_dawD s)
    (fun s _ => by
      have := (((hasDerivAt_id' s).const_mul t).div_const 2).exp.const_mul (2 / t)
      refine this.congr_deriv ?_
      field_simp)
    (fun s hs => exp_le_exp.mpr (by nlinarith [hs.1, hs.2]))
  rw [dawD_zero] at h
  simp only [mul_zero, zero_div, exp_zero, mul_one] at h
  rw [show t * t / 2 = t ^ 2 / 2 by ring] at h
  linarith

/-- `D(t) ≥ (e^{t²/2} - 1)/t` for `t > 0`. -/
lemma dawD_ge {t : ℝ} (ht : 0 < t) : (exp (t ^ 2 / 2) - 1) / t ≤ dawD t := by
  have h := sub_le_sub_of_hasDerivAt_le (φ := fun s => exp (s ^ 2 / 2) / t)
    (φ' := fun s => s * exp (s ^ 2 / 2) / t) (ψ := dawD) (ψ' := fun s => exp (s ^ 2 / 2)) ht.le
    (fun s _ => by
      have := ((hasDerivAt_sq' s).div_const 2).exp.div_const t
      refine this.congr_deriv ?_
      ring)
    (fun s _ => hasDerivAt_dawD s)
    (fun s hs => by
      rw [div_le_iff₀ ht]
      have := exp_pos (s ^ 2 / 2)
      nlinarith [hs.2])
  rw [dawD_zero] at h
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, exp_zero] at h
  rw [sub_div]
  linarith

/-- `m(t) D(t) ≤ 4/(1+t)` for `t ≥ 0`. -/
lemma m_dawD_le {t : ℝ} (ht : 0 ≤ t) : exp (-t ^ 2 / 2) * dawD t ≤ 4 / (1 + t) := by
  have he : exp (-t ^ 2 / 2) * exp (t ^ 2 / 2) = 1 := by rw [← exp_add]; ring_nf; simp
  rw [le_div_iff₀ (by linarith)]
  rcases le_or_gt t 1 with h1 | h1
  · have h := dawD_le_mul ht
    have : exp (-t ^ 2 / 2) * dawD t ≤ t := by
      calc exp (-t ^ 2 / 2) * dawD t ≤ exp (-t ^ 2 / 2) * (t * exp (t ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_left h (exp_pos _).le
        _ = t := by rw [mul_left_comm, he, mul_one]
    nlinarith [exp_pos (-t ^ 2 / 2)]
  · have h := dawD_le (by linarith : (0 : ℝ) < t)
    have : exp (-t ^ 2 / 2) * dawD t ≤ 2 / t := by
      calc exp (-t ^ 2 / 2) * dawD t ≤ exp (-t ^ 2 / 2) * (2 / t * (exp (t ^ 2 / 2) - 1)) :=
            mul_le_mul_of_nonneg_left h (exp_pos _).le
        _ ≤ exp (-t ^ 2 / 2) * (2 / t * exp (t ^ 2 / 2)) := by
            apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
            have : 0 < 2 / t := by positivity
            nlinarith
        _ = 2 / t := by rw [mul_left_comm, he, mul_one]
    have h2 : 2 / t * (1 + t) ≤ 4 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; linarith
    have h3 : 0 ≤ exp (-t ^ 2 / 2) * dawD t := by
      have := dawD_ge (by linarith : (0 : ℝ) < t)
      have : 0 ≤ (exp (t ^ 2 / 2) - 1) / t := by
        apply div_nonneg _ (by linarith)
        have := one_le_exp (show 0 ≤ t ^ 2 / 2 by positivity); linarith
      exact mul_nonneg (exp_pos _).le (by linarith)
    nlinarith

/-- The Mills-ratio bound `e^{t²/2}(J_∞ - F(t)) ≤ 8/(1+t)` for `t ≥ 0`. -/
lemma tail_mills {t : ℝ} (ht : 0 ≤ t) : exp (t ^ 2 / 2) * (Jinf - gaussF t) ≤ 8 / (1 + t) := by
  have he : exp (t ^ 2 / 2) * exp (-t ^ 2 / 2) = 1 := by rw [← exp_add]; ring_nf; simp
  rw [le_div_iff₀ (by linarith)]
  have hnn : 0 ≤ Jinf - gaussF t := by linarith [gaussF_le_Jinf t]
  rcases le_or_gt t 1 with h1 | h1
  · have hJ : Jinf - gaussF t ≤ 2 := by linarith [gaussF_nonneg ht, Jinf_le_two]
    have hE : exp (t ^ 2 / 2) ≤ 2 := by
      have h12 : exp (t ^ 2 / 2) ≤ exp (1 / 2) := exp_le_exp.mpr (by nlinarith)
      have h2 : exp (1 / 2) * exp (1 / 2) = exp 1 := by rw [← exp_add]; norm_num
      have h3 : exp 1 < 4 := by linarith [exp_one_lt_d9]
      nlinarith [exp_pos (1 / 2 : ℝ)]
    have : exp (t ^ 2 / 2) * (Jinf - gaussF t) ≤ 4 := by
      nlinarith [exp_pos (t ^ 2 / 2)]
    nlinarith [exp_pos (t ^ 2 / 2)]
  · have h := Jinf_sub_gaussF_le (by linarith : (0 : ℝ) < t)
    have : exp (t ^ 2 / 2) * (Jinf - gaussF t) ≤ 1 / t := by
      calc exp (t ^ 2 / 2) * (Jinf - gaussF t) ≤ exp (t ^ 2 / 2) * (exp (-t ^ 2 / 2) / t) :=
            mul_le_mul_of_nonneg_left h (exp_pos _).le
        _ = 1 / t := by rw [mul_div_assoc', he]
    have h2 : 1 / t * (1 + t) ≤ 8 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; linarith
    nlinarith [exp_pos (t ^ 2 / 2)]

/-- The expansion `D(b) = e^{b²/2}(b^{-1} + b^{-3} + O(b^{-5}))`. -/
theorem dawD_expansion : ∀ᶠ b in atTop,
    |dawD b - exp (b ^ 2 / 2) * (1 / b + 1 / b ^ 3)| ≤ 7 * (exp (b ^ 2 / 2) / b ^ 5) := by
  -- `Φ(b) = e^{b²/2}(1/b + 1/b³)` has `Φ' = e^{b²/2}(1 - 3/b⁴)`
  have hΦ : ∀ b : ℝ, 0 < b → HasDerivAt (fun b => exp (b ^ 2 / 2) * (1 / b + 1 / b ^ 3))
      (exp (b ^ 2 / 2) * (1 - 3 / b ^ 4)) b := by
    intro b hb
    have h1 := ((hasDerivAt_sq' b).div_const 2).exp
    have h2 : HasDerivAt (fun b : ℝ => 1 / b + 1 / b ^ 3) (-(1 / b ^ 2) - 3 / b ^ 4) b := by
      have := ((hasDerivAt_inv hb.ne').fun_add ((hasDerivAt_pow 3 b).inv
        (pow_ne_zero 3 hb.ne')))
      refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
      · field_simp; ring
      · simp [one_div]
    refine (h1.fun_mul h2).congr_deriv ?_
    field_simp
    ring
  -- `ψ(s) = 6 e^{s²/2}/s⁵` has `ψ' ≥ 3 e^{s²/2}/s⁴` for `s ≥ 4`
  have hψ : ∀ s : ℝ, 0 < s → HasDerivAt (fun s => 6 * (exp (s ^ 2 / 2) / s ^ 5))
      (6 * (exp (s ^ 2 / 2) * (1 / s ^ 4 - 5 / s ^ 6))) s := by
    intro s hs
    have := (((hasDerivAt_sq' s).div_const 2).exp.div (hasDerivAt_pow 5 s)
      (pow_ne_zero 5 hs.ne')).const_mul 6
    refine this.congr_deriv ?_
    field_simp
    ring
  set c₄ := dawD 4 - exp ((4 : ℝ) ^ 2 / 2) * (1 / 4 + 1 / 4 ^ 3) with hc₄
  -- `exp(b²/2)/b⁵ → ∞`
  have hgrow : ∀ᶠ b in atTop, |c₄| ≤ exp (b ^ 2 / 2) / b ^ 5 := by
    have h := tendsto_rpow_gauss 5 one_pos
    have hK : 0 < 1 / (|c₄| + 1) := by positivity
    filter_upwards [h.eventually (gt_mem_nhds hK), eventually_gt_atTop 0] with b hb hb0
    have e : b ^ (5 : ℝ) * exp (-(1 * b ^ 2) / 2) = b ^ 5 / exp (b ^ 2 / 2) := by
      rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, rpow_natCast, eq_div_iff (exp_pos _).ne',
        mul_assoc, ← exp_add]
      ring_nf
      simp
    rw [e, div_lt_div_iff₀ (exp_pos _) (by positivity), one_mul] at hb
    rw [le_div_iff₀ (by positivity)]
    nlinarith [pow_pos hb0 5, abs_nonneg c₄]
  filter_upwards [hgrow, eventually_ge_atTop 4] with b hc hb4
  have hb0 : 0 < b := by linarith
  -- `(D - Φ)' = 3 e^{s²/2}/s⁴ ∈ [0, ψ']`
  have hdiff : ∀ s ∈ Icc 4 b, HasDerivAt (fun s => dawD s - exp (s ^ 2 / 2) * (1 / s + 1 / s ^ 3))
      (exp (s ^ 2 / 2) - exp (s ^ 2 / 2) * (1 - 3 / s ^ 4)) s :=
    fun s hs => (hasDerivAt_dawD s).fun_sub (hΦ s (by linarith [hs.1]))
  have hup := sub_le_sub_of_hasDerivAt_le hb4 hdiff (fun s hs => hψ s (by linarith [hs.1]))
    (fun s hs => by
      have hs4 : 4 ≤ s := hs.1
      have hs0 : 0 < s := by linarith
      have he := exp_pos (s ^ 2 / 2)
      have : exp (s ^ 2 / 2) - exp (s ^ 2 / 2) * (1 - 3 / s ^ 4) = exp (s ^ 2 / 2) * (3 / s ^ 4) :=
        by ring
      rw [this]
      have key : 3 / s ^ 4 ≤ 6 * (1 / s ^ 4 - 5 / s ^ 6) := by
        have hs6 : 0 < s ^ 6 := by positivity
        have e : 6 * (1 / s ^ 4 - 5 / s ^ 6) - 3 / s ^ 4 = 3 * (s ^ 2 - 10) / s ^ 6 := by
          field_simp
          ring
        have : 0 ≤ 3 * (s ^ 2 - 10) / s ^ 6 := by
          apply div_nonneg _ hs6.le
          nlinarith
        linarith
      calc exp (s ^ 2 / 2) * (3 / s ^ 4) ≤ exp (s ^ 2 / 2) * (6 * (1 / s ^ 4 - 5 / s ^ 6)) :=
            mul_le_mul_of_nonneg_left key he.le
        _ = 6 * (exp (s ^ 2 / 2) * (1 / s ^ 4 - 5 / s ^ 6)) := by ring)
  have hlow := sub_le_sub_of_hasDerivAt_le (φ := fun _ => (0 : ℝ)) (φ' := fun _ => 0) hb4
    (fun s _ => hasDerivAt_const s 0) hdiff
    (fun s hs => by
      have hs0 : 0 < s := by linarith [hs.1]
      have : exp (s ^ 2 / 2) - exp (s ^ 2 / 2) * (1 - 3 / s ^ 4) = exp (s ^ 2 / 2) * (3 / s ^ 4) :=
        by ring
      rw [this]; positivity)
  simp only [sub_self] at hlow
  rw [← hc₄] at hup hlow
  have hψ4 : 0 ≤ 6 * (exp ((4 : ℝ) ^ 2 / 2) / 4 ^ 5) := by positivity
  rw [abs_le]
  constructor
  · have := neg_abs_le c₄
    have : 0 ≤ exp (b ^ 2 / 2) / b ^ 5 := by positivity
    linarith
  · have := le_abs_self c₄
    linarith

lemma monotone_dawD : Monotone dawD :=
  monotone_of_deriv_nonneg (fun t => (hasDerivAt_dawD t).differentiableAt)
    (fun t => by rw [(hasDerivAt_dawD t).deriv]; exact (exp_pos _).le)

lemma dawD_pos {t : ℝ} (ht : 0 < t) : 0 < dawD t := by
  have h := dawD_ge ht
  have : 1 < exp (t ^ 2 / 2) := one_lt_exp_iff.mpr (by positivity)
  have : 0 < (exp (t ^ 2 / 2) - 1) / t := div_pos (by linarith) ht
  linarith

lemma exp_half_lt_two : exp (1 / 2) < 2 := by
  have h2 : exp (1 / 2) * exp (1 / 2) = exp 1 := by rw [← exp_add]; norm_num
  have h3 : exp 1 < 4 := by linarith [exp_one_lt_d9]
  nlinarith [exp_pos (1 / 2 : ℝ)]

lemma dawD_one_le : dawD 1 ≤ 2 := by
  have h := dawD_le_mul zero_le_one
  have := exp_half_lt_two
  norm_num at h
  linarith

lemma one_le_Jinf : 1 ≤ Jinf := by
  have h : (1 : ℝ) ≤ π / 2 := by have := pi_gt_three; linarith
  calc (1 : ℝ) = √1 := sqrt_one.symm
    _ ≤ √(π / 2) := sqrt_le_sqrt h

lemma sqrt_two_div_pi : √(2 / π) = Jinf⁻¹ := by
  rw [Jinf, ← sqrt_inv, inv_div]

lemma eventually_pow_mul_gauss_le (n : ℕ) : ∀ᶠ b : ℝ in atTop, b ^ n * exp (-b ^ 2 / 2) ≤ 1 := by
  have h := tendsto_rpow_gauss (n : ℝ) one_pos
  filter_upwards [h.eventually (gt_mem_nhds one_pos)] with b hb
  rw [rpow_natCast, one_mul] at hb
  exact hb.le

/-! ### Bounds for one solution up to its first zero -/

/-- The flux `j(t) = -m(t) K'(t)/σ`. For a solution it equals `J(t) = ∫_0^t m K`
(`ColdSol.J_eq_flux`). -/
noncomputable def coldFlux (σ : ℝ) (K' : ℝ → ℝ) (t : ℝ) : ℝ := -(exp (-t ^ 2 / 2) * K' t) / σ

lemma neg_deriv_eq_flux {σ : ℝ} {K' : ℝ → ℝ} (hσ : σ ≠ 0) (t : ℝ) :
    -K' t = σ * exp (t ^ 2 / 2) * coldFlux σ K' t := by
  have he : exp (t ^ 2 / 2) * exp (-t ^ 2 / 2) = 1 := by rw [← exp_add]; ring_nf; simp
  have hσ' : σ * σ⁻¹ = 1 := mul_inv_cancel₀ hσ
  unfold coldFlux
  rw [show -(exp (-t ^ 2 / 2) * K' t) / σ = -(exp (-t ^ 2 / 2) * K' t) * σ⁻¹ from
    div_eq_mul_inv _ _]
  linear_combination (exp (t ^ 2 / 2) * exp (-t ^ 2 / 2) * K' t) * hσ' + K' t * he

namespace ColdSol

variable {σ : ℝ} {K K' : ℝ → ℝ}

lemma coldFlux_zero (h : ColdSol σ K K') : coldFlux σ K' 0 = 0 := by
  simp [coldFlux, h.init']

/-- `j' = m K`. -/
lemma hasDerivAt_flux (h : ColdSol σ K K') (hσ : σ ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (coldFlux σ K') (exp (-t ^ 2 / 2) * K t) t := by
  have := (((hasDerivAt_gaussian t).fun_mul (h.hK' t ht)).fun_neg).div_const σ
  refine this.congr_deriv ?_
  field_simp
  ring

lemma J_eq_flux (h : ColdSol σ K K') (hσ : σ ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x in (0 : ℝ)..t, exp (-x ^ 2 / 2) * K x = coldFlux σ K' t := by
  unfold coldFlux
  rw [h.cold_flux ht]
  field_simp

lemma K_mem (h : ColdSol σ K K') (hσ : 0 < σ) {b : ℝ} (hb : IsFirstZero K b) {t : ℝ}
    (ht : t ∈ Icc 0 b) : 0 ≤ K t ∧ K t ≤ 1 := by
  have hs := (h.cold_signs hσ hb).1
  rcases ht.1.eq_or_lt with h0 | h0
  · rw [← h0, h.init]; norm_num
  rcases ht.2.eq_or_lt with h1 | h1
  · rw [h1, hb.2.1]; norm_num
  have := hs t ⟨h0, h1⟩
  exact ⟨this.1.le, this.2.1.le⟩

/-- `0 ≤ j(t) - j(s) ≤ F(t) - F(s)` for `0 ≤ s ≤ t ≤ b`. -/
lemma flux_incr (h : ColdSol σ K K') (hσ : 0 < σ) {b : ℝ} (hb : IsFirstZero K b) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    0 ≤ coldFlux σ K' t - coldFlux σ K' s ∧
      coldFlux σ K' t - coldFlux σ K' s ≤ gaussF t - gaussF s := by
  constructor
  · have := sub_le_sub_of_hasDerivAt_le (φ := fun _ => (0 : ℝ)) (φ' := fun _ => 0) hst
      (fun x _ => hasDerivAt_const x 0) (fun x hx => h.hasDerivAt_flux hσ.ne' (hs.trans hx.1))
      (fun x hx => mul_nonneg (exp_pos _).le
        (h.K_mem hσ hb ⟨hs.trans hx.1, hx.2.trans htb⟩).1)
    simpa using this
  · exact sub_le_sub_of_hasDerivAt_le hst (fun x hx => h.hasDerivAt_flux hσ.ne' (hs.trans hx.1))
      (fun x _ => hasDerivAt_gaussF x)
      (fun x hx => mul_le_of_le_one_right (exp_pos _).le
        (h.K_mem hσ hb ⟨hs.trans hx.1, hx.2.trans htb⟩).2)

lemma flux_mem (h : ColdSol σ K K') (hσ : 0 < σ) {b : ℝ} (hb : IsFirstZero K b) {t : ℝ}
    (ht : t ∈ Icc 0 b) : 0 ≤ coldFlux σ K' t ∧ coldFlux σ K' t ≤ Jinf := by
  have := h.flux_incr hσ hb le_rfl ht.1 ht.2
  rw [h.coldFlux_zero, gaussF_zero, sub_zero, sub_zero] at this
  exact ⟨this.1, this.2.trans (gaussF_le_Jinf t)⟩

/-- `0 ≤ 1 - K(t) ≤ J_∞ σ D(t)` on `[0, b]`. -/
lemma one_sub_K_le (h : ColdSol σ K K') (hσ : 0 < σ) {b : ℝ} (hb : IsFirstZero K b) {t : ℝ}
    (ht : t ∈ Icc 0 b) : 1 - K t ≤ Jinf * σ * dawD t := by
  have hc := sub_le_sub_of_hasDerivAt_le (φ := fun s => 1 - K s) (φ' := fun s => -K' s)
    (ψ := fun s => Jinf * σ * dawD s) (ψ' := fun s => Jinf * σ * exp (s ^ 2 / 2)) ht.1
    (fun s hs => (h.hK s hs.1).const_sub 1)
    (fun s _ => (hasDerivAt_dawD s).const_mul _)
    (fun s hs => by
      rw [neg_deriv_eq_flux hσ.ne' s]
      have hj := (h.flux_mem hσ hb ⟨hs.1, hs.2.trans ht.2⟩).2
      calc σ * exp (s ^ 2 / 2) * coldFlux σ K' s ≤ σ * exp (s ^ 2 / 2) * Jinf :=
            mul_le_mul_of_nonneg_left hj (by positivity)
        _ = Jinf * σ * exp (s ^ 2 / 2) := by ring)
  simp only [h.init, dawD_zero, mul_zero, sub_self] at hc
  linarith

/-- `F(b) - J(b) ≤ 4 J_∞ σ log(1+b)`. -/
lemma gaussF_sub_flux_le (h : ColdSol σ K K') (hσ : 0 < σ) {b : ℝ} (hb : IsFirstZero K b) :
    gaussF b - coldFlux σ K' b ≤ 4 * Jinf * σ * log (1 + b) := by
  have hb0 := hb.1
  have hc := sub_le_sub_of_hasDerivAt_le (φ := fun s => gaussF s - coldFlux σ K' s)
    (φ' := fun s => exp (-s ^ 2 / 2) * (1 - K s))
    (ψ := fun s => 4 * Jinf * σ * log (1 + s)) (ψ' := fun s => 4 * Jinf * σ / (1 + s)) hb0.le
    (fun s hs => ((hasDerivAt_gaussF s).fun_sub (h.hasDerivAt_flux hσ.ne' hs.1)).congr_deriv
      (by ring))
    (fun s hs => by
      have := (((hasDerivAt_id' s).const_add 1).log
        (show (1 : ℝ) + s ≠ 0 from ne_of_gt (by linarith [hs.1]))).const_mul (4 * Jinf * σ)
      refine this.congr_deriv ?_
      ring)
    (fun s hs => by
      have h1 := h.one_sub_K_le hσ hb hs
      have h2 := m_dawD_le hs.1
      have hm := exp_pos (-s ^ 2 / 2)
      have hJ := Jinf_pos
      calc exp (-s ^ 2 / 2) * (1 - K s) ≤ exp (-s ^ 2 / 2) * (Jinf * σ * dawD s) :=
            mul_le_mul_of_nonneg_left h1 hm.le
        _ = Jinf * σ * (exp (-s ^ 2 / 2) * dawD s) := by ring
        _ ≤ Jinf * σ * (4 / (1 + s)) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 4 * Jinf * σ / (1 + s) := by ring)
  simp only [gaussF_zero, h.coldFlux_zero, sub_zero, add_zero, log_one, mul_zero] at hc
  linarith

/-- The replacement error `H_b = J(b) D(b) - σ⁻¹` satisfies `0 ≤ H_b ≤ 8 log(1+b)`. -/
lemma H_bounds (h : ColdSol σ K K') (hσ : 0 < σ) {b : ℝ} (hb : IsFirstZero K b) :
    0 ≤ coldFlux σ K' b * dawD b - σ⁻¹ ∧ coldFlux σ K' b * dawD b - σ⁻¹ ≤ 8 * log (1 + b) := by
  have hb0 := hb.1
  set jb := coldFlux σ K' b with hjb
  have hφ : ∀ t ∈ Icc 0 b, HasDerivAt (fun t => jb * dawD t - (1 - K t) / σ)
      (exp (t ^ 2 / 2) * (jb - coldFlux σ K' t)) t := by
    intro t ht
    have := ((hasDerivAt_dawD t).const_mul jb).fun_sub (((h.hK t ht.1).const_sub 1).div_const σ)
    refine this.congr_deriv ?_
    rw [neg_deriv_eq_flux hσ.ne' t]
    field_simp
  have h0 : jb * dawD 0 - (1 - K 0) / σ = 0 := by simp [dawD_zero, h.init]
  have hbv : jb * dawD b - (1 - K b) / σ = jb * dawD b - σ⁻¹ := by rw [hb.2.1]; simp
  have hle := sub_le_sub_of_hasDerivAt_le (φ := fun _ => (0 : ℝ)) (φ' := fun _ => 0) hb0.le
    (fun t _ => hasDerivAt_const t 0) hφ
    (fun t ht => mul_nonneg (exp_pos _).le
      (by linarith [(h.flux_incr hσ hb ht.1 ht.2 le_rfl).1]))
  have hge := sub_le_sub_of_hasDerivAt_le hb0.le hφ
    (ψ := fun t => 8 * log (1 + t)) (ψ' := fun t => 8 / (1 + t))
    (fun t ht => by
      have := (((hasDerivAt_id' t).const_add 1).log
        (show (1 : ℝ) + t ≠ 0 from ne_of_gt (by linarith [ht.1]))).const_mul 8
      refine this.congr_deriv ?_
      ring)
    (fun t ht => by
      have h1 := (h.flux_incr hσ hb ht.1 ht.2 le_rfl).2
      have h2 := gaussF_le_Jinf b
      have h3 := tail_mills ht.1
      calc exp (t ^ 2 / 2) * (jb - coldFlux σ K' t) ≤ exp (t ^ 2 / 2) * (Jinf - gaussF t) :=
            mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
        _ ≤ 8 / (1 + t) := h3)
  beta_reduce at hle hge
  rw [h0, hbv] at hle hge
  simp only [add_zero, log_one, mul_zero, sub_zero] at hle hge
  exact ⟨hle, hge⟩

/-- `2 J(b) - F(b) ≤ I₂(b) ≤ J(b)`. -/
lemma I2_bounds (h : ColdSol σ K K') (hσ : 0 < σ) {b : ℝ} (hb : IsFirstZero K b) :
    2 * coldFlux σ K' b - gaussF b ≤ ∫ x in (0 : ℝ)..b, exp (-x ^ 2 / 2) * K x ^ 2 ∧
      ∫ x in (0 : ℝ)..b, exp (-x ^ 2 / 2) * K x ^ 2 ≤ coldFlux σ K' b := by
  have hb0 := hb.1
  rw [← h.J_eq_flux hσ.ne' hb0.le]
  have hcm : ContinuousOn (fun x : ℝ => exp (-x ^ 2 / 2)) (Icc 0 b) := by fun_prop
  have him : IntervalIntegrable (fun x : ℝ => exp (-x ^ 2 / 2)) volume 0 b :=
    hcm.intervalIntegrable_of_Icc hb0.le
  have hiK : IntervalIntegrable (fun x => exp (-x ^ 2 / 2) * K x) volume 0 b :=
    (hcm.mul (h.continuousOn b)).intervalIntegrable_of_Icc hb0.le
  have hiK2 : IntervalIntegrable (fun x => exp (-x ^ 2 / 2) * K x ^ 2) volume 0 b :=
    (hcm.mul ((h.continuousOn b).pow 2)).intervalIntegrable_of_Icc hb0.le
  constructor
  · have hmono : ∫ x in (0 : ℝ)..b, (2 * (exp (-x ^ 2 / 2) * K x) - exp (-x ^ 2 / 2)) ≤
        ∫ x in (0 : ℝ)..b, exp (-x ^ 2 / 2) * K x ^ 2 :=
      intervalIntegral.integral_mono_on hb0.le ((hiK.const_mul 2).sub him) hiK2 (fun x hx => by
        have := mul_nonneg (exp_pos (-x ^ 2 / 2)).le (sq_nonneg (K x - 1))
        nlinarith)
    rw [intervalIntegral.integral_sub (hiK.const_mul 2) him,
      intervalIntegral.integral_const_mul] at hmono
    exact hmono
  · exact intervalIntegral.integral_mono_on hb0.le hiK2 hiK (fun x hx => by
      obtain ⟨hK0, hK1⟩ := h.K_mem hσ hb hx
      have : K x ^ 2 ≤ K x := by nlinarith
      exact mul_le_mul_of_nonneg_left this (exp_pos _).le)

/-- The a priori bound `σ⁻¹ ≥ (D(b) - D(1))/4`, valid once `J_∞ σ D(1) ≤ 1/2` and `b ≥ 1`. -/
lemma inv_sigma_ge (h : ColdSol σ K K') (hσ : 0 < σ) {b : ℝ} (hb : IsFirstZero K b)
    (hb1 : 1 ≤ b) (hsmall : Jinf * σ * dawD 1 ≤ 1 / 2) : (dawD b - dawD 1) / 4 ≤ σ⁻¹ := by
  -- `j(1) ≥ 1/4`
  have hj1 : 1 / 4 ≤ coldFlux σ K' 1 := by
    have hc := sub_le_sub_of_hasDerivAt_le (φ := fun s => s / 4) (φ' := fun _ => 1 / 4)
      (ψ := coldFlux σ K') (ψ' := fun s => exp (-s ^ 2 / 2) * K s) zero_le_one
      (fun s _ => ((hasDerivAt_id' s).div_const 4))
      (fun s hs => h.hasDerivAt_flux hσ.ne' hs.1)
      (fun s hs => by
        have hK := h.one_sub_K_le hσ hb ⟨hs.1, hs.2.trans hb1⟩
        have hD : dawD s ≤ dawD 1 := monotone_dawD hs.2
        have hJσ : 0 ≤ Jinf * σ := by have := Jinf_pos; positivity
        have := mul_le_mul_of_nonneg_left hD hJσ
        have hKs : 1 / 2 ≤ K s := by linarith
        have hm : 1 / 2 ≤ exp (-s ^ 2 / 2) := by
          have := add_one_le_exp (-s ^ 2 / 2)
          nlinarith [hs.1, hs.2]
        have := mul_le_mul hm hKs (by norm_num) (exp_pos _).le
        linarith)
    simp only [h.coldFlux_zero, zero_div, sub_zero] at hc
    linarith
  have hc := sub_le_sub_of_hasDerivAt_le (φ := fun s => coldFlux σ K' 1 * dawD s)
    (φ' := fun s => coldFlux σ K' 1 * exp (s ^ 2 / 2))
    (ψ := fun s => (1 - K s) / σ) (ψ' := fun s => -K' s / σ) hb1
    (fun s _ => (hasDerivAt_dawD s).const_mul _)
    (fun s hs => ((h.hK s (by linarith [hs.1])).const_sub 1).div_const σ)
    (fun s hs => by
      rw [neg_deriv_eq_flux hσ.ne' s]
      have := (h.flux_incr hσ hb zero_le_one hs.1 hs.2).1
      have e : σ * exp (s ^ 2 / 2) * coldFlux σ K' s / σ = exp (s ^ 2 / 2) * coldFlux σ K' s := by
        field_simp
      rw [e, mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le)
  simp only [hb.2.1, sub_zero] at hc
  have hK1 : 0 ≤ (1 - K 1) / σ := div_nonneg (by linarith [(h.K_mem hσ hb ⟨zero_le_one, hb1⟩).2])
    hσ.le
  have hD : 0 ≤ dawD b - dawD 1 := by linarith [monotone_dawD hb1]
  have : (dawD b - dawD 1) / 4 ≤ coldFlux σ K' 1 * (dawD b - dawD 1) := by
    rw [div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_right hj1 hD
  rw [one_div] at hc
  linarith

end ColdSol

/-! ### The algebra behind the asymptotic formulas -/

/-- `C bᵐ E ≤ b⁻ᵖ` once `b ≥ 9`, `b¹⁰ E ≤ 1` and `C ≤ 9^{10-m-p}`. -/
lemma gauss_small {b E C : ℝ} {m p : ℕ} (hb : 9 ≤ b) (hE : 0 < E) (hsmall : b ^ 10 * E ≤ 1)
    (hmp : m + p ≤ 10) (hC : C ≤ 9 ^ (10 - (m + p))) : C * b ^ m * E ≤ 1 / b ^ p := by
  have hb0 : 0 < b := by linarith
  rw [le_div_iff₀ (by positivity)]
  have h1 : (9 : ℝ) ^ (10 - (m + p)) ≤ b ^ (10 - (m + p)) := pow_le_pow_left₀ (by norm_num) hb _
  have h2 : b ^ (10 - (m + p)) * (b ^ m * b ^ p) = b ^ 10 := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have h3 : C * b ^ m * E * b ^ p ≤ 9 ^ (10 - (m + p)) * (b ^ m * b ^ p) * E := by
    have e : C * b ^ m * E * b ^ p = C * (b ^ m * b ^ p) * E := by ring
    rw [e]
    apply mul_le_mul_of_nonneg_right _ hE.le
    exact mul_le_mul_of_nonneg_right hC (by positivity)
  have h4 : (9 : ℝ) ^ (10 - (m + p)) * (b ^ m * b ^ p) * E ≤
      b ^ (10 - (m + p)) * (b ^ m * b ^ p) * E := by
    apply mul_le_mul_of_nonneg_right _ hE.le
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  rw [h2] at h4
  linarith

/-- Pure algebra behind `k(b) = b - b⁻¹ + O(b⁻³)`: if `k (b⁻¹ + b⁻³ + ρ) = 1` with
`|ρ| ≤ 8 b⁻⁵`, then `|k - (b - b⁻¹)| ≤ 18 b⁻³`. -/
lemma inv_expansion {b k ρ : ℝ} (hb : 4 ≤ b) (hρ : |ρ| ≤ 8 / b ^ 5)
    (hk : k * (1 / b + 1 / b ^ 3 + ρ) = 1) : |k - (b - 1 / b)| ≤ 18 / b ^ 3 := by
  have hb0 : 0 < b := by linarith
  set q := 1 + 1 / b ^ 2 + b * ρ with hq
  have hkq : k * q = b := by
    have : q = (1 / b + 1 / b ^ 3 + ρ) * b := by rw [hq]; field_simp
    rw [this, ← mul_assoc, hk, one_mul]
  have hb4 : (4 : ℝ) ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ (by norm_num) hb 4
  have hbρ : |b * ρ| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos hb0]
    calc b * |ρ| ≤ b * (8 / b ^ 5) := mul_le_mul_of_nonneg_left hρ hb0.le
      _ = 8 / b ^ 4 := by field_simp
      _ ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hq2 : 1 / 2 ≤ q := by
    have := (abs_le.mp hbρ).1
    have : 0 ≤ 1 / b ^ 2 := by positivity
    linarith
  have hnum : (k - (b - 1 / b)) * q = 1 / b ^ 3 - (b ^ 2 - 1) * ρ := by
    have : (k - (b - 1 / b)) * q = b - (b - 1 / b) * q := by rw [sub_mul, hkq]
    rw [this, hq]; field_simp; ring
  have h1 : |(b ^ 2 - 1) * ρ| ≤ 8 / b ^ 3 := by
    rw [abs_mul, abs_of_pos (by nlinarith : (0 : ℝ) < b ^ 2 - 1)]
    calc (b ^ 2 - 1) * |ρ| ≤ b ^ 2 * (8 / b ^ 5) :=
          mul_le_mul (by linarith) hρ (abs_nonneg _) (by positivity)
      _ = 8 / b ^ 3 := by field_simp
  have habs : |k - (b - 1 / b)| * q = |1 / b ^ 3 - (b ^ 2 - 1) * ρ| := by
    rw [← hnum, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < q)]
  set t := 1 / b ^ 3 with ht
  have ht0 : 0 < t := by positivity
  have h8 : 8 / b ^ 3 = 8 * t := by rw [ht]; ring
  have h18 : 18 / b ^ 3 = 18 * t := by rw [ht]; ring
  rw [h8] at h1
  rw [h18]
  have h2 : |t - (b ^ 2 - 1) * ρ| ≤ 9 * t := by
    have := abs_le.mp h1
    rw [abs_le]; constructor <;> linarith
  have h3 := abs_nonneg (k - (b - 1 / b))
  nlinarith

/-- The a priori size of `σ`: `σ ≤ 8 b e^{-b²/2}`. -/
lemma sigma_small_alg {b E σ D D1 : ℝ} (hb : 9 ≤ b) (hE : 0 < E) (hsmall : b ^ 10 * E ≤ 1)
    (hσ : 0 < σ) (hD1 : D1 ≤ 2) (hinv : (D - D1) / 4 ≤ σ⁻¹)
    (hd : |D * E - (1 / b + 1 / b ^ 3)| ≤ 7 / b ^ 5) : σ ≤ 8 * b * E := by
  have hb0 : 0 < b := by linarith
  have h1 : 1 / b ≤ D * E := by
    have := (abs_le.mp hd).1
    have h75 : 7 / b ^ 5 ≤ 1 / b ^ 3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (7 : ℝ) ≤ b ^ 2 := by nlinarith
      have h3 := pow_pos hb0 3
      nlinarith
    linarith
  have h2 : D1 * E ≤ 1 / (2 * b) := by
    have : D1 * E ≤ 2 * E := mul_le_mul_of_nonneg_right hD1 hE.le
    have h4 := gauss_small (m := 1) (p := 0) (C := 4) hb hE hsmall (by norm_num) (by norm_num)
    rw [pow_one, pow_zero] at h4
    have : 2 * E ≤ 1 / (2 * b) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  have h3 : 1 / (8 * b) ≤ σ⁻¹ * E := by
    have := mul_le_mul_of_nonneg_right hinv hE.le
    have e : (D - D1) / 4 * E = (D * E - D1 * E) / 4 := by ring
    have e2 : 1 / (8 * b) = (1 / b - 1 / (2 * b)) / 4 := by field_simp; ring
    rw [e] at this; rw [e2]; linarith
  rw [div_le_iff₀ (by positivity)] at h3
  have := mul_le_mul_of_nonneg_left h3 hσ.le
  have e : σ * (σ⁻¹ * E * (8 * b)) = 8 * b * E := by field_simp
  linarith

/-- Algebra behind `k(b) = b - b⁻¹ + O(b⁻³)`, from `k e^{-b²/2} = σ J`,
`σ (J D - H) = 1` and the expansion of `D`. -/
lemma k_expansion_alg {b E σ J D H k : ℝ} (hb : 9 ≤ b) (hE : 0 < E) (hsmall : b ^ 10 * E ≤ 1)
    (hJ : 1 / 2 ≤ J) (hH0 : 0 ≤ H) (hH : H ≤ 8 * b)
    (hd : |D * E - (1 / b + 1 / b ^ 3)| ≤ 7 / b ^ 5) (hkE : k * E = σ * J)
    (hσH : σ * (J * D - H) = 1) : |k - (b - 1 / b)| ≤ 18 / b ^ 3 := by
  have hb0 : 0 < b := by linarith
  have hJ0 : 0 < J := by linarith
  set ρ := D * E - H * E / J - (1 / b + 1 / b ^ 3) with hρ
  have hk : k * (1 / b + 1 / b ^ 3 + ρ) = 1 := by
    have e1 : 1 / b + 1 / b ^ 3 + ρ = D * E - H * E / J := by rw [hρ]; ring
    rw [e1]
    calc k * (D * E - H * E / J) = k * E * (J * D - H) / J := by field_simp
      _ = σ * J * (J * D - H) / J := by rw [hkE]
      _ = σ * (J * D - H) := by field_simp
      _ = 1 := hσH
  have hHE : H * E / J ≤ 1 / b ^ 5 := by
    have hsm := gauss_small (m := 1) (p := 5) (C := 16) hb hE hsmall (by norm_num) (by norm_num)
    rw [pow_one] at hsm
    have : H * E / J ≤ 16 * b * E := by
      rw [div_le_iff₀ hJ0]
      have h1 : H * E ≤ 8 * b * E := mul_le_mul_of_nonneg_right hH hE.le
      have h2 : 8 * b * E ≤ 16 * b * E * J := by
        have : 0 ≤ b * E := by positivity
        nlinarith
      linarith
    linarith
  have hρb : |ρ| ≤ 8 / b ^ 5 := by
    have hHE0 : 0 ≤ H * E / J := by positivity
    have := abs_le.mp hd
    have e : 7 / b ^ 5 + 1 / b ^ 5 = 8 / b ^ 5 := by ring
    have h78 : 7 / b ^ 5 ≤ 8 / b ^ 5 := by gcongr; norm_num
    rw [abs_le]
    constructor <;> linarith
  exact inv_expansion (by linarith) hρb hk

/-- Algebra behind `σ(b) = J_∞⁻¹ b e^{-b²/2}(1 - b⁻² + O(b⁻⁴))`. -/
lemma sigma_expansion_alg {b E σ J k : ℝ} (hb : 9 ≤ b) (hE : 0 < E) (hsmall : b ^ 10 * E ≤ 1)
    (hkE : k * E = σ * J) (hk : |k - (b - 1 / b)| ≤ 18 / b ^ 3) (hJ1 : 1 / 2 ≤ J)
    (hy0 : 0 ≤ Jinf - J) (hy : Jinf - J ≤ 65 * b ^ 2 * E) :
    |σ - Jinf⁻¹ * b * E * (1 - 1 / b ^ 2)| ≤ 40 * (b * E) / b ^ 4 := by
  have hb0 : 0 < b := by linarith
  have hJ0 : 0 < J := by linarith
  have hJi := one_le_Jinf
  have hJi0 : 0 < Jinf := by linarith
  have e : σ - Jinf⁻¹ * b * E * (1 - 1 / b ^ 2) =
      E * ((k - (b - 1 / b)) * Jinf + (b - 1 / b) * (Jinf - J)) / (J * Jinf) := by
    have hσ : σ = k * E / J := by rw [eq_div_iff hJ0.ne']; linarith
    rw [hσ]
    field_simp
    ring
  set t := 1 / b ^ 3 with ht
  have ht0 : 0 < t := by positivity
  have e40 : 40 * (b * E) / b ^ 4 = 40 * E * t := by rw [ht]; field_simp
  have e18 : 18 / b ^ 3 = 18 * t := by rw [ht]; ring
  rw [e, e40, abs_div, abs_of_pos (by positivity : 0 < J * Jinf), div_le_iff₀ (by positivity)]
  rw [e18] at hk
  have hx := abs_le.mp hk
  set x := k - (b - 1 / b)
  set y := Jinf - J
  have hby : b * y ≤ 2 * t := by
    have := gauss_small (m := 3) (p := 3) (C := 65 / 2) hb hE hsmall (by norm_num) (by norm_num)
    calc b * y ≤ b * (65 * b ^ 2 * E) := mul_le_mul_of_nonneg_left hy hb0.le
      _ = 2 * (65 / 2 * b ^ 3 * E) := by ring
      _ ≤ 2 * t := by rw [ht]; linarith
  have hbb0 : 0 ≤ b - 1 / b := by
    have : 1 / b ≤ 1 := by rw [div_le_one hb0]; linarith
    linarith
  have hbb : (b - 1 / b) * y ≤ b * y := by
    apply mul_le_mul_of_nonneg_right _ hy0
    have : 0 ≤ 1 / b := by positivity
    linarith
  have hby0 : 0 ≤ (b - 1 / b) * y := mul_nonneg hbb0 hy0
  have hS1 : x * Jinf ≤ 18 * t * Jinf := mul_le_mul_of_nonneg_right hx.2 hJi0.le
  have hS2 : -(18 * t) * Jinf ≤ x * Jinf := mul_le_mul_of_nonneg_right hx.1 hJi0.le
  have hS : |x * Jinf + (b - 1 / b) * y| ≤ 20 * t * Jinf := by
    rw [abs_le]; constructor <;> nlinarith
  rw [abs_mul, abs_of_pos hE]
  have hJJ : 20 * t * Jinf ≤ 40 * t * (J * Jinf) := by
    have : 0 ≤ t * Jinf := by positivity
    nlinarith
  calc E * |x * Jinf + (b - 1 / b) * y| ≤ E * (20 * t * Jinf) :=
        mul_le_mul_of_nonneg_left hS hE.le
    _ ≤ E * (40 * t * (J * Jinf)) := mul_le_mul_of_nonneg_left hJJ hE.le
    _ = 40 * E * t * (J * Jinf) := by ring

/-- Algebra behind `σ'(b)/σ(b) = -b + b⁻¹ + O(b⁻³)`, from `σ'/σ = -k J/I₂`. -/
lemma shape_expansion_alg {b E J k I F : ℝ} (hb : 9 ≤ b) (hE : 0 < E) (hsmall : b ^ 10 * E ≤ 1)
    (hk : |k - (b - 1 / b)| ≤ 18 / b ^ 3) (hk0 : 0 ≤ k) (hy : Jinf - J ≤ 65 * b ^ 2 * E)
    (hIlo : 2 * J - F ≤ I) (hIhi : I ≤ J) (hF : F ≤ Jinf) :
    |k * J / I - (b - 1 / b)| ≤ 19 / b ^ 3 := by
  have hb0 : 0 < b := by linarith
  have hJi := one_le_Jinf
  have h130 := gauss_small (m := 2) (p := 0) (C := 260) hb hE hsmall (by norm_num) (by norm_num)
  rw [pow_zero] at h130
  have hI : 1 / 2 ≤ I := by nlinarith
  have hI0 : 0 < I := by linarith
  set t := 1 / b ^ 3 with ht
  have ht0 : 0 < t := by positivity
  have e18 : 18 / b ^ 3 = 18 * t := by rw [ht]; ring
  have e19 : 19 / b ^ 3 = 19 * t := by rw [ht]; ring
  rw [e18] at hk
  rw [e19]
  have hx := abs_le.mp hk
  -- `k ≤ 2b`
  have hk2 : k ≤ 2 * b := by
    have : 18 * t ≤ b := by
      rw [ht]
      have : (9 : ℝ) ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ (by norm_num) hb 3
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      nlinarith
    have : 0 ≤ 1 / b := by positivity
    linarith
  -- `k (J - I)/I ≤ t`
  have hsm := gauss_small (m := 3) (p := 3) (C := 260) hb hE hsmall (by norm_num) (by norm_num)
  have hJI : 0 ≤ J - I := by linarith
  have hJI2 : J - I ≤ 65 * b ^ 2 * E := by linarith
  have hrest : k * (J - I) / I ≤ t := by
    rw [div_le_iff₀ hI0]
    have h1 : k * (J - I) ≤ 2 * b * (65 * b ^ 2 * E) :=
      mul_le_mul hk2 hJI2 hJI (by positivity)
    have h2 : 2 * b * (65 * b ^ 2 * E) = 260 * b ^ 3 * E / 2 := by ring
    rw [h2] at h1
    have h3 : t / 2 ≤ t * I := by nlinarith
    rw [← ht] at hsm
    linarith
  have hrest0 : 0 ≤ k * (J - I) / I := by positivity
  have e : k * J / I - (b - 1 / b) = (k - (b - 1 / b)) + k * (J - I) / I := by
    field_simp; ring
  rw [e, abs_le]
  constructor <;> linarith


lemma div_pow_le_one {b C : ℝ} {n : ℕ} (hb : 9 ≤ b) (hC : C ≤ 9 ^ n) : C / b ^ n ≤ 1 := by
  have hb0 : 0 < b := by linarith
  rw [div_le_one (by positivity)]
  exact hC.trans (pow_le_pow_left₀ (by norm_num) hb n)

/-- Algebra behind `d/db log(k/b) = O(b⁻³)`: from `k' = σ' y'(b) + b k`,
`σ' I₂ = -m k²`, `σ'/σ = -k J/I₂`, `k m = σ J`, `m y'(b) = J - σ P` and `0 ≤ P ≤ 8b`. -/
lemma log_k_deriv_alg {b E σ σ' J k I p Yb : ℝ} (hb : 9 ≤ b) (hE : 0 < E)
    (hsmall : b ^ 10 * E ≤ 1) (hσ0 : 0 < σ) (hk0 : 0 < k) (hI0 : 0 < I)
    (hσx : |σ - Jinf⁻¹ * b * E * (1 - 1 / b ^ 2)| ≤ 40 * (b * E) / b ^ 4)
    (hkx : |k - (b - 1 / b)| ≤ 18 / b ^ 3) (hsx : |σ' / σ - (-b + 1 / b)| ≤ 19 / b ^ 3)
    (hshape : σ' / σ = -k * J / I) (hσ'I : σ' * I = -(E * k ^ 2)) (hkE : k * E = σ * J)
    (hEY : E * Yb = J - σ * p) (hp0 : 0 ≤ p) (hp8 : p ≤ 8 * b) :
    |(σ' * Yb + b * k) / k - 1 / b| ≤ 20 / b ^ 3 := by
  have hb0 : 0 < b := by linarith
  have hbE : 0 < b * E := by positivity
  have h19 : 19 / b ^ 3 ≤ 1 := div_pow_le_one hb (by norm_num)
  have h18 : 18 / b ^ 3 ≤ 1 := div_pow_le_one hb (by norm_num)
  have h40 : 40 / b ^ 4 ≤ 1 := div_pow_le_one hb (by norm_num)
  have h1b : 1 / b ≤ 1 := by rw [div_le_one hb0]; linarith
  have h1b2 : 1 / b ^ 2 ≤ 1 := div_pow_le_one hb (by norm_num)
  have h1b0 : 0 ≤ 1 / b := by positivity
  have h1b20 : 0 ≤ 1 / b ^ 2 := by positivity
  -- `σ ≤ 2 b E`
  have hσ2 : σ ≤ 2 * b * E := by
    have hσx' := (abs_le.mp hσx).2
    have hinv : Jinf⁻¹ ≤ 1 := inv_le_one_of_one_le₀ one_le_Jinf
    have hinv0 : 0 ≤ Jinf⁻¹ := inv_nonneg.mpr Jinf_pos.le
    have h1 : Jinf⁻¹ * b * E * (1 - 1 / b ^ 2) ≤ b * E := by
      have h2 : Jinf⁻¹ * (1 - 1 / b ^ 2) ≤ 1 := by
        calc Jinf⁻¹ * (1 - 1 / b ^ 2) ≤ 1 * 1 :=
              mul_le_mul hinv (by linarith) (by linarith) zero_le_one
          _ = 1 := by ring
      calc Jinf⁻¹ * b * E * (1 - 1 / b ^ 2) = Jinf⁻¹ * (1 - 1 / b ^ 2) * (b * E) := by ring
        _ ≤ 1 * (b * E) := mul_le_mul_of_nonneg_right h2 hbE.le
        _ = b * E := one_mul _
    have h2 : 40 * (b * E) / b ^ 4 ≤ b * E := by
      calc 40 * (b * E) / b ^ 4 = 40 / b ^ 4 * (b * E) := by ring
        _ ≤ 1 * (b * E) := mul_le_mul_of_nonneg_right h40 hbE.le
        _ = b * E := one_mul _
    linarith
  -- `J ≥ 1/4`
  have hkx' := abs_le.mp hkx
  have hk2 : b / 2 ≤ k := by linarith
  have hJ0' : 0 ≤ J := by
    have : 0 ≤ σ * J := by rw [← hkE]; positivity
    exact (mul_nonneg_iff_of_pos_left hσ0).mp this
  have hJ4 : 1 / 4 ≤ J := by
    have h1 : b / 2 * E ≤ σ * J := by rw [← hkE]; exact mul_le_mul_of_nonneg_right hk2 hE.le
    have h2 : σ * J ≤ 2 * b * E * J := mul_le_mul_of_nonneg_right hσ2 hJ0'
    have h3 : b * E * (1 / 4) ≤ b * E * J := by linarith
    exact le_of_mul_le_mul_left h3 hbE
  have hJ0 : 0 < J := by linarith
  -- `k J/I = -σ'/σ ≤ 2b`
  have hsx' := abs_le.mp hsx
  have hkJI : k * J / I ≤ 2 * b := by
    have : k * J / I = -(σ' / σ) := by rw [hshape]; ring
    rw [this]; linarith
  -- `k σ P/I ≤ b⁻³`
  have hsm := gauss_small (m := 3) (p := 3) (C := 128) hb hE hsmall (by norm_num) (by norm_num)
  have hrest : k * σ * p / I ≤ 1 / b ^ 3 := by
    have e : k * σ * p / I = k * J / I * (σ * p / J) := by field_simp
    have h1 : σ * p / J ≤ 64 * b ^ 2 * E := by
      rw [div_le_iff₀ hJ0]
      have h2 : σ * p ≤ 2 * b * E * (8 * b) := mul_le_mul hσ2 hp8 hp0 (by positivity)
      have h3 : 2 * b * E * (8 * b) = 64 * b ^ 2 * E * (1 / 4) := by ring
      have h4 : 64 * b ^ 2 * E * (1 / 4) ≤ 64 * b ^ 2 * E * J :=
        mul_le_mul_of_nonneg_left hJ4 (by positivity)
      linarith
    have h2 : 0 ≤ σ * p / J := by positivity
    calc k * σ * p / I = k * J / I * (σ * p / J) := e
      _ ≤ 2 * b * (64 * b ^ 2 * E) := mul_le_mul hkJI h1 h2 (by positivity)
      _ = 128 * b ^ 3 * E := by ring
      _ ≤ 1 / b ^ 3 := hsm
  have hrest0 : 0 ≤ k * σ * p / I := by positivity
  -- the identity `(σ' y' + b k)/k - 1/b = σ'/σ + k σ P/I₂ + b - 1/b`
  have e1 : (σ' * Yb + b * k) / k = σ' * Yb / k + b := by field_simp
  have e2 : σ' * Yb / k = -(k * (E * Yb)) / I := by
    rw [div_eq_div_iff hk0.ne' hI0.ne']
    linear_combination Yb * hσ'I
  have e3 : -(k * (E * Yb)) / I = -k * J / I + k * σ * p / I := by rw [hEY]; ring
  rw [e1, e2, e3, ← hshape]
  have e20 : 20 / b ^ 3 = 19 / b ^ 3 + 1 / b ^ 3 := by ring
  rw [e20, abs_le]
  constructor <;> linarith

namespace ColdFamily

variable {K K' : ℝ → ℝ → ℝ}

/-- `σ(b) → 0`: eventually `σ(b) < ε`. -/
lemma eventually_sigmaOf_lt (hF : ColdFamily K K') {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b in atTop, sigmaOf K b < ε := by
  set ε' := min ε 2 with hε'
  have hε'0 : 0 < ε' := lt_min hε two_pos
  have hε'2 : ε' ≤ 2 := min_le_right _ _
  obtain ⟨-, hanti⟩ := hF.firstZero_bijOn
  filter_upwards [eventually_gt_atTop (firstZero (K ε')), eventually_ge_atTop 1] with b hb hb1
  obtain ⟨hm, hby⟩ := hF.sigmaOf_spec hb1
  by_contra hcon
  push Not at hcon
  have hle : ε' ≤ sigmaOf K b := (min_le_left _ _).trans hcon
  rcases hle.eq_or_lt with heq | hlt
  · rw [← heq] at hby; linarith
  · have := hanti ⟨hε'0, hε'2⟩ hm hlt
    simp only at this
    rw [hby] at this; linarith

/-- **Lemma `coldv3:asymptotics`**, the formulas for `σ`, `k` and `σ'/σ`, with explicit
constants: eventually as `b → ∞`,
`|σ(b) - √(2/π) b e^{-b²/2}(1 - b⁻²)| ≤ 40 b e^{-b²/2} b⁻⁴`,
`|k(b) - (b - b⁻¹)| ≤ 18 b⁻³` and `|σ'(b)/σ(b) - (-b + b⁻¹)| ≤ 19 b⁻³`,
where `σ(b) = sigmaOf K b` and `k(b) = -K'_{σ(b)}(b)`. -/
theorem cold_asymptotics (hF : ColdFamily K K') :
    ∀ᶠ b in atTop,
      |sigmaOf K b - √(2 / π) * b * exp (-b ^ 2 / 2) * (1 - 1 / b ^ 2)| ≤
          40 * (b * exp (-b ^ 2 / 2)) / b ^ 4 ∧
        |-K' (sigmaOf K b) b - (b - 1 / b)| ≤ 18 / b ^ 3 ∧
        |deriv (sigmaOf K) b / sigmaOf K b - (-b + 1 / b)| ≤ 19 / b ^ 3 := by
  have hD1 : 0 < dawD 1 := dawD_pos one_pos
  have hε : 0 < 1 / (2 * Jinf * dawD 1) := by have := Jinf_pos; positivity
  filter_upwards [hF.eventually_sigmaOf_lt hε, eventually_ge_atTop 9,
    eventually_pow_mul_gauss_le 10, dawD_expansion] with b hσε hb9 hsmall hD
  have hb0 : 0 < b := by linarith
  have hb1 : 1 < b := by linarith
  obtain ⟨⟨hσ0, -⟩, hby⟩ := hF.sigmaOf_spec hb1.le
  have hderiv := (hF.hasDerivAt_sigmaOf hb1).deriv
  have hshape := hF.shape_log hb1
  rw [← hderiv] at hshape
  set σ := sigmaOf K b with hσdef
  have hsol := hF σ hσ0
  have hbz : IsFirstZero (K σ) b := by have := hF.isFirstZero hσ0; rwa [hby] at this
  rw [hsol.J_eq_flux hσ0.ne' hb0.le] at hshape
  set J := coldFlux σ (K' σ) b with hJdef
  set E := exp (-b ^ 2 / 2) with hE
  set D := dawD b with hDdef
  have hE0 : 0 < E := exp_pos _
  have heE : exp (b ^ 2 / 2) * E = 1 := by rw [hE, ← exp_add]; ring_nf; simp
  -- exact identities
  have hk : -K' σ b = σ * exp (b ^ 2 / 2) * J := neg_deriv_eq_flux hσ0.ne' b
  have hkE : -K' σ b * E = σ * J := by rw [hk]; linear_combination (σ * J) * heE
  obtain ⟨hH0, hH8⟩ := hsol.H_bounds hσ0 hbz
  have hσH : σ * (J * D - (J * D - σ⁻¹)) = 1 := by
    rw [sub_sub_cancel]; exact mul_inv_cancel₀ hσ0.ne'
  obtain ⟨-, hJinf⟩ := hsol.flux_mem hσ0 hbz ⟨hb0.le, le_rfl⟩
  have hFJ := hsol.gaussF_sub_flux_le hσ0 hbz
  have hFle := gaussF_le_Jinf b
  have htail := Jinf_sub_gaussF_le hb0
  obtain ⟨hI2lo, hI2hi⟩ := hsol.I2_bounds hσ0 hbz
  have hJinf1 := one_le_Jinf
  have hJinf2 := Jinf_le_two
  have hlog : log (1 + b) ≤ b := by
    have := log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + b); linarith
  have hlog0 : 0 ≤ log (1 + b) := log_nonneg (by linarith)
  -- the expansion of `D`, normalized
  have hd : |D * E - (1 / b + 1 / b ^ 3)| ≤ 7 / b ^ 5 := by
    have e1 : D * E - (1 / b + 1 / b ^ 3) =
        (D - exp (b ^ 2 / 2) * (1 / b + 1 / b ^ 3)) * E := by
      linear_combination (1 / b + 1 / b ^ 3) * heE
    rw [e1, abs_mul, abs_of_pos hE0]
    calc |D - exp (b ^ 2 / 2) * (1 / b + 1 / b ^ 3)| * E ≤ 7 * (exp (b ^ 2 / 2) / b ^ 5) * E :=
          mul_le_mul_of_nonneg_right hD hE0.le
      _ = 7 / b ^ 5 * (exp (b ^ 2 / 2) * E) := by ring
      _ = 7 / b ^ 5 := by rw [heE, mul_one]
  -- the a priori bound `σ ≤ 8 b e^{-b²/2}`
  have hsmallσ : Jinf * σ * dawD 1 ≤ 1 / 2 := by
    have := (lt_div_iff₀ (by have := Jinf_pos; positivity)).mp hσε
    nlinarith
  have hinv := hsol.inv_sigma_ge hσ0 hbz hb1.le hsmallσ
  have hσ8 := sigma_small_alg hb9 hE0 hsmall hσ0 dawD_one_le hinv hd
  -- the mass defect `J_∞ - J(b) ≤ 65 b² e^{-b²/2}`
  have hy : Jinf - J ≤ 65 * b ^ 2 * E := by
    have h1 : Jinf * σ * log (1 + b) ≤ 2 * (8 * b * E) * b :=
      mul_le_mul (mul_le_mul hJinf2 hσ8 hσ0.le (by norm_num)) hlog hlog0 (by positivity)
    have h2 : E / b ≤ b ^ 2 * E := by
      rw [div_le_iff₀ hb0]
      have : 1 ≤ b ^ 3 := one_le_pow₀ hb1.le
      nlinarith
    nlinarith
  have hy0 : 0 ≤ Jinf - J := by linarith
  have hJ12 : 1 / 2 ≤ J := by
    have := gauss_small (m := 2) (p := 0) (C := 130) hb9 hE0 hsmall (by norm_num) (by norm_num)
    rw [pow_zero] at this
    linarith
  -- `k`
  have hkexp := k_expansion_alg hb9 hE0 hsmall hJ12 hH0 (by linarith) hd hkE hσH
  refine ⟨?_, hkexp, ?_⟩
  · rw [sqrt_two_div_pi]
    exact sigma_expansion_alg hb9 hE0 hsmall hkE hkexp hJ12 hy0 hy
  · rw [hshape]
    have hk0 : 0 ≤ -K' σ b := by
      have := (hsol.cold_signs hσ0 hbz).2; linarith
    have := shape_expansion_alg hb9 hE0 hsmall hkexp hk0 hy hI2lo hI2hi hFle
    have e : -(-K' σ b) * J / (∫ x in (0 : ℝ)..b, exp (-x ^ 2 / 2) * K σ x ^ 2) - (-b + 1 / b) =
        -(-K' σ b * J / (∫ x in (0 : ℝ)..b, exp (-x ^ 2 / 2) * K σ x ^ 2) - (b - 1 / b)) := by
      ring
    rw [e, abs_neg]
    exact this

end ColdFamily

/-! ### The parameter derivative `y = -∂_σ K_σ` and the derivative estimate -/

/-- A solution of the variational equation `y'' - x y' + σ y = K`, `y(0) = y'(0) = 0`. For the
cold family this is `y = -∂_σ K_σ`: `ColdSol.var_remainder_le` shows
`K_τ - K_σ = -(τ - σ) y + O((τ - σ)²)` with its derivative. -/
structure VarSol (σ : ℝ) (K y y' : ℝ → ℝ) : Prop where
  hy : ∀ x ≥ 0, HasDerivAt y (y' x) x
  hy' : ∀ x ≥ 0, HasDerivAt y' (K x + x * y' x - σ * y x) x
  init : y 0 = 0
  init' : y' 0 = 0

/-- A family of variational solutions, one for each `σ > 0` (the analogue of `ColdFamily` for
the equation `y'' - x y' + σ y = K_σ`). -/
def ColdVarFamily (K Y Y' : ℝ → ℝ → ℝ) : Prop := ∀ σ > 0, VarSol σ (K σ) (Y σ) (Y' σ)

/-- A function vanishing at `x₀` and bounded by `C (x - x₀)²` near `x₀` has derivative `0`. -/
lemma hasDerivAt_zero_of_sq_bound {f : ℝ → ℝ} {x₀ C : ℝ} (h0 : f x₀ = 0)
    (hb : ∀ᶠ x in 𝓝 x₀, |f x| ≤ C * (x - x₀) ^ 2) : HasDerivAt f 0 x₀ := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hlim : Tendsto (fun x => C * |x - x₀|) (𝓝[≠] x₀) (𝓝 0) := by
    have : Tendsto (fun x => C * |x - x₀|) (𝓝 x₀) (𝓝 (C * |x₀ - x₀|)) :=
      ((continuous_const.mul (continuous_id.sub continuous_const).abs).tendsto x₀)
    rw [sub_self, abs_zero, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [nhdsWithin_le_nhds hb, self_mem_nhdsWithin] with x hx hne
  have hne' : x - x₀ ≠ 0 := sub_ne_zero.mpr hne
  rw [slope_def_field, h0, sub_zero, Real.norm_eq_abs, abs_div,
    div_le_iff₀ (abs_pos.mpr hne')]
  calc |f x| ≤ C * (x - x₀) ^ 2 := hx
    _ = C * |x - x₀| * |x - x₀| := by rw [← sq_abs]; ring

namespace ColdSol

variable {σ : ℝ} {K K' : ℝ → ℝ}

/-- **`y = -∂_σ K_σ`, quantitatively**: `R = K_τ - K_σ + (τ - σ) y` satisfies
`R(X)² + R'(X)² ≤ (τ - σ)⁴ M_σ M_τ M_σ` with `M_σ = e^{(|1-σ|+2X+1)X}`. -/
theorem var_remainder_le {τ : ℝ} {K₂ K₂' y y' : ℝ → ℝ} (h₁ : ColdSol σ K K')
    (h₂ : ColdSol τ K₂ K₂') (hy : VarSol σ K y y') {X : ℝ} (hX : 0 ≤ X) :
    (K₂ X - K X + (τ - σ) * y X) ^ 2 + (K₂' X - K' X + (τ - σ) * y' X) ^ 2 ≤
      (τ - σ) ^ 4 * (exp ((|1 - σ| + 2 * X + 1) * X) * exp ((|1 - τ| + 2 * X + 1) * X)) *
        exp ((|1 - σ| + 2 * X + 1) * X) := by
  set Mσ := exp ((|1 - σ| + 2 * X + 1) * X) with hMσ
  set Mτ := exp ((|1 - τ| + 2 * X + 1) * X) with hMτ
  set C := |1 - σ| + 2 * X + 1 with hC
  have hC0 : 0 < C := by positivity
  have hC1 : 1 ≤ C := by have := abs_nonneg (1 - σ); linarith
  set δ := τ - σ with hδ
  set R := fun x => K₂ x - K x + δ * y x with hR
  set R' := fun x => K₂' x - K' x + δ * y' x with hR'
  have hu : ∀ x ∈ Icc 0 X, (K₂ x - K x) ^ 2 ≤ δ ^ 2 * (Mσ * Mτ) := by
    intro x hx
    have h := h₁.diff_le h₂ hx.1
    have e1 : exp ((|1 - τ| + 2 * x + 1) * x) ≤ Mτ :=
      exp_le_exp.mpr (by nlinarith [abs_nonneg (1 - τ), hx.1, hx.2])
    have e2 : exp ((|1 - σ| + 2 * x + 1) * x) ≤ Mσ :=
      exp_le_exp.mpr (by nlinarith [abs_nonneg (1 - σ), hx.1, hx.2])
    have h3 : (K x - K₂ x) ^ 2 ≤ (σ - τ) ^ 2 * exp ((|1 - τ| + 2 * x + 1) * x) *
        exp ((|1 - σ| + 2 * x + 1) * x) := by nlinarith [sq_nonneg (K' x - K₂' x)]
    have h4 : (σ - τ) ^ 2 * exp ((|1 - τ| + 2 * x + 1) * x) * exp ((|1 - σ| + 2 * x + 1) * x) ≤
        (σ - τ) ^ 2 * Mτ * Mσ := by
      apply mul_le_mul _ e2 (exp_pos _).le (by positivity)
      exact mul_le_mul_of_nonneg_left e1 (sq_nonneg _)
    have e3 : (K₂ x - K x) ^ 2 = (K x - K₂ x) ^ 2 := by ring
    have e4 : (σ - τ) ^ 2 * Mτ * Mσ = δ ^ 2 * (Mσ * Mτ) := by rw [hδ]; ring
    rw [e3, ← e4]
    exact h3.trans h4
  have h := gronwall_affine (E := fun x => R x ^ 2 + R' x ^ 2)
    (E' := fun x => 2 * R x * R' x + 2 * R' x * (x * R' x - σ * R x - δ * (K₂ x - K x)))
    (B := δ ^ 4 * (Mσ * Mτ)) hC0 hX
    (fun x hx => by
      have h1 : HasDerivAt R (R' x) x :=
        ((h₂.hK x hx.1).fun_sub (h₁.hK x hx.1)).fun_add ((hy.hy x hx.1).const_mul δ)
      have h2 : HasDerivAt R' (x * R' x - σ * R x - δ * (K₂ x - K x)) x := by
        have := ((h₂.hK' x hx.1).fun_sub (h₁.hK' x hx.1)).fun_add ((hy.hy' x hx.1).const_mul δ)
        refine this.congr_deriv ?_
        simp only [hR, hR', hδ]; ring
      refine ((h1.fun_pow 2).fun_add (h2.fun_pow 2)).congr_deriv ?_
      push_cast; ring)
    (fun x hx => by
      have hab : |2 * (1 - σ) * R x * R' x| ≤ |1 - σ| * (R x ^ 2 + R' x ^ 2) := by
        rw [show 2 * (1 - σ) * R x * R' x = (1 - σ) * (2 * R x * R' x) by ring, abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (R x + R' x), sq_nonneg (R x - R' x)]
      have h4 := (abs_le.mp hab).2
      have h3 : 2 * x * R' x ^ 2 ≤ 2 * X * (R x ^ 2 + R' x ^ 2) := by
        have := sq_nonneg (R x); have := sq_nonneg (R' x)
        nlinarith [hx.1, hx.2]
      have h5 : -(2 * R' x * (δ * (K₂ x - K x))) ≤ R' x ^ 2 + δ ^ 4 * (Mσ * Mτ) := by
        have h6 : -(2 * R' x * (δ * (K₂ x - K x))) ≤ R' x ^ 2 + (δ * (K₂ x - K x)) ^ 2 := by
          nlinarith [sq_nonneg (R' x + δ * (K₂ x - K x))]
        have h7 : (δ * (K₂ x - K x)) ^ 2 ≤ δ ^ 4 * (Mσ * Mτ) := by
          rw [mul_pow, show δ ^ 4 * (Mσ * Mτ) = δ ^ 2 * (δ ^ 2 * (Mσ * Mτ)) by ring]
          exact mul_le_mul_of_nonneg_left (hu x hx) (sq_nonneg _)
        linarith
      have e : 2 * R x * R' x + 2 * R' x * (x * R' x - σ * R x - δ * (K₂ x - K x)) =
          2 * (1 - σ) * R x * R' x + 2 * x * R' x ^ 2 - 2 * R' x * (δ * (K₂ x - K x)) := by ring
      rw [e, hC]
      nlinarith [sq_nonneg (R x), sq_nonneg (R' x)])
  simp only [hR, hR', h₁.init, h₂.init, h₁.init', h₂.init', hy.init, hy.init', sub_self,
    mul_zero, add_zero] at h
  norm_num at h
  have hB : 0 ≤ δ ^ 4 * (Mσ * Mτ) := by positivity
  have hBC : δ ^ 4 * (Mσ * Mτ) / C ≤ δ ^ 4 * (Mσ * Mτ) := div_le_self hB hC1
  have he : 1 ≤ exp (C * X) := one_le_exp (by positivity)
  have h6 : δ ^ 4 * (Mσ * Mτ) / C * exp (C * X) ≤ δ ^ 4 * (Mσ * Mτ) * exp (C * X) :=
    mul_le_mul_of_nonneg_right hBC (exp_pos _).le
  have hBC0 : 0 ≤ δ ^ 4 * (Mσ * Mτ) / C := by positivity
  have e2 : exp (C * X) = Mσ := by rw [hC, hMσ]
  rw [← e2]
  nlinarith

variable {b : ℝ}

/-- `y ≥ 0` on `[0, b]`: the Wronskian `m (K y' - K' y)` increases from `0`, so `y/K` increases
from `0` on `[0, b)`, and `y(b) > 0` (`cold_variation`). -/
lemma var_nonneg (h : ColdSol σ K K') (hσ : 0 < σ) (hb : IsFirstZero K b) {y y' : ℝ → ℝ}
    (hy : VarSol σ K y y') {t : ℝ} (ht : t ∈ Icc 0 b) : 0 ≤ y t := by
  rcases ht.2.eq_or_lt with htb | htb
  · rw [htb]; exact (h.cold_variation hσ hb hy.hy hy.hy' hy.init hy.init').2.le
  have hpos : ∀ s ∈ Icc 0 t, 0 < K s := fun s hs => hb.2.2 s ⟨hs.1, hs.2.trans_lt htb⟩
  have hW : ∀ s ∈ Icc 0 t, 0 ≤ K s * y' s - K' s * y s := by
    intro s hs
    have hc := sub_le_sub_of_hasDerivAt_le (φ := fun _ => (0 : ℝ)) (φ' := fun _ => 0) hs.1
      (fun x _ => hasDerivAt_const x 0)
      (fun x hx => hasDerivAt_wronskian (h.hK x hx.1) (h.hK' x hx.1) (hy.hy x hx.1)
        (hy.hy' x hx.1))
      (fun x _ => mul_nonneg (exp_pos _).le (sq_nonneg _))
    simp only [h.init, hy.init, hy.init', h.init', mul_zero, sub_zero, sub_self] at hc
    exact (mul_nonneg_iff_of_pos_left (exp_pos _)).mp hc
  have hc := sub_le_sub_of_hasDerivAt_le (φ := fun _ => (0 : ℝ)) (φ' := fun _ => 0) ht.1
    (fun x _ => hasDerivAt_const x 0)
    (fun x hx => (hy.hy x hx.1).div (h.hK x hx.1) (hpos x hx).ne')
    (fun x hx => by
      have hWx := hW x hx
      have e : y' x * K x - y x * K' x = K x * y' x - K' x * y x := by ring
      rw [e]
      exact div_nonneg hWx (sq_nonneg _))
  simp only [Pi.div_apply, hy.init, h.init, zero_div, sub_zero, sub_self] at hc
  have hKt := hpos t ⟨ht.1, le_rfl⟩
  have : y t = y t / K t * K t := by field_simp
  rw [this]
  exact mul_nonneg hc hKt.le

/-- `m y' ≤ F` on `[0, b]`, from `(m y')' = m (K - σ y) ≤ m`. -/
lemma var_flux_le (h : ColdSol σ K K') (hσ : 0 < σ) (hb : IsFirstZero K b) {y y' : ℝ → ℝ}
    (hy : VarSol σ K y y') {t : ℝ} (ht : t ∈ Icc 0 b) : exp (-t ^ 2 / 2) * y' t ≤ gaussF t := by
  have hc := sub_le_sub_of_hasDerivAt_le (φ := fun s => exp (-s ^ 2 / 2) * y' s)
    (φ' := fun s => exp (-s ^ 2 / 2) * (K s - σ * y s)) (ψ := gaussF)
    (ψ' := fun s => exp (-s ^ 2 / 2)) ht.1
    (fun s hs => ((hasDerivAt_gaussian s).fun_mul (hy.hy' s hs.1)).congr_deriv (by ring))
    (fun s _ => hasDerivAt_gaussF s)
    (fun s hs => by
      have hK := (h.K_mem hσ hb ⟨hs.1, hs.2.trans ht.2⟩).2
      have hy0 := h.var_nonneg hσ hb hy ⟨hs.1, hs.2.trans ht.2⟩
      apply mul_le_of_le_one_right (exp_pos _).le
      nlinarith)
  simp only [hy.init', mul_zero, gaussF_zero, sub_zero] at hc
  exact hc

/-- `y ≤ J_∞ D` on `[0, b]`. -/
lemma var_le (h : ColdSol σ K K') (hσ : 0 < σ) (hb : IsFirstZero K b) {y y' : ℝ → ℝ}
    (hy : VarSol σ K y y') {t : ℝ} (ht : t ∈ Icc 0 b) : y t ≤ Jinf * dawD t := by
  have hc := sub_le_sub_of_hasDerivAt_le (φ := y) (φ' := y') (ψ := fun s => Jinf * dawD s)
    (ψ' := fun s => Jinf * exp (s ^ 2 / 2)) ht.1
    (fun s hs => hy.hy s hs.1) (fun s _ => (hasDerivAt_dawD s).const_mul _)
    (fun s hs => by
      have h1 := h.var_flux_le hσ hb hy ⟨hs.1, hs.2.trans ht.2⟩
      have h2 := gaussF_le_Jinf s
      have he : exp (s ^ 2 / 2) * exp (-s ^ 2 / 2) = 1 := by rw [← exp_add]; ring_nf; simp
      calc y' s = exp (s ^ 2 / 2) * (exp (-s ^ 2 / 2) * y' s) := by
            rw [← mul_assoc, he, one_mul]
        _ ≤ exp (s ^ 2 / 2) * Jinf := mul_le_mul_of_nonneg_left (h1.trans h2) (exp_pos _).le
        _ = Jinf * exp (s ^ 2 / 2) := by ring)
  simp only [hy.init, dawD_zero, mul_zero, sub_zero] at hc
  exact hc

/-- The parameter mass `P = ∫_0^b m y = (J(b) - m(b) y'(b))/σ` lies in `[0, 4 J_∞ log(1+b)]`. -/
lemma var_mass (h : ColdSol σ K K') (hσ : 0 < σ) (hb : IsFirstZero K b) {y y' : ℝ → ℝ}
    (hy : VarSol σ K y y') :
    0 ≤ (coldFlux σ K' b - exp (-b ^ 2 / 2) * y' b) / σ ∧
      (coldFlux σ K' b - exp (-b ^ 2 / 2) * y' b) / σ ≤ 4 * Jinf * log (1 + b) := by
  have hb0 := hb.1
  have hp : ∀ s ∈ Icc 0 b, HasDerivAt (fun t => (coldFlux σ K' t - exp (-t ^ 2 / 2) * y' t) / σ)
      (exp (-s ^ 2 / 2) * y s) s := by
    intro s hs
    have := ((h.hasDerivAt_flux hσ.ne' hs.1).fun_sub
      ((hasDerivAt_gaussian s).fun_mul (hy.hy' s hs.1))).div_const σ
    refine this.congr_deriv ?_
    field_simp
    ring
  have hp0 : (coldFlux σ K' 0 - exp (-(0 : ℝ) ^ 2 / 2) * y' 0) / σ = 0 := by
    simp [h.coldFlux_zero, hy.init']
  constructor
  · have hc := sub_le_sub_of_hasDerivAt_le (φ := fun _ => (0 : ℝ)) (φ' := fun _ => 0) hb0.le
      (fun x _ => hasDerivAt_const x 0) hp
      (fun x hx => mul_nonneg (exp_pos _).le (h.var_nonneg hσ hb hy hx))
    beta_reduce at hc
    rw [hp0] at hc
    linarith
  · have hc := sub_le_sub_of_hasDerivAt_le hb0.le hp
      (ψ := fun t => 4 * Jinf * log (1 + t)) (ψ' := fun t => 4 * Jinf / (1 + t))
      (fun t ht => by
        have := (((hasDerivAt_id' t).const_add 1).log
          (show (1 : ℝ) + t ≠ 0 from ne_of_gt (by linarith [ht.1]))).const_mul (4 * Jinf)
        refine this.congr_deriv ?_
        ring)
      (fun t ht => by
        have h1 := h.var_le hσ hb hy ht
        have h2 := m_dawD_le ht.1
        calc exp (-t ^ 2 / 2) * y t ≤ exp (-t ^ 2 / 2) * (Jinf * dawD t) :=
              mul_le_mul_of_nonneg_left h1 (exp_pos _).le
          _ = Jinf * (exp (-t ^ 2 / 2) * dawD t) := by ring
          _ ≤ Jinf * (4 / (1 + t)) := mul_le_mul_of_nonneg_left h2 Jinf_pos.le
          _ = 4 * Jinf / (1 + t) := by ring)
    beta_reduce at hc
    rw [hp0] at hc
    simp only [add_zero, log_one, mul_zero, sub_zero] at hc
    exact hc

end ColdSol

namespace ColdFamily

variable {K K' Y Y' : ℝ → ℝ → ℝ}

/-- **The derivative of `k(b) = -K'_{σ(b)}(b)`**: `k'(b) = σ'(b) y'(b) + b k(b)`, where
`y = Y_{σ(b)}` is the parameter derivative `-∂_σ K_σ` at `σ = σ(b)`. -/
theorem hasDerivAt_k (hF : ColdFamily K K') (hY : ColdVarFamily K Y Y') {b₀ : ℝ} (hb₀ : 1 < b₀) :
    HasDerivAt (fun b => -K' (sigmaOf K b) b)
      (deriv (sigmaOf K) b₀ * Y' (sigmaOf K b₀) b₀ + b₀ * -K' (sigmaOf K b₀) b₀) b₀ := by
  obtain ⟨⟨hσ0, hσ2⟩, hby⟩ := hF.sigmaOf_spec hb₀.le
  have hσd : HasDerivAt (sigmaOf K) (deriv (sigmaOf K) b₀) b₀ :=
    (hF.hasDerivAt_sigmaOf hb₀).differentiableAt.hasDerivAt
  set σ₀ := sigmaOf K b₀ with hσ₀
  set σ' := deriv (sigmaOf K) b₀ with hσ'
  have hsol := hF σ₀ hσ0
  have hvar := hY σ₀ hσ0
  have hbz : IsFirstZero (K σ₀) b₀ := by have := hF.isFirstZero hσ0; rwa [hby] at this
  have hA : HasDerivAt (fun b => -K' σ₀ b) (-(b₀ * K' σ₀ b₀ - σ₀ * K σ₀ b₀)) b₀ :=
    (hsol.hK' b₀ (by linarith)).neg
  have hP : HasDerivAt (fun b => (sigmaOf K b - σ₀) * Y' σ₀ b)
      (σ' * Y' σ₀ b₀ + (sigmaOf K b₀ - σ₀) * (K σ₀ b₀ + b₀ * Y' σ₀ b₀ - σ₀ * Y σ₀ b₀)) b₀ :=
    (hσd.sub_const σ₀).fun_mul (hvar.hy' b₀ (by linarith))
  set Rt := fun b => K' (sigmaOf K b) b - K' σ₀ b + (sigmaOf K b - σ₀) * Y' σ₀ b with hRt
  -- the remainder is `O((b - b₀)²)`
  obtain ⟨c, hc⟩ := hσd.isBigO_sub.bound
  set X := b₀ + 1 with hX
  set M := exp ((1 + 2 * X + 1) * X) with hM
  set Λ := M * M * M + 1 with hΛ
  have hM1 : 1 ≤ M := one_le_exp (by positivity)
  have hR : HasDerivAt Rt 0 b₀ := by
    apply hasDerivAt_zero_of_sq_bound (C := Λ * c ^ 2)
    · simp [hRt, hσ₀]
    filter_upwards [hc, Ioo_mem_nhds hb₀ (by linarith : b₀ < X)] with b hcb hbI
    obtain ⟨⟨hτ0, hτ2⟩, -⟩ := hF.sigmaOf_spec hbI.1.le
    have hb0 : 0 ≤ b := by linarith [hbI.1]
    have hrem := hsol.var_remainder_le (hF _ hτ0) hvar hb0
    set δ := sigmaOf K b - σ₀ with hδ
    have hMσ : exp ((|1 - σ₀| + 2 * b + 1) * b) ≤ M := by
      apply exp_le_exp.mpr
      have : |1 - σ₀| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      nlinarith [hbI.1, hbI.2]
    have hMτ : exp ((|1 - sigmaOf K b| + 2 * b + 1) * b) ≤ M := by
      apply exp_le_exp.mpr
      have : |1 - sigmaOf K b| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      nlinarith [hbI.1, hbI.2]
    have hR2 : Rt b ^ 2 ≤ δ ^ 4 * (M * M * M) := by
      have h1 : Rt b ^ 2 ≤ δ ^ 4 * (exp ((|1 - σ₀| + 2 * b + 1) * b) *
          exp ((|1 - sigmaOf K b| + 2 * b + 1) * b)) * exp ((|1 - σ₀| + 2 * b + 1) * b) := by
        have := sq_nonneg (K (sigmaOf K b) b - K σ₀ b + δ * Y σ₀ b)
        simp only [hRt]
        linarith
      have h2 : exp ((|1 - σ₀| + 2 * b + 1) * b) * exp ((|1 - sigmaOf K b| + 2 * b + 1) * b) *
          exp ((|1 - σ₀| + 2 * b + 1) * b) ≤ M * M * M :=
        mul_le_mul (mul_le_mul hMσ hMτ (exp_pos _).le (by positivity)) hMσ (exp_pos _).le
          (by positivity)
      calc Rt b ^ 2 ≤ δ ^ 4 * (exp ((|1 - σ₀| + 2 * b + 1) * b) *
            exp ((|1 - sigmaOf K b| + 2 * b + 1) * b)) * exp ((|1 - σ₀| + 2 * b + 1) * b) := h1
        _ = δ ^ 4 * (exp ((|1 - σ₀| + 2 * b + 1) * b) *
            exp ((|1 - sigmaOf K b| + 2 * b + 1) * b) * exp ((|1 - σ₀| + 2 * b + 1) * b)) := by
          ring
        _ ≤ δ ^ 4 * (M * M * M) := mul_le_mul_of_nonneg_left h2 (by positivity)
    have hM3 : 0 ≤ M * M * M := by positivity
    have hΛ2 : M * M * M ≤ Λ ^ 2 := by
      rw [hΛ]; nlinarith [sq_nonneg (M * M * M)]
    have hR3 : |Rt b| ≤ δ ^ 2 * Λ := by
      apply abs_le_of_sq_le_sq _ (by positivity)
      calc Rt b ^ 2 ≤ δ ^ 4 * (M * M * M) := hR2
        _ ≤ δ ^ 4 * Λ ^ 2 := mul_le_mul_of_nonneg_left hΛ2 (by positivity)
        _ = (δ ^ 2 * Λ) ^ 2 := by ring
    have hδc : δ ^ 2 ≤ c ^ 2 * (b - b₀) ^ 2 := by
      have h1 : |δ| ≤ c * |b - b₀| := by
        simpa [Real.norm_eq_abs, hδ] using hcb
      have h2 := pow_le_pow_left₀ (abs_nonneg δ) h1 2
      rw [sq_abs, mul_pow, sq_abs] at h2
      exact h2
    calc |Rt b| ≤ δ ^ 2 * Λ := hR3
      _ ≤ c ^ 2 * (b - b₀) ^ 2 * Λ := mul_le_mul_of_nonneg_right hδc (by positivity)
      _ = Λ * c ^ 2 * (b - b₀) ^ 2 := by ring
  have hsum := (hA.fun_sub hR).fun_add hP
  convert hsum using 1
  · funext b; simp only [hRt]; ring
  · rw [hbz.2.1]; ring

/-- **Lemma `coldv3:asymptotics`, the derivative estimate** `d/db log(k(b)/b) = O(b⁻³)`,
with the explicit constant `20`, given the parameter derivative family `y = -∂_σ K_σ`.
As in the paper, this differentiates the exact identity `k = σ e^{b²/2} J_b(b)` through
`k' = σ' y'(b) + b k` and `m(b) y'(b) = J_b(b) - σ ∫_0^b m y`, not an asymptotic remainder. -/
theorem cold_log_k_deriv (hF : ColdFamily K K') (hY : ColdVarFamily K Y Y') :
    ∀ᶠ b in atTop, DifferentiableAt ℝ (fun b => log (-K' (sigmaOf K b) b / b)) b ∧
      |deriv (fun b => log (-K' (sigmaOf K b) b / b)) b| ≤ 20 / b ^ 3 := by
  filter_upwards [hF.cold_asymptotics, eventually_ge_atTop 9, eventually_pow_mul_gauss_le 10]
    with b ⟨hσx, hkx, hsx⟩ hb9 hsmall
  have hb0 : 0 < b := by linarith
  have hb1 : 1 < b := by linarith
  have hk' := hF.hasDerivAt_k hY hb1
  have hderiv := (hF.hasDerivAt_sigmaOf hb1).deriv
  have hshape := hF.shape_log hb1
  rw [← hderiv] at hshape
  obtain ⟨⟨hσ0, -⟩, hby⟩ := hF.sigmaOf_spec hb1.le
  set σ := sigmaOf K b with hσdef
  set σ' := deriv (sigmaOf K) b with hσ'def
  have hσne : σ ≠ 0 := hσ0.ne'
  have hsol := hF σ hσ0
  have hvar := hY σ hσ0
  have hbz : IsFirstZero (K σ) b := by have := hF.isFirstZero hσ0; rwa [hby] at this
  rw [hsol.J_eq_flux hσ0.ne' hb0.le] at hshape
  obtain ⟨hp0, hp4⟩ := hsol.var_mass hσ0 hbz hvar
  set J := coldFlux σ (K' σ) b with hJdef
  set E := exp (-b ^ 2 / 2) with hE
  set k := -K' σ b with hkdef
  set I := ∫ x in (0 : ℝ)..b, exp (-x ^ 2 / 2) * K σ x ^ 2 with hIdef
  set Yb := Y' σ b with hYb
  have hE0 : 0 < E := exp_pos _
  have hk0 : 0 < k := by have := (hsol.cold_signs hσ0 hbz).2; rw [hkdef]; linarith
  have hI0 : 0 < I := by
    obtain ⟨hy0, -, hpos⟩ := hbz
    refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun x hx => ?_) hy0
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hy0.le]
      exact (continuous_exp.comp (by fun_prop : Continuous fun x : ℝ => -x ^ 2 / 2)).continuousOn.mul
        ((hsol.continuousOn b).pow 2)
    · exact mul_pos (exp_pos _) (pow_pos (hpos x ⟨hx.1.le, hx.2⟩) 2)
  have heE : exp (b ^ 2 / 2) * E = 1 := by rw [hE, ← exp_add]; ring_nf; simp
  have hkE : k * E = σ * J := by
    rw [hkdef, neg_deriv_eq_flux hσ0.ne' b]; linear_combination (σ * J) * heE
  have hlogb : log (1 + b) ≤ b := by
    have := log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + b); linarith
  have hp8 : (J - E * Yb) / σ ≤ 8 * b := by
    have : 4 * Jinf * log (1 + b) ≤ 4 * 2 * b :=
      mul_le_mul (by linarith [Jinf_le_two]) hlogb (log_nonneg (by linarith)) (by norm_num)
    linarith
  have hEY : E * Yb = J - σ * ((J - E * Yb) / σ) := by field_simp; ring
  have hσ'I : σ' * I = -(E * k ^ 2) := by
    rw [hderiv, div_mul_cancel₀ _ hI0.ne', hkdef]; ring
  have hlog : HasDerivAt (fun b => log (-K' (sigmaOf K b) b / b))
      ((σ' * Yb + b * k) / k - 1 / b) b := by
    have h1 := (hk'.div (hasDerivAt_id' b) hb0.ne').log (div_ne_zero hk0.ne' hb0.ne')
    refine h1.congr_deriv ?_
    simp only [Pi.div_apply, ← hσdef, ← hkdef]
    field_simp
  refine ⟨hlog.differentiableAt, ?_⟩
  rw [hlog.deriv]
  rw [sqrt_two_div_pi] at hσx
  exact log_k_deriv_alg hb9 hE0 hsmall hσ0 hk0 hI0 hσx hkx hsx hshape hσ'I hkE hEY hp0 hp8

end ColdFamily

end ThermoBlowup
