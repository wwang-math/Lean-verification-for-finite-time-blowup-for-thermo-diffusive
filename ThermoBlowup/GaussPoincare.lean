/-
# The Gaussian Poincaré inequality and Lemma `fuelcommonv4:poincare`

Let `m(x) = e^{-a x²/2}`, `a > 0`. This file proves the sharp half-line Poincaré inequality
`∫₀^∞ v² m ≤ (2a)⁻¹ ∫₀^∞ v'² m` for `∫₀^∞ v m = 0` (`gauss_poincare_halfline`). It then proves
the paper's constrained inequality, Lemma `fuelcommonv4:poincare`, for actual functions
(`constrained_gauss_poincare`). This makes the mean-zero hypothesis of the abstract
`constrained_poincare` unnecessary.

The paper proves the mean-zero inequality by Hermite expansion. Here the proof is the
one-dimensional Brascamp–Lieb argument, which needs no spectral theory. On an interval
`[α, β]`, let `g` have weighted mean zero and put `k(x) = e^{a x²/2} ∫_α^x g m`, so that
`k(α) = k(β) = 0` and `k' = g + a x k`. Two integrations by parts give
* `∫ g² m = -∫ g' k m`;
* `∫ g² m = ∫ k'² m + a ∫ k² m`.

These give the constant `1/a` on any interval (`gauss_poincare_interval`). On `[0, R]`, the odd
extension of `k` and the interval inequality on `[-R, R]` give `∫ k'² m ≥ a ∫ k² m`, hence the
sharp constant `1/(2a)` (`gauss_poincare_half_interval`). Letting `R → ∞` gives the half-line
statement.
-/
import ThermoBlowup.HilbertLemmas
import ThermoBlowup.NeumannReflection
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Algebra.QuadraticDiscriminant

open Set Real Filter Topology MeasureTheory intervalIntegral

namespace ThermoBlowup

/-! ### The weight and the auxiliary function -/

/-- The Gaussian weight `m(x) = e^{-a x²/2}`. -/
noncomputable def gw (a x : ℝ) : ℝ := exp (-(a * x ^ 2) / 2)

lemma gw_pos (a x : ℝ) : 0 < gw a x := exp_pos _

lemma continuous_gw (a : ℝ) : Continuous (gw a) := by unfold gw; fun_prop

lemma gw_neg (a x : ℝ) : gw a (-x) = gw a x := by unfold gw; ring_nf

lemma gw_mul_exp (a x : ℝ) : gw a x * exp (a * x ^ 2 / 2) = 1 := by
  unfold gw; rw [← exp_add]; ring_nf; exact exp_zero

lemma hasDerivAt_gw (a x : ℝ) : HasDerivAt (gw a) (-(a * x) * gw a x) x := by
  have h := ((hasDerivAt_pow 2 x).const_mul (-a / 2)).exp
  have e : gw a = fun y => exp (-a / 2 * y ^ 2) := by ext y; unfold gw; ring_nf
  rw [e]
  convert h using 1
  simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
  ring

/-- The auxiliary function `k(x) = e^{a x²/2} ∫_α^x g m`. -/
noncomputable def gaux (a α : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ t in α..x, g t * gw a t) * exp (a * x ^ 2 / 2)

lemma hasDerivAt_gaux {a α : ℝ} {g : ℝ → ℝ} (hg : Continuous g) (x : ℝ) :
    HasDerivAt (gaux a α g) (g x + a * x * gaux a α g x) x := by
  have hK : HasDerivAt (fun y => ∫ t in α..y, g t * gw a t) (g x * gw a x) x :=
    ((hg.mul (continuous_gw a)).integral_hasStrictDerivAt α x).hasDerivAt
  have hE : HasDerivAt (fun y => exp (a * y ^ 2 / 2)) (exp (a * x ^ 2 / 2) * (a * x)) x := by
    have h := (((hasDerivAt_pow 2 x).const_mul a).div_const 2).exp
    convert h using 1
    norm_num; ring_nf
  have h := hK.fun_mul hE
  unfold gaux
  convert h using 1
  have h1 : g x * gw a x * exp (a * x ^ 2 / 2) = g x := by rw [mul_assoc, gw_mul_exp, mul_one]
  rw [h1]; ring

lemma continuous_gaux {a α : ℝ} {g : ℝ → ℝ} (hg : Continuous g) : Continuous (gaux a α g) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_gaux hg x).continuousAt

lemma gaux_left (a α : ℝ) (g : ℝ → ℝ) : gaux a α g α = 0 := by simp [gaux]

lemma gaux_right {a α β : ℝ} {g : ℝ → ℝ} (h : ∫ x in α..β, g x * gw a x = 0) :
    gaux a α g β = 0 := by simp [gaux, h]

/-! ### Cauchy–Schwarz by the discriminant -/

lemma sq_le_of_quadratic {P Q S : ℝ} (h : ∀ t : ℝ, 0 ≤ S * (t * t) + (-2 * Q) * t + P) :
    Q ^ 2 ≤ P * S := by
  have := discrim_le_zero h
  unfold discrim at this
  nlinarith

/-- Weighted Cauchy–Schwarz inequality on an interval. -/
lemma interval_cs {α β : ℝ} (hαβ : α ≤ β) {φ ψ w : ℝ → ℝ} (hφ : ContinuousOn φ (Icc α β))
    (hψ : ContinuousOn ψ (Icc α β)) (hw : ContinuousOn w (Icc α β))
    (hw0 : ∀ x ∈ Icc α β, 0 ≤ w x) :
    (∫ x in α..β, φ x * ψ x * w x) ^ 2 ≤
      (∫ x in α..β, φ x ^ 2 * w x) * ∫ x in α..β, ψ x ^ 2 * w x := by
  have hII : ∀ {F : ℝ → ℝ}, ContinuousOn F (Icc α β) → IntervalIntegrable F volume α β :=
    fun hF => (hF.mono (by rw [uIcc_of_le hαβ])).intervalIntegrable
  apply sq_le_of_quadratic
  intro t
  have h1 : 0 ≤ ∫ x in α..β, (φ x - t * ψ x) ^ 2 * w x :=
    intervalIntegral.integral_nonneg hαβ fun x hx => mul_nonneg (sq_nonneg _) (hw0 x hx)
  have e : ∫ x in α..β, (φ x - t * ψ x) ^ 2 * w x = (∫ x in α..β, ψ x ^ 2 * w x) * (t * t) +
      (-2 * ∫ x in α..β, φ x * ψ x * w x) * t + ∫ x in α..β, φ x ^ 2 * w x := by
    have hA : IntervalIntegrable (fun x => φ x ^ 2 * w x) volume α β := hII ((hφ.pow 2).mul hw)
    have hB : IntervalIntegrable (fun x => φ x * ψ x * w x) volume α β := hII ((hφ.mul hψ).mul hw)
    have hC : IntervalIntegrable (fun x => ψ x ^ 2 * w x) volume α β := hII ((hψ.pow 2).mul hw)
    have e1 : ∀ x, (φ x - t * ψ x) ^ 2 * w x =
        φ x ^ 2 * w x - (2 * t) * (φ x * ψ x * w x) + (t * t) * (ψ x ^ 2 * w x) := fun x => by ring
    simp_rw [e1]
    rw [intervalIntegral.integral_add (hA.sub (hB.const_mul _)) (hC.const_mul _),
      intervalIntegral.integral_sub hA (hB.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    ring
  linarith

/-! ### The two integration-by-parts identities -/

/-- **First identity:** `∫ g² m = -∫ g' k m`. -/
lemma gauss_ibp_one {a α β : ℝ} {g g' : ℝ → ℝ} (hαβ : α ≤ β) (hg : Continuous g)
    (hgd : ∀ x ∈ Ioo α β, HasDerivAt g (g' x) x) (hg'c : ContinuousOn g' (Icc α β))
    (hmean : ∫ x in α..β, g x * gw a x = 0) :
    ∫ x in α..β, g x ^ 2 * gw a x = -∫ x in α..β, g' x * gaux a α g x * gw a x := by
  set K : ℝ → ℝ := fun y => ∫ t in α..y, g t * gw a t with hK
  have hKd : ∀ x, HasDerivAt K (g x * gw a x) x := fun x =>
    ((hg.mul (continuous_gw a)).integral_hasStrictDerivAt α x).hasDerivAt
  have hibp := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (u := g) (v := K) (u' := g')
    (v' := fun x => g x * gw a x) hg.continuousOn
    (fun x _ => (hKd x).continuousAt.continuousWithinAt)
    (fun x hx => hgd x (by rwa [min_eq_left hαβ, max_eq_right hαβ] at hx))
    (fun x _ => hKd x) ((hg'c.mono (by rw [uIcc_of_le hαβ])).intervalIntegrable)
    ((hg.mul (continuous_gw a)).intervalIntegrable _ _)
  have hKα : K α = 0 := by simp [hK]
  have hKβ : K β = 0 := hmean
  rw [hKα, hKβ, mul_zero, mul_zero, sub_zero, zero_sub] at hibp
  have e1 : ∫ x in α..β, g x ^ 2 * gw a x = ∫ x in α..β, g x * (g x * gw a x) := by
    congr 1; ext x; ring
  have e2 : ∫ x in α..β, g' x * gaux a α g x * gw a x = ∫ x in α..β, g' x * K x := by
    congr 1; ext x
    have h1 : exp (a * x ^ 2 / 2) * gw a x = 1 := by rw [mul_comm]; exact gw_mul_exp a x
    calc g' x * gaux a α g x * gw a x
        = g' x * K x * (exp (a * x ^ 2 / 2) * gw a x) := by simp only [gaux, hK]; ring
      _ = g' x * K x := by rw [h1, mul_one]
  rw [e1, e2, hibp]

/-- **Second identity:** `∫ g² m = ∫ k'² m + a ∫ k² m`, with `k' = g + a x k`. -/
lemma gauss_ibp_two {a α β : ℝ} {g : ℝ → ℝ} (hg : Continuous g)
    (hmean : ∫ x in α..β, g x * gw a x = 0) :
    ∫ x in α..β, g x ^ 2 * gw a x =
      (∫ x in α..β, (g x + a * x * gaux a α g x) ^ 2 * gw a x) +
        a * ∫ x in α..β, gaux a α g x ^ 2 * gw a x := by
  set k := gaux a α g with hkdef
  have hkd : ∀ x, HasDerivAt k (g x + a * x * k x) x := hasDerivAt_gaux hg
  have hkc : Continuous k := continuous_gaux hg
  have hkα : k α = 0 := gaux_left a α g
  have hkβ : k β = 0 := gaux_right hmean
  have hu : ∀ x, HasDerivAt (fun y => y * gw a y) (gw a x - a * x ^ 2 * gw a x) x := by
    intro x
    have h := (hasDerivAt_id' x).fun_mul (hasDerivAt_gw a x)
    convert h using 1; ring
  have hv : ∀ x, HasDerivAt (fun y => k y ^ 2) (2 * k x * (g x + a * x * k x)) x := by
    intro x
    have h := (hkd x).pow 2
    convert h using 1; norm_num
  have hgwc := continuous_gw a
  have hibp := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (a := α) (b := β)
    (u := fun y => y * gw a y) (v := fun y => k y ^ 2) (u' := fun x => gw a x - a * x ^ 2 * gw a x)
    (v' := fun x => 2 * k x * (g x + a * x * k x))
    (continuous_id.mul hgwc).continuousOn (hkc.pow 2).continuousOn (fun x _ => hu x)
    (fun x _ => hv x)
    ((hgwc.sub ((continuous_const.mul (continuous_id.pow 2)).mul hgwc)).intervalIntegrable _ _)
    (((continuous_const.mul hkc).mul (hg.add ((continuous_const.mul continuous_id).mul hkc))
      ).intervalIntegrable _ _)
  rw [hkα, hkβ] at hibp
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero,
    zero_sub] at hibp
  -- pointwise algebra
  have hII : ∀ {F : ℝ → ℝ}, Continuous F → IntervalIntegrable F volume α β :=
    fun hF => hF.intervalIntegrable _ _
  have hc1 : Continuous fun x => (g x + a * x * k x) ^ 2 * gw a x :=
    ((hg.add ((continuous_const.mul continuous_id).mul hkc)).pow 2).mul hgwc
  have hc2 : Continuous fun x => x * gw a x * (2 * k x * (g x + a * x * k x)) :=
    (continuous_id.mul hgwc).mul ((continuous_const.mul hkc).mul
      (hg.add ((continuous_const.mul continuous_id).mul hkc)))
  have hc3 : Continuous fun x => x ^ 2 * k x ^ 2 * gw a x :=
    ((continuous_id.pow 2).mul (hkc.pow 2)).mul hgwc
  have hc4 : Continuous fun x => k x ^ 2 * gw a x := (hkc.pow 2).mul hgwc
  have e1 : ∫ x in α..β, g x ^ 2 * gw a x = (∫ x in α..β, (g x + a * x * k x) ^ 2 * gw a x) -
      a * (∫ x in α..β, x * gw a x * (2 * k x * (g x + a * x * k x))) +
      a ^ 2 * ∫ x in α..β, x ^ 2 * k x ^ 2 * gw a x := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hII hc1) ((hII hc2).const_mul _),
      ← intervalIntegral.integral_add ((hII hc1).sub ((hII hc2).const_mul _))
        ((hII hc3).const_mul _)]
    congr 1; ext x; ring
  have e2 : ∫ x in α..β, (gw a x - a * x ^ 2 * gw a x) * k x ^ 2 =
      (∫ x in α..β, k x ^ 2 * gw a x) - a * ∫ x in α..β, x ^ 2 * k x ^ 2 * gw a x := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (hII hc4)
      ((hII hc3).const_mul _)]
    congr 1; ext x; ring
  rw [e1, hibp, e2]
  ring

/-! ### The interval inequality with constant `1/a` -/

/-- **Gaussian Poincaré inequality on an interval.** If `∫_α^β g m = 0` then
`∫_α^β g² m ≤ a⁻¹ ∫_α^β g'² m`. -/
theorem gauss_poincare_interval {a α β : ℝ} (ha : 0 < a) {g g' : ℝ → ℝ} (hαβ : α ≤ β)
    (hg : Continuous g) (hgd : ∀ x ∈ Ioo α β, HasDerivAt g (g' x) x)
    (hg'c : ContinuousOn g' (Icc α β)) (hmean : ∫ x in α..β, g x * gw a x = 0) :
    ∫ x in α..β, g x ^ 2 * gw a x ≤ (1 / a) * ∫ x in α..β, g' x ^ 2 * gw a x := by
  set k := gaux a α g with hkdef
  have hkc : Continuous k := continuous_gaux hg
  set G := ∫ x in α..β, g x ^ 2 * gw a x with hG
  set P := ∫ x in α..β, g' x ^ 2 * gw a x with hP
  set Kk := ∫ x in α..β, k x ^ 2 * gw a x with hKk
  have hG0 : 0 ≤ G := intervalIntegral.integral_nonneg hαβ fun x _ =>
    mul_nonneg (sq_nonneg _) (gw_pos a x).le
  have hP0 : 0 ≤ P := intervalIntegral.integral_nonneg hαβ fun x _ =>
    mul_nonneg (sq_nonneg _) (gw_pos a x).le
  have hI : G = -∫ x in α..β, g' x * k x * gw a x := gauss_ibp_one hαβ hg hgd hg'c hmean
  have hII : G = (∫ x in α..β, (g x + a * x * k x) ^ 2 * gw a x) + a * Kk :=
    gauss_ibp_two hg hmean
  have hcs := interval_cs hαβ hg'c hkc.continuousOn (continuous_gw a).continuousOn
    (fun x _ => (gw_pos a x).le)
  have hK1 : a * Kk ≤ G := by
    have : 0 ≤ ∫ x in α..β, (g x + a * x * k x) ^ 2 * gw a x :=
      intervalIntegral.integral_nonneg hαβ fun x _ => mul_nonneg (sq_nonneg _) (gw_pos a x).le
    rw [hII]; linarith
  have hG2 : G ^ 2 ≤ P * Kk := by
    have e : G ^ 2 = (∫ x in α..β, g' x * k x * gw a x) ^ 2 := by rw [hI]; ring
    rw [e]; exact hcs
  have hKk : Kk ≤ G / a := by rw [le_div_iff₀ ha]; linarith
  have hG3 : G ^ 2 ≤ P * (G / a) := hG2.trans (mul_le_mul_of_nonneg_left hKk hP0)
  rcases hG0.lt_or_eq with hpos | hzero
  · have : G ≤ P / a := by
      have h1 : G * G ≤ G * (P / a) := by
        calc G * G = G ^ 2 := by ring
          _ ≤ P * (G / a) := hG3
          _ = G * (P / a) := by ring
      exact le_of_mul_le_mul_left h1 hpos
    calc G ≤ P / a := this
      _ = 1 / a * P := by ring
  · rw [← hzero]; positivity

/-! ### The sharp constant on `[0, R]` -/

/-- The integral of an even function over `[-R, R]` is twice the integral over `[0, R]`. -/
lemma integral_symm_even (R : ℝ) {F : ℝ → ℝ} (hF : Continuous F) (heven : ∀ x, F (-x) = F x) :
    ∫ x in -R..R, F x = 2 * ∫ x in (0 : ℝ)..R, F x := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hF.intervalIntegrable _ _)
    (hF.intervalIntegrable _ _)]
  have h1 : ∫ x in -R..0, F x = ∫ x in (0 : ℝ)..R, F x := by
    have h2 := intervalIntegral.integral_comp_neg (a := 0) (b := R) (f := F)
    rw [neg_zero] at h2
    rw [← h2]
    congr 1; ext x; exact heven x
  rw [h1]; ring

/-- The integral of an odd function over `[-R, R]` vanishes. -/
lemma integral_symm_odd (R : ℝ) {F : ℝ → ℝ} (hF : Continuous F) (hodd : ∀ x, F (-x) = -F x) :
    ∫ x in -R..R, F x = 0 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hF.intervalIntegrable _ _)
    (hF.intervalIntegrable _ _)]
  have h1 : ∫ x in -R..0, F x = -∫ x in (0 : ℝ)..R, F x := by
    have h2 := intervalIntegral.integral_comp_neg (a := 0) (b := R) (f := F)
    rw [neg_zero] at h2
    rw [← h2, ← intervalIntegral.integral_neg]
    congr 1; ext x; exact hodd x
  rw [h1]; ring

/-- **Half-interval Gaussian Poincaré inequality with the sharp constant.** If
`∫₀^R f m = 0`, then `∫₀^R f² m ≤ (2a)⁻¹ ∫₀^R f'² m`. -/
theorem gauss_poincare_half_interval {a R : ℝ} (ha : 0 < a) (hR : 0 ≤ R) {f f' : ℝ → ℝ}
    (hf : Continuous f) (hfd : ∀ x ∈ Ioo 0 R, HasDerivAt f (f' x) x)
    (hf'c : ContinuousOn f' (Icc 0 R)) (hmean : ∫ x in (0 : ℝ)..R, f x * gw a x = 0) :
    ∫ x in (0 : ℝ)..R, f x ^ 2 * gw a x ≤ (1 / (2 * a)) * ∫ x in (0 : ℝ)..R, f' x ^ 2 * gw a x := by
  set h := gaux a 0 f with hh
  set hd : ℝ → ℝ := fun x => f x + a * x * h x with hhd
  have hder : ∀ x, HasDerivAt h (hd x) x := hasDerivAt_gaux hf
  have hc : Continuous h := continuous_gaux hf
  have hdc : Continuous hd := hf.add ((continuous_const.mul continuous_id).mul hc)
  have h0 : h 0 = 0 := gaux_left a 0 f
  have hgwc := continuous_gw a
  -- the odd extension of `h` and the even extension of `h'`
  set ho : ℝ → ℝ := fun x => if (0 : ℝ) ≤ x then h x else -h (-x) with hho
  set hod : ℝ → ℝ := fun x => if (0 : ℝ) ≤ x then hd x else hd (-x) with hhod
  have hoc : Continuous ho := Continuous.if_le hc (hc.comp continuous_neg).neg continuous_const
    continuous_id (fun x hx => by rw [← hx, neg_zero, h0, neg_zero])
  have hodc : Continuous hod := Continuous.if_le hdc (hdc.comp continuous_neg) continuous_const
    continuous_id (fun x hx => by rw [← hx, neg_zero])
  have hneg : ∀ x, HasDerivAt (fun y => -h (-y)) (hd (-x)) x := by
    intro x
    have h1 : HasDerivAt (fun y => h (-y)) (hd (-x) * (-1)) x :=
      (hder (-x)).comp x (hasDerivAt_neg x)
    exact h1.fun_neg.congr_deriv (by ring)
  have hoder : ∀ x, HasDerivAt ho (hod x) x := by
    intro x
    rcases lt_trichotomy x 0 with hx | hx | hx
    · have heq : ho =ᶠ[𝓝 x] fun y => -h (-y) := by
        filter_upwards [Iio_mem_nhds hx] with y hy
        simp [hho, (mem_Iio.mp hy).not_ge]
      have e : hod x = hd (-x) := by simp [hhod, hx.not_ge]
      rw [e]; exact (hneg x).congr_of_eventuallyEq heq
    · subst hx
      have e : hod 0 = hd 0 := by simp [hhod]
      rw [e]
      apply hasDerivAt_of_Iic_Ici
      · have h1 := (hneg 0).hasDerivWithinAt (s := Iic 0)
        rw [neg_zero] at h1
        refine h1.congr_of_mem (fun y hy => ?_) (mem_Iic.mpr le_rfl)
        rcases (mem_Iic.mp hy).lt_or_eq with h2 | h2
        · simp [hho, h2.not_ge]
        · subst h2; simp [hho, h0]
      · exact (hder 0).hasDerivWithinAt.congr_of_mem
          (fun y hy => by simp [hho, mem_Ici.mp hy]) (mem_Ici.mpr le_rfl)
    · have heq : ho =ᶠ[𝓝 x] h := by
        filter_upwards [Ioi_mem_nhds hx] with y hy
        simp [hho, (mem_Ioi.mp hy).le]
      have e : hod x = hd x := by simp [hhod, hx.le]
      rw [e]; exact (hder x).congr_of_eventuallyEq heq
  have hodd : ∀ x, ho (-x) = -ho x := by
    intro x
    rcases lt_trichotomy x 0 with hx | hx | hx
    · have h1 : (0 : ℝ) ≤ -x := by linarith
      simp [hho, h1, hx.not_ge]
    · subst hx; simp [hho, h0]
    · have h1 : ¬ (0 : ℝ) ≤ -x := by linarith
      simp [hho, h1, hx.le]
  have heven : ∀ x, hod (-x) = hod x := by
    intro x
    rcases lt_trichotomy x 0 with hx | hx | hx
    · have h1 : (0 : ℝ) ≤ -x := by linarith
      simp [hhod, h1, hx.not_ge]
    · subst hx; simp only [neg_zero]
    · have h1 : ¬ (0 : ℝ) ≤ -x := by linarith
      simp [hhod, h1, hx.le]
  -- the interval inequality on `[-R, R]` for the odd extension
  have hmean_o : ∫ x in -R..R, ho x * gw a x = 0 :=
    integral_symm_odd R (F := fun x => ho x * gw a x) (hoc.mul hgwc)
      (fun x => by rw [hodd, gw_neg]; ring)
  have hA := gauss_poincare_interval ha (by linarith : -R ≤ R) hoc (fun x _ => hoder x)
    hodc.continuousOn hmean_o
  rw [integral_symm_even R (F := fun x => ho x ^ 2 * gw a x) ((hoc.pow 2).mul hgwc)
      (fun x => by rw [hodd, gw_neg]; ring),
    integral_symm_even R (F := fun x => hod x ^ 2 * gw a x) ((hodc.pow 2).mul hgwc)
      (fun x => by rw [heven, gw_neg])] at hA
  have hon : ∫ x in (0 : ℝ)..R, ho x ^ 2 * gw a x = ∫ x in (0 : ℝ)..R, h x ^ 2 * gw a x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hR] at hx
    simp [hho, hx.1]
  have hodn : ∫ x in (0 : ℝ)..R, hod x ^ 2 * gw a x = ∫ x in (0 : ℝ)..R, hd x ^ 2 * gw a x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hR] at hx
    simp [hhod, hx.1]
  rw [hon, hodn] at hA
  -- (III): `∫ h² m ≤ a⁻¹ ∫ h'² m`
  set F := ∫ x in (0 : ℝ)..R, f x ^ 2 * gw a x with hF
  set P := ∫ x in (0 : ℝ)..R, f' x ^ 2 * gw a x with hP
  set H := ∫ x in (0 : ℝ)..R, h x ^ 2 * gw a x with hH
  set D := ∫ x in (0 : ℝ)..R, hd x ^ 2 * gw a x with hD
  have hIII : a * H ≤ D := by
    have h1 : 2 * H ≤ 1 / a * (2 * D) := hA
    have h2 : 1 / a * (2 * D) = 2 * (D / a) := by ring
    rw [h2] at h1
    have h3 : H ≤ D / a := by linarith
    rwa [le_div_iff₀ ha, mul_comm] at h3
  have hF0 : 0 ≤ F := intervalIntegral.integral_nonneg hR fun x _ =>
    mul_nonneg (sq_nonneg _) (gw_pos a x).le
  have hP0 : 0 ≤ P := intervalIntegral.integral_nonneg hR fun x _ =>
    mul_nonneg (sq_nonneg _) (gw_pos a x).le
  have hI : F = -∫ x in (0 : ℝ)..R, f' x * h x * gw a x := gauss_ibp_one hR hf hfd hf'c hmean
  have hII : F = D + a * H := gauss_ibp_two hf hmean
  have hcs := interval_cs hR hf'c hc.continuousOn hgwc.continuousOn (fun x _ => (gw_pos a x).le)
  have hF2 : F ^ 2 ≤ P * H := by
    have e : F ^ 2 = (∫ x in (0 : ℝ)..R, f' x * h x * gw a x) ^ 2 := by rw [hI]; ring
    rw [e]; exact hcs
  have hH : H ≤ F / (2 * a) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hF3 : F ^ 2 ≤ P * (F / (2 * a)) := hF2.trans (mul_le_mul_of_nonneg_left hH hP0)
  rcases hF0.lt_or_eq with hpos | hzero
  · have h1 : F * F ≤ F * (P / (2 * a)) := by
      calc F * F = F ^ 2 := by ring
        _ ≤ P * (F / (2 * a)) := hF3
        _ = F * (P / (2 * a)) := by ring
    calc F ≤ P / (2 * a) := le_of_mul_le_mul_left h1 hpos
      _ = 1 / (2 * a) * P := by ring
  · rw [← hzero]; positivity

/-! ### The half-line -/

lemma integrableOn_gw {a : ℝ} (ha : 0 < a) : IntegrableOn (gw a) (Ioi 0) := by
  have h := integrable_exp_neg_mul_sq (b := a / 2) (by positivity)
  have e : gw a = fun x => exp (-(a / 2) * x ^ 2) := by ext x; unfold gw; ring_nf
  rw [e]; exact h.integrableOn

lemma integrableOn_mul_gw {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ} (hf : Continuous f)
    (hf2 : IntegrableOn (fun x => f x ^ 2 * gw a x) (Ioi 0)) :
    IntegrableOn (fun x => f x * gw a x) (Ioi 0) := by
  refine Integrable.mono' ((hf2.add (integrableOn_gw ha)).div_const 2)
    ((hf.mul (continuous_gw a)).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gw_pos a x)]
  have hx := gw_pos a x
  have h1 : 2 * |f x| ≤ f x ^ 2 + 1 := by nlinarith [sq_abs (f x), sq_nonneg (|f x| - 1)]
  show |f x| * gw a x ≤ (f x ^ 2 * gw a x + gw a x) / 2
  nlinarith

/-- **The Gaussian Poincaré inequality on the half-line, sharp constant.** Let
`m(x) = e^{-a x²/2}` with `a > 0`, and let `v` be `C¹` on `[0, ∞)` with `v, v' ∈ L²(m)` and
`∫₀^∞ v m = 0`. Then `∫₀^∞ v² m ≤ (2a)⁻¹ ∫₀^∞ v'² m`. (`v` is taken continuous on all of `ℝ`;
any continuous function on `[0, ∞)` extends.) -/
theorem gauss_poincare_halfline {a : ℝ} (ha : 0 < a) {f f' : ℝ → ℝ} (hf : Continuous f)
    (hfd : ∀ x, 0 < x → HasDerivAt f (f' x) x) (hf'c : ContinuousOn f' (Ici 0))
    (hf2 : IntegrableOn (fun x => f x ^ 2 * gw a x) (Ioi 0))
    (hf'2 : IntegrableOn (fun x => f' x ^ 2 * gw a x) (Ioi 0))
    (hmean : ∫ x in Ioi 0, f x * gw a x = 0) :
    ∫ x in Ioi 0, f x ^ 2 * gw a x ≤ (1 / (2 * a)) * ∫ x in Ioi 0, f' x ^ 2 * gw a x := by
  set Q := ∫ x in Ioi 0, f' x ^ 2 * gw a x with hQ
  have hgwI := integrableOn_gw ha
  have hfgI := integrableOn_mul_gw ha hf hf2
  have hgwc := continuous_gw a
  set M : ℝ → ℝ := fun R => ∫ x in (0 : ℝ)..R, gw a x with hM
  set A : ℝ → ℝ := fun R => ∫ x in (0 : ℝ)..R, f x * gw a x with hA
  set F : ℝ → ℝ := fun R => ∫ x in (0 : ℝ)..R, f x ^ 2 * gw a x with hF
  have hMpos : ∀ R, 0 < R → 0 < M R := fun R hR =>
    intervalIntegral.intervalIntegral_pos_of_pos_on (hgwc.intervalIntegrable _ _)
      (fun x _ => gw_pos a x) hR
  -- the truncated inequality
  have hbound : ∀ R, 0 < R → F R - A R ^ 2 / M R ≤ (1 / (2 * a)) * Q := by
    intro R hR
    have hM0 := hMpos R hR
    set c := A R / M R with hc
    have hI1 : IntervalIntegrable (fun x => f x * gw a x) volume 0 R :=
      (hf.mul hgwc).intervalIntegrable _ _
    have hI2 : IntervalIntegrable (fun x => gw a x) volume 0 R := hgwc.intervalIntegrable _ _
    have hI3 : IntervalIntegrable (fun x => f x ^ 2 * gw a x) volume 0 R :=
      ((hf.pow 2).mul hgwc).intervalIntegrable _ _
    have hmean' : ∫ x in (0 : ℝ)..R, (f x - c) * gw a x = 0 := by
      have e : ∫ x in (0 : ℝ)..R, (f x - c) * gw a x =
          (∫ x in (0 : ℝ)..R, f x * gw a x) - c * ∫ x in (0 : ℝ)..R, gw a x := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hI1
          (hI2.const_mul _)]
        congr 1; ext x; ring
      rw [e]
      show A R - c * M R = 0
      rw [hc]; field_simp; ring
    have hB := gauss_poincare_half_interval ha hR.le (f := fun x => f x - c) (f' := f')
      (hf.sub continuous_const) (fun x hx => (hfd x hx.1).sub_const c)
      (hf'c.mono Icc_subset_Ici_self) hmean'
    have e2 : ∫ x in (0 : ℝ)..R, (f x - c) ^ 2 * gw a x = F R - A R ^ 2 / M R := by
      have e : ∫ x in (0 : ℝ)..R, (f x - c) ^ 2 * gw a x =
          (∫ x in (0 : ℝ)..R, f x ^ 2 * gw a x) - 2 * c * (∫ x in (0 : ℝ)..R, f x * gw a x) +
            c ^ 2 * ∫ x in (0 : ℝ)..R, gw a x := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_sub hI3 (hI1.const_mul _),
          ← intervalIntegral.integral_add (hI3.sub (hI1.const_mul _)) (hI2.const_mul _)]
        congr 1; ext x; ring
      rw [e]
      show F R - 2 * c * A R + c ^ 2 * M R = F R - A R ^ 2 / M R
      rw [hc]; field_simp; ring
    have e3 : ∫ x in (0 : ℝ)..R, f' x ^ 2 * gw a x ≤ Q := by
      rw [intervalIntegral.integral_of_le hR.le]
      exact setIntegral_mono_set hf'2 (ae_restrict_of_forall_mem measurableSet_Ioi
        fun x _ => mul_nonneg (sq_nonneg _) (gw_pos a x).le)
        (Eventually.of_forall fun x hx => Ioc_subset_Ioi_self hx)
    calc F R - A R ^ 2 / M R = ∫ x in (0 : ℝ)..R, (f x - c) ^ 2 * gw a x := e2.symm
      _ ≤ (1 / (2 * a)) * ∫ x in (0 : ℝ)..R, f' x ^ 2 * gw a x := hB
      _ ≤ (1 / (2 * a)) * Q := mul_le_mul_of_nonneg_left e3 (by positivity)
  -- pass to the limit `R → ∞`
  have hFlim : Tendsto F atTop (𝓝 (∫ x in Ioi 0, f x ^ 2 * gw a x)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hf2 tendsto_id
  have hAlim : Tendsto A atTop (𝓝 0) := by
    rw [← hmean]; exact intervalIntegral_tendsto_integral_Ioi 0 hfgI tendsto_id
  have hMlim : Tendsto M atTop (𝓝 (∫ x in Ioi 0, gw a x)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hgwI tendsto_id
  have hMinf : 0 < ∫ x in Ioi 0, gw a x := by
    have h1 : M 1 ≤ ∫ x in Ioi 0, gw a x := by
      show ∫ x in (0 : ℝ)..1, gw a x ≤ _
      rw [intervalIntegral.integral_of_le zero_le_one]
      exact setIntegral_mono_set hgwI (ae_restrict_of_forall_mem measurableSet_Ioi
        fun x _ => (gw_pos a x).le) (Eventually.of_forall fun x hx => Ioc_subset_Ioi_self hx)
    linarith [hMpos 1 one_pos]
  have hlim := hFlim.sub ((hAlim.pow 2).div hMlim hMinf.ne')
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero] at hlim
  exact le_of_tendsto hlim ((eventually_gt_atTop 0).mono fun R hR => hbound R hR)

/-! ### Lemma `fuelcommonv4:poincare` for functions -/

/-- Weighted Cauchy–Schwarz inequality on a set, for square-integrable functions. -/
lemma setIntegral_cs {s : Set ℝ} {φ ψ w : ℝ → ℝ} (hφc : Continuous φ) (hψc : Continuous ψ)
    (hwc : Continuous w) (hw0 : ∀ x, 0 ≤ w x)
    (hφ : IntegrableOn (fun x => φ x ^ 2 * w x) s) (hψ : IntegrableOn (fun x => ψ x ^ 2 * w x) s) :
    IntegrableOn (fun x => φ x * ψ x * w x) s ∧
      (∫ x in s, φ x * ψ x * w x) ^ 2 ≤ (∫ x in s, φ x ^ 2 * w x) * ∫ x in s, ψ x ^ 2 * w x := by
  have hφψ : IntegrableOn (fun x => φ x * ψ x * w x) s := by
    refine Integrable.mono' ((hφ.add hψ).div_const 2)
      ((hφc.mul hψc).mul hwc).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hw0 x)]
    show |φ x| * |ψ x| * w x ≤ (φ x ^ 2 * w x + ψ x ^ 2 * w x) / 2
    have h1 : 2 * (|φ x| * |ψ x|) ≤ φ x ^ 2 + ψ x ^ 2 := by
      nlinarith [sq_abs (φ x), sq_abs (ψ x), sq_nonneg (|φ x| - |ψ x|)]
    nlinarith [hw0 x]
  refine ⟨hφψ, sq_le_of_quadratic fun t => ?_⟩
  have h1 : 0 ≤ ∫ x in s, (φ x - t * ψ x) ^ 2 * w x :=
    integral_nonneg fun x => mul_nonneg (sq_nonneg _) (hw0 x)
  have e : ∫ x in s, (φ x - t * ψ x) ^ 2 * w x = (∫ x in s, ψ x ^ 2 * w x) * (t * t) +
      (-2 * ∫ x in s, φ x * ψ x * w x) * t + ∫ x in s, φ x ^ 2 * w x := by
    have e1 : (fun x => (φ x - t * ψ x) ^ 2 * w x) =
        fun x => φ x ^ 2 * w x - (2 * t) * (φ x * ψ x * w x) + (t * t) * (ψ x ^ 2 * w x) := by
      ext x; ring
    have i1 : IntegrableOn (fun x => φ x ^ 2 * w x - 2 * t * (φ x * ψ x * w x)) s :=
      hφ.sub (hφψ.const_mul _)
    have i2 : IntegrableOn (fun x => t * t * (ψ x ^ 2 * w x)) s := hψ.const_mul _
    have i3 : IntegrableOn (fun x => 2 * t * (φ x * ψ x * w x)) s := hφψ.const_mul _
    rw [e1, integral_add i1 i2, integral_sub hφ i3, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul]
    ring
  linarith

lemma integral_gw_pos {a : ℝ} (ha : 0 < a) : 0 < ∫ x in Ioi 0, gw a x := by
  have h1 : ∫ x in (0 : ℝ)..1, gw a x ≤ ∫ x in Ioi 0, gw a x := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_mono_set (integrableOn_gw ha) (ae_restrict_of_forall_mem measurableSet_Ioi
      fun x _ => (gw_pos a x).le) (Eventually.of_forall fun x hx => Ioc_subset_Ioi_self hx)
  have h2 : 0 < ∫ x in (0 : ℝ)..1, gw a x :=
    intervalIntegral.intervalIntegral_pos_of_pos_on ((continuous_gw a).intervalIntegrable _ _)
      (fun x _ => gw_pos a x) one_pos
  linarith

/-- **Lemma `fuelcommonv4:poincare` (constrained Gaussian Poincaré inequality).** Let
`m(x) = e^{-a x²/2}` with `a > 0`, `M_a = ∫₀^∞ m`, and `h ∈ L²(m)` with `∫₀^∞ h m ≠ 0`. If `u` is
`C¹` on `[0, ∞)` with `u, u' ∈ L²(m)` and `∫₀^∞ u h m = 0`, then
`∫₀^∞ u² m ≤ C_h/(2a) ∫₀^∞ u'² m`, where `C_h = M_a ∫₀^∞ h² m / (∫₀^∞ h m)²`. -/
theorem constrained_gauss_poincare {a : ℝ} (ha : 0 < a) {u u' h : ℝ → ℝ} (hu : Continuous u)
    (hud : ∀ x, 0 < x → HasDerivAt u (u' x) x) (hu'c : ContinuousOn u' (Ici 0))
    (hhc : Continuous h)
    (hu2 : IntegrableOn (fun x => u x ^ 2 * gw a x) (Ioi 0))
    (hu'2 : IntegrableOn (fun x => u' x ^ 2 * gw a x) (Ioi 0))
    (hh2 : IntegrableOn (fun x => h x ^ 2 * gw a x) (Ioi 0))
    (horth : ∫ x in Ioi 0, u x * h x * gw a x = 0)
    (hB : ∫ x in Ioi 0, h x * gw a x ≠ 0) :
    ∫ x in Ioi 0, u x ^ 2 * gw a x ≤
      ((∫ x in Ioi 0, gw a x) * (∫ x in Ioi 0, h x ^ 2 * gw a x) /
        (∫ x in Ioi 0, h x * gw a x) ^ 2) / (2 * a) * ∫ x in Ioi 0, u' x ^ 2 * gw a x := by
  set M := ∫ x in Ioi 0, gw a x with hMdef
  set A := ∫ x in Ioi 0, u x * gw a x with hAdef
  set B := ∫ x in Ioi 0, h x * gw a x with hBdef
  set U2 := ∫ x in Ioi 0, u x ^ 2 * gw a x with hU2
  set H2 := ∫ x in Ioi 0, h x ^ 2 * gw a x with hH2
  set Q := ∫ x in Ioi 0, u' x ^ 2 * gw a x with hQ
  have hgwI := integrableOn_gw ha
  have hgwc := continuous_gw a
  have hM : 0 < M := integral_gw_pos ha
  have huI := integrableOn_mul_gw ha hu hu2
  have hhI := integrableOn_mul_gw ha hhc hh2
  have huhI := (setIntegral_cs hu hhc hgwc (fun x => (gw_pos a x).le) hu2 hh2).1
  have hH20 : 0 ≤ H2 := integral_nonneg fun x => mul_nonneg (sq_nonneg _) (gw_pos a x).le
  set c := A / M with hc
  set β := B / M with hβ
  -- `v = u - c` has weighted mean zero
  have hv2 : IntegrableOn (fun x => (u x - c) ^ 2 * gw a x) (Ioi 0) := by
    have e : (fun x => (u x - c) ^ 2 * gw a x) =
        fun x => u x ^ 2 * gw a x - 2 * c * (u x * gw a x) + c ^ 2 * gw a x := by ext x; ring
    rw [e]; exact (hu2.sub (huI.const_mul _)).add (hgwI.const_mul _)
  have hk2 : IntegrableOn (fun x => (h x - β) ^ 2 * gw a x) (Ioi 0) := by
    have e : (fun x => (h x - β) ^ 2 * gw a x) =
        fun x => h x ^ 2 * gw a x - 2 * β * (h x * gw a x) + β ^ 2 * gw a x := by ext x; ring
    rw [e]; exact (hh2.sub (hhI.const_mul _)).add (hgwI.const_mul _)
  have hvmean : ∫ x in Ioi 0, (u x - c) * gw a x = 0 := by
    have e : (fun x => (u x - c) * gw a x) = fun x => u x * gw a x - c * gw a x := by ext x; ring
    have i1 : IntegrableOn (fun x => c * gw a x) (Ioi 0) := hgwI.const_mul _
    rw [e, integral_sub huI i1, MeasureTheory.integral_const_mul]
    show A - c * M = 0
    rw [hc]; field_simp; ring
  have hPv := gauss_poincare_halfline ha (f := fun x => u x - c) (f' := u')
    (hu.sub continuous_const) (fun x hx => (hud x hx).sub_const c) hu'c hv2 hu'2 hvmean
  have hV : ∫ x in Ioi 0, (u x - c) ^ 2 * gw a x = U2 - A ^ 2 / M := by
    have e : (fun x => (u x - c) ^ 2 * gw a x) =
        fun x => u x ^ 2 * gw a x - 2 * c * (u x * gw a x) + c ^ 2 * gw a x := by ext x; ring
    have i1 : IntegrableOn (fun x => u x ^ 2 * gw a x - 2 * c * (u x * gw a x)) (Ioi 0) :=
      hu2.sub (huI.const_mul _)
    have i2 : IntegrableOn (fun x => c ^ 2 * gw a x) (Ioi 0) := hgwI.const_mul _
    have i3 : IntegrableOn (fun x => 2 * c * (u x * gw a x)) (Ioi 0) := huI.const_mul _
    rw [e, integral_add i1 i2, integral_sub hu2 i3, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul]
    show U2 - 2 * c * A + c ^ 2 * M = U2 - A ^ 2 / M
    rw [hc]; field_simp; ring
  have hK : ∫ x in Ioi 0, (h x - β) ^ 2 * gw a x = H2 - B ^ 2 / M := by
    have e : (fun x => (h x - β) ^ 2 * gw a x) =
        fun x => h x ^ 2 * gw a x - 2 * β * (h x * gw a x) + β ^ 2 * gw a x := by ext x; ring
    have i1 : IntegrableOn (fun x => h x ^ 2 * gw a x - 2 * β * (h x * gw a x)) (Ioi 0) :=
      hh2.sub (hhI.const_mul _)
    have i2 : IntegrableOn (fun x => β ^ 2 * gw a x) (Ioi 0) := hgwI.const_mul _
    have i3 : IntegrableOn (fun x => 2 * β * (h x * gw a x)) (Ioi 0) := hhI.const_mul _
    rw [e, integral_add i1 i2, integral_sub hh2 i3, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul]
    show H2 - 2 * β * B + β ^ 2 * M = H2 - B ^ 2 / M
    rw [hβ]; field_simp; ring
  have hX : ∫ x in Ioi 0, (u x - c) * (h x - β) * gw a x = -(A * B / M) := by
    have e : (fun x => (u x - c) * (h x - β) * gw a x) = fun x =>
        u x * h x * gw a x - β * (u x * gw a x) - c * (h x * gw a x) + c * β * gw a x := by
      ext x; ring
    have i1 : IntegrableOn (fun x => u x * h x * gw a x - β * (u x * gw a x) -
        c * (h x * gw a x)) (Ioi 0) := (huhI.sub (huI.const_mul _)).sub (hhI.const_mul _)
    have i2 : IntegrableOn (fun x => c * β * gw a x) (Ioi 0) := hgwI.const_mul _
    have i3 : IntegrableOn (fun x => u x * h x * gw a x - β * (u x * gw a x)) (Ioi 0) :=
      huhI.sub (huI.const_mul _)
    have i4 : IntegrableOn (fun x => c * (h x * gw a x)) (Ioi 0) := hhI.const_mul _
    have i5 : IntegrableOn (fun x => β * (u x * gw a x)) (Ioi 0) := huI.const_mul _
    rw [e, integral_add i1 i2, integral_sub i3 i4, integral_sub huhI i5,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, horth]
    show 0 - β * A - c * B + c * β * M = -(A * B / M)
    rw [hc, hβ]; field_simp; ring
  obtain ⟨-, hcs⟩ := setIntegral_cs (φ := fun x => u x - c) (ψ := fun x => h x - β)
    (hu.sub continuous_const) (hhc.sub continuous_const) hgwc (fun x => (gw_pos a x).le) hv2 hk2
  rw [hX, hV, hK] at hcs
  -- algebra
  have hV0 : 0 ≤ U2 - A ^ 2 / M := by
    rw [← hV]; exact integral_nonneg fun x => mul_nonneg (sq_nonneg _) (gw_pos a x).le
  have hPv' : U2 - A ^ 2 / M ≤ Q / (2 * a) := by
    have := hPv
    rw [hV] at this
    calc U2 - A ^ 2 / M ≤ 1 / (2 * a) * Q := this
      _ = Q / (2 * a) := by ring
  have hB2 : 0 < B ^ 2 := by positivity
  have hkey : U2 * B ^ 2 ≤ M * H2 * (U2 - A ^ 2 / M) := by
    have h1 : (A * B / M) ^ 2 ≤ (U2 - A ^ 2 / M) * (H2 - B ^ 2 / M) := by
      have := hcs; rwa [neg_sq] at this
    have e1 : M * H2 * (U2 - A ^ 2 / M) - U2 * B ^ 2 =
        M * ((U2 - A ^ 2 / M) * (H2 - B ^ 2 / M) - (A * B / M) ^ 2) := by
      field_simp; ring
    have h2 : 0 ≤ M * ((U2 - A ^ 2 / M) * (H2 - B ^ 2 / M) - (A * B / M) ^ 2) :=
      mul_nonneg hM.le (by linarith)
    linarith
  have hfin : U2 * B ^ 2 ≤ M * H2 * (Q / (2 * a)) :=
    hkey.trans (mul_le_mul_of_nonneg_left hPv' (mul_nonneg hM.le hH20))
  have e2 : M * H2 / B ^ 2 / (2 * a) * Q = M * H2 * (Q / (2 * a)) / B ^ 2 := by
    field_simp
  rw [e2, le_div_iff₀ hB2]
  exact hfin

end ThermoBlowup
