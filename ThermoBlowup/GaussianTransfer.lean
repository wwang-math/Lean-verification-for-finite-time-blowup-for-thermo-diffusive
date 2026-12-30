/-
# Gaussian transfer for functions with physical envelopes (Lemma `mixedsourcev4:gaussian`)

> **Lemma `mixedsourcev4:gaussian`.** Fix `R ≥ 1`, `α, B, q₀ ≥ 0` and a polynomial `N₀`.
> Assume `|a_s - a_t| ≤ 1`, `R^{-1} ≤ P_s/P_t ≤ R`, and that the physical function `g_t` satisfies
> `‖g_t‖_{X_t²} ≤ N₀(a_t) P_t^{-α}` and `|g_t(x)| ≤ N₀(a_t) P_t^B (1+x)^{q₀}` (`x ≥ 0`). Then for
> every fixed `q ≥ 0`, `‖(1+x)^q g_t‖_{X_s²} ≤ N_q(a_s) P_s^{-α}`. More precisely, for each fixed
> `A > 0` there is a fixed physical radius `R₀ ≥ 3`, depending only on `A, B, q, q₀`, such that
> `‖1_{x ≥ R₀} (1+x)^q g_t‖_{X_s²} ≤ N_A(a_s) P_s^{-A}`. All constants are uniform for pairs
> satisfying the nearness conditions. No spatial or parameter derivative of `g_t` is assumed.

Here `X_j = L²(m_j dx)` on `(0, ∞)` with `m_j = e^{-a_j x²/2}` (`gw a_j`). The polynomial `N₀` is
taken in the form `N₀(a) = K₀(1+a)^{m₀}` (every polynomial is bounded by one of these for
`a ≥ 0`), and the scale relation `P_j ≍ √a_j e^{a_j/2}` enters only through the upper bound
`P_s ≤ c_P √a_s e^{a_s/2}`. The statement is for one scalar component; a vector function is
handled componentwise. Norms are squared, so the conclusions read
`‖1_{x > R₀}(1+x)^q g‖²_{X_s} ≤ C (1+a_s)^m P_s^{-2A}` and
`‖(1+x)^q g‖²_{X_s} ≤ C (1+a_s)^m P_s^{-2α}`. The radius is explicit,
`R₀ = √(2B + 2A) + 3`, and depends only on `A` and `B`.

The proof is the paper's. On `[0, R₀]` the weight ratio is at most `e^{R₀²/2}`. On `[R₀, ∞)` the
envelope and the Gaussian tail give `N(a_s) P_s^{2B} e^{-(a_s-1)R₀²/2}`, and
`e^{-a_s R₀²/2} ≤ (c_P √a_s)^{R₀²} P_s^{-R₀²}`; finally `R₀² ≥ 2B + 2A`. The tail estimate uses
only the envelope bound.
-/
import ThermoBlowup.GaussPoincare
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

open Real Set Filter MeasureTheory

namespace ThermoBlowup

lemma rpow_sq_eq {x : ℝ} (hx : 0 ≤ x) (y : ℝ) : (x ^ y) ^ 2 = x ^ (2 * y) := by
  rw [← rpow_natCast, ← rpow_mul hx]; congr 1; push_cast; ring

lemma gw_one_eq (x : ℝ) : gw 1 x = exp (-(1 / 2) * x ^ 2) := by
  unfold gw; congr 1; ring

/-- On `[-R₀, R₀]`: `m_s ≤ e^{R₀²/2} m_t` when `a_s ≥ a_t - 1`. -/
lemma gw_ratio_le {as at' x R₀ : ℝ} (has : at' - 1 ≤ as) (hx : |x| ≤ R₀) :
    gw as x ≤ exp (R₀ ^ 2 / 2) * gw at' x := by
  unfold gw
  rw [← exp_add]
  apply exp_le_exp.mpr
  have hx2 : x ^ 2 ≤ R₀ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg x) hx 2
  have h0 := mul_nonneg (sub_nonneg.mpr has) (sq_nonneg x)
  nlinarith

/-- On `[R₀, ∞)`: `m_a ≤ e^{-(a-1)R₀²/2} m_1` for `a ≥ 1`. -/
lemma gw_tail_le {a x R₀ : ℝ} (ha : 1 ≤ a) (hR₀ : 0 ≤ R₀) (hx : R₀ ≤ x) :
    gw a x ≤ exp (-((a - 1) * R₀ ^ 2) / 2) * gw 1 x := by
  unfold gw
  rw [← exp_add]
  apply exp_le_exp.mpr
  have hx2 : R₀ ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hR₀ hx 2
  have h0 := mul_le_mul_of_nonneg_left hx2 (sub_nonneg.mpr ha)
  nlinarith

/-- `(1+x)^r e^{-x²/2}` is integrable on `(0, ∞)` for `r ≥ 0`. -/
lemma integrableOn_poly_gw {r : ℝ} (hr : 0 ≤ r) :
    IntegrableOn (fun x : ℝ => (1 + x) ^ r * gw 1 x) (Ioi 0) := by
  have h1 : Integrable (fun x : ℝ => exp (-(1 / 2) * x ^ 2)) :=
    integrable_exp_neg_mul_sq (by norm_num)
  have h2 : Integrable (fun x : ℝ => x ^ r * exp (-(1 / 2) * x ^ 2)) :=
    integrable_rpow_mul_exp_neg_mul_sq (by norm_num) (by linarith)
  have hsum : Integrable (fun x : ℝ => 2 ^ r * (exp (-(1 / 2) * x ^ 2) +
      x ^ r * exp (-(1 / 2) * x ^ 2))) := (h1.add h2).const_mul (2 ^ r)
  have hgm : Measurable (gw 1) := (continuous_gw 1).measurable
  refine Integrable.mono' hsum.integrableOn (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 < x := hx
  rw [Real.norm_of_nonneg (mul_nonneg (rpow_nonneg (by linarith) _) (gw_pos 1 x).le), gw_one_eq]
  have he := exp_pos (-(1 / 2) * x ^ 2)
  have key : (1 + x) ^ r ≤ 2 ^ r * (1 + x ^ r) := by
    have hxr : 0 ≤ x ^ r := rpow_nonneg hx0.le r
    have h2r : 0 ≤ (2 : ℝ) ^ r := rpow_nonneg (by norm_num) r
    rcases le_total x 1 with h | h
    · calc (1 + x) ^ r ≤ 2 ^ r := rpow_le_rpow (by linarith) (by linarith) hr
        _ ≤ 2 ^ r * (1 + x ^ r) := by nlinarith
    · calc (1 + x) ^ r ≤ (2 * x) ^ r := rpow_le_rpow (by linarith) (by linarith) hr
        _ = 2 ^ r * x ^ r := mul_rpow (by norm_num) hx0.le
        _ ≤ 2 ^ r * (1 + x ^ r) := by nlinarith
  calc (1 + x) ^ r * exp (-(1 / 2) * x ^ 2)
      ≤ 2 ^ r * (1 + x ^ r) * exp (-(1 / 2) * x ^ 2) := mul_le_mul_of_nonneg_right key he.le
    _ = 2 ^ r * (exp (-(1 / 2) * x ^ 2) + x ^ r * exp (-(1 / 2) * x ^ 2)) := by ring

/-- The scale relation turns the Gaussian factor into a power of `P_s`:
`e^{-(a_s-1)ρ/2} ≤ e^{ρ/2} (c_P √a_s)^ρ P_s^{-ρ}` when `P_s ≤ c_P √a_s e^{a_s/2}`. -/
lemma exp_le_scale {as Ps cP ρ : ℝ} (has : 1 ≤ as) (hPs : 0 < Ps) (hcP : 0 < cP) (hρ : 0 ≤ ρ)
    (hscale : Ps ≤ cP * √as * exp (as / 2)) :
    exp (-((as - 1) * ρ) / 2) ≤ exp (ρ / 2) * ((cP * √as) ^ ρ * Ps ^ (-ρ)) := by
  have hsa : 0 < √as := sqrt_pos.mpr (by linarith)
  have hc : 0 < cP * √as := mul_pos hcP hsa
  have h1 : exp (-((as - 1) * ρ) / 2) = exp (ρ / 2) * exp (as / 2) ^ (-ρ) := by
    rw [← exp_mul, ← exp_add]; congr 1; ring
  have h2 : Ps / (cP * √as) ≤ exp (as / 2) := by
    rw [div_le_iff₀ hc]; linarith
  have h3 : exp (as / 2) ^ (-ρ) ≤ (Ps / (cP * √as)) ^ (-ρ) :=
    rpow_le_rpow_of_nonpos (div_pos hPs hc) h2 (by linarith)
  have h4 : (Ps / (cP * √as)) ^ (-ρ) = (cP * √as) ^ ρ * Ps ^ (-ρ) := by
    rw [div_rpow hPs.le hc.le, rpow_neg hc.le, div_inv_eq_mul, mul_comm]
  rw [h1]
  exact mul_le_mul_of_nonneg_left (h3.trans h4.le) (exp_pos _).le

/-- Polynomial weights at nearby parameters: `N₀(a_t)² ≤ (K₀2^{m₀})² (1+a_s)^{2m₀}`. -/
lemma poly_shift {K₀ m₀ as at' : ℝ} (hK₀ : 0 ≤ K₀) (hm₀ : 0 ≤ m₀) (has : 0 ≤ as)
    (hdiff : |as - at'| ≤ 1) :
    0 ≤ K₀ * (1 + at') ^ m₀ ∧
      (K₀ * (1 + at') ^ m₀) ^ 2 ≤ (K₀ * 2 ^ m₀) ^ 2 * (1 + as) ^ (2 * m₀) := by
  have hat0 : 0 ≤ 1 + at' := by have := (abs_le.mp hdiff).2; linarith
  have hK0 : 0 ≤ K₀ * (1 + at') ^ m₀ := mul_nonneg hK₀ (rpow_nonneg hat0 _)
  refine ⟨hK0, ?_⟩
  have h1 : 1 + at' ≤ 2 * (1 + as) := by have := (abs_le.mp hdiff).1; linarith
  have h2 : (1 + at') ^ m₀ ≤ (2 * (1 + as)) ^ m₀ := rpow_le_rpow hat0 h1 hm₀
  rw [mul_rpow (by norm_num) (by linarith)] at h2
  have hKK : K₀ * (1 + at') ^ m₀ ≤ K₀ * 2 ^ m₀ * (1 + as) ^ m₀ := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 hK₀
  calc (K₀ * (1 + at') ^ m₀) ^ 2 ≤ (K₀ * 2 ^ m₀ * (1 + as) ^ m₀) ^ 2 :=
        pow_le_pow_left₀ hK0 hKK 2
    _ = (K₀ * 2 ^ m₀) ^ 2 * (1 + as) ^ (2 * m₀) := by
        rw [mul_pow, rpow_sq_eq (by linarith)]

/-- The explicit physical radius `R₀ = √(2B + 2A) + 3`. -/
noncomputable def transferRadius (B A : ℝ) : ℝ := √(2 * B + 2 * A) + 3

lemma three_le_transferRadius (B A : ℝ) : 3 ≤ transferRadius B A := by
  unfold transferRadius; have := sqrt_nonneg (2 * B + 2 * A); linarith

lemma transferRadius_sq {B A : ℝ} (h : 0 ≤ 2 * B + 2 * A) :
    2 * B + 2 * A ≤ transferRadius B A ^ 2 := by
  unfold transferRadius
  have h1 := sq_sqrt h
  have h2 := sqrt_nonneg (2 * B + 2 * A)
  nlinarith

/-- **Lemma `mixedsourcev4:gaussian`, physical tail** (squared norms, one component). Fix `R ≥ 1`,
`B, q₀, q, A ≥ 0`, `c_P > 0` and `N₀(a) = K₀(1+a)^{m₀}`, and let `R₀ = √(2B + 2A) + 3`. There
are `C, m ≥ 0` such that for every pair with `a_s ≥ 1`, `|a_s - a_t| ≤ 1`, `P_t/P_s ≤ R`,
`1 ≤ P_s ≤ c_P √a_s e^{a_s/2}`, and every measurable `g` with
`|g(x)| ≤ N₀(a_t) P_t^B (1+x)^{q₀}` (`x ≥ 0`), the function `1_{x > R₀}(1+x)^q g` lies in `X_s`
and `‖1_{x > R₀}(1+x)^q g‖²_{X_s} ≤ C(1+a_s)^m P_s^{-2A}`. Only the envelope bound is used. -/
theorem gaussian_transfer_tail {R B q₀ q A cP K₀ m₀ : ℝ} (hR : 1 ≤ R) (hB : 0 ≤ B)
    (hq₀ : 0 ≤ q₀) (hq : 0 ≤ q) (hA : 0 ≤ A) (hcP : 0 < cP) (hK₀ : 0 ≤ K₀) (hm₀ : 0 ≤ m₀) :
    ∃ C m : ℝ, 0 ≤ C ∧ 0 ≤ m ∧
      ∀ {as at' Ps Pt : ℝ} {g : ℝ → ℝ}, 1 ≤ as → |as - at'| ≤ 1 → 1 ≤ Ps → 0 < Pt →
        Pt / Ps ≤ R → Ps ≤ cP * √as * exp (as / 2) → Measurable g →
        (∀ x, 0 ≤ x → |g x| ≤ K₀ * (1 + at') ^ m₀ * Pt ^ B * (1 + x) ^ q₀) →
        IntegrableOn (fun x => (1 + x) ^ (2 * q) * g x ^ 2 * gw as x)
            (Ioi (transferRadius B A)) ∧
          ∫ x in Ioi (transferRadius B A), (1 + x) ^ (2 * q) * g x ^ 2 * gw as x ≤
            C * (1 + as) ^ m * Ps ^ (-(2 * A)) := by
  have hR₀3 : 3 ≤ transferRadius B A := three_le_transferRadius B A
  have hR₀2 : 2 * B + 2 * A ≤ transferRadius B A ^ 2 := transferRadius_sq (by linarith)
  set R₀ := transferRadius B A with hR₀
  set ρ := R₀ ^ 2 with hρ
  have hρ0 : 0 ≤ ρ := sq_nonneg _
  have hMi : IntegrableOn (fun x : ℝ => (1 + x) ^ (2 * (q + q₀)) * gw 1 x) (Ioi 0) :=
    integrableOn_poly_gw (by linarith)
  set M := ∫ x in Ioi 0, (1 + x) ^ (2 * (q + q₀)) * gw 1 x with hM
  have hM0 : 0 ≤ M := setIntegral_nonneg measurableSet_Ioi fun x hx => by
    have h1x : 0 < 1 + x := by have : (0 : ℝ) < x := hx; linarith
    exact mul_nonneg (rpow_nonneg h1x.le _) (gw_pos 1 x).le
  set K₁ := K₀ * 2 ^ m₀ with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hR0 : 0 < R := by linarith
  refine ⟨K₁ ^ 2 * R ^ (2 * B) * exp (ρ / 2) * M * cP ^ ρ, 2 * m₀ + ρ / 2, by positivity,
    by positivity, ?_⟩
  intro as at' Ps Pt g has hdiff hPs hPt hn2 hscale hg henv
  have hPs0 : 0 < Ps := by linarith
  have has0 : 0 < as := by linarith
  have h1as : 0 < 1 + as := by linarith
  obtain ⟨hK0, hKK2⟩ := poly_shift hK₀ hm₀ has0.le hdiff
  set K := K₀ * (1 + at') ^ m₀ with hK
  have hPtPs : Pt ≤ R * Ps := (div_le_iff₀ hPs0).mp hn2
  have hPt2B : Pt ^ (2 * B) ≤ R ^ (2 * B) * Ps ^ (2 * B) := by
    rw [← mul_rpow hR0.le hPs0.le]
    exact rpow_le_rpow hPt.le hPtPs (by linarith)
  have hexp := exp_le_scale has hPs0 hcP hρ0 hscale
  have hsqa : (cP * √as) ^ ρ ≤ cP ^ ρ * (1 + as) ^ (ρ / 2) := by
    rw [mul_rpow hcP.le (sqrt_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (rpow_nonneg hcP.le _)
    rw [sqrt_eq_rpow, ← rpow_mul has0.le, show 1 / 2 * ρ = ρ / 2 by ring]
    exact rpow_le_rpow has0.le (by linarith) (by linarith)
  set E := exp (-((as - 1) * ρ) / 2) with hEdef
  have hE0 : 0 ≤ E := (exp_pos _).le
  have hE : E ≤ exp (ρ / 2) * (cP ^ ρ * (1 + as) ^ (ρ / 2) * Ps ^ (-ρ)) := by
    refine hexp.trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
    exact mul_le_mul_of_nonneg_right hsqa (rpow_nonneg hPs0.le _)
  -- the pointwise tail bound
  have hpt : ∀ x : ℝ, R₀ < x → (1 + x) ^ (2 * q) * g x ^ 2 * gw as x ≤
      K ^ 2 * Pt ^ (2 * B) * E * ((1 + x) ^ (2 * (q + q₀)) * gw 1 x) := by
    intro x hx
    have hx0 : 0 ≤ x := by linarith
    have h1x : 0 < 1 + x := by linarith
    have hg2 : g x ^ 2 ≤ K ^ 2 * Pt ^ (2 * B) * (1 + x) ^ (2 * q₀) := by
      have h := pow_le_pow_left₀ (abs_nonneg _) (henv x hx0) 2
      rw [sq_abs, mul_pow, mul_pow, rpow_sq_eq hPt.le, rpow_sq_eq h1x.le] at h
      exact h
    have hgw : gw as x ≤ E * gw 1 x := gw_tail_le has (by linarith) hx.le
    have hq1 : 0 ≤ (1 + x) ^ (2 * q) := rpow_nonneg h1x.le _
    have hcomb : (1 + x) ^ (2 * q) * (1 + x) ^ (2 * q₀) = (1 + x) ^ (2 * (q + q₀)) := by
      rw [← rpow_add h1x]; congr 1; ring
    calc (1 + x) ^ (2 * q) * g x ^ 2 * gw as x
        ≤ (1 + x) ^ (2 * q) * (K ^ 2 * Pt ^ (2 * B) * (1 + x) ^ (2 * q₀)) * (E * gw 1 x) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hg2 hq1) hgw (gw_pos as x).le
            (mul_nonneg hq1 (mul_nonneg (mul_nonneg (sq_nonneg K) (rpow_nonneg hPt.le _))
              (rpow_nonneg h1x.le _)))
      _ = K ^ 2 * Pt ^ (2 * B) * E * ((1 + x) ^ (2 * q) * (1 + x) ^ (2 * q₀) * gw 1 x) := by
          ring
      _ = _ := by rw [hcomb]
  have hgm : Measurable (gw as) := (continuous_gw as).measurable
  have hfm : Measurable fun x : ℝ => (1 + x) ^ (2 * q) * g x ^ 2 * gw as x := by fun_prop
  have hdomI : IntegrableOn (fun x : ℝ => K ^ 2 * Pt ^ (2 * B) * E *
      ((1 + x) ^ (2 * (q + q₀)) * gw 1 x)) (Ioi R₀) :=
    Integrable.const_mul (hMi.mono_set (Ioi_subset_Ioi (by linarith))) _
  have hI : IntegrableOn (fun x : ℝ => (1 + x) ^ (2 * q) * g x ^ 2 * gw as x) (Ioi R₀) := by
    refine Integrable.mono' hdomI hfm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have h1x : 0 < 1 + x := by have : R₀ < x := hx; linarith
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (rpow_nonneg h1x.le _) (sq_nonneg _))
      (gw_pos as x).le)]
    exact hpt x hx
  refine ⟨hI, ?_⟩
  have hint1 : ∫ x in Ioi R₀, (1 + x) ^ (2 * q) * g x ^ 2 * gw as x ≤
      ∫ x in Ioi R₀, K ^ 2 * Pt ^ (2 * B) * E * ((1 + x) ^ (2 * (q + q₀)) * gw 1 x) :=
    setIntegral_mono_on hI hdomI measurableSet_Ioi fun x hx => hpt x hx
  have hint2 : ∫ x in Ioi R₀, (1 + x) ^ (2 * (q + q₀)) * gw 1 x ≤ M := by
    refine setIntegral_mono_set hMi ?_ (ae_of_all _ (Ioi_subset_Ioi (by linarith)))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have h1x : 0 < 1 + x := by have : (0 : ℝ) < x := hx; linarith
    exact mul_nonneg (rpow_nonneg h1x.le _) (gw_pos 1 x).le
  rw [integral_const_mul] at hint1
  have hstep : K ^ 2 * Pt ^ (2 * B) * E * M ≤
      K₁ ^ 2 * (1 + as) ^ (2 * m₀) * (R ^ (2 * B) * Ps ^ (2 * B)) *
        (exp (ρ / 2) * (cP ^ ρ * (1 + as) ^ (ρ / 2) * Ps ^ (-ρ))) * M := by
    apply mul_le_mul_of_nonneg_right _ hM0
    apply mul_le_mul _ hE hE0 (by positivity)
    exact mul_le_mul hKK2 hPt2B (rpow_nonneg hPt.le _) (by positivity)
  have heq : K₁ ^ 2 * (1 + as) ^ (2 * m₀) * (R ^ (2 * B) * Ps ^ (2 * B)) *
        (exp (ρ / 2) * (cP ^ ρ * (1 + as) ^ (ρ / 2) * Ps ^ (-ρ))) * M =
      K₁ ^ 2 * R ^ (2 * B) * exp (ρ / 2) * M * cP ^ ρ * (1 + as) ^ (2 * m₀ + ρ / 2) *
        Ps ^ (2 * B + -ρ) := by
    rw [rpow_add h1as, rpow_add hPs0]; ring
  have hfin : Ps ^ (2 * B + -ρ) ≤ Ps ^ (-(2 * A)) :=
    rpow_le_rpow_of_exponent_le hPs (by linarith)
  calc ∫ x in Ioi R₀, (1 + x) ^ (2 * q) * g x ^ 2 * gw as x
      ≤ K ^ 2 * Pt ^ (2 * B) * E * M :=
        hint1.trans (mul_le_mul_of_nonneg_left hint2 (by positivity))
    _ ≤ _ := hstep
    _ = _ := heq
    _ ≤ _ := mul_le_mul_of_nonneg_left hfin (by positivity)

/-- **Lemma `mixedsourcev4:gaussian`** (squared norms, one component). Fix `R ≥ 1`,
`α, B, q₀, q ≥ 0`, `c_P > 0` and `N₀(a) = K₀(1+a)^{m₀}`. There are `C, m ≥ 0` such that for every
pair with `a_s ≥ 1`, `|a_s - a_t| ≤ 1`, `R^{-1} ≤ P_s/P_t ≤ R`,
`1 ≤ P_s ≤ c_P √a_s e^{a_s/2}`, and every measurable `g ∈ X_t` with
`‖g‖²_{X_t} ≤ (N₀(a_t) P_t^{-α})²` and `|g(x)| ≤ N₀(a_t) P_t^B (1+x)^{q₀}` (`x ≥ 0`), the function
`(1+x)^q g` lies in `X_s` and `‖(1+x)^q g‖²_{X_s} ≤ C(1+a_s)^m P_s^{-2α}`. -/
theorem gaussian_transfer {R α B q₀ q cP K₀ m₀ : ℝ} (hR : 1 ≤ R) (hα : 0 ≤ α) (hB : 0 ≤ B)
    (hq₀ : 0 ≤ q₀) (hq : 0 ≤ q) (hcP : 0 < cP) (hK₀ : 0 ≤ K₀) (hm₀ : 0 ≤ m₀) :
    ∃ C m : ℝ, 0 ≤ C ∧ 0 ≤ m ∧
      ∀ {as at' Ps Pt : ℝ} {g : ℝ → ℝ}, 1 ≤ as → |as - at'| ≤ 1 → 1 ≤ Ps → 0 < Pt →
        Ps / Pt ≤ R → Pt / Ps ≤ R → Ps ≤ cP * √as * exp (as / 2) → Measurable g →
        IntegrableOn (fun x => g x ^ 2 * gw at' x) (Ioi 0) →
        ∫ x in Ioi 0, g x ^ 2 * gw at' x ≤ (K₀ * (1 + at') ^ m₀ * Pt ^ (-α)) ^ 2 →
        (∀ x, 0 ≤ x → |g x| ≤ K₀ * (1 + at') ^ m₀ * Pt ^ B * (1 + x) ^ q₀) →
        IntegrableOn (fun x => (1 + x) ^ (2 * q) * g x ^ 2 * gw as x) (Ioi 0) ∧
          ∫ x in Ioi 0, (1 + x) ^ (2 * q) * g x ^ 2 * gw as x ≤
            C * (1 + as) ^ m * Ps ^ (-(2 * α)) := by
  obtain ⟨Ct, mt, hCt, hmt, htail⟩ := gaussian_transfer_tail hR hB hq₀ hq hα hcP hK₀ hm₀
  have hR₀3 : 3 ≤ transferRadius B α := three_le_transferRadius B α
  set R₀ := transferRadius B α with hR₀
  have hR₀0 : 0 < R₀ := by linarith
  set ρ := R₀ ^ 2 with hρ
  set K₁ := K₀ * 2 ^ m₀ with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hR0 : 0 < R := by linarith
  set Cc := (1 + R₀) ^ (2 * q) * exp (ρ / 2) * K₁ ^ 2 * R ^ (2 * α) with hCc
  have hCc0 : 0 ≤ Cc := by positivity
  refine ⟨Ct + Cc, max mt (2 * m₀), by positivity, le_max_of_le_left hmt, ?_⟩
  intro as at' Ps Pt g has hdiff hPs hPt hn1 hn2 hscale hg hgi hgt henv
  obtain ⟨hIt, hIntt⟩ := htail has hdiff hPs hPt hn2 hscale hg henv
  have hPs0 : 0 < Ps := by linarith
  have h1as : 0 < 1 + as := by linarith
  have hat1 : at' - 1 ≤ as := by have := (abs_le.mp hdiff).1; linarith
  obtain ⟨hK0, hKK2⟩ := poly_shift hK₀ hm₀ (by linarith) hdiff
  set K := K₀ * (1 + at') ^ m₀ with hK
  -- the compact part
  have hcpt : ∀ x ∈ Ioc (0 : ℝ) R₀, (1 + x) ^ (2 * q) * g x ^ 2 * gw as x ≤
      (1 + R₀) ^ (2 * q) * exp (ρ / 2) * (g x ^ 2 * gw at' x) := by
    intro x hx
    have h1x : 0 < 1 + x := by linarith [hx.1]
    have h1 : (1 + x) ^ (2 * q) ≤ (1 + R₀) ^ (2 * q) :=
      rpow_le_rpow h1x.le (by linarith [hx.2]) (by linarith)
    have h2 : gw as x ≤ exp (ρ / 2) * gw at' x :=
      gw_ratio_le hat1 (by rw [abs_of_pos hx.1]; exact hx.2)
    calc (1 + x) ^ (2 * q) * g x ^ 2 * gw as x
        ≤ (1 + R₀) ^ (2 * q) * g x ^ 2 * (exp (ρ / 2) * gw at' x) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)) h2 (gw_pos _ _).le
            (mul_nonneg (rpow_nonneg (by linarith) _) (sq_nonneg _))
      _ = _ := by ring
  have hgm : Measurable (gw as) := (continuous_gw as).measurable
  have hfm : Measurable fun x : ℝ => (1 + x) ^ (2 * q) * g x ^ 2 * gw as x := by fun_prop
  have hdomc : IntegrableOn (fun x : ℝ => (1 + R₀) ^ (2 * q) * exp (ρ / 2) *
      (g x ^ 2 * gw at' x)) (Ioc 0 R₀) :=
    Integrable.const_mul (hgi.mono_set Ioc_subset_Ioi_self) _
  have hIc : IntegrableOn (fun x : ℝ => (1 + x) ^ (2 * q) * g x ^ 2 * gw as x) (Ioc 0 R₀) := by
    refine Integrable.mono' hdomc hfm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have h1x : 0 < 1 + x := by linarith [hx.1]
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (rpow_nonneg h1x.le _) (sq_nonneg _))
      (gw_pos as x).le)]
    exact hcpt x hx
  have hsplit : Ioc (0 : ℝ) R₀ ∪ Ioi R₀ = Ioi 0 := Ioc_union_Ioi_eq_Ioi hR₀0.le
  refine ⟨by rw [← hsplit]; exact hIc.union hIt, ?_⟩
  rw [← hsplit, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hIc hIt]
  -- the L² hypothesis at the nearby parameter
  have hPsPt : Ps / R ≤ Pt := by
    rw [div_le_iff₀ hR0]; have := (div_le_iff₀ hPt).mp hn1; linarith
  have hPtα : Pt ^ (-α) ≤ R ^ α * Ps ^ (-α) := by
    have h1 : Pt ^ (-α) ≤ (Ps / R) ^ (-α) :=
      rpow_le_rpow_of_nonpos (div_pos hPs0 hR0) hPsPt (by linarith)
    rwa [div_rpow hPs0.le hR0.le, rpow_neg hR0.le (α), div_inv_eq_mul, mul_comm] at h1
  have hL2 : (K * Pt ^ (-α)) ^ 2 ≤ K₁ ^ 2 * (1 + as) ^ (2 * m₀) * R ^ (2 * α) *
      Ps ^ (-(2 * α)) := by
    have h1 : (Pt ^ (-α)) ^ 2 ≤ (R ^ α * Ps ^ (-α)) ^ 2 :=
      pow_le_pow_left₀ (rpow_nonneg hPt.le _) hPtα 2
    rw [mul_pow, rpow_sq_eq hR0.le, rpow_sq_eq hPs0.le, show 2 * -α = -(2 * α) by ring] at h1
    rw [mul_pow]
    calc K ^ 2 * (Pt ^ (-α)) ^ 2
        ≤ (K₁ ^ 2 * (1 + as) ^ (2 * m₀)) * (R ^ (2 * α) * Ps ^ (-(2 * α))) :=
          mul_le_mul hKK2 h1 (sq_nonneg _) (by positivity)
      _ = _ := by ring
  have hcomp : ∫ x in Ioc 0 R₀, (1 + x) ^ (2 * q) * g x ^ 2 * gw as x ≤
      Cc * (1 + as) ^ (2 * m₀) * Ps ^ (-(2 * α)) := by
    have h1 := setIntegral_mono_on hIc hdomc measurableSet_Ioc hcpt
    rw [integral_const_mul] at h1
    have h2 : ∫ x in Ioc 0 R₀, g x ^ 2 * gw at' x ≤ ∫ x in Ioi 0, g x ^ 2 * gw at' x :=
      setIntegral_mono_set hgi (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (gw_pos _ _).le)
        (ae_of_all _ Ioc_subset_Ioi_self)
    have hc0 : 0 ≤ (1 + R₀) ^ (2 * q) * exp (ρ / 2) := by positivity
    calc _ ≤ _ := h1
      _ ≤ (1 + R₀) ^ (2 * q) * exp (ρ / 2) *
            (K₁ ^ 2 * (1 + as) ^ (2 * m₀) * R ^ (2 * α) * Ps ^ (-(2 * α))) :=
          mul_le_mul_of_nonneg_left ((h2.trans hgt).trans hL2) hc0
      _ = _ := by rw [hCc]; ring
  have hpow1 : (1 + as) ^ (2 * m₀) ≤ (1 + as) ^ max mt (2 * m₀) :=
    rpow_le_rpow_of_exponent_le (by linarith) (le_max_right _ _)
  have hpow2 : (1 + as) ^ mt ≤ (1 + as) ^ max mt (2 * m₀) :=
    rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)
  have hPsα : 0 ≤ Ps ^ (-(2 * α)) := rpow_nonneg hPs0.le _
  calc _ ≤ Cc * (1 + as) ^ (2 * m₀) * Ps ^ (-(2 * α)) + Ct * (1 + as) ^ mt * Ps ^ (-(2 * α)) :=
        add_le_add hcomp hIntt
    _ ≤ Cc * (1 + as) ^ max mt (2 * m₀) * Ps ^ (-(2 * α)) +
          Ct * (1 + as) ^ max mt (2 * m₀) * Ps ^ (-(2 * α)) :=
        add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow1 hCc0) hPsα)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow2 hCt) hPsα)
    _ = (Ct + Cc) * (1 + as) ^ max mt (2 * m₀) * Ps ^ (-(2 * α)) := by ring

end ThermoBlowup
