/-
# The parameter derivative of the fuel value through its gradient

With `f(β, x) = βν + ∫_0^x f'(β, s)ds` and the uniform bounds of the parameter derivative of
`f'` on a ball, differentiation under the integral sign gives
`∂_βf(x) = ν + ∫_0^x ∂_βf'(s)ds`. Hence `ḟ` is differentiable in `x` with `∂_xḟ = β∂_βf'`
(the paper's `Dḟ = x∂_xḟ` is the parameter derivative of `Df`), and the cancellation
`f - ḟ = ∫_0^x (f' - β∂_βf')` of (H8) follows.
-/
import ThermoBlowup.H8Dot

open Real Set Filter Topology MeasureTheory Metric

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

/-- `f(0) = βν` at the matching zero. -/
lemma mZero_f0 (hF : ColdFamily K K') :
    ∃ β₁ : ℝ, ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, asmF K K' β ν (mZero K K' β ν) 0 = β * ν := by
  obtain ⟨βP, hP⟩ := assembled_profile hF
  obtain ⟨βU, hU⟩ := input_matching hF
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  refine ⟨max (max βP βU) βZ, fun β hβ ν hν => ?_⟩
  have h1 : βP ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have h2 : βU ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have h3 : βZ ≤ β := le_trans (le_max_right _ _) hβ
  obtain ⟨y', hy', hG', -, hf0, -⟩ := hP β h1 ν hν
  obtain ⟨huq, -, -, -⟩ := hU β h2 ν hν
  obtain ⟨hy, hy0⟩ := hZ β h3 ν hν
  have hyy : y' = mZero K K' β ν := huq.unique ⟨hy', hG'⟩ ⟨hy, hy0⟩
  rw [← hyy]
  exact hf0

set_option maxHeartbeats 16000000 in
/-- **Uniform bounds on a parameter ball** for the scalars and the reaction and fuel of the
profile and their parameter derivatives, on `[0, x]`. -/
theorem fam_ball (hF : ColdFamily K K') :
    ∃ β₁ > 0, ∀ β₀ ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ x, 0 ≤ x →
      ∃ Amax Rmax Fmax Mmax KA' KM' KR' KF' : ℝ, 0 ≤ Amax ∧ 0 ≤ Rmax ∧ 0 ≤ Fmax ∧ 0 ≤ Mmax ∧
        0 ≤ KA' ∧ 0 ≤ KM' ∧ 0 ≤ KR' ∧ 0 ≤ KF' ∧
        ∀ β ∈ ball β₀ (β₀ / 2),
          HasDerivAt (famA K K' ν) (deriv (famA K K' ν) β) β ∧ 0 ≤ famA K K' ν β ∧
          famA K K' ν β ≤ Amax ∧ |deriv (famA K K' ν) β| ≤ KA' ∧
          HasDerivAt (famMu K K' ν) (deriv (famMu K K' ν) β) β ∧ 0 ≤ famMu K K' ν β ∧
          famMu K K' ν β ≤ Mmax ∧ |deriv (famMu K K' ν) β| ≤ KM' ∧
          (∀ t ∈ Icc 0 x, HasDerivAt (fun β => profR K K' ν β t)
              (deriv (fun β => profR K K' ν β t) β) β ∧
            0 ≤ profR K K' ν β t ∧ profR K K' ν β t ≤ Rmax ∧
            |deriv (fun β => profR K K' ν β t) β| ≤ KR') ∧
          (∀ t ∈ Icc 0 x, HasDerivAt (fun β => profF K K' ν β t)
              (deriv (fun β => profF K K' ν β t) β) β ∧
            0 ≤ profF K K' ν β t ∧ profF K K' ν β t ≤ Fmax ∧
            |deriv (fun β => profF K K' ν β t) β| ≤ KF') ∧
          ContinuousOn (profR K K' ν β) (Icc 0 x) ∧ ContinuousOn (profF K K' ν β) (Icc 0 x) := by
  obtain ⟨β₁, hβ₁, hP⟩ := fam_point hF
  refine ⟨2 * β₁, by positivity, fun β₀ hβ₀ ν hν x hx => ?_⟩
  have hβ₀0 : 0 < β₀ := by linarith
  have hδ : 0 < β₀ / 2 := by positivity
  have hν0 : 0 < ν := by linarith [hν.1]
  have hν2 : 1 / ν ≤ 2 := by rw [div_le_iff₀ hν0]; linarith [hν.1]
  have hball : ∀ β ∈ ball β₀ (β₀ / 2), β₁ ≤ β ∧ β₀ / 2 ≤ β ∧ β ≤ 2 * β₀ := by
    intro β hβ
    rw [mem_ball, Real.dist_eq, abs_lt] at hβ
    refine ⟨by linarith, by linarith, by linarith⟩
  set Amax := 3 * log (2 * β₀) with hAmax
  set Pmax := 4 * Amax * exp Amax with hPmax
  set Rmax := exp (2 * Amax) * (Pmax + 4 + 4 * x) with hRmax
  set Fmax := Pmax + 4 + 4 * x with hFmax
  set Mmax := 10 ^ 5 * Amax ^ 6 with hMmax
  set ζmax := 5 / 4 + Pmax * (1 + x) with hζmax
  have hC0 := innerC0_bounds
  have hU : ∀ β ∈ ball β₀ (β₀ / 2),
      HasDerivAt (famA K K' ν) (deriv (famA K K' ν) β) β ∧ 0 ≤ famA K K' ν β ∧
      famA K K' ν β ≤ Amax ∧ |deriv (famA K K' ν) β| ≤ 22 / (5 * β₀) ∧
      HasDerivAt (famMu K K' ν) (deriv (famMu K K' ν) β) β ∧ 0 ≤ famMu K K' ν β ∧
      famMu K K' ν β ≤ Mmax ∧ |deriv (famMu K K' ν) β| ≤ 10 * Mmax / β₀ ∧
      (∀ t ∈ Icc 0 x, HasDerivAt (fun β => profR K K' ν β t)
          (deriv (fun β => profR K K' ν β t) β) β ∧
        0 ≤ profR K K' ν β t ∧ profR K K' ν β t ≤ Rmax ∧
        |deriv (fun β => profR K K' ν β t) β| ≤ 20400 * (1 + ζmax) * Rmax / β₀) ∧
      (∀ t ∈ Icc 0 x, HasDerivAt (fun β => profF K K' ν β t)
          (deriv (fun β => profF K K' ν β t) β) β ∧
        0 ≤ profF K K' ν β t ∧ profF K K' ν β t ≤ Fmax ∧
        |deriv (fun β => profF K K' ν β t) β| ≤ 20000 * (1 + ζmax) * Fmax / β₀) ∧
      ContinuousOn (profR K K' ν β) (Icc 0 x) ∧ ContinuousOn (profF K K' ν β) (Icc 0 x) := by
    intro β hβ
    obtain ⟨hb1, hb2, hb3⟩ := hball β hβ
    obtain ⟨ha5, ha3, hA', hA1, hA2, hM', hM1, hM0, hMle, hRd, hFd, hfenv, hRb, hP0, hPle, hFc,
      hRc, -, -⟩ := hP β hb1 ν hν
    have hβ0 : 0 < β := by linarith
    have hAle : famA K K' ν β ≤ Amax := by
      have : log β ≤ log (2 * β₀) := Real.log_le_log hβ0 hb3
      rw [hAmax]; linarith
    have hA0 : 0 ≤ famA K K' ν β := by linarith
    have hPm : 4 * famA K K' ν β * exp (famA K K' ν β) ≤ Pmax := by
      rw [hPmax]
      apply mul_le_mul (by linarith) (exp_le_exp.mpr hAle) (exp_pos _).le (by linarith)
    have hPmx : 0 ≤ Pmax := le_trans hP0.le (hPle.trans hPm)
    have hA'b : |deriv (famA K K' ν) β| ≤ 22 / (5 * β₀) := by
      have hpos : 0 < deriv (famA K K' ν) β := by
        by_contra h; push Not at h
        have := mul_nonpos_of_nonneg_of_nonpos hβ0.le h; linarith
      rw [abs_of_pos hpos, le_div_iff₀ (by positivity)]
      have : β * deriv (famA K K' ν) β * 2 ≥ β₀ * deriv (famA K K' ν) β := by nlinarith
      nlinarith
    have hMm : famMu K K' ν β ≤ Mmax := by
      refine hMle.trans ?_
      rw [hMmax]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA0 hAle 6) (by norm_num)
    have hM'b : |deriv (famMu K K' ν) β| ≤ 10 * Mmax / β₀ := by
      rw [abs_mul, abs_of_pos hβ0] at hM1
      rw [le_div_iff₀ hβ₀0]
      have h2 : 0 ≤ |deriv (famMu K K' ν) β| := abs_nonneg _
      nlinarith
    have hζ : ∀ t ∈ Icc 0 x, |innerC0 + Pstar (famA K K' ν β) * (t - 1)| ≤ ζmax := by
      intro t ht
      have h1 : |t - 1| ≤ 1 + x := by
        rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
      calc |innerC0 + Pstar (famA K K' ν β) * (t - 1)|
          ≤ |innerC0| + |Pstar (famA K K' ν β) * (t - 1)| := abs_add_le _ _
        _ = |innerC0| + Pstar (famA K K' ν β) * |t - 1| := by
            rw [abs_mul, abs_of_pos hP0]
        _ ≤ 5 / 4 + Pmax * (1 + x) := by
            have h2 : |innerC0| ≤ 5 / 4 := abs_le.mpr ⟨by linarith [hC0.1], by linarith [hC0.2]⟩
            have h3 : Pstar (famA K K' ν β) * |t - 1| ≤ Pmax * (1 + x) :=
              mul_le_mul (hPle.trans hPm) h1 (abs_nonneg _) hPmx
            linarith
    have hζ0 : 0 ≤ 1 + ζmax := by
      have := hζ 0 ⟨le_rfl, hx⟩
      linarith [abs_nonneg (innerC0 + Pstar (famA K K' ν β) * (0 - 1))]
    refine ⟨hA', hA0, hAle, hA'b, hM', hM0.le, hMm, hM'b, fun t ht => ?_, fun t ht => ?_,
      hRc.mono Icc_subset_Ici_self, hFc.mono Icc_subset_Ici_self⟩
    · obtain ⟨hRd1, hRd2⟩ := hRd t ht.1
      obtain ⟨hR0, hR1⟩ := hRb t ht.1
      have hRm : profR K K' ν β t ≤ Rmax := by
        refine hR1.trans ?_
        rw [hRmax]
        have hPm0 : 0 ≤ 4 * famA K K' ν β * exp (famA K K' ν β) := by positivity
        apply mul_le_mul (exp_le_exp.mpr (by linarith)) _ (by linarith [ht.1]) (exp_pos _).le
        have : 4 * t ≤ 4 * x := by linarith [ht.2]
        linarith
      refine ⟨hRd1, hR0, hRm, ?_⟩
      have h1 : |β * deriv (fun β => profR K K' ν β t) β| ≤ 10200 * (1 + ζmax) * Rmax := by
        refine hRd2.trans ?_
        apply mul_le_mul (by linarith [hζ t ht]) hRm hR0 (by linarith)
      rw [abs_mul, abs_of_pos hβ0] at h1
      rw [le_div_iff₀ hβ₀0]
      have h2 : 0 ≤ |deriv (fun β => profR K K' ν β t) β| := abs_nonneg _
      nlinarith
    · obtain ⟨hFd1, hFd2⟩ := hFd t ht.1
      obtain ⟨hF0, hF1⟩ := hfenv t ht.1
      have hFm : profF K K' ν β t ≤ Fmax := by
        refine hF1.trans ?_
        rw [hFmax]
        have : 4 * t ≤ 4 * x := by linarith [ht.2]
        linarith
      refine ⟨hFd1, hF0.le, hFm, ?_⟩
      have h1 : |β * deriv (fun β => profF K K' ν β t) β| ≤ 10000 * (1 + ζmax) * Fmax := by
        refine hFd2.trans ?_
        apply mul_le_mul (by linarith [hζ t ht]) hFm hF0.le (by linarith)
      rw [abs_mul, abs_of_pos hβ0] at h1
      rw [le_div_iff₀ hβ₀0]
      have h2 : 0 ≤ |deriv (fun β => profF K K' ν β t) β| := abs_nonneg _
      nlinarith
  have hb0 := hU β₀ (mem_ball_self hδ)
  have hRmax0 : 0 ≤ Rmax := le_trans (hb0.2.2.2.2.2.2.2.2.1 0 ⟨le_rfl, hx⟩).2.1
    (hb0.2.2.2.2.2.2.2.2.1 0 ⟨le_rfl, hx⟩).2.2.1
  have hFmax0 : 0 ≤ Fmax := le_trans (hb0.2.2.2.2.2.2.2.2.2.1 0 ⟨le_rfl, hx⟩).2.1
    (hb0.2.2.2.2.2.2.2.2.2.1 0 ⟨le_rfl, hx⟩).2.2.1
  have hMmax0 : 0 ≤ Mmax := le_trans hb0.2.2.2.2.2.1 hb0.2.2.2.2.2.2.1
  have hAmax0 : 0 ≤ Amax := le_trans hb0.2.1 hb0.2.2.1
  have hKR : 0 ≤ 20400 * (1 + ζmax) * Rmax / β₀ :=
    le_trans (abs_nonneg _) ((hb0.2.2.2.2.2.2.2.2.1 0 ⟨le_rfl, hx⟩).2.2.2)
  have hKF : 0 ≤ 20000 * (1 + ζmax) * Fmax / β₀ :=
    le_trans (abs_nonneg _) ((hb0.2.2.2.2.2.2.2.2.2.1 0 ⟨le_rfl, hx⟩).2.2.2)
  exact ⟨Amax, Rmax, Fmax, Mmax, 22 / (5 * β₀), 10 * Mmax / β₀, 20400 * (1 + ζmax) * Rmax / β₀,
    20000 * (1 + ζmax) * Fmax / β₀, hAmax0, hRmax0, hFmax0, hMmax0, by positivity, by positivity,
    hKR, hKF, hU⟩

set_option maxHeartbeats 40000000 in
/-- **The parameter derivative of the fuel value through its gradient**:
`∂_βf(β₀, x) = ν + ∫_0^x ∂_βf'(β₀, s)ds`. -/
theorem fuel_value_param (hF : ColdFamily K K') :
    ∃ β₁ > 0, ∀ β₀ ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ x, 0 ≤ x →
      HasDerivAt (fun β => asmF K K' β ν (mZero K K' β ν) x)
        (ν + ∫ s in (0 : ℝ)..x, deriv (fun β => asmF' K K' β ν (mZero K K' β ν) s) β₀) β₀ := by
  obtain ⟨βb, hβb, hB⟩ := fam_ball hF
  obtain ⟨βd, hβd, hD⟩ := flux_f_param_deriv hF
  obtain ⟨βp, hβp, hP⟩ := fam_point hF
  obtain ⟨β0, h0⟩ := mZero_f0 hF
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hA⟩ := asm_facts hF
  set β₁ := max (max (max βb βd) (max βp β0)) (max (max βZ βA) 1) with hβ₁def
  have hm1 := le_max_left (max (max βb βd) (max βp β0)) (max (max βZ βA) 1)
  have hm2 := le_max_right (max (max βb βd) (max βp β0)) (max (max βZ βA) 1)
  have h1b : βb ≤ β₁ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm1
  have h1d : βd ≤ β₁ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm1
  have h1p : βp ≤ β₁ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm1
  have h10 : β0 ≤ β₁ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm1
  have h1Z : βZ ≤ β₁ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm2
  have h1A : βA ≤ β₁ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm2
  have h11 : 1 ≤ β₁ := le_trans (le_max_right _ _) hm2
  refine ⟨2 * β₁, by linarith, fun β₀ hβ₀ ν hν x hx => ?_⟩
  have hβ₀0 : 0 < β₀ := by linarith
  have hδ : 0 < β₀ / 2 := by positivity
  have hν0 : 0 < ν := by linarith [hν.1]
  have hν2 : 1 / ν ≤ 2 := by rw [div_le_iff₀ hν0]; linarith [hν.1]
  have hball : ∀ β ∈ ball β₀ (β₀ / 2), β₁ ≤ β := by
    intro β hβ
    rw [mem_ball, Real.dist_eq, abs_lt] at hβ
    linarith
  obtain ⟨Amax, Rmax, Fmax, Mmax, KA', KM', KR', KF', hA0, hR0, hF0, hM0, hKA, hKM, hKR, hKF, hU⟩ :=
    hB β₀ (by linarith) ν hν x hx
  set KH := Rmax + 2 * (Mmax * Fmax) with hKH
  set KG := 2 * KA' * (x ^ 2 / 2) * KH + (KR' + 2 * (KM' * Fmax + Mmax * KF')) with hKG
  set Ex := exp (Amax * x ^ 2) with hEx
  have hKH0 : 0 ≤ KH := by positivity
  have hKG0 : 0 ≤ KG := by positivity
  -- the bounds at a parameter of the ball
  have hpt : ∀ β ∈ ball β₀ (β₀ / 2), ∀ s ∈ Icc 0 x,
      HasDerivAt (fun β => asmF' K K' β ν (mZero K K' β ν) s)
        (deriv (fun β => asmF' K K' β ν (mZero K K' β ν) s) β) β ∧
      |asmF' K K' β ν (mZero K K' β ν) s| ≤ Ex * x * KH ∧
      |deriv (fun β => asmF' K K' β ν (mZero K K' β ν) s) β| ≤
        2 * KA' * (x ^ 2 / 2) * (Ex * x * KH) + Ex * x * KG := by
    intro β hβ s hs
    have hβ1 := hball β hβ
    obtain ⟨hA', hAn, hAle, hA'b, hM', hMn, hMle, hM'b, hR, hFf, -, -⟩ := hU β hβ
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hrf⟩ := hP β (by linarith) ν hν
    have hDs := hD β (by linarith) ν hν s hs.1
    have hfb : |asmF' K K' β ν (mZero K K' β ν) s| ≤ Ex * x * KH := by
      have hrep := hrf s hs.1
      have hf' : asmF' K K' β ν (mZero K K' β ν) s = exp (famA K K' ν β / ν * s ^ 2 / 2) *
          ∫ t in (0 : ℝ)..s, gw (famA K K' ν β / ν) t *
            (profR K K' ν β t - famMu K K' ν β * profF K K' ν β t / ν) := by
        rw [← hrep, ← mul_assoc, mul_comm (exp _) (gw _ _), gw_mul_exp, one_mul]
      have hI : |∫ t in (0 : ℝ)..s, gw (famA K K' ν β / ν) t *
          (profR K K' ν β t - famMu K K' ν β * profF K K' ν β t / ν)| ≤ KH * x := by
        have h1 : ∀ t ∈ uIoc 0 s, ‖gw (famA K K' ν β / ν) t *
            (profR K K' ν β t - famMu K K' ν β * profF K K' ν β t / ν)‖ ≤ KH := by
          intro t ht
          rw [uIoc_of_le hs.1] at ht
          have htI : t ∈ Icc 0 x := ⟨ht.1.le, ht.2.trans hs.2⟩
          obtain ⟨-, hRn, hRle, -⟩ := hR t htI
          obtain ⟨-, hFn, hFle, -⟩ := hFf t htI
          have hg0 := gw_pos (famA K K' ν β / ν) t
          have hg1 : gw (famA K K' ν β / ν) t ≤ 1 := by
            unfold gw; rw [Real.exp_le_one_iff]
            have : 0 ≤ famA K K' ν β / ν * t ^ 2 := by positivity
            linarith
          have hμF : famMu K K' ν β * profF K K' ν β t / ν ≤ 2 * (Mmax * Fmax) := by
            rw [div_eq_mul_one_div]
            have := mul_le_mul hMle hFle hFn hM0
            calc famMu K K' ν β * profF K K' ν β t * (1 / ν) ≤ Mmax * Fmax * 2 :=
                  mul_le_mul this hν2 (by positivity) (by positivity)
              _ = 2 * (Mmax * Fmax) := by ring
          have hμF0 : 0 ≤ famMu K K' ν β * profF K K' ν β t / ν := by positivity
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos hg0]
          have h2 : |profR K K' ν β t - famMu K K' ν β * profF K K' ν β t / ν| ≤ KH := by
            rw [hKH, abs_le]; constructor <;> linarith
          calc _ ≤ 1 * KH := mul_le_mul hg1 h2 (abs_nonneg _) zero_le_one
            _ = KH := one_mul _
        have h2 := intervalIntegral.norm_integral_le_of_norm_le_const h1
        rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hs.1] at h2
        exact h2.trans (mul_le_mul_of_nonneg_left hs.2 hKH0)
      have hE : exp (famA K K' ν β / ν * s ^ 2 / 2) ≤ Ex := by
        rw [hEx]; apply exp_le_exp.mpr
        have hs2 : s ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hs.1 hs.2 2
        have h1 : famA K K' ν β / ν ≤ 2 * Amax := by
          rw [div_eq_mul_one_div]
          calc famA K K' ν β * (1 / ν) ≤ Amax * 2 := mul_le_mul hAle hν2 (by positivity) hA0
            _ = 2 * Amax := by ring
        have h2 : 0 ≤ famA K K' ν β / ν := by positivity
        have := mul_le_mul h1 hs2 (sq_nonneg s) (by positivity)
        linarith
      rw [hf', abs_mul, abs_of_pos (exp_pos _)]
      calc _ ≤ Ex * (KH * x) := mul_le_mul hE hI (abs_nonneg _) (exp_pos _).le
        _ = Ex * x * KH := by ring
    refine ⟨hDs.differentiableAt.hasDerivAt, hfb, ?_⟩
    rw [hDs.deriv]
    have hk : 0 < 1 / ν := by positivity
    have hs2 : s ^ 2 / 2 ≤ x ^ 2 / 2 := by
      have := pow_le_pow_left₀ hs.1 hs.2 2; linarith
    have hE : exp (famA K K' ν β / ν * s ^ 2 / 2) ≤ Ex := by
      rw [hEx]; apply exp_le_exp.mpr
      have hs2' : s ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hs.1 hs.2 2
      have h1 : famA K K' ν β / ν ≤ 2 * Amax := by
        rw [div_eq_mul_one_div]
        calc famA K K' ν β * (1 / ν) ≤ Amax * 2 := mul_le_mul hAle hν2 (by positivity) hA0
          _ = 2 * Amax := by ring
      have h2 : 0 ≤ famA K K' ν β / ν := by positivity
      have := mul_le_mul h1 hs2' (sq_nonneg s) (by positivity)
      linarith
    have hA'ν : |deriv (famA K K' ν) β / ν| ≤ 2 * KA' := by
      rw [abs_div, abs_of_pos hν0, div_eq_mul_one_div]
      calc |deriv (famA K K' ν) β| * (1 / ν) ≤ KA' * 2 :=
            mul_le_mul hA'b hν2 hk.le hKA
        _ = 2 * KA' := by ring
    have hI : |∫ t in (0 : ℝ)..s, gw (famA K K' ν β / ν) t *
        (-(deriv (famA K K' ν) β / ν * t ^ 2 / 2) *
            (profR K K' ν β t - famMu K K' ν β * profF K K' ν β t / ν) +
          (deriv (fun β => profR K K' ν β t) β -
            (deriv (famMu K K' ν) β * profF K K' ν β t +
              famMu K K' ν β * deriv (fun β => profF K K' ν β t) β) / ν))| ≤ KG * x := by
      have h1 : ∀ t ∈ uIoc 0 s, ‖gw (famA K K' ν β / ν) t *
          (-(deriv (famA K K' ν) β / ν * t ^ 2 / 2) *
              (profR K K' ν β t - famMu K K' ν β * profF K K' ν β t / ν) +
            (deriv (fun β => profR K K' ν β t) β -
              (deriv (famMu K K' ν) β * profF K K' ν β t +
                famMu K K' ν β * deriv (fun β => profF K K' ν β t) β) / ν))‖ ≤ KG := by
        intro t ht
        rw [uIoc_of_le hs.1] at ht
        have htI : t ∈ Icc 0 x := ⟨ht.1.le, ht.2.trans hs.2⟩
        obtain ⟨-, hRn, hRle, hR'b⟩ := hR t htI
        obtain ⟨-, hFn, hFle, hF'b⟩ := hFf t htI
        have hg0 := gw_pos (famA K K' ν β / ν) t
        have hg1 : gw (famA K K' ν β / ν) t ≤ 1 := by
          unfold gw; rw [Real.exp_le_one_iff]
          have : 0 ≤ famA K K' ν β / ν * t ^ 2 := by positivity
          linarith
        have ht2 : t ^ 2 / 2 ≤ x ^ 2 / 2 := by
          have := pow_le_pow_left₀ ht.1.le (ht.2.trans hs.2) 2; linarith
        have hμF : famMu K K' ν β * profF K K' ν β t / ν ≤ 2 * (Mmax * Fmax) := by
          rw [div_eq_mul_one_div]
          have := mul_le_mul hMle hFle hFn hM0
          calc famMu K K' ν β * profF K K' ν β t * (1 / ν) ≤ Mmax * Fmax * 2 :=
                mul_le_mul this hν2 (by positivity) (by positivity)
            _ = 2 * (Mmax * Fmax) := by ring
        have hμF0 : 0 ≤ famMu K K' ν β * profF K K' ν β t / ν := by positivity
        have hH : |profR K K' ν β t - famMu K K' ν β * profF K K' ν β t / ν| ≤ KH := by
          rw [hKH, abs_le]; constructor <;> linarith
        have hT1 : |-(deriv (famA K K' ν) β / ν * t ^ 2 / 2) *
            (profR K K' ν β t - famMu K K' ν β * profF K K' ν β t / ν)| ≤
            2 * KA' * (x ^ 2 / 2) * KH := by
          rw [abs_mul, abs_neg, show deriv (famA K K' ν) β / ν * t ^ 2 / 2 =
            deriv (famA K K' ν) β / ν * (t ^ 2 / 2) by ring, abs_mul,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ t ^ 2 / 2)]
          exact mul_le_mul (mul_le_mul hA'ν ht2 (by positivity) (by positivity)) hH
            (abs_nonneg _) (by positivity)
        have hT2 : |(deriv (famMu K K' ν) β * profF K K' ν β t +
            famMu K K' ν β * deriv (fun β => profF K K' ν β t) β) / ν| ≤
            2 * (KM' * Fmax + Mmax * KF') := by
          rw [abs_div, abs_of_pos hν0, div_eq_mul_one_div]
          have h1 : |deriv (famMu K K' ν) β * profF K K' ν β t +
              famMu K K' ν β * deriv (fun β => profF K K' ν β t) β| ≤ KM' * Fmax + Mmax * KF' := by
            calc _ ≤ |deriv (famMu K K' ν) β * profF K K' ν β t| +
                  |famMu K K' ν β * deriv (fun β => profF K K' ν β t) β| := abs_add_le _ _
              _ = |deriv (famMu K K' ν) β| * profF K K' ν β t +
                  famMu K K' ν β * |deriv (fun β => profF K K' ν β t) β| := by
                  rw [abs_mul, abs_mul, abs_of_nonneg hFn, abs_of_nonneg hMn]
              _ ≤ _ := add_le_add (mul_le_mul hM'b hFle hFn hKM)
                  (mul_le_mul hMle hF'b (abs_nonneg _) hM0)
          calc _ ≤ (KM' * Fmax + Mmax * KF') * 2 :=
                mul_le_mul h1 hν2 hk.le (by positivity)
            _ = _ := by ring
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hg0]
        have hsum : |-(deriv (famA K K' ν) β / ν * t ^ 2 / 2) *
              (profR K K' ν β t - famMu K K' ν β * profF K K' ν β t / ν) +
            (deriv (fun β => profR K K' ν β t) β -
              (deriv (famMu K K' ν) β * profF K K' ν β t +
                famMu K K' ν β * deriv (fun β => profF K K' ν β t) β) / ν)| ≤ KG := by
          rw [hKG]
          exact (abs_add_le _ _).trans (add_le_add hT1 ((abs_sub _ _).trans (add_le_add hR'b hT2)))
        calc _ ≤ 1 * KG := mul_le_mul hg1 hsum (abs_nonneg _) zero_le_one
          _ = KG := one_mul _
      have h2 := intervalIntegral.norm_integral_le_of_norm_le_const h1
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hs.1] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left hs.2 hKG0)
    calc |deriv (famA K K' ν) β / ν * s ^ 2 / 2 * asmF' K K' β ν (mZero K K' β ν) s +
          exp (famA K K' ν β / ν * s ^ 2 / 2) *
            ∫ t in (0 : ℝ)..s, gw (famA K K' ν β / ν) t *
              (-(deriv (famA K K' ν) β / ν * t ^ 2 / 2) *
                  (profR K K' ν β t - famMu K K' ν β * profF K K' ν β t / ν) +
                (deriv (fun β => profR K K' ν β t) β -
                  (deriv (famMu K K' ν) β * profF K K' ν β t +
                    famMu K K' ν β * deriv (fun β => profF K K' ν β t) β) / ν))|
        ≤ |deriv (famA K K' ν) β / ν| * (s ^ 2 / 2) * |asmF' K K' β ν (mZero K K' β ν) s| +
          exp (famA K K' ν β / ν * s ^ 2 / 2) * (KG * x) := by
          refine (abs_add_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
          · rw [show deriv (famA K K' ν) β / ν * s ^ 2 / 2 * asmF' K K' β ν (mZero K K' β ν) s =
              deriv (famA K K' ν) β / ν * (s ^ 2 / 2) * asmF' K K' β ν (mZero K K' β ν) s by ring,
              abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ s ^ 2 / 2)]
          · rw [abs_mul, abs_of_pos (exp_pos _)]
            exact mul_le_mul_of_nonneg_left hI (exp_pos _).le
      _ ≤ 2 * KA' * (x ^ 2 / 2) * (Ex * x * KH) + Ex * (KG * x) := by
          apply add_le_add
          · exact mul_le_mul (mul_le_mul hA'ν hs2 (by positivity) (by positivity)) hfb
              (abs_nonneg _) (by positivity)
          · exact mul_le_mul_of_nonneg_right hE (by positivity)
      _ = 2 * KA' * (x ^ 2 / 2) * (Ex * x * KH) + Ex * x * KG := by ring
  -- differentiation under the integral sign
  have hcont : ∀ β ∈ ball β₀ (β₀ / 2),
      ContinuousOn (fun s => asmF' K K' β ν (mZero K K' β ν) s) (Icc 0 x) := by
    intro β hβ
    have hβ1 := hball β hβ
    obtain ⟨hy, hy0⟩ := hZ β (by linarith) ν hν
    have F := hA β (by linarith) ν hν _ hy hy0
    exact fun s hs => (F.ode s hs.1).2.1.continuousAt.continuousWithinAt
  have hInt := gw_param_integral_deriv (B := fun _ => (0 : ℝ)) (B' := fun _ => (0 : ℝ))
    (H := fun β s => asmF' K K' β ν (mZero K K' β ν) s)
    (H' := fun β s => deriv (fun β => asmF' K K' β ν (mZero K K' β ν) s) β)
    (KB' := 0) (KH := Ex * x * KH) (KH' := 2 * KA' * (x ^ 2 / 2) * (Ex * x * KH) + Ex * x * KG)
    hδ hx (fun β _ => hasDerivAt_const β 0) (fun _ _ => le_rfl) (fun _ _ => by simp)
    (fun β hβ s hs => (hpt β hβ s hs).1) hcont
    (fun β hβ s hs => (hpt β hβ s hs).2.1) (fun β hβ s hs => (hpt β hβ s hs).2.2)
  have hg0 : ∀ s : ℝ, gw 0 s = 1 := fun s => by simp [gw]
  simp only [hg0, one_mul, zero_mul, zero_div, neg_zero, zero_add] at hInt
  -- the value from its gradient
  have hev : (fun β => asmF K K' β ν (mZero K K' β ν) x) =ᶠ[𝓝 β₀]
      fun β => β * ν + ∫ s in (0 : ℝ)..x, asmF' K K' β ν (mZero K K' β ν) s := by
    filter_upwards [ball_mem_nhds β₀ hδ] with β hβ
    have hβ1 := hball β hβ
    obtain ⟨hy, hy0⟩ := hZ β (by linarith) ν hν
    have F := hA β (by linarith) ν hν _ hy hy0
    have hd : ∀ s ∈ uIcc 0 x, HasDerivAt (asmF K K' β ν (mZero K K' β ν))
        (asmF' K K' β ν (mZero K K' β ν) s) s := by
      intro s hs; rw [uIcc_of_le hx] at hs; exact (F.ode s hs.1).1
    have hc : ContinuousOn (asmF' K K' β ν (mZero K K' β ν)) (uIcc 0 x) := by
      rw [uIcc_of_le hx]; exact hcont β hβ
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable,
      h0 β (by linarith) ν hν]
    ring
  have hsum := ((hasDerivAt_id' β₀).mul_const ν).add hInt
  refine (hsum.congr_of_eventuallyEq hev).congr_deriv ?_
  ring

set_option maxHeartbeats 16000000 in
/-- **(H8), the cancellation `m_ν|f - ḟ| ≤ N(a)μP` on the cold interval, for the constructed
family** (`ḟ = β∂_βf` at fixed `x`). From `f(x) = βν + ∫_0^x f'` and
`∂_βf(x) = ν + ∫_0^x ∂_βf'` (`fuel_value_param`), `f - ḟ = ∫_0^x (f' - β∂_βf')`, and both
integrands are `≤ N(a)μP/m_ν` on `[0, x]` (`profile_H8_Dfdot`). -/
theorem profile_H8_fdot (hF : ColdFamily K K') {M : ℝ} (hM : 10 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ β₁ : ℝ, ∀ β₀ ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      ∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β₀ ν (mZero K K' β₀ ν) ξ ≤
          asmW K K' β₀ ν (mZero K K' β₀ ν) ξm) ∧
        ∀ x ∈ Icc 0 (1 + (-(M * log (asmP K K' β₀ ν (mZero K K' β₀ ν) ξm)) - innerC0) /
            asmP K K' β₀ ν (mZero K K' β₀ ν) ξm),
          ∃ fd : ℝ, HasDerivAt (fun β => asmF K K' β ν (mZero K K' β ν) x) fd β₀ ∧
            exp (-(famA K K' ν β₀ * x ^ 2) / (2 * ν)) *
                |asmF K K' β₀ ν (mZero K K' β₀ ν) x - β₀ * fd| ≤
              2 * C * famA K K' ν β₀ * famMu K K' ν β₀ *
                asmP K K' β₀ ν (mZero K K' β₀ ν) ξm := by
  obtain ⟨C, hC, β₁, hD⟩ := profile_H8_Dfdot hF hM
  refine ⟨C, hC, ?_⟩
  obtain ⟨β₂, hβ₂, hV⟩ := fuel_value_param hF
  obtain ⟨β₃, h0⟩ := mZero_f0 hF
  obtain ⟨β₄, hZ⟩ := mZero_spec hF
  obtain ⟨β₅, hA⟩ := asm_facts hF
  refine ⟨max (max β₁ β₂) (max β₃ (max β₄ β₅)), fun β₀ hβ ν hν => ?_⟩
  have hb1 : β₁ ≤ β₀ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hb2 : β₂ ≤ β₀ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hb3 : β₃ ≤ β₀ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
  have hb4 : β₄ ≤ β₀ :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hβ
  have hb5 : β₅ ≤ β₀ :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hβ
  obtain ⟨ξm, hξm, hmax, hxc1, hDx⟩ := hD β₀ hb1 ν hν
  refine ⟨ξm, hξm, hmax, fun x hx => ?_⟩
  obtain ⟨hy, hy0⟩ := hZ β₀ hb4 ν hν
  have F := hA β₀ hb5 ν hν _ hy hy0
  have hx0 := hx.1
  refine ⟨_, hV β₀ hb2 ν hν x hx0, ?_⟩
  set y := mZero K K' β₀ ν with hydef
  set a := famA K K' ν β₀ with hadef
  set μ := famMu K K' ν β₀ with hμdef
  set Q := asmP K K' β₀ ν y ξm with hQdef
  set Bd := C * a * μ * Q with hBd
  have hβ0 : 0 < β₀ := F.hβ
  have hBd0 : 0 ≤ Bd := by
    obtain ⟨-, -, h1, -⟩ := hDx 0 ⟨le_rfl, hx0.trans hx.2⟩
    exact le_trans (mul_nonneg (exp_pos _).le (abs_nonneg _)) h1
  -- the weight is decreasing
  have hmono : ∀ s ∈ Icc 0 x, exp (-(a * x ^ 2) / (2 * ν)) ≤ exp (-(a * s ^ 2) / (2 * ν)) := by
    intro s hs
    apply exp_le_exp.mpr
    have hν0 : 0 < ν := by linarith [hν.1]
    have ha0 : 0 ≤ a := le_trans (by norm_num) F.ha
    have h1 : s ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hs.1 hs.2 2
    have h2 : a * s ^ 2 ≤ a * x ^ 2 := mul_le_mul_of_nonneg_left h1 ha0
    rw [div_le_div_iff_of_pos_right (by positivity)]
    linarith
  -- the value through its gradient
  have hval : asmF K K' β₀ ν y x = β₀ * ν + ∫ s in (0 : ℝ)..x, asmF' K K' β₀ ν y s := by
    have hd : ∀ s ∈ uIcc 0 x, HasDerivAt (asmF K K' β₀ ν y) (asmF' K K' β₀ ν y s) s := by
      intro s hs; rw [uIcc_of_le hx0] at hs; exact (F.ode s hs.1).1
    have hc : ContinuousOn (asmF' K K' β₀ ν y) (uIcc 0 x) := fun s hs => by
      rw [uIcc_of_le hx0] at hs
      exact (F.ode s hs.1).2.1.continuousAt.continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable, h0 β₀ hb3 ν hν]
    ring
  have hm0 : 0 < exp (-(a * x ^ 2) / (2 * ν)) := exp_pos _
  have hx1 : x ≤ 1 := hx.2.trans hxc1
  -- the two integrals
  have hI1 : exp (-(a * x ^ 2) / (2 * ν)) * |∫ s in (0 : ℝ)..x, asmF' K K' β₀ ν y s| ≤ Bd := by
    have h1 : ∀ s ∈ uIoc 0 x, ‖exp (-(a * x ^ 2) / (2 * ν)) * asmF' K K' β₀ ν y s‖ ≤ Bd := by
      intro s hs
      rw [uIoc_of_le hx0] at hs
      have hsI : s ∈ Icc 0 x := ⟨hs.1.le, hs.2⟩
      have hsc : s ∈ Icc 0 (1 + (-(M * log Q) - innerC0) / Q) := ⟨hs.1.le, hs.2.trans hx.2⟩
      obtain ⟨-, -, hs1, -, -⟩ := hDx s hsc
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hm0]
      exact (mul_le_mul_of_nonneg_right (hmono s hsI) (abs_nonneg _)).trans hs1
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const h1
    rw [intervalIntegral.integral_const_mul, Real.norm_eq_abs, abs_mul, abs_of_pos hm0, sub_zero,
      abs_of_nonneg hx0] at h2
    exact h2.trans (le_trans (mul_le_mul_of_nonneg_left hx1 hBd0) (le_of_eq (mul_one _)))
  have hI2 : exp (-(a * x ^ 2) / (2 * ν)) *
      |β₀ * ∫ s in (0 : ℝ)..x, deriv (fun β => asmF' K K' β ν (mZero K K' β ν) s) β₀| ≤ Bd := by
    have h1 : ∀ s ∈ uIoc 0 x, ‖exp (-(a * x ^ 2) / (2 * ν)) *
        (β₀ * deriv (fun β => asmF' K K' β ν (mZero K K' β ν) s) β₀)‖ ≤ Bd := by
      intro s hs
      rw [uIoc_of_le hx0] at hs
      have hsI : s ∈ Icc 0 x := ⟨hs.1.le, hs.2⟩
      have hsc : s ∈ Icc 0 (1 + (-(M * log Q) - innerC0) / Q) := ⟨hs.1.le, hs.2.trans hx.2⟩
      obtain ⟨fpd, hfpd, -, hs2, -⟩ := hDx s hsc
      rw [hfpd.deriv, Real.norm_eq_abs, abs_mul, abs_of_pos hm0]
      exact (mul_le_mul_of_nonneg_right (hmono s hsI) (abs_nonneg _)).trans hs2
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const h1
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, Real.norm_eq_abs,
      abs_mul (exp _), abs_of_pos hm0, sub_zero, abs_of_nonneg hx0] at h2
    exact h2.trans (le_trans (mul_le_mul_of_nonneg_left hx1 hBd0) (le_of_eq (mul_one _)))
  rw [hval]
  have e : (β₀ * ν + ∫ s in (0 : ℝ)..x, asmF' K K' β₀ ν y s) -
      β₀ * (ν + ∫ s in (0 : ℝ)..x, deriv (fun β => asmF' K K' β ν (mZero K K' β ν) s) β₀) =
      (∫ s in (0 : ℝ)..x, asmF' K K' β₀ ν y s) -
        β₀ * ∫ s in (0 : ℝ)..x, deriv (fun β => asmF' K K' β ν (mZero K K' β ν) s) β₀ := by ring
  rw [e]
  calc exp (-(a * x ^ 2) / (2 * ν)) * |(∫ s in (0 : ℝ)..x, asmF' K K' β₀ ν y s) -
        β₀ * ∫ s in (0 : ℝ)..x, deriv (fun β => asmF' K K' β ν (mZero K K' β ν) s) β₀|
      ≤ exp (-(a * x ^ 2) / (2 * ν)) * (|∫ s in (0 : ℝ)..x, asmF' K K' β₀ ν y s| +
        |β₀ * ∫ s in (0 : ℝ)..x, deriv (fun β => asmF' K K' β ν (mZero K K' β ν) s) β₀|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) hm0.le
    _ ≤ Bd + Bd := by rw [mul_add]; exact add_le_add hI1 hI2
    _ = 2 * C * a * μ * Q := by rw [hBd]; ring

end ThermoBlowup
