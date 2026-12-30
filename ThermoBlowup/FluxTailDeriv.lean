/-
# Parameter derivatives of the fluxes, from infinity

Differentiating the vanishing total fluxes (`total_flux_zero`) in `β` with the half-line
differentiation lemma gives `∫_0^∞ ∂_β[m(2a - r)] = 0` and `∫_0^∞ ∂_β[m_ν(r - μf/ν)] = 0`; hence
the parameter derivatives of `w'` and `f'` at fixed `x` are also integrals over `(x, ∞)`. These
are the forms used to bound them on the strip and the hot side.
-/
import ThermoBlowup.FluxTail

open Real Set Filter Topology MeasureTheory Metric

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 16000000 in
/-- **Uniform bounds of linear and quadratic growth on a parameter ball**, for all `t ≥ 0`. -/
theorem fam_ball_global (hF : ColdFamily K K') :
    ∃ β₁ > 0, ∀ β₀ ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      ∃ Amax KR KR' KF KF' Mmax KA' KM' : ℝ, 0 ≤ KR ∧ 0 ≤ KR' ∧ 0 ≤ KF ∧ 0 ≤ KF' ∧
        0 ≤ Mmax ∧ 0 ≤ KA' ∧ 0 ≤ KM' ∧
        ∀ β ∈ ball β₀ (β₀ / 2),
          HasDerivAt (famA K K' ν) (deriv (famA K K' ν) β) β ∧ 50000 ≤ famA K K' ν β ∧
          famA K K' ν β ≤ Amax ∧ |deriv (famA K K' ν) β| ≤ KA' ∧
          HasDerivAt (famMu K K' ν) (deriv (famMu K K' ν) β) β ∧ 0 ≤ famMu K K' ν β ∧
          famMu K K' ν β ≤ Mmax ∧ |deriv (famMu K K' ν) β| ≤ KM' ∧
          (∀ t, 0 ≤ t → HasDerivAt (fun β => profR K K' ν β t)
              (deriv (fun β => profR K K' ν β t) β) β ∧
            0 ≤ profR K K' ν β t ∧ profR K K' ν β t ≤ KR * (1 + t) ∧
            |deriv (fun β => profR K K' ν β t) β| ≤ KR' * (1 + t) ^ 2) ∧
          (∀ t, 0 ≤ t → HasDerivAt (fun β => profF K K' ν β t)
              (deriv (fun β => profF K K' ν β t) β) β ∧
            0 ≤ profF K K' ν β t ∧ profF K K' ν β t ≤ KF * (1 + t) ∧
            |deriv (fun β => profF K K' ν β t) β| ≤ KF' * (1 + t) ^ 2) ∧
          ContinuousOn (profR K K' ν β) (Ici 0) ∧ ContinuousOn (profF K K' ν β) (Ici 0) := by
  obtain ⟨β₁, hβ₁, hP⟩ := fam_point hF
  refine ⟨2 * β₁, by positivity, fun β₀ hβ₀ ν hν => ?_⟩
  have hβ₀0 : 0 < β₀ := by linarith
  have hball : ∀ β ∈ ball β₀ (β₀ / 2), β₁ ≤ β ∧ β₀ / 2 ≤ β ∧ β ≤ 2 * β₀ := by
    intro β hβ
    rw [mem_ball, Real.dist_eq, abs_lt] at hβ
    refine ⟨by linarith, by linarith, by linarith⟩
  set Amax := 3 * log (2 * β₀) with hAmax
  set Pmax := 4 * Amax * exp Amax with hPmax
  set KF := Pmax + 4 with hKF
  set KR := exp (2 * Amax) * KF with hKR
  set KR' := 20400 * (9 / 4 + Pmax) * KR / β₀ with hKR'
  set KF' := 20000 * (9 / 4 + Pmax) * KF / β₀ with hKF'
  set Mmax := 10 ^ 5 * Amax ^ 6 with hMmax
  have hC0 := innerC0_bounds
  -- `Amax ≥ 0` from the facts at `β₀`
  obtain ⟨ha5₀, ha3₀, -⟩ := hP β₀ (by linarith) ν hν
  have hAmax0 : 0 ≤ Amax := by
    have : log β₀ ≤ log (2 * β₀) := Real.log_le_log hβ₀0 (by linarith)
    rw [hAmax]; linarith
  have hPmax0 : 0 ≤ Pmax := by positivity
  have hKF0 : 0 ≤ KF := by positivity
  have hKR0 : 0 ≤ KR := by positivity
  refine ⟨Amax, KR, KR', KF, KF', Mmax, 22 / (5 * β₀), 10 * Mmax / β₀, hKR0, by positivity,
    hKF0, by positivity, by positivity, by positivity, by positivity, fun β hβ => ?_⟩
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
  have hζ : ∀ t, 0 ≤ t → 1 + |innerC0 + Pstar (famA K K' ν β) * (t - 1)| ≤
      (9 / 4 + Pmax) * (1 + t) := by
    intro t ht
    have h1 : |t - 1| ≤ 1 + t := by
      rw [abs_le]; constructor <;> linarith
    have h2 : |innerC0| ≤ 5 / 4 := abs_le.mpr ⟨by linarith [hC0.1], by linarith [hC0.2]⟩
    have h3 : Pstar (famA K K' ν β) * |t - 1| ≤ Pmax * (1 + t) :=
      mul_le_mul (hPle.trans hPm) h1 (abs_nonneg _) hPmax0
    calc 1 + |innerC0 + Pstar (famA K K' ν β) * (t - 1)|
        ≤ 1 + (|innerC0| + |Pstar (famA K K' ν β) * (t - 1)|) := by
          linarith [abs_add_le innerC0 (Pstar (famA K K' ν β) * (t - 1))]
      _ = 1 + |innerC0| + Pstar (famA K K' ν β) * |t - 1| := by rw [abs_mul, abs_of_pos hP0]; ring
      _ ≤ 9 / 4 + Pmax * (1 + t) := by linarith
      _ ≤ (9 / 4 + Pmax) * (1 + t) := by nlinarith
  have hFlin : ∀ t, 0 ≤ t → profF K K' ν β t ≤ KF * (1 + t) := by
    intro t ht
    refine (hfenv t ht).2.trans ?_
    rw [hKF]; nlinarith
  have hRlin : ∀ t, 0 ≤ t → profR K K' ν β t ≤ KR * (1 + t) := by
    intro t ht
    refine (hRb t ht).2.trans ?_
    have h1 : 4 * famA K K' ν β * exp (famA K K' ν β) + 4 + 4 * t ≤ KF * (1 + t) := by
      rw [hKF]; nlinarith
    have h2 : exp (2 * famA K K' ν β) ≤ exp (2 * Amax) := exp_le_exp.mpr (by linarith)
    calc exp (2 * famA K K' ν β) * (4 * famA K K' ν β * exp (famA K K' ν β) + 4 + 4 * t)
        ≤ exp (2 * Amax) * (KF * (1 + t)) :=
          mul_le_mul h2 h1 (by positivity) (exp_pos _).le
      _ = KR * (1 + t) := by rw [hKR]; ring
  refine ⟨hA', ha5, hAle, hA'b, hM', hM0.le, hMm, hM'b, fun t ht => ?_, fun t ht => ?_, hRc, hFc⟩
  · obtain ⟨hRd1, hRd2⟩ := hRd t ht
    obtain ⟨hR0, -⟩ := hRb t ht
    refine ⟨hRd1, hR0, hRlin t ht, ?_⟩
    have h1 : |β * deriv (fun β => profR K K' ν β t) β| ≤
        10200 * ((9 / 4 + Pmax) * (1 + t)) * (KR * (1 + t)) := by
      refine hRd2.trans ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hζ t ht) (by norm_num)) (hRlin t ht) hR0
        (by positivity)
    rw [abs_mul, abs_of_pos hβ0] at h1
    have h2 : 0 ≤ |deriv (fun β => profR K K' ν β t) β| := abs_nonneg _
    have h3 : β₀ * |deriv (fun β => profR K K' ν β t) β| ≤ 2 * (β * |deriv (fun β => profR K K' ν β t) β|) := by
      nlinarith
    rw [hKR', show 20400 * (9 / 4 + Pmax) * KR / β₀ * (1 + t) ^ 2 =
      (20400 * (9 / 4 + Pmax) * KR * (1 + t) ^ 2) / β₀ by ring, le_div_iff₀ hβ₀0]
    nlinarith
  · obtain ⟨hFd1, hFd2⟩ := hFd t ht
    obtain ⟨hF0, -⟩ := hfenv t ht
    refine ⟨hFd1, hF0.le, hFlin t ht, ?_⟩
    have h1 : |β * deriv (fun β => profF K K' ν β t) β| ≤
        10000 * ((9 / 4 + Pmax) * (1 + t)) * (KF * (1 + t)) := by
      refine hFd2.trans ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hζ t ht) (by norm_num)) (hFlin t ht) hF0.le
        (by positivity)
    rw [abs_mul, abs_of_pos hβ0] at h1
    have h2 : 0 ≤ |deriv (fun β => profF K K' ν β t) β| := abs_nonneg _
    have h3 : β₀ * |deriv (fun β => profF K K' ν β t) β| ≤ 2 * (β * |deriv (fun β => profF K K' ν β t) β|) := by
      nlinarith
    rw [hKF', show 20000 * (9 / 4 + Pmax) * KF / β₀ * (1 + t) ^ 2 =
      (20000 * (9 / 4 + Pmax) * KF * (1 + t) ^ 2) / β₀ by ring, le_div_iff₀ hβ₀0]
    nlinarith

set_option maxHeartbeats 40000000 in
/-- **The parameter derivatives of the gradients, from infinity**: the derivative integrands of
the total fluxes are integrable with zero integral, so
`∂_βw'(x) = (a'x²/2)w'(x) - e^{ax²/2}∫_x^∞ ∂_β[m(2a - r)]` and similarly for `f'`. -/
theorem flux_param_deriv_tail (hF : ColdFamily K K') :
    ∃ β₁ > 0, ∀ β₀ ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      IntegrableOn (fun t => gw (famA K K' ν β₀) t *
        (-(deriv (famA K K' ν) β₀ * t ^ 2 / 2) * (2 * famA K K' ν β₀ - profR K K' ν β₀ t) +
          (2 * deriv (famA K K' ν) β₀ - deriv (fun β => profR K K' ν β t) β₀))) (Ioi 0) ∧
      IntegrableOn (fun t => gw (famA K K' ν β₀ / ν) t *
        (-(deriv (famA K K' ν) β₀ / ν * t ^ 2 / 2) *
            (profR K K' ν β₀ t - famMu K K' ν β₀ * profF K K' ν β₀ t / ν) +
          (deriv (fun β => profR K K' ν β t) β₀ -
            (deriv (famMu K K' ν) β₀ * profF K K' ν β₀ t +
              famMu K K' ν β₀ * deriv (fun β => profF K K' ν β t) β₀) / ν))) (Ioi 0) ∧
      ∀ x, 0 ≤ x →
        HasDerivAt (fun β => asmW' K K' β ν (mZero K K' β ν) x)
          (deriv (famA K K' ν) β₀ * x ^ 2 / 2 * asmW' K K' β₀ ν (mZero K K' β₀ ν) x -
            exp (famA K K' ν β₀ * x ^ 2 / 2) *
              ∫ t in Ioi x, gw (famA K K' ν β₀) t *
                (-(deriv (famA K K' ν) β₀ * t ^ 2 / 2) * (2 * famA K K' ν β₀ - profR K K' ν β₀ t) +
                  (2 * deriv (famA K K' ν) β₀ - deriv (fun β => profR K K' ν β t) β₀))) β₀ ∧
        HasDerivAt (fun β => asmF' K K' β ν (mZero K K' β ν) x)
          (deriv (famA K K' ν) β₀ / ν * x ^ 2 / 2 * asmF' K K' β₀ ν (mZero K K' β₀ ν) x -
            exp (famA K K' ν β₀ / ν * x ^ 2 / 2) *
              ∫ t in Ioi x, gw (famA K K' ν β₀ / ν) t *
                (-(deriv (famA K K' ν) β₀ / ν * t ^ 2 / 2) *
                    (profR K K' ν β₀ t - famMu K K' ν β₀ * profF K K' ν β₀ t / ν) +
                  (deriv (fun β => profR K K' ν β t) β₀ -
                    (deriv (famMu K K' ν) β₀ * profF K K' ν β₀ t +
                      famMu K K' ν β₀ * deriv (fun β => profF K K' ν β t) β₀) / ν))) β₀ := by
  obtain ⟨βg, hβg, hG⟩ := fam_ball_global hF
  obtain ⟨βz, hZ⟩ := total_flux_zero hF
  obtain ⟨βw, hβw, hW⟩ := flux_w_param_deriv hF
  obtain ⟨βf, hβf, hFd⟩ := flux_f_param_deriv hF
  set β₁ := max (max βg βz) (max (max βw βf) 1) with hβ₁def
  have hm1 := le_max_left (max βg βz) (max (max βw βf) 1)
  have hm2 := le_max_right (max βg βz) (max (max βw βf) 1)
  have h1g : βg ≤ β₁ := le_trans (le_max_left _ _) hm1
  have h1z : βz ≤ β₁ := le_trans (le_max_right _ _) hm1
  have h1w : βw ≤ β₁ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm2
  have h1f : βf ≤ β₁ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm2
  have h11 : 1 ≤ β₁ := le_trans (le_max_right _ _) hm2
  refine ⟨2 * β₁, by linarith, fun β₀ hβ₀ ν hν => ?_⟩
  have hβ₀0 : 0 < β₀ := by linarith
  have hδ : 0 < β₀ / 2 := by positivity
  have hν0 : 0 < ν := by linarith [hν.1]
  have hν2 : 1 / ν ≤ 2 := by rw [div_le_iff₀ hν0]; linarith [hν.1]
  have hball : ∀ β ∈ ball β₀ (β₀ / 2), β₁ ≤ β := by
    intro β hβ
    rw [mem_ball, Real.dist_eq, abs_lt] at hβ
    linarith
  obtain ⟨Amax, KR, KR', KF, KF', Mmax, KA', KM', hKR, hKR', hKF, hKF', hMmax, hKA, hKM, hU⟩ :=
    hG β₀ (by linarith) ν hν
  have hb₀ := hU β₀ (mem_ball_self hδ)
  have hAmax : 0 ≤ Amax := le_trans (by norm_num) (hb₀.2.1.trans hb₀.2.2.1)
  -- the thermal total flux
  have hTw := gw_param_integral_deriv_Ioi (B := famA K K' ν) (B' := deriv (famA K K' ν))
    (H := fun β t => 2 * famA K K' ν β - profR K K' ν β t)
    (H' := fun β t => 2 * deriv (famA K K' ν) β - deriv (fun β => profR K K' ν β t) β)
    (b := 50000) (KB' := KA') (KH := 2 * Amax + KR) (KH' := 2 * KA' + KR')
    hδ le_rfl (by norm_num) (fun β hβ => (hU β hβ).1) (fun β hβ => (hU β hβ).2.1)
    (fun β hβ => (hU β hβ).2.2.2.1)
    (fun β hβ t ht => ((hU β hβ).1.const_mul 2).sub ((hU β hβ).2.2.2.2.2.2.2.2.1 t ht).1)
    (fun β hβ => continuousOn_const.sub (hU β hβ).2.2.2.2.2.2.2.2.2.2.1)
    (fun β hβ t ht => by
      obtain ⟨-, hA5, hAle, -, -, -, -, -, hR, -, -, -⟩ := hU β hβ
      obtain ⟨-, hR0, hR1, -⟩ := hR t ht
      have ht0 : 0 ≤ t := ht
      have h1 : 1 ≤ (1 + t) ^ 2 := one_le_pow₀ (by linarith)
      have h2 : 1 + t ≤ (1 + t) ^ 2 := by nlinarith
      have h3 : KR * (1 + t) ≤ KR * (1 + t) ^ 2 := mul_le_mul_of_nonneg_left h2 hKR
      have h4 : 2 * Amax ≤ 2 * Amax * (1 + t) ^ 2 := le_mul_of_one_le_right (by positivity) h1
      rw [abs_le]; constructor <;> nlinarith)
    (fun β hβ t ht => by
      obtain ⟨-, -, -, hA'b, -, -, -, -, hR, -, -, -⟩ := hU β hβ
      obtain ⟨-, -, -, hR'b⟩ := hR t ht
      have ht0 : 0 ≤ t := ht
      have h1 : 1 ≤ (1 + t) ^ 2 := one_le_pow₀ (by linarith)
      have h4 : 2 * KA' ≤ 2 * KA' * (1 + t) ^ 2 := le_mul_of_one_le_right (by positivity) h1
      calc |2 * deriv (famA K K' ν) β - deriv (fun β => profR K K' ν β t) β|
          ≤ |2 * deriv (famA K K' ν) β| + |deriv (fun β => profR K K' ν β t) β| := abs_sub _ _
        _ = 2 * |deriv (famA K K' ν) β| + |deriv (fun β => profR K K' ν β t) β| := by
            rw [abs_mul, abs_two]
        _ ≤ (2 * KA' + KR') * (1 + t) ^ 2 := by nlinarith)
  -- the fuel total flux
  have hTf := gw_param_integral_deriv_Ioi (B := fun β => famA K K' ν β / ν)
    (B' := fun β => deriv (famA K K' ν) β / ν)
    (H := fun β t => profR K K' ν β t - famMu K K' ν β * profF K K' ν β t / ν)
    (H' := fun β t => deriv (fun β => profR K K' ν β t) β -
      (deriv (famMu K K' ν) β * profF K K' ν β t +
        famMu K K' ν β * deriv (fun β => profF K K' ν β t) β) / ν)
    (b := 50000) (KB' := 2 * KA') (KH := KR + 2 * Mmax * KF)
    (KH' := KR' + 2 * (KM' * KF + Mmax * KF'))
    hδ le_rfl (by norm_num) (fun β hβ => (hU β hβ).1.div_const ν)
    (fun β hβ => by
      have h := (hU β hβ).2.1
      rw [le_div_iff₀ hν0]; nlinarith [hν.2])
    (fun β hβ => by
      have h := (hU β hβ).2.2.2.1
      rw [abs_div, abs_of_pos hν0, div_le_iff₀ hν0]
      nlinarith [abs_nonneg (deriv (famA K K' ν) β), hν.1])
    (fun β hβ t ht => ((hU β hβ).2.2.2.2.2.2.2.2.1 t ht).1.sub
      (((hU β hβ).2.2.2.2.1.fun_mul ((hU β hβ).2.2.2.2.2.2.2.2.2.1 t ht).1).div_const ν))
    (fun β hβ => (hU β hβ).2.2.2.2.2.2.2.2.2.2.1.sub
      ((continuousOn_const.mul (hU β hβ).2.2.2.2.2.2.2.2.2.2.2).div_const ν))
    (fun β hβ t ht => by
      obtain ⟨-, -, -, -, -, hM0, hMle, -, hR, hFf, -, -⟩ := hU β hβ
      obtain ⟨-, hR0, hR1, -⟩ := hR t ht
      obtain ⟨-, hF0, hF1, -⟩ := hFf t ht
      have ht0 : 0 ≤ t := ht
      have h2 : 1 + t ≤ (1 + t) ^ 2 := by nlinarith
      have hμF : famMu K K' ν β * profF K K' ν β t / ν ≤ 2 * Mmax * KF * (1 + t) := by
        rw [div_eq_mul_one_div]
        have := mul_le_mul hMle hF1 hF0 hMmax
        calc famMu K K' ν β * profF K K' ν β t * (1 / ν) ≤ Mmax * (KF * (1 + t)) * 2 :=
              mul_le_mul this hν2 (by positivity) (by positivity)
          _ = 2 * Mmax * KF * (1 + t) := by ring
      have hμF0 : 0 ≤ famMu K K' ν β * profF K K' ν β t / ν := by positivity
      have h3 : (KR + 2 * Mmax * KF) * (1 + t) ≤ (KR + 2 * Mmax * KF) * (1 + t) ^ 2 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      rw [abs_le]; constructor <;> nlinarith)
    (fun β hβ t ht => by
      obtain ⟨-, -, -, -, -, hM0, hMle, hM'b, hR, hFf, -, -⟩ := hU β hβ
      obtain ⟨-, -, -, hR'b⟩ := hR t ht
      obtain ⟨-, hF0, hF1, hF'b⟩ := hFf t ht
      have ht0 : 0 ≤ t := ht
      have h2 : 1 + t ≤ (1 + t) ^ 2 := by nlinarith
      have h1 : |deriv (famMu K K' ν) β * profF K K' ν β t +
          famMu K K' ν β * deriv (fun β => profF K K' ν β t) β| ≤
          (KM' * KF + Mmax * KF') * (1 + t) ^ 2 := by
        calc _ ≤ |deriv (famMu K K' ν) β * profF K K' ν β t| +
              |famMu K K' ν β * deriv (fun β => profF K K' ν β t) β| := abs_add_le _ _
          _ = |deriv (famMu K K' ν) β| * profF K K' ν β t +
              famMu K K' ν β * |deriv (fun β => profF K K' ν β t) β| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hF0, abs_of_nonneg hM0]
          _ ≤ KM' * (KF * (1 + t) ^ 2) + Mmax * (KF' * (1 + t) ^ 2) := by
              apply add_le_add
              · exact mul_le_mul hM'b (hF1.trans (mul_le_mul_of_nonneg_left h2 hKF)) hF0 hKM
              · exact mul_le_mul hMle hF'b (abs_nonneg _) hMmax
          _ = (KM' * KF + Mmax * KF') * (1 + t) ^ 2 := by ring
      have h3 : |(deriv (famMu K K' ν) β * profF K K' ν β t +
          famMu K K' ν β * deriv (fun β => profF K K' ν β t) β) / ν| ≤
          2 * (KM' * KF + Mmax * KF') * (1 + t) ^ 2 := by
        rw [abs_div, abs_of_pos hν0, div_eq_mul_one_div]
        calc _ ≤ (KM' * KF + Mmax * KF') * (1 + t) ^ 2 * 2 :=
              mul_le_mul h1 hν2 (by positivity) (by positivity)
          _ = _ := by ring
      calc _ ≤ |deriv (fun β => profR K K' ν β t) β| +
            |(deriv (famMu K K' ν) β * profF K K' ν β t +
              famMu K K' ν β * deriv (fun β => profF K K' ν β t) β) / ν| := abs_sub _ _
        _ ≤ KR' * (1 + t) ^ 2 + 2 * (KM' * KF + Mmax * KF') * (1 + t) ^ 2 := add_le_add hR'b h3
        _ = (KR' + 2 * (KM' * KF + Mmax * KF')) * (1 + t) ^ 2 := by ring)
  -- both total fluxes vanish identically near `β₀`
  have hzw : (fun β => ∫ t in Ioi 0, gw (famA K K' ν β) t * (2 * famA K K' ν β - profR K K' ν β t))
      =ᶠ[𝓝 β₀] fun _ => 0 := by
    filter_upwards [ball_mem_nhds β₀ hδ] with β hβ
    exact (hZ β (by linarith [hball β hβ]) ν hν).2.1
  have hzf : (fun β => ∫ t in Ioi 0, gw (famA K K' ν β / ν) t *
      (profR K K' ν β t - famMu K K' ν β * profF K K' ν β t / ν)) =ᶠ[𝓝 β₀] fun _ => 0 := by
    filter_upwards [ball_mem_nhds β₀ hδ] with β hβ
    exact (hZ β (by linarith [hball β hβ]) ν hν).2.2.2
  have hw0 := hTw.2.unique ((hasDerivAt_const β₀ (0 : ℝ)).congr_of_eventuallyEq hzw)
  have hf0 := hTf.2.unique ((hasDerivAt_const β₀ (0 : ℝ)).congr_of_eventuallyEq hzf)
  refine ⟨hTw.1, hTf.1, fun x hx => ⟨?_, ?_⟩⟩
  · have hsplit := intervalIntegral.integral_interval_add_Ioi hTw.1 (hTw.1.mono_set (Ioi_subset_Ioi hx))
    rw [hw0] at hsplit
    have h := hW β₀ (by linarith) ν hν x hx
    refine h.congr_deriv ?_
    have e : ∫ t in (0 : ℝ)..x, gw (famA K K' ν β₀) t *
        (-(deriv (famA K K' ν) β₀ * t ^ 2 / 2) * (2 * famA K K' ν β₀ - profR K K' ν β₀ t) +
          (2 * deriv (famA K K' ν) β₀ - deriv (fun β => profR K K' ν β t) β₀)) =
        -∫ t in Ioi x, gw (famA K K' ν β₀) t *
          (-(deriv (famA K K' ν) β₀ * t ^ 2 / 2) * (2 * famA K K' ν β₀ - profR K K' ν β₀ t) +
            (2 * deriv (famA K K' ν) β₀ - deriv (fun β => profR K K' ν β t) β₀)) := by
      linarith
    rw [e]; ring
  · have hsplit := intervalIntegral.integral_interval_add_Ioi hTf.1 (hTf.1.mono_set (Ioi_subset_Ioi hx))
    rw [hf0] at hsplit
    have h := hFd β₀ (by linarith) ν hν x hx
    refine h.congr_deriv ?_
    have e : ∫ t in (0 : ℝ)..x, gw (famA K K' ν β₀ / ν) t *
        (-(deriv (famA K K' ν) β₀ / ν * t ^ 2 / 2) *
            (profR K K' ν β₀ t - famMu K K' ν β₀ * profF K K' ν β₀ t / ν) +
          (deriv (fun β => profR K K' ν β t) β₀ -
            (deriv (famMu K K' ν) β₀ * profF K K' ν β₀ t +
              famMu K K' ν β₀ * deriv (fun β => profF K K' ν β t) β₀) / ν)) =
        -∫ t in Ioi x, gw (famA K K' ν β₀ / ν) t *
          (-(deriv (famA K K' ν) β₀ / ν * t ^ 2 / 2) *
              (profR K K' ν β₀ t - famMu K K' ν β₀ * profF K K' ν β₀ t / ν) +
            (deriv (fun β => profR K K' ν β t) β₀ -
              (deriv (famMu K K' ν) β₀ * profF K K' ν β₀ t +
                famMu K K' ν β₀ * deriv (fun β => profF K K' ν β t) β₀) / ν)) := by
      linarith
    rw [e]; ring

end ThermoBlowup
