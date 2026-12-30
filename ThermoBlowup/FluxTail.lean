/-
# Gaussian fluxes from infinity

The thermal and fuel fluxes of the constructed family vanish at infinity, so the total fluxes
`∫_0^∞ m(2a - r)` and `∫_0^∞ m_ν(r - μf/ν)` are zero, and `m w'(x) = -∫_x^∞ m(2a - r)`,
`m_νf'(x) = -∫_x^∞ m_ν(r - μf/ν)`. Differentiating the total fluxes in `β` (under the integral
sign over a half-line, with Gaussian domination) shows that the parameter derivatives of the
fluxes are also given by integrals from infinity.
-/
import ThermoBlowup.FuelDotX

open Real Set Filter Topology MeasureTheory Metric

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

/-- `e^{-Bt²/2} ≤ e^{-bt²/2}` for `b ≤ B`. -/
lemma gw_anti {b B t : ℝ} (h : b ≤ B) : gw B t ≤ gw b t := by
  unfold gw; apply exp_le_exp.mpr
  have := mul_le_mul_of_nonneg_right h (sq_nonneg t)
  linarith

set_option maxHeartbeats 4000000 in
/-- **Differentiation of a Gaussian-weighted integral over a half-line in the parameter**, with
derivative bounds of quadratic growth uniform on a ball. -/
theorem gw_param_integral_deriv_Ioi {B B' : ℝ → ℝ} {H H' : ℝ → ℝ → ℝ}
    {β₀ δ c b KB' KH KH' : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c) (hb : 0 < b)
    (hB : ∀ β ∈ ball β₀ δ, HasDerivAt B (B' β) β)
    (hBb : ∀ β ∈ ball β₀ δ, b ≤ B β)
    (hB'b : ∀ β ∈ ball β₀ δ, |B' β| ≤ KB')
    (hH : ∀ β ∈ ball β₀ δ, ∀ t ∈ Ici c, HasDerivAt (fun β => H β t) (H' β t) β)
    (hHc : ∀ β ∈ ball β₀ δ, ContinuousOn (H β) (Ici c))
    (hHb : ∀ β ∈ ball β₀ δ, ∀ t ∈ Ici c, |H β t| ≤ KH * (1 + t) ^ 2)
    (hH'b : ∀ β ∈ ball β₀ δ, ∀ t ∈ Ici c, |H' β t| ≤ KH' * (1 + t) ^ 2) :
    IntegrableOn (fun t => gw (B β₀) t * (-(B' β₀ * t ^ 2 / 2) * H β₀ t + H' β₀ t)) (Ioi c) ∧
    HasDerivAt (fun β => ∫ t in Ioi c, gw (B β) t * H β t)
      (∫ t in Ioi c, gw (B β₀) t * (-(B' β₀ * t ^ 2 / 2) * H β₀ t + H' β₀ t)) β₀ := by
  have hβ₀ : β₀ ∈ ball β₀ δ := mem_ball_self hδ
  have hKB' : 0 ≤ KB' := le_trans (abs_nonneg _) (hB'b β₀ hβ₀)
  have hKH : 0 ≤ KH := by
    have h := hHb β₀ hβ₀ c (mem_Ici.mpr le_rfl)
    have h1 : 0 < (1 + c) ^ 2 := by positivity
    by_contra hneg; push Not at hneg
    have := mul_neg_of_neg_of_pos hneg h1
    linarith [abs_nonneg (H β₀ c)]
  have hKH' : 0 ≤ KH' := by
    have h := hH'b β₀ hβ₀ c (mem_Ici.mpr le_rfl)
    have h1 : 0 < (1 + c) ^ 2 := by positivity
    by_contra hneg; push Not at hneg
    have := mul_neg_of_neg_of_pos hneg h1
    linarith [abs_nonneg (H' β₀ c)]
  have hpoly : IntegrableOn (fun t : ℝ => (1 + t) ^ 4 * gw b t) (Ioi c) := by
    have h := integrableOn_poly_gw' (r := 4) (b := b) (by norm_num) hb
    have h' : IntegrableOn (fun t : ℝ => (1 + t) ^ 4 * gw b t) (Ioi 0) := by
      refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
      have e : (1 + x) ^ (4 : ℝ) = (1 + x) ^ (4 : ℕ) := by rw [← Real.rpow_natCast]; norm_num
      simp only [e]
    exact h'.mono_set (Ioi_subset_Ioi hc)
  have hFc : ∀ β ∈ ball β₀ δ, ContinuousOn (fun t => gw (B β) t * H β t) (Ioi c) :=
    fun β hβ => (continuous_gw _).continuousOn.mul ((hHc β hβ).mono Ioi_subset_Ici_self)
  have hmeas : ∀ᶠ β in 𝓝 β₀, AEStronglyMeasurable (fun t => gw (B β) t * H β t)
      (volume.restrict (Ioi c)) := by
    filter_upwards [ball_mem_nhds β₀ hδ] with β hβ
    exact (hFc β hβ).aestronglyMeasurable measurableSet_Ioi
  have hint : Integrable (fun t => gw (B β₀) t * H β₀ t) (volume.restrict (Ioi c)) := by
    refine Integrable.mono' (hpoly.const_mul KH) ((hFc β₀ hβ₀).aestronglyMeasurable
      measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := le_trans hc (le_of_lt ht)
    have hg0 := gw_pos (B β₀) t
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hg0]
    have h1 := hHb β₀ hβ₀ t (mem_Ici.mpr (le_of_lt (mem_Ioi.mp ht)))
    have h2 : (1 + t) ^ 2 ≤ (1 + t) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hgb := gw_anti (t := t) (hBb β₀ hβ₀)
    calc gw (B β₀) t * |H β₀ t| ≤ gw b t * (KH * (1 + t) ^ 4) :=
          mul_le_mul hgb (h1.trans (mul_le_mul_of_nonneg_left h2 hKH)) (abs_nonneg _)
            (gw_pos b t).le
      _ = KH * ((1 + t) ^ 4 * gw b t) := by ring
  have hmeas' : AEStronglyMeasurable
      (fun t => gw (B β₀) t * (-(B' β₀ * t ^ 2 / 2) * H β₀ t + H' β₀ t))
      (volume.restrict (Ioi c)) := by
    have hH' : AEStronglyMeasurable (H' β₀) (volume.restrict (Ioi c)) :=
      aesm_param_deriv measurableSet_Ioi hδ (fun t ht => hH β₀ hβ₀ t (mem_Ici.mpr (le_of_lt (mem_Ioi.mp ht))))
        (fun β hβ => (hHc β hβ).mono Ioi_subset_Ici_self)
    have hc1 : ContinuousOn (fun t => -(B' β₀ * t ^ 2 / 2) * H β₀ t) (Ioi c) :=
      ((by fun_prop : Continuous fun t : ℝ => -(B' β₀ * t ^ 2 / 2)).continuousOn).mul
        ((hHc β₀ hβ₀).mono Ioi_subset_Ici_self)
    exact (continuous_gw _).aestronglyMeasurable.mul
      ((hc1.aestronglyMeasurable measurableSet_Ioi).add hH')
  have hbound : ∀ᵐ t ∂(volume.restrict (Ioi c)), ∀ β ∈ ball β₀ δ,
      ‖gw (B β) t * (-(B' β * t ^ 2 / 2) * H β t + H' β t)‖ ≤
        (KB' / 2 * KH + KH') * ((1 + t) ^ 4 * gw b t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht β hβ
    have ht0 : 0 ≤ t := le_trans hc (le_of_lt ht)
    have hg0 := gw_pos (B β) t
    have hgb := gw_anti (t := t) (hBb β hβ)
    have ht2 : t ^ 2 ≤ (1 + t) ^ 2 := pow_le_pow_left₀ ht0 (by linarith) 2
    have h24 : (1 + t) ^ 2 ≤ (1 + t) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h1 : |B' β * t ^ 2 / 2| ≤ KB' / 2 * (1 + t) ^ 2 := by
      rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg t), abs_two]
      have := mul_le_mul (hB'b β hβ) ht2 (sq_nonneg t) hKB'
      linarith
    have h2 : |-(B' β * t ^ 2 / 2) * H β t + H' β t| ≤ (KB' / 2 * KH + KH') * (1 + t) ^ 4 := by
      calc |-(B' β * t ^ 2 / 2) * H β t + H' β t|
          ≤ |-(B' β * t ^ 2 / 2) * H β t| + |H' β t| := abs_add_le _ _
        _ = |B' β * t ^ 2 / 2| * |H β t| + |H' β t| := by rw [abs_mul, abs_neg]
        _ ≤ KB' / 2 * (1 + t) ^ 2 * (KH * (1 + t) ^ 2) + KH' * (1 + t) ^ 2 :=
            add_le_add (mul_le_mul h1 (hHb β hβ t (mem_Ici.mpr (le_of_lt (mem_Ioi.mp ht)))) (abs_nonneg _) (by positivity))
              (hH'b β hβ t (mem_Ici.mpr (le_of_lt (mem_Ioi.mp ht))))
        _ ≤ (KB' / 2 * KH + KH') * (1 + t) ^ 4 := by
            have e : KB' / 2 * (1 + t) ^ 2 * (KH * (1 + t) ^ 2) = KB' / 2 * KH * (1 + t) ^ 4 := by
              ring
            rw [e]
            have := mul_le_mul_of_nonneg_left h24 hKH'
            nlinarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hg0]
    calc gw (B β) t * |-(B' β * t ^ 2 / 2) * H β t + H' β t|
        ≤ gw b t * ((KB' / 2 * KH + KH') * (1 + t) ^ 4) :=
          mul_le_mul hgb h2 (abs_nonneg _) (gw_pos b t).le
      _ = (KB' / 2 * KH + KH') * ((1 + t) ^ 4 * gw b t) := by ring
  have hbint : Integrable (fun t => (KB' / 2 * KH + KH') * ((1 + t) ^ 4 * gw b t))
      (volume.restrict (Ioi c)) := hpoly.const_mul _
  have hdiff : ∀ᵐ t ∂(volume.restrict (Ioi c)), ∀ β ∈ ball β₀ δ,
      HasDerivAt (fun β => gw (B β) t * H β t)
        (gw (B β) t * (-(B' β * t ^ 2 / 2) * H β t + H' β t)) β := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht β hβ
    have h := (hasDerivAt_gw_param (t := t) (hB β hβ)).fun_mul (hH β hβ t (mem_Ici.mpr (le_of_lt (mem_Ioi.mp ht))))
    convert h using 1
    ring
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun β t => gw (B β) t * H β t)
    (F' := fun β t => gw (B β) t * (-(B' β * t ^ 2 / 2) * H β t + H' β t))
    (ball_mem_nhds β₀ hδ) hmeas hint hmeas' hbound hbint hdiff

/-- A Gaussian kills linear growth: `e^{-AX²/2}g(X) → 0` when `|g(X)| ≤ C(1 + X)`. -/
lemma gw_mul_tendsto_zero {A C : ℝ} {g : ℝ → ℝ} (hA : 1 ≤ A) (hC : 0 ≤ C)
    (hg : ∀ X ≥ 1, |g X| ≤ C * (1 + X)) : Tendsto (fun X => gw A X * g X) atTop (𝓝 0) := by
  have hlim : Tendsto (fun X : ℝ => 4 * C / X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with X hX
  have hX0 : 0 < X := by linarith
  have hg0 := gw_pos A X
  have hgw : gw A X ≤ 2 / (A * X ^ 2) := by
    unfold gw
    have h1 := Real.add_one_le_exp (A * X ^ 2 / 2)
    have h2 : 0 < A * X ^ 2 := by positivity
    rw [le_div_iff₀ h2, show -(A * X ^ 2) / 2 = -(A * X ^ 2 / 2) by ring, Real.exp_neg,
      ← div_eq_inv_mul, div_le_iff₀ (exp_pos _)]
    linarith
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hg0]
  have h3 : 2 / (A * X ^ 2) ≤ 2 / X ^ 2 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    nlinarith
  calc gw A X * |g X| ≤ 2 / X ^ 2 * (C * (1 + X)) :=
        mul_le_mul (hgw.trans h3) (hg X hX) (abs_nonneg _) (by positivity)
    _ ≤ 2 / X ^ 2 * (C * (2 * X)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ hC; linarith
    _ = 4 * C / X := by field_simp; ring

set_option maxHeartbeats 16000000 in
/-- **The total fluxes vanish**: `∫_0^∞ m(2a - r) = 0` and `∫_0^∞ m_ν(r - μf/ν) = 0` (with the
integrands integrable), since `m w'(X) → 0` and `m_ν f'(X) → 0`. -/
theorem total_flux_zero (hF : ColdFamily K K') :
    ∃ β₁ : ℝ, ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      IntegrableOn (fun t => gw (famA K K' ν β) t * (2 * famA K K' ν β - profR K K' ν β t))
        (Ioi 0) ∧
      ∫ t in Ioi 0, gw (famA K K' ν β) t * (2 * famA K K' ν β - profR K K' ν β t) = 0 ∧
      IntegrableOn (fun t => gw (famA K K' ν β / ν) t *
        (profR K K' ν β t - famMu K K' ν β * profF K K' ν β t / ν)) (Ioi 0) ∧
      ∫ t in Ioi 0, gw (famA K K' ν β / ν) t *
        (profR K K' ν β t - famMu K K' ν β * profF K K' ν β t / ν) = 0 := by
  obtain ⟨βp, hβp, hP⟩ := fam_point hF
  obtain ⟨C₁, hC₁, βa, hFa⟩ := Fa_family hF
  refine ⟨max βp βa, fun β hβ ν hν => ?_⟩
  have hbp : βp ≤ β := le_trans (le_max_left _ _) hβ
  have hba : βa ≤ β := le_trans (le_max_right _ _) hβ
  obtain ⟨ha5, -, -, -, -, -, -, hμ0, hμle, -, -, hfenv, hRb, hP0, hPle, hFc, hRc, hrw, hrf⟩ :=
    hP β hbp ν hν
  obtain ⟨hpt, -, -⟩ := hFa β hba ν hν
  have hν0 : 0 < ν := by linarith [hν.1]
  have hν2 : 1 / ν ≤ 2 := by rw [div_le_iff₀ hν0]; linarith [hν.1]
  set A := famA K K' ν β with hAdef
  set μ := famMu K K' ν β with hμdef
  set P := Pstar A with hPdef
  have hA1 : 1 ≤ A := by linarith
  have hA0 : 0 < A := by linarith
  set K0 := 4 * A * exp A + 4 with hK0
  have hK00 : 0 ≤ K0 := by positivity
  have hb0 : 0 < A / ν := by positivity
  have hpt' : ∀ x, 0 ≤ x → |x * asmF' K K' β ν (mZero K K' β ν) x| ≤ 30 * P * (1 + x) ∧
      |x * asmW' K K' β ν (mZero K K' β ν) x + 2| ≤ 30 * P * (1 + x) := hpt
  -- polynomial-Gaussian integrability
  have hpolyA : IntegrableOn (fun t : ℝ => (1 + t) ^ 4 * gw A t) (Ioi 0) := by
    have h := integrableOn_poly_gw' (r := 4) (b := A) (by norm_num) hA0
    refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
    have e : (1 + x) ^ (4 : ℝ) = (1 + x) ^ (4 : ℕ) := by rw [← Real.rpow_natCast]; norm_num
    simp only [e]
  have hpolyν : IntegrableOn (fun t : ℝ => (1 + t) ^ 4 * gw (A / ν) t) (Ioi 0) := by
    have h := integrableOn_poly_gw' (r := 4) (b := A / ν) (by norm_num) hb0
    refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
    have e : (1 + x) ^ (4 : ℝ) = (1 + x) ^ (4 : ℕ) := by rw [← Real.rpow_natCast]; norm_num
    simp only [e]
  -- the integrands are integrable
  have hIw : IntegrableOn (fun t => gw A t * (2 * A - profR K K' ν β t)) (Ioi 0) := by
    refine Integrable.mono' (hpolyA.const_mul (2 * A + exp (2 * A) * K0))
      (((continuous_gw A).continuousOn.mul (continuousOn_const.sub
        (hRc.mono Ioi_subset_Ici_self))).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := le_of_lt ht
    obtain ⟨hR0, hR1⟩ := hRb t ht0
    have hg0 := gw_pos A t
    have h14 : 1 ≤ (1 + t) ^ 4 := one_le_pow₀ (by linarith)
    have hlin : 1 + t ≤ (1 + t) ^ 4 := by
      calc 1 + t = (1 + t) ^ 1 := (pow_one _).symm
        _ ≤ (1 + t) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hg0]
    have h2 : |2 * A - profR K K' ν β t| ≤ (2 * A + exp (2 * A) * K0) * (1 + t) ^ 4 := by
      have h3 : profR K K' ν β t ≤ exp (2 * A) * K0 * (1 + t) := by
        refine hR1.trans ?_
        have hin : 4 * A * exp A + 4 + 4 * t ≤ K0 * (1 + t) := by
          have : 0 ≤ 4 * A * exp A * t := by positivity
          rw [hK0]; nlinarith
        calc exp (2 * A) * (4 * A * exp A + 4 + 4 * t) ≤ exp (2 * A) * (K0 * (1 + t)) :=
              mul_le_mul_of_nonneg_left hin (exp_pos _).le
          _ = exp (2 * A) * K0 * (1 + t) := by ring
      have h4 : exp (2 * A) * K0 * (1 + t) ≤ exp (2 * A) * K0 * (1 + t) ^ 4 :=
        mul_le_mul_of_nonneg_left hlin (by positivity)
      have h5 : 2 * A ≤ 2 * A * (1 + t) ^ 4 := le_mul_of_one_le_right (by positivity) h14
      rw [abs_le]; constructor <;> nlinarith
    calc gw A t * |2 * A - profR K K' ν β t| ≤ gw A t * ((2 * A + exp (2 * A) * K0) * (1 + t) ^ 4) :=
          mul_le_mul_of_nonneg_left h2 hg0.le
      _ = (2 * A + exp (2 * A) * K0) * ((1 + t) ^ 4 * gw A t) := by ring
  have hIf : IntegrableOn (fun t => gw (A / ν) t * (profR K K' ν β t - μ * profF K K' ν β t / ν))
      (Ioi 0) := by
    refine Integrable.mono' (hpolyν.const_mul (exp (2 * A) * K0 + 2 * μ * K0))
      (((continuous_gw (A / ν)).continuousOn.mul ((hRc.mono Ioi_subset_Ici_self).sub
        ((continuousOn_const.mul (hFc.mono Ioi_subset_Ici_self)).div_const ν))).aestronglyMeasurable
          measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := le_of_lt ht
    obtain ⟨hR0, hR1⟩ := hRb t ht0
    obtain ⟨hF0, hF1⟩ := hfenv t ht0
    have hg0 := gw_pos (A / ν) t
    have hlin : 1 + t ≤ (1 + t) ^ 4 := by
      calc 1 + t = (1 + t) ^ 1 := (pow_one _).symm
        _ ≤ (1 + t) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hF2 : profF K K' ν β t ≤ K0 * (1 + t) := by
      refine hF1.trans ?_
      rw [hK0]; nlinarith [exp_pos A]
    have hR2 : profR K K' ν β t ≤ exp (2 * A) * K0 * (1 + t) := by
      refine hR1.trans ?_
      have hin : 4 * A * exp A + 4 + 4 * t ≤ K0 * (1 + t) := by
        have : 0 ≤ 4 * A * exp A * t := by positivity
        rw [hK0]; nlinarith
      calc exp (2 * A) * (4 * A * exp A + 4 + 4 * t) ≤ exp (2 * A) * (K0 * (1 + t)) :=
            mul_le_mul_of_nonneg_left hin (exp_pos _).le
        _ = exp (2 * A) * K0 * (1 + t) := by ring
    have hμF : μ * profF K K' ν β t / ν ≤ 2 * μ * K0 * (1 + t) := by
      rw [div_eq_mul_one_div]
      have := mul_le_mul_of_nonneg_left hF2 hμ0.le
      calc μ * profF K K' ν β t * (1 / ν) ≤ μ * (K0 * (1 + t)) * 2 :=
            mul_le_mul this hν2 (by positivity) (by positivity)
        _ = 2 * μ * K0 * (1 + t) := by ring
    have hμF0 : 0 ≤ μ * profF K K' ν β t / ν := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hg0]
    have h2 : |profR K K' ν β t - μ * profF K K' ν β t / ν| ≤
        (exp (2 * A) * K0 + 2 * μ * K0) * (1 + t) ^ 4 := by
      have h3 : (exp (2 * A) * K0 + 2 * μ * K0) * (1 + t) ≤
          (exp (2 * A) * K0 + 2 * μ * K0) * (1 + t) ^ 4 :=
        mul_le_mul_of_nonneg_left hlin (by positivity)
      rw [abs_le]; constructor <;> nlinarith
    calc gw (A / ν) t * |profR K K' ν β t - μ * profF K K' ν β t / ν|
        ≤ gw (A / ν) t * ((exp (2 * A) * K0 + 2 * μ * K0) * (1 + t) ^ 4) :=
          mul_le_mul_of_nonneg_left h2 hg0.le
      _ = (exp (2 * A) * K0 + 2 * μ * K0) * ((1 + t) ^ 4 * gw (A / ν) t) := by ring
  -- the fluxes vanish at infinity
  have hw_lim : Tendsto (fun X => gw A X * asmW' K K' β ν (mZero K K' β ν) X) atTop (𝓝 0) := by
    apply gw_mul_tendsto_zero hA1 (C := 30 * P + 2) (by positivity)
    intro X hX
    obtain ⟨-, hv⟩ := hpt' X (by linarith)
    have hX0 : 0 < X := by linarith
    have h1 : |X * asmW' K K' β ν (mZero K K' β ν) X| ≤ 30 * P * (1 + X) + 2 := by
      have := abs_sub (X * asmW' K K' β ν (mZero K K' β ν) X + 2) 2
      simp only [add_sub_cancel_right] at this
      rw [abs_two] at this; linarith
    rw [abs_mul, abs_of_pos hX0] at h1
    have h2 : |asmW' K K' β ν (mZero K K' β ν) X| ≤ 30 * P * (1 + X) + 2 := by
      have := mul_le_mul_of_nonneg_right hX (abs_nonneg (asmW' K K' β ν (mZero K K' β ν) X))
      linarith
    calc _ ≤ 30 * P * (1 + X) + 2 := h2
      _ ≤ (30 * P + 2) * (1 + X) := by nlinarith
  have hf_lim : Tendsto (fun X => gw (A / ν) X * asmF' K K' β ν (mZero K K' β ν) X) atTop (𝓝 0) := by
    have hA1' : 1 ≤ A / ν := by rw [le_div_iff₀ hν0]; nlinarith [hν.2]
    apply gw_mul_tendsto_zero hA1' (C := 30 * P) (by positivity)
    intro X hX
    obtain ⟨hu, -⟩ := hpt' X (by linarith)
    have hX0 : 0 < X := by linarith
    rw [abs_mul, abs_of_pos hX0] at hu
    have := mul_le_mul_of_nonneg_right hX (abs_nonneg (asmF' K K' β ν (mZero K K' β ν) X))
    linarith
  -- identify the limits
  have hw1 := intervalIntegral_tendsto_integral_Ioi (μ := volume) (l := atTop) (b := id) 0 hIw
    tendsto_id
  have hw2 : Tendsto (fun X => ∫ t in (0 : ℝ)..id X, gw A t * (2 * A - profR K K' ν β t)) atTop
      (𝓝 0) := by
    refine hw_lim.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with X hX
    exact hrw X hX
  have hf1 := intervalIntegral_tendsto_integral_Ioi (μ := volume) (l := atTop) (b := id) 0 hIf
    tendsto_id
  have hf2 : Tendsto (fun X => ∫ t in (0 : ℝ)..id X, gw (A / ν) t *
      (profR K K' ν β t - μ * profF K K' ν β t / ν)) atTop (𝓝 0) := by
    refine hf_lim.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with X hX
    exact hrf X hX
  exact ⟨hIw, tendsto_nhds_unique hw1 hw2, hIf, tendsto_nhds_unique hf1 hf2⟩

end ThermoBlowup
