/-
# Lemma `hotregv4:Frechet`, Part II: temperature map `𝒯`, Taylor remainder, and `C^{1,1}` fixed point

Completes Lemma `hotregv4:Frechet` (`paper.txt` lines 1542–1565):
* `CWDeriv.of_hotS_isC1LipAt` and `CWDeriv.exp_neg_integral`: weighted `C^{1,1}` calculus for
  `exp(-∫₀^y ρ)` of weight `(1 + y)^{3/4}` from `ρ` of weight `1 / (1 + t)` and the power
  comparison envelope `exp(-∫₀^y ρ) ≤ C_f (1 + y)^{1/4}`.
* `hotFuel_ode_and_envelope`: any fixed point `η` of `hotSMap` at an admissible `(q, ψ)` yields a
  classical `C²` fuel solution of polynomial growth on `[R, ∞)`, so `htail_comparison` gives
  `exp(-∫₀^y (ρ_r + σ)) ≤ (1 + y)^{1/4}` for all `y ≥ 0`.
* `isC1LipAt_hotTMap`: the temperature operator `hotTMap ν c₀ β σ_fix : HotParam × HotW → HotW`
  is `IsC1LipAt` (continuously Fréchet differentiable with locally Lipschitz Fréchet derivative),
  yielding the quadratic Taylor remainder bound
  `‖𝒯(q + h_q, ω + h_ω) - 𝒯(q, ω) - D𝒯(q, ω)[h]‖ ≤ C_* (‖h_q‖ + ‖h_ω‖)²`.
* `exists_hotOmegaFix_isC1LipAt` and **`hotregv4_Frechet`**: at any `HotReg` parameter point `q₀`,
  the contraction theorem legitimately yields a local `C^{1,1}` (hence `ContDiffOn ℝ 1` with
  locally Lipschitz Fréchet derivative) hot temperature fixed point `q ↦ ψ_*(q) ∈ HotW` together
  with `q ↦ σ_*(q), ρ_*(q) ∈ HotS`, matching every clause of Lemma `hotregv4:Frechet`.
-/
import ThermoBlowup.ProfileC1_4

open Real Set Filter Topology Metric MeasureTheory intervalIntegral BoundedContinuousFunction
open scoped ContDiff Classical

namespace ThermoBlowup.ProfileC1

/-! ### Elementary logarithmic and power bounds -/

lemma log_one_add_le_four_rpow {y : ℝ} (hy : 0 ≤ y) :
    log (1 + y) ≤ 4 * (1 + y) ^ (1 / 4 : ℝ) := by
  have h1y : 0 < 1 + y := by linarith
  have hu : 0 < (1 + y) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos h1y _
  have hlog : log ((1 + y) ^ (1 / 4 : ℝ)) ≤ (1 + y) ^ (1 / 4 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos hu
  rw [Real.log_rpow h1y] at hlog
  linarith

lemma one_add_log_sq_le_25_rpow {y : ℝ} (hy : 0 ≤ y) :
    (1 + log (1 + y)) ^ 2 ≤ 25 * (1 + y) ^ (1 / 2 : ℝ) := by
  have h1y : 1 ≤ 1 + y := by linarith
  have h1 : 1 ≤ (1 + y) ^ (1 / 4 : ℝ) := Real.one_le_rpow h1y (by norm_num)
  have h2 := log_one_add_le_four_rpow hy
  have hsum : 1 + log (1 + y) ≤ 5 * (1 + y) ^ (1 / 4 : ℝ) := by linarith
  have hnn : 0 ≤ 1 + log (1 + y) := by linarith [Real.log_nonneg h1y]
  have hsq := pow_le_pow_left₀ hnn hsum 2
  have hpow : ((1 + y) ^ (1 / 4 : ℝ)) ^ 2 = (1 + y) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  calc (1 + log (1 + y)) ^ 2 ≤ (5 * (1 + y) ^ (1 / 4 : ℝ)) ^ 2 := hsq
    _ = 25 * ((1 + y) ^ (1 / 4 : ℝ)) ^ 2 := by ring
    _ = 25 * (1 + y) ^ (1 / 2 : ℝ) := by rw [hpow]

lemma integral_inv_one_add {y : ℝ} (hy : 0 ≤ y) :
    ∫ t in (0 : ℝ)..y, 1 / (1 + t) = log (1 + y) := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) y, HasDerivAt (fun u : ℝ => log (1 + u)) (1 / (1 + t)) t := by
    intro t ht
    rw [uIcc_of_le hy] at ht
    have h1t : (0 : ℝ) < 1 + t := by linarith [ht.1]
    have h := ((hasDerivAt_id' t).const_add (1 : ℝ)).log h1t.ne'
    refine h.congr_deriv ?_
    ring
  have hint : IntervalIntegrable (fun t : ℝ => 1 / (1 + t)) volume 0 y := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hy]
    exact continuousOn_const.div (continuousOn_const.add continuousOn_id)
      (fun t ht => (by linarith [ht.1] : (0 : ℝ) < 1 + t).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  simp

/-! ### `CWDeriv` helpers for `HotS`-valued `IsC1LipAt` maps and `exp(-∫₀^y ρ)` -/

section CWDerivExtra

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- If `Φ : X → HotS` is `IsC1LipAt` at `p₀`, then `p ↦ hotSig (Φ p) t = Φ(p)(t) / (1 + t)` has
`CWDeriv` of weight `1 / (1 + t)` around `p₀`. -/
lemma CWDeriv.of_hotS_isC1LipAt {Φ : X → HotS} {p₀ : X} (hΦ : IsC1LipAt Φ p₀) :
    ∃ r > 0, CWDeriv p₀ r (fun p t => hotSig (Φ p) t) (fun t => 1 / (1 + t)) := by
  obtain ⟨r₁, hr₁, K, hK⟩ := hΦ.exists_lipschitzOn
  obtain ⟨r, hr, L, hdiff, hlip⟩ := hΦ
  set r₀ := min r r₁
  have hr₀ : 0 < r₀ := lt_min hr hr₁
  have hsub : ball p₀ r₀ ⊆ ball p₀ r := ball_subset_ball (min_le_left _ _)
  have hsub₁ : ball p₀ r₀ ⊆ ball p₀ r₁ := ball_subset_ball (min_le_right _ _)
  let DΦ : X → X → ℝ → ℝ := fun p v t => hotSig (fderiv ℝ Φ p v) t
  refine ⟨r₀, hr₀, DΦ, ⟨hr₀, fun t ht => by positivity, ?_, ?_, ?_⟩,
    fun p _ => (continuous_hotSig (Φ p)).continuousOn,
    fun p _ v => (continuous_hotSig (fderiv ℝ Φ p v)).continuousOn⟩
  · intro p _ t _
    exact ⟨fun v₁ v₂ => by dsimp only [DΦ]; rw [map_add]; exact (hotSig_isLinear t).map_add _ _,
           fun c v => by dsimp only [DΦ]; rw [map_smul]; exact (hotSig_isLinear t).map_smul c _⟩
  · intro p _ v hs t ht s hsm
    have hmem : p + s • v ∈ ball p₀ r := hsub (hs s hsm)
    have hline : HasDerivAt (fun τ : ℝ => p + τ • v) v s := by
      simpa using ((hasDerivAt_id' s).smul_const v).const_add p
    have hdΦ : HasDerivAt (fun τ : ℝ => Φ (p + τ • v)) (fderiv ℝ Φ (p + s • v) v) s :=
      (hdiff _ hmem).hasFDerivAt.comp_hasDerivAt s hline
    let ev : HotS →L[ℝ] ℝ :=
      ((1 + max 0 t)⁻¹) • BoundedContinuousFunction.evalCLM ℝ (⟨max 0 t, le_max_left 0 t⟩ : Ici (0 : ℝ))
    have hev : ∀ η : HotS, ev η = hotSig η t := fun η => by
      dsimp only [ev, hotSig]
      simp [BoundedContinuousFunction.evalCLM_apply, div_eq_inv_mul]
    have hcomp := ev.hasFDerivAt.comp_hasDerivAt s hdΦ
    simpa only [Function.comp_def, hev] using hcomp
  · set M₀ : ℝ := ‖Φ p₀‖ + (K : ℝ) * r₀
    set M₁ : ℝ := ‖fderiv ℝ Φ p₀‖ + (L : ℝ) * r₀
    set M₂ : ℝ := (L : ℝ)
    refine ⟨M₀, M₁, M₂, by positivity, by positivity, L.coe_nonneg, ?_, ?_, ?_⟩
    · intro p hp t ht
      have hdist : dist (Φ p) (Φ p₀) ≤ (K : ℝ) * dist p p₀ :=
        hK.dist_le_mul p (hsub₁ hp) p₀ (mem_ball_self hr₁)
      have hnorm : ‖Φ p‖ ≤ M₀ := by
        have h1 : ‖Φ p‖ ≤ ‖Φ p - Φ p₀‖ + ‖Φ p₀‖ := by
          simpa [sub_add_cancel] using norm_add_le (Φ p - Φ p₀) (Φ p₀)
        rw [dist_eq_norm (Φ p)] at hdist
        have h2 : dist p p₀ < r₀ := mem_ball.mp hp
        have h3 : (K : ℝ) * dist p p₀ ≤ (K : ℝ) * r₀ :=
          mul_le_mul_of_nonneg_left h2.le K.coe_nonneg
        dsimp only [M₀]; linarith
      calc |hotSig (Φ p) t| ≤ ‖Φ p‖ / (1 + t) := abs_hotSig_le (Φ p) ht
        _ ≤ M₀ / (1 + t) := div_le_div_of_nonneg_right hnorm (by linarith)
        _ = M₀ * (1 / (1 + t)) := by ring
    · intro p hp v t ht
      have hdist : dist (fderiv ℝ Φ p) (fderiv ℝ Φ p₀) ≤ (L : ℝ) * dist p p₀ :=
        hlip.dist_le_mul p (hsub hp) p₀ (mem_ball_self hr)
      have hnorm : ‖fderiv ℝ Φ p‖ ≤ M₁ := by
        have h1 : ‖fderiv ℝ Φ p‖ ≤ ‖fderiv ℝ Φ p - fderiv ℝ Φ p₀‖ + ‖fderiv ℝ Φ p₀‖ := by
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
          calc ‖fderiv ℝ Φ p v‖
              = ‖(fderiv ℝ Φ p - fderiv ℝ Φ p₀) v + fderiv ℝ Φ p₀ v‖ := by
                rw [FunLike.coe_sub, Pi.sub_apply, sub_add_cancel]
            _ ≤ ‖(fderiv ℝ Φ p - fderiv ℝ Φ p₀) v‖ + ‖fderiv ℝ Φ p₀ v‖ := norm_add_le _ _
            _ ≤ ‖fderiv ℝ Φ p - fderiv ℝ Φ p₀‖ * ‖v‖ + ‖fderiv ℝ Φ p₀‖ * ‖v‖ :=
                add_le_add (ContinuousLinearMap.le_opNorm _ v) (ContinuousLinearMap.le_opNorm _ v)
            _ = (‖fderiv ℝ Φ p - fderiv ℝ Φ p₀‖ + ‖fderiv ℝ Φ p₀‖) * ‖v‖ := by ring
        rw [dist_eq_norm (fderiv ℝ Φ p)] at hdist
        have h2 : dist p p₀ < r₀ := mem_ball.mp hp
        have h3 : (L : ℝ) * dist p p₀ ≤ (L : ℝ) * r₀ :=
          mul_le_mul_of_nonneg_left h2.le L.coe_nonneg
        dsimp only [M₁]; linarith
      have hv : ‖fderiv ℝ Φ p v‖ ≤ M₁ * ‖v‖ :=
        (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg v))
      calc |DΦ p v t| ≤ ‖fderiv ℝ Φ p v‖ / (1 + t) := abs_hotSig_le _ ht
        _ ≤ (M₁ * ‖v‖) / (1 + t) := div_le_div_of_nonneg_right hv (by linarith)
        _ = M₁ * (1 / (1 + t)) * ‖v‖ := by ring
    · intro p₁ hp₁ p₂ hp₂ v t ht
      have hsub_sig : DΦ p₁ v t - DΦ p₂ v t = hotSig ((fderiv ℝ Φ p₁ - fderiv ℝ Φ p₂) v) t := by
        dsimp only [DΦ]
        have := (hotSig_isLinear t).map_add (fderiv ℝ Φ p₁ v) (-(fderiv ℝ Φ p₂ v))
        have hneg : hotSig (-(fderiv ℝ Φ p₂ v)) t = -hotSig (fderiv ℝ Φ p₂ v) t := by
          simpa using (hotSig_isLinear t).map_smul (-1 : ℝ) (fderiv ℝ Φ p₂ v)
        rw [FunLike.coe_sub, Pi.sub_apply, sub_eq_add_neg, sub_eq_add_neg, this, hneg]
      rw [hsub_sig]
      have hdist : ‖fderiv ℝ Φ p₁ - fderiv ℝ Φ p₂‖ ≤ M₂ * ‖p₁ - p₂‖ := by
        simpa [dist_eq_norm] using hlip.dist_le_mul p₁ (hsub hp₁) p₂ (hsub hp₂)
      have hv : ‖(fderiv ℝ Φ p₁ - fderiv ℝ Φ p₂) v‖ ≤ M₂ * ‖p₁ - p₂‖ * ‖v‖ :=
        (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right hdist (norm_nonneg v))
      calc |hotSig ((fderiv ℝ Φ p₁ - fderiv ℝ Φ p₂) v) t|
          ≤ ‖(fderiv ℝ Φ p₁ - fderiv ℝ Φ p₂) v‖ / (1 + t) := abs_hotSig_le _ ht
        _ ≤ (M₂ * ‖p₁ - p₂‖ * ‖v‖) / (1 + t) := div_le_div_of_nonneg_right hv (by linarith)
        _ = M₂ * (1 / (1 + t)) * ‖p₁ - p₂‖ * ‖v‖ := by ring

set_option maxHeartbeats 600000 in
/-- **Weighted `C^{1,1}` regularity of the fuel exponential `F(p, y) = exp(-∫₀^y ρ(p, t) dt)`**:
if `ρ` has `CWDeriv` of weight `1 / (1 + t)` and `F(p, y) ≤ C_f (1 + y)^{1/4}` on `ball p₀ r`,
then `F` has `CWDeriv` of weight `(1 + y)^{3/4}` on `ball p₀ r`. -/
lemma CWDeriv.exp_neg_integral {p₀ : X} {r Cf : ℝ} {ρ : X → ℝ → ℝ}
    (hρ : CWDeriv p₀ r ρ (fun t => 1 / (1 + t))) (hCf : 0 ≤ Cf)
    (hF_env : ∀ p ∈ ball p₀ r, ∀ y ≥ (0 : ℝ),
      exp (-∫ t in (0 : ℝ)..y, ρ p t) ≤ Cf * (1 + y) ^ (1 / 4 : ℝ)) :
    CWDeriv p₀ r (fun p y => exp (-∫ t in (0 : ℝ)..y, ρ p t)) (fun y => (1 + y) ^ (3 / 4 : ℝ)) := by
  obtain ⟨Dρ, hWρ, hρc, hDρc⟩ := hρ
  obtain ⟨M₀, M₁, M₂, hM₀, hM₁, hM₂, b0, b1, b2⟩ := hWρ.hbd
  let J : X → ℝ → ℝ := fun p y => ∫ t in (0 : ℝ)..y, ρ p t
  let DJ : X → X → ℝ → ℝ := fun p v y => ∫ t in (0 : ℝ)..y, Dρ p v t
  let F : X → ℝ → ℝ := fun p y => exp (-J p y)
  let DF : X → X → ℝ → ℝ := fun p v y => F p y * (-DJ p v y)
  have hWint : ∀ a b : ℝ, 0 ≤ a → a ≤ b → IntervalIntegrable (fun t : ℝ => 1 / (1 + t)) volume a b := by
    intro a b ha hab
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    exact continuousOn_const.div (continuousOn_const.add continuousOn_id)
      (fun t ht => (by linarith [ha, ht.1] : (0 : ℝ) < 1 + t).ne')
  have hDρ_int : ∀ p ∈ ball p₀ r, ∀ v : X, ∀ {y : ℝ}, 0 ≤ y → IntervalIntegrable (Dρ p v) volume 0 y :=
    fun p hp v y hy => ((hDρc p hp v).mono (by rw [uIcc_of_le hy]; exact Icc_subset_Ici_self)).intervalIntegrable
  -- Bounds on `DJ` and `DJ p₁ - DJ p₂` via `∫_0^y 1/(1+t) = log(1+y)`
  have hDJ_bd : ∀ p ∈ ball p₀ r, ∀ v : X, ∀ {y : ℝ}, 0 ≤ y →
      |DJ p v y| ≤ M₁ * log (1 + y) * ‖v‖ := by
    intro p hp v y hy
    dsimp only [DJ]
    have h1 : |∫ t in (0 : ℝ)..y, Dρ p v t| ≤ ∫ t in (0 : ℝ)..y, M₁ * (1 / (1 + t)) * ‖v‖ := by
      have h := intervalIntegral.norm_integral_le_of_norm_le hy
        (f := Dρ p v) (g := fun t => M₁ * (1 / (1 + t)) * ‖v‖)
        (Eventually.of_forall fun t ht => by
          rw [Real.norm_eq_abs]; exact b1 p hp v t ht.1.le)
        (((hWint 0 y le_rfl hy).const_mul M₁).mul_const ‖v‖)
      simpa [Real.norm_eq_abs] using h
    have h2 : (∫ t in (0 : ℝ)..y, M₁ * (1 / (1 + t)) * ‖v‖) = M₁ * log (1 + y) * ‖v‖ := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
        integral_inv_one_add hy]
    linarith
  have hDJ_lip : ∀ p₁ ∈ ball p₀ r, ∀ p₂ ∈ ball p₀ r, ∀ v : X, ∀ {y : ℝ}, 0 ≤ y →
      |DJ p₁ v y - DJ p₂ v y| ≤ M₂ * log (1 + y) * ‖p₁ - p₂‖ * ‖v‖ := by
    intro p₁ hp₁ p₂ hp₂ v y hy
    dsimp only [DJ]
    rw [← intervalIntegral.integral_sub (hDρ_int p₁ hp₁ v hy) (hDρ_int p₂ hp₂ v hy)]
    have h1 : |∫ t in (0 : ℝ)..y, (Dρ p₁ v t - Dρ p₂ v t)| ≤
        ∫ t in (0 : ℝ)..y, M₂ * (1 / (1 + t)) * ‖p₁ - p₂‖ * ‖v‖ := by
      have h := intervalIntegral.norm_integral_le_of_norm_le hy
        (f := fun t => Dρ p₁ v t - Dρ p₂ v t)
        (g := fun t => M₂ * (1 / (1 + t)) * ‖p₁ - p₂‖ * ‖v‖)
        (Eventually.of_forall fun t ht => by
          rw [Real.norm_eq_abs]; exact b2 p₁ hp₁ p₂ hp₂ v t ht.1.le)
        ((((hWint 0 y le_rfl hy).const_mul M₂).mul_const ‖p₁ - p₂‖).mul_const ‖v‖)
      simpa [Real.norm_eq_abs] using h
    have h2 : (∫ t in (0 : ℝ)..y, M₂ * (1 / (1 + t)) * ‖p₁ - p₂‖ * ‖v‖) =
        M₂ * log (1 + y) * ‖p₁ - p₂‖ * ‖v‖ := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_const_mul, integral_inv_one_add hy]
    linarith
  -- Segment differentiability of `F`
  have hseg : ∀ p ∈ ball p₀ r, ∀ v : X, (∀ s ∈ Icc (0 : ℝ) 1, p + s • v ∈ ball p₀ r) →
      ∀ y ≥ (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun τ : ℝ => F (p + τ • v) y) (DF (p + s • v) v y) s := by
    intro p _ v hs y hy s hsm
    have hdJ := hasDerivAt_intervalIntegral_seg hWρ hρc hDρc hWint hs le_rfl hy hsm
    exact hdJ.fun_neg.exp
  -- Lipschitz bound on `F` via MVT along the segment `[0, 1]` using `hF_env`
  have hF_lip : ∀ p₁ ∈ ball p₀ r, ∀ p₂ ∈ ball p₀ r, ∀ {y : ℝ}, 0 ≤ y →
      |F p₁ y - F p₂ y| ≤ Cf * M₁ * (1 + y) ^ (1 / 4 : ℝ) * log (1 + y) * ‖p₁ - p₂‖ := by
    intro p₁ hp₁ p₂ hp₂ y hy
    let v : X := p₁ - p₂
    have hseg_mem : ∀ s ∈ Icc (0 : ℝ) 1, p₂ + s • v ∈ ball p₀ r := by
      intro s hsm
      have hconv := (convex_ball p₀ r) hp₂ hp₁ (sub_nonneg.mpr hsm.2) hsm.1 (by ring)
      convert hconv using 1
      dsimp only [v]; rw [smul_sub, sub_smul, one_smul]; abel
    have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun τ : ℝ => F (p₂ + τ • v) y) (f' := fun τ : ℝ => DF (p₂ + τ • v) v y)
      (C := Cf * M₁ * (1 + y) ^ (1 / 4 : ℝ) * log (1 + y) * ‖v‖)
      (fun s hsm => (hseg p₂ hp₂ v hseg_mem y hy s hsm).hasDerivWithinAt)
      (fun s hsm => by
        rw [Real.norm_eq_abs]
        dsimp only [DF]
        rw [abs_mul, abs_neg, abs_of_pos (exp_pos _)]
        have hF1 := hF_env (p₂ + s • v) (hseg_mem s hsm) y hy
        have hDJ1 := hDJ_bd (p₂ + s • v) (hseg_mem s hsm) v hy
        calc F (p₂ + s • v) y * |DJ (p₂ + s • v) v y|
            ≤ (Cf * (1 + y) ^ (1 / 4 : ℝ)) * (M₁ * log (1 + y) * ‖v‖) :=
              mul_le_mul hF1 hDJ1 (abs_nonneg _) (by positivity)
          _ = Cf * M₁ * (1 + y) ^ (1 / 4 : ℝ) * log (1 + y) * ‖v‖ := by ring)
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    simpa [v, Real.norm_eq_abs] using hmv
  -- Assemble `CWDeriv` of weight `(1 + y)^{3/4}`
  refine ⟨DF, ⟨hWρ.hr, fun y hy => Real.rpow_nonneg (by linarith) _, ?_, hseg, ?_⟩, ?_, ?_⟩
  · intro p hp y hy
    refine ⟨fun v₁ v₂ => ?_, fun c v => ?_⟩
    · dsimp only [DF, DJ]
      have hadd : (∫ t in (0 : ℝ)..y, Dρ p (v₁ + v₂) t) =
          (∫ t in (0 : ℝ)..y, Dρ p v₁ t) + ∫ t in (0 : ℝ)..y, Dρ p v₂ t := by
        rw [← intervalIntegral.integral_add (hDρ_int p hp v₁ hy) (hDρ_int p hp v₂ hy)]
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le hy] at ht
        exact (hWρ.hlin p hp t ht.1).map_add v₁ v₂
      rw [hadd]; ring
    · dsimp only [DF, DJ]
      have hsmul : (∫ t in (0 : ℝ)..y, Dρ p (c • v) t) = c * ∫ t in (0 : ℝ)..y, Dρ p v t := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le hy] at ht
        simpa [smul_eq_mul] using (hWρ.hlin p hp t ht.1).map_smul c v
      rw [hsmul, smul_eq_mul]; ring
  · refine ⟨Cf, 4 * Cf * M₁, 25 * Cf * M₁ ^ 2 + 4 * Cf * M₂,
      hCf, by positivity, by positivity, ?_, ?_, ?_⟩
    · intro p hp y hy
      rw [abs_of_pos (exp_pos _)]
      have hpow : (1 + y) ^ (1 / 4 : ℝ) ≤ (1 + y) ^ (3 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      exact (hF_env p hp y hy).trans (mul_le_mul_of_nonneg_left hpow hCf)
    · intro p hp v y hy
      dsimp only [DF]
      rw [abs_mul, abs_neg, abs_of_pos (exp_pos _)]
      have hlog := log_one_add_le_four_rpow hy
      have hrp : (1 + y) ^ (1 / 4 : ℝ) * (1 + y) ^ (1 / 4 : ℝ) = (1 + y) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add (by linarith)]; norm_num
      have hpow : (1 + y) ^ (1 / 2 : ℝ) ≤ (1 + y) ^ (3 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      calc F p y * |DJ p v y|
          ≤ (Cf * (1 + y) ^ (1 / 4 : ℝ)) * (M₁ * log (1 + y) * ‖v‖) :=
            mul_le_mul (hF_env p hp y hy) (hDJ_bd p hp v hy) (abs_nonneg _) (by positivity)
        _ ≤ (Cf * (1 + y) ^ (1 / 4 : ℝ)) * (M₁ * (4 * (1 + y) ^ (1 / 4 : ℝ)) * ‖v‖) := by gcongr
        _ = 4 * Cf * M₁ * ((1 + y) ^ (1 / 4 : ℝ) * (1 + y) ^ (1 / 4 : ℝ)) * ‖v‖ := by ring
        _ = 4 * Cf * M₁ * (1 + y) ^ (1 / 2 : ℝ) * ‖v‖ := by rw [hrp]
        _ ≤ 4 * Cf * M₁ * (1 + y) ^ (3 / 4 : ℝ) * ‖v‖ := by gcongr
    · intro p₁ hp₁ p₂ hp₂ v y hy
      have hsp : DF p₁ v y - DF p₂ v y =
          (F p₁ y - F p₂ y) * (-DJ p₁ v y) + F p₂ y * (-(DJ p₁ v y - DJ p₂ v y)) := by
        dsimp only [DF]; ring
      rw [hsp]
      have h1y : 0 < 1 + y := by linarith
      have hlog_nn : 0 ≤ log (1 + y) := Real.log_nonneg (by linarith)
      have hlog_sq : log (1 + y) ^ 2 ≤ 25 * (1 + y) ^ (1 / 2 : ℝ) := by
        have h := one_add_log_sq_le_25_rpow hy
        have h1 : log (1 + y) ^ 2 ≤ (1 + log (1 + y)) ^ 2 :=
          pow_le_pow_left₀ hlog_nn (by linarith) 2
        exact h1.trans h
      have hrp1 : (1 + y) ^ (1 / 4 : ℝ) * (1 + y) ^ (1 / 2 : ℝ) = (1 + y) ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_add h1y]; norm_num
      have hrp2 : (1 + y) ^ (1 / 4 : ℝ) * (1 + y) ^ (1 / 4 : ℝ) = (1 + y) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add h1y]; norm_num
      have t1 : |(F p₁ y - F p₂ y) * (-DJ p₁ v y)| ≤
          25 * Cf * M₁ ^ 2 * (1 + y) ^ (3 / 4 : ℝ) * ‖p₁ - p₂‖ * ‖v‖ := by
        rw [abs_mul, abs_neg]
        calc |F p₁ y - F p₂ y| * |DJ p₁ v y|
            ≤ (Cf * M₁ * (1 + y) ^ (1 / 4 : ℝ) * log (1 + y) * ‖p₁ - p₂‖) *
                (M₁ * log (1 + y) * ‖v‖) :=
              mul_le_mul (hF_lip p₁ hp₁ p₂ hp₂ hy) (hDJ_bd p₁ hp₁ v hy) (abs_nonneg _) (by positivity)
          _ = Cf * M₁ ^ 2 * (1 + y) ^ (1 / 4 : ℝ) * log (1 + y) ^ 2 * ‖p₁ - p₂‖ * ‖v‖ := by ring
          _ ≤ Cf * M₁ ^ 2 * (1 + y) ^ (1 / 4 : ℝ) * (25 * (1 + y) ^ (1 / 2 : ℝ)) *
                ‖p₁ - p₂‖ * ‖v‖ := by gcongr
          _ = 25 * Cf * M₁ ^ 2 * ((1 + y) ^ (1 / 4 : ℝ) * (1 + y) ^ (1 / 2 : ℝ)) *
                ‖p₁ - p₂‖ * ‖v‖ := by ring
          _ = 25 * Cf * M₁ ^ 2 * (1 + y) ^ (3 / 4 : ℝ) * ‖p₁ - p₂‖ * ‖v‖ := by rw [hrp1]
      have t2 : |F p₂ y * (-(DJ p₁ v y - DJ p₂ v y))| ≤
          4 * Cf * M₂ * (1 + y) ^ (3 / 4 : ℝ) * ‖p₁ - p₂‖ * ‖v‖ := by
        rw [abs_mul, abs_neg, abs_of_pos (exp_pos _)]
        have hlog := log_one_add_le_four_rpow hy
        have hpow : (1 + y) ^ (1 / 2 : ℝ) ≤ (1 + y) ^ (3 / 4 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        calc F p₂ y * |DJ p₁ v y - DJ p₂ v y|
            ≤ (Cf * (1 + y) ^ (1 / 4 : ℝ)) * (M₂ * log (1 + y) * ‖p₁ - p₂‖ * ‖v‖) :=
              mul_le_mul (hF_env p₂ hp₂ y hy) (hDJ_lip p₁ hp₁ p₂ hp₂ v hy) (abs_nonneg _) (by positivity)
          _ ≤ (Cf * (1 + y) ^ (1 / 4 : ℝ)) *
                (M₂ * (4 * (1 + y) ^ (1 / 4 : ℝ)) * ‖p₁ - p₂‖ * ‖v‖) := by gcongr
          _ = 4 * Cf * M₂ * ((1 + y) ^ (1 / 4 : ℝ) * (1 + y) ^ (1 / 4 : ℝ)) *
                ‖p₁ - p₂‖ * ‖v‖ := by ring
          _ = 4 * Cf * M₂ * (1 + y) ^ (1 / 2 : ℝ) * ‖p₁ - p₂‖ * ‖v‖ := by rw [hrp2]
          _ ≤ 4 * Cf * M₂ * (1 + y) ^ (3 / 4 : ℝ) * ‖p₁ - p₂‖ * ‖v‖ := by gcongr
      have htri := abs_add_le ((F p₁ y - F p₂ y) * (-DJ p₁ v y))
        (F p₂ y * (-(DJ p₁ v y - DJ p₂ v y)))
      linarith
  · intro p hp
    exact continuous_exp.comp_continuousOn (continuousOn_primitive_Ici (hρc p hp)).neg
  · intro p hp v
    exact (continuous_exp.comp_continuousOn (continuousOn_primitive_Ici (hρc p hp)).neg).mul
      (continuousOn_primitive_Ici (hDρc p hp v)).neg

end CWDerivExtra

/-! ### Fuel ODE and power comparison envelope for any admissible Riccati fixed point -/

set_option maxHeartbeats 800000 in
/-- Any fixed point `η = hotSMap ν c₀ β ((q, ψ), η)` at an admissible `q ∈ HotAdmParam ν c₀ β`
gives a classical solution `σ_ext` of the Riccati ODE on `[R, ∞)` agreeing with `hotSig η (x - R)`
and a positive `C²` fuel solution `f(x) = A exp(-∫_R^x (ρ_r + σ_ext))` of the fuel ODE satisfying
the power comparison bound `exp(-∫₀^y (ρ_r + σ)) ≤ (1 + y)^{1/4}` for all `y ≥ 0`. -/
lemma hotFuel_ode_and_envelope {ν c₀ β : ℝ} (hν : 0 < ν)
    {q : HotParam} (hq : q ∈ HotAdmParam ν c₀ β) (ψ : HotW) (η : HotS)
    (hfix : hotSMap ν c₀ β ((q, ψ), η) = η) :
    let R := hotR c₀ β q.1
    let W := Wfree q.1 R (hotwp ν q.1 β q.2.2.1 q.2.2.2)
    let τw := hotWEquiv R hq.2.2.1.le ψ
    let E := Etr W τw
    let E' := Etr' W (vA q.1) τw
    ∃ σ_ext : ℝ → ℝ,
      Continuous σ_ext ∧
      (∀ x ≥ R, σ_ext x = hotSig η (x - R)) ∧
      (∀ x ≥ R, HasDerivAt σ_ext (kR ν q.1 q.2.1 E x * σ_ext x + σ_ext x ^ 2 -
        rhoRd ν q.1 q.2.1 E E' x) x) ∧
      (∀ (A : ℝ), ∀ x ≥ R,
        let f := fuelOf A R (fun s => rhoR ν q.1 q.2.1 E s + σ_ext s)
        HasDerivAt f (-(rhoR ν q.1 q.2.1 E x + σ_ext x) * f x) x ∧
        HasDerivAt (fun s => -(rhoR ν q.1 q.2.1 E s + σ_ext s) * f s)
          ((q.1 * x * (-(rhoR ν q.1 q.2.1 E x + σ_ext x) * f x) -
            (q.2.1 - E x) * f x) / ν) x) ∧
      (∀ y ≥ (0 : ℝ),
        exp (-∫ t in (0 : ℝ)..y, (hotrhoR_y ν c₀ β q ψ t + hotSig η t)) ≤
          (1 + y) ^ (1 / 4 : ℝ)) := by
  set R := hotR c₀ β q.1
  have ha : 0 < q.1 := hq.1
  have hR1 : 1 ≤ R := hq.2.2.1.le
  have hR0 : 0 < R := by linarith
  have hμ0 : 0 < q.2.1 := hq.2.2.2.2.1
  have h8 : 8 * ν * q.2.1 ≤ q.1 ^ 2 * R ^ 2 := hq.2.2.2.2.2.1.le
  have hμa : 4 * q.2.1 < q.1 := hq.2.2.2.2.2.2
  set W := Wfree q.1 R (hotwp ν q.1 β q.2.2.1 q.2.2.2)
  set τw := hotWEquiv R hR1 ψ
  set E := Etr W τw
  set E' := Etr' W (vA q.1) τw
  -- Continuous derivatives of `W, E, Q` on `ℝ` and strict positivity `Q > 0` on `[R, ∞)`
  have hWd : ∀ x, HasDerivAt W (vA q.1 x) x := fun x => hasDerivAt_Wfree ha x
  have hEd : ∀ x, HasDerivAt E (E' x) x := fun x => by
    have h := ((hWd x).add (hasDerivAt_omOf hR0 τw x)).exp
    exact h.congr_deriv (by rfl)
  have hEc : Continuous E := continuous_iff_continuousAt.mpr fun x => (hEd x).continuousAt
  have hE'c : Continuous E' := hEc.mul ((continuous_vA ha).add (continuous_sig2 hR0 τw))
  have hQc : Continuous (Qf ν q.1 q.2.1 E) := by
    unfold Qf
    exact (((continuous_const.mul (continuous_pow 2)).div_const (4 * ν ^ 2)).add
      ((hEc.sub continuous_const).div_const ν))
  have hQd : ∀ x, HasDerivAt (Qf ν q.1 q.2.1 E) (q.1 ^ 2 * x / (2 * ν ^ 2) + E' x / ν) x := by
    intro x
    have h1 := ((hasDerivAt_pow 2 x).const_mul (q.1 ^ 2)).div_const (4 * ν ^ 2)
    have h2 := ((hEd x).sub_const q.2.1).div_const ν
    refine (h1.add h2).congr_deriv ?_
    field_simp [hν.ne']; ring
  have hQ_ge : ∀ x ≥ R, q.1 ^ 2 * x ^ 2 / (8 * ν ^ 2) + E x / ν ≤ Qf ν q.1 q.2.1 E x := by
    intro x hx
    unfold Qf
    have h8x : 8 * ν * q.2.1 ≤ q.1 ^ 2 * x ^ 2 := by
      have : q.1 ^ 2 * R ^ 2 ≤ q.1 ^ 2 * x ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR0.le hx 2) (sq_nonneg q.1)
      linarith
    have hμ_le : q.2.1 / ν ≤ q.1 ^ 2 * x ^ 2 / (8 * ν ^ 2) := by
      rw [div_le_div_iff₀ hν (by positivity)]
      calc q.2.1 * (8 * ν ^ 2) = ν * (8 * ν * q.2.1) := by ring
        _ ≤ ν * (q.1 ^ 2 * x ^ 2) := mul_le_mul_of_nonneg_left h8x hν.le
        _ = q.1 ^ 2 * x ^ 2 * ν := by ring
    have e : q.1 ^ 2 * x ^ 2 / (4 * ν ^ 2) + (E x - q.2.1) / ν =
        2 * (q.1 ^ 2 * x ^ 2 / (8 * ν ^ 2)) + E x / ν - q.2.1 / ν := by ring
    linarith
  have hQpos : ∀ x ≥ R, 0 < Qf ν q.1 q.2.1 E x := fun x hx =>
    lt_of_lt_of_le (by have : 0 < E x := exp_pos _; have : 0 < x := hR0.trans_le hx; positivity) (hQ_ge x hx)
  have hkRc : Continuous (kR ν q.1 q.2.1 E) :=
    continuous_const.mul (continuous_sqrt.comp hQc)
  have hkR_ge : ∀ x ≥ R, q.1 * x / (2 * ν) ≤ kR ν q.1 q.2.1 E x := by
    intro x hx
    have hx0 : 0 < x := hR0.trans_le hx
    have h1 : (q.1 * x / (4 * ν)) ^ 2 ≤ Qf ν q.1 q.2.1 E x := by
      have h2 := hQ_ge x hx
      have hE0 : 0 ≤ E x / ν := div_nonneg (exp_pos _).le hν.le
      have h3 : (q.1 * x / (4 * ν)) ^ 2 ≤ q.1 ^ 2 * x ^ 2 / (8 * ν ^ 2) := by
        rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        have : 0 ≤ (q.1 * x) ^ 2 * ν ^ 2 := by positivity
        nlinarith [show (q.1 * x) ^ 2 = q.1 ^ 2 * x ^ 2 by ring]
      linarith
    have hsq := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq (by positivity)] at hsq
    unfold kR
    linarith [show q.1 * x / (2 * ν) = 2 * (q.1 * x / (4 * ν)) by ring]
  have hkR_low : ∀ x ≥ R, q.1 * R / (2 * ν) ≤ kR ν q.1 q.2.1 E x := fun x hx =>
    le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx ha.le) (by positivity))
      (hkR_ge x hx)
  -- `BackKernel R K kR` via `backKernel_of_integral`
  set K : ℝ → ℝ := fun x => ∫ s in R..x, kR ν q.1 q.2.1 E s
  have hB : BackKernel R K (kR ν q.1 q.2.1 E) :=
    backKernel_of_integral hkRc (by positivity) hkR_low
  -- Continuous extension of the Riccati integrand `g_ext(t) = rhoRd(max R t) - hotSig η (max R t - R)²`
  set g_ext : ℝ → ℝ := fun t =>
    rhoRd ν q.1 q.2.1 E E' (max R t) - hotSig η (max R t - R) ^ 2
  have hg_cont : Continuous g_ext := by
    have hmax : Continuous (fun t : ℝ => max R t) := continuous_const.max continuous_id
    have hrhoRd_max : Continuous (fun t : ℝ => rhoRd ν q.1 q.2.1 E E' (max R t)) := by
      unfold rhoRd
      refine continuous_const.add ?_
      refine Continuous.div ?_ (continuous_const.mul (continuous_sqrt.comp (hQc.comp hmax))) ?_
      · exact ((continuous_const.mul hmax).div_const (2 * ν ^ 2)).add ((hE'c.comp hmax).div_const ν)
      · intro t
        exact mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (hQpos _ (le_max_left R t))).ne'
    exact hrhoRd_max.sub (((continuous_hotSig η).comp (hmax.sub continuous_const)).pow 2)
  -- Linear domination `|g_ext t| ≤ G * kR t` on `[R, ∞)`
  set Cw : ℝ := 2 + ‖τw‖
  have hCw : 0 ≤ Cw := by positivity
  have hEw' : ∀ t ≥ R, |E' t| ≤ Cw * E t / t := by
    intro t ht
    have ht0 : 0 < t := hR0.trans_le ht
    have ht1 : 1 ≤ t := hR1.trans ht
    dsimp only [E', Etr']
    rw [abs_mul, abs_of_pos (show 0 < E t from exp_pos _)]
    have hv : |vA q.1 t| ≤ 2 / t := by
      rw [abs_of_nonpos (vA_nonpos ha t)]; linarith [vA_ge ha ht0]
    have hs : |sig2 τw t| ≤ ‖τw‖ / t := by
      calc |sig2 τw t| ≤ ‖τw‖ / t ^ 2 := abs_sig2_le_of_le hR0 τw ht
        _ ≤ ‖τw‖ / t := div_le_div_of_nonneg_left (norm_nonneg _) ht0 (by nlinarith)
    have hsum : |vA q.1 t + sig2 τw t| ≤ Cw / t := by
      have htri := abs_add_le (vA q.1 t) (sig2 τw t)
      dsimp only [Cw]; linarith [show (2 + ‖τw‖) / t = 2 / t + ‖τw‖ / t by ring]
    calc E t * |vA q.1 t + sig2 τw t| ≤ E t * (Cw / t) :=
          mul_le_mul_of_nonneg_left hsum (exp_pos _).le
      _ = Cw * E t / t := by ring
  set G : ℝ := (3 + Cw / 4) / R + ‖η‖ ^ 2 / (q.1 * R / (2 * ν))
  have hg_dom : ∀ t ≥ R, |g_ext t| ≤ G * kR ν q.1 q.2.1 E t := by
    intro t ht
    have ht0 : 0 < t := hR0.trans_le ht
    have hQ := hQ_ge t ht
    have hQ0 := hQpos t ht
    have hsq0 : 0 < √(Qf ν q.1 q.2.1 E t) := Real.sqrt_pos.mpr hQ0
    have hsq_lin : q.1 * t / (4 * ν) ≤ √(Qf ν q.1 q.2.1 E t) := by
      have := hkR_ge t ht; unfold kR at this
      linarith [show q.1 * t / (2 * ν) = 2 * (q.1 * t / (4 * ν)) by ring]
    have hsq_E : E t / ν ≤ √(Qf ν q.1 q.2.1 E t) ^ 2 := by
      rw [Real.sq_sqrt hQ0.le]; linarith [show 0 ≤ q.1 ^ 2 * t ^ 2 / (8 * ν ^ 2) by positivity]
    have hrhoRd_bd : |rhoRd ν q.1 q.2.1 E E' t| ≤ (3 + Cw / 4) / R * kR ν q.1 q.2.1 E t := by
      unfold rhoRd kR
      have h1 : |-(q.1 / (2 * ν))| = q.1 / (2 * ν) := by rw [abs_neg, abs_of_pos (by positivity)]
      have h2 : |q.1 ^ 2 * t / (2 * ν ^ 2) / (2 * √(Qf ν q.1 q.2.1 E t))| ≤ q.1 / ν := by
        rw [abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
        calc q.1 ^ 2 * t / (2 * ν ^ 2) = (q.1 / ν) * (2 * (q.1 * t / (4 * ν))) := by ring
          _ ≤ (q.1 / ν) * (2 * √(Qf ν q.1 q.2.1 E t)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq_lin two_pos.le) (by positivity)
      have h3 : |E' t / ν / (2 * √(Qf ν q.1 q.2.1 E t))| ≤ Cw / 4 / R * (2 * √(Qf ν q.1 q.2.1 E t)) := by
        rw [abs_div, abs_div, abs_of_pos hν, abs_of_pos (by positivity : 0 < 2 * √(Qf ν q.1 q.2.1 E t))]
        calc |E' t| / ν / (2 * √(Qf ν q.1 q.2.1 E t))
            ≤ (Cw * E t / t) / ν / (2 * √(Qf ν q.1 q.2.1 E t)) :=
              div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (hEw' t ht) hν.le) (by positivity)
          _ = Cw / (2 * t) * ((E t / ν) / √(Qf ν q.1 q.2.1 E t)) := by ring
          _ ≤ Cw / (2 * R) * (√(Qf ν q.1 q.2.1 E t) ^ 2 / √(Qf ν q.1 q.2.1 E t)) :=
              mul_le_mul (div_le_div_of_nonneg_left hCw (by positivity) (by linarith))
                (div_le_div_of_nonneg_right hsq_E hsq0.le)
                (div_nonneg (div_nonneg (exp_pos _).le hν.le) hsq0.le) (by positivity)
          _ = Cw / 4 / R * (2 * √(Qf ν q.1 q.2.1 E t)) := by field_simp [hsq0.ne']; ring
      have h4 : q.1 / (2 * ν) + q.1 / ν ≤ 3 / R * (2 * √(Qf ν q.1 q.2.1 E t)) := by
        have hlin : q.1 * R / (2 * ν) ≤ 2 * √(Qf ν q.1 q.2.1 E t) := hkR_low t ht
        calc q.1 / (2 * ν) + q.1 / ν = 3 / R * (q.1 * R / (2 * ν)) := by field_simp [hR0.ne']; ring
          _ ≤ 3 / R * (2 * √(Qf ν q.1 q.2.1 E t)) := mul_le_mul_of_nonneg_left hlin (by positivity)
      have hsp : -(q.1 / (2 * ν)) + (q.1 ^ 2 * t / (2 * ν ^ 2) + E' t / ν) / (2 * √(Qf ν q.1 q.2.1 E t)) =
          (-(q.1 / (2 * ν)) + q.1 ^ 2 * t / (2 * ν ^ 2) / (2 * √(Qf ν q.1 q.2.1 E t))) +
            E' t / ν / (2 * √(Qf ν q.1 q.2.1 E t)) := by ring
      rw [hsp]
      have htri1 := abs_add_le (-(q.1 / (2 * ν)) + q.1 ^ 2 * t / (2 * ν ^ 2) / (2 * √(Qf ν q.1 q.2.1 E t)))
        (E' t / ν / (2 * √(Qf ν q.1 q.2.1 E t)))
      have htri2 := abs_add_le (-(q.1 / (2 * ν))) (q.1 ^ 2 * t / (2 * ν ^ 2) / (2 * √(Qf ν q.1 q.2.1 E t)))
      linarith [show (3 + Cw / 4) / R * (2 * √(Qf ν q.1 q.2.1 E t)) =
        3 / R * (2 * √(Qf ν q.1 q.2.1 E t)) + Cw / 4 / R * (2 * √(Qf ν q.1 q.2.1 E t)) by ring]
    have hsig_bd : hotSig η (t - R) ^ 2 ≤
        ‖η‖ ^ 2 / (q.1 * R / (2 * ν)) * kR ν q.1 q.2.1 E t := by
      have h1 : |hotSig η (t - R)| ≤ ‖η‖ := by
        calc |hotSig η (t - R)| ≤ ‖η‖ / (1 + (t - R)) := abs_hotSig_le η (sub_nonneg.mpr ht)
          _ ≤ ‖η‖ := div_le_self (norm_nonneg _) (by linarith)
      have h2 : hotSig η (t - R) ^ 2 ≤ ‖η‖ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have h3 : ‖η‖ ^ 2 = ‖η‖ ^ 2 / (q.1 * R / (2 * ν)) * (q.1 * R / (2 * ν)) := by
        field_simp [(by positivity : 0 < q.1 * R / (2 * ν)).ne']
      calc hotSig η (t - R) ^ 2 ≤ ‖η‖ ^ 2 := h2
        _ = ‖η‖ ^ 2 / (q.1 * R / (2 * ν)) * (q.1 * R / (2 * ν)) := h3
        _ ≤ ‖η‖ ^ 2 / (q.1 * R / (2 * ν)) * kR ν q.1 q.2.1 E t :=
            mul_le_mul_of_nonneg_left (hkR_low t ht) (by positivity)
    dsimp only [g_ext]
    rw [max_eq_right ht]
    have htri := abs_sub (rhoRd ν q.1 q.2.1 E E' t) (hotSig η (t - R) ^ 2)
    rw [abs_of_nonneg (sq_nonneg (hotSig η (t - R)))] at htri
    dsimp only [G]
    linarith [show ((3 + Cw / 4) / R + ‖η‖ ^ 2 / (q.1 * R / (2 * ν))) * kR ν q.1 q.2.1 E t =
      (3 + Cw / 4) / R * kR ν q.1 q.2.1 E t + ‖η‖ ^ 2 / (q.1 * R / (2 * ν)) * kR ν q.1 q.2.1 E t by ring]
  have hint_g : IntegrableOn (fun t => exp (-K t) * g_ext t) (Ioi R) :=
    hB.integrableOn_back hg_cont.continuousOn hg_dom le_rfl
  -- Define `σ_ext = back K g_ext` and show `σ_ext x = hotSig η (x - R)` for `x ≥ R`
  let σ_ext : ℝ → ℝ := back K g_ext
  have hσc : Continuous σ_ext := hB.continuous_back hg_cont hint_g
  have hσ_eq : ∀ x ≥ R, σ_ext x = hotSig η (x - R) := by
    intro x hx
    set y := x - R
    have hy : 0 ≤ y := sub_nonneg.mpr hx
    have hRy : R + y = x := by dsimp only [y]; ring
    have hfix_y : hotSVal ν c₀ β q ψ η y = η ⟨y, hy⟩ := by
      have h1 := congrArg (fun f : HotS => f ⟨y, hy⟩) hfix
      rwa [hotSMap_apply hν hq ψ η ⟨y, hy⟩] at h1
    have hval := hotSVal_eq_back (ν := ν) hR1 ψ η hy (continuousOn_hotkR_y ha ψ)
    have hback_eq : back K (fun t => rhoRd ν q.1 q.2.1 E E' t - sigOf (hotSEquiv R hR1 η) t ^ 2) (R + y) =
        back K g_ext (R + y) := by
      unfold back
      refine congrArg (fun z => exp (K (R + y)) * z) ?_
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have htR : R ≤ t := by have : R + y < t := ht; linarith
      have ht0 : 0 ≤ t - R := sub_nonneg.mpr htR
      have hsig := sigOf_hotSEquiv R hR1 η ht0
      rw [show R + (t - R) = t by ring] at hsig
      dsimp only [g_ext]
      rw [max_eq_right htR, hsig]
    rw [hfix_y] at hval
    change η ⟨y, hy⟩ = (1 + y) * back K
      (fun t => rhoRd ν q.1 q.2.1 E E' t - sigOf (hotSEquiv R hR1 η) t ^ 2) (R + y) at hval
    rw [hback_eq, hRy] at hval
    have h1y : (0 : ℝ) < 1 + y := by linarith
    have hhs : hotSig η y = η ⟨y, hy⟩ / (1 + y) := by
      unfold hotSig; simp [max_eq_right hy]
    rw [hhs, hval]
    dsimp only [σ_ext]
    field_simp [h1y.ne']
  have hσd : ∀ x ≥ R, HasDerivAt σ_ext (kR ν q.1 q.2.1 E x * σ_ext x + σ_ext x ^ 2 -
      rhoRd ν q.1 q.2.1 E E' x) x := by
    intro x hx
    refine (hB.hasDerivAt_back hg_cont hint_g x).congr_deriv ?_
    dsimp only [σ_ext, g_ext]
    rw [max_eq_right hx, ← hσ_eq x hx]
    ring
  -- `rhoR` derivative and Riccati root identity on `[R, ∞)`
  have hrhoRc : Continuous (rhoR ν q.1 q.2.1 E) := by
    unfold rhoR
    exact (((continuous_const.mul continuous_id).neg).div_const (2 * ν)).add (continuous_sqrt.comp hQc)
  have hrhoRd : ∀ x ≥ R, HasDerivAt (rhoR ν q.1 q.2.1 E) (rhoRd ν q.1 q.2.1 E E' x) x := by
    intro x hx
    have h1 : HasDerivAt (fun s => -(q.1 * s) / (2 * ν)) (-(q.1 / (2 * ν))) x := by
      have := ((hasDerivAt_id' x).const_mul q.1).fun_neg.div_const (2 * ν)
      exact this.congr_deriv (by ring)
    exact h1.add ((hQd x).sqrt (hQpos x hx).ne')
  have hroot : ∀ x ≥ R, rhoR ν q.1 q.2.1 E x ^ 2 + q.1 * x / ν * rhoR ν q.1 q.2.1 E x -
      (E x - q.2.1) / ν = 0 := by
    intro x hx
    have hs := Real.sq_sqrt (hQpos x hx).le
    unfold rhoR; unfold Qf at hs ⊢; linear_combination hs
  have hfuel_ode : ∀ (A : ℝ), ∀ x ≥ R,
      let f := fuelOf A R (fun s => rhoR ν q.1 q.2.1 E s + σ_ext s)
      HasDerivAt f (-(rhoR ν q.1 q.2.1 E x + σ_ext x) * f x) x ∧
      HasDerivAt (fun s => -(rhoR ν q.1 q.2.1 E s + σ_ext s) * f s)
        ((q.1 * x * (-(rhoR ν q.1 q.2.1 E x + σ_ext x) * f x) - (q.2.1 - E x) * f x) / ν) x := by
    intro A x hx
    set ρ := fun s => rhoR ν q.1 q.2.1 E s + σ_ext s
    have hρc : Continuous ρ := hrhoRc.add hσc
    have hf := hasDerivAt_fuelOf (A := A) (R := R) hρc x
    refine ⟨hf, ?_⟩
    have hρd : HasDerivAt ρ (rhoRd ν q.1 q.2.1 E E' x +
        (kR ν q.1 q.2.1 E x * σ_ext x + σ_ext x ^ 2 - rhoRd ν q.1 q.2.1 E E' x)) x :=
      (hrhoRd x hx).add (hσd x hx)
    refine (hρd.fun_neg.fun_mul hf).congr_deriv ?_
    have hr := hroot x hx
    have hk : kR ν q.1 q.2.1 E x = 2 * rhoR ν q.1 q.2.1 E x + q.1 * x / ν := by
      unfold kR rhoR; ring
    dsimp only [ρ]
    linear_combination fuelOf A R ρ x * hr - σ_ext x * fuelOf A R ρ x * hk
  -- Power comparison envelope via `htail_comparison` for `f = fuelOf 1 R (rhoR + σ_ext)`
  have henv : ∀ y ≥ (0 : ℝ),
      exp (-∫ t in (0 : ℝ)..y, (hotrhoR_y ν c₀ β q ψ t + hotSig η t)) ≤
        (1 + y) ^ (1 / 4 : ℝ) := by
    set ρ := fun s => rhoR ν q.1 q.2.1 E s + σ_ext s
    have hρc : Continuous ρ := hrhoRc.add hσc
    set f := fuelOf 1 R ρ
    set c₂ : ℝ := 2 * q.2.1 / q.1 + R * ‖η‖
    have hρlow : ∀ x ≥ R, -ρ x ≤ c₂ * x⁻¹ := by
      intro x hx
      have hx0 : 0 < x := hR0.trans_le hx
      have hrhoR_ge : -(2 * q.2.1 / (q.1 * x)) ≤ rhoR ν q.1 q.2.1 E x := by
        have hsq := Real.sq_sqrt (hQpos x hx).le
        have hprod : rhoR ν q.1 q.2.1 E x * (√(Qf ν q.1 q.2.1 E x) + q.1 * x / (2 * ν)) =
            (E x - q.2.1) / ν := by unfold rhoR; unfold Qf at hsq ⊢; linear_combination hsq
        by_cases hr : 0 ≤ rhoR ν q.1 q.2.1 E x
        · linarith [show 0 ≤ 2 * q.2.1 / (q.1 * x) by positivity]
        · push Not at hr
          have h1 : rhoR ν q.1 q.2.1 E x * √(Qf ν q.1 q.2.1 E x) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hr.le (Real.sqrt_nonneg _)
          have h2 : -(q.2.1 / ν) ≤ (E x - q.2.1) / ν := by
            have : 0 < E x / ν := div_pos (exp_pos _) hν
            linarith [show (E x - q.2.1) / ν = E x / ν - q.2.1 / ν by ring]
          have h3 : -(q.2.1 / ν) ≤ rhoR ν q.1 q.2.1 E x * (q.1 * x / (2 * ν)) := by linarith
          refine le_of_mul_le_mul_right ?_ (show 0 < q.1 * x / (2 * ν) by positivity)
          have e : -(2 * q.2.1 / (q.1 * x)) * (q.1 * x / (2 * ν)) = -(q.2.1 / ν) := by
            field_simp [ha.ne', hx0.ne', hν.ne']
          linarith
      have hσ_le : |σ_ext x| ≤ R * ‖η‖ / x := by
        rw [hσ_eq x hx]
        have hxR : x ≤ R * (1 + (x - R)) := by nlinarith
        calc |hotSig η (x - R)| ≤ ‖η‖ / (1 + (x - R)) := abs_hotSig_le η (sub_nonneg.mpr hx)
          _ = R * ‖η‖ / (R * (1 + (x - R))) := by
              rw [mul_div_mul_left _ _ hR0.ne']
          _ ≤ R * ‖η‖ / x := div_le_div_of_nonneg_left (by positivity) hx0 hxR
      have hσ_ge := (abs_le.mp hσ_le).1
      have e1 : 2 * q.2.1 / (q.1 * x) = 2 * q.2.1 / q.1 * x⁻¹ := by field_simp [ha.ne', hx0.ne']
      have e2 : R * ‖η‖ / x = R * ‖η‖ * x⁻¹ := div_eq_mul_inv _ _
      dsimp only [ρ, c₂]; rw [e1] at hrhoR_ge; rw [e2] at hσ_ge; linarith
    have hpoly : ∃ C : ℝ, ∃ N : ℕ, ∀ x ≥ R, f x ≤ C * (1 + x) ^ N := by
      obtain ⟨N, hN⟩ := exists_nat_ge c₂
      refine ⟨1 / R ^ N, N, fun x hx => ?_⟩
      have hx0 : 0 < x := hR0.trans_le hx
      have hint : -∫ s in R..x, ρ s ≤ c₂ * log (x / R) := by
        rw [← intervalIntegral.integral_neg, ← integral_inv_of_pos hR0 hx0,
          ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_mono_on hx (hρc.neg.intervalIntegrable _ _)
          ((continuousOn_const.mul (continuousOn_inv₀.mono
            (fun s (hs : s ∈ Icc R x) => (hR0.trans_le hs.1).ne'))).intervalIntegrable_of_Icc hx)
          fun s hs => hρlow s hs.1
      have hlog : 0 ≤ log (x / R) := log_nonneg (by rw [le_div_iff₀ hR0]; linarith)
      have h1 : f x ≤ exp (N * log (x / R)) := by
        dsimp only [f, fuelOf]; rw [one_mul]
        exact exp_le_exp.mpr (hint.trans (mul_le_mul_of_nonneg_right hN hlog))
      have h2 : exp (N * log (x / R)) = (x / R) ^ N := by
        rw [exp_nat_mul, exp_log (div_pos hx0 hR0)]
      have h3 : (x / R) ^ N ≤ (1 + x) ^ N / R ^ N := by
        rw [← div_pow]
        exact pow_le_pow_left₀ (div_nonneg hx0.le hR0.le)
          (div_le_div_of_nonneg_right (by linarith) hR0.le) N
      calc f x ≤ (x / R) ^ N := by rw [← h2]; exact h1
        _ ≤ (1 + x) ^ N / R ^ N := h3
        _ = 1 / R ^ N * (1 + x) ^ N := by ring
    have hc := htail_comparison (a := q.1) (ν := ν) (μ := q.2.1) (R := R) ha hν hμ0
      (by linarith) hR0 (E := E) (f := f) (f' := fun x => -ρ x * f x)
      (f'' := fun x => (q.1 * x * (-ρ x * f x) - (q.2.1 - E x) * f x) / ν)
      (fun x hx => (hfuel_ode 1 x hx).1) (fun x hx => (hfuel_ode 1 x hx).2)
      (fun x _ => by field_simp [hν.ne']; ring) (fun x _ => (exp_pos _).le)
      (fun x _ => fuelOf_pos one_pos ρ x) hpoly
    intro y hy
    have hcomp := (hc.2 (R + y) (by linarith)).2
    have hfR : f R = 1 := fuelOf_self ρ
    rw [hfR, one_mul] at hcomp
    have hfeq : f (R + y) = exp (-∫ t in (0 : ℝ)..y, (hotrhoR_y ν c₀ β q ψ t + hotSig η t)) := by
      dsimp only [f, fuelOf]; rw [one_mul]
      refine congrArg (fun z => exp (-z)) ?_
      have hsh := intervalIntegral.integral_comp_add_left ρ R (a := 0) (b := y)
      simp only [add_zero] at hsh
      rw [← hsh]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hy] at ht
      dsimp only [ρ]
      rw [hotrhoR_y_eq_rhoR hR1 ψ ht.1, hσ_eq (R + t) (by linarith [ht.1]), add_sub_cancel_left]
    rw [← hfeq]
    have hratio : (R + y) / R ≤ 1 + y := by
      rw [div_le_iff₀ hR0]; nlinarith
    have hpow1 : ((R + y) / R) ^ (q.2.1 / q.1) ≤ (1 + y) ^ (q.2.1 / q.1) :=
      Real.rpow_le_rpow (by positivity) hratio (by positivity)
    have hpow2 : (1 + y) ^ (q.2.1 / q.1) ≤ (1 + y) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by rw [div_le_iff₀ ha]; linarith)
    exact hcomp.trans (hpow1.trans hpow2)
  exact ⟨σ_ext, hσc, hσ_eq, hσd, hfuel_ode, henv⟩

/-! ### The temperature operator `hotTMap` and its `C^{1,1}` Fréchet regularity -/

/-- Fuel exponential `exp(-∫₀^y (ρ_r + σ))` in fixed coordinates `y ≥ 0`. -/
noncomputable def hotFuelExp (ν c₀ β : ℝ) (σ_fix : HotParam × HotW → HotS)
    (p : HotParam × HotW) (y : ℝ) : ℝ :=
  exp (-∫ t in (0 : ℝ)..y, (hotrhoR_y ν c₀ β p.1 p.2 t + hotSig (σ_fix p) t))

/-- Reaction term `r(y) = (1/ν) E(y) A exp(-∫₀^y (ρ_r + σ))` in fixed coordinates `y ≥ 0`. -/
noncomputable def hotReac_y (ν c₀ β : ℝ) (σ_fix : HotParam × HotW → HotS)
    (p : HotParam × HotW) (y : ℝ) : ℝ :=
  (1 / ν) * hotE_y ν c₀ β p.1 p.2 y * hotA β p.1.2.2.1 p.1.2.2.2 *
    hotFuelExp ν c₀ β σ_fix p y

/-- Raw value of the temperature map
`(1 + y)² ∫_{u > 0} exp(-a ((R + y) u + u² / 2)) r(y + u) du`. -/
noncomputable def hotTVal (ν c₀ β : ℝ) (σ_fix : HotParam × HotW → HotS)
    (p : HotParam × HotW) (y : ℝ) : ℝ :=
  (1 + y) ^ 2 *
    ∫ u in Ioi (0 : ℝ),
      exp (-p.1.1 * ((hotR c₀ β p.1.1 + y) * u + u ^ 2 / 2)) *
        hotReac_y ν c₀ β σ_fix p (y + u)

set_option maxHeartbeats 600000 in
/-- Agreement of `hotTVal` with the snapshot's Gaussian backward integral `back (ax²/2) r`
from `HotTemperature.lean`. -/
lemma hotTVal_eq_back {ν c₀ β : ℝ} {σ_fix : HotParam × HotW → HotS}
    {q : HotParam} (hR : 1 ≤ hotR c₀ β q.1) (ψ : HotW) {y : ℝ} (hy : 0 ≤ y) :
    let R := hotR c₀ β q.1
    let W := Wfree q.1 R (hotwp ν q.1 β q.2.2.1 q.2.2.2)
    let τw := hotWEquiv R hR ψ
    hotTVal ν c₀ β σ_fix (q, ψ) y =
      (1 + y) ^ 2 * back (fun x => q.1 * x ^ 2 / 2)
        (fun x => (1 / ν) * Etr W τw x *
          fuelOf (hotA β q.2.2.1 q.2.2.2) R
            (fun s => rhoR ν q.1 q.2.1 (Etr W τw) s + hotSig (σ_fix (q, ψ)) (s - R)) x)
        (R + y) := by
  set R := hotR c₀ β q.1
  set W := Wfree q.1 R (hotwp ν q.1 β q.2.2.1 q.2.2.2)
  set τw := hotWEquiv R hR ψ
  unfold hotTVal back
  congr 1
  rw [← MeasureTheory.integral_const_mul,
    show R + y = (R + y) + 0 by ring, integral_Ioi_comp_add_left]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hu0 : 0 ≤ u := (mem_Ioi.mp hu).le
  have hyu : 0 ≤ y + u := by linarith
  dsimp only
  simp only [add_zero]
  have hexp : exp (q.1 * (R + y) ^ 2 / 2) * exp (-(q.1 * (R + y + u) ^ 2 / 2)) =
      exp (-q.1 * ((R + y) * u + u ^ 2 / 2)) := by
    rw [← exp_add]; congr 1; ring
  have hE : Etr W τw (R + y + u) = hotE_y ν c₀ β q ψ (y + u) := by
    rw [add_assoc]
    exact (hotE_y_eq_Etr hR ψ hyu).symm
  have hF : fuelOf (hotA β q.2.2.1 q.2.2.2) R
      (fun s => rhoR ν q.1 q.2.1 (Etr W τw) s + hotSig (σ_fix (q, ψ)) (s - R)) (R + y + u) =
      hotA β q.2.2.1 q.2.2.2 * hotFuelExp ν c₀ β σ_fix (q, ψ) (y + u) := by
    unfold fuelOf hotFuelExp
    refine congrArg (fun z => hotA β q.2.2.1 q.2.2.2 * exp (-z)) ?_
    rw [add_assoc]
    have hsh := intervalIntegral.integral_comp_add_left
      (fun s => rhoR ν q.1 q.2.1 (Etr W τw) s + hotSig (σ_fix (q, ψ)) (s - R)) R
      (a := 0) (b := y + u)
    simp only [add_zero] at hsh
    rw [← hsh]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hyu] at ht
    rw [hotrhoR_y_eq_rhoR hR ψ ht.1, add_sub_cancel_left]
  rw [hE, hF]
  unfold hotReac_y
  rw [← mul_assoc (exp (q.1 * (R + y) ^ 2 / 2)), hexp]
  ring

/-- Continuity and uniform boundedness of `hotTVal` whenever `q ∈ HotAdmParam` and `σ_fix` is a
Riccati fixed point at `(q, ψ)`. -/
lemma hotTVal_bdd_cont {ν c₀ β : ℝ} (hν : 0 < ν) {σ_fix : HotParam × HotW → HotS}
    {q : HotParam} (hq : q ∈ HotAdmParam ν c₀ β) (ψ : HotW)
    (hfix : hotSMap ν c₀ β ((q, ψ), σ_fix (q, ψ)) = σ_fix (q, ψ)) :
    ContinuousOn (hotTVal ν c₀ β σ_fix (q, ψ)) (Ici 0) ∧
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y : Ici (0 : ℝ), |hotTVal ν c₀ β σ_fix (q, ψ) y| ≤ B := by
  set R := hotR c₀ β q.1
  have ha : 0 < q.1 := hq.1
  have hR1 : 1 ≤ R := hq.2.2.1.le
  have hR0 : 0 < R := by linarith
  set W := Wfree q.1 R (hotwp ν q.1 β q.2.2.1 q.2.2.2)
  set τw := hotWEquiv R hR1 ψ
  set A := hotA β q.2.2.1 q.2.2.2
  have hA0 : 0 < A := innerTheta_pos _
  set K₀ : ℝ → ℝ := fun x => q.1 * x ^ 2 / 2
  have hG : BackKernel R K₀ (fun x => q.1 * x) := backKernel_gauss ha hR0.le
  set rf : ℝ → ℝ := fun x => (1 / ν) * Etr W τw x *
    fuelOf A R (fun s => rhoR ν q.1 q.2.1 (Etr W τw) s + hotSig (σ_fix (q, ψ)) (s - R)) x
  -- Continuity of `rf` on `ℝ`
  have hEc : Continuous (Etr W τw) :=
    ((continuous_iff_continuousAt.mpr fun x => (hasDerivAt_Wfree ha x).continuousAt).add
      (continuous_omOf hR0 τw)).rexp
  have hQc : Continuous (Qf ν q.1 q.2.1 (Etr W τw)) := by
    unfold Qf
    exact (((continuous_const.mul (continuous_pow 2)).div_const (4 * ν ^ 2)).add
      ((hEc.sub continuous_const).div_const ν))
  have hρc : Continuous (fun s => rhoR ν q.1 q.2.1 (Etr W τw) s + hotSig (σ_fix (q, ψ)) (s - R)) := by
    have h1 : Continuous (rhoR ν q.1 q.2.1 (Etr W τw)) := by
      unfold rhoR
      exact (((continuous_const.mul continuous_id).neg).div_const (2 * ν)).add
        (continuous_sqrt.comp hQc)
    exact h1.add ((continuous_hotSig (σ_fix (q, ψ))).comp (continuous_id.sub continuous_const))
  have hFc : Continuous (fuelOf A R (fun s => rhoR ν q.1 q.2.1 (Etr W τw) s + hotSig (σ_fix (q, ψ)) (s - R))) :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_fuelOf (A := A) (R := R) hρc x).continuousAt
  have hrfc : Continuous rf := (continuous_const.mul hEc).mul hFc
  -- Decay bound `0 ≤ rf x ≤ C_r / x^{7/4}` on `[R, ∞)`
  obtain ⟨-, -, -, -, -, henv⟩ := hotFuel_ode_and_envelope hν hq ψ (σ_fix (q, ψ)) hfix
  obtain ⟨r_c, _, _, _, _, _, _, _, hC⟩ := hotCoeffWDeriv_of_adm hν (p₀ := (q, ψ)) hq
  obtain ⟨ME, -, -, hME, -, -, bE, -, -⟩ := hC.hE.hbd
  set Cr : ℝ := (1 / ν) * ME * A * R ^ 2
  have hCr : 0 ≤ Cr := by positivity
  have hrf_nn : ∀ x, 0 ≤ rf x := fun x =>
    mul_nonneg (mul_nonneg (by positivity) (exp_pos _).le) (fuelOf_pos hA0 _ _).le
  have hrf_bd : ∀ x ≥ R, rf x ≤ Cr / x ^ (7 / 4 : ℝ) := by
    intro x hx
    have hx0 : 0 < x := hR0.trans_le hx
    have hy : 0 ≤ x - R := sub_nonneg.mpr hx
    have hEx : Etr W τw x ≤ ME / (1 + (x - R)) ^ 2 := by
      have h1 := bE (q, ψ) (mem_ball_self hC.hr) (x - R) hy
      rw [hotE_y_eq_Etr hR1 ψ hy, show R + (x - R) = x by ring,
        abs_of_pos (show 0 < Etr W τw x from exp_pos _)] at h1
      linarith [show ME * (1 / (1 + (x - R)) ^ 2) = ME / (1 + (x - R)) ^ 2 by ring]
    have hFx : fuelOf A R (fun s => rhoR ν q.1 q.2.1 (Etr W τw) s + hotSig (σ_fix (q, ψ)) (s - R)) x ≤
        A * (1 + (x - R)) ^ (1 / 4 : ℝ) := by
      have h1 := henv (x - R) hy
      have heq : fuelOf A R (fun s => rhoR ν q.1 q.2.1 (Etr W τw) s + hotSig (σ_fix (q, ψ)) (s - R)) x =
          A * exp (-∫ t in (0 : ℝ)..(x - R), (hotrhoR_y ν c₀ β q ψ t + hotSig (σ_fix (q, ψ)) t)) := by
        unfold fuelOf
        refine congrArg (fun z => A * exp (-z)) ?_
        have hsh := intervalIntegral.integral_comp_add_left
          (fun s => rhoR ν q.1 q.2.1 (Etr W τw) s + hotSig (σ_fix (q, ψ)) (s - R)) R (a := 0) (b := x - R)
        simp only [add_zero, add_sub_cancel] at hsh
        rw [← hsh]
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le hy] at ht
        rw [hotrhoR_y_eq_rhoR hR1 ψ ht.1, add_sub_cancel_left]
      rw [heq]; exact mul_le_mul_of_nonneg_left h1 hA0.le
    have h1y_pos : 0 < 1 + (x - R) := by linarith
    have hx_le : x ≤ R * (1 + (x - R)) := by nlinarith
    have hpow_le : x ^ (7 / 4 : ℝ) ≤ R ^ 2 * (1 + (x - R)) ^ (7 / 4 : ℝ) := by
      have h1 := Real.rpow_le_rpow hx0.le hx_le (by norm_num : (0 : ℝ) ≤ 7 / 4)
      rw [Real.mul_rpow hR0.le h1y_pos.le] at h1
      have hR74 : R ^ (7 / 4 : ℝ) ≤ R ^ 2 := by
        have := Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num : (7 / 4 : ℝ) ≤ 2)
        rwa [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
      exact h1.trans (mul_le_mul_of_nonneg_right hR74 (Real.rpow_nonneg h1y_pos.le _))
    have hcomb : (1 + (x - R)) ^ (1 / 4 : ℝ) / (1 + (x - R)) ^ 2 =
        1 / (1 + (x - R)) ^ (7 / 4 : ℝ) := by
      have h2 : (1 + (x - R)) ^ 2 = (1 + (x - R)) ^ (1 / 4 : ℝ) * (1 + (x - R)) ^ (7 / 4 : ℝ) := by
        rw [← Real.rpow_add h1y_pos, show (1 / 4 : ℝ) + 7 / 4 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [h2]; field_simp [(Real.rpow_pos_of_pos h1y_pos _).ne']
    calc rf x ≤ (1 / ν) * (ME / (1 + (x - R)) ^ 2) * (A * (1 + (x - R)) ^ (1 / 4 : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hEx (by positivity)) hFx
            (fuelOf_pos hA0 _ _).le (by positivity)
      _ = (1 / ν) * ME * A * ((1 + (x - R)) ^ (1 / 4 : ℝ) / (1 + (x - R)) ^ 2) := by ring
      _ = (1 / ν) * ME * A / (1 + (x - R)) ^ (7 / 4 : ℝ) := by rw [hcomb]; ring
      _ = Cr / (R ^ 2 * (1 + (x - R)) ^ (7 / 4 : ℝ)) := by
          dsimp only [Cr]; field_simp [hR0.ne', (Real.rpow_pos_of_pos h1y_pos _).ne']
      _ ≤ Cr / x ^ (7 / 4 : ℝ) :=
          div_le_div_of_nonneg_left hCr (Real.rpow_pos_of_pos hx0 _) hpow_le
  -- Linear domination `|rf t| ≤ (Cr / (q.1 * x^2)) * (q.1 * t)` for `t ≥ x ≥ R`
  have hrf_dom : ∀ x ≥ R, ∀ t ≥ x, |rf t| ≤ (Cr / (q.1 * x ^ 2)) * (q.1 * t) := by
    intro x hx t ht
    have hx0 : 0 < x := hR0.trans_le hx
    have ht0 : 0 < t := hx0.trans_le ht
    have ht1 : 1 ≤ t := hR1.trans (hx.trans ht)
    rw [abs_of_nonneg (hrf_nn t)]
    have h1 := hrf_bd t (hx.trans ht)
    have hpow : x ^ 2 ≤ t ^ (7 / 4 : ℝ) * t := by
      have h2 : t ^ (7 / 4 : ℝ) * t = t ^ (11 / 4 : ℝ) := by
        calc t ^ (7 / 4 : ℝ) * t = t ^ (7 / 4 : ℝ) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = t ^ (11 / 4 : ℝ) := by rw [← Real.rpow_add ht0]; norm_num
      have h3 : x ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hx0.le ht 2
      have h4 : t ^ 2 ≤ t ^ (11 / 4 : ℝ) := by
        rw [← Real.rpow_natCast t 2]
        exact Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
      linarith
    calc rf t ≤ Cr / t ^ (7 / 4 : ℝ) := h1
      _ = (Cr / (t ^ (7 / 4 : ℝ) * t)) * t := by field_simp [(Real.rpow_pos_of_pos ht0 _).ne', ht0.ne']
      _ ≤ (Cr / x ^ 2) * t :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hCr (by positivity) hpow) ht0.le
      _ = (Cr / (q.1 * x ^ 2)) * (q.1 * t) := by field_simp [ha.ne']
  have hint : IntegrableOn (fun t => exp (-K₀ t) * rf t) (Ioi R) :=
    hG.integrableOn_back hrfc.continuousOn (hrf_dom R le_rfl) le_rfl
  have hbc : Continuous (back K₀ rf) := hG.continuous_back hrfc hint
  constructor
  · refine ContinuousOn.congr (f := fun y => (1 + y) ^ 2 * back K₀ rf (R + y)) ?_
      (fun y hy => hotTVal_eq_back hR1 ψ (mem_Ici.mp hy))
    exact ((continuousOn_const.add continuousOn_id).pow 2).mul
      (hbc.comp (continuous_const.add continuous_id)).continuousOn
  · refine ⟨Cr / q.1, by positivity, fun y => ?_⟩
    have hy : 0 ≤ (y : ℝ) := y.2
    rw [hotTVal_eq_back hR1 ψ hy, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hbb := hG.abs_back_le (x := R + y) (by linarith) (hrf_dom (R + y) (by linarith))
    have hsq : (1 + (y : ℝ)) ^ 2 ≤ (R + y) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    calc (1 + (y : ℝ)) ^ 2 * |back K₀ rf (R + y)|
        ≤ (1 + (y : ℝ)) ^ 2 * (Cr / (q.1 * (R + y) ^ 2)) :=
          mul_le_mul_of_nonneg_left hbb (sq_nonneg _)
      _ ≤ (R + (y : ℝ)) ^ 2 * (Cr / (q.1 * (R + y) ^ 2)) :=
          mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = Cr / q.1 := by field_simp [ha.ne', (show (0 : ℝ) < R + y by linarith).ne']

/-- The temperature operator `𝒯_q(ω)` as a total map `HotParam × HotW → HotW`
(using the fuel fixed point `σ_fix`, and set to `0` where `σ_fix` is not a Riccati fixed point). -/
noncomputable def hotTMap (ν c₀ β : ℝ) (σ_fix : HotParam × HotW → HotS)
    (p : HotParam × HotW) : HotW :=
  if h : 0 < ν ∧ p.1 ∈ HotAdmParam ν c₀ β ∧ hotSMap ν c₀ β (p, σ_fix p) = σ_fix p then
    let hbc := hotTVal_bdd_cont h.1 h.2.1 p.2 h.2.2
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun y : Ici (0 : ℝ) => hotTVal ν c₀ β σ_fix p y)
      (hbc.1.comp_continuous continuous_subtype_val (fun y => y.2))
      hbc.2.choose
      (fun y => by rw [Real.norm_eq_abs]; exact hbc.2.choose_spec.2 y)
  else 0

lemma hotTMap_apply {ν c₀ β : ℝ} (hν : 0 < ν) {σ_fix : HotParam × HotW → HotS}
    {q : HotParam} (hq : q ∈ HotAdmParam ν c₀ β) (ψ : HotW)
    (hfix : hotSMap ν c₀ β ((q, ψ), σ_fix (q, ψ)) = σ_fix (q, ψ)) (y : Ici (0 : ℝ)) :
    hotTMap ν c₀ β σ_fix (q, ψ) y = hotTVal ν c₀ β σ_fix (q, ψ) y := by
  unfold hotTMap
  have h : 0 < ν ∧ q ∈ HotAdmParam ν c₀ β ∧ hotSMap ν c₀ β ((q, ψ), σ_fix (q, ψ)) = σ_fix (q, ψ) :=
    ⟨hν, hq, hfix⟩
  simp only [h]
  rfl

set_option maxHeartbeats 600000 in
/-- **Part 3 of Lemma `hotregv4:Frechet`**: for any local `C^{1,1}` fuel fixed point
`σ_fix : HotParam × HotW → HotS`, the temperature operator `hotTMap ν c₀ β σ_fix` is `IsC1LipAt`
at `(q₀, ψ₀)` (continuously Fréchet differentiable into `HotW` with locally Lipschitz Fréchet
derivative). -/
theorem isC1LipAt_hotTMap {ν c₀ β : ℝ} (hν : 0 < ν)
    {q₀ : HotParam} (hq₀ : q₀ ∈ HotAdmParam ν c₀ β) (ψ₀ : HotW)
    {σ_fix : HotParam × HotW → HotS} {δ₁ : ℝ} (hδ₁ : 0 < δ₁)
    (hfp : ∀ p ∈ ball (q₀, ψ₀) δ₁, hotSMap ν c₀ β (p, σ_fix p) = σ_fix p)
    (hσ_c1 : IsC1LipAt σ_fix (q₀, ψ₀)) :
    IsC1LipAt (hotTMap ν c₀ β σ_fix) (q₀, ψ₀) := by
  obtain ⟨r_c, aMin, DE, _, _, _, DrhoR, _, hC⟩ := hotCoeffWDeriv_of_adm hν (p₀ := (q₀, ψ₀)) hq₀
  -- Scalar `WDeriv`/`CWDeriv` for `a`, `R`, `A` and `CWDeriv` for `hotSig ∘ σ_fix`
  have hca : IsC1LipAt (fun p : HotParam × HotW => p.1.1) (q₀, ψ₀) :=
    IsC1LipAt.of_contDiffAt_two (contDiffAt_fst.comp (q₀, ψ₀) contDiffAt_fst)
  have hcR : IsC1LipAt (fun p : HotParam × HotW => hotR c₀ β p.1.1) (q₀, ψ₀) :=
    IsC1LipAt.of_contDiffAt_two
      (((contDiffAt_hotR_param c₀ β hq₀.1).comp (q₀, ψ₀) contDiffAt_fst).of_le (by simp))
  have hcA : IsC1LipAt (fun p : HotParam × HotW => hotA β p.1.2.2.1 p.1.2.2.2) (q₀, ψ₀) :=
    IsC1LipAt.of_contDiffAt_two
      (((contDiffAt_hotA_param β (q₀ := q₀)).comp (q₀, ψ₀) contDiffAt_fst).of_le (by simp))
  obtain ⟨r_a, hr_a, hWa⟩ := WDeriv.of_isC1LipAt hca
  obtain ⟨r_R, hr_R, hWR⟩ := WDeriv.of_isC1LipAt hcR
  obtain ⟨r_A, hr_A, hWA⟩ := CWDeriv.of_isC1LipAt hcA
  obtain ⟨r_σ, hr_σ, hWσ⟩ := CWDeriv.of_hotS_isC1LipAt hσ_c1
  set r := min (min r_c δ₁) (min (min r_a r_R) (min r_A r_σ))
  have hr : 0 < r := lt_min (lt_min hC.hr hδ₁) (lt_min (lt_min hr_a hr_R) (lt_min hr_A hr_σ))
  have hr_c : r ≤ r_c := (min_le_left _ _).trans (min_le_left _ _)
  have hr_δ₁ : r ≤ δ₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hr_a' : r ≤ r_a := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr_R' : r ≤ r_R := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr_A' : r ≤ r_A := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr_σ' : r ≤ r_σ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hWa' := hWa.shrink hr hr_a'
  have hWR' := hWR.shrink hr hr_R'
  have hWA' := hWA.shrink hr hr_A'
  have hWσ' := hWσ.shrink hr hr_σ'
  have hWE : CWDeriv (q₀, ψ₀) r (fun p t => hotE_y ν c₀ β p.1 p.2 t) (fun t => 1 / (1 + t) ^ 2) :=
    ⟨DE, hC.hE.shrink hr hr_c, fun p hp => hC.hEc p (ball_subset_ball hr_c hp),
      fun p hp v => hC.hDEc p (ball_subset_ball hr_c hp) v⟩
  have hWrhoR : CWDeriv (q₀, ψ₀) r (fun p t => hotrhoR_y ν c₀ β p.1 p.2 t) (fun t => 1 / (1 + t)) :=
    ⟨DrhoR, hC.hrhoR.shrink hr hr_c, fun p hp => hC.hrhoRc p (ball_subset_ball hr_c hp),
      fun p hp v => hC.hDrhoRc p (ball_subset_ball hr_c hp) v⟩
  -- `ρ = ρ_r + σ` of weight `1 / (1 + t)` and `hotFuelExp` of weight `(1 + y)^{3/4}`
  have hWρ := hWrhoR.add hWσ'
  have hF_env : ∀ p ∈ ball (q₀, ψ₀) r, ∀ y ≥ (0 : ℝ),
      exp (-∫ t in (0 : ℝ)..y, (hotrhoR_y ν c₀ β p.1 p.2 t + hotSig (σ_fix p) t)) ≤
        1 * (1 + y) ^ (1 / 4 : ℝ) := by
    intro p hp y hy
    rw [one_mul]
    have hadm := hC.hadm p (ball_subset_ball hr_c hp)
    have hfix := hfp p (ball_subset_ball hr_δ₁ hp)
    obtain ⟨-, -, -, -, -, henv⟩ := hotFuel_ode_and_envelope hν hadm p.2 (σ_fix p) hfix
    exact henv y hy
  have hWF : CWDeriv (q₀, ψ₀) r (hotFuelExp ν c₀ β σ_fix) (fun y => (1 + y) ^ (3 / 4 : ℝ)) :=
    hWρ.exp_neg_integral zero_le_one hF_env
  -- Reaction `hotReac_y = (1/ν) * E * A * hotFuelExp` has `CWDeriv` of weight `(1 + t)^{-5/4}`!
  have hWreac : CWDeriv (q₀, ψ₀) r (hotReac_y ν c₀ β σ_fix) (fun t => (1 + t) ^ (-(5 / 4 : ℝ))) :=
    ((((hWE.const_mul (1 / ν)).mul hWA').mul hWF).mono_weight
      (W' := fun t => (1 + t) ^ (-(5 / 4 : ℝ))) (fun t ht => Real.rpow_nonneg (by linarith) _)
      (C := 1) zero_le_one (fun t ht => by
        have h1t : 0 < 1 + t := by linarith
        rw [mul_one, one_mul, show (1 + t) ^ (-(5 / 4 : ℝ)) = 1 / (1 + t) ^ 2 * (1 + t) ^ (3 / 4 : ℝ) by
          rw [one_div, ← Real.rpow_natCast (1 + t) 2, ← Real.rpow_neg h1t.le,
            ← Real.rpow_add h1t]; norm_num])).congr (fun p _ t _ => by unfold hotReac_y; ring)
  obtain ⟨Drf, hWrf, hrfc, hDrfc⟩ := hWreac
  -- Apply `isC1LipAt_gauss_integral` from `ProfileC1_3.lean`!
  refine isC1LipAt_gauss_integral (aStar := aMin) hC.haMin hWa' hWR'
    (fun p hp => hC.haLow p (ball_subset_ball hr_c hp))
    (fun p hp => (hC.hadm p (ball_subset_ball hr_c hp)).2.2.1.le)
    hWrf hrfc hDrfc
    (fun p hp y => hotTMap_apply hν (hC.hadm p (ball_subset_ball hr_c hp)) p.2
      (hfp p (ball_subset_ball hr_δ₁ hp)) y)

/-- Explicit quadratic Taylor remainder for `hotTMap` (`paper.txt` lines 1556–1562):
`‖𝒯_{q+h_q}(ω+h_ω) - 𝒯_q(ω) - D𝒯_q(ω)[h]‖_𝒲 ≤ C_* (‖h_q‖ + ‖h_ω‖)²`. -/
lemma hotTMap_taylor_remainder {ν c₀ β : ℝ} (hν : 0 < ν)
    {q₀ : HotParam} (hq₀ : q₀ ∈ HotAdmParam ν c₀ β) (ψ₀ : HotW)
    {σ_fix : HotParam × HotW → HotS} {δ₁ : ℝ} (hδ₁ : 0 < δ₁)
    (hfp : ∀ p ∈ ball (q₀, ψ₀) δ₁, hotSMap ν c₀ β (p, σ_fix p) = σ_fix p)
    (hσ_c1 : IsC1LipAt σ_fix (q₀, ψ₀)) :
    ∃ r > 0, ∃ Cstar : ℝ, 0 ≤ Cstar ∧
      ∀ (q : HotParam) (ψ : HotW), (q, ψ) ∈ ball (q₀, ψ₀) r →
      ∀ (hq : HotParam) (hψ : HotW), (q + hq, ψ + hψ) ∈ ball (q₀, ψ₀) r →
        ‖hotTMap ν c₀ β σ_fix (q + hq, ψ + hψ) - hotTMap ν c₀ β σ_fix (q, ψ) -
          fderiv ℝ (hotTMap ν c₀ β σ_fix) (q, ψ) (hq, hψ)‖ ≤
          Cstar * (‖hq‖ + ‖hψ‖) ^ 2 := by
  have hT_c1 := isC1LipAt_hotTMap hν hq₀ ψ₀ hδ₁ hfp hσ_c1
  obtain ⟨r, hr, L, hdiff, hlip⟩ := hT_c1
  refine ⟨r, hr, (L : ℝ), L.coe_nonneg, fun q ψ hmem hq hψ hmem' => ?_⟩
  -- Directly apply MVT on `ball (q₀, ψ₀) r` using `hlip`
  have hsub : (q + hq, ψ + hψ) - (q, ψ) = (hq, hψ) := by ext <;> simp
  have hnorm_le : ‖(hq, hψ)‖ ≤ ‖hq‖ + ‖hψ‖ := by
    rw [Prod.norm_def]; exact max_le (by linarith [norm_nonneg hψ]) (by linarith [norm_nonneg hq])
  -- Use `convex_ball` MVT directly on `[0, 1]`
  let g : ℝ → HotW := fun τ =>
    hotTMap ν c₀ β σ_fix ((q, ψ) + τ • (hq, hψ)) - τ • fderiv ℝ (hotTMap ν c₀ β σ_fix) (q, ψ) (hq, hψ)
  let g' : ℝ → HotW := fun τ =>
    (fderiv ℝ (hotTMap ν c₀ β σ_fix) ((q, ψ) + τ • (hq, hψ)) -
      fderiv ℝ (hotTMap ν c₀ β σ_fix) (q, ψ)) (hq, hψ)
  have hseg : ∀ τ ∈ Icc (0 : ℝ) 1, (q, ψ) + τ • (hq, hψ) ∈ ball (q₀, ψ₀) r := by
    intro τ hτ
    have hconv := (convex_ball (q₀, ψ₀) r) hmem hmem' (sub_nonneg.mpr hτ.2) hτ.1 (by ring)
    convert hconv using 1
    rw [← hsub, smul_sub, sub_smul, one_smul]; abel
  have hgd : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' τ) τ := by
    intro τ hτ
    have hline : HasDerivAt (fun s : ℝ => (q, ψ) + s • (hq, hψ)) (hq, hψ) τ := by
      simpa using ((hasDerivAt_id' τ).smul_const (hq, hψ)).const_add (q, ψ)
    have h1 := (hdiff _ (hseg τ hτ)).hasFDerivAt.comp_hasDerivAt τ hline
    have h2 : HasDerivAt (fun s : ℝ => s • fderiv ℝ (hotTMap ν c₀ β σ_fix) (q, ψ) (hq, hψ))
        (fderiv ℝ (hotTMap ν c₀ β σ_fix) (q, ψ) (hq, hψ)) τ := by
      simpa using (hasDerivAt_id' τ).smul_const (fderiv ℝ (hotTMap ν c₀ β σ_fix) (q, ψ) (hq, hψ))
    exact h1.sub h2
  have hgb : ∀ τ ∈ Icc (0 : ℝ) 1, ‖g' τ‖ ≤ (L : ℝ) * ‖(hq, hψ)‖ ^ 2 := by
    intro τ hτ
    have h1 := ContinuousLinearMap.le_opNorm
      (fderiv ℝ (hotTMap ν c₀ β σ_fix) ((q, ψ) + τ • (hq, hψ)) -
        fderiv ℝ (hotTMap ν c₀ β σ_fix) (q, ψ)) (hq, hψ)
    have h2 : ‖fderiv ℝ (hotTMap ν c₀ β σ_fix) ((q, ψ) + τ • (hq, hψ)) -
        fderiv ℝ (hotTMap ν c₀ β σ_fix) (q, ψ)‖ ≤ (L : ℝ) * ‖τ • (hq, hψ)‖ := by
      simpa [dist_eq_norm] using hlip.dist_le_mul _ (hseg τ hτ) _ hmem
    have h3 : ‖τ • (hq, hψ)‖ ≤ ‖(hq, hψ)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hτ.2
    calc ‖g' τ‖ ≤ ((L : ℝ) * ‖τ • (hq, hψ)‖) * ‖(hq, hψ)‖ :=
          h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
      _ ≤ ((L : ℝ) * ‖(hq, hψ)‖) * ‖(hq, hψ)‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 L.coe_nonneg) (norm_nonneg _)
      _ = (L : ℝ) * ‖(hq, hψ)‖ ^ 2 := by ring
  have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun τ hτ => (hgd τ hτ).hasDerivWithinAt) hgb
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have h1 : g 1 - g 0 = hotTMap ν c₀ β σ_fix (q + hq, ψ + hψ) - hotTMap ν c₀ β σ_fix (q, ψ) -
      fderiv ℝ (hotTMap ν c₀ β σ_fix) (q, ψ) (hq, hψ) := by
    dsimp only [g]; simp [Prod.mk_add_mk]; abel
  rw [h1, sub_zero, norm_one, mul_one] at hmv
  exact hmv.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2) L.coe_nonneg)

/-! ### Temperature contraction and `C^{1,1}` fixed point (`hotregv4:Frechet`) -/

set_option maxHeartbeats 1200000 in
/-- **Part 4 of Lemma `hotregv4:Frechet`**: around any `HotReg` parameter point `q₀`, the
temperature map `hotTMap` is a `1/2`-contraction in the `hotWEquiv R₀ hR₀` norm near the unique
temperature fixed point `ψ₀`, so `IsC1LipAt.fixedPoint` produces a local `C^{1,1}` branch
`q ↦ ψ_*(q) ∈ HotW` (together with `q ↦ σ_*(q), ρ_*(q) ∈ HotS`) solving both fixed-point
equations and reproducing the unique `HotRegionSol` at `q₀`. -/
theorem exists_hotOmegaFix_isC1LipAt {C₀ c₀ β ν : ℝ} {q₀ : HotParam}
    (hreg : HotReg C₀ c₀ β ν q₀.1 q₀.2.1 q₀.2.2.1 q₀.2.2.2) :
    ∃ (σ_fix : HotParam × HotW → HotS) (ψ_fix : HotParam → HotW)
      (δ_S ε_S δ_q ε_ψ : ℝ),
      0 < δ_S ∧ 0 < ε_S ∧ 0 < δ_q ∧ 0 < ε_ψ ∧
      (∀ q ∈ ball q₀ δ_q, q ∈ HotAdmParam ν c₀ β) ∧
      -- Riccati fixed point `σ_fix` around `(q₀, ψ_fix q₀)`
      (∀ p ∈ ball (q₀, ψ_fix q₀) δ_S, hotSMap ν c₀ β (p, σ_fix p) = σ_fix p) ∧
      (∀ p ∈ ball (q₀, ψ_fix q₀) δ_S, ∀ η ∈ ball (σ_fix (q₀, ψ_fix q₀)) ε_S,
        hotSMap ν c₀ β (p, η) = η → η = σ_fix p) ∧
      IsC1LipAt σ_fix (q₀, ψ_fix q₀) ∧
      IsC1LipAt (fun p => hotRhoRMap ν c₀ β p + σ_fix p) (q₀, ψ_fix q₀) ∧
      -- Temperature map `hotTMap` is `C^{1,1}` at `(q₀, ψ_fix q₀)`
      IsC1LipAt (hotTMap ν c₀ β σ_fix) (q₀, ψ_fix q₀) ∧
      -- Temperature fixed point `ψ_fix` and induced `σ_q`, `ρ_q` are `C^{1,1}` at `q₀`
      (∀ q ∈ ball q₀ δ_q, (q, ψ_fix q) ∈ ball (q₀, ψ_fix q₀) δ_S) ∧
      (∀ q ∈ ball q₀ δ_q, hotTMap ν c₀ β σ_fix (q, ψ_fix q) = ψ_fix q) ∧
      (∀ q ∈ ball q₀ δ_q, ∀ ψ ∈ ball (ψ_fix q₀) ε_ψ,
        hotTMap ν c₀ β σ_fix (q, ψ) = ψ → ψ = ψ_fix q) ∧
      ‖hotWEquiv (hotR c₀ β q₀.1) (hotReg_mem_hotAdmParam hreg).2.2.1.le (ψ_fix q₀)‖ ≤ hotδ β / 2 ∧
      ‖hotSEquiv (hotR c₀ β q₀.1) (hotReg_mem_hotAdmParam hreg).2.2.1.le
        (σ_fix (q₀, ψ_fix q₀))‖ ≤ 9 / 2 ∧
      IsC1LipAt ψ_fix q₀ ∧
      IsC1LipAt (fun q => σ_fix (q, ψ_fix q)) q₀ ∧
      IsC1LipAt (fun q => hotRhoRMap ν c₀ β (q, ψ_fix q) + σ_fix (q, ψ_fix q)) q₀ := by
  have hq₀ : q₀ ∈ HotAdmParam ν c₀ β := hotReg_mem_hotAdmParam hreg
  have hν : 0 < ν := by linarith [hreg.2.1.1]
  have hD := hotData_regime hreg.2.1 hreg.1 hreg.2.2.1 hreg.2.2.2.1 hreg.2.2.2.2.1
    hreg.2.2.2.2.2.1 hreg.2.2.2.2.2.2.1 hreg.2.2.2.2.2.2.2.1 hreg.2.2.2.2.2.2.2.2
  set R₀ := hotR c₀ β q₀.1
  have hR₁ : 1 ≤ R₀ := hq₀.2.2.1.le
  have hR₀ : 0 < R₀ := by linarith
  set W₀ := Wfree q₀.1 R₀ (hotwp ν q₀.1 β q₀.2.2.1 q₀.2.2.2)
  set A₀ := hotA β q₀.2.2.1 q₀.2.2.2
  set P₀ := Pstar q₀.1
  set δ := hotδ β
  have hδ : 0 < δ := hD.hδ
  have ha₀ : 0 < q₀.1 := hD.ha
  have hμ₀ : 0 < q₀.2.1 := hD.hμ
  have hA₀ : 0 < A₀ := hD.hA
  -- Extract the unique hot BVP solution at `q₀` via `hD.hot_bvp`
  obtain ⟨f₀, f₀', w₀, w₀', hsol₀, hf₀R, hw₀R, hσ₀b, hω₀b, hE₀b, hf₀pos, -, -, -⟩ := hD.hot_bvp
  -- Show `0 ≤ x² (w₀'(x) - vA a₀ x) ≤ δ / 2` on `[R₀, ∞)`!
  have hω₀_half : ∀ x ≥ R₀, 0 ≤ x ^ 2 * (w₀' x - vA q₀.1 x) ∧ x ^ 2 * (w₀' x - vA q₀.1 x) ≤ δ / 2 := by
    intro x hx
    have hx0 : 0 < x := hR₀.trans_le hx
    have hx1 : 1 ≤ x := hR₁.trans hx
    obtain ⟨hnn, hup⟩ := hω₀b x hx
    refine ⟨mul_nonneg (sq_nonneg x) hnn, ?_⟩
    have hpow : (x / R₀) ^ (q₀.2.1 / q₀.1) ≤ x := by
      have h1 : (x / R₀) ^ (q₀.2.1 / q₀.1) ≤ x ^ (q₀.2.1 / q₀.1) :=
        Real.rpow_le_rpow (by positivity) (div_le_self hx0.le hR₁) (by positivity)
      have h2 : x ^ (q₀.2.1 / q₀.1) ≤ x ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by rw [div_le_iff₀ ha₀]; linarith [hD.hμa4])
      simpa using h1.trans h2
    have hC3 : (1 / ν) * exp 1 * (2 * P₀ ^ 2) * A₀ / q₀.1 ≤ δ / 2 := by
      have hΘ : 1 ≤ hotTheta ν R₀ (2 * P₀ ^ 2) (P₀ / 5) (P₀ / 20) := hD.hTheta
      have hsm := hD.hsmall
      rw [div_le_iff₀ ha₀]
      have h1 : 2 * ((1 / ν) * exp 1 * (2 * P₀ ^ 2) * A₀) * 1 ≤
          2 * (1 / ν) * exp 1 * (2 * P₀ ^ 2) * A₀ * hotTheta ν R₀ (2 * P₀ ^ 2) (P₀ / 5) (P₀ / 20) := by
        have e : 2 * ((1 / ν) * exp 1 * (2 * P₀ ^ 2) * A₀) =
            2 * (1 / ν) * exp 1 * (2 * P₀ ^ 2) * A₀ := by ring
        rw [e]; exact mul_le_mul_of_nonneg_left hΘ (by positivity)
      linarith
    calc x ^ 2 * (w₀' x - vA q₀.1 x)
        ≤ x ^ 2 * ((1 / ν) * exp 1 * (2 * P₀ ^ 2) * A₀ / q₀.1 * (x / R₀) ^ (q₀.2.1 / q₀.1) / x ^ 3) :=
          mul_le_mul_of_nonneg_left hup (sq_nonneg x)
      _ = ((1 / ν) * exp 1 * (2 * P₀ ^ 2) * A₀ / q₀.1) * ((x / R₀) ^ (q₀.2.1 / q₀.1) / x) := by
          field_simp [hx0.ne']
      _ ≤ (δ / 2) * 1 := by
          refine mul_le_mul hC3 ((div_le_one hx0).mpr hpow) (by positivity) (by positivity)
      _ = δ / 2 := mul_one _
  -- Package `τw₀ ∈ Ici R₀ →ᵇ ℝ` and pull back to `ψ₀ ∈ HotW`
  have hw₀'c : ContinuousOn (fun x => w₀' x - vA q₀.1 x) (Ici R₀) := fun x hx =>
    ((hsol₀ x hx).2.2.2.continuousAt.sub (hasDerivAt_vA ha₀ x).continuousAt).continuousWithinAt
  let τw₀ : Ici R₀ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : Ici R₀ => (x : ℝ) ^ 2 * (w₀' x - vA q₀.1 x))
    ((continuous_subtype_val.pow 2).mul hw₀'c.domRestrict) (δ / 2) (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hω₀_half x x.2).1]; exact (hω₀_half x x.2).2)
  have hτw₀_half : ‖τw₀‖ ≤ δ / 2 := (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x => by
    change |(x : ℝ) ^ 2 * (w₀' x - vA q₀.1 x)| ≤ δ / 2
    rw [abs_of_nonneg (hω₀_half x x.2).1]; exact (hω₀_half x x.2).2
  have hτw₀_δ : ‖τw₀‖ ≤ δ := by linarith
  let ψ₀ : HotW := (hotWEquiv R₀ hR₁).symm τw₀
  have hJψ₀ : hotWEquiv R₀ hR₁ ψ₀ = τw₀ := (hotWEquiv R₀ hR₁).apply_symm_apply τw₀
  -- Agreement `w₀ x = W₀ x + omOf τw₀ x` and `Etr W₀ τw₀ x = exp (w₀ x)` on `[R₀, ∞)`
  have hsig2_w₀ : ∀ x ≥ R₀, sig2 τw₀ x = w₀' x - vA q₀.1 x := by
    intro x hx
    rw [sig2_of_le τw₀ hx]
    change (x ^ 2 * (w₀' x - vA q₀.1 x)) / x ^ 2 = w₀' x - vA q₀.1 x
    field_simp [(hR₀.trans_le hx).ne']
  have hom_w₀ : ∀ x ≥ R₀, omOf τw₀ x = w₀ x - W₀ x := by
    intro x hx
    have hq : ∀ t ∈ Icc R₀ x, HasDerivAt (fun s => omOf τw₀ s - (w₀ s - W₀ s)) 0 t := by
      intro t ht
      have h := (hasDerivAt_omOf hR₀ τw₀ t).sub ((hsol₀ t ht.1).2.2.1.sub (hD.hW t))
      exact h.congr_deriv (by rw [hsig2_w₀ t ht.1]; ring)
    have h0 := eq_of_hasDerivAt_zero hx hq
    simp only [omOf_self, hw₀R, sub_self] at h0
    linarith
  have hEtr_w₀ : ∀ x ≥ R₀, Etr W₀ τw₀ x = exp (w₀ x) := by
    intro x hx; unfold Etr; rw [hom_w₀ x hx]; ring_nf
  -- Build the local `C^{1,1}` fuel fixed point `σ_fix` at `(q₀, ψ₀)` via `exists_hotSigmaFix_isC1LipAt`
  have hT₀ := hD.tempData hτw₀_δ
  rw [← hJψ₀] at hT₀
  obtain ⟨σ_fix, δ_S, ε_S, hδ_S, hε_S, hσ₀_norm, hfpS, huniqS, hσ_c1, hρ_c1⟩ :=
    exists_hotSigmaFix_isC1LipAt hν hq₀ hT₀ hD.hM hD.hMa
  have hσ₀_92 : ‖hotSEquiv R₀ hR₁ (σ_fix (q₀, ψ₀))‖ ≤ 9 / 2 := by linarith
  -- `hotTMap ν c₀ β σ_fix` is `IsC1LipAt` at `(q₀, ψ₀)`!
  have hT_c1 : IsC1LipAt (hotTMap ν c₀ β σ_fix) (q₀, ψ₀) :=
    isC1LipAt_hotTMap hν hq₀ ψ₀ hδ_S hfpS hσ_c1
  -- Show `(q₀, ψ₀)` is a fixed point of `hotTMap ν c₀ β σ_fix`!
  have hT_fix₀ : hotTMap ν c₀ β σ_fix (q₀, ψ₀) = ψ₀ := by
    have hfixS₀ : hotSMap ν c₀ β ((q₀, ψ₀), σ_fix (q₀, ψ₀)) = σ_fix (q₀, ψ₀) :=
      hfpS (q₀, ψ₀) (mem_ball_self hδ_S)
    obtain ⟨σ_ext, hσec, hσeeq, hσed, -, -⟩ := hotFuel_ode_and_envelope hν hq₀ ψ₀ (σ_fix (q₀, ψ₀)) hfixS₀
    -- By `fuel_riccati` uniqueness, `σ_ext` agrees with `σ_f(τw₀)` and `f₀ = fuelOf A₀ R₀ (rhoR + σ_ext)`!
    have hT₀' := hD.tempData hτw₀_δ
    obtain ⟨σ_ric, hσrc, hσrb, hσrd, hσruniq⟩ := hT₀'.fuel_riccati hD.hM hD.hMa
    have hσe_b : ∀ x ≥ R₀, |σ_ext x| ≤ 6 / x := by
      intro x hx
      have hx0 : 0 < x := hR₀.trans_le hx
      have hy : 0 ≤ x - R₀ := sub_nonneg.mpr hx
      rw [hσeeq x hx, ← sigOf_hotSEquiv R₀ hR₁ (σ_fix (q₀, ψ₀)) hy, show R₀ + (x - R₀) = x by ring]
      calc |sigOf (hotSEquiv R₀ hR₁ (σ_fix (q₀, ψ₀))) x|
          ≤ ‖hotSEquiv R₀ hR₁ (σ_fix (q₀, ψ₀))‖ / x := abs_sigOf_le hR₀ _ hx
        _ ≤ 6 / x := div_le_div_of_nonneg_right (by linarith) hx0.le
    have hσed' : ∀ x ≥ R₀, HasDerivAt σ_ext (kR ν q₀.1 q₀.2.1 (Etr W₀ τw₀) x * σ_ext x +
        σ_ext x ^ 2 - rhoRd ν q₀.1 q₀.2.1 (Etr W₀ τw₀) (Etr' W₀ (vA q₀.1) τw₀) x) x := by
      intro x hx
      have h := hσed x hx
      change HasDerivAt σ_ext (kR ν q₀.1 q₀.2.1 (Etr W₀ (hotWEquiv R₀ hR₁ ψ₀)) x * σ_ext x +
        σ_ext x ^ 2 - rhoRd ν q₀.1 q₀.2.1 (Etr W₀ (hotWEquiv R₀ hR₁ ψ₀))
          (Etr' W₀ (vA q₀.1) (hotWEquiv R₀ hR₁ ψ₀)) x) x at h
      rwa [hJψ₀] at h
    have hσe_eq_ric : ∀ x ≥ R₀, σ_ext x = σ_ric x := hσruniq σ_ext hσed' hσe_b
    have hf₀_eq : ∀ x ≥ R₀, f₀ x = fuelOf A₀ R₀ (fun s => rhoR ν q₀.1 q₀.2.1 (Etr W₀ τw₀) s +
        hotSig (σ_fix (q₀, ψ₀)) (s - R₀)) x := by
      have hf_ric := hT₀'.fuel_unique hσrc hσruniq (f₁ := f₀) (f₁' := f₀')
        (fun x hx => (hsol₀ x hx).1)
        (fun x hx => by rw [hEtr_w₀ x hx]; exact (hsol₀ x hx).2.1)
        (fun x hx => (hf₀pos x hx).1) hf₀R
        (fun x hx => by rw [rhoR_congr (E₂ := fun y => exp (w₀ y)) (hEtr_w₀ x hx)]; exact hσ₀b x hx)
      intro x hx
      rw [hf_ric x hx]
      unfold fuelOf
      refine congrArg (fun z => A₀ * exp (-z)) ?_
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le hx] at hs
      rw [← hσe_eq_ric s hs.1, hσeeq s hs.1]
    -- `w₀' - vA a₀` equals the Gaussian backward integral by `backKernel_gauss.back_unique`
    set K₀ : ℝ → ℝ := fun x => q₀.1 * x ^ 2 / 2
    have hG : BackKernel R₀ K₀ (fun x => q₀.1 * x) := backKernel_gauss ha₀ hR₀.le
    set r₀ : ℝ → ℝ := fun x => (1 / ν) * Etr W₀ τw₀ x *
      fuelOf A₀ R₀ (fun s => rhoR ν q₀.1 q₀.2.1 (Etr W₀ τw₀) s + hotSig (σ_fix (q₀, ψ₀)) (s - R₀)) x
    have hr₀_eq : ∀ x ≥ R₀, r₀ x = (1 / ν) * exp (w₀ x) * f₀ x := fun x hx => by
      dsimp only [r₀]; rw [hEtr_w₀ x hx, hf₀_eq x hx]
    have hFuelSig₀ : FuelSigma ν q₀.1 q₀.2.1 R₀ 6 W₀ (vA q₀.1) τw₀ σ_ric := ⟨hσrc, hσrb, hσrd⟩
    have hr₀_int : ∀ x ≥ R₀, IntegrableOn (fun t => exp (-K₀ t) * r₀ t) (Ioi x) := by
      intro x hx
      have hrf_eq : ∀ t ≥ R₀, r₀ t = (1 / ν) * Etr W₀ τw₀ t *
          fuelOf A₀ R₀ (fun s => rhoR ν q₀.1 q₀.2.1 (Etr W₀ τw₀) s + σ_ric s) t := by
        intro t ht
        dsimp only [r₀]; unfold fuelOf
        refine congrArg (fun z => (1 / ν) * Etr W₀ τw₀ t * (A₀ * exp (-z))) ?_
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le ht] at hs
        rw [← hσeeq s hs.1, hσe_eq_ric s hs.1]
      have hrc : ContinuousOn r₀ (Ici R₀) := by
        refine ContinuousOn.congr ?_ (fun t ht => hr₀_eq t (mem_Ici.mp ht))
        exact (continuousOn_const.mul (continuous_exp.comp_continuousOn
          (fun t ht => (hsol₀ t ht).2.2.1.continuousAt.continuousWithinAt))).mul
          (fun t ht => (hsol₀ t ht).1.continuousAt.continuousWithinAt)
      set C₃ := (1 / ν) * exp 1 * (2 * P₀ ^ 2) * A₀ * hotTheta ν R₀ (2 * P₀ ^ 2) (P₀ / 5) (P₀ / 20)
      refine hG.integrableOn_back hrc (G := C₃ / (q₀.1 * (R₀ ^ 2 * √R₀))) (fun t ht => ?_) hx
      rw [hrf_eq t ht, abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity)
        (show 0 ≤ Etr W₀ τw₀ t from (exp_pos _).le)) (fuelOf_pos hD.hA _ _).le)]
      exact (hD.r_le hτw₀_δ hFuelSig₀ ht).trans
        (inv_three_halves_le ha₀ (by have := hD.hA; have := hD.hTheta; positivity) hR₀ ht)
    have hback_w₀ : ∀ x ≥ R₀, w₀' x - vA q₀.1 x = back K₀ r₀ x := by
      intro x hx
      refine hG.back_unique (hr₀_int x hx) (σ := fun s => w₀' s - vA q₀.1 s)
        (fun t ht => ?_) (B := δ / R₀ ^ 2) (fun t ht => ?_)
      · have htR : R₀ ≤ t := hx.trans ht
        refine ((hsol₀ t htR).2.2.2.sub (hasDerivAt_vA ha₀ t)).congr_deriv ?_
        rw [hr₀_eq t htR]; ring
      · have htR : R₀ ≤ t := hx.trans ht
        have h1 := hω₀_half t htR
        have ht0 : 0 < t := hR₀.trans_le htR
        rw [abs_of_nonneg (hω₀b t htR).1]
        calc w₀' t - vA q₀.1 t = (t ^ 2 * (w₀' t - vA q₀.1 t)) / t ^ 2 := by field_simp [ht0.ne']
          _ ≤ (δ / 2) / t ^ 2 := div_le_div_of_nonneg_right h1.2 (sq_nonneg t)
          _ ≤ δ / R₀ ^ 2 := div_le_div₀ hδ.le (by linarith) (by positivity)
              (pow_le_pow_left₀ hR₀.le htR 2)
    -- Match pointwise in `HotW`!
    ext y
    have hy : 0 ≤ (y : ℝ) := y.2
    rw [hotTMap_apply hν hq₀ ψ₀ hfixS₀ y, hotTVal_eq_back hR₁ ψ₀ hy]
    have h1 : ψ₀ y = (1 + (y : ℝ)) ^ 2 / (R₀ + y) ^ 2 * τw₀ ⟨R₀ + y, Set.mem_Ici.mpr (by linarith)⟩ := by
      change ((1 + (y : ℝ)) / (R₀ + y)) ^ 2 * τw₀ ⟨R₀ + y, Set.mem_Ici.mpr (by linarith)⟩ = _
      rw [div_pow]
    rw [h1]
    have h2 : τw₀ ⟨R₀ + y, Set.mem_Ici.mpr (by linarith)⟩ =
        (R₀ + y) ^ 2 * (w₀' (R₀ + y) - vA q₀.1 (R₀ + y)) := rfl
    rw [h2, hback_w₀ (R₀ + y) (by linarith)]
    rw [show hotWEquiv (hotR c₀ β q₀.1) hR₁ ψ₀ = τw₀ from hJψ₀]
    change (1 + (y : ℝ)) ^ 2 * back K₀ r₀ (R₀ + y) =
      (1 + (y : ℝ)) ^ 2 / (R₀ + y) ^ 2 * ((R₀ + y) ^ 2 * back K₀ r₀ (R₀ + y))
    field_simp [(show (0 : ℝ) < R₀ + y by linarith).ne']
  -- Prove `id - D₂ hotTMap (q₀, ψ₀)` is invertible via `isInvertible_id_sub_of_equiv_contraction`!
  have hinvT : ContinuousLinearMap.IsInvertible
      (ContinuousLinearMap.id ℝ HotW -
        (fderiv ℝ (hotTMap ν c₀ β σ_fix) (q₀, ψ₀)).comp
          (ContinuousLinearMap.inr ℝ HotParam HotW)) := by
    have hF : HasFDerivAt (fun ψ : HotW => hotTMap ν c₀ β σ_fix (q₀, ψ))
        ((fderiv ℝ (hotTMap ν c₀ β σ_fix) (q₀, ψ₀)).comp
          (ContinuousLinearMap.inr ℝ HotParam HotW)) ψ₀ := by
      obtain ⟨rT, hrT, _, hdT, _⟩ := hT_c1
      exact (hdT _ (mem_ball_self hrT)).hasFDerivAt.comp ψ₀
        ((hasFDerivAt_const q₀ ψ₀).prodMk (hasFDerivAt_id ψ₀))
    -- Find `r_σc > 0` so `‖hotSEquiv R₀ hR₁ (σ_fix (q₀, ψ))‖ ≤ 6` for `dist ψ ψ₀ < r_σc`
    have hcont_σ : ContinuousAt (fun ψ : HotW => hotSEquiv R₀ hR₁ (σ_fix (q₀, ψ))) ψ₀ :=
      (hotSEquiv R₀ hR₁).continuous.continuousAt.comp
        (hσ_c1.continuousAt.comp (continuousAt_const.prodMk continuousAt_id))
    obtain ⟨r_σc, hr_σc, hσ_ball⟩ := Metric.continuousAt_iff.mp hcont_σ (3 / 2) (by norm_num)
    set r_τ : ℝ := min (min (δ / 2) (δ_S / 2)) r_σc
    have hr_τ : 0 < r_τ := lt_min (lt_min (by positivity) (by positivity)) hr_σc
    rw [← hF.fderiv]
    refine isInvertible_id_sub_of_equiv_contraction (hotWEquiv R₀ hR₁) (r := r_τ) (K := 1 / 2)
      hr_τ (by norm_num) (by norm_num) hF.differentiableAt ?_
    intro τ hτ
    have hτ_dist : ‖τ - τw₀‖ < r_τ := by
      rw [← dist_eq_norm, ← hJψ₀]; exact mem_ball.mp hτ
    have hτ_δ : ‖τ‖ ≤ δ := by
      have h1 : ‖τ‖ ≤ ‖τ - τw₀‖ + ‖τw₀‖ := by
        simpa [sub_add_cancel] using norm_add_le (τ - τw₀) τw₀
      have h2 : r_τ ≤ δ / 2 := (min_le_left _ _).trans (min_le_left _ _)
      linarith
    let ψ : HotW := (hotWEquiv R₀ hR₁).symm τ
    have hJψ : hotWEquiv R₀ hR₁ ψ = τ := (hotWEquiv R₀ hR₁).apply_symm_apply τ
    have hψ_dist : dist ψ ψ₀ < r_τ := by
      rw [dist_eq_norm]
      have h1 : ‖ψ - ψ₀‖ ≤ ‖hotWEquiv R₀ hR₁ (ψ - ψ₀)‖ := norm_le_norm_hotWEquiv R₀ hR₁ (ψ - ψ₀)
      rw [map_sub, hJψ, hJψ₀] at h1
      exact lt_of_le_of_lt h1 hτ_dist
    have hmem_S : (q₀, ψ) ∈ ball (q₀, ψ₀) δ_S := by
      rw [mem_ball, Prod.dist_eq, dist_self]
      have h1 : r_τ ≤ δ_S / 2 := (min_le_left _ _).trans (min_le_right _ _)
      exact max_lt hδ_S (by linarith)
    have hfixS : hotSMap ν c₀ β ((q₀, ψ), σ_fix (q₀, ψ)) = σ_fix (q₀, ψ) := hfpS _ hmem_S
    have hfixS₀ : hotSMap ν c₀ β ((q₀, ψ₀), σ_fix (q₀, ψ₀)) = σ_fix (q₀, ψ₀) :=
      hfpS _ (mem_ball_self hδ_S)
    have hσ_norm : ‖hotSEquiv R₀ hR₁ (σ_fix (q₀, ψ))‖ ≤ 6 := by
      have h1 : dist ψ ψ₀ < r_σc := lt_of_lt_of_le hψ_dist (min_le_right _ _)
      have h2 := hσ_ball h1
      rw [dist_eq_norm] at h2
      have h3 : ‖hotSEquiv R₀ hR₁ (σ_fix (q₀, ψ))‖ ≤
          ‖hotSEquiv R₀ hR₁ (σ_fix (q₀, ψ)) - hotSEquiv R₀ hR₁ (σ_fix (q₀, ψ₀))‖ +
            ‖hotSEquiv R₀ hR₁ (σ_fix (q₀, ψ₀))‖ := by
        simpa [sub_add_cancel] using norm_add_le
          (hotSEquiv R₀ hR₁ (σ_fix (q₀, ψ)) - hotSEquiv R₀ hR₁ (σ_fix (q₀, ψ₀)))
          (hotSEquiv R₀ hR₁ (σ_fix (q₀, ψ₀)))
      linarith
    -- Build `FuelSigma` at both `τ` and `τw₀` from `hotFuel_ode_and_envelope`
    obtain ⟨σ₁, hσ₁c, hσ₁eq, hσ₁d, -, -⟩ := hotFuel_ode_and_envelope hν hq₀ ψ (σ_fix (q₀, ψ)) hfixS
    obtain ⟨σ₂, hσ₂c, hσ₂eq, hσ₂d, -, -⟩ := hotFuel_ode_and_envelope hν hq₀ ψ₀ (σ_fix (q₀, ψ₀)) hfixS₀
    have hFS₁ : FuelSigma ν q₀.1 q₀.2.1 R₀ 6 W₀ (vA q₀.1) τ σ₁ := by
      refine ⟨hσ₁c, fun x hx => ?_, fun x hx => ?_⟩
      · have hx0 : 0 < x := hR₀.trans_le hx
        have hy : 0 ≤ x - R₀ := sub_nonneg.mpr hx
        rw [hσ₁eq x hx, ← sigOf_hotSEquiv R₀ hR₁ (σ_fix (q₀, ψ)) hy, show R₀ + (x - R₀) = x by ring]
        exact (abs_sigOf_le hR₀ _ hx).trans (div_le_div_of_nonneg_right hσ_norm hx0.le)
      · have h := hσ₁d x hx
        change HasDerivAt σ₁ (kR ν q₀.1 q₀.2.1 (Etr W₀ (hotWEquiv R₀ hR₁ ψ)) x * σ₁ x +
          σ₁ x ^ 2 - rhoRd ν q₀.1 q₀.2.1 (Etr W₀ (hotWEquiv R₀ hR₁ ψ))
            (Etr' W₀ (vA q₀.1) (hotWEquiv R₀ hR₁ ψ)) x) x at h
        rwa [hJψ] at h
    have hFS₂ : FuelSigma ν q₀.1 q₀.2.1 R₀ 6 W₀ (vA q₀.1) τw₀ σ₂ := by
      refine ⟨hσ₂c, fun x hx => ?_, fun x hx => ?_⟩
      · have hx0 : 0 < x := hR₀.trans_le hx
        have hy : 0 ≤ x - R₀ := sub_nonneg.mpr hx
        rw [hσ₂eq x hx, ← sigOf_hotSEquiv R₀ hR₁ (σ_fix (q₀, ψ₀)) hy, show R₀ + (x - R₀) = x by ring]
        exact (abs_sigOf_le hR₀ _ hx).trans (div_le_div_of_nonneg_right (by linarith) hx0.le)
      · have h := hσ₂d x hx
        change HasDerivAt σ₂ (kR ν q₀.1 q₀.2.1 (Etr W₀ (hotWEquiv R₀ hR₁ ψ₀)) x * σ₂ x +
          σ₂ x ^ 2 - rhoRd ν q₀.1 q₀.2.1 (Etr W₀ (hotWEquiv R₀ hR₁ ψ₀))
            (Etr' W₀ (vA q₀.1) (hotWEquiv R₀ hR₁ ψ₀)) x) x at h
        rwa [hJψ₀] at h
    -- Contraction estimate via `HotData.r_sub_le` + `inv_three_halves_le` + `backKernel_gauss`
    set K₀ : ℝ → ℝ := fun x => q₀.1 * x ^ 2 / 2
    have hG : BackKernel R₀ K₀ (fun x => q₀.1 * x) := backKernel_gauss ha₀ hR₀.le
    set C₃ := (1 / ν) * exp 1 * (2 * P₀ ^ 2) * A₀ * hotTheta ν R₀ (2 * P₀ ^ 2) (P₀ / 5) (P₀ / 20)
    have hC₃0 : 0 ≤ C₃ := by have := hD.hA; have := hD.hTheta; positivity
    have hC₃a : C₃ / q₀.1 ≤ 1 / 2 := by
      have h1 : C₃ / q₀.1 ≤ δ / 2 := by rw [div_le_iff₀ ha₀]; linarith [hD.hsmall]
      linarith [hD.hδ1]
    set rf₁ : ℝ → ℝ := fun x => (1 / ν) * Etr W₀ τ x *
      fuelOf A₀ R₀ (fun s => rhoR ν q₀.1 q₀.2.1 (Etr W₀ τ) s + σ₁ s) x
    set rf₂ : ℝ → ℝ := fun x => (1 / ν) * Etr W₀ τw₀ x *
      fuelOf A₀ R₀ (fun s => rhoR ν q₀.1 q₀.2.1 (Etr W₀ τw₀) s + σ₂ s) x
    have hT_eq_back : ∀ (ψ' : HotW) (τ' : Ici R₀ →ᵇ ℝ) (σ' : ℝ → ℝ),
        hotWEquiv R₀ hR₁ ψ' = τ' →
        hotSMap ν c₀ β ((q₀, ψ'), σ_fix (q₀, ψ')) = σ_fix (q₀, ψ') →
        (∀ x ≥ R₀, σ' x = hotSig (σ_fix (q₀, ψ')) (x - R₀)) →
        ∀ x : Ici R₀,
          hotWEquiv R₀ hR₁ (hotTMap ν c₀ β σ_fix (q₀, ψ')) x =
          (x : ℝ) ^ 2 * back K₀ (fun t => (1 / ν) * Etr W₀ τ' t *
            fuelOf A₀ R₀ (fun s => rhoR ν q₀.1 q₀.2.1 (Etr W₀ τ') s + σ' s) t) x := by
      intro ψ' τ' σ' hJ' hfix' hσeq' x
      have hx : R₀ ≤ (x : ℝ) := x.2
      have hy : 0 ≤ (x : ℝ) - R₀ := sub_nonneg.mpr hx
      have h1 : hotWEquiv R₀ hR₁ (hotTMap ν c₀ β σ_fix (q₀, ψ')) x =
          (x : ℝ) ^ 2 / (1 + ((x : ℝ) - R₀)) ^ 2 *
            hotTMap ν c₀ β σ_fix (q₀, ψ') ⟨(x : ℝ) - R₀, hy⟩ := by
        change ((x : ℝ) / (1 + ((x : ℝ) - R₀))) ^ 2 *
            hotTMap ν c₀ β σ_fix (q₀, ψ') ⟨(x : ℝ) - R₀, hy⟩ = _
        rw [div_pow]
      rw [h1, hotTMap_apply hν hq₀ ψ' hfix' ⟨(x : ℝ) - R₀, hy⟩, hotTVal_eq_back hR₁ ψ' hy,
        show R₀ + ((x : ℝ) - R₀) = (x : ℝ) by ring]
      change (x : ℝ) ^ 2 / (1 + ((x : ℝ) - R₀)) ^ 2 *
          ((1 + ((x : ℝ) - R₀)) ^ 2 * back K₀ (fun t => (1 / ν) * Etr W₀ (hotWEquiv R₀ hR₁ ψ') t *
            fuelOf A₀ R₀ (fun s => rhoR ν q₀.1 q₀.2.1 (Etr W₀ (hotWEquiv R₀ hR₁ ψ')) s +
              hotSig (σ_fix (q₀, ψ')) (s - R₀)) t) x) = _
      rw [hJ']
      have hbe : back K₀ (fun t => (1 / ν) * Etr W₀ τ' t *
            fuelOf A₀ R₀ (fun s => rhoR ν q₀.1 q₀.2.1 (Etr W₀ τ') s + hotSig (σ_fix (q₀, ψ')) (s - R₀)) t) x =
          back K₀ (fun t => (1 / ν) * Etr W₀ τ' t *
            fuelOf A₀ R₀ (fun s => rhoR ν q₀.1 q₀.2.1 (Etr W₀ τ') s + σ' s) t) x := by
        unfold back
        refine congrArg (fun z => exp (K₀ x) * z) ?_
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        have htR : R₀ ≤ t := le_trans hx (mem_Ioi.mp ht).le
        unfold fuelOf
        refine congrArg (fun z => exp (-K₀ t) * (1 / ν * Etr W₀ τ' t * (A₀ * exp (-z)))) ?_
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le htR] at hs
        rw [hσeq' s hs.1]
      rw [hbe]
      field_simp [(show (0 : ℝ) < 1 + ((x : ℝ) - R₀) by linarith).ne']
    have hint_rf : ∀ (τ' : Ici R₀ →ᵇ ℝ) (hτ' : ‖τ'‖ ≤ δ) (σ' : ℝ → ℝ)
        (hFS' : FuelSigma ν q₀.1 q₀.2.1 R₀ 6 W₀ (vA q₀.1) τ' σ') (x : ℝ), R₀ ≤ x →
        IntegrableOn (fun t => exp (-K₀ t) * ((1 / ν) * Etr W₀ τ' t *
          fuelOf A₀ R₀ (fun s => rhoR ν q₀.1 q₀.2.1 (Etr W₀ τ') s + σ' s) t)) (Ioi x) := by
      intro τ' hτ' σ' hFS' x hx
      have hT' := hD.tempData hτ'
      have hrc : Continuous (fun t => (1 / ν) * Etr W₀ τ' t *
          fuelOf A₀ R₀ (fun s => rhoR ν q₀.1 q₀.2.1 (Etr W₀ τ') s + σ' s) t) :=
        (continuous_const.mul hT'.continuous_E).mul
          (continuous_iff_continuousAt.mpr fun t =>
            (hasDerivAt_fuelOf (A := A₀) (R := R₀) (hT'.continuous_rhoR.add hFS'.1) t).continuousAt)
      refine hG.integrableOn_back hrc.continuousOn (G := C₃ / (q₀.1 * (R₀ ^ 2 * √R₀))) (fun t ht => ?_) hx
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity)
        (show 0 ≤ Etr W₀ τ' t from (exp_pos _).le)) (fuelOf_pos hD.hA _ _).le)]
      exact (hD.r_le hτ' hFS' ht).trans (inv_three_halves_le ha₀ hC₃0 hR₀ ht)
    rw [BoundedContinuousFunction.norm_le (by positivity)]
    intro x
    have hx : R₀ ≤ (x : ℝ) := x.2
    have hx0 : 0 < (x : ℝ) := hR₀.trans_le hx
    rw [FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs]
    change |hotWEquiv R₀ hR₁ (hotTMap ν c₀ β σ_fix (q₀, ψ)) x -
        hotWEquiv R₀ hR₁ (hotTMap ν c₀ β σ_fix (q₀, ψ₀)) x| ≤ _
    rw [hT_eq_back ψ τ σ₁ hJψ hfixS hσ₁eq x, hT_eq_back ψ₀ τw₀ σ₂ hJψ₀ hfixS₀ hσ₂eq x,
      ← mul_sub, BackKernel.back_sub (hint_rf τ hτ_δ σ₁ hFS₁ x hx) (hint_rf τw₀ hτw₀_δ σ₂ hFS₂ x hx),
      abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hdiff_dom : ∀ t ≥ (x : ℝ), |rf₁ t - rf₂ t| ≤
        (C₃ * dist τ τw₀ / (q₀.1 * ((x : ℝ) ^ 2 * √(x : ℝ)))) * (q₀.1 * t) := fun t ht =>
      (hD.r_sub_le hτ_δ hτw₀_δ hFS₁ hFS₂ (hx.trans ht)).trans
        (inv_three_halves_le ha₀ (by positivity) hx0 ht)
    have hbb := hG.abs_back_le hx hdiff_dom
    have hsq1 : 1 ≤ √(x : ℝ) := by
      rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt (hR₁.trans hx)
    have hstep : (x : ℝ) ^ 2 * |back K₀ (fun t => rf₁ t - rf₂ t) x| ≤ C₃ * dist τ τw₀ / q₀.1 := by
      calc (x : ℝ) ^ 2 * |back K₀ (fun t => rf₁ t - rf₂ t) x|
          ≤ (x : ℝ) ^ 2 * (C₃ * dist τ τw₀ / (q₀.1 * ((x : ℝ) ^ 2 * √(x : ℝ)))) :=
            mul_le_mul_of_nonneg_left hbb (sq_nonneg _)
        _ = (C₃ * dist τ τw₀ / q₀.1) / √(x : ℝ) := by field_simp [ha₀.ne', hx0.ne', (Real.sqrt_pos.mpr hx0).ne']
        _ ≤ C₃ * dist τ τw₀ / q₀.1 := div_le_self (by positivity) hsq1
    rw [dist_eq_norm] at hstep
    rw [hJψ₀]
    calc (x : ℝ) ^ 2 * |back K₀ (fun t => rf₁ t - rf₂ t) x|
        ≤ C₃ / q₀.1 * ‖τ - τw₀‖ := by linarith [show C₃ * ‖τ - τw₀‖ / q₀.1 = C₃ / q₀.1 * ‖τ - τw₀‖ by ring]
      _ ≤ (1 / 2 : ℝ) * ‖τ - τw₀‖ := mul_le_mul_of_nonneg_right hC₃a (norm_nonneg _)
  -- Apply `IsC1LipAt.fixedPoint` to `hotTMap ν c₀ β σ_fix` at `(q₀, ψ₀)`!
  obtain ⟨ψ_fix, hψ₀_eq, hψ_c1, hev⟩ := hT_c1.fixedPoint hT_fix₀ hinvT
  obtain ⟨r_fp, hr_fp, hfp_iff⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨r_c1, hr_c1, hc1⟩ := Metric.continuousAt_iff.mp hψ_c1.continuousAt r_fp hr_fp
  obtain ⟨r_c2, hr_c2, hc2⟩ := Metric.continuousAt_iff.mp hψ_c1.continuousAt δ_S hδ_S
  obtain ⟨r_adm, hr_adm, hadm_ball⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_hotAdmParam ν c₀ β).mem_nhds hq₀)
  set δ_q := min (min r_fp r_adm) (min (min r_c1 r_c2) δ_S)
  have hδ_q : 0 < δ_q := lt_min (lt_min hr_fp hr_adm) (lt_min (lt_min hr_c1 hr_c2) hδ_S)
  have hpair_c1 : IsC1LipAt (fun q : HotParam => (q, ψ_fix q)) q₀ :=
    (IsC1LipAt.id q₀).prodMk hψ_c1
  have hσq_c1 : IsC1LipAt (fun q : HotParam => σ_fix (q, ψ_fix q)) q₀ := by
    have h : IsC1LipAt σ_fix (q₀, ψ_fix q₀) := by rwa [hψ₀_eq]
    exact IsC1LipAt.comp (f := fun q : HotParam => (q, ψ_fix q)) h hpair_c1
  have hρq_c1 : IsC1LipAt (fun q : HotParam => hotRhoRMap ν c₀ β (q, ψ_fix q) + σ_fix (q, ψ_fix q)) q₀ := by
    have h : IsC1LipAt (fun p => hotRhoRMap ν c₀ β p + σ_fix p) (q₀, ψ_fix q₀) := by rwa [hψ₀_eq]
    exact IsC1LipAt.comp (f := fun q : HotParam => (q, ψ_fix q)) h hpair_c1
  refine ⟨σ_fix, ψ_fix, δ_S, ε_S, δ_q, r_fp, hδ_S, hε_S, hδ_q, hr_fp, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, hψ_c1, hσq_c1, hρq_c1⟩
  · intro q hq
    exact hadm_ball (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hq)
  · rwa [hψ₀_eq]
  · rwa [hψ₀_eq]
  · rwa [hψ₀_eq]
  · rwa [hψ₀_eq]
  · rwa [hψ₀_eq]
  · intro q hq
    rw [mem_ball, Prod.dist_eq, hψ₀_eq]
    have h1 : dist q q₀ < δ_S := lt_of_lt_of_le (mem_ball.mp hq) ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : dist q q₀ < r_c2 := lt_of_lt_of_le (mem_ball.mp hq)
      ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    have h3 : dist (ψ_fix q) ψ₀ < δ_S := by simpa [hψ₀_eq] using hc2 h2
    exact max_lt h1 h3
  · intro q hq
    have h1 : dist q q₀ < r_fp := lt_of_lt_of_le (mem_ball.mp hq) ((min_le_left _ _).trans (min_le_left _ _))
    have h2 : dist q q₀ < r_c1 := lt_of_lt_of_le (mem_ball.mp hq)
      ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    have h3 : dist (ψ_fix q) ψ₀ < r_fp := by simpa [hψ₀_eq] using hc1 h2
    have hpair : dist (q, ψ_fix q) (q₀, ψ₀) < r_fp := by rw [Prod.dist_eq]; exact max_lt h1 h3
    exact (hfp_iff hpair).mpr rfl
  · intro q hq ψ hψ hfixψ
    have h1 : dist q q₀ < r_fp := lt_of_lt_of_le (mem_ball.mp hq) ((min_le_left _ _).trans (min_le_left _ _))
    have h2 : dist ψ ψ₀ < r_fp := by rw [← hψ₀_eq]; exact mem_ball.mp hψ
    have hpair : dist (q, ψ) (q₀, ψ₀) < r_fp := by rw [Prod.dist_eq]; exact max_lt h1 h2
    exact ((hfp_iff hpair).mp hfixψ).symm
  · rw [hψ₀_eq, hJψ₀]; exact hτw₀_half
  · rw [hψ₀_eq]; exact hσ₀_92

/-! ### Headline Theorem: Lemma `hotregv4:Frechet` (`paper.txt` lines 1542–1565) -/

/-- **Lemma `hotregv4:Frechet` (Local Fréchet regularity of the two hot maps)**:
Around any `HotReg` parameter point `q₀ = (a₀, μ₀, λ₀, s₀)`:
1. The Riccati map `𝒮_q(ω, σ)` (`hotSMap ν c₀ β`) is continuously Fréchet differentiable
   (`ContDiffOn ℝ 1`) into `HotS` on an open neighborhood, with locally Lipschitz first Fréchet
   derivative (`IsC1LipAt`).
2. The fuel fixed point `(q, ω) ↦ σ(q, ω)` and logarithmic slope `(q, ω) ↦ ρ(q, ω) = ρ_r + σ`
   are `ContDiffOn ℝ 1` into `HotS` (`sup (1 + y) |ρ(y)|`), with locally Lipschitz first Fréchet
   derivatives.
3. The temperature map `𝒯_q(ω)` (`hotTMap ν c₀ β σ_fix`) is `ContDiffOn ℝ 1` into `HotW`
   (`sup (1 + y)² |ω'(y)|`) on an open neighborhood, with locally Lipschitz first Fréchet
   derivative, and satisfies the quadratic Taylor remainder estimate
   `‖𝒯(q + h_q, ω + h_ω) - 𝒯(q, ω) - D𝒯(q, ω)[(h_q, h_ω)]‖_𝒲 ≤ C_* (‖h_q‖ + ‖h_ω‖)²`.
4. The contraction fixed point yields a local `C¹` (in fact `C^{1,1}`, `ContDiffOn ℝ 1` with
   locally Lipschitz first Fréchet derivative) hot temperature fixed point `q ↦ ψ_*(q) ∈ HotW`,
   together with `q ↦ σ_*(q), ρ_*(q) ∈ HotS`, solving both fixed-point equations on an open
   neighborhood of `q₀`. -/
theorem hotregv4_Frechet {C₀ c₀ β ν : ℝ} {q₀ : HotParam}
    (hreg : HotReg C₀ c₀ β ν q₀.1 q₀.2.1 q₀.2.2.1 q₀.2.2.2) :
    ∃ (σ_fix : HotParam × HotW → HotS) (ψ_fix : HotParam → HotW)
      (r_S r_f r_T r_q Cstar : ℝ),
      0 < r_S ∧ 0 < r_f ∧ 0 < r_T ∧ 0 < r_q ∧ 0 ≤ Cstar ∧
      -- (1) Riccati map `𝒮` is `C¹` with Lipschitz Fréchet derivative on an open ball
      ContDiffOn ℝ 1 (hotSMap ν c₀ β) (ball ((q₀, ψ_fix q₀), σ_fix (q₀, ψ_fix q₀)) r_S) ∧
      IsC1LipAt (hotSMap ν c₀ β) ((q₀, ψ_fix q₀), σ_fix (q₀, ψ_fix q₀)) ∧
      -- (2) Fuel fixed point `σ` and slope `ρ = ρ_r + σ` are `C¹` with Lipschitz Fréchet derivative into `HotS`
      (∀ p ∈ ball (q₀, ψ_fix q₀) r_f, hotSMap ν c₀ β (p, σ_fix p) = σ_fix p) ∧
      ContDiffOn ℝ 1 σ_fix (ball (q₀, ψ_fix q₀) r_f) ∧
      IsC1LipAt σ_fix (q₀, ψ_fix q₀) ∧
      ContDiffOn ℝ 1 (fun p => hotRhoRMap ν c₀ β p + σ_fix p) (ball (q₀, ψ_fix q₀) r_f) ∧
      IsC1LipAt (fun p => hotRhoRMap ν c₀ β p + σ_fix p) (q₀, ψ_fix q₀) ∧
      -- (3) Temperature map `𝒯` is `C¹` with Lipschitz Fréchet derivative into `HotW` and quadratic Taylor remainder
      ContDiffOn ℝ 1 (hotTMap ν c₀ β σ_fix) (ball (q₀, ψ_fix q₀) r_T) ∧
      IsC1LipAt (hotTMap ν c₀ β σ_fix) (q₀, ψ_fix q₀) ∧
      (∀ (q : HotParam) (ψ : HotW), (q, ψ) ∈ ball (q₀, ψ_fix q₀) r_T →
        ∀ (hq : HotParam) (hψ : HotW), (q + hq, ψ + hψ) ∈ ball (q₀, ψ_fix q₀) r_T →
          ‖hotTMap ν c₀ β σ_fix (q + hq, ψ + hψ) - hotTMap ν c₀ β σ_fix (q, ψ) -
            fderiv ℝ (hotTMap ν c₀ β σ_fix) (q, ψ) (hq, hψ)‖ ≤
            Cstar * (‖hq‖ + ‖hψ‖) ^ 2) ∧
      -- (4) Contraction fixed point `q ↦ ψ_*(q)` and induced `σ_*, ρ_*` are `C¹` (`C^{1,1}`) on an open ball
      (∀ q ∈ ball q₀ r_q, hotTMap ν c₀ β σ_fix (q, ψ_fix q) = ψ_fix q ∧
        hotSMap ν c₀ β ((q, ψ_fix q), σ_fix (q, ψ_fix q)) = σ_fix (q, ψ_fix q)) ∧
      ContDiffOn ℝ 1 ψ_fix (ball q₀ r_q) ∧
      IsC1LipAt ψ_fix q₀ ∧
      ContDiffOn ℝ 1 (fun q => σ_fix (q, ψ_fix q)) (ball q₀ r_q) ∧
      ContDiffOn ℝ 1 (fun q => hotRhoRMap ν c₀ β (q, ψ_fix q) + σ_fix (q, ψ_fix q)) (ball q₀ r_q) := by
  have hν : 0 < ν := by linarith [hreg.2.1.1]
  have hq₀ : q₀ ∈ HotAdmParam ν c₀ β := hotReg_mem_hotAdmParam hreg
  obtain ⟨σ_fix, ψ_fix, δ_S, -, δ_q, -, hδ_S, -, hδ_q, -, -, hfpS, -, hσ_c1, hρ_c1,
    hT_c1, hq_inS, hfpT, -, -, -, hψ_c1, hσq_c1, hρq_c1⟩ :=
    exists_hotOmegaFix_isC1LipAt hreg
  have hS_c1 : IsC1LipAt (hotSMap ν c₀ β) ((q₀, ψ_fix q₀), σ_fix (q₀, ψ_fix q₀)) :=
    isC1LipAt_hotSMap hν hq₀ (ψ_fix q₀) (σ_fix (q₀, ψ_fix q₀))
  -- Extract `ContDiffOn ℝ 1` open balls from `IsC1LipAt.contDiffAt_one`
  obtain ⟨r_S, hr_S, hcd_S⟩ := Metric.mem_nhds_iff.mp
    ((hS_c1.contDiffAt_one.eventually (by norm_num)).mono fun z hz => hz)
  obtain ⟨r_σ, hr_σ, hcd_σ⟩ := Metric.mem_nhds_iff.mp
    ((hσ_c1.contDiffAt_one.eventually (by norm_num)).mono fun z hz => hz)
  obtain ⟨r_ρ, hr_ρ, hcd_ρ⟩ := Metric.mem_nhds_iff.mp
    ((hρ_c1.contDiffAt_one.eventually (by norm_num)).mono fun z hz => hz)
  obtain ⟨r_T1, hr_T1, hcd_T1⟩ := Metric.mem_nhds_iff.mp
    ((hT_c1.contDiffAt_one.eventually (by norm_num)).mono fun z hz => hz)
  obtain ⟨r_T2, hr_T2, Cstar, hCstar, hrem⟩ :=
    hotTMap_taylor_remainder hν hq₀ (ψ_fix q₀) hδ_S hfpS hσ_c1
  obtain ⟨r_q1, hr_q1, hcd_ψ⟩ := Metric.mem_nhds_iff.mp
    ((hψ_c1.contDiffAt_one.eventually (by norm_num)).mono fun z hz => hz)
  obtain ⟨r_q2, hr_q2, hcd_σq⟩ := Metric.mem_nhds_iff.mp
    ((hσq_c1.contDiffAt_one.eventually (by norm_num)).mono fun z hz => hz)
  obtain ⟨r_q3, hr_q3, hcd_ρq⟩ := Metric.mem_nhds_iff.mp
    ((hρq_c1.contDiffAt_one.eventually (by norm_num)).mono fun z hz => hz)
  set r_f := min δ_S (min r_σ r_ρ)
  have hr_f : 0 < r_f := lt_min hδ_S (lt_min hr_σ hr_ρ)
  set r_T := min r_T1 r_T2
  have hr_T : 0 < r_T := lt_min hr_T1 hr_T2
  set r_q := min (min δ_q r_q1) (min r_q2 r_q3)
  have hr_q : 0 < r_q := lt_min (lt_min hδ_q hr_q1) (lt_min hr_q2 hr_q3)
  refine ⟨σ_fix, ψ_fix, r_S, r_f, r_T, r_q, Cstar, hr_S, hr_f, hr_T, hr_q, hCstar,
    fun z hz => (hcd_S hz).contDiffWithinAt, hS_c1,
    fun p hp => hfpS p (ball_subset_ball (min_le_left _ _) hp),
    fun p hp => (hcd_σ (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hp)).contDiffWithinAt,
    hσ_c1,
    fun p hp => (hcd_ρ (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hp)).contDiffWithinAt,
    hρ_c1,
    fun p hp => (hcd_T1 (ball_subset_ball (min_le_left _ _) hp)).contDiffWithinAt,
    hT_c1,
    fun q ψ hmem hq hψ hmem' => hrem q ψ (ball_subset_ball (min_le_right _ _) hmem) hq hψ
      (ball_subset_ball (min_le_right _ _) hmem'),
    fun q hq => ⟨hfpT q (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hq),
      hfpS _ (hq_inS q (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hq))⟩,
    fun q hq => (hcd_ψ (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hq)).contDiffWithinAt,
    hψ_c1,
    fun q hq => (hcd_σq (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hq)).contDiffWithinAt,
    fun q hq => (hcd_ρq (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hq)).contDiffWithinAt⟩

end ThermoBlowup.ProfileC1
