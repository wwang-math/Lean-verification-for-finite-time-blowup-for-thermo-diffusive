/-
Copyright (c) 2026. All rights reserved.

# The smooth physical flattening of the exterior temperature barrier (`hotflatv5:theorem`)

The flattening `ℓ(X) = 4R + 4R∫_0^{(X-4R)/(4R)}ζ`, `ζ(t) = S(1 - t)` (`S` the smooth transition),
is smooth, nondecreasing, equal to `X` on `X ≤ 4R` and to `6R` on `X ≥ 8R`, with `0 ≤ ℓ' ≤ 1` and
`|ℓ''| ≤ C/R`. The flattened barrier `T̄(s, X) = Θ + (y_h(s, z) + V(s, z))/q`, `z = ℓ(X)/λ`, has,
for large parameters and `X ≥ 4R`, the fraction bounds `σ₋Θ ≤ T̄ ≤ σ_ρΘ`, the positive time
derivative `∂_τT̄ ≥ c_ρa/(qλ²)`, the curvature bound `|∂_X²T̄| ≤ C/(qR²)` and the strict
supersolution inequality `∂_τT̄ - ∂_X²T̄ - F_*e^{T̄^ρ} > 0`.
-/
import ThermoBlowup.HotFlat
import ThermoBlowup.HotFlatDeriv
import ThermoBlowup.HotValueResiduals

open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace ThermoBlowup

section HotFlatTheorem

/-- The flattening `ℓ(X) = 4R + 4R∫_0^{(X-4R)/(4R)}S(1 - t)dt`. -/
noncomputable def flatEll (R X : ℝ) : ℝ :=
  4 * R + 4 * R * ∫ t in (0 : ℝ)..(X - 4 * R) / (4 * R), smoothTransition (1 - t)

lemma flatEll_of_le {R X : ℝ} (hR : 0 < R) (hX : X ≤ 4 * R) : flatEll R X = X := by
  unfold flatEll
  have hu : (X - 4 * R) / (4 * R) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have h : ∫ t in (0 : ℝ)..(X - 4 * R) / (4 * R), smoothTransition (1 - t) =
      (X - 4 * R) / (4 * R) := by
    have hc : ∀ t ∈ uIcc (0 : ℝ) ((X - 4 * R) / (4 * R)), smoothTransition (1 - t) = 1 := by
      intro t ht
      rw [uIcc_of_ge hu] at ht
      exact smoothTransition.one_of_one_le (by linarith [ht.2])
    rw [intervalIntegral.integral_congr hc]
    simp
  rw [h]; field_simp; ring

lemma flatEll_of_ge {R X : ℝ} (hR : 0 < R) (hX : 8 * R ≤ X) : flatEll R X = 6 * R :=
  flatten_value hR hX

lemma flatEll_hasDerivAt {R : ℝ} (hR : 0 < R) (X : ℝ) :
    HasDerivAt (flatEll R) (smoothTransition (1 - (X - 4 * R) / (4 * R))) X :=
  (flatten_deriv hR).1

lemma flatEll_deriv {R : ℝ} (hR : 0 < R) (X : ℝ) :
    deriv (flatEll R) X = smoothTransition (1 - (X - 4 * R) / (4 * R)) :=
  (flatEll_hasDerivAt hR X).deriv

lemma flatEll_monotone {R : ℝ} (hR : 0 < R) : Monotone (flatEll R) :=
  monotone_of_deriv_nonneg (fun X => (flatEll_hasDerivAt hR X).differentiableAt)
    (fun X => by rw [flatEll_deriv hR]; exact smoothTransition.nonneg _)

lemma flatEll_range {R X : ℝ} (hR : 0 < R) (hX : 4 * R ≤ X) :
    4 * R ≤ flatEll R X ∧ flatEll R X ≤ 6 * R := by
  have hm := flatEll_monotone hR
  constructor
  · have := hm hX; rwa [flatEll_of_le hR le_rfl] at this
  · have := hm (le_max_left X (8 * R)); rwa [flatEll_of_ge hR (le_max_right _ _)] at this

/-- The derivative of the smooth transition is bounded. -/
lemma smoothTransition_deriv_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ t, |deriv smoothTransition t| ≤ M := by
  have h1 : ContDiff ℝ 1 smoothTransition := smoothTransition.contDiff
  have hc : Continuous (deriv smoothTransition) := h1.continuous_deriv_one
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuousOn (s := Icc (0 : ℝ) 1))
  refine ⟨max M 0, le_max_right _ _, fun t => ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · have := hM t ht; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)
  · have h0 : deriv smoothTransition t = 0 := by
      rcases not_and_or.mp ht with h | h
      · push Not at h
        have hev : smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
          Filter.eventually_of_mem (Iio_mem_nhds h) fun y hy =>
            smoothTransition.zero_of_nonpos (le_of_lt hy)
        rw [hev.deriv_eq]; simp
      · push Not at h
        have hev : smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) :=
          Filter.eventually_of_mem (Ioi_mem_nhds h) fun y hy =>
            smoothTransition.one_of_one_le (le_of_lt hy)
        rw [hev.deriv_eq]; simp
    rw [h0, abs_zero]; exact le_max_right _ _

/-- The derivative of the step `X ↦ S(1 - (X - 4R)/(4R))`. -/
lemma smoothStep_hasDerivAt {R : ℝ} (X : ℝ) :
    HasDerivAt (fun X => smoothTransition (1 - (X - 4 * R) / (4 * R)))
      (deriv smoothTransition (1 - (X - 4 * R) / (4 * R)) * (-(1 / (4 * R)))) X := by
  have hd : HasDerivAt (fun X : ℝ => 1 - (X - 4 * R) / (4 * R)) (-(1 / (4 * R))) X := by
    have h := (((hasDerivAt_id' X).sub_const (4 * R)).div_const (4 * R)).const_sub 1
    exact h
  have h1 : ContDiff ℝ 1 smoothTransition := smoothTransition.contDiff
  have hs : HasDerivAt smoothTransition (deriv smoothTransition (1 - (X - 4 * R) / (4 * R)))
      (1 - (X - 4 * R) / (4 * R)) :=
    (h1.differentiable one_ne_zero _).hasDerivAt
  exact hs.comp X hd

lemma flatEll_second {R : ℝ} (hR : 0 < R) (X : ℝ) :
    HasDerivAt (deriv (flatEll R))
      (deriv smoothTransition (1 - (X - 4 * R) / (4 * R)) * (-(1 / (4 * R)))) X := by
  have e : deriv (flatEll R) = fun X => smoothTransition (1 - (X - 4 * R) / (4 * R)) :=
    funext (flatEll_deriv hR)
  rw [e]
  exact smoothStep_hasDerivAt X

/-- The flattening is smooth. -/
lemma flatEll_contDiff {R : ℝ} : ContDiff ℝ ∞ (flatEll R) := by
  have hζ : ContDiff ℝ ∞ fun t : ℝ => smoothTransition (1 - t) :=
    smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  have hζc : Continuous fun t : ℝ => smoothTransition (1 - t) := hζ.continuous
  have hG : ContDiff ℝ ∞ fun u : ℝ => ∫ t in (0 : ℝ)..u, smoothTransition (1 - t) := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun u => (hζc.integral_hasStrictDerivAt 0 u).hasDerivAt.differentiableAt, ?_⟩
    have e : deriv (fun u : ℝ => ∫ t in (0 : ℝ)..u, smoothTransition (1 - t)) =
        fun t => smoothTransition (1 - t) :=
      funext fun u => (hζc.integral_hasStrictDerivAt 0 u).hasDerivAt.deriv
    rw [e]; exact hζ
  show ContDiff ℝ ∞ fun X => 4 * R + 4 * R * ∫ t in (0 : ℝ)..(X - 4 * R) / (4 * R),
    smoothTransition (1 - t)
  exact contDiff_const.add (contDiff_const.mul
    (hG.comp ((contDiff_id.sub contDiff_const).div_const _)))

/-- The flattened barrier `T̄(s, X) = Θ + (y_h(s, z) + V(s, z))/q`, `z = ℓ(X)/λ(s)`,
`y_h = w₀ - 𝒲 - 2h`, `V = δ(2 - (b_h/z)^{1/2})`, `q = ρΘ^{ρ-1}`. -/
noncomputable def flatBar (R ρ : ℝ) (Θ W h lam δ bh : ℝ → ℝ) (w₀ : ℝ → ℝ → ℝ) (s X : ℝ) : ℝ :=
  Θ s + ((w₀ s (flatEll R X / lam s) - W s - 2 * h s) +
    δ s * (2 - (bh s / (flatEll R X / lam s)) ^ (1 / 2 : ℝ))) / (ρ * Θ s ^ (ρ - 1))

/-- `|log ℓ| ≤ |log R| + 2` for `4R ≤ ℓ ≤ 6R`. -/
lemma abs_log_annulus {R ℓ : ℝ} (hR : 0 < R) (h1 : 4 * R ≤ ℓ) (h2 : ℓ ≤ 6 * R) :
    |log ℓ| ≤ |log R| + 2 := by
  have hℓ : 0 < ℓ := by linarith
  have l1 : log (4 * R) ≤ log ℓ := Real.log_le_log (by positivity) h1
  have l2 : log ℓ ≤ log (6 * R) := Real.log_le_log hℓ h2
  rw [Real.log_mul (by norm_num) hR.ne'] at l1 l2
  have h4 : 0 ≤ log (4 : ℝ) := Real.log_nonneg (by norm_num)
  have h6 : log (6 : ℝ) < 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have := Real.exp_one_gt_d9
    have h : exp (2 : ℝ) = exp 1 * exp 1 := by rw [← Real.exp_add]; norm_num
    rw [h]; nlinarith
  have := neg_abs_le (log R)
  have := le_abs_self (log R)
  rw [abs_le]; constructor <;> linarith

set_option maxHeartbeats 2000000 in
/-- **The positive time derivative** of the flattened barrier (`hotflatv5:theorem`, first part of
`(hotflatv5:derivatives)`): from the exact derivative `(hotflatv5:timederivative)` and the reference
bounds, `∂_τT̄ = ∂_sT̄/λ² ≥ (1/p)a/(qλ²)`. -/
lemma flat_time_part {ρ R η Cd : ℝ} (hρ : 2 ≤ ρ) (hR : 0 < R) (hη0 : 0 ≤ η)
    (hη : η ≤ (ρ - 1) / ρ / 60)
    {s Θs Ws hs δs bhs X : ℝ} {Θ W h lam δ bh a aeff e Pb : ℝ → ℝ} {w₀ w1 w0dot : ℝ → ℝ → ℝ}
    (hΘ0 : 0 < Θ s) (hΘ : HasDerivAt Θ Θs s) (hlam0 : 0 < lam s)
    (hlam : HasDerivAt lam (-(aeff s * lam s)) s)
    (hchart : ∀ᶠ σ in 𝓝 s, lam σ ^ 2 = exp (W σ - Θ σ ^ ρ + 2 * h σ))
    (hW : HasDerivAt W Ws s) (hh : HasDerivAt h hs s) (hδ : HasDerivAt δ δs s)
    (hbh : HasDerivAt bh bhs s) (hbh0 : 0 < bh s) (hlb : lam s * bh s ≤ 2 * R) (hX : 4 * R ≤ X)
    (hw0 : HasFDerivAt (fun p : ℝ × ℝ => w₀ p.1 p.2)
      ((e s * w0dot s (flatEll R X / lam s)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        w1 s (flatEll R X / lam s) • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, flatEll R X / lam s))
    (hdepth : |w₀ s (flatEll R X / lam s) - W s - 2 * h s + Θ s ^ ρ - 2 * log (Pb s) +
      2 * log (lam s * (flatEll R X / lam s))| ≤ Cd)
    (hzw : |flatEll R X / lam s * w1 s (flatEll R X / lam s) + 2| ≤ η / 4)
    (hew : |e s * w0dot s (flatEll R X / lam s)| ≤ η * a s / 2)
    (ha : 1 ≤ a s) (haeff : |aeff s - a s| ≤ η * a s) (hWh : |Ws + 2 * hs| ≤ η * a s)
    (hδ0 : 0 ≤ δ s) (hδ1 : δ s ≤ 1) (hδs : |δs| ≤ η * a s / 2) (hbs : |bhs / bh s| ≤ η * a s)
    (hlarge : 2 * |log (Pb s)| + 2 * |log R| + 4 + Cd + 2 ≤ η * Θ s ^ ρ) :
    ∃ Ts, HasDerivAt (fun σ => flatBar R ρ Θ W h lam δ bh w₀ σ X) Ts s ∧
      (ρ - 1) / ρ * a s / (ρ * Θ s ^ (ρ - 1) * lam s ^ 2) ≤ Ts / lam s ^ 2 := by
  have hρ1 : 1 < ρ := by linarith
  have hρ0 : 0 < ρ := by linarith
  have hc1 : (ρ - 1) / ρ ≤ 1 := by rw [div_le_one hρ0]; linarith
  have hc0 : 0 < (ρ - 1) / ρ := div_pos (by linarith) hρ0
  have hη1 : η ≤ 1 / 60 := by linarith
  obtain ⟨hℓ1, hℓ2⟩ := flatEll_range hR hX
  set ℓX := flatEll R X with hℓX
  set z := ℓX / lam s with hz
  have hz0 : 0 < z := div_pos (by linarith) hlam0
  have hlz : lam s * z = ℓX := by rw [hz]; field_simp
  -- `q = ρΘ^{ρ-1}` and `B = Θ^ρ`
  have hq0 : 0 < ρ * Θ s ^ (ρ - 1) := mul_pos hρ0 (Real.rpow_pos_of_pos hΘ0 _)
  have hq : HasDerivAt (fun σ => ρ * Θ σ ^ (ρ - 1))
      ((ρ - 1) * Θs / Θ s * (ρ * Θ s ^ (ρ - 1))) s := by
    have h1 := (hΘ.rpow_const (p := ρ - 1) (Or.inl hΘ0.ne')).const_mul ρ
    convert h1 using 1
    rw [Real.rpow_sub_one hΘ0.ne' (ρ - 1)]
    field_simp
  have hB : HasDerivAt (fun σ => Θ σ ^ ρ) (ρ * Θ s ^ (ρ - 1) * Θs) s := by
    have h1 := hΘ.rpow_const (p := ρ) (Or.inl hΘ0.ne')
    convert h1 using 1; ring
  have hd := hotflat_time_derivative (Θ := Θ) (q := fun σ => ρ * Θ σ ^ (ρ - 1)) (W := W) (h := h)
    (B := fun σ => Θ σ ^ ρ) (lam := lam) (δ := δ) (bh := bh) (w₀ := w₀) (k := 1 / 2)
    (ε := (ρ - 1) * Θs / Θ s) (Θs := Θs) (Bs := ρ * Θ s ^ (ρ - 1) * Θs)
    hlam0 (by linarith : 0 < ℓX) hq0.ne' hbh0 hlam hq hΘ rfl hW hh hB hchart hδ hbh hw0
  refine ⟨_, hd, ?_⟩
  -- the pieces
  set θ := (bh s / z) ^ (1 / 2 : ℝ) with hθ
  have hbz : bh s / z ≤ 1 := by
    rw [div_le_one hz0, hz, le_div_iff₀ hlam0]; nlinarith
  have hθ0 : 0 ≤ θ := Real.rpow_nonneg (div_nonneg hbh0.le hz0.le) _
  have hθ1 : θ ≤ 1 := Real.rpow_le_one (div_nonneg hbh0.le hz0.le) hbz (by norm_num)
  have haeff' := abs_le.mp haeff
  have haeff0 : 0 ≤ aeff s := by nlinarith
  have haeff2 : |aeff s| ≤ 2 * a s := by
    rw [abs_of_nonneg haeff0]; nlinarith
  set Err := e s * w0dot s z + aeff s * (z * w1 s z + 2) with hErr
  have hErrb : |Err| ≤ η * a s := by
    have h1 : |aeff s * (z * w1 s z + 2)| ≤ 2 * a s * (η / 4) := by
      rw [abs_mul]; exact mul_le_mul haeff2 hzw (abs_nonneg _) (by linarith)
    have h2 := abs_add_le (e s * w0dot s z) (aeff s * (z * w1 s z + 2))
    nlinarith
  set D1 := δs * (2 - θ) with hD1
  have hD1b : |D1| ≤ η * a s := by
    rw [hD1, abs_mul]
    have : |2 - θ| ≤ 2 := by rw [abs_le]; constructor <;> linarith
    nlinarith [abs_nonneg δs]
  set D2 := 1 / 2 * δ s * θ * (aeff s - bhs / bh s) with hD2
  have hD2b : -(η * a s) ≤ D2 := by
    have h1 : 0 ≤ 1 / 2 * δ s * θ := by positivity
    have h2 : 1 / 2 * δ s * θ ≤ 1 / 2 := by nlinarith
    have h3 := abs_le.mp hbs
    have h4 : 1 / 2 * δ s * θ * (aeff s - bhs / bh s) ≥ 1 / 2 * δ s * θ * (-(η * a s)) :=
      mul_le_mul_of_nonneg_left (by linarith) h1
    have h5 : 1 / 2 * δ s * θ * (-(η * a s)) ≥ 1 / 2 * (-(η * a s)) := by nlinarith
    linarith
  -- the scale term `-ε(y_h + V)`
  have hrate := chart_rate (B := fun σ => Θ σ ^ ρ) hlam0.ne' hlam hW hB hh hchart
  have hWh' := abs_le.mp hWh
  have hBs : (2 - 3 * η) * a s ≤ ρ * Θ s ^ (ρ - 1) * Θs := by linarith
  have hΘs0 : 0 ≤ Θs := by
    have hpos : 0 < ρ * Θ s ^ (ρ - 1) * Θs := lt_of_lt_of_le (by nlinarith) hBs
    exact (pos_of_mul_pos_right hpos hq0.le).le
  set ε := (ρ - 1) * Θs / Θ s with hε
  have hε0 : 0 ≤ ε := div_nonneg (mul_nonneg (by linarith) hΘs0) hΘ0.le
  have hεB : ε * Θ s ^ ρ = (ρ - 1) / ρ * (ρ * Θ s ^ (ρ - 1) * Θs) := by
    rw [hε, Real.rpow_sub_one hΘ0.ne' ρ]
    field_simp
  set N := (w₀ s z - W s - 2 * h s) + δ s * (2 - θ) with hN
  have hlogℓ := abs_log_annulus hR hℓ1 hℓ2
  have hNb : (1 - η) * Θ s ^ ρ ≤ -N := by
    rw [hlz] at hdepth
    have hd1 := abs_le.mp hdepth
    have hP := le_abs_self (log (Pb s))
    have hP' := neg_abs_le (log (Pb s))
    have hl := abs_le.mp hlogℓ
    have hV : δ s * (2 - θ) ≤ 2 := by nlinarith
    rw [hN]
    linarith
  have hS : (2 * ((ρ - 1) / ρ) - 5 * η) * a s ≤ -(ε * N) := by
    have h1 : ε * ((1 - η) * Θ s ^ ρ) ≤ ε * (-N) := mul_le_mul_of_nonneg_left hNb hε0
    have h2 : ε * ((1 - η) * Θ s ^ ρ) = (1 - η) * ((ρ - 1) / ρ * (ρ * Θ s ^ (ρ - 1) * Θs)) := by
      rw [← hεB]; ring
    have h3 : (1 - η) * ((ρ - 1) / ρ * ((2 - 3 * η) * a s)) ≤
        (1 - η) * ((ρ - 1) / ρ * (ρ * Θ s ^ (ρ - 1) * Θs)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBs hc0.le) (by linarith)
    have h4 : (2 * ((ρ - 1) / ρ) - 5 * η) * a s ≤ (1 - η) * ((ρ - 1) / ρ * ((2 - 3 * η) * a s)) := by
      have ha0 : 0 ≤ a s := by linarith
      have h5 : (2 * ((ρ - 1) / ρ) - 5 * η) ≤ (1 - η) * ((ρ - 1) / ρ * (2 - 3 * η)) := by
        nlinarith [mul_nonneg hη0 (sub_nonneg.mpr hc1), mul_nonneg hc0.le (mul_nonneg hη0 hη0)]
      have := mul_le_mul_of_nonneg_right h5 ha0
      linarith
    linarith
  -- the lower bound
  have hTs : ρ * Θ s ^ (ρ - 1) * ((Err + D1 + D2 - ε * N) / (ρ * Θ s ^ (ρ - 1))) =
      Err + D1 + D2 + -(ε * N) := by field_simp; ring
  have hlow := hotflat_time_lower (Err := Err) (D1 := D1) (D2 := D2) (S := -(ε * N))
    (η := 5 * η) (a := a s) (p := ρ / (ρ - 1)) (q := ρ * Θ s ^ (ρ - 1)) (lam2 := lam s ^ 2)
    (Ts := (Err + D1 + D2 - ε * N) / (ρ * Θ s ^ (ρ - 1))) hq0 (by positivity)
    (by linarith [(abs_le.mp hErrb).1]) (by linarith [(abs_le.mp hD1b).1]) (by linarith)
    (by
      have e2 : 2 / (ρ / (ρ - 1)) = 2 * ((ρ - 1) / ρ) := by field_simp
      rw [e2]; exact hS) hTs
  have e3 : 2 / (ρ / (ρ - 1)) = 2 * ((ρ - 1) / ρ) := by field_simp
  rw [e3] at hlow
  have hcoef : (ρ - 1) / ρ * a s ≤ (2 * ((ρ - 1) / ρ) - 4 * (5 * η)) * a s := by
    have : (ρ - 1) / ρ ≤ 2 * ((ρ - 1) / ρ) - 4 * (5 * η) := by linarith
    exact mul_le_mul_of_nonneg_right this (by linarith)
  have hgoal : (ρ - 1) / ρ * a s / (ρ * Θ s ^ (ρ - 1) * lam s ^ 2) ≤
      (2 * ((ρ - 1) / ρ) - 4 * (5 * η)) * a s / (ρ * Θ s ^ (ρ - 1) * lam s ^ 2) :=
    div_le_div_of_nonneg_right hcoef (by positivity)
  refine hgoal.trans (le_of_le_of_eq hlow ?_)
  congr 1

set_option maxHeartbeats 2000000 in
/-- **The curvature of the flattened barrier** (second part of `(hotflatv5:derivatives)`):
`∂_X²T̄ = q⁻¹[(w₀'' + V_xx)(ℓ'/λ)² + (w₀' + V_x)ℓ''/λ]` by the second-order chain rule, and
`|∂_X²T̄| ≤ (C_w + 1)(1 + M)/(qR²)` from `|w₀'| + z|w₀''| ≤ C_w/z`, `|V_x| ≤ δ/(2z)`,
`|V_xx| ≤ 3δ/(4z²)`, `0 ≤ ℓ' ≤ 1`, `|ℓ''| ≤ M/(4R)` and `z ≥ 4R/λ`. -/
lemma flat_space_part {ρ R Cw M : ℝ} (hρ : 2 ≤ ρ) (hR : 0 < R) (hCw : 0 ≤ Cw) (hM : 0 ≤ M)
    (hMb : ∀ t, |deriv smoothTransition t| ≤ M)
    {s X : ℝ} {Θ W h lam δ bh : ℝ → ℝ} {w₀ w1 w2 : ℝ → ℝ → ℝ}
    (hΘ0 : 0 < Θ s) (hlam0 : 0 < lam s) (hbh0 : 0 < bh s) (hlb : lam s * bh s ≤ 2 * R)
    (hX : 4 * R ≤ X) (hδ0 : 0 ≤ δ s) (hδ1 : δ s ≤ 1)
    (hw : ∀ y, bh s < y → HasDerivAt (w₀ s) (w1 s y) y ∧ HasDerivAt (w1 s) (w2 s y) y)
    (hwb : |w1 s (flatEll R X / lam s)| + flatEll R X / lam s * |w2 s (flatEll R X / lam s)| ≤
      Cw / (flatEll R X / lam s)) :
    ∃ TX : ℝ → ℝ, ∃ TXX : ℝ,
      (∀ᶠ X' in 𝓝 X, HasDerivAt (flatBar R ρ Θ W h lam δ bh w₀ s) (TX X') X') ∧
      HasDerivAt TX TXX X ∧ |TXX| ≤ (Cw + 1) * (1 + M) / (ρ * Θ s ^ (ρ - 1) * R ^ 2) := by
  have hρ0 : 0 < ρ := by linarith
  have hq0 : 0 < ρ * Θ s ^ (ρ - 1) := mul_pos hρ0 (Real.rpow_pos_of_pos hΘ0 _)
  obtain ⟨hℓ1, hℓ2⟩ := flatEll_range hR hX
  set ℓX := flatEll R X with hℓX
  set z := ℓX / lam s with hz
  have hz0 : 0 < z := div_pos (by linarith) hlam0
  have hlz : lam s * z = ℓX := by rw [hz]; field_simp
  have hbz : bh s < z := by
    rw [hz, lt_div_iff₀ hlam0]; nlinarith
  -- the profile part `G(y) = w₀(s, y) + δ(2 - (b_h/y)^{1/2})` and its derivatives
  have hθ : ∀ y, 0 < y →
      (∀ᶠ y' in 𝓝 y, HasDerivAt (fun y => (bh s / y) ^ (1 / 2 : ℝ))
        (-((bh s / y') ^ (1 / 2 : ℝ) / (2 * y'))) y') ∧
      HasDerivAt (fun y => -((bh s / y) ^ (1 / 2 : ℝ) / (2 * y)))
        (3 / 4 * (bh s / y) ^ (1 / 2 : ℝ) / y ^ 2) y := fun y hy =>
    (theta_derivs (bh := fun _ => bh s) (s := s) (bhs := 0) hbh0 hy (hasDerivAt_const s (bh s))).2
  have hg : ∀ᶠ y in 𝓝 z, HasDerivAt (fun y => w₀ s y + δ s * (2 - (bh s / y) ^ (1 / 2 : ℝ)))
      (w1 s y + δ s * -(-((bh s / y) ^ (1 / 2 : ℝ) / (2 * y)))) y := by
    filter_upwards [Ioi_mem_nhds hbz] with y hy
    have hy0 : 0 < y := lt_trans hbh0 hy
    exact (hw y hy).1.add ((((hθ y hy0).1.self_of_nhds).const_sub 2).const_mul (δ s))
  have hg' : HasDerivAt (fun y => w1 s y + δ s * -(-((bh s / y) ^ (1 / 2 : ℝ) / (2 * y))))
      (w2 s z + δ s * -(3 / 4 * (bh s / z) ^ (1 / 2 : ℝ) / z ^ 2)) z :=
    (hw z hbz).2.add (((hθ z hz0).2.neg).const_mul (δ s))
  have hu : ∀ᶠ X' in 𝓝 X, HasDerivAt (fun X => flatEll R X / lam s)
      (smoothTransition (1 - (X' - 4 * R) / (4 * R)) / lam s) X' :=
    Filter.Eventually.of_forall fun X' => (flatEll_hasDerivAt hR X').div_const (lam s)
  have hu' : HasDerivAt (fun X' => smoothTransition (1 - (X' - 4 * R) / (4 * R)) / lam s)
      (deriv smoothTransition (1 - (X - 4 * R) / (4 * R)) * (-(1 / (4 * R))) / lam s) X :=
    (smoothStep_hasDerivAt X).div_const (lam s)
  obtain ⟨h1, h2⟩ := second_chain_rule (u := fun X => flatEll R X / lam s) (X₀ := X) hg hg' hu hu'
  refine ⟨fun X' => (w1 s (flatEll R X' / lam s) + δ s * -(-((bh s / (flatEll R X' / lam s)) ^
      (1 / 2 : ℝ) / (2 * (flatEll R X' / lam s))))) *
      (smoothTransition (1 - (X' - 4 * R) / (4 * R)) / lam s) / (ρ * Θ s ^ (ρ - 1)),
    ((w2 s z + δ s * -(3 / 4 * (bh s / z) ^ (1 / 2 : ℝ) / z ^ 2)) *
      (smoothTransition (1 - (X - 4 * R) / (4 * R)) / lam s) ^ 2 +
      (w1 s z + δ s * -(-((bh s / z) ^ (1 / 2 : ℝ) / (2 * z)))) *
      (deriv smoothTransition (1 - (X - 4 * R) / (4 * R)) * (-(1 / (4 * R))) / lam s)) /
      (ρ * Θ s ^ (ρ - 1)), ?_, ?_, ?_⟩
  · filter_upwards [h1] with X' hX'
    have e : flatBar R ρ Θ W h lam δ bh w₀ s = fun X' => Θ s +
        ((w₀ s (flatEll R X' / lam s) + δ s * (2 - (bh s / (flatEll R X' / lam s)) ^ (1 / 2 : ℝ)))
          - (W s + 2 * h s)) / (ρ * Θ s ^ (ρ - 1)) := by
      funext X'; simp only [flatBar]; ring
    rw [e]
    exact ((hX'.sub_const (W s + 2 * h s)).div_const _).const_add (Θ s)
  · exact h2.div_const _
  · -- the bound
    set θ := (bh s / z) ^ (1 / 2 : ℝ) with hθdef
    have hbz1 : bh s / z ≤ 1 := by rw [div_le_one hz0]; exact hbz.le
    have hθ0 : 0 ≤ θ := Real.rpow_nonneg (div_nonneg hbh0.le hz0.le) _
    have hθ1 : θ ≤ 1 := Real.rpow_le_one (div_nonneg hbh0.le hz0.le) hbz1 (by norm_num)
    have hι : 1 / z ≤ lam s / (4 * R) := by
      rw [div_le_div_iff₀ hz0 (by positivity)]; nlinarith
    have hι0 : 0 < 1 / z := by positivity
    have hw1 : |w1 s z| ≤ Cw * (1 / z) := by
      have := abs_nonneg (w2 s z)
      have h3 : 0 ≤ z * |w2 s z| := by positivity
      have : Cw / z = Cw * (1 / z) := by ring
      linarith
    have hw2 : |w2 s z| ≤ Cw * (1 / z) ^ 2 := by
      have h3 : z * |w2 s z| ≤ Cw / z := by linarith [abs_nonneg (w1 s z)]
      rw [show Cw * (1 / z) ^ 2 = Cw / z / z by field_simp]
      rw [le_div_iff₀ hz0]; linarith
    have hGpp : |w2 s z + δ s * -(3 / 4 * θ / z ^ 2)| ≤ (Cw + 1) * (1 / z) ^ 2 := by
      have h3 : |δ s * -(3 / 4 * θ / z ^ 2)| ≤ 1 * (1 / z) ^ 2 := by
        rw [abs_mul, abs_neg, abs_of_nonneg hδ0, abs_of_nonneg (by positivity)]
        have : 3 / 4 * θ / z ^ 2 = 3 / 4 * θ * (1 / z) ^ 2 := by field_simp
        rw [this]
        have h4 : 3 / 4 * θ ≤ 1 := by linarith
        have h5 : 0 ≤ (1 / z) ^ 2 := by positivity
        calc δ s * (3 / 4 * θ * (1 / z) ^ 2) ≤ 1 * (1 * (1 / z) ^ 2) :=
              mul_le_mul hδ1 (mul_le_mul_of_nonneg_right h4 h5) (by positivity) (by norm_num)
          _ = 1 * (1 / z) ^ 2 := by ring
      have := abs_add_le (w2 s z) (δ s * -(3 / 4 * θ / z ^ 2))
      linarith
    have hGp : |w1 s z + δ s * -(-(θ / (2 * z)))| ≤ (Cw + 1) * (1 / z) := by
      have h3 : |δ s * -(-(θ / (2 * z)))| ≤ 1 * (1 / z) := by
        rw [neg_neg, abs_mul, abs_of_nonneg hδ0, abs_of_nonneg (by positivity)]
        have : θ / (2 * z) = θ / 2 * (1 / z) := by field_simp
        rw [this]
        calc δ s * (θ / 2 * (1 / z)) ≤ 1 * (1 * (1 / z)) :=
              mul_le_mul hδ1 (mul_le_mul_of_nonneg_right (by linarith) hι0.le) (by positivity)
                (by norm_num)
          _ = 1 * (1 / z) := by ring
      have := abs_add_le (w1 s z) (δ s * -(-(θ / (2 * z))))
      linarith
    have hS0 := smoothTransition.nonneg (1 - (X - 4 * R) / (4 * R))
    have hS1 := smoothTransition.le_one (1 - (X - 4 * R) / (4 * R))
    have hup : |smoothTransition (1 - (X - 4 * R) / (4 * R)) / lam s| ≤ 1 / lam s := by
      rw [abs_div, abs_of_nonneg hS0, abs_of_pos hlam0]
      exact div_le_div_of_nonneg_right hS1 hlam0.le
    have hupp : |deriv smoothTransition (1 - (X - 4 * R) / (4 * R)) * (-(1 / (4 * R))) / lam s| ≤
        M / (4 * R) * (1 / lam s) := by
      rw [abs_div, abs_mul, abs_neg, abs_of_pos hlam0, abs_of_pos (by positivity : 0 < 1 / (4 * R))]
      have := hMb (1 - (X - 4 * R) / (4 * R))
      calc |deriv smoothTransition (1 - (X - 4 * R) / (4 * R))| * (1 / (4 * R)) / lam s
          ≤ M * (1 / (4 * R)) / lam s := by gcongr
        _ = M / (4 * R) * (1 / lam s) := by ring
    have hnum : |(w2 s z + δ s * -(3 / 4 * θ / z ^ 2)) *
        (smoothTransition (1 - (X - 4 * R) / (4 * R)) / lam s) ^ 2 +
        (w1 s z + δ s * -(-(θ / (2 * z)))) *
        (deriv smoothTransition (1 - (X - 4 * R) / (4 * R)) * (-(1 / (4 * R))) / lam s)| ≤
        (Cw + 1) * (1 + M) / R ^ 2 := by
      have hl : 0 < lam s / (4 * R) := by positivity
      have hA : |(w2 s z + δ s * -(3 / 4 * θ / z ^ 2)) *
          (smoothTransition (1 - (X - 4 * R) / (4 * R)) / lam s) ^ 2| ≤
          (Cw + 1) * (lam s / (4 * R)) ^ 2 * (1 / lam s) ^ 2 := by
        rw [abs_mul, abs_pow]
        have h3 : (1 / z) ^ 2 ≤ (lam s / (4 * R)) ^ 2 := pow_le_pow_left₀ hι0.le hι 2
        have h4 : |smoothTransition (1 - (X - 4 * R) / (4 * R)) / lam s| ^ 2 ≤ (1 / lam s) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hup 2
        calc |w2 s z + δ s * -(3 / 4 * θ / z ^ 2)| *
              |smoothTransition (1 - (X - 4 * R) / (4 * R)) / lam s| ^ 2
            ≤ ((Cw + 1) * (lam s / (4 * R)) ^ 2) * (1 / lam s) ^ 2 :=
              mul_le_mul (hGpp.trans (mul_le_mul_of_nonneg_left h3 (by linarith))) h4
                (by positivity) (by positivity)
          _ = (Cw + 1) * (lam s / (4 * R)) ^ 2 * (1 / lam s) ^ 2 := by ring
      have hB : |(w1 s z + δ s * -(-(θ / (2 * z)))) *
          (deriv smoothTransition (1 - (X - 4 * R) / (4 * R)) * (-(1 / (4 * R))) / lam s)| ≤
          (Cw + 1) * (lam s / (4 * R)) * (M / (4 * R) * (1 / lam s)) := by
        rw [abs_mul]
        exact mul_le_mul (hGp.trans (mul_le_mul_of_nonneg_left hι (by linarith))) hupp
          (abs_nonneg _) (by positivity)
      have e1 : (Cw + 1) * (lam s / (4 * R)) ^ 2 * (1 / lam s) ^ 2 = (Cw + 1) / (16 * R ^ 2) := by
        field_simp; ring
      have e2 : (Cw + 1) * (lam s / (4 * R)) * (M / (4 * R) * (1 / lam s)) =
          (Cw + 1) * M / (16 * R ^ 2) := by
        field_simp; ring
      have h5 := abs_add_le ((w2 s z + δ s * -(3 / 4 * θ / z ^ 2)) *
        (smoothTransition (1 - (X - 4 * R) / (4 * R)) / lam s) ^ 2)
        ((w1 s z + δ s * -(-(θ / (2 * z)))) *
        (deriv smoothTransition (1 - (X - 4 * R) / (4 * R)) * (-(1 / (4 * R))) / lam s))
      have h6 : (Cw + 1) / (16 * R ^ 2) + (Cw + 1) * M / (16 * R ^ 2) ≤
          (Cw + 1) * (1 + M) / R ^ 2 := by
        have e3 : (Cw + 1) / (16 * R ^ 2) + (Cw + 1) * M / (16 * R ^ 2) =
            (Cw + 1) * (1 + M) / (16 * R ^ 2) := by ring
        rw [e3]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
      linarith
    rw [abs_div, abs_of_pos hq0]
    calc _ ≤ (Cw + 1) * (1 + M) / R ^ 2 / (ρ * Θ s ^ (ρ - 1)) :=
          div_le_div_of_nonneg_right hnum hq0.le
      _ = (Cw + 1) * (1 + M) / (ρ * Θ s ^ (ρ - 1) * R ^ 2) := by
          rw [div_div, mul_comm (R ^ 2)]

set_option maxHeartbeats 2000000 in
/-- **Theorem `hotflatv5:theorem`, as stated** (explicit physical exterior supersolution). The
flattening `ℓ` is smooth and nondecreasing, `ℓ(X) = X` for `X ≤ 4R`, `ℓ(X) = 6R` for `X ≥ 8R`,
`0 ≤ ℓ' ≤ 1`, `|ℓ''| ≤ C/R`. For the flattened barrier `T̄(s, X) = Θ + (y_h(s, z) + V(s, z))/q`,
`z = ℓ(X)/λ` (`flatBar`), which agrees with the unflattened reconstruction for `X ≤ 4R`, under the
chart identities (`λ² = e^{𝒲_h - B}`, `-λ_s/λ = a_eff`, `q = ρΘ^{ρ-1}`, `B = Θ^ρ`), the reference
estimates of Lemma `hotflatv5:reference` on the annulus `4R/λ ≤ z ≤ 6R/λ` and the slow-parameter
limits in explicit form (with the theorem's fixed `η`), for every `X ≥ 4R`:
`(hotflatv5:fraction)` `σ₋Θ ≤ T̄ ≤ σ_ρΘ`, `(hotflatv5:derivatives)` `∂_τT̄ = ∂_sT̄/λ² ≥ c_ρa/(qλ²)`
(`c_ρ = 1/p`) and `|∂_X²T̄| ≤ C/(qR²)`, and `(hotflatv5:super)`
`∂_τT̄ - ∂_X²T̄ - F_*e^{T̄^ρ} > 0`. -/
theorem hot_flat_theorem {ρ R Fs Cd Cw : ℝ} (hρ : 2 ≤ ρ) (hR : 0 < R) (hFs : 0 ≤ Fs)
    (hCw : 0 ≤ Cw) :
    ∃ η C : ℝ, 0 < η ∧ 0 ≤ C ∧
      ContDiff ℝ ∞ (flatEll R) ∧ Monotone (flatEll R) ∧
      (∀ X, X ≤ 4 * R → flatEll R X = X) ∧ (∀ X, 8 * R ≤ X → flatEll R X = 6 * R) ∧
      (∀ X, 0 ≤ deriv (flatEll R) X ∧ deriv (flatEll R) X ≤ 1 ∧
        |deriv (deriv (flatEll R)) X| ≤ C / R) ∧
      ∀ {s Θs Ws hs δs bhs : ℝ} {Θ W h lam δ bh a aeff e Pb : ℝ → ℝ}
        {w₀ w1 w2 w0dot : ℝ → ℝ → ℝ},
      0 < Θ s → HasDerivAt Θ Θs s → 0 < lam s → HasDerivAt lam (-(aeff s * lam s)) s →
      (∀ᶠ σ in 𝓝 s, lam σ ^ 2 = exp (W σ - Θ σ ^ ρ + 2 * h σ)) →
      HasDerivAt W Ws s → HasDerivAt h hs s → HasDerivAt δ δs s → HasDerivAt bh bhs s →
      0 < bh s → lam s * bh s ≤ 2 * R →
      (∀ y, bh s < y → HasDerivAt (w₀ s) (w1 s y) y ∧ HasDerivAt (w1 s) (w2 s y) y) →
      (∀ z, 4 * R / lam s ≤ z → z ≤ 6 * R / lam s →
        HasFDerivAt (fun p : ℝ × ℝ => w₀ p.1 p.2)
          ((e s * w0dot s z) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            w1 s z • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, z) ∧
        |w₀ s z - W s - 2 * h s + Θ s ^ ρ - 2 * log (Pb s) + 2 * log (lam s * z)| ≤ Cd ∧
        |w1 s z| + z * |w2 s z| ≤ Cw / z ∧ |z * w1 s z + 2| ≤ η / 4 ∧
        |e s * w0dot s z| ≤ η * a s / 2) →
      1 ≤ a s → |aeff s - a s| ≤ η * a s → |Ws + 2 * hs| ≤ η * a s → 0 ≤ δ s → δ s ≤ 1 →
      |δs| ≤ η * a s / 2 → |bhs / bh s| ≤ η * a s →
      2 * |log (Pb s)| + 2 * |log R| + 4 + Cd + 2 ≤ η * Θ s ^ ρ →
      lam s ^ 2 ≤ η * a s * R ^ 2 →
      ρ * Θ s ^ (ρ - 1) * exp (W s + 2 * h s - (1 - (1 - 1 / (2 * ρ)) ^ ρ) * Θ s ^ ρ) ≤
        η * a s →
      (∀ X, X ≤ 4 * R → flatBar R ρ Θ W h lam δ bh w₀ s X = Θ s +
        ((w₀ s (X / lam s) - W s - 2 * h s) + δ s * (2 - (bh s / (X / lam s)) ^ (1 / 2 : ℝ))) /
          (ρ * Θ s ^ (ρ - 1))) ∧
      ∀ X, 4 * R ≤ X →
        (1 - 1 / ρ) / 2 * Θ s ≤ flatBar R ρ Θ W h lam δ bh w₀ s X ∧
        flatBar R ρ Θ W h lam δ bh w₀ s X ≤ (1 - 1 / (2 * ρ)) * Θ s ∧
        ∃ Ts : ℝ, ∃ TX : ℝ → ℝ, ∃ TXX : ℝ,
          HasDerivAt (fun σ => flatBar R ρ Θ W h lam δ bh w₀ σ X) Ts s ∧
          (∀ᶠ X' in 𝓝 X, HasDerivAt (flatBar R ρ Θ W h lam δ bh w₀ s) (TX X') X') ∧
          HasDerivAt TX TXX X ∧
          (ρ - 1) / ρ * a s / (ρ * Θ s ^ (ρ - 1) * lam s ^ 2) ≤ Ts / lam s ^ 2 ∧
          |TXX| ≤ C / (ρ * Θ s ^ (ρ - 1) * R ^ 2) ∧
          0 < Ts / lam s ^ 2 - TXX - Fs * exp (flatBar R ρ Θ W h lam δ bh w₀ s X ^ ρ) := by
  obtain ⟨M, hM0, hMb⟩ := smoothTransition_deriv_bound
  have hρ1 : 1 < ρ := by linarith
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = (Cw + 1) * (1 + M) := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hCdef]; positivity
  have hCM : M ≤ C := by rw [hCdef]; nlinarith
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = (ρ - 1) / ρ := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hcdef]; exact div_pos (by linarith) hρ0
  have hc1 : c ≤ 1 := by rw [hcdef, div_le_one hρ0]; linarith
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = c / (60 * (C + 1) * (Fs + 1)) := ⟨_, rfl⟩
  have hden : 1 ≤ (C + 1) * (Fs + 1) := by nlinarith
  have hη0 : 0 < η := by rw [hηdef]; positivity
  have hηc : η ≤ c / 60 := by
    rw [hηdef, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hηCF : η * (60 * (C + 1) * (Fs + 1)) = c := by rw [hηdef]; field_simp
  refine ⟨η, C, hη0, hC0, flatEll_contDiff, flatEll_monotone hR,
    fun X hX => flatEll_of_le hR hX, fun X hX => flatEll_of_ge hR hX, fun X => ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [flatEll_deriv hR]; exact smoothTransition.nonneg _
  · rw [flatEll_deriv hR]; exact smoothTransition.le_one _
  · rw [(flatEll_second hR X).deriv, abs_mul, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / (4 * R))]
    have h1 := hMb (1 - (X - 4 * R) / (4 * R))
    calc |deriv smoothTransition (1 - (X - 4 * R) / (4 * R))| * (1 / (4 * R))
        ≤ M * (1 / (4 * R)) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ C / R := by
          rw [show M * (1 / (4 * R)) = M / 4 / R by field_simp]
          exact div_le_div_of_nonneg_right (by linarith) hR.le
  intro s Θs Ws hs δs bhs Θ W h lam δ bh a aeff e Pb w₀ w1 w2 w0dot hΘ0 hΘ hlam0 hlam hchart hW hh
    hδ hbh hbh0 hlb hw href ha haeff hWh hδ0 hδ1 hδs hbs hlarge hlam2 hexp
  refine ⟨fun X hX => by simp only [flatBar, flatEll_of_le hR hX], fun X hX => ?_⟩
  obtain ⟨hℓ1, hℓ2⟩ := flatEll_range hR hX
  have hz1 : 4 * R / lam s ≤ flatEll R X / lam s := div_le_div_of_nonneg_right hℓ1 hlam0.le
  have hz2 : flatEll R X / lam s ≤ 6 * R / lam s := div_le_div_of_nonneg_right hℓ2 hlam0.le
  obtain ⟨hw0, hdepth, hwb, hzw, hew⟩ := href _ hz1 hz2
  have hBpos : 0 < Θ s ^ ρ := Real.rpow_pos_of_pos hΘ0 _
  have hq0 : 0 < ρ * Θ s ^ (ρ - 1) := mul_pos hρ0 (Real.rpow_pos_of_pos hΘ0 _)
  -- the fraction `(hotflatv5:fraction)`
  have hfrac : |flatBar R ρ Θ W h lam δ bh w₀ s X / Θ s - (1 - 1 / ρ)| ≤ η / ρ := by
    set z := flatEll R X / lam s with hz
    have hz0 : 0 < z := div_pos (by linarith) hlam0
    have hlz : lam s * z = flatEll R X := by rw [hz]; field_simp
    set θ := (bh s / z) ^ (1 / 2 : ℝ) with hθ
    have hbz : bh s / z ≤ 1 := by
      rw [div_le_one hz0, hz, le_div_iff₀ hlam0]; nlinarith
    have hθ0 : 0 ≤ θ := Real.rpow_nonneg (div_nonneg hbh0.le hz0.le) _
    have hθ1 : θ ≤ 1 := Real.rpow_le_one (div_nonneg hbh0.le hz0.le) hbz (by norm_num)
    have hqΘ : ρ * Θ s ^ (ρ - 1) * Θ s = ρ * Θ s ^ ρ := by
      rw [Real.rpow_sub_one hΘ0.ne']; field_simp
    have e1 : flatBar R ρ Θ W h lam δ bh w₀ s X / Θ s - (1 - 1 / ρ) =
        ((w₀ s z - W s - 2 * h s) + δ s * (2 - θ) + Θ s ^ ρ) / (ρ * Θ s ^ ρ) := by
      simp only [flatBar]
      rw [← hz, ← hθ]
      field_simp
      rw [Real.rpow_sub_one hΘ0.ne']
      field_simp
      ring
    rw [e1, abs_div, abs_of_pos (mul_pos hρ0 hBpos), div_le_div_iff₀ (mul_pos hρ0 hBpos) hρ0]
    rw [hlz] at hdepth
    have hd1 := abs_le.mp hdepth
    have hlogℓ := abs_log_annulus hR hℓ1 hℓ2
    have hl := abs_le.mp hlogℓ
    have hP := le_abs_self (log (Pb s))
    have hP' := neg_abs_le (log (Pb s))
    have hV0 : 0 ≤ δ s * (2 - θ) := mul_nonneg hδ0 (by linarith)
    have hV2 : δ s * (2 - θ) ≤ 2 := by nlinarith
    have hE : |(w₀ s z - W s - 2 * h s) + δ s * (2 - θ) + Θ s ^ ρ| ≤ η * Θ s ^ ρ := by
      rw [abs_le]; constructor <;> linarith
    calc |(w₀ s z - W s - 2 * h s) + δ s * (2 - θ) + Θ s ^ ρ| * ρ ≤ η * Θ s ^ ρ * ρ :=
          mul_le_mul_of_nonneg_right hE hρ0.le
      _ = η * (ρ * Θ s ^ ρ) := by ring
  have hη60 : η ≤ 1 / 60 := hηc.trans (by linarith)
  obtain ⟨hF1, hF2⟩ := fraction_limit_chain hΘ0 hρ1 hfrac
    (by rw [div_le_div_iff₀ hρ0 (by norm_num)]; rw [show (1 - 1 / ρ) * ρ = ρ - 1 by field_simp]
        nlinarith)
    (by rw [div_le_div_iff₀ hρ0 (by positivity)]; nlinarith)
  -- the time derivative
  obtain ⟨Ts, hTs, hTsb⟩ := flat_time_part (Cd := Cd) hρ hR hη0.le (by rw [← hcdef]; exact hηc)
    hΘ0 hΘ hlam0 hlam hchart hW hh hδ hbh hbh0 hlb hX hw0 hdepth hzw hew ha haeff hWh hδ0 hδ1 hδs
    hbs hlarge
  -- the curvature
  obtain ⟨TX, TXX, hTX, hTXX, hTXXb⟩ := flat_space_part (W := W) (h := h) hρ hR hCw hM0 hMb
    hΘ0 hlam0 hbh0 hlb hX hδ0 hδ1 hw hwb
  rw [← hCdef] at hTXXb
  refine ⟨hF1, hF2, Ts, TX, TXX, hTs, hTX, hTXX, hTsb, hTXXb, ?_⟩
  -- the strict supersolution `(hotflatv5:super)`
  have hlamE : lam s ^ 2 = exp (W s + 2 * h s - Θ s ^ ρ) := by
    rw [hchart.self_of_nhds]; congr 1; ring
  have hTb0 : 0 ≤ flatBar R ρ Θ W h lam δ bh w₀ s X := by
    have : 0 ≤ (1 - 1 / ρ) / 2 * Θ s := by
      have : 0 ≤ 1 - 1 / ρ := by rw [sub_nonneg, div_le_one hρ0]; linarith
      positivity
    linarith
  have hσ0 : 0 ≤ 1 - 1 / (2 * ρ) := by
    rw [sub_nonneg, div_le_one (by positivity)]; linarith
  have ha0 : 0 < a s := by linarith
  refine hotflat_supersolution (c := c) (C := C) hq0 ha0 hc0 hR hFs hρ0 hσ0 hΘ0 hTb0 hF2 rfl hlamE
    (by rw [hcdef]; exact hTsb) hTXXb ?_ ?_
  · -- `Cλ²/(aR²) ≤ c/3`
    rw [div_le_iff₀ (by positivity)]
    have h1 : C * lam s ^ 2 ≤ C * (η * a s * R ^ 2) := mul_le_mul_of_nonneg_left hlam2 hC0
    have h2 : C * η ≤ c / 3 := by
      have h3 : C * η * (60 * (C + 1) * (Fs + 1)) ≤ c / 3 * (60 * (C + 1) * (Fs + 1)) := by
        rw [mul_assoc, hηCF]
        have h7 : C * c ≤ c * ((C + 1) * (Fs + 1)) := by
          have := mul_le_mul_of_nonneg_left (show C ≤ (C + 1) * (Fs + 1) by nlinarith) hc0.le
          linarith
        have h8 : 0 ≤ c * ((C + 1) * (Fs + 1)) := by positivity
        linarith
      exact le_of_mul_le_mul_right h3 (by positivity)
    have h4 : C * (η * a s * R ^ 2) = C * η * (a s * R ^ 2) := by ring
    have h5 : C * η * (a s * R ^ 2) ≤ c / 3 * (a s * R ^ 2) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    linarith
  · -- `(F_*q/(ca))e^{𝒲_h - (1 - σ^ρ)B} < 1/3`
    have h1 : Fs * (ρ * Θ s ^ (ρ - 1)) / (c * a s) *
        exp (W s + 2 * h s - (1 - (1 - 1 / (2 * ρ)) ^ ρ) * Θ s ^ ρ) =
        Fs / (c * a s) * (ρ * Θ s ^ (ρ - 1) *
          exp (W s + 2 * h s - (1 - (1 - 1 / (2 * ρ)) ^ ρ) * Θ s ^ ρ)) := by ring
    rw [h1]
    have h2 : Fs / (c * a s) * (ρ * Θ s ^ (ρ - 1) *
        exp (W s + 2 * h s - (1 - (1 - 1 / (2 * ρ)) ^ ρ) * Θ s ^ ρ)) ≤
        Fs / (c * a s) * (η * a s) := mul_le_mul_of_nonneg_left hexp (by positivity)
    have h3 : Fs / (c * a s) * (η * a s) = Fs * η / c := by field_simp
    have h4 : Fs * η / c < 1 / 3 := by
      rw [div_lt_div_iff₀ hc0 (by norm_num)]
      have h5 : Fs * η * (60 * (C + 1) * (Fs + 1)) = Fs * c := by rw [mul_assoc, hηCF]
      have h6 : Fs * c * 3 < 1 * c * (60 * (C + 1) * (Fs + 1)) := by
        have h9 : 3 * Fs < 60 * (C + 1) * (Fs + 1) := by nlinarith
        have := mul_lt_mul_of_pos_left h9 hc0
        linarith
      have h10 : Fs * η * 3 * (60 * (C + 1) * (Fs + 1)) < 1 * c * (60 * (C + 1) * (Fs + 1)) := by
        have : Fs * η * 3 * (60 * (C + 1) * (Fs + 1)) =
            3 * (Fs * η * (60 * (C + 1) * (Fs + 1))) := by ring
        rw [this, h5]; linarith
      exact lt_of_mul_lt_mul_right h10 (by positivity)
    linarith

end HotFlatTheorem

end ThermoBlowup
