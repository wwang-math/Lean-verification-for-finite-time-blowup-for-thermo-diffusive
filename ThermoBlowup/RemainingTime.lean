import ThermoBlowup.TermMain
import ThermoBlowup.FinE1
import ThermoBlowup.DatumProfile

/-!
# The time that remains until the blowup

Remark `ct23:tangent` (i) of the paper: `λ²/2a` is, to leading order, the time that remains until the blowup. For a chart
trajectory with `a(s) = a(β(s))` and `A(s) → 1` (that is, `h(s) → 0`): `(τ_∞ − τ(s)) · 2a(s)/λ(s)² → 1` as `s → ∞`
(`remaining_time`).
-/

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup.Terminal

open ThermoBlowup ThermoBlowup.Dyn

namespace TChart

variable {ρ : ℕ} {β K A a μ τ : ℝ → ℝ} {K₀ : ℝ}

/-- **A lower bound for the clock**: if `a ≤ a₁` on `[s, s + 1]`, then
`τ(s + 1) − τ(s) ≥ (e^{L(s)} − e^{L(s + 1)})/(2a₁)`. -/
theorem clock_ge (h : TChart ρ β K A a μ τ K₀) {s a₁ : ℝ} (hs : 0 ≤ s) (ha₁ : 0 < a₁)
    (ha : ∀ t ∈ Icc s (s + 1), a t ≤ a₁) :
    (Real.exp (tL ρ β K s) - Real.exp (tL ρ β K (s + 1))) / (2 * a₁) ≤ τ (s + 1) - τ s := by
  have hsub : Icc s (s + 1) ⊆ Ici (0 : ℝ) := fun t ht => hs.trans ht.1
  have hmono : MonotoneOn (fun t => τ t + Real.exp (tL ρ β K t) / (2 * a₁)) (Icc s (s + 1)) := by
    have hd : ∀ t > s, HasDerivAt (fun t => τ t + Real.exp (tL ρ β K t) / (2 * a₁))
        (A t * Real.exp (tL ρ β K t) + Real.exp (tL ρ β K t) * (-(2 * a t * A t)) / (2 * a₁)) t := fun t ht =>
      (h.hasDerivAt_tau (hs.trans_lt ht)).fun_add (((h.hasDerivAt_L (hs.trans_lt ht)).exp).div_const _)
    refine monotoneOn_of_deriv_nonneg (convex_Icc s (s + 1))
      ((h.ch.cont_τ.mono hsub).add ((h.cont_L.mono hsub).rexp.div_const _)) ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      exact (hd t ht.1).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hd t ht.1).deriv]
      have h1 := ha t ⟨ht.1.le, ht.2.le⟩
      have h2 := mul_pos (h.A0 (hs.trans ht.1.le)) (Real.exp_pos (tL ρ β K t))
      have h3 : Real.exp (tL ρ β K t) * (-(2 * a t * A t)) / (2 * a₁) =
          -(A t * Real.exp (tL ρ β K t)) * (a t / a₁) := by field_simp
      rw [h3]
      have h4 : a t / a₁ ≤ 1 := (div_le_one ha₁).mpr h1
      nlinarith
  have h1 := hmono (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith)) (by linarith : s ≤ s + 1)
  simp only at h1
  rw [sub_div]
  linarith

/-- For all late times `e(s) ≤ 1`. -/
lemma speed_le_one (h : TChart ρ β K A a μ τ K₀) {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1)
    (ha : ∀ s, a s = Dyn.refA ν (β s)) (hβ : Tendsto β atTop atTop) :
    ∀ᶠ s in atTop, te ρ β K A a μ s ≤ 1 := by
  have hK₀ : 0 < K 0 := h.K0 le_rfl
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    hβ.eventually (Dyn.DatumShape.ev_PlogP_le hν h.ch.two_le_rho hK₀ (A := 24) (by norm_num)),
    hβ.eventually (ev_scales hν)] with s hs hB ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩
  have hKs := h.anti_K (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs) hs
  have h1 := hB (K s) (h.K0 hs) hKs
  have hPl : 0 ≤ Dyn.refP ν (β s) * Real.log (Dyn.refP ν (β s)) :=
    mul_nonneg (by linarith) (Real.log_nonneg (by linarith))
  have hB24 : 24 * Real.log (β s) ≤ tB ρ β K s := by
    show 24 * Real.log (β s) ≤ chartB ρ (β s) (K s)
    linarith
  have hsm : 2 * calWdot (β s) ≤ pExp ρ * tB ρ β K s := h.ch.small_W s hs
  have hWd := calWdot_pos (h.beta1 hs)
  have hp := h.p1
  have hB0 := h.B0 hs
  have hpB : tB ρ β K s ≤ pExp ρ * tB ρ β K s := le_mul_of_one_le_left hB0.le hp.le
  have hD : 0 < pExp ρ * tB ρ β K s - calWdot (β s) := by linarith
  unfold te chartSpeed
  rw [div_le_one hD]
  have hA := (h.ch.A_bounds s hs).2
  have hA0 := h.A0 hs
  have hμ := h.ch.μ_nonneg s hs
  have h2 : a s ≤ 3 * Real.log (β s) := by rw [ha]; exact b4
  have h3 : 0 ≤ pExp ρ * tB ρ β K s * μ s := by positivity
  have h4 : 0 ≤ a s := by linarith [h.a1 hs]
  calc A s * (2 * a s - pExp ρ * tB ρ β K s * μ s) ≤ A s * (2 * a s) :=
        mul_le_mul_of_nonneg_left (by linarith) hA0.le
    _ ≤ 2 * (2 * a s) := mul_le_mul_of_nonneg_right hA (by linarith)
    _ ≤ _ := by linarith

/-- **The remaining time to leading order**: `(τ_∞ − τ(s)) · 2a(s)/e^{L(s)} → 1`, where `λ² = Ae^L`. -/
theorem remaining_time_L (h : TChart ρ β K A a μ τ K₀) {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1)
    (ha : ∀ s, a s = Dyn.refA ν (β s)) (hβ : Tendsto β atTop atTop) {τinf : ℝ} (hτ : Tendsto τ atTop (𝓝 τinf)) :
    Tendsto (fun s => (τinf - τ s) * (2 * a s) / Real.exp (tL ρ β K s)) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = min (η / 8) (1 / 4) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hε1 : ε ≤ η / 8 := by rw [hε]; exact min_le_left _ _
  have hε2 : ε ≤ 1 / 4 := by rw [hε]; exact min_le_right _ _
  have hr : ∀ᶠ s in atTop, |a s / (2 * Real.log (β s)) - 1| < ε := by
    have h1 := ((Dyn.Final.E.tendsto_refA_div_two_log hν).comp hβ).eventually (Metric.ball_mem_nhds 1 hε0)
    filter_upwards [h1] with s hs
    rw [Real.dist_eq] at hs
    rw [ha]; exact hs
  obtain ⟨S, hS⟩ := eventually_atTop.mp (hr.and ((h.speed_le_one hν ha hβ).and ((hβ.eventually (ev_scales hν)).and
    ((hβ.eventually (eventually_ge_atTop (Real.exp (1 / ε)))).and ((hβ.eventually (eventually_ge_atTop (1 / ε))).and
      (eventually_ge_atTop (0 : ℝ)))))))
  refine ⟨S + 1, fun s hs => ?_⟩
  have hsS : S ≤ s := by linarith
  obtain ⟨-, -, ⟨b1, b2, b3, b4, -⟩, e1, e2, hs0⟩ := hS s hsS
  have hsp : 0 < s := by
    have h0 := (hS S le_rfl).2.2.2.2.2
    linarith
  -- `ℓ = 2 log β`
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ → ℝ, ℓ = fun t => 2 * Real.log (β t) := ⟨_, rfl⟩
  have hℓpos : ∀ t ≥ s, 0 < ℓ t := fun t ht => by
    rw [hℓ]; have := (hS t (hsS.trans ht)).2.2.1.2.1; positivity
  have hℓmono : ∀ t ≥ s, ℓ s ≤ ℓ t := fun t ht => by
    rw [hℓ]
    have := Real.log_le_log (h.beta0 hs0) (h.mono_beta (mem_Ici.mpr hs0) (mem_Ici.mpr (hs0.trans ht)) ht)
    simp only; linarith
  have haℓ : ∀ t ≥ s, (1 - ε) * ℓ t ≤ a t ∧ a t ≤ (1 + ε) * ℓ t := fun t ht => by
    have h1 := abs_lt.mp (hS t (hsS.trans ht)).1
    have h2 := hℓpos t ht
    have h3 : a t = a t / (2 * Real.log (β t)) * ℓ t := by
      rw [hℓ] at h2 ⊢; simp only at h2 ⊢; rw [div_mul_cancel₀ _ h2.ne']
    constructor
    · rw [h3]; exact mul_le_mul_of_nonneg_right (by linarith [h1.1]) h2.le
    · rw [h3]; exact mul_le_mul_of_nonneg_right (by linarith [h1.2]) h2.le
  have hℓs := hℓpos s le_rfl
  have hlogs : 1 / ε ≤ Real.log (β s) := by rwa [Real.le_log_iff_exp_le (h.beta0 hs0)]
  -- `ℓ(t) ≤ (1 + ε)ℓ(s)` on `[s, s + 1]`
  have hℓ1 : ∀ t ∈ Icc s (s + 1), ℓ t ≤ (1 + ε) * ℓ s := by
    intro t ht
    have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t => Real.log (β t)) (C := 1)
      (s := Icc s (s + 1)) (fun x hx => (h.hasDerivAt_logbeta (hsp.trans_le hx.1)).hasDerivWithinAt)
      (fun x hx => by
        rw [Real.norm_eq_abs, abs_of_pos (h.e0 (hs0.trans hx.1))]
        exact (hS x (hsS.trans hx.1)).2.1) (convex_Icc _ _) (left_mem_Icc.mpr (by linarith)) ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_nonneg (by linarith [ht.1] : 0 ≤ t - s)] at h1
    have h2 := (abs_le.mp h1).2
    have h3 : 1 ≤ ε * Real.log (β s) := by rwa [div_le_iff₀' hε0] at hlogs
    rw [hℓ]; simp only
    linarith [ht.2]
  -- `e^{L(s + 1)} ≤ εe^{L(s)}`
  have hL1 : Real.exp (tL ρ β K (s + 1)) ≤ ε * Real.exp (tL ρ β K s) := by
    have hsub : Icc s (s + 1) ⊆ Ici (0 : ℝ) := fun t ht => hs0.trans ht.1
    have hanti : AntitoneOn (fun t => tL ρ β K t + Real.log (β s) * t) (Icc s (s + 1)) := by
      have hd : ∀ t > s, HasDerivAt (fun t => tL ρ β K t + Real.log (β s) * t)
          (-(2 * a t * A t) + Real.log (β s) * 1) t := fun t ht =>
        (h.hasDerivAt_L (hs0.trans_lt ht)).fun_add ((hasDerivAt_id t).const_mul _)
      refine antitoneOn_of_deriv_nonpos (convex_Icc s (s + 1))
        ((h.cont_L.mono hsub).add (by fun_prop)) ?_ ?_
      · intro t ht
        rw [interior_Icc] at ht
        exact (hd t ht.1).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hd t ht.1).deriv]
        have ht0 : 0 ≤ t := hs0.trans ht.1.le
        have k1 := (h.ch.A_bounds t ht0).1
        have k2 := (hS t (hsS.trans ht.1.le)).2.2.1.2.2.1
        rw [← ha] at k2
        have k3 := Real.log_le_log (h.beta0 hs0) (h.mono_beta (mem_Ici.mpr hs0) (mem_Ici.mpr ht0) ht.1.le)
        have k4 := h.a1 ht0
        nlinarith
    have h1 := hanti (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith)) (by linarith : s ≤ s + 1)
    simp only at h1
    have h2 : tL ρ β K (s + 1) ≤ tL ρ β K s + -Real.log (β s) := by linarith
    have h3 : Real.exp (-Real.log (β s)) ≤ ε := by
      rw [Real.exp_neg, Real.exp_log (h.beta0 hs0), inv_le_comm₀ (h.beta0 hs0) hε0, ← one_div]; exact e2
    calc Real.exp (tL ρ β K (s + 1)) ≤ Real.exp (tL ρ β K s + -Real.log (β s)) := Real.exp_le_exp.mpr h2
      _ = Real.exp (-Real.log (β s)) * Real.exp (tL ρ β K s) := by rw [Real.exp_add, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (tL ρ β K s) := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE]; exact Real.exp_pos _
  have has := haℓ s le_rfl
  have ha0 : 0 < a s := by linarith [h.a1 hs0]
  -- upper bound
  have hup : (τinf - τ s) * (2 * a s) ≤ (1 + 4 * ε) * E := by
    have h1 := h.clock_lag hs0 (a₀ := (1 - ε) * ℓ s) (mul_pos (by linarith) hℓs)
      (fun t ht => (mul_le_mul_of_nonneg_left (hℓmono t ht) (by linarith)).trans (haℓ t ht).1) hτ
    rw [← hE] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 2 * a s)
    refine h2.trans ?_
    have h3 : E / (2 * ((1 - ε) * ℓ s)) * (2 * a s) = E * (a s / ((1 - ε) * ℓ s)) := by
      have : (1 - ε) * ℓ s ≠ 0 := (mul_pos (by linarith) hℓs).ne'
      field_simp
    rw [h3, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hE0.le
    rw [div_le_iff₀ (mul_pos (by linarith) hℓs)]
    refine has.2.trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hℓs.le
    nlinarith
  -- lower bound
  have hlo : (1 - 4 * ε) * E ≤ (τinf - τ s) * (2 * a s) := by
    have h1 := h.clock_ge hs0 (a₁ := (1 + ε) * ((1 + ε) * ℓ s)) (by positivity)
      (fun t ht => (haℓ t ht.1).2.trans (mul_le_mul_of_nonneg_left (hℓ1 t ht) (by linarith)))
    have h2 : τ (s + 1) ≤ τinf := by
      refine ge_of_tendsto hτ ?_
      filter_upwards [eventually_ge_atTop (s + 1)] with t ht
      have hmono : MonotoneOn τ (Ici 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0) h.ch.cont_τ ?_ ?_
        · intro x hx; rw [interior_Ici] at hx
          exact (h.hasDerivAt_tau hx).differentiableAt.differentiableWithinAt
        · intro x hx; rw [interior_Ici] at hx
          rw [(h.hasDerivAt_tau hx).deriv]
          exact mul_nonneg (h.A0 (le_of_lt hx)).le (Real.exp_pos _).le
      exact hmono (mem_Ici.mpr (by linarith)) (mem_Ici.mpr (by linarith)) ht
    rw [← hE] at h1 hL1
    have h3 : (1 - ε) * E / (2 * ((1 + ε) * ((1 + ε) * ℓ s))) ≤ τinf - τ s := by
      refine le_trans ?_ (h1.trans (by linarith))
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 2 * a s)
    refine le_trans ?_ h4
    have h5 : (1 - ε) * E / (2 * ((1 + ε) * ((1 + ε) * ℓ s))) * (2 * a s) =
        (1 - ε) * (a s / ((1 + ε) * ((1 + ε) * ℓ s))) * E := by
      have : ℓ s ≠ 0 := hℓs.ne'
      field_simp
    rw [h5]
    refine mul_le_mul_of_nonneg_right ?_ hE0.le
    have h6 : (1 - ε) * ℓ s / ((1 + ε) * ((1 + ε) * ℓ s)) ≤ a s / ((1 + ε) * ((1 + ε) * ℓ s)) :=
      div_le_div_of_nonneg_right has.1 (by positivity)
    have h7 : (1 - ε) * ℓ s / ((1 + ε) * ((1 + ε) * ℓ s)) = (1 - ε) / (1 + ε) ^ 2 := by
      have : ℓ s ≠ 0 := hℓs.ne'
      field_simp
    rw [h7] at h6
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h6 (by linarith))
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    nlinarith [mul_pos hε0 hε0, mul_pos (mul_pos hε0 hε0) hε0]
  rw [Real.dist_eq, ← hE, abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hE0]
    nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hE0]
    nlinarith

end TChart

/-- **The time that remains until the blowup** (remark `ct23:tangent` (i)): `(τ_∞ − τ(s)) · 2a(s)/λ(s)² → 1` along every
chart trajectory with `h(s) → 0`. -/
theorem remaining_time {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) {ρ : ℕ} {y : ChartTraj}
    (h : TChart ρ y.β y.K (fun s => (y.state s).A) (fun s => (y.state s).a ν) (fun s => (y.state s).mu ν) y.τ (y.K 0))
    {τinf : ℝ} (hτ : Tendsto y.τ atTop (𝓝 τinf)) (hh : Tendsto y.h atTop (𝓝 0)) :
    Tendsto (fun s => (τinf - y.τ s) * (2 * Dyn.refA ν (y.β s)) / (y.state s).lam ρ ^ 2) atTop (𝓝 1) := by
  have h1 := h.remaining_time_L hν (fun s => rfl) h.ch.tendsto_beta hτ
  have h2 : Tendsto (fun s => ((y.state s).A)⁻¹) atTop (𝓝 1) := by
    have h3 : Tendsto (fun s => Real.exp (2 * y.h s)) atTop (𝓝 (Real.exp (2 * 0))) :=
      (Real.continuous_exp.tendsto _).comp (hh.const_mul 2)
    rw [mul_zero, Real.exp_zero] at h3
    have := h3.inv₀ one_ne_zero
    rw [inv_one] at this
    exact this
  have h3 := h1.mul h2
  rw [mul_one] at h3
  refine h3.congr fun s => ?_
  show (τinf - y.τ s) * (2 * Dyn.refA ν (y.β s)) / Real.exp (tL ρ y.β y.K s) * ((y.state s).A)⁻¹ = _
  have hA : (y.state s).A ≠ 0 := (Real.exp_pos (2 * y.h s)).ne'
  have hE : Real.exp (tL ρ y.β y.K s) ≠ 0 := (Real.exp_pos _).ne'
  rw [lam_sq]
  field_simp

end ThermoBlowup.Terminal
